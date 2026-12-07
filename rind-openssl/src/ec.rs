// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//! Key management for OpenSSL's `EC` key type on P-256, P-384, and P-521,
//! which the configuration's `ec = 1` registers.
//!
//! OpenSSL gives every curve the one key type, so a key on any other curve,
//! or with explicit domain parameters, reaches this provider too. It is
//! refused rather than handed to OpenSSL's default provider: a key moving
//! here imports, as a mismatched key does, and fails each use with rind's
//! error, and generating one fails.
//!
//! A key's parameters are those OpenSSL's default provider moves keys by in
//! `ec_kmgmt.c`: `group`, `pub`, `priv`, and the encodings. `priv` is a
//! bignum, in the native byte order of an `OSSL_PARAM` integer.

use core::ffi::{CStr, c_char, c_int, c_void};
use core::mem::ManuallyDrop;
use std::sync::{Arc, OnceLock};

use rind::agreement::{self, ECDH_P256, ECDH_P384, ECDH_P521};
use rind::digest::{self, SHA256, SHA384, SHA512};
use rind::ecdsa::{self, KeyPair, sign, verify};
use rind::hpke;
use zeroize::Zeroizing;

use crate::ffi::{
    Callback, Dispatch, INTEGER, OCTET_STRING, OP_KEYEXCH, OP_SIGNATURE, Param,
    SELECT_DOMAIN_PARAMETERS, SELECT_KEYPAIR, SELECT_PRIVATE_KEY, SELECT_PUBLIC_KEY, UNMODIFIED,
    UNSIGNED_INTEGER, UTF8_STRING,
};
use crate::params::{Params, ParamsMut};
use crate::provider::{Failure, Provider, Reason};

/// Tells EC key objects from the other kinds'.
const TAG: u8 = 3;

/// A curve rind backs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Curve {
    P256,
    P384,
    P521,
}

/// A hash ECDSA verifies with, as OpenSSL names it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Hash {
    Sha256,
    Sha384,
    Sha512,
}

impl Hash {
    /// The hash a digest name of OpenSSL's means, or `None` for one rind does
    /// not verify with, such as SHA-1.
    pub(crate) fn from_name(name: &[u8]) -> Option<Self> {
        let name = name.to_ascii_uppercase();
        Some(match &name[..] {
            b"SHA256" | b"SHA-256" | b"SHA2-256" | b"2.16.840.1.101.3.4.2.1" => Self::Sha256,
            b"SHA384" | b"SHA-384" | b"SHA2-384" | b"2.16.840.1.101.3.4.2.2" => Self::Sha384,
            b"SHA512" | b"SHA-512" | b"SHA2-512" | b"2.16.840.1.101.3.4.2.3" => Self::Sha512,
            _ => return None,
        })
    }

    /// The name OpenSSL gives the hash.
    pub(crate) fn name(self) -> &'static CStr {
        match self {
            Self::Sha256 => c"SHA2-256",
            Self::Sha384 => c"SHA2-384",
            Self::Sha512 => c"SHA2-512",
        }
    }

    pub(crate) fn len(self) -> usize {
        match self {
            Self::Sha256 => 32,
            Self::Sha384 => 48,
            Self::Sha512 => 64,
        }
    }

    pub(crate) fn digest(self) -> &'static digest::Algorithm {
        match self {
            Self::Sha256 => &SHA256,
            Self::Sha384 => &SHA384,
            Self::Sha512 => &SHA512,
        }
    }

    /// The DER `AlgorithmIdentifier` of ECDSA with the hash (RFC 5758):
    /// `ecdsa-with-SHA256` and its kin, with no parameters.
    pub(crate) fn algorithm_id(self) -> [u8; 12] {
        let last = match self {
            Self::Sha256 => 2,
            Self::Sha384 => 3,
            Self::Sha512 => 4,
        };
        [
            0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, last,
        ]
    }
}

impl Curve {
    /// The curve named by `group`, by its short name or NIST name.
    pub(crate) fn from_name(name: &[u8]) -> Option<Self> {
        // The names OpenSSL's default provider resolves (`ossl_ec_curve_name2nid`
        // in `crypto/evp/ec_support.c`): it folds case for its short names, and
        // compares NIST names exactly.
        Some(match name {
            b"P-256" => Self::P256,
            b"P-384" => Self::P384,
            b"P-521" => Self::P521,
            _ if name.eq_ignore_ascii_case(b"prime256v1") => Self::P256,
            _ if name.eq_ignore_ascii_case(b"secp384r1") => Self::P384,
            _ if name.eq_ignore_ascii_case(b"secp521r1") => Self::P521,
            _ => return None,
        })
    }

    /// The curve's name as OpenSSL's default provider exports it.
    pub(crate) fn name(self) -> &'static CStr {
        match self {
            Self::P256 => c"prime256v1",
            Self::P384 => c"secp384r1",
            Self::P521 => c"secp521r1",
        }
    }

    /// The bit length of the group order, which `bits` reports.
    pub(crate) fn bits(self) -> c_int {
        match self {
            Self::P256 => 256,
            Self::P384 => 384,
            Self::P521 => 521,
        }
    }

    pub(crate) fn security_bits(self) -> c_int {
        match self {
            Self::P256 => 128,
            Self::P384 => 192,
            Self::P521 => 256,
        }
    }

    /// The length of a scalar, and of an ECDH secret.
    pub(crate) fn scalar_len(self) -> usize {
        match self {
            Self::P256 => 32,
            Self::P384 => 48,
            Self::P521 => 66,
        }
    }

    /// The longest DER signature, which `max-size` reports as OpenSSL's
    /// `ECDSA_size` does (`tests/ec.rs` compares them).
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "scalar_len is at most P-521's 66 bytes"
    )]
    pub(crate) fn max_signature_len(self) -> usize {
        // A `SEQUENCE` of two `INTEGER`s below the order, each with a sign
        // byte unless the order's top byte leaves its high bit clear, as
        // P-521's 0x01 does.
        let sign = match self {
            Self::P256 | Self::P384 => 1,
            Self::P521 => 0,
        };
        let content = 2 * (2 + self.scalar_len() + sign);
        let header = if content < 128 { 2 } else { 3 };
        header + content
    }

    /// The hash rind signs the curve's ECDSA with.
    pub(crate) fn own_hash(self) -> Hash {
        match self {
            Self::P256 => Hash::Sha256,
            Self::P384 => Hash::Sha384,
            Self::P521 => Hash::Sha512,
        }
    }

    fn agreement(self) -> &'static agreement::Algorithm {
        match self {
            Self::P256 => &ECDH_P256,
            Self::P384 => &ECDH_P384,
            Self::P521 => &ECDH_P521,
        }
    }

    fn signing(self) -> &'static ecdsa::SigningAlgorithm {
        match self {
            Self::P256 => &sign::P256_SHA256_ASN1,
            Self::P384 => &sign::P384_SHA384_ASN1,
            Self::P521 => &sign::P521_SHA512_ASN1,
        }
    }

    /// The algorithm that verifies the curve's signatures, over its own
    /// hash; `verify_digest` takes the others.
    fn verifying(self) -> &'static ecdsa::VerificationAlgorithm {
        match self {
            Self::P256 => &verify::P256_SHA256_ASN1,
            Self::P384 => &verify::P384_SHA384_ASN1,
            Self::P521 => &verify::P521_SHA512_ASN1,
        }
    }
}

/// Zeroes every byte of `value`, with writes the compiler keeps.
///
/// # Safety
///
/// `value` holds no live field that needs its destructor, and no field of it
/// is read or dropped as a typed value after the wipe.
pub(crate) unsafe fn wipe<T>(value: &mut T) {
    let bytes = (value as *mut T).cast::<u8>();
    for i in 0..size_of::<T>() {
        // SAFETY: `bytes` is `value`'s own memory.
        unsafe { core::ptr::write_volatile(bytes.add(i), 0) };
    }
}

/// A private key, which wipes its whole value on drop: the key pair that
/// signs, and the key that agrees, which is made the first time one agrees.
pub(crate) struct Private {
    sign: ManuallyDrop<KeyPair>,
    agree: ManuallyDrop<OnceLock<Option<agreement::PrivateKey>>>,
}

impl Private {
    /// Loads a private key from its scalar, which must be the curve's length.
    /// The public key it computes is returned beside it.
    fn from_scalar(curve: Curve, scalar: &[u8]) -> Result<Self, rind::Error> {
        let agree = agreement::PrivateKey::from_scalar(curve.agreement(), scalar)?;
        let sign = KeyPair::from_scalar_and_public_key(
            curve.signing(),
            scalar,
            agree.public_key().as_ref(),
        )?;
        let cell = OnceLock::new();
        let _ = cell.set(Some(agree));
        Ok(Self {
            sign: ManuallyDrop::new(sign),
            agree: ManuallyDrop::new(cell),
        })
    }

    /// Derives a key from `ikm` as RFC 9180's `DeriveKeyPair` does, which
    /// OpenSSL's default provider takes only at the curve's scalar length or
    /// longer.
    fn derive(curve: Curve, ikm: &[u8]) -> Result<Self, Failure> {
        if ikm.len() < curve.scalar_len() {
            return Err(Failure::invalid(
                "dhkem-ikm must hold at least the curve's scalar length",
            ));
        }
        let kem = match curve {
            Curve::P256 => &hpke::DHKEM_P256_HKDF_SHA256,
            Curve::P384 => &hpke::DHKEM_P384_HKDF_SHA384,
            Curve::P521 => &hpke::DHKEM_P521_HKDF_SHA512,
        };
        let derived = hpke::PrivateKey::derive(kem, ikm)?;
        Ok(Self::from_scalar(curve, derived.to_bytes().as_ref())?)
    }

    fn generate(curve: Curve) -> Result<Self, rind::Error> {
        Ok(Self {
            sign: ManuallyDrop::new(KeyPair::generate(curve.signing())?),
            agree: ManuallyDrop::new(OnceLock::new()),
        })
    }

    /// The uncompressed public point.
    fn point(&self) -> &[u8] {
        self.sign.public_key().as_ref()
    }

    /// The scalar, which wipes itself.
    fn scalar(&self) -> ecdsa::Scalar {
        self.sign.to_scalar()
    }

    pub(crate) fn sign_digest(
        &self,
        digest: &digest::Digest,
    ) -> Result<ecdsa::Signature, rind::Error> {
        self.sign.sign_digest(digest)
    }

    /// The key that agrees, which costs a scalar multiplication the first
    /// time.
    pub(crate) fn agree(&self, curve: Curve) -> Result<&agreement::PrivateKey, rind::Error> {
        self.agree
            .get_or_init(|| {
                agreement::PrivateKey::from_scalar(curve.agreement(), self.scalar().as_ref()).ok()
            })
            .as_ref()
            .ok_or(rind::Error::Fault)
    }
}

impl Drop for Private {
    fn drop(&mut self) {
        // SAFETY: each field is dropped once, here, and the wipe that follows
        // only writes `self`'s own bytes, which nothing reads after. A key
        // pair, and an unset or dropped cell, are valid as zero.
        unsafe {
            ManuallyDrop::drop(&mut self.sign);
            ManuallyDrop::drop(&mut self.agree);
            wipe(self);
        }
    }
}

/// A public key alone, wiped whole on drop with its parsed verifier.
pub(crate) struct Public {
    point: [u8; Self::MAX_LEN],
    len: usize,
    verifier: ManuallyDrop<OnceLock<Option<ecdsa::PublicKey>>>,
}

impl Public {
    /// P-521's uncompressed point.
    const MAX_LEN: usize = 133;

    /// Parses a peer's point, uncompressed, compressed, or hybrid as OpenSSL
    /// reads it, refusing one off the curve.
    fn new(curve: Curve, encoded: &[u8]) -> Result<Self, rind::Error> {
        let parsed = agreement::PublicKey::new(curve.agreement(), encoded)?;
        let mut public = Self {
            point: [0; Self::MAX_LEN],
            len: parsed.as_ref().len(),
            verifier: ManuallyDrop::new(OnceLock::new()),
        };
        #[expect(
            clippy::indexing_slicing,
            reason = "a parsed point is at most P-521's uncompressed MAX_LEN bytes"
        )]
        public.point[..public.len].copy_from_slice(parsed.as_ref());
        Ok(public)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "new sets len to a parsed point's, at most MAX_LEN"
    )]
    fn point(&self) -> &[u8] {
        &self.point[..self.len]
    }

    /// The verifier for the curve's own hash, parsed the first time.
    pub(crate) fn verifier(&self, curve: Curve) -> Option<&ecdsa::PublicKey> {
        self.verifier
            .get_or_init(|| ecdsa::PublicKey::new(curve.verifying(), self.point()).ok())
            .as_ref()
    }
}

impl Drop for Public {
    fn drop(&mut self) {
        // SAFETY: as for `Private`'s.
        unsafe {
            ManuallyDrop::drop(&mut self.verifier);
            wipe(self);
        }
    }
}

/// What a key holds.
#[allow(
    clippy::large_enum_variant,
    reason = "a key is made once and shared, so the size difference between its variants costs nothing worth a box"
)]
pub(crate) enum Material {
    Public(Public),
    Private(Private),
}

/// A key on one of the curves.
pub(crate) struct Key {
    pub(crate) curve: Curve,
    pub(crate) material: Material,
}

impl Key {
    /// The uncompressed public point.
    pub(crate) fn point(&self) -> &[u8] {
        match &self.material {
            Material::Public(public) => public.point(),
            Material::Private(private) => private.point(),
        }
    }

    pub(crate) fn private(&self) -> Option<&Private> {
        match &self.material {
            Material::Public(_) => None,
            Material::Private(private) => Some(private),
        }
    }

    /// The verifier for the curve's own hash, or none if rind refuses the
    /// point.
    pub(crate) fn verifier(&self) -> Option<&ecdsa::PublicKey> {
        match &self.material {
            Material::Public(public) => public.verifier(self.curve),
            Material::Private(private) => Some(private.sign.public_key()),
        }
    }
}

/// Why a key object that moved here fails each use.
enum Refusal {
    /// A private key whose public key is not its own.
    Mismatched,
    /// A key rind cannot back: another curve, explicit parameters, or a
    /// point format rind does not write.
    Unsupported(String),
}

impl Refusal {
    fn failure(&self) -> Failure {
        match self {
            Self::Mismatched => Failure::Raise(
                Reason::KeyRejected,
                "the public key is not the private key's".into(),
            ),
            Self::Unsupported(detail) => Failure::unsupported(detail),
        }
    }
}

/// What a key object holds.
enum Held {
    /// No key, until one is generated or imported.
    Empty,
    Key(Arc<Key>),
    Refused(Refusal),
}

/// The key object OpenSSL holds: a curve, if one is set, and a key on it
/// once one is generated or imported.
///
/// Operations hold the key itself, so they run on the key they began with
/// even if an import replaces it.
#[repr(C)]
pub(crate) struct KeyData {
    // First, so a pointer to any key object reads it.
    tag: u8,
    pub(crate) provider: Arc<Provider>,
    curve: Option<Curve>,
    held: Held,
    /// Whether the key's public point is written compressed, as its
    /// `point-format` asks; it changes only the encoding.
    compressed: bool,
}

impl KeyData {
    fn boxed(
        provider: Arc<Provider>,
        curve: Option<Curve>,
        held: Held,
        compressed: bool,
    ) -> *mut c_void {
        Box::into_raw(Box::new(Self {
            tag: TAG,
            provider,
            curve,
            held,
            compressed,
        }))
        .cast()
    }

    /// The `point-format` the key is written in.
    fn point_format(&self) -> &'static CStr {
        match self.compressed {
            true => c"compressed",
            false => c"uncompressed",
        }
    }

    /// `point`, an uncompressed point, as the key writes it: SEC 1's
    /// compressed form is the x coordinate behind the parity of y.
    fn encode(&self, point: &[u8]) -> Vec<u8> {
        match (self.compressed, point.split_first()) {
            (true, Some((_, xy))) => {
                let (x, y) = xy.split_at(xy.len() / 2);
                let parity = y.last().map_or(0, |last| last & 1);
                [&[0x02 | parity][..], x].concat()
            }
            _ => point.to_vec(),
        }
    }

    /// The key a query reads, which finds none in a refused key.
    pub(crate) fn key(&self) -> Option<&Key> {
        match &self.held {
            Held::Key(key) => Some(key),
            Held::Empty | Held::Refused(_) => None,
        }
    }

    /// The key an operation runs on, or why there is none.
    pub(crate) fn operand(&self) -> Result<Arc<Key>, Failure> {
        match &self.held {
            Held::Key(key) => Ok(key.clone()),
            Held::Empty => Err(Failure::invalid("no key is set")),
            Held::Refused(refusal) => Err(refusal.failure()),
        }
    }

    /// The key object OpenSSL passes, or `None` if it is null or of another
    /// kind.
    ///
    /// # Safety
    ///
    /// `keydata` is null or a key object of this provider's that OpenSSL has
    /// not freed, and no one mutates it for `'a`.
    pub(crate) unsafe fn from_ptr<'a>(keydata: *const c_void) -> Option<&'a Self> {
        // SAFETY: every key object starts with its tag, per the caller.
        if keydata.is_null() || unsafe { *keydata.cast::<u8>() } != TAG {
            return None;
        }
        // SAFETY: the tag says it is a `KeyData`.
        Some(unsafe { &*keydata.cast::<Self>() })
    }

    /// As [`Self::from_ptr`], to mutate.
    ///
    /// # Safety
    ///
    /// As for [`Self::from_ptr`], and no one else reads it for `'a`.
    unsafe fn from_mut_ptr<'a>(keydata: *mut c_void) -> Option<&'a mut Self> {
        // SAFETY: as for `from_ptr`.
        if keydata.is_null() || unsafe { *keydata.cast::<u8>() } != TAG {
            return None;
        }
        // SAFETY: the tag says it is a `KeyData`, which the caller lends.
        Some(unsafe { &mut *keydata.cast::<Self>() })
    }
}

/// A key generation in progress.
struct Gen {
    provider: Arc<Provider>,
    selection: c_int,
    curve: Option<Curve>,
    /// RFC 9180's `DeriveKeyPair` input, as `OSSL_HPKE_keygen` gives it,
    /// which wipes itself.
    ikm: Option<Zeroizing<Vec<u8>>>,
}

pub(crate) static KEYMGMT: [Dispatch; 22] = {
    use crate::ffi::*;
    [
        entry!(KEYMGMT_NEW, new, KeymgmtNew),
        entry!(KEYMGMT_FREE, free, KeymgmtFree),
        entry!(KEYMGMT_GET_PARAMS, get_params, KeymgmtGetParams),
        entry!(
            KEYMGMT_GETTABLE_PARAMS,
            gettable_params,
            KeymgmtGettableParams
        ),
        entry!(KEYMGMT_SET_PARAMS, set_params, KeymgmtSetParams),
        entry!(
            KEYMGMT_SETTABLE_PARAMS,
            settable_params,
            KeymgmtSettableParams
        ),
        entry!(KEYMGMT_HAS, has, KeymgmtHas),
        entry!(KEYMGMT_MATCH, matches, KeymgmtMatch),
        entry!(KEYMGMT_VALIDATE, validate, KeymgmtValidate),
        entry!(KEYMGMT_IMPORT, import, KeymgmtImport),
        entry!(KEYMGMT_IMPORT_TYPES, types, KeymgmtTypes),
        entry!(KEYMGMT_EXPORT, export, KeymgmtExport),
        entry!(KEYMGMT_EXPORT_TYPES, types, KeymgmtTypes),
        entry!(KEYMGMT_GEN_INIT, gen_init, KeymgmtGenInit),
        entry!(
            KEYMGMT_GEN_SET_TEMPLATE,
            gen_set_template,
            KeymgmtGenSetTemplate
        ),
        entry!(KEYMGMT_GEN_SET_PARAMS, gen_set_params, KeymgmtGenSetParams),
        entry!(
            KEYMGMT_GEN_SETTABLE_PARAMS,
            gen_settable_params,
            KeymgmtGenSettableParams
        ),
        entry!(KEYMGMT_GEN, generate, KeymgmtGen),
        entry!(KEYMGMT_GEN_CLEANUP, gen_cleanup, KeymgmtGenCleanup),
        entry!(KEYMGMT_DUP, dup, KeymgmtDup),
        entry!(
            KEYMGMT_QUERY_OPERATION_NAME,
            query_operation_name,
            KeymgmtQueryOperationName
        ),
        Dispatch::END,
    ]
};

unsafe extern "C" fn new(provctx: *mut c_void) -> *mut c_void {
    // SAFETY: OpenSSL passes the provider's context.
    let provider = unsafe { Provider::from_context(provctx) };
    KeyData::boxed(provider, None, Held::Empty, false)
}

pub(crate) unsafe extern "C" fn free(keydata: *mut c_void) {
    // SAFETY: OpenSSL frees a key object it holds, which no one uses after.
    if unsafe { KeyData::from_ptr(keydata) }.is_some() {
        // SAFETY: as above; `new`, `generate`, or `dup` boxed it.
        drop(unsafe { Box::from_raw(keydata.cast::<KeyData>()) });
    }
}

/// The operations OpenSSL's `EC` key type is fetched for, under the names
/// rind registers them: `ECDSA` and `ECDH`.
unsafe extern "C" fn query_operation_name(operation: c_int) -> *const c_char {
    match operation {
        OP_SIGNATURE => c"ECDSA".as_ptr(),
        OP_KEYEXCH => c"ECDH".as_ptr(),
        _ => core::ptr::null(),
    }
}

unsafe extern "C" fn has(keydata: *const c_void, selection: c_int) -> c_int {
    // SAFETY: OpenSSL passes a key object it holds.
    let Some(data) = (unsafe { KeyData::from_ptr(keydata) }) else {
        return 0;
    };
    let key = data.key();
    let domain = selection & SELECT_DOMAIN_PARAMETERS == 0 || data.curve.is_some();
    let public = selection & SELECT_PUBLIC_KEY == 0 || key.is_some();
    let private = selection & SELECT_PRIVATE_KEY == 0 || key.and_then(Key::private).is_some();
    (domain && public && private).into()
}

unsafe extern "C" fn matches(
    keydata1: *const c_void,
    keydata2: *const c_void,
    selection: c_int,
) -> c_int {
    // SAFETY: OpenSSL passes key objects it holds.
    let (Some(a), Some(b)) =
        (unsafe { (KeyData::from_ptr(keydata1), KeyData::from_ptr(keydata2)) })
    else {
        return 0;
    };
    equal(a, b, selection).into()
}

/// Whether two key objects match on `selection`: the same curve when
/// parameters are asked for, then the public keys when both are asked for
/// and present, else the private keys, as OpenSSL's do.
fn equal(a: &KeyData, b: &KeyData, selection: c_int) -> bool {
    if selection & SELECT_DOMAIN_PARAMETERS != 0 && (a.curve.is_none() || a.curve != b.curve) {
        return false;
    }
    if selection & SELECT_KEYPAIR == 0 {
        return true;
    }
    let (a, b) = (a.key(), b.key());
    let equal = match (a, b) {
        (Some(a), Some(b)) if selection & SELECT_PUBLIC_KEY != 0 => {
            Some(a.curve == b.curve && a.point() == b.point())
        }
        _ if selection & SELECT_PRIVATE_KEY != 0 => {
            match (a.and_then(Key::private), b.and_then(Key::private)) {
                (Some(x), Some(y)) => Some(
                    rind::constant_time::verify(x.scalar().as_ref(), y.scalar().as_ref()).is_ok(),
                ),
                _ => None,
            }
        }
        _ => None,
    };
    equal == Some(true)
}

unsafe extern "C" fn validate(
    keydata: *const c_void,
    selection: c_int,
    _checktype: c_int,
) -> c_int {
    // SAFETY: OpenSSL passes a key object it holds.
    let Some(data) = (unsafe { KeyData::from_ptr(keydata) }) else {
        return 0;
    };
    if let Held::Refused(refusal) = &data.held {
        return data.provider.status(Err(refusal.failure()));
    }
    // A private key's public key is the one rind computed or checked when it
    // loaded the key, and a public key is on its curve, so a key is always
    // consistent.
    // SAFETY: as above.
    unsafe { has(keydata, selection) }
}

/// The parameters a key moves by, with the group and encodings.
static DOMAIN_TYPES: [Param; 4] = [
    Param::describe(Some(c"group"), UTF8_STRING, 0),
    Param::describe(Some(c"encoding"), UTF8_STRING, 0),
    Param::describe(Some(c"point-format"), UTF8_STRING, 0),
    Param::END,
];
static PUBLIC_TYPES: [Param; 5] = [
    Param::describe(Some(c"group"), UTF8_STRING, 0),
    Param::describe(Some(c"encoding"), UTF8_STRING, 0),
    Param::describe(Some(c"point-format"), UTF8_STRING, 0),
    Param::describe(Some(c"pub"), OCTET_STRING, 0),
    Param::END,
];
static PRIVATE_TYPES: [Param; 6] = [
    Param::describe(Some(c"group"), UTF8_STRING, 0),
    Param::describe(Some(c"encoding"), UTF8_STRING, 0),
    Param::describe(Some(c"point-format"), UTF8_STRING, 0),
    Param::describe(Some(c"pub"), OCTET_STRING, 0),
    Param::describe(Some(c"priv"), UNSIGNED_INTEGER, 0),
    Param::END,
];

unsafe extern "C" fn types(selection: c_int) -> *const Param {
    if selection & SELECT_PRIVATE_KEY != 0 {
        PRIVATE_TYPES.as_ptr()
    } else if selection & SELECT_PUBLIC_KEY != 0 {
        PUBLIC_TYPES.as_ptr()
    } else if selection & SELECT_DOMAIN_PARAMETERS != 0 {
        DOMAIN_TYPES.as_ptr()
    } else {
        core::ptr::null()
    }
}

/// The parameters that give a key explicit domain parameters, which rind
/// does not back.
const EXPLICIT: [&CStr; 6] = [c"p", c"a", c"b", c"order", c"generator", c"field-type"];

/// Checks the encoding a key arrives with: a named curve.
fn check_encodings(params: Params<'_>) -> Result<(), Refusal> {
    if let Some(name) = EXPLICIT.iter().find(|name| params.find(name).is_some()) {
        return Err(Refusal::Unsupported(format!(
            "rind backs only named curves, not explicit domain parameters ({name:?} is given)"
        )));
    }
    if let Some(encoding) = params.find(c"encoding")
        && !encoding
            .utf8()
            .is_some_and(|name| name.eq_ignore_ascii_case(b"named_curve"))
    {
        return Err(Refusal::Unsupported(
            "rind backs only named curves, not explicit domain parameters".into(),
        ));
    }
    Ok(())
}

/// The `point-format` `params` ask for, if any: `true` for compressed.
fn point_format(params: Params<'_>) -> Result<Option<bool>, Refusal> {
    let Some(format) = params.find(c"point-format") else {
        return Ok(None);
    };
    // OpenSSL matches the names without regard to case.
    match format.utf8() {
        Some(name) if name.eq_ignore_ascii_case(b"uncompressed") => Ok(Some(false)),
        Some(name) if name.eq_ignore_ascii_case(b"compressed") => Ok(Some(true)),
        _ => Err(Refusal::Unsupported(
            "rind writes uncompressed and compressed points, not hybrid ones".into(),
        )),
    }
}

/// The curve `params` name, if any: `Ok(None)` if none, and a refusal if it
/// is one rind does not back. An import takes the name through a pointer too,
/// as OpenSSL's `group_new_from_name` does; key generation's
/// `ec_gen_set_params` takes only an inline string.
fn group(params: Params<'_>, import: bool) -> Result<Option<Curve>, Refusal> {
    let Some(group) = params.find(c"group") else {
        return Ok(None);
    };
    let name = if import {
        group.name_within(usize::MAX)
    } else {
        group.utf8()
    };
    let name = name
        .ok_or_else(|| Refusal::Unsupported("the group must be a UTF-8 string".into()))?;
    match Curve::from_name(name) {
        Some(curve) => Ok(Some(curve)),
        None => Err(Refusal::Unsupported(format!(
            "rind backs only P-256, P-384, and P-521, not {:?}",
            String::from_utf8_lossy(name)
        ))),
    }
}

/// The short names in `curve_list` of OpenSSL's `crypto/evp/ec_support.c`,
/// which `ossl_ec_curve_name2nid` matches without regard to case. The table is
/// the same in OpenSSL 3.0, 3.5, and master, so one list serves them all.
const OPENSSL_CURVE_NAMES: [&str; 82] = [
    "secp112r1",
    "secp112r2",
    "secp128r1",
    "secp128r2",
    "secp160k1",
    "secp160r1",
    "secp160r2",
    "secp192k1",
    "secp224k1",
    "secp224r1",
    "secp256k1",
    "secp384r1",
    "secp521r1",
    "prime192v1",
    "prime192v2",
    "prime192v3",
    "prime239v1",
    "prime239v2",
    "prime239v3",
    "prime256v1",
    "sect113r1",
    "sect113r2",
    "sect131r1",
    "sect131r2",
    "sect163k1",
    "sect163r1",
    "sect163r2",
    "sect193r1",
    "sect193r2",
    "sect233k1",
    "sect233r1",
    "sect239k1",
    "sect283k1",
    "sect283r1",
    "sect409k1",
    "sect409r1",
    "sect571k1",
    "sect571r1",
    "c2pnb163v1",
    "c2pnb163v2",
    "c2pnb163v3",
    "c2pnb176v1",
    "c2tnb191v1",
    "c2tnb191v2",
    "c2tnb191v3",
    "c2pnb208w1",
    "c2tnb239v1",
    "c2tnb239v2",
    "c2tnb239v3",
    "c2pnb272w1",
    "c2pnb304w1",
    "c2tnb359v1",
    "c2pnb368w1",
    "c2tnb431r1",
    "wap-wsg-idm-ecid-wtls1",
    "wap-wsg-idm-ecid-wtls3",
    "wap-wsg-idm-ecid-wtls4",
    "wap-wsg-idm-ecid-wtls5",
    "wap-wsg-idm-ecid-wtls6",
    "wap-wsg-idm-ecid-wtls7",
    "wap-wsg-idm-ecid-wtls8",
    "wap-wsg-idm-ecid-wtls9",
    "wap-wsg-idm-ecid-wtls10",
    "wap-wsg-idm-ecid-wtls11",
    "wap-wsg-idm-ecid-wtls12",
    "Oakley-EC2N-3",
    "Oakley-EC2N-4",
    "brainpoolP160r1",
    "brainpoolP160t1",
    "brainpoolP192r1",
    "brainpoolP192t1",
    "brainpoolP224r1",
    "brainpoolP224t1",
    "brainpoolP256r1",
    "brainpoolP256t1",
    "brainpoolP320r1",
    "brainpoolP320t1",
    "brainpoolP384r1",
    "brainpoolP384t1",
    "brainpoolP512r1",
    "brainpoolP512t1",
    "SM2",
];

/// The names in that file's `nist_curves`, which it matches exactly.
const OPENSSL_NIST_NAMES: [&str; 15] = [
    "B-163", "B-233", "B-283", "B-409", "B-571", "K-163", "K-233", "K-283", "K-409", "K-571",
    "P-192", "P-224", "P-256", "P-384", "P-521",
];

/// The length of the longest name in the two tables above.
const LONGEST_CURVE_NAME: usize = 23;

/// Whether OpenSSL resolves `name` to a curve, one of rind's or not.
fn openssl_names_curve(name: &[u8]) -> bool {
    OPENSSL_NIST_NAMES
        .iter()
        .any(|nist| nist.as_bytes() == name)
        || OPENSSL_CURVE_NAMES
            .iter()
            .any(|short| short.as_bytes().eq_ignore_ascii_case(name))
}

/// The failure OpenSSL's default provider gives an import whose `group` names
/// no curve it resolves. It reads the group before anything else can defer a
/// refusal, so `group=foo` fails with `point-format=hybrid` too. A name it
/// resolves but rind cannot back, such as `secp256k1`, is not one: that key
/// imports and fails every use with rind's error.
fn unknown_group(params: Params<'_>) -> Option<Failure> {
    let name = params.find(c"group")?.name_within(LONGEST_CURVE_NAME)?;
    // The name is not echoed: it is the caller's and can be any length.
    (!openssl_names_curve(name)).then(|| Failure::invalid("the group names no curve"))
}

unsafe extern "C" fn import(keydata: *mut c_void, selection: c_int, params: *const Param) -> c_int {
    // SAFETY: OpenSSL imports into a key object it holds, and passes an
    // array.
    let (Some(data), params) = (unsafe { KeyData::from_mut_ptr(keydata) }, unsafe {
        Params::new(params)
    }) else {
        return 0;
    };
    if selection & (SELECT_KEYPAIR | SELECT_DOMAIN_PARAMETERS) == 0 {
        return 0;
    }
    if let Some(failure) = unknown_group(params) {
        return data.provider.status(Err(failure));
    }
    // A key rind cannot back imports, so that its every use fails with
    // rind's error: OpenSSL moves a key here from another provider before
    // each use, and runs the use on that provider when the move fails.
    let loaded = point_format(params)
        .map_err(Loading::Refused)
        .and_then(|format| Ok((load(data.curve, selection, params)?, format)));
    let result = match loaded {
        Ok(((curve, held), format)) => {
            data.curve = curve;
            data.held = held;
            if let Some(compressed) = format {
                data.compressed = compressed;
            }
            Ok(())
        }
        Err(Loading::Refused(refusal)) => {
            // Its curve is no curve of rind's, whatever the key held before.
            data.curve = None;
            data.held = Held::Refused(refusal);
            Ok(())
        }
        Err(Loading::Failed(failure)) => Err(failure),
    };
    data.provider.status(result)
}

/// Why a key did not load.
enum Loading {
    /// It loads as a key that fails every use.
    Refused(Refusal),
    /// The import itself fails.
    Failed(Failure),
}

impl From<Refusal> for Loading {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<Failure> for Loading {
    fn from(failure: Failure) -> Self {
        Self::Failed(failure)
    }
}

impl From<rind::Error> for Loading {
    fn from(error: rind::Error) -> Self {
        Self::Failed(error.into())
    }
}

/// The curve and key `params` hold for `selection`, on `current`'s curve if
/// they name none.
fn load(
    current: Option<Curve>,
    selection: c_int,
    params: Params<'_>,
) -> Result<(Option<Curve>, Held), Loading> {
    check_encodings(params)?;
    let curve = group(params, true)?.or(current);
    if selection & SELECT_KEYPAIR == 0 {
        return Ok((curve, Held::Empty));
    }
    let Some(curve) = curve else {
        return Err(Failure::invalid("the key has no group").into());
    };
    let public = params
        .find(c"pub")
        .map(|param| {
            param
                .octets()
                .ok_or_else(|| Failure::invalid("pub must be an octet string"))
        })
        .transpose()?;
    let private = match selection & SELECT_PRIVATE_KEY {
        0 => None,
        _ => params
            .find(c"priv")
            .map(|param| -> Result<Private, Loading> {
                // The scalar, big-endian and padded to the curve's length.
                let mut scalar = [0u8; 66];
                #[expect(
                    clippy::indexing_slicing,
                    reason = "scalar_len is at most P-521's 66 bytes"
                )]
                let scalar = &mut scalar[..curve.scalar_len()];
                match param.unsigned_be(scalar) {
                    None => Err(Failure::invalid("priv must be an unsigned integer").into()),
                    Some(false) => {
                        Err(Failure::invalid("priv is longer than the curve's order").into())
                    }
                    Some(true) => Ok(Private::from_scalar(curve, scalar)?),
                }
            })
            .transpose()?,
    };
    let key = match (private, public) {
        (Some(private), public) => {
            if let Some(public) = public {
                // The same point, whichever way it is encoded. One rind
                // refuses, such as the point at infinity, is no point of the
                // private key's, and the key must not run elsewhere either.
                let matches = agreement::PublicKey::new(curve.agreement(), public)
                    .is_ok_and(|given| given.as_ref() == private.point());
                if !matches {
                    return Ok((Some(curve), Held::Refused(Refusal::Mismatched)));
                }
            }
            Material::Private(private)
        }
        (None, Some(public)) => Material::Public(Public::new(curve, public)?),
        (None, None) => return Err(Failure::invalid("neither pub nor priv is given").into()),
    };
    Ok((
        Some(curve),
        Held::Key(Arc::new(Key {
            curve,
            material: key,
        })),
    ))
}

unsafe extern "C" fn export(
    keydata: *mut c_void,
    selection: c_int,
    callback: Option<Callback>,
    arg: *mut c_void,
) -> c_int {
    // SAFETY: OpenSSL exports a key object it holds.
    let (Some(data), Some(callback)) = (unsafe { KeyData::from_ptr(keydata) }, callback) else {
        return 0;
    };
    if let Held::Refused(refusal) = &data.held {
        return data.provider.status(Err(refusal.failure()));
    }
    if selection & (SELECT_KEYPAIR | SELECT_DOMAIN_PARAMETERS) == 0 {
        return 0;
    }
    let Some(curve) = data.curve else {
        return 0;
    };
    // A private key moves only with its public key, as OpenSSL's default
    // provider exports one.
    if selection & SELECT_PRIVATE_KEY != 0 && selection & SELECT_PUBLIC_KEY == 0 {
        return 0;
    }
    let key = data.key();
    if selection & SELECT_KEYPAIR != 0 && key.is_none() {
        return 0;
    }
    let text = |key: &'static CStr, value: &'static CStr| Param {
        key: key.as_ptr(),
        data_type: UTF8_STRING,
        data: value.as_ptr().cast_mut().cast(),
        data_size: value.to_bytes().len(),
        return_size: UNMODIFIED,
    };
    let mut params = vec![
        text(c"group", curve.name()),
        text(c"encoding", c"named_curve"),
        text(c"point-format", data.point_format()),
    ];
    let public = key
        .filter(|_| selection & SELECT_PUBLIC_KEY != 0)
        .map(|key| data.encode(key.point()));
    if let Some(public) = &public {
        params.push(Param::value(
            c"pub",
            OCTET_STRING,
            public.as_ptr().cast(),
            public.len(),
        ));
    }
    // A public key moves without the private half it lacks.
    let _private = if selection & SELECT_PRIVATE_KEY != 0
        && let Some(key) = key.and_then(Key::private)
    {
        let scalar = key.scalar();
        let Some(mut native) = data.provider.secure_copy(scalar.as_ref()) else {
            return 0;
        };
        if cfg!(target_endian = "little") {
            native.as_mut_slice().reverse();
        }
        params.push(native.param(c"priv", UNSIGNED_INTEGER));
        Some(native)
    } else {
        None
    };
    params.push(Param::END);
    // SAFETY: the callback is OpenSSL's, and takes the terminated array.
    unsafe { callback(params.as_ptr(), arg) }
}

static GETTABLE: [Param; 14] = [
    Param::describe(Some(c"bits"), INTEGER, size_of::<c_int>()),
    Param::describe(Some(c"security-bits"), INTEGER, size_of::<c_int>()),
    Param::describe(Some(c"max-size"), INTEGER, size_of::<c_int>()),
    Param::describe(Some(c"security-category"), INTEGER, size_of::<c_int>()),
    Param::describe(Some(c"default-digest"), UTF8_STRING, 0),
    Param::describe(Some(c"group"), UTF8_STRING, 0),
    Param::describe(Some(c"encoding"), UTF8_STRING, 0),
    Param::describe(Some(c"point-format"), UTF8_STRING, 0),
    Param::describe(Some(c"use-cofactor-flag"), INTEGER, size_of::<c_int>()),
    Param::describe(Some(c"decoded-from-explicit"), INTEGER, size_of::<c_int>()),
    Param::describe(Some(c"encoded-pub-key"), OCTET_STRING, 0),
    Param::describe(Some(c"pub"), OCTET_STRING, 0),
    Param::describe(Some(c"priv"), UNSIGNED_INTEGER, 0),
    Param::END,
];

unsafe extern "C" fn get_params(keydata: *mut c_void, params: *mut Param) -> c_int {
    // SAFETY: OpenSSL passes a key object it holds and a writable array.
    let (Some(data), mut params) = (unsafe { KeyData::from_ptr(keydata) }, unsafe {
        ParamsMut::new(params)
    }) else {
        return 0;
    };
    if let Some(curve) = data.curve {
        let sizes = [
            (c"bits", curve.bits()),
            (c"security-bits", curve.security_bits()),
            (c"max-size", curve.max_signature_len() as c_int),
            (c"security-category", 0),
            (c"use-cofactor-flag", 0),
            (c"decoded-from-explicit", 0),
        ];
        for (name, value) in sizes {
            if let Some(param) = params.find(name)
                && !param.set_int(value)
            {
                return 0;
            }
        }
        // The hash rind signs the curve with, since it signs with no other:
        // a signature that names none uses this, where OpenSSL's default
        // provider uses SHA-256 on every curve.
        let texts = [
            (c"default-digest", curve.own_hash().name()),
            (c"group", curve.name()),
            (c"encoding", c"named_curve"),
            (c"point-format", data.point_format()),
        ];
        for (name, value) in texts {
            if let Some(param) = params.find(name)
                && !param.set_utf8(value)
            {
                return 0;
            }
        }
    }
    let Some(key) = data.key() else {
        return 1;
    };
    // TLS and HPKE read `encoded-pub-key`, which OpenSSL's default provider
    // writes uncompressed whatever the key's `point-format`.
    let public = data.encode(key.point());
    for (name, point) in [(c"pub", &public[..]), (c"encoded-pub-key", key.point())] {
        if let Some(param) = params.find(name)
            && !param.set_octets(point)
        {
            return 0;
        }
    }
    if let Some(private) = key.private()
        && let Some(param) = params.find(c"priv")
        && !param.set_unsigned_be(private.scalar().as_ref())
    {
        return 0;
    }
    1
}

unsafe extern "C" fn gettable_params(_provctx: *mut c_void) -> *const Param {
    GETTABLE.as_ptr()
}

static SETTABLE: [Param; 6] = [
    Param::describe(Some(c"encoded-pub-key"), OCTET_STRING, 0),
    Param::describe(Some(c"point-format"), UTF8_STRING, 0),
    Param::describe(Some(c"encoding"), UTF8_STRING, 0),
    Param::describe(Some(c"use-cofactor-flag"), INTEGER, size_of::<c_int>()),
    Param::describe(Some(c"properties"), UTF8_STRING, 0),
    Param::END,
];

unsafe extern "C" fn settable_params(_provctx: *mut c_void) -> *const Param {
    SETTABLE.as_ptr()
}

unsafe extern "C" fn set_params(keydata: *mut c_void, params: *const Param) -> c_int {
    // SAFETY: OpenSSL sets parameters on a key object it holds, and passes
    // an array.
    let (Some(data), params) = (unsafe { KeyData::from_mut_ptr(keydata) }, unsafe {
        Params::new(params)
    }) else {
        return 0;
    };
    let result = (|| {
        check_encodings(params).map_err(|refusal| refusal.failure())?;
        let format = point_format(params).map_err(|refusal| refusal.failure())?;
        // The cofactor of every curve here is 1, so the flag changes nothing.
        if let Some(param) = params.find(c"use-cofactor-flag")
            && param.int().is_none()
        {
            return Err(Failure::invalid("use-cofactor-flag must be an integer"));
        }
        // rind fetches nothing, so it has no use for a property query.
        if let Some(properties) = params.find(c"properties")
            && properties.utf8().is_none()
        {
            return Err(Failure::invalid("properties must be a UTF-8 string"));
        }
        // TLS gives a peer's key this way, into a key that holds its group.
        if let Some(param) = params.find(c"encoded-pub-key") {
            let curve = data
                .curve
                .ok_or_else(|| Failure::invalid("the key has no group"))?;
            if data.key().and_then(Key::private).is_some() {
                return Err(Failure::invalid("the key already has a private key"));
            }
            let encoded = param
                .octets()
                .ok_or_else(|| Failure::invalid("encoded-pub-key must be an octet string"))?;
            let public = Public::new(curve, encoded)?;
            data.held = Held::Key(Arc::new(Key {
                curve,
                material: Material::Public(public),
            }));
        }
        if let Some(compressed) = format {
            data.compressed = compressed;
        }
        Ok(())
    })();
    data.provider.status(result)
}

unsafe extern "C" fn gen_init(
    provctx: *mut c_void,
    selection: c_int,
    params: *const Param,
) -> *mut c_void {
    // SAFETY: OpenSSL passes the provider's context.
    let provider = unsafe { Provider::from_context(provctx) };
    let generation = Box::into_raw(Box::new(Gen {
        provider,
        selection,
        curve: None,
        ikm: None,
    }));
    // SAFETY: `generation` is the context just made, and OpenSSL passes an
    // array.
    if unsafe { gen_set_params(generation.cast(), params) } == 0 {
        // SAFETY: as above; no one else holds it.
        drop(unsafe { Box::from_raw(generation) });
        return core::ptr::null_mut();
    }
    generation.cast()
}

unsafe extern "C" fn gen_set_template(genctx: *mut c_void, template: *mut c_void) -> c_int {
    // SAFETY: OpenSSL passes the context `gen_init` made, and a key object.
    let (Some(generation), Some(template)) = (unsafe { genctx.cast::<Gen>().as_mut() }, unsafe {
        KeyData::from_ptr(template)
    }) else {
        return 0;
    };
    let result = match &template.held {
        Held::Refused(refusal) => Err(refusal.failure()),
        _ => {
            generation.curve = template.curve.or(generation.curve);
            Ok(())
        }
    };
    generation.provider.status(result)
}

unsafe extern "C" fn gen_set_params(genctx: *mut c_void, params: *const Param) -> c_int {
    // SAFETY: OpenSSL passes the context `gen_init` made, and an array.
    let (Some(generation), params) = (unsafe { genctx.cast::<Gen>().as_mut() }, unsafe {
        Params::new(params)
    }) else {
        return 0;
    };
    let result = (|| {
        check_encodings(params).map_err(|refusal| refusal.failure())?;
        // A `point-format` here sets only the domain parameters' form in
        // OpenSSL's default provider, whose generated keys write their points
        // uncompressed, as rind's do.
        point_format(params).map_err(|refusal| refusal.failure())?;
        if let Some(curve) = group(params, false).map_err(|refusal| refusal.failure())? {
            generation.curve = Some(curve);
        }
        if params
            .find(c"properties")
            .is_some_and(|properties| properties.utf8().is_none())
        {
            return Err(Failure::invalid("properties must be a UTF-8 string"));
        }
        if let Some(mode) = params.find(c"ecdh-cofactor-mode")
            && !matches!(mode.int(), Some(-1..=1))
        {
            return Err(Failure::invalid("ecdh-cofactor-mode is -1, 0, or 1"));
        }
        // An empty one fails, as OpenSSL's default provider fails it.
        if let Some(ikm) = params.find(c"dhkem-ikm") {
            let ikm = ikm
                .octets()
                .filter(|ikm| !ikm.is_empty())
                .ok_or_else(|| Failure::invalid("dhkem-ikm must be a non-empty octet string"))?;
            generation.ikm = Some(Zeroizing::new(ikm.to_vec()));
        }
        Ok(())
    })();
    generation.provider.status(result)
}

static GEN_SETTABLE: [Param; 7] = [
    Param::describe(Some(c"group"), UTF8_STRING, 0),
    Param::describe(Some(c"dhkem-ikm"), OCTET_STRING, 0),
    Param::describe(Some(c"encoding"), UTF8_STRING, 0),
    Param::describe(Some(c"point-format"), UTF8_STRING, 0),
    Param::describe(Some(c"properties"), UTF8_STRING, 0),
    Param::describe(Some(c"ecdh-cofactor-mode"), INTEGER, size_of::<c_int>()),
    Param::END,
];

unsafe extern "C" fn gen_settable_params(
    _genctx: *mut c_void,
    _provctx: *mut c_void,
) -> *const Param {
    GEN_SETTABLE.as_ptr()
}

unsafe extern "C" fn generate(
    genctx: *mut c_void,
    _callback: Option<Callback>,
    _arg: *mut c_void,
) -> *mut c_void {
    // SAFETY: OpenSSL passes the context `gen_init` made.
    let Some(generation) = (unsafe { genctx.cast::<Gen>().as_ref() }) else {
        return core::ptr::null_mut();
    };
    let provider = generation.provider.clone();
    let Some(curve) = generation.curve else {
        provider.status(Err(Failure::invalid("no group is set")));
        return core::ptr::null_mut();
    };
    // Asked for no key, as for parameters alone, it gives a key with a curve
    // and nothing more.
    if generation.selection & SELECT_KEYPAIR == 0 {
        return KeyData::boxed(provider, Some(curve), Held::Empty, false);
    }
    let private = match &generation.ikm {
        Some(ikm) => Private::derive(curve, ikm),
        None => Private::generate(curve).map_err(Failure::from),
    };
    match private {
        Ok(private) => {
            let key = Key {
                curve,
                material: Material::Private(private),
            };
            KeyData::boxed(provider, Some(curve), Held::Key(Arc::new(key)), false)
        }
        Err(failure) => {
            provider.status(Err(failure));
            core::ptr::null_mut()
        }
    }
}

unsafe extern "C" fn gen_cleanup(genctx: *mut c_void) {
    if !genctx.is_null() {
        // SAFETY: OpenSSL frees the context `gen_init` made.
        drop(unsafe { Box::from_raw(genctx.cast::<Gen>()) });
    }
}

unsafe extern "C" fn dup(keydata: *const c_void, selection: c_int) -> *mut c_void {
    // SAFETY: OpenSSL passes a key object it holds.
    let Some(data) = (unsafe { KeyData::from_ptr(keydata) }) else {
        return core::ptr::null_mut();
    };
    let curve = if selection & (SELECT_DOMAIN_PARAMETERS | SELECT_KEYPAIR) != 0 {
        data.curve
    } else {
        None
    };
    let held = match &data.held {
        Held::Key(key) => match (&key.material, selection & SELECT_KEYPAIR) {
            (Material::Private(_), SELECT_KEYPAIR | SELECT_PRIVATE_KEY)
            | (Material::Public(_), SELECT_KEYPAIR | SELECT_PUBLIC_KEY) => Held::Key(key.clone()),
            (Material::Private(private), SELECT_PUBLIC_KEY) => {
                match Public::new(key.curve, private.point()) {
                    Ok(public) => Held::Key(Arc::new(Key {
                        curve: key.curve,
                        material: Material::Public(public),
                    })),
                    Err(_) => Held::Empty,
                }
            }
            _ => Held::Empty,
        },
        // A copy of either half fails each use as the original does.
        Held::Refused(refusal) if selection & SELECT_KEYPAIR != 0 => Held::Refused(match refusal {
            Refusal::Mismatched => Refusal::Mismatched,
            Refusal::Unsupported(detail) => Refusal::Unsupported(detail.clone()),
        }),
        Held::Refused(_) | Held::Empty => Held::Empty,
    };
    KeyData::boxed(data.provider.clone(), curve, held, data.compressed)
}

/// A key object holding a fresh key on `curve`, for other modules' tests.
#[cfg(test)]
pub(crate) fn test_key(curve: Curve) -> *mut c_void {
    let key = Key {
        curve,
        material: Material::Private(Private::generate(curve).unwrap()),
    };
    KeyData::boxed(
        Provider::for_tests(),
        Some(curve),
        Held::Key(Arc::new(key)),
        false,
    )
}

#[cfg(test)]
mod tests {
    use std::alloc::{Layout, dealloc};

    use super::*;

    fn scalar(curve: Curve) -> Vec<u8> {
        let mut scalar = vec![0x11u8; curve.scalar_len()];
        scalar[0] = 0x01;
        scalar
    }

    /// An import of a curve rind refuses clears the curve the key held
    /// before, whatever it was: OpenSSL moves a key into a key object that
    /// may already hold one, and the refused key must fail every use rather
    /// than run on the old curve. OpenSSL's C API does not re-import into a
    /// populated key object, so this goes through `import` directly.
    #[test]
    fn a_refused_curve_clears_the_one_a_key_held() {
        let data = KeyData::boxed(Provider::for_tests(), None, Held::Empty, false);
        let import_group = |name: &CStr| {
            let mut bytes = name.to_bytes_with_nul().to_vec();
            let params = [
                Param {
                    key: c"group".as_ptr(),
                    data_type: crate::ffi::UTF8_STRING,
                    data: bytes.as_mut_ptr().cast(),
                    data_size: bytes.len(),
                    return_size: 0,
                },
                Param::END,
            ];
            // SAFETY: `data` is a live key object and `params` ends at END.
            unsafe { import(data, SELECT_DOMAIN_PARAMETERS, params.as_ptr()) }
        };
        let state = || {
            // SAFETY: `data` is a live key object, read on this thread only.
            let data = unsafe { KeyData::from_mut_ptr(data) }.unwrap();
            (data.curve, matches!(data.held, Held::Refused(_)))
        };

        assert_eq!(import_group(c"P-256"), 1);
        assert_eq!(state(), (Some(Curve::P256), false));
        // Another curve of rind's replaces it.
        assert_eq!(import_group(c"secp384r1"), 1);
        assert_eq!(state(), (Some(Curve::P384), false));
        // One it refuses clears it, and the key holds the refusal.
        assert_eq!(import_group(c"secp256k1"), 1);
        assert_eq!(state(), (None, true));

        // SAFETY: `data` came from `KeyData::boxed`, freed once.
        drop(unsafe { Box::from_raw(data.cast::<KeyData>()) });
    }

    /// The names OpenSSL resolves are its short names, folding case, and its
    /// NIST names, exactly; every curve rind backs is among them.
    #[test]
    fn openssl_resolves_its_short_names_and_its_nist_names() {
        for name in [
            &b"secp256k1"[..],
            b"SECP256K1",
            b"brainpoolP256r1",
            b"SM2",
            b"P-224",
            b"K-163",
            b"prime256v1",
        ] {
            assert!(
                openssl_names_curve(name),
                "{}",
                String::from_utf8_lossy(name)
            );
        }
        for name in [
            &b""[..],
            b"foo",
            b"p-256",
            b"k-163",
            b"secp256r1",
            b"NIST P-256",
            b"P-256 ",
        ] {
            assert!(
                !openssl_names_curve(name),
                "{}",
                String::from_utf8_lossy(name)
            );
        }
        for curve in [Curve::P256, Curve::P384, Curve::P521] {
            assert!(openssl_names_curve(curve.name().to_bytes()));
        }
    }

    #[test]
    fn names_resolve_to_the_three_curves() {
        for (name, curve) in [
            (&b"PRIME256V1"[..], Curve::P256),
            (b"P-256", Curve::P256),
            (b"SeCp384R1", Curve::P384),
            (b"SECP521R1", Curve::P521),
            (b"P-521", Curve::P521),
        ] {
            assert_eq!(Curve::from_name(name), Some(curve));
        }
        for name in [&b"secp256k1"[..], b"brainpoolP256r1", b"", b"p-256"] {
            assert_eq!(Curve::from_name(name), None);
        }
    }

    #[test]
    fn hash_names_resolve() {
        for name in [&b"SHA256"[..], b"sha2-256", b"SHA-256"] {
            assert_eq!(Hash::from_name(name), Some(Hash::Sha256));
        }
        for name in [&b"SHA1"[..], b"SHA224", b"SHA3-256", b""] {
            assert_eq!(Hash::from_name(name), None);
        }
    }

    /// A private key is zero in every byte once dropped, before it is freed,
    /// its agreeing key included. Reading it then is a deliberate use after
    /// drop, as `rind/tests/zeroing.rs` does.
    #[test]
    fn a_private_key_wipes_whole() {
        for curve in [Curve::P256, Curve::P384, Curve::P521] {
            let key = Box::into_raw(Box::new(
                Private::from_scalar(curve, &scalar(curve)).unwrap(),
            ));
            // SAFETY: `key` is a live allocation of `Private`'s size; it is
            // dropped once, read before it is freed, and freed with its
            // layout.
            unsafe {
                core::ptr::drop_in_place(key);
                let bytes = key.cast::<u8>();
                assert!(
                    (0..size_of::<Private>()).all(|i| core::ptr::read_volatile(bytes.add(i)) == 0)
                );
                dealloc(bytes, Layout::new::<Private>());
            }
        }
    }

    /// A public key alone, its parsed verifier included, wipes whole too.
    #[test]
    fn a_public_key_wipes_whole() {
        let private = Private::from_scalar(Curve::P256, &scalar(Curve::P256)).unwrap();
        let key = Box::into_raw(Box::new(Public::new(Curve::P256, private.point()).unwrap()));
        // SAFETY: as for the private key's.
        unsafe {
            assert!((*key).verifier(Curve::P256).is_some());
            core::ptr::drop_in_place(key);
            let bytes = key.cast::<u8>();
            assert!((0..size_of::<Public>()).all(|i| core::ptr::read_volatile(bytes.add(i)) == 0));
            dealloc(bytes, Layout::new::<Public>());
        }
    }
}
