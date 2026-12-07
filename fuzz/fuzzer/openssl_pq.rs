//! rind-openssl's ML-KEM and ML-DSA, driven through their key management,
//! KEM, and signature tables as `openssl.rs` drives X25519's and Ed25519's:
//! parameter arrays of any names, types, and sizes, and output buffers of
//! any length. Every answer must match rind's own `kem` and `ml_dsa` API;
//! an expanded ML-DSA key, which rind gives for no key with a seed, comes
//! from RustCrypto's `ml-dsa`.
//!
//! Where a call's parameters are the ones built here, its whole outcome is
//! predicted; where the fuzzer adds its own, an answer must still be one
//! rind's API gives, and a verification that began answers exactly, since
//! no parameter but the context string changes what it checks.

use std::ffi::{CStr, CString, c_int, c_void};
use std::ptr::{null, null_mut};

use libfuzzer_sys::arbitrary::{self, Arbitrary};
use rind::kem::{
    self, Ciphertext, DecapsulationKey, EncapsulationKey, Message, MlKem512, MlKem768, MlKem1024,
};
use rind::ml_dsa::{self, MlDsa44, MlDsa65, MlDsa87, ParameterSet};
use sha3::Digest;

use super::{
    Arg, DigestInit, DigestSign, DigestVerify, Dispatch, Dup, END, ExchangeInit, ExchangeNewCtx,
    Free, Gen, GenInit, GetParams, Has, INTEGER, KEYMGMT_DUP, KEYMGMT_GEN, KEYMGMT_GEN_CLEANUP,
    KEYMGMT_GEN_INIT, KEYMGMT_GET_PARAMS, KEYMGMT_HAS, KEYMGMT_MATCH, KEYMGMT_NEW,
    KEYMGMT_SET_PARAMS, KEYPAIR, Keymgmt, Match, New, NewCtx, OCTET_STRING, PRIVATE_KEY,
    PUBLIC_KEY, Param, Params, Provider, SIGNATURE_FREECTX, SIGNATURE_NEWCTX, SetParams, Value,
    lookup,
};

/// FIPS 202's SHAKE256 of `data`, 64 bytes of it, by aws-lc, as ML-DSA's
/// `tr` hashes its public key.
fn shake256(data: &[u8]) -> [u8; 64] {
    let mut out = [0u8; 64];
    // SAFETY: the context lives until freed, and each buffer is valid for
    // its length.
    unsafe {
        let ctx = aws_lc_sys::EVP_MD_CTX_new();
        assert!(!ctx.is_null());
        assert_eq!(
            aws_lc_sys::EVP_DigestInit_ex(ctx, aws_lc_sys::EVP_shake256(), null_mut()),
            1
        );
        assert_eq!(
            aws_lc_sys::EVP_DigestUpdate(ctx, data.as_ptr().cast(), data.len()),
            1
        );
        assert_eq!(
            aws_lc_sys::EVP_DigestFinalXOF(ctx, out.as_mut_ptr(), out.len()),
            1
        );
        aws_lc_sys::EVP_MD_CTX_free(ctx);
    }
    out
}

/// Runs `$f::<A>` for ML-KEM parameter set `$kem`.
macro_rules! kem {
    ($kem:expr, $f:ident($($arg:expr),*)) => {
        match $kem {
            Kem::MlKem512 => $f::<MlKem512>($($arg),*),
            Kem::MlKem768 => $f::<MlKem768>($($arg),*),
            Kem::MlKem1024 => $f::<MlKem1024>($($arg),*),
        }
    };
}

/// Runs `$f::<P>` for ML-DSA parameter set `$dsa`.
macro_rules! dsa {
    ($dsa:expr, $f:ident($($arg:expr),*)) => {
        match $dsa {
            Dsa::MlDsa44 => $f::<MlDsa44>($($arg),*),
            Dsa::MlDsa65 => $f::<MlDsa65>($($arg),*),
            Dsa::MlDsa87 => $f::<MlDsa87>($($arg),*),
        }
    };
}

/// The first name of each parameter set the provider registers, in the
/// order `Provider` holds their tables.
pub(crate) const NAMES: [&str; 6] = [
    "ML-KEM-512",
    "ML-KEM-768",
    "ML-KEM-1024",
    "ML-DSA-44",
    "ML-DSA-65",
    "ML-DSA-87",
];

const KEYMGMT_VALIDATE: c_int = 22;

const KEM_NEWCTX: c_int = 1;
const KEM_ENCAPSULATE_INIT: c_int = 2;
const KEM_ENCAPSULATE: c_int = 3;
const KEM_DECAPSULATE_INIT: c_int = 4;
const KEM_DECAPSULATE: c_int = 5;
const KEM_FREECTX: c_int = 6;
const KEM_SET_CTX_PARAMS: c_int = 10;

const SIGNATURE_SIGN: c_int = 3;
const SIGNATURE_VERIFY: c_int = 5;
const SIGNATURE_DIGEST_SIGN_INIT: c_int = 8;
const SIGNATURE_DIGEST_SIGN: c_int = 11;
const SIGNATURE_DIGEST_VERIFY_INIT: c_int = 12;
const SIGNATURE_DIGEST_VERIFY: c_int = 15;
const SIGNATURE_DUPCTX: c_int = 17;
const SIGNATURE_GET_CTX_PARAMS: c_int = 18;
const SIGNATURE_SET_CTX_PARAMS: c_int = 20;
const SIGNATURE_SIGN_MESSAGE_INIT: c_int = 27;
const SIGNATURE_SIGN_MESSAGE_UPDATE: c_int = 28;
const SIGNATURE_SIGN_MESSAGE_FINAL: c_int = 29;
const SIGNATURE_VERIFY_MESSAGE_INIT: c_int = 30;
const SIGNATURE_VERIFY_MESSAGE_UPDATE: c_int = 31;
const SIGNATURE_VERIFY_MESSAGE_FINAL: c_int = 32;

type Validate = unsafe extern "C" fn(*const c_void, c_int, c_int) -> c_int;
type Encapsulate =
    unsafe extern "C" fn(*mut c_void, *mut u8, *mut usize, *mut u8, *mut usize) -> c_int;
type Decapsulate =
    unsafe extern "C" fn(*mut c_void, *mut u8, *mut usize, *const u8, usize) -> c_int;
type Update = unsafe extern "C" fn(*mut c_void, *const u8, usize) -> c_int;
type SignFinal = unsafe extern "C" fn(*mut c_void, *mut u8, *mut usize, usize) -> c_int;
type VerifyFinal = unsafe extern "C" fn(*mut c_void) -> c_int;

/// The parameters an ML-DSA operation reads, of which OpenSSL 3.6 refuses
/// a repeat.
const SIGNATURE_NAMES: [&CStr; 6] = [
    c"context-string",
    c"test-entropy",
    c"deterministic",
    c"mu",
    c"message-encoding",
    c"signature",
];

#[derive(Arbitrary, Debug)]
pub(crate) enum Input {
    /// Imports a key from any parameters, then reads it back.
    Import {
        set: Set,
        selection: u8,
        params: Vec<Arg>,
    },
    /// Generates a key with any parameters, twice from one context when
    /// `twice`, then reads it back.
    Generate {
        set: Set,
        selection: u8,
        params: Vec<Arg>,
        twice: bool,
    },
    /// Imports a key's seed, expanded, and public forms, each absent, one
    /// of two seeds' own, or edited, as OpenSSL moves a key another
    /// provider decoded. Forms that disagree give a key that fails each use.
    Forms {
        set: Set,
        seeds: [[u8; 64]; 2],
        seed: Form,
        expanded: Form,
        public: Form,
        public_only: bool,
    },
    Encapsulate(Encapsulation),
    Decapsulate(Decapsulation),
    Sign(Signing),
    Verify(Verification),
}

#[derive(Arbitrary, Debug, Clone, Copy)]
pub(crate) enum Kem {
    MlKem512,
    MlKem768,
    MlKem1024,
}

#[derive(Arbitrary, Debug, Clone, Copy)]
pub(crate) enum Dsa {
    MlDsa44,
    MlDsa65,
    MlDsa87,
}

#[derive(Arbitrary, Debug, Clone, Copy)]
pub(crate) enum Set {
    Kem(Kem),
    Dsa(Dsa),
}

/// One form of a key in `Input::Forms`.
#[derive(Arbitrary, Debug, Clone, Copy)]
pub(crate) enum Form {
    Absent,
    First,
    Second,
    /// The first seed's, with the byte at `at` changed.
    Edited {
        at: u16,
        flip: u8,
    },
}

/// FIPS 203's and FIPS 204's lengths for a parameter set.
#[derive(Clone, Copy)]
struct Lens {
    seed: usize,
    private: usize,
    public: usize,
    /// A ciphertext's or signature's.
    output: usize,
    /// The NIST security category.
    category: c_int,
}

impl Kem {
    fn index(self) -> usize {
        self as usize
    }

    fn lens(self) -> Lens {
        let (private, public, output, category) = match self {
            Self::MlKem512 => (1632, 800, 768, 1),
            Self::MlKem768 => (2400, 1184, 1088, 3),
            Self::MlKem1024 => (3168, 1568, 1568, 5),
        };
        Lens {
            seed: 64,
            private,
            public,
            output,
            category,
        }
    }

    fn table(self, provider: &Provider) -> *const Dispatch {
        provider.kem[self.index()]
    }
}

impl Dsa {
    fn index(self) -> usize {
        self as usize
    }

    fn lens(self) -> Lens {
        let (private, public, output, category) = match self {
            Self::MlDsa44 => (2560, 1312, 2420, 2),
            Self::MlDsa65 => (4032, 1952, 3309, 3),
            Self::MlDsa87 => (4896, 2592, 4627, 5),
        };
        Lens {
            seed: 32,
            private,
            public,
            output,
            category,
        }
    }

    fn table(self, provider: &Provider) -> *const Dispatch {
        provider.pq_signature[self.index()]
    }

    /// RFC 9881's `AlgorithmIdentifier`: the set's OID, with no parameters.
    fn algorithm_id(self) -> [u8; 13] {
        let arc = 17 + self as u8;
        [
            0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, arc,
        ]
    }
}

impl Set {
    fn lens(self) -> Lens {
        match self {
            Self::Kem(kem) => kem.lens(),
            Self::Dsa(dsa) => dsa.lens(),
        }
    }

    fn keymgmt(self, provider: &Provider) -> Keymgmt {
        provider.pq_keymgmt[match self {
            Self::Kem(kem) => kem.index(),
            Self::Dsa(dsa) => 3 + dsa.index(),
        }]
    }

    /// The public key of a seed's key, by rind's API.
    fn public_of(self, seed: &[u8]) -> Vec<u8> {
        match self {
            Self::Kem(kem) => kem!(kem, kem_keys(seed)).0,
            Self::Dsa(dsa) => dsa!(dsa, dsa_public(seed)),
        }
    }

    /// The expanded private key of a seed's key: rind's for ML-KEM,
    /// RustCrypto's for ML-DSA.
    fn expanded_of(self, seed: &[u8]) -> Vec<u8> {
        match self {
            Self::Kem(kem) => kem!(kem, kem_keys(seed)).1,
            Self::Dsa(Dsa::MlDsa44) => dsa_expanded::<::ml_dsa::MlDsa44>(seed),
            Self::Dsa(Dsa::MlDsa65) => dsa_expanded::<::ml_dsa::MlDsa65>(seed),
            Self::Dsa(Dsa::MlDsa87) => dsa_expanded::<::ml_dsa::MlDsa87>(seed),
        }
    }

    /// Checks that `expanded` is the expanded key of `public`, as FIPS 203
    /// and FIPS 204 lay it out: ML-KEM's holds the public key and its
    /// SHA3-256 hash, and ML-DSA's the public key's `rho` and its SHAKE256
    /// hash `tr`.
    fn check_expanded(self, expanded: &[u8], public: &[u8]) {
        let lens = self.lens();
        assert_eq!(expanded.len(), lens.private);
        match self {
            Self::Kem(kem) => {
                let at = lens.public - 32;
                assert_eq!(&expanded[at..at + lens.public], public);
                let hash = sha3::Sha3_256::digest(public);
                assert_eq!(&expanded[at + lens.public..][..32], &hash[..]);
                assert_eq!(
                    kem!(kem, kem_expanded_public(expanded)).as_deref(),
                    Some(public)
                );
            }
            Self::Dsa(_) => {
                assert_eq!(&expanded[..32], &public[..32]);
                assert_eq!(&expanded[64..128], &shake256(public)[..]);
            }
        }
    }

    /// Whether `key` begins an operation: encapsulation for ML-KEM,
    /// verification for ML-DSA.
    fn begins(self, provider: &Provider, key: *mut c_void) -> bool {
        match self {
            Self::Kem(kem) => {
                let table = kem.table(provider);
                let new: ExchangeNewCtx = lookup(table, KEM_NEWCTX);
                let init: ExchangeInit = lookup(table, KEM_ENCAPSULATE_INIT);
                let free: Free = lookup(table, KEM_FREECTX);
                // SAFETY: the provider's context and the key are live, and
                // the KEM's context is freed after its last use.
                unsafe {
                    let ctx = new(provider.provctx);
                    let ok = init(ctx, key, null()) == 1;
                    free(ctx);
                    ok
                }
            }
            Self::Dsa(dsa) => {
                let table = dsa.table(provider);
                let ctx = signature_ctx(provider, table);
                let init: DigestInit = lookup(table, SIGNATURE_DIGEST_VERIFY_INIT);
                // SAFETY: the context and key are live, and the parameters end.
                let ok = unsafe { init(ctx, null(), key, Params::new(&[]).as_ptr()) } == 1;
                free_signature_ctx(table, ctx);
                ok
            }
        }
    }
}

/// A seed's public and expanded private keys.
fn kem_keys<A: kem::MlKem>(seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let key = DecapsulationKey::<A>::from_seed(seed).unwrap();
    (
        key.public_key().as_ref().to_vec(),
        key.to_bytes().as_ref().to_vec(),
    )
}

/// The public key of an expanded private key rind takes.
fn kem_expanded_public<A: kem::MlKem>(expanded: &[u8]) -> Option<Vec<u8>> {
    let key = DecapsulationKey::<A>::new(expanded).ok()?;
    Some(key.public_key().as_ref().to_vec())
}

/// The secret a seed's key decapsulates `ciphertext` to, if it is one.
fn kem_decapsulate<A: kem::MlKem>(seed: &[u8], ciphertext: &[u8]) -> Option<Vec<u8>> {
    let key = DecapsulationKey::<A>::from_seed(seed).unwrap();
    let ciphertext = Ciphertext::<A>::new(ciphertext).ok()?;
    Some(key.decapsulate(&ciphertext).as_ref().to_vec())
}

/// The ciphertext and secret of encapsulating `ikme` to `public`.
fn kem_encapsulate_with<A: kem::MlKem>(public: &[u8], ikme: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
    let key = EncapsulationKey::<A>::new(public).unwrap();
    let (ciphertext, secret) = Message::from_random_bytes(&mut ikme.clone()).encapsulate(&key);
    (ciphertext.as_ref().to_vec(), secret.as_ref().to_vec())
}

/// The ciphertext and secret of a fresh encapsulation to `public`.
fn kem_encapsulate<A: kem::MlKem>(public: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let key = EncapsulationKey::<A>::new(public).unwrap();
    let (ciphertext, secret) = key.encapsulate().unwrap();
    (ciphertext.as_ref().to_vec(), secret.as_ref().to_vec())
}

fn dsa_public<P: ParameterSet>(seed: &[u8]) -> Vec<u8> {
    ml_dsa::KeyPair::<P>::from_seed(seed)
        .unwrap()
        .public_key()
        .as_ref()
        .to_vec()
}

fn dsa_sign<P: ParameterSet>(seed: &[u8], context: &[u8], message: &[u8]) -> Vec<u8> {
    ml_dsa::KeyPair::<P>::from_seed(seed)
        .unwrap()
        .sign(context, message)
        .unwrap()
        .as_ref()
        .to_vec()
}

fn dsa_verify<P: ParameterSet>(
    public: &[u8],
    context: &[u8],
    message: &[u8],
    signature: &[u8],
) -> bool {
    ml_dsa::PublicKey::<P>::new(public)
        .and_then(|key| key.verify(context, message, signature))
        .is_ok()
}

/// FIPS 204's expanded private key of a seed, by RustCrypto's `ml-dsa`.
#[expect(
    deprecated,
    reason = "the expanded form is what OpenSSL moves a key without its seed in"
)]
fn dsa_expanded<P: ::ml_dsa::MlDsaParams>(seed: &[u8]) -> Vec<u8> {
    let seed: [u8; 32] = seed.try_into().unwrap();
    ::ml_dsa::ExpandedSigningKey::<P>::from_seed(&seed.into())
        .to_expanded()
        .to_vec()
}

/// The parameters named `name` in `args`, as the provider reads their keys.
fn named<'a>(args: &'a [Arg], name: &'a CStr) -> impl Iterator<Item = &'a Arg> {
    args.iter()
        .filter(move |arg| arg.key.key().as_c_str() == name)
}

/// The first parameter named `name`, as `OSSL_PARAM_locate` finds it.
fn first<'a>(args: &'a [Arg], name: &'a CStr) -> Option<&'a Arg> {
    named(args, name).next()
}

fn repeats(args: &[Arg], name: &CStr) -> bool {
    named(args, name).nth(1).is_some()
}

/// The bytes of an `OCTET_STRING` with data, as `OSSL_PARAM_get_octet_string`
/// takes them.
fn octets(arg: &Arg) -> Option<&[u8]> {
    match &arg.value {
        Value::Octets(bytes) => Some(bytes),
        _ => None,
    }
}

/// `bytes` with the byte at `at` changed.
fn edit(mut bytes: Vec<u8>, at: u16, flip: u8) -> Vec<u8> {
    let len = bytes.len();
    bytes[usize::from(at) % len] ^= flip | 1;
    bytes
}

pub(crate) fn run(provider: &Provider, input: Input) {
    match input {
        Input::Import {
            set,
            selection,
            params,
        } => {
            let keymgmt = set.keymgmt(provider);
            let key = keymgmt.import(selection.into(), &params);
            if !key.is_null() {
                let public = check(provider, set, key);
                // A key holding nothing fails each use.
                assert_eq!(set.begins(provider, key), public.is_some());
                keymgmt.free(key);
            }
        }
        Input::Generate {
            set,
            selection,
            params,
            twice,
        } => generate(provider, set, selection.into(), &params, twice),
        Input::Forms {
            set,
            seeds,
            seed,
            expanded,
            public,
            public_only,
        } => forms(provider, set, &seeds, [seed, expanded, public], public_only),
        Input::Encapsulate(input) => encapsulate(provider, input),
        Input::Decapsulate(input) => decapsulate(provider, input),
        Input::Sign(input) => sign(provider, input),
        Input::Verify(input) => verify(provider, input),
    }
}

/// A key's forms, as `export` gives them.
#[derive(Default, Debug)]
struct Exported {
    seed: Option<Vec<u8>>,
    private: Option<Vec<u8>>,
    public: Option<Vec<u8>>,
}

unsafe extern "C" fn collect(params: *const Param, arg: *mut c_void) -> c_int {
    // SAFETY: `export` passes the `Exported` its caller gave.
    let out = unsafe { &mut *arg.cast::<Exported>() };
    let mut at = params;
    loop {
        // SAFETY: the array runs to its terminator.
        let param = unsafe { &*at };
        if param.key.is_null() {
            return 1;
        }
        assert_eq!(param.data_type, OCTET_STRING);
        // SAFETY: the data is valid for its size.
        let bytes =
            unsafe { core::slice::from_raw_parts(param.data.cast::<u8>(), param.data_size) }
                .to_vec();
        // SAFETY: keys are C strings.
        let slot = match unsafe { CStr::from_ptr(param.key) }.to_bytes() {
            b"seed" => &mut out.seed,
            b"priv" => &mut out.private,
            b"pub" => &mut out.public,
            key => panic!("exported {key:?}"),
        };
        assert!(slot.replace(bytes).is_none(), "exported twice");
        // SAFETY: the array has not ended.
        at = unsafe { at.add(1) };
    }
}

fn export(keymgmt: Keymgmt, key: *mut c_void, selection: c_int) -> Option<Exported> {
    let export: super::Export = keymgmt.get(super::KEYMGMT_EXPORT);
    let mut out = Exported::default();
    // SAFETY: the key is live, and the callback takes the `Exported`.
    let ok = unsafe { export(key, selection, collect, (&raw mut out).cast()) };
    (ok == 1).then_some(out)
}

/// What a key holds must agree with itself and with rind, however it is
/// read. Returns its public key, if it holds one.
fn check(provider: &Provider, set: Set, key: *mut c_void) -> Option<Vec<u8>> {
    let keymgmt = set.keymgmt(provider);
    let lens = set.lens();
    let has: Has = keymgmt.get(KEYMGMT_HAS);
    let validate: Validate = keymgmt.get(KEYMGMT_VALIDATE);
    // SAFETY: the key is live.
    let (public, private) = unsafe { (has(key, PUBLIC_KEY) == 1, has(key, PRIVATE_KEY) == 1) };
    assert!(public || !private, "a private key without its public half");
    // SAFETY: as above.
    unsafe {
        assert_eq!(validate(key, PUBLIC_KEY, 0) == 1, public);
        assert_eq!(validate(key, KEYPAIR, 0) == 1, private);
    }

    let exported = export(keymgmt, key, KEYPAIR);
    assert_eq!(exported.is_some(), public);
    let exported = exported.unwrap_or_default();
    assert_eq!(exported.public.is_some(), public);
    assert_eq!(
        exported.seed.is_some() || exported.private.is_some(),
        private
    );
    if let Some(public) = &exported.public {
        assert_eq!(public.len(), lens.public);
        if let Some(seed) = &exported.seed {
            assert_eq!(seed.len(), lens.seed);
            assert_eq!(&set.public_of(seed), public);
        }
        if let Some(expanded) = &exported.private {
            set.check_expanded(expanded, public);
        }
        match set {
            // rind gives an ML-KEM key's expanded form always, and the
            // seed's own where it has the seed.
            Set::Kem(_) => {
                assert_eq!(exported.private.is_some(), private);
                if let (Some(seed), Some(expanded)) = (&exported.seed, &exported.private) {
                    assert_eq!(&set.expanded_of(seed), expanded);
                }
            }
            // An ML-DSA key's seed, or its expanded form if it has none.
            Set::Dsa(_) => assert!(exported.seed.is_none() || exported.private.is_none()),
        }
    }
    // Each half alone.
    let alone = export(keymgmt, key, PUBLIC_KEY);
    assert_eq!(alone.is_some(), public);
    if let Some(alone) = alone {
        assert!(alone.seed.is_none() && alone.private.is_none());
        assert_eq!(alone.public, exported.public);
    }
    let alone = export(keymgmt, key, PRIVATE_KEY);
    assert_eq!(alone.is_some(), private);
    if let Some(alone) = alone {
        assert!(alone.public.is_none());
        assert_eq!(
            (alone.seed.as_ref(), alone.private.as_ref()),
            (exported.seed.as_ref(), exported.private.as_ref())
        );
    }

    // `get_params` gives the same forms, into a buffer of each size.
    let get: GetParams = keymgmt.get(KEYMGMT_GET_PARAMS);
    let none = None;
    let encoded = match set {
        Set::Kem(_) => &exported.public,
        Set::Dsa(_) => &none,
    };
    for (name, form, len) in [
        (c"seed", &exported.seed, lens.seed),
        (c"priv", &exported.private, lens.private),
        (c"pub", &exported.public, lens.public),
        (c"encoded-pub-key", encoded, lens.public),
    ] {
        for size in [0, len - 1, len, len + 1] {
            // Exactly `size`, so a sanitizer catches a write past it.
            let mut buf = vec![0u8; size];
            let mut params = [
                Param {
                    key: name.as_ptr(),
                    data_type: OCTET_STRING,
                    data: buf.as_mut_ptr().cast(),
                    data_size: size,
                    return_size: usize::MAX,
                },
                END,
            ];
            // SAFETY: the key is live, and the buffer valid for its size.
            let ok = unsafe { get(key, params.as_mut_ptr()) } == 1;
            match form {
                Some(form) if size >= form.len() => {
                    assert!(ok);
                    assert_eq!(&buf[..params[0].return_size], &form[..]);
                }
                Some(_) => assert!(!ok),
                None => assert!(ok && params[0].return_size == usize::MAX),
            }
        }
    }
    // Sizes hold for any key, held or not.
    for (name, value) in [
        (c"max-size", lens.output as c_int),
        (c"security-category", lens.category),
    ] {
        let mut out: c_int = -1;
        let mut params = [
            Param {
                key: name.as_ptr(),
                data_type: INTEGER,
                data: (&raw mut out).cast(),
                data_size: size_of::<c_int>(),
                return_size: usize::MAX,
            },
            END,
        ];
        // SAFETY: the key is live, and the integer writable.
        assert_eq!(unsafe { get(key, params.as_mut_ptr()) }, 1);
        assert_eq!(out, value);
    }

    // A duplicate of either half matches the original on it.
    let dup: Dup = keymgmt.get(KEYMGMT_DUP);
    let matches: Match = keymgmt.get(KEYMGMT_MATCH);
    for selection in [PUBLIC_KEY, KEYPAIR] {
        // SAFETY: the key is live.
        let copy = unsafe { dup(key, selection) };
        assert!(!copy.is_null());
        // SAFETY: both keys are live.
        assert_eq!(unsafe { matches(key, copy, selection) } == 1, public);
        let copied = export(keymgmt, copy, KEYPAIR);
        assert_eq!(
            copied.as_ref().and_then(|copied| copied.public.as_ref()),
            exported.public.as_ref()
        );
        if selection == PUBLIC_KEY {
            assert!(copied.is_none_or(|copied| copied.seed.is_none() && copied.private.is_none()));
        }
        keymgmt.free(copy);
    }
    exported.public
}

fn generate(provider: &Provider, set: Set, selection: c_int, args: &[Arg], twice: bool) {
    let keymgmt = set.keymgmt(provider);
    let init: GenInit = keymgmt.get(KEYMGMT_GEN_INIT);
    let generate: Gen = keymgmt.get(KEYMGMT_GEN);
    let cleanup: Free = keymgmt.get(KEYMGMT_GEN_CLEANUP);
    // A context starts if its properties are a UTF-8 string, and its seed
    // of the set's length.
    let properties =
        first(args, c"properties").is_none_or(|arg| matches!(arg.value, Value::Utf8(_)));
    let seed =
        first(args, c"seed").map(|arg| octets(arg).filter(|seed| seed.len() == set.lens().seed));
    let starts = properties && seed.is_none_or(|seed| seed.is_some());
    let params = Params::new(args);
    // SAFETY: the provider's context is live, and the parameters end.
    let ctx = unsafe { init(keymgmt.provctx, selection, params.as_ptr()) };
    assert_eq!(!ctx.is_null(), starts);
    if ctx.is_null() {
        return;
    }
    let seed = seed.flatten();
    let held = selection & KEYPAIR != 0;
    let mut generated = Vec::new();
    for _ in 0..1 + usize::from(twice) {
        // SAFETY: the context is live; OpenSSL may pass no callback.
        let key = unsafe { generate(ctx, null(), null_mut()) };
        assert!(!key.is_null());
        let public = check(provider, set, key);
        assert_eq!(public.is_some(), held);
        assert_eq!(set.begins(provider, key), held);
        keymgmt.free(key);
        generated.extend(public);
    }
    // SAFETY: the context's last use.
    unsafe { cleanup(ctx) };
    if let (Some(seed), Some(public)) = (seed, generated.first()) {
        assert_eq!(public, &set.public_of(seed));
        // OpenSSL's default provider makes one ML-KEM key from a seed,
        // then fresh ones, and every ML-DSA key from it.
        if let Some(second) = generated.get(1) {
            assert_eq!(second == public, matches!(set, Set::Dsa(_)));
        }
    }
}

fn forms(
    provider: &Provider,
    set: Set,
    seeds: &[[u8; 64]; 2],
    forms: [Form; 3],
    public_only: bool,
) {
    let lens = set.lens();
    let seeds = seeds.map(|seed| seed[..lens.seed].to_vec());
    // Each form's bytes, and the seed they are of unless edited.
    let pick = |form: Form, of: &dyn Fn(&[u8]) -> Vec<u8>| -> Option<(Vec<u8>, Option<Vec<u8>>)> {
        match form {
            Form::Absent => None,
            Form::First => Some((of(&seeds[0]), Some(seeds[0].clone()))),
            Form::Second => Some((of(&seeds[1]), Some(seeds[1].clone()))),
            Form::Edited { at, flip } => Some((edit(of(&seeds[0]), at, flip), None)),
        }
    };
    let seed = match forms[0] {
        Form::Edited { at, flip } => {
            let seed = edit(seeds[0].clone(), at, flip);
            Some((seed.clone(), Some(seed)))
        }
        form => pick(form, &|seed| seed.to_vec()),
    };
    let expanded = pick(forms[1], &|seed| set.expanded_of(seed));
    let public = pick(forms[2], &|seed| set.public_of(seed));

    let mut args = Vec::new();
    for (name, form) in [(c"seed", &seed), (c"priv", &expanded), (c"pub", &public)] {
        if let Some((bytes, _)) = form {
            args.push(Arg::octets(name, bytes));
        }
    }
    let selection = if public_only { PUBLIC_KEY } else { KEYPAIR };
    let keymgmt = set.keymgmt(provider);
    let key = keymgmt.import(selection, &args);
    // The forms the selection reads.
    let read: Vec<_> = match public_only {
        true => [&public].into_iter().flatten().collect(),
        false => [&seed, &expanded, &public].into_iter().flatten().collect(),
    };
    if read.is_empty() {
        assert!(key.is_null());
        return;
    }
    // Forms of their lengths import, even ones rind refuses, so that
    // OpenSSL never reruns their use on the provider they came from.
    assert!(!key.is_null());
    let held = check(provider, set, key);
    assert_eq!(set.begins(provider, key), held.is_some());
    keymgmt.free(key);

    // What the forms hold, by what each derives, since seeds can share a
    // public key, as ML-KEM seeds differing only in `z` do. `None` is a key
    // that fails each use; an edited form alone gives no expectation.
    let public_bytes = public.as_ref().map(|(bytes, _)| bytes.clone());
    // The seed every other form must agree with: the seed form's own, or
    // the one an unedited expanded form is of.
    let private_seed = match (&seed, &expanded) {
        (Some((seed, _)), _) => Some(Some(seed.clone())),
        (None, Some((_, seed))) => Some(seed.clone()),
        (None, None) => None,
    };
    let expected = match (public_only, private_seed) {
        (false, Some(Some(of))) => {
            let agrees = expanded
                .as_ref()
                .is_none_or(|(bytes, _)| bytes == &set.expanded_of(&of))
                && public_bytes
                    .as_ref()
                    .is_none_or(|bytes| bytes == &set.public_of(&of));
            Some(agrees.then(|| set.public_of(&of)))
        }
        // An edited expanded key, which rind may still take.
        (false, Some(None)) => None,
        // A public key alone, unless edited.
        _ => public
            .as_ref()
            .and_then(|(bytes, seed)| seed.as_ref().map(|_| Some(bytes.clone()))),
    };
    match expected {
        Some(expected) => assert_eq!(held, expected),
        // A key rind takes holds the public key given.
        None => {
            if let (Some(held), Some(public)) = (&held, &public_bytes) {
                assert_eq!(held, public);
            }
        }
    }
}

/// How an operation gets its key.
#[derive(Arbitrary, Debug, Clone, Copy)]
enum KemKey {
    Pair,
    Public,
    /// An empty key given `encoded-pub-key`, as TLS gives a peer's share.
    Encoded,
}

/// An `ikme` of 30 to 34 bytes, given as the operation begins or later.
#[derive(Arbitrary, Debug)]
struct Ikme {
    len: u8,
    bytes: [u8; 34],
    later: bool,
}

#[derive(Arbitrary, Debug)]
pub(crate) struct Encapsulation {
    kem: Kem,
    seed: [u8; 64],
    key: KemKey,
    ikme: Option<Ikme>,
    params: Vec<Arg>,
    /// Parameters set after the operation begins.
    later: Option<Vec<Arg>>,
    /// Whether to ask the lengths first.
    query: bool,
    out_size: u16,
    secret_size: u8,
    /// Which of the secret buffer and the two lengths are null.
    nulls: u8,
    /// Whether to encapsulate again.
    again: bool,
}

/// An ML-KEM key of `seed`'s, held as `how`.
fn kem_key(provider: &Provider, kem: Kem, seed: &[u8], how: KemKey) -> *mut c_void {
    let set = Set::Kem(kem);
    let keymgmt = set.keymgmt(provider);
    let key = match how {
        KemKey::Pair => keymgmt.import(KEYPAIR, &[Arg::octets(c"seed", seed)]),
        KemKey::Public => keymgmt.import(PUBLIC_KEY, &[Arg::octets(c"pub", &set.public_of(seed))]),
        KemKey::Encoded => {
            let new: New = keymgmt.get(KEYMGMT_NEW);
            let set_params: SetParams = keymgmt.get(KEYMGMT_SET_PARAMS);
            // SAFETY: the provider's context is live.
            let key = unsafe { new(keymgmt.provctx) };
            let params = Params::new(&[Arg::octets(c"encoded-pub-key", &set.public_of(seed))]);
            // SAFETY: the key is live, and the parameters end.
            assert_eq!(unsafe { set_params(key, params.as_ptr()) }, 1);
            key
        }
    };
    assert!(!key.is_null());
    key
}

/// Applies an ML-KEM operation's parameters to `ikme`, the message the next
/// encapsulation takes, as the provider must: refusing a repeated `ikme`,
/// and dropping the one it had for one it refuses. Returns whether it takes
/// them.
fn kem_params(args: &[Arg], decapsulating: bool, ikme: &mut Option<[u8; 32]>) -> bool {
    if repeats(args, c"ikme") {
        return false;
    }
    if decapsulating {
        return true;
    }
    match first(args, c"ikme") {
        None => true,
        Some(arg) => {
            *ikme = octets(arg).and_then(|bytes| bytes.try_into().ok());
            ikme.is_some()
        }
    }
}

fn encapsulate(provider: &Provider, input: Encapsulation) {
    let Encapsulation {
        kem,
        seed,
        key: how,
        ikme,
        mut params,
        mut later,
        query,
        out_size,
        secret_size,
        nulls,
        again,
    } = input;
    let lens = kem.lens();
    let public = Set::Kem(kem).public_of(&seed);
    if let Some(ikme) = ikme {
        let arg = Arg::octets(c"ikme", &ikme.bytes[..30 + usize::from(ikme.len % 5)]);
        match ikme.later {
            true => later.get_or_insert_with(Vec::new).insert(0, arg),
            false => params.insert(0, arg),
        }
    }
    let key = kem_key(provider, kem, &seed, how);
    let table = kem.table(provider);
    let new: ExchangeNewCtx = lookup(table, KEM_NEWCTX);
    let init: ExchangeInit = lookup(table, KEM_ENCAPSULATE_INIT);
    let set_params: SetParams = lookup(table, KEM_SET_CTX_PARAMS);
    let encapsulate: Encapsulate = lookup(table, KEM_ENCAPSULATE);
    let free: Free = lookup(table, KEM_FREECTX);
    let mut ikme = None;
    // SAFETY: the provider's context, the key, and every buffer are live,
    // each buffer valid for the length given with it.
    unsafe {
        let ctx = new(provider.provctx);
        let begun = init(ctx, key, Params::new(&params).as_ptr()) == 1;
        assert_eq!(begun, kem_params(&params, false, &mut ikme));
        // The operation holds its key.
        Set::Kem(kem).keymgmt(provider).free(key);
        if !begun {
            free(ctx);
            return;
        }
        if let Some(later) = &later {
            let set = set_params(ctx, Params::new(later).as_ptr()) == 1;
            assert_eq!(set, kem_params(later, false, &mut ikme));
        }
        if query {
            let (mut out_len, mut secret_len) = (0, 0);
            assert_eq!(
                encapsulate(ctx, null_mut(), &mut out_len, null_mut(), &mut secret_len),
                1
            );
            assert_eq!((out_len, secret_len), (lens.output, 32));
            // With no length to write, it fails.
            assert_eq!(
                encapsulate(ctx, null_mut(), null_mut(), null_mut(), null_mut()),
                0
            );
        }
        let mut out = vec![0u8; out_size.into()];
        let mut secret = vec![0u8; secret_size.into()];
        let (mut out_len, mut secret_len) = (out.len(), secret.len());
        let ok = encapsulate(
            ctx,
            out.as_mut_ptr(),
            if nulls & 2 != 0 {
                null_mut()
            } else {
                &mut out_len
            },
            if nulls & 1 != 0 {
                null_mut()
            } else {
                secret.as_mut_ptr()
            },
            if nulls & 4 != 0 {
                null_mut()
            } else {
                &mut secret_len
            },
        ) == 1;
        // A call with a buffer takes the message, even one that fails.
        let message = ikme.take();
        assert_eq!(
            ok,
            nulls & 7 == 0 && out.len() >= lens.output && secret.len() >= 32
        );
        // What the message gives, whether or not this call wrote it.
        let given = message.map(|message| kem!(kem, kem_encapsulate_with(&public, &message)));
        if ok {
            assert_eq!((out_len, secret_len), (lens.output, 32));
            let (out, secret) = (&out[..out_len], &secret[..32]);
            match &given {
                Some(expected) => assert_eq!((out, secret), (&expected.0[..], &expected.1[..])),
                None => assert_eq!(
                    kem!(kem, kem_decapsulate(&seed, out)).as_deref(),
                    Some(secret)
                ),
            }
        }
        if again {
            let mut out = vec![0u8; lens.output];
            let mut secret = [0u8; 32];
            let (mut out_len, mut secret_len) = (out.len(), secret.len());
            assert_eq!(
                encapsulate(
                    ctx,
                    out.as_mut_ptr(),
                    &mut out_len,
                    secret.as_mut_ptr(),
                    &mut secret_len
                ),
                1
            );
            assert_eq!(
                kem!(kem, kem_decapsulate(&seed, &out)).as_deref(),
                Some(&secret[..])
            );
            // The message was used once.
            assert_ne!(given.map(|given| given.0).as_deref(), Some(&out[..]));
        }
        free(ctx);
    }
}

#[derive(Arbitrary, Debug)]
enum KemCiphertext {
    /// One encapsulated to the key, edited at `at` if given.
    Own(Option<(u16, u8)>),
    Any(Vec<u8>),
}

#[derive(Arbitrary, Debug)]
pub(crate) struct Decapsulation {
    kem: Kem,
    seed: [u8; 64],
    key: KemKey,
    params: Vec<Arg>,
    ciphertext: KemCiphertext,
    /// The secret buffer's size, or none to ask the length.
    size: Option<u8>,
    /// Whether the length is null, as OpenSSL 3.5 passes it for a buffer it
    /// knows is large enough.
    null_len: bool,
}

fn decapsulate(provider: &Provider, input: Decapsulation) {
    let Decapsulation {
        kem,
        seed,
        key: how,
        params,
        ciphertext,
        size,
        null_len,
    } = input;
    let lens = kem.lens();
    let (ciphertext, encapsulated) = match ciphertext {
        KemCiphertext::Own(edited) => {
            let (ciphertext, secret) = kem!(kem, kem_encapsulate(&Set::Kem(kem).public_of(&seed)));
            match edited {
                Some((at, flip)) => (edit(ciphertext, at, flip), None),
                None => (ciphertext, Some(secret)),
            }
        }
        KemCiphertext::Any(bytes) => (bytes, None),
    };
    let key = kem_key(provider, kem, &seed, how);
    let table = kem.table(provider);
    let new: ExchangeNewCtx = lookup(table, KEM_NEWCTX);
    let init: ExchangeInit = lookup(table, KEM_DECAPSULATE_INIT);
    let decapsulate: Decapsulate = lookup(table, KEM_DECAPSULATE);
    let free: Free = lookup(table, KEM_FREECTX);
    // SAFETY: the provider's context, the key, and every buffer are live,
    // each buffer valid for the length given with it, or, with no length,
    // for the secret's.
    unsafe {
        let ctx = new(provider.provctx);
        let begun = init(ctx, key, Params::new(&params).as_ptr()) == 1;
        Set::Kem(kem).keymgmt(provider).free(key);
        // Decapsulation needs the private key, and reads no parameter but
        // for refusing a repeated `ikme`.
        assert_eq!(
            begun,
            matches!(how, KemKey::Pair) && kem_params(&params, true, &mut None)
        );
        if !begun {
            free(ctx);
            return;
        }
        let mut secret = vec![
            0u8;
            if null_len {
                32
            } else {
                size.unwrap_or(0).into()
            }
        ];
        let mut len = secret.len();
        let ok = decapsulate(
            ctx,
            if size.is_some() {
                secret.as_mut_ptr()
            } else {
                null_mut()
            },
            if null_len { null_mut() } else { &mut len },
            ciphertext.as_ptr(),
            ciphertext.len(),
        ) == 1;
        let expected = kem!(kem, kem_decapsulate(&seed, &ciphertext));
        match size {
            // Asked the length, it gives it if it has a length to write.
            None => {
                assert_eq!(ok, !ciphertext.is_empty() && !null_len);
                if ok {
                    assert_eq!(len, 32);
                }
            }
            Some(_) => {
                assert_eq!(
                    ok,
                    ciphertext.len() == lens.output && secret.len() >= 32 && expected.is_some()
                );
                if ok {
                    if !null_len {
                        assert_eq!(len, 32);
                    }
                    assert_eq!(Some(&secret[..32]), expected.as_deref());
                    if let Some(encapsulated) = encapsulated {
                        assert_eq!(&secret[..32], &encapsulated[..]);
                    }
                }
            }
        }
        free(ctx);
    }
}

/// A `context-string` of 245 to 260 bytes, around FIPS 204's longest.
#[derive(Arbitrary, Debug, Clone, Copy)]
struct Context {
    len: u8,
    fill: u8,
}

impl Context {
    fn bytes(self) -> Vec<u8> {
        vec![self.fill; 245 + usize::from(self.len % 16)]
    }
}

/// A parameter rind refuses, or refuses to sign with, but at pure, hedged
/// ML-DSA's value.
#[derive(Arbitrary, Debug, Clone, Copy)]
enum Refusal {
    Deterministic(u8),
    /// Of 30 to 34 bytes.
    TestEntropy(u8),
    Mu(u8),
    MessageEncoding(u8),
}

impl Refusal {
    fn arg(self) -> Arg {
        let int = |name: &str, value: u8| Arg {
            key: super::Name::Other(name.as_bytes().to_vec()),
            value: Value::Int(i32::from(value % 3)),
        };
        match self {
            Self::Deterministic(value) => int("deterministic", value),
            Self::TestEntropy(len) => {
                Arg::octets(c"test-entropy", &[0x5a; 34][..30 + usize::from(len % 5)])
            }
            Self::Mu(value) => int("mu", value),
            Self::MessageEncoding(value) => int("message-encoding", value),
        }
    }

    /// Whether an operation begins with it.
    fn begins(self) -> bool {
        match self {
            Self::Deterministic(_) => true,
            Self::TestEntropy(len) => len % 5 == 2,
            Self::Mu(value) => value % 3 == 0,
            Self::MessageEncoding(value) => value % 3 == 1,
        }
    }

    /// Whether a signature is refused with it.
    fn refuses_signing(self) -> bool {
        match self {
            Self::Deterministic(value) => value % 3 == 1,
            Self::TestEntropy(_) => true,
            Self::Mu(_) | Self::MessageEncoding(_) => false,
        }
    }
}

/// The context string an operation's parameters leave, given the one it
/// had, as the provider must: the first `context-string`, or the empty one
/// for one refused, unless a parameter it reads repeats.
fn context_after(args: &[Arg], before: Vec<u8>) -> Vec<u8> {
    if SIGNATURE_NAMES.iter().any(|name| repeats(args, name)) {
        return before;
    }
    match first(args, c"context-string") {
        None => before,
        Some(arg) => octets(arg)
            .filter(|context| context.len() <= 255)
            .map_or_else(Vec::new, <[u8]>::to_vec),
    }
}

fn signature_ctx(provider: &Provider, table: *const Dispatch) -> *mut c_void {
    let new: NewCtx = lookup(table, SIGNATURE_NEWCTX);
    // SAFETY: the provider's context is live.
    let ctx = unsafe { new(provider.provctx, null()) };
    assert!(!ctx.is_null());
    ctx
}

fn free_signature_ctx(table: *const Dispatch, ctx: *mut c_void) {
    let free: Free = lookup(table, SIGNATURE_FREECTX);
    // SAFETY: the context is live, and this is its last use.
    unsafe { free(ctx) };
}

/// `message` in `pieces` pieces, some of them empty.
fn split(message: &[u8], pieces: u8) -> Vec<&[u8]> {
    let pieces = usize::from(pieces % 8);
    (0..pieces)
        .map(|at| &message[message.len() * at / pieces..message.len() * (at + 1) / pieces])
        .collect()
}

#[derive(Arbitrary, Debug)]
enum SignApi {
    /// `EVP_DigestSign`, with any digest name.
    Digest(Option<Vec<u8>>),
    /// `EVP_PKEY_sign_message_init`, then `EVP_PKEY_sign`.
    Message,
    /// `EVP_PKEY_sign_message_init`, then the message in pieces through
    /// `EVP_PKEY_sign_message_update`, then `EVP_PKEY_sign_message_final`.
    Pieces(u8),
}

#[derive(Arbitrary, Debug)]
pub(crate) struct Signing {
    dsa: Dsa,
    seed: [u8; 32],
    public_only: bool,
    api: SignApi,
    context: Option<Context>,
    refusal: Option<Refusal>,
    params: Vec<Arg>,
    /// Parameters set after the operation begins, before the message.
    later: Option<Vec<Arg>>,
    /// Whether to ask the length first.
    query: bool,
    size: u16,
    message: Vec<u8>,
    /// Whether to finish on a duplicate of the context, the original and
    /// the key freed.
    dup: bool,
}

fn sign(provider: &Provider, input: Signing) {
    let Signing {
        dsa,
        seed,
        public_only,
        api,
        context,
        refusal,
        params: extra,
        later,
        query,
        size,
        message,
        dup,
    } = input;
    let set = Set::Dsa(dsa);
    let lens = dsa.lens();
    let keymgmt = set.keymgmt(provider);
    let public = set.public_of(&seed);
    let key = match public_only {
        true => keymgmt.import(PUBLIC_KEY, &[Arg::octets(c"pub", &public)]),
        false => keymgmt.import(KEYPAIR, &[Arg::octets(c"seed", &seed)]),
    };
    assert!(!key.is_null());
    let mut args: Vec<_> = context
        .map(|context| Arg::octets(c"context-string", &context.bytes()))
        .into_iter()
        .chain(refusal.map(Refusal::arg))
        .collect();
    let built = extra.is_empty() && later.is_none();
    args.extend(extra);
    let table = dsa.table(provider);
    let mut ctx = signature_ctx(provider, table);
    let params = Params::new(&args);
    // SAFETY: the context and key are live, and the parameters end.
    let begun = unsafe {
        match &api {
            SignApi::Digest(mdname) => {
                let init: DigestInit = lookup(table, SIGNATURE_DIGEST_SIGN_INIT);
                let mdname = mdname.as_ref().map(|name| {
                    CString::new(name.iter().copied().filter(|&b| b != 0).collect::<Vec<_>>())
                        .unwrap()
                });
                let begun = init(
                    ctx,
                    mdname.as_ref().map_or(null(), |name| name.as_ptr()),
                    key,
                    params.as_ptr(),
                ) == 1;
                // ML-DSA takes no digest.
                assert!(!begun || mdname.is_none_or(|name| name.is_empty()));
                begun
            }
            SignApi::Message | SignApi::Pieces(_) => {
                let init: ExchangeInit = lookup(table, SIGNATURE_SIGN_MESSAGE_INIT);
                init(ctx, key, params.as_ptr()) == 1
            }
        }
    };
    if built {
        let digest = match &api {
            SignApi::Digest(Some(name)) => name.iter().all(|&b| b == 0),
            _ => true,
        };
        let expected = digest
            && context.is_none_or(|context| context.bytes().len() <= 255)
            && refusal.is_none_or(Refusal::begins);
        assert_eq!(begun, expected);
    }
    if !begun {
        free_signature_ctx(table, ctx);
        keymgmt.free(key);
        return;
    }
    algorithm_id(dsa, table, ctx);
    let mut context = context_after(&args, Vec::new());
    if let Some(later) = &later {
        let set_params: SetParams = lookup(table, SIGNATURE_SET_CTX_PARAMS);
        // SAFETY: the context is live, and the parameters end.
        unsafe { set_params(ctx, Params::new(later).as_ptr()) };
        context = context_after(later, context);
    }
    let pieces = match api {
        SignApi::Pieces(pieces) => Some(split(&message, pieces)),
        _ => None,
    };
    if let Some(pieces) = &pieces {
        let update: Update = lookup(table, SIGNATURE_SIGN_MESSAGE_UPDATE);
        for piece in pieces {
            // SAFETY: the context is live, and the piece valid.
            assert_eq!(unsafe { update(ctx, piece.as_ptr(), piece.len()) }, 1);
        }
    }
    if dup {
        ctx = duplicate(table, ctx);
    }
    keymgmt.free(key);
    // What the sign call gets: a whole message, or none after pieces.
    let streamed = pieces.as_ref().map(|pieces| !pieces.is_empty());
    let finish = |ctx: *mut c_void, signature: *mut u8, len: &mut usize, size: usize| {
        // SAFETY: the context is live, and the signature buffer valid for
        // `size` bytes, or null.
        unsafe {
            match streamed {
                Some(_) => {
                    let sign: SignFinal = lookup(table, SIGNATURE_SIGN_MESSAGE_FINAL);
                    sign(ctx, signature, len, size)
                }
                None => {
                    let sign: DigestSign = lookup(
                        table,
                        match api {
                            SignApi::Digest(_) => SIGNATURE_DIGEST_SIGN,
                            _ => SIGNATURE_SIGN,
                        },
                    );
                    sign(ctx, signature, len, size, message.as_ptr(), message.len())
                }
            }
        }
    };
    // A message to sign and a private key to sign it with.
    let can = !public_only && streamed != Some(false);
    if query {
        let mut len = 0;
        let ok = finish(ctx, null_mut(), &mut len, 0) == 1;
        assert_eq!(ok, can);
        if ok {
            assert_eq!(len, lens.output);
        }
    }
    let mut signature = vec![0u8; size.into()];
    let mut len = 0;
    let ok = finish(ctx, signature.as_mut_ptr(), &mut len, signature.len()) == 1;
    if built {
        assert_eq!(
            ok,
            can && signature.len() >= lens.output
                && refusal.is_none_or(|refusal| !refusal.refuses_signing())
        );
    }
    if ok {
        assert_eq!(len, lens.output);
        assert!(dsa!(
            dsa,
            dsa_verify(&public, &context, &message, &signature[..len])
        ));
    }
    free_signature_ctx(table, ctx);
}

/// Checks the context reports the set's `algorithm-id`, into a buffer of
/// its length.
fn algorithm_id(dsa: Dsa, table: *const Dispatch, ctx: *mut c_void) {
    let get: GetParams = lookup(table, SIGNATURE_GET_CTX_PARAMS);
    let mut buf = [0u8; 13];
    let mut params = [
        Param {
            key: c"algorithm-id".as_ptr(),
            data_type: OCTET_STRING,
            data: buf.as_mut_ptr().cast(),
            data_size: buf.len(),
            return_size: usize::MAX,
        },
        END,
    ];
    // SAFETY: the context is live, and the buffer valid for its size.
    assert_eq!(unsafe { get(ctx, params.as_mut_ptr()) }, 1);
    assert_eq!(params[0].return_size, buf.len());
    assert_eq!(buf, dsa.algorithm_id());
}

/// A duplicate of `ctx`, which is freed.
fn duplicate(table: *const Dispatch, ctx: *mut c_void) -> *mut c_void {
    let dup: New = lookup(table, SIGNATURE_DUPCTX);
    // SAFETY: the context is live.
    let copy = unsafe { dup(ctx) };
    assert!(!copy.is_null());
    free_signature_ctx(table, ctx);
    copy
}

#[derive(Arbitrary, Debug)]
enum VerifyApi {
    /// `EVP_DigestVerify`, with any digest name.
    Digest(Option<Vec<u8>>),
    /// `EVP_PKEY_verify_message_init`, then `EVP_PKEY_verify`.
    Message,
    /// `EVP_PKEY_verify_message_init`, then the message in pieces, then
    /// `EVP_PKEY_verify_message_final` against the `signature` parameter,
    /// set as the operation begins, or after the pieces when `later`.
    Pieces { pieces: u8, later: bool },
}

/// A signature of the key's over the message, under no context string or
/// `context`, edited at `edit` if given.
#[derive(Arbitrary, Debug, Clone, Copy)]
struct Signed {
    context: Option<Context>,
    edit: Option<(u16, u8)>,
}

#[derive(Arbitrary, Debug)]
pub(crate) struct Verification {
    dsa: Dsa,
    seed: [u8; 32],
    public_only: bool,
    api: VerifyApi,
    context: Option<Context>,
    refusal: Option<Refusal>,
    params: Vec<Arg>,
    /// Whether the key signs the message, rather than `signature`.
    signed: Option<Signed>,
    signature: Vec<u8>,
    message: Vec<u8>,
    /// Whether to finish on a duplicate of the context, the original and
    /// the key freed.
    dup: bool,
}

fn verify(provider: &Provider, input: Verification) {
    let Verification {
        dsa,
        seed,
        public_only,
        api,
        context,
        refusal,
        params: extra,
        signed,
        mut signature,
        message,
        dup,
    } = input;
    let set = Set::Dsa(dsa);
    let keymgmt = set.keymgmt(provider);
    let public = set.public_of(&seed);
    if let Some(signed) = signed {
        let context = signed.context.map(Context::bytes).unwrap_or_default();
        if context.len() <= 255 {
            signature = dsa!(dsa, dsa_sign(&seed, &context, &message));
            if let Some((at, flip)) = signed.edit {
                signature = edit(signature, at, flip);
            }
        }
    }
    let key = match public_only {
        true => keymgmt.import(PUBLIC_KEY, &[Arg::octets(c"pub", &public)]),
        false => keymgmt.import(KEYPAIR, &[Arg::octets(c"seed", &seed)]),
    };
    assert!(!key.is_null());
    let late = matches!(api, VerifyApi::Pieces { later: true, .. });
    let mut args: Vec<_> = context
        .map(|context| Arg::octets(c"context-string", &context.bytes()))
        .into_iter()
        .chain(refusal.map(Refusal::arg))
        .collect();
    if matches!(api, VerifyApi::Pieces { later: false, .. }) {
        args.push(Arg::octets(c"signature", &signature));
    }
    let built = extra.is_empty();
    args.extend(extra);
    let table = dsa.table(provider);
    let mut ctx = signature_ctx(provider, table);
    let params = Params::new(&args);
    // SAFETY: the context and key are live, and the parameters end.
    let begun = unsafe {
        match &api {
            VerifyApi::Digest(mdname) => {
                let init: DigestInit = lookup(table, SIGNATURE_DIGEST_VERIFY_INIT);
                let mdname = mdname.as_ref().map(|name| {
                    CString::new(name.iter().copied().filter(|&b| b != 0).collect::<Vec<_>>())
                        .unwrap()
                });
                let begun = init(
                    ctx,
                    mdname.as_ref().map_or(null(), |name| name.as_ptr()),
                    key,
                    params.as_ptr(),
                ) == 1;
                // ML-DSA takes no digest.
                assert!(!begun || mdname.is_none_or(|name| name.is_empty()));
                begun
            }
            VerifyApi::Message | VerifyApi::Pieces { .. } => {
                let init: ExchangeInit = lookup(table, SIGNATURE_VERIFY_MESSAGE_INIT);
                init(ctx, key, params.as_ptr()) == 1
            }
        }
    };
    if built {
        let digest = match &api {
            VerifyApi::Digest(Some(name)) => name.iter().all(|&b| b == 0),
            _ => true,
        };
        // Refusals of signing alone begin a verification.
        let expected = digest
            && context.is_none_or(|context| context.bytes().len() <= 255)
            && refusal.is_none_or(Refusal::begins);
        assert_eq!(begun, expected);
    }
    if !begun {
        free_signature_ctx(table, ctx);
        keymgmt.free(key);
        return;
    }
    algorithm_id(dsa, table, ctx);
    // Once begun, the operation is pure ML-DSA under this context string,
    // whatever else the parameters set, so it answers exactly as rind does.
    let context = context_after(&args, Vec::new());
    let ok = match &api {
        VerifyApi::Digest(_) | VerifyApi::Message => {
            if dup {
                ctx = duplicate(table, ctx);
            }
            keymgmt.free(key);
            let verify: DigestVerify = lookup(
                table,
                match api {
                    VerifyApi::Digest(_) => SIGNATURE_DIGEST_VERIFY,
                    _ => SIGNATURE_VERIFY,
                },
            );
            // SAFETY: the context is live, and each buffer valid.
            let ok = unsafe {
                verify(
                    ctx,
                    signature.as_ptr(),
                    signature.len(),
                    message.as_ptr(),
                    message.len(),
                )
            } == 1;
            assert_eq!(
                ok,
                dsa!(dsa, dsa_verify(&public, &context, &message, &signature))
            );
            ok
        }
        VerifyApi::Pieces { pieces, .. } => {
            let pieces = split(&message, *pieces);
            let update: Update = lookup(table, SIGNATURE_VERIFY_MESSAGE_UPDATE);
            for piece in &pieces {
                // SAFETY: the context is live, and the piece valid.
                assert_eq!(unsafe { update(ctx, piece.as_ptr(), piece.len()) }, 1);
            }
            // The signature checked is the last one set.
            let checked = if late {
                let set_params: SetParams = lookup(table, SIGNATURE_SET_CTX_PARAMS);
                let late = [Arg::octets(c"signature", &signature)];
                // SAFETY: the context is live, and the parameters end.
                assert_eq!(unsafe { set_params(ctx, Params::new(&late).as_ptr()) }, 1);
                Some(&signature[..])
            } else {
                first(&args, c"signature").and_then(octets)
            };
            if dup {
                ctx = duplicate(table, ctx);
            }
            keymgmt.free(key);
            let verify: VerifyFinal = lookup(table, SIGNATURE_VERIFY_MESSAGE_FINAL);
            // SAFETY: the context is live.
            let ok = unsafe { verify(ctx) } == 1;
            let expected = !pieces.is_empty()
                && checked.is_some_and(|checked| {
                    dsa!(dsa, dsa_verify(&public, &context, &message, checked))
                });
            assert_eq!(ok, expected);
            ok
        }
    };
    // The key's own signature under the operation's context verifies.
    if let Some(Signed {
        context: signed,
        edit: None,
    }) = signed
    {
        let empty = matches!(api, VerifyApi::Pieces { pieces, .. } if pieces % 8 == 0);
        if built && !empty && signed.map(Context::bytes).unwrap_or_default() == context {
            assert!(ok, "a signature of the key must verify");
        }
    }
    free_signature_ctx(table, ctx);
}
