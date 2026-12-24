// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Hybrid public key encryption: [RFC 9180]'s base mode and secret export,
//! with [draft-ietf-hpke-pq]'s post-quantum KEMs.
//!
//! [RFC 9180]: https://www.rfc-editor.org/rfc/rfc9180.html
//! [draft-ietf-hpke-pq]: https://datatracker.ietf.org/doc/draft-ietf-hpke-pq/

use alloc::boxed::Box;
use core::fmt;

use super::agreement;
use super::digest::Digest;
use super::hkdf::{self, Prk};
use super::hmac;
use super::kem::{self, MlKem512, MlKem768, MlKem1024, XWing};
use super::signature::Buffer;
use crate::error::{Error, KeyFormatError};
use crate::mid::sha3::Shake256Sponge;
use crate::{aead, low};

/// A KEM: a Diffie-Hellman group and the KDF that makes its shared secret
/// (RFC 9180 section 4.1), or a post-quantum KEM (draft-ietf-hpke-pq).
pub struct Kem {
    id: u16,
    name: &'static str,
    ops: &'static Ops,
    #[cfg(test)]
    dh: Option<&'static DhKem>,
    #[cfg(test)]
    public_len: usize,
    private_len: usize,
}

type Derive = fn(&'static Kem, &[u8]) -> Result<(Decap, Encap), Error>;
type Load = fn(&[u8]) -> Result<(Decap, Encap), Error>;

// Only a KEM's static names its constructors. Once built, agreement keys
// carry their curve's operations and boxed keys carry their KEM's.
struct Ops {
    generate: fn() -> Result<(Decap, Encap), Error>,
    derive: Derive,
    load: Load,
    parse: fn(&[u8]) -> Result<Encap, Error>,
}

/// A DHKEM's group, KDF, and encodings.
struct DhKem {
    agreement: &'static agreement::Algorithm,
    kdf: &'static hkdf::Algorithm,
    /// Npk and Nenc: an uncompressed point, or X25519's 32 bytes.
    public_len: usize,
    /// Nsk: a serialized private key.
    scalar_len: usize,
    /// How `DeriveKeyPair` makes a key from its pseudorandom key: X25519
    /// takes any bytes, and a NIST curve rejection-samples candidates with
    /// their first byte masked by this.
    candidate_mask: Option<u8>,
}

// Keep the function pointers behind a single boundary for the HPKE translation.
impl Kem {
    fn generate_pair(&'static self) -> Result<(Decap, Encap), Error> {
        (self.ops.generate)()
    }

    fn derive_pair(&'static self, ikm: &[u8]) -> Result<(Decap, Encap), Error> {
        (self.ops.derive)(self, ikm)
    }

    fn load(&'static self, bytes: &[u8]) -> Result<(Decap, Encap), Error> {
        (self.ops.load)(bytes)
    }

    fn parse(&'static self, bytes: &[u8]) -> Result<Encap, Error> {
        (self.ops.parse)(bytes)
    }
}

impl fmt::Debug for Kem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name)
    }
}

macro_rules! dhkem {
    ($id:expr, $name:literal, $dh:expr) => {{
        const DH: &DhKem = &$dh;
        Kem {
            id: $id,
            name: $name,
            private_len: DH.scalar_len,
            #[cfg(test)]
            dh: Some(DH),
            #[cfg(test)]
            public_len: DH.public_len,
            ops: &Ops {
                generate: || Ok(DH.pair(agreement::PrivateKey::generate(DH.agreement)?)),
                derive: |kem, ikm| DH.derive_dh(kem, ikm),
                load: |bytes| Ok(DH.pair(agreement::PrivateKey::from_scalar(DH.agreement, bytes)?)),
                parse: |bytes| DH.parse(bytes),
            },
        }
    }};
}

// The concrete handle types keep the generic function tables behind the
// dispatch boundary. See UPSTREAM.md, "Aeneas cannot translate several kinds of Rust".
macro_rules! handles {
    ($alg:ident, $private:ident, $public:ident) => {
        struct $private(Private<$alg>);

        impl $private {
            fn serialize(&self) -> PrivateKeyBytes {
                self.0.serialize()
            }

            fn decap(&self, kem: &'static Kem, enc: &[u8]) -> Result<SharedSecret, Error> {
                self.0.decapsulate(kem, enc)
            }
        }

        #[derive(Clone)]
        struct $public(Public<$alg>);

        impl $public {
            fn serialize(&self) -> &[u8] {
                self.0.serialize()
            }

            fn encap(&self, kem: &'static Kem) -> Result<(Enc, SharedSecret), Error> {
                self.0.encapsulate(kem)
            }
        }
    };
}

handles!(MlKem512, MlKem512Private, MlKem512Public);
handles!(MlKem768, MlKem768Private, MlKem768Public);
handles!(MlKem1024, MlKem1024Private, MlKem1024Public);
handles!(XWing, XWingPrivate, XWingPublic);

macro_rules! pqkem {
    ($id:expr, $name:literal, $alg:ident, $private:ident, $public:ident, $public_len:literal) => {{
        fn pair(key: kem::DecapsulationKey<$alg>) -> (Decap, Encap) {
            let public = Encap::$alg($public(Public::new(key.public_key().clone())));
            (Decap::$alg($private(Private::new(key))), public)
        }
        Kem {
            id: $id,
            name: $name,
            private_len: core::mem::size_of::<<$alg as kem::Algorithm>::Seed>(),
            #[cfg(test)]
            dh: None,
            #[cfg(test)]
            public_len: $public_len,
            ops: &Ops {
                generate: || Ok(pair(kem::DecapsulationKey::generate()?)),
                derive: |kem, ikm| {
                    let mut bytes = [0u8; MAX_PRIVATE_LEN];
                    let bytes = bytes.get_mut(..kem.private_len).ok_or(Error::WrongLength)?;
                    labeled_derive_seed(kem, ikm, bytes)?;
                    Ok(pair(kem::DecapsulationKey::from_seed(bytes)?))
                },
                load: |bytes| Ok(pair(kem::DecapsulationKey::from_seed(bytes)?)),
                parse: |bytes| {
                    Ok(Encap::$alg($public(Public::new(
                        kem::EncapsulationKey::new(bytes)?,
                    ))))
                },
            },
        }
    }};
}

/// DHKEM(X25519, HKDF-SHA256).
pub static DHKEM_X25519_HKDF_SHA256: Kem = dhkem!(
    0x0020,
    "DHKEM(X25519, HKDF-SHA256)",
    DhKem {
        agreement: &agreement::X25519,
        kdf: &hkdf::HKDF_SHA256,
        public_len: 32,
        scalar_len: 32,
        candidate_mask: None,
    }
);

/// DHKEM(P-256, HKDF-SHA256).
pub static DHKEM_P256_HKDF_SHA256: Kem = dhkem!(
    0x0010,
    "DHKEM(P-256, HKDF-SHA256)",
    DhKem {
        agreement: &agreement::ECDH_P256,
        kdf: &hkdf::HKDF_SHA256,
        public_len: 65,
        scalar_len: 32,
        candidate_mask: Some(0xff),
    }
);

/// DHKEM(P-384, HKDF-SHA384).
pub static DHKEM_P384_HKDF_SHA384: Kem = dhkem!(
    0x0011,
    "DHKEM(P-384, HKDF-SHA384)",
    DhKem {
        agreement: &agreement::ECDH_P384,
        kdf: &hkdf::HKDF_SHA384,
        public_len: 97,
        scalar_len: 48,
        candidate_mask: Some(0xff),
    }
);

/// DHKEM(P-521, HKDF-SHA512).
pub static DHKEM_P521_HKDF_SHA512: Kem = dhkem!(
    0x0012,
    "DHKEM(P-521, HKDF-SHA512)",
    DhKem {
        agreement: &agreement::ECDH_P521,
        kdf: &hkdf::HKDF_SHA512,
        public_len: 133,
        scalar_len: 66,
        candidate_mask: Some(0x01),
    }
);

/// ML-KEM-512 (draft-ietf-hpke-pq section 3).
pub static ML_KEM_512: Kem = pqkem!(
    0x0040,
    "ML-KEM-512",
    MlKem512,
    MlKem512Private,
    MlKem512Public,
    800
);

/// ML-KEM-768 (draft-ietf-hpke-pq section 3).
pub static ML_KEM_768: Kem = pqkem!(
    0x0041,
    "ML-KEM-768",
    MlKem768,
    MlKem768Private,
    MlKem768Public,
    1184
);

/// ML-KEM-1024 (draft-ietf-hpke-pq section 3).
pub static ML_KEM_1024: Kem = pqkem!(
    0x0042,
    "ML-KEM-1024",
    MlKem1024,
    MlKem1024Private,
    MlKem1024Public,
    1568
);

/// MLKEM768-X25519, which is [`XWing`](crate::kem::XWing) (draft-ietf-hpke-pq section 4).
pub static MLKEM768_X25519: Kem = pqkem!(
    0x647a,
    "MLKEM768-X25519",
    XWing,
    XWingPrivate,
    XWingPublic,
    1216
);

/// The KDF of a suite's key schedule (RFC 9180 section 7.2).
pub struct Kdf {
    id: u16,
    hkdf: &'static hkdf::Algorithm,
}

impl fmt::Debug for Kdf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.hkdf.fmt(f)
    }
}

/// HKDF-SHA256.
pub static HKDF_SHA256: Kdf = Kdf {
    id: 0x0001,
    hkdf: &hkdf::HKDF_SHA256,
};

/// HKDF-SHA384.
pub static HKDF_SHA384: Kdf = Kdf {
    id: 0x0002,
    hkdf: &hkdf::HKDF_SHA384,
};

/// HKDF-SHA512.
pub static HKDF_SHA512: Kdf = Kdf {
    id: 0x0003,
    hkdf: &hkdf::HKDF_SHA512,
};

/// The AEAD a suite seals with (RFC 9180 section 7.3).
pub struct Aead {
    id: u16,
    algorithm: &'static aead::Algorithm,
}

impl fmt::Debug for Aead {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.algorithm.fmt(f)
    }
}

/// AES-128-GCM.
pub static AES_128_GCM: Aead = Aead {
    id: 0x0001,
    algorithm: &aead::AES_128_GCM,
};

/// AES-256-GCM.
pub static AES_256_GCM: Aead = Aead {
    id: 0x0002,
    algorithm: &aead::AES_256_GCM,
};

/// ChaCha20-Poly1305.
pub static CHACHA20_POLY1305: Aead = Aead {
    id: 0x0003,
    algorithm: &aead::CHACHA20_POLY1305,
};

/// The export-only AEAD identifier, which an [`Exporter`]'s key schedule
/// names in place of an AEAD's.
const EXPORT_ONLY: u16 = 0xffff;

/// The KDF and AEAD a [`Sender`] and [`Recipient`] derive their keys with.
///
/// The KEM, the suite's third part, is the key's: every combination is
/// valid. An [`Exporter`] takes a [`Kdf`] alone.
#[derive(Clone, Copy, Debug)]
pub struct Suite {
    /// The key schedule's KDF.
    pub kdf: &'static Kdf,
    /// The AEAD that seals and opens messages.
    pub aead: &'static Aead,
}

/// A recipient's private key, wiped on drop.
pub struct PrivateKey {
    key: Decap,
    public: PublicKey,
}

// `repr(u8)` puts `Dh` at tag zero, and an agreement key is valid all zero,
// so all-bits-zero is a valid value, which `PrivateKey`'s drop leaves. A
// post-quantum key is boxed, so a DHKEM's key stays small, and wipes itself
// when freed.
#[expect(
    clippy::large_enum_variant,
    reason = "a DHKEM's key stays inline, which boxing would allocate for"
)]
#[repr(u8)]
enum Decap {
    Dh(agreement::PrivateKey, low::ZeroableRef<DhKem>),
    MlKem512(MlKem512Private),
    MlKem768(MlKem768Private),
    MlKem1024(MlKem1024Private),
    XWing(XWingPrivate),
}

// SAFETY: all-zero is the `Dh` variant, as `Decap` says.
low::zeroable!(unsafe impl Zeroable for Decap);

impl DhKem {
    fn pair(&'static self, key: agreement::PrivateKey) -> (Decap, Encap) {
        let dh = low::ZeroableRef::new(self);
        let public = Encap::Dh(key.public_key().clone(), dh);
        (Decap::Dh(key, dh), public)
    }

    fn parse(&'static self, bytes: &[u8]) -> Result<Encap, Error> {
        if bytes.len() != self.public_len {
            return Err(KeyFormatError::WrongLength.into());
        }
        // `agreement::PublicKey` takes a hybrid point and keeps it
        // uncompressed, but RFC 9180 defines only the uncompressed
        // one, and the key schedule hashes a key as serialized.
        if self.candidate_mask.is_some() && matches!(bytes.first(), Some(0x06 | 0x07)) {
            return Err(KeyFormatError::PointEncoding.into());
        }
        Ok(Encap::Dh(
            agreement::PublicKey::new(self.agreement, bytes)?,
            low::ZeroableRef::new(self),
        ))
    }

    fn derive_dh(&'static self, kem: &'static Kem, ikm: &[u8]) -> Result<(Decap, Encap), Error> {
        let labels = Labels::for_kem(kem, self.kdf);
        let prk = labels.extract_prk(b"", b"dkp_prk", ikm);
        let key = match self.candidate_mask {
            None => {
                let bytes = labels.expand_scalar(&prk, b"sk", b"", self.scalar_len, 0xff);
                #[expect(
                    clippy::indexing_slicing,
                    reason = "DHKEM scalars fit in MAX_PRIVATE_LEN"
                )]
                agreement::PrivateKey::from_scalar(self.agreement, &bytes[..self.scalar_len])?
            }
            Some(mask) => derive_nist(self.agreement, labels, prk, self.scalar_len, mask)?,
        };
        Ok(self.pair(key))
    }
}

fn derive_nist(
    agreement: &'static agreement::Algorithm,
    labels: Labels,
    prk: Prk,
    len: usize,
    mask: u8,
) -> Result<agreement::PrivateKey, Error> {
    // Whether a candidate is below the group order is public, as for an
    // ECDSA nonce: a rejected one says nothing of the one kept.
    // Capture the descriptor as a handle so Aeneas can end the closure borrow.
    let agreement = low::ZeroableRef::new(agreement);
    (0..=u8::MAX)
        .find_map(move |counter| {
            let bytes = labels.expand_scalar(&prk, b"candidate", &[counter], len, mask);
            #[expect(
                clippy::indexing_slicing,
                reason = "DHKEM scalars fit in MAX_PRIVATE_LEN"
            )]
            agreement::PrivateKey::from_scalar(agreement.get(), &bytes[..len]).ok()
        })
        .ok_or(KeyFormatError::ScalarOutOfRange.into())
}

// Rust's implicit drop glue for an enum would otherwise reference every
// boxed key's destructor. Route that through the same table as the key's
// operations, including when unwinding before the parent key is built.
// A wiped `Decap` or `Encap` is its `Dh` variant, so a `Key` is never zero
// and its table needs no `ZeroableRef`.
struct Key<T: 'static, F: 'static> {
    key: core::mem::ManuallyDrop<low::ZeroableBox<T>>,
    ops: &'static KeyOps<T, F>,
}

// admin/drop-glue resolves the call through `free`, at offset 0, to a
// `ZeroableBox::free`, so only `new` builds a table, and nothing else sets it.
#[repr(C)]
struct KeyOps<T, F> {
    free: fn(&mut low::ZeroableBox<T>),
    functions: F,
}

impl<T, F> KeyOps<T, F> {
    const fn new(functions: F) -> Self {
        Self {
            free: low::ZeroableBox::free,
            functions,
        }
    }
}

impl<T, F> Key<T, F> {
    fn get(&self) -> &T {
        self.key.get()
    }

    // A call of its own, in which admin/drop-glue resolves the table's `free`.
    #[inline(never)]
    fn free(&mut self) {
        (self.ops.free)(&mut self.key);
    }
}

impl<T, F> Drop for Key<T, F> {
    fn drop(&mut self) {
        self.free();
    }
}

type Private<A> = Key<kem::DecapsulationKey<A>, PrivateOps<A>>;
type Decapsulate<A> =
    fn(&'static Kem, &kem::DecapsulationKey<A>, &[u8]) -> Result<SharedSecret, Error>;

struct PrivateOps<A: kem::Algorithm> {
    serialize: fn(&kem::DecapsulationKey<A>) -> PrivateKeyBytes,
    decapsulate: Decapsulate<A>,
}

impl<A: kem::Algorithm> Private<A> {
    fn new(key: kem::DecapsulationKey<A>) -> Self {
        Self {
            key: core::mem::ManuallyDrop::new(low::ZeroableBox::new(key)),
            ops: const {
                &KeyOps::new(PrivateOps {
                    serialize: |key| {
                        // HPKE always generates or loads a key from its seed.
                        let seed = key.to_seed().expect("an HPKE key keeps its seed");
                        PrivateKeyBytes::new(seed.as_ref())
                    },
                    decapsulate,
                })
            },
        }
    }

    fn serialize(&self) -> PrivateKeyBytes {
        (self.ops.functions.serialize)(self.get())
    }

    fn decapsulate(&self, kem: &'static Kem, enc: &[u8]) -> Result<SharedSecret, Error> {
        (self.ops.functions.decapsulate)(kem, self.get(), enc)
    }
}

type Public<A> = Key<kem::EncapsulationKey<A>, PublicOps<A>>;
type Encapsulate<A> =
    fn(&'static Kem, &kem::EncapsulationKey<A>) -> Result<(Enc, SharedSecret), Error>;

struct PublicOps<A: kem::Algorithm> {
    serialize: fn(&kem::EncapsulationKey<A>) -> &[u8],
    encapsulate: Encapsulate<A>,
    clone: fn(&kem::EncapsulationKey<A>) -> Public<A>,
}

impl<A: kem::Algorithm> Public<A> {
    fn new(key: kem::EncapsulationKey<A>) -> Self {
        Self {
            key: core::mem::ManuallyDrop::new(low::ZeroableBox::new(key)),
            ops: const {
                &KeyOps::new(PublicOps {
                    serialize: AsRef::as_ref,
                    encapsulate,
                    clone: |key| Self::new(key.clone()),
                })
            },
        }
    }

    fn serialize(&self) -> &[u8] {
        (self.ops.functions.serialize)(self.get())
    }

    fn encapsulate(&self, kem: &'static Kem) -> Result<(Enc, SharedSecret), Error> {
        (self.ops.functions.encapsulate)(kem, self.get())
    }
}

impl<A: kem::Algorithm> Clone for Public<A> {
    fn clone(&self) -> Self {
        (self.ops.functions.clone)(self.get())
    }
}

impl Decap {
    /// Frees a post-quantum key, which wipes itself.
    fn free(&mut self) {
        match self {
            Self::Dh(..) => {}
            Self::MlKem512(key) => key.0.free(),
            Self::MlKem768(key) => key.0.free(),
            Self::MlKem1024(key) => key.0.free(),
            Self::XWing(key) => key.0.free(),
        }
    }
}

impl PrivateKey {
    /// Generates a key for `kem` from the system random source.
    pub fn generate(kem: &'static Kem) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        Ok(Self::new(kem, kem.generate_pair()?))
    }

    /// Derives a key for `kem` from `ikm`, as its `DeriveKeyPair` does: RFC
    /// 9180 section 7.1.3's for a DHKEM, and draft-ietf-hpke-pq's, which
    /// draws the seed `from_bytes` loads from SHAKE256, for the others.
    ///
    /// RFC 9180 asks for at least the KEM's private key length of `ikm`, all
    /// of it entropy, but takes any length, as MLS's P-521 suite, which
    /// derives keys from 64 bytes, needs.
    pub fn derive(kem: &'static Kem, ikm: &[u8]) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        Ok(Self::new(kem, kem.derive_pair(ikm)?))
    }

    /// Loads a key for `kem` from its serialization (RFC 9180 section
    /// 7.1.2, and draft-ietf-hpke-pq's): X25519's 32 bytes, any value; a
    /// NIST curve's big-endian scalar, exactly the curve's length and refused
    /// unless it is from 1 to n - 1; ML-KEM's 64-byte seed, `d || z`; or
    /// MLKEM768-X25519's 32-byte seed.
    pub fn from_bytes(kem: &'static Kem, bytes: &[u8]) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        Ok(Self::new(kem, kem.load(bytes)?))
    }

    /// Serializes the key as [`Self::from_bytes`] loads it.
    ///
    /// An X25519 key's bytes are those it was loaded or derived from,
    /// unclamped, as RFC 9180's test vectors, its erratum 7121, and its
    /// revision serialize them.
    pub fn to_bytes(&self) -> PrivateKeyBytes {
        let _entry = low::Entry::new_secret();
        match &self.key {
            Decap::Dh(key, _) => PrivateKeyBytes::new(key.to_scalar().as_ref()),
            Decap::MlKem512(key) => key.serialize(),
            Decap::MlKem768(key) => key.serialize(),
            Decap::MlKem1024(key) => key.serialize(),
            Decap::XWing(key) => key.serialize(),
        }
    }

    /// Returns the public key to send to senders.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// Returns the key's KEM.
    pub fn kem(&self) -> &'static Kem {
        self.public.kem()
    }

    fn new(kem: &'static Kem, (key, key_bytes): (Decap, Encap)) -> Self {
        let public = PublicKey {
            kem: low::ZeroableRef::new(kem),
            key: key_bytes,
        };
        Self { key, public }
    }

    /// `Decap` (RFC 9180 section 4.1): the shared secret `enc` encapsulates.
    fn decapsulate(&self, enc: &[u8]) -> Result<SharedSecret, Error> {
        let kem = self.kem();
        match &self.key {
            Decap::Dh(key, dh) => {
                let dh = dh.get();
                // RFC 9180 serializes a point uncompressed, but a compressed
                // or hybrid one is taken too, as aws-lc-rs takes it;
                // `kem_context` hashes `enc` as sent.
                let peer = agreement::PublicKey::new(dh.agreement, enc)?;
                let shared = key.agree(peer.as_ref())?;
                Ok(SharedSecret::dh(
                    kem,
                    dh.kdf,
                    shared.as_ref(),
                    enc,
                    key.public_key().as_ref(),
                ))
            }
            Decap::MlKem512(key) => key.decap(kem, enc),
            Decap::MlKem768(key) => key.decap(kem, enc),
            Decap::MlKem1024(key) => key.decap(kem, enc),
            Decap::XWing(key) => key.decap(kem, enc),
        }
    }
}

/// A post-quantum KEM's `Decap`, whose shared secret is HPKE's.
///
/// A ciphertext of the wrong length is refused, as draft-ietf-hpke-pq's
/// `DecapError`; any other decapsulates, a tampered one to an unrelated
/// secret, so its first message fails to open.
fn decapsulate<A: kem::Algorithm>(
    kem: &'static Kem,
    key: &kem::DecapsulationKey<A>,
    enc: &[u8],
) -> Result<SharedSecret, Error> {
    let ciphertext =
        kem::Ciphertext::<A>::new(enc).map_err(|_| Error::from(KeyFormatError::WrongLength))?;
    Ok(SharedSecret::kem(
        kem,
        key.decapsulate(&ciphertext).as_ref(),
    ))
}

// SAFETY: a `Decap`, an `Encap`, and a `ZeroableRef`.
low::zeroable!(unsafe impl Zeroable for PrivateKey);

impl Drop for PrivateKey {
    fn drop(&mut self) {
        // A boxed post-quantum key wipes itself as it is freed. The KEM is not
        // secret, but a key type wipes its whole value, leaving the zero `Dh`
        // variant, whose drop wipes it again.
        self.key.free();
        self.public.key.free();
        low::zeroise_value(self);
    }
}

impl fmt::Debug for PrivateKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PrivateKey")
            .field("kem", self.kem())
            .finish_non_exhaustive()
    }
}

/// A private key as [`PrivateKey::to_bytes`] serializes it, wiped on drop.
pub struct PrivateKeyBytes(Buffer<MAX_PRIVATE_LEN>);

impl PrivateKeyBytes {
    fn new(bytes: &[u8]) -> Self {
        Self(Buffer::from_slice(bytes))
    }
}

impl AsRef<[u8]> for PrivateKeyBytes {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl fmt::Debug for PrivateKeyBytes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PrivateKeyBytes").finish_non_exhaustive()
    }
}

impl Drop for PrivateKeyBytes {
    fn drop(&mut self) {
        low::zeroise_value(&mut self.0);
    }
}

/// A recipient's public key.
#[derive(Clone)]
pub struct PublicKey {
    kem: low::ZeroableRef<Kem>,
    key: Encap,
}

// As `Decap`.
#[derive(Clone)]
#[repr(u8)]
enum Encap {
    Dh(agreement::PublicKey, low::ZeroableRef<DhKem>),
    MlKem512(MlKem512Public),
    MlKem768(MlKem768Public),
    MlKem1024(MlKem1024Public),
    XWing(XWingPublic),
}

// SAFETY: all-zero is the `Dh` variant of an all-zero agreement key.
low::zeroable!(unsafe impl Zeroable for Encap);

impl Encap {
    /// As [`Decap::free`].
    fn free(&mut self) {
        match self {
            Self::Dh(..) => {}
            Self::MlKem512(key) => key.0.free(),
            Self::MlKem768(key) => key.0.free(),
            Self::MlKem1024(key) => key.0.free(),
            Self::XWing(key) => key.0.free(),
        }
    }
}

impl PublicKey {
    /// Parses a public key for `kem` from its serialization (RFC 9180
    /// section 7.1.1, and draft-ietf-hpke-pq's): X25519's 32 bytes, any
    /// value; a NIST curve's uncompressed point, refused off the curve; or a
    /// post-quantum encapsulation key, refused unless its ML-KEM key passes
    /// FIPS 203's modulus check.
    pub fn new(kem: &'static Kem, bytes: &[u8]) -> Result<Self, Error> {
        let key = kem.parse(bytes)?;
        Ok(Self {
            kem: low::ZeroableRef::new(kem),
            key,
        })
    }

    /// Returns the key's KEM.
    pub fn kem(&self) -> &'static Kem {
        self.kem.get()
    }

    /// `Encap` (RFC 9180 section 4.1) of a DHKEM: a fresh shared secret and
    /// its encapsulation, under `ephemeral`.
    fn encapsulate_dh(
        &self,
        peer: &agreement::PublicKey,
        dh: &DhKem,
        ephemeral: &agreement::PrivateKey,
    ) -> Result<(EncapsulatedKey, SharedSecret), Error> {
        let kem = self.kem();
        let shared = ephemeral.agree(peer.as_ref())?;
        let enc = ephemeral.public_key();
        let secret = SharedSecret::dh(kem, dh.kdf, shared.as_ref(), enc.as_ref(), peer.as_ref());
        Ok((EncapsulatedKey(Enc::Dh(enc.clone())), secret))
    }

    /// `Encap` (RFC 9180 section 4.1): a fresh shared secret and its
    /// encapsulation.
    fn encapsulate(&self) -> Result<(EncapsulatedKey, SharedSecret), Error> {
        let kem = self.kem();
        let (enc, secret) = match &self.key {
            Encap::Dh(peer, dh) => {
                let dh = dh.get();
                let ephemeral = agreement::PrivateKey::generate(dh.agreement)?;
                return self.encapsulate_dh(peer, dh, &ephemeral);
            }
            Encap::MlKem512(key) => key.encap(kem)?,
            Encap::MlKem768(key) => key.encap(kem)?,
            Encap::MlKem1024(key) => key.encap(kem)?,
            Encap::XWing(key) => key.encap(kem)?,
        };
        Ok((EncapsulatedKey(enc), secret))
    }
}

/// A post-quantum KEM's `Encap`, whose shared secret is HPKE's.
fn encapsulate<A: kem::Algorithm>(
    kem: &'static Kem,
    key: &kem::EncapsulationKey<A>,
) -> Result<(Enc, SharedSecret), Error> {
    let (ciphertext, secret) = key.encapsulate()?;
    Ok((
        Enc::kem(ciphertext.as_ref()),
        SharedSecret::kem(kem, secret.as_ref()),
    ))
}

impl AsRef<[u8]> for PublicKey {
    fn as_ref(&self) -> &[u8] {
        match &self.key {
            Encap::Dh(key, _) => key.as_ref(),
            Encap::MlKem512(key) => key.serialize(),
            Encap::MlKem768(key) => key.serialize(),
            Encap::MlKem1024(key) => key.serialize(),
            Encap::XWing(key) => key.serialize(),
        }
    }
}

impl fmt::Debug for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PublicKey")
            .field("kem", self.kem())
            .field("key", &self.as_ref())
            .finish()
    }
}

/// The encapsulated key a sender sends with its messages, `enc` in RFC 9180.
#[derive(Clone)]
pub struct EncapsulatedKey(Enc);

/// A DHKEM's ephemeral public key, or a post-quantum KEM's ciphertext, boxed
/// so a DHKEM's stays small.
#[derive(Clone)]
enum Enc {
    Dh(agreement::PublicKey),
    Kem(Box<[u8]>),
}

impl Enc {
    fn kem(ciphertext: &[u8]) -> Self {
        Self::Kem(ciphertext.into())
    }
}

impl AsRef<[u8]> for EncapsulatedKey {
    fn as_ref(&self) -> &[u8] {
        match &self.0 {
            Enc::Dh(key) => key.as_ref(),
            Enc::Kem(ciphertext) => ciphertext,
        }
    }
}

impl fmt::Debug for EncapsulatedKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("EncapsulatedKey")
            .field(&self.as_ref())
            .finish()
    }
}

/// A sender's context, which seals messages in order and exports secrets;
/// wiped on drop.
pub struct Sender {
    sealing: Sealing,
    exporter: Exporter,
}

impl Sender {
    /// Encapsulates a fresh secret to `public_key` and derives a context
    /// from it for `suite` and `info`, as RFC 9180's `SetupBaseS` does.
    ///
    /// Returns the encapsulated key the recipient needs. Fails with
    /// [`Error::KeyRejected`] when X25519 agreement with `public_key` gives
    /// all zeroes, as it does for a small-order point.
    pub fn new(
        suite: Suite,
        public_key: &PublicKey,
        info: &[u8],
    ) -> Result<(EncapsulatedKey, Self), Error> {
        let _entry = low::Entry::new_secret();
        let (enc, secret) = public_key.encapsulate()?;
        Ok((enc, Self::schedule(suite, &secret, info)))
    }

    fn schedule(suite: Suite, secret: &SharedSecret, info: &[u8]) -> Self {
        let (sealing, exporter) = schedule(suite, secret, info);
        Self { sealing, exporter }
    }

    /// Encrypts `in_out` in place under the next sequence number and appends
    /// the tag.
    ///
    /// Fails with [`Error::WrongLength`], leaving `in_out` unchanged and the
    /// sequence number where it was, past the AEAD's limits (see
    /// [`aead::Key::seal_in_place_separate_tag`]), and with
    /// [`Error::MessageLimitReached`] after 2^64 - 1 messages.
    pub fn seal_in_place_append_tag<InOut>(
        &mut self,
        aad: &[u8],
        in_out: &mut InOut,
    ) -> Result<(), Error>
    where
        InOut: AsMut<[u8]> + for<'a> Extend<&'a u8>,
    {
        let _entry = low::Entry::new_secret();
        let (nonce, next) = self.sealing.step()?;
        let tag = self
            .sealing
            .key
            .seal_in_place_separate_tag(nonce, aad, in_out.as_mut())?;
        // Commit before calling user code: a panic in extend must not reuse a nonce.
        self.sealing.seq = next;
        in_out.extend(tag.as_ref());
        Ok(())
    }

    /// Fills `out` with the secret RFC 9180's `Export` derives for
    /// `exporter_context` (section 5.3).
    ///
    /// Fails as [`Exporter::export`] does.
    pub fn export(&self, exporter_context: &[u8], out: &mut [u8]) -> Result<(), Error> {
        self.exporter.export(exporter_context, out)
    }
}

// SAFETY: all-zero is a valid AEAD key, as `aead::Key`'s drop requires, a valid
// HMAC key in the exporter's `Prk`, and plain bytes and integers otherwise.
low::zeroable!(unsafe impl Zeroable for Sender);

impl Drop for Sender {
    fn drop(&mut self) {
        // The key's own drop runs after this wipe, too late to free its heap.
        self.sealing.key.release();
        low::zeroise_value(self);
    }
}

impl fmt::Debug for Sender {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Sender").finish_non_exhaustive()
    }
}

/// A recipient's context, which opens messages in the order they were sealed
/// and exports secrets; wiped on drop.
pub struct Recipient {
    sealing: Sealing,
    exporter: Exporter,
}

impl Recipient {
    /// Decapsulates `enc` with `private_key` and derives the sender's context
    /// from it for `suite` and `info`, as RFC 9180's `SetupBaseR` does.
    ///
    /// For a DHKEM, fails with [`Error::KeyRejected`] when `enc` is not a
    /// public key of the key's KEM, or X25519 agreement with it gives all
    /// zeroes. Beside what [`PublicKey::new`] parses, `enc` may be a
    /// compressed or hybrid NIST point, as aws-lc-rs takes one, which the key
    /// schedule hashes as sent. For a post-quantum KEM, `enc` is a ciphertext,
    /// refused only at the wrong length: implicit rejection decapsulates any
    /// other to an unrelated secret, so a tampered one fails at the first
    /// [`Self::open_in_place`].
    pub fn new(
        suite: Suite,
        private_key: &PrivateKey,
        enc: &[u8],
        info: &[u8],
    ) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        let secret = private_key.decapsulate(enc)?;
        let (sealing, exporter) = schedule(suite, &secret, info);
        Ok(Self { sealing, exporter })
    }

    /// Decrypts and verifies `in_out`, the next message's ciphertext followed
    /// by its tag, and returns the plaintext at its front.
    ///
    /// A message that fails leaves the sequence number where it was, so the
    /// next one still opens. Fails as [`aead::Key::open_in_place`] does, and
    /// with [`Error::MessageLimitReached`] after 2^64 - 1 messages.
    pub fn open_in_place<'a>(
        &mut self,
        aad: &[u8],
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        let _entry = low::Entry::new_secret();
        match self.sealing.step() {
            Ok((nonce, next)) => {
                let result = self.sealing.key.open_in_place(nonce, aad, in_out);
                if result.is_ok() {
                    self.sealing.seq = next;
                }
                result
            }
            Err(e) => Err(e),
        }
    }

    /// Fills `out` with the secret RFC 9180's `Export` derives for
    /// `exporter_context` (section 5.3).
    ///
    /// Fails as [`Exporter::export`] does.
    pub fn export(&self, exporter_context: &[u8], out: &mut [u8]) -> Result<(), Error> {
        self.exporter.export(exporter_context, out)
    }
}

// SAFETY: as `Sender`.
low::zeroable!(unsafe impl Zeroable for Recipient);

impl Drop for Recipient {
    fn drop(&mut self) {
        // The key's own drop runs after this wipe, too late to free its heap.
        self.sealing.key.release();
        low::zeroise_value(self);
    }
}

impl fmt::Debug for Recipient {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Recipient").finish_non_exhaustive()
    }
}

/// An export-only context (RFC 9180 section 5.3), which derives secrets but
/// seals and opens nothing; wiped on drop.
pub struct Exporter {
    secret: Prk,
    /// The key schedule's `suite_id`, which `Export` labels with.
    suite_id: [u8; 10],
}

impl Exporter {
    /// Encapsulates a fresh secret to `public_key` and derives an
    /// export-only context from it with `kdf` and `info`.
    ///
    /// Returns the encapsulated key the recipient needs, and fails as
    /// [`Sender::new`] does.
    pub fn sender(
        kdf: &'static Kdf,
        public_key: &PublicKey,
        info: &[u8],
    ) -> Result<(EncapsulatedKey, Self), Error> {
        let _entry = low::Entry::new_secret();
        let (enc, secret) = public_key.encapsulate()?;
        Ok((enc, Self::schedule(kdf, &secret, info)))
    }

    /// Decapsulates `enc` with `private_key` and derives the sender's
    /// export-only context from it with `kdf` and `info`.
    ///
    /// Fails as [`Recipient::new`] does.
    pub fn recipient(
        kdf: &'static Kdf,
        private_key: &PrivateKey,
        enc: &[u8],
        info: &[u8],
    ) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        let secret = private_key.decapsulate(enc)?;
        Ok(Self::schedule(kdf, &secret, info))
    }

    fn schedule(kdf: &'static Kdf, secret: &SharedSecret, info: &[u8]) -> Self {
        let labels = Labels::hpke(secret.kem, kdf, EXPORT_ONLY);
        KeySchedule::new(&labels, secret, info).exporter(&labels)
    }

    /// Fills `out` with the secret RFC 9180's `Export` derives for
    /// `exporter_context` (section 5.3).
    ///
    /// Fails with [`Error::WrongLength`], leaving `out` unchanged, if `out`
    /// is longer than 255 of the KDF's hash outputs.
    pub fn export(&self, exporter_context: &[u8], out: &mut [u8]) -> Result<(), Error> {
        let _entry = low::Entry::new_secret();
        labeled_expand(
            &self.suite_id,
            &self.secret,
            b"sec",
            exporter_context,
            b"",
            out,
        )
    }
}

// SAFETY: all-zero is a valid HMAC key in the `Prk`, as its drop requires.
low::zeroable!(unsafe impl Zeroable for Exporter);

impl Drop for Exporter {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

impl fmt::Debug for Exporter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Exporter").finish_non_exhaustive()
    }
}

/// A context's AEAD key and nonce state.
struct Sealing {
    key: aead::Key,
    base_nonce: [u8; NONCE_LEN],
    seq: u64,
}

impl Sealing {
    /// Returns the current nonce and the counter to commit on success.
    fn step(&self) -> Result<(aead::Nonce, u64), Error> {
        // RFC 9180 allows 2^96 - 1 messages; a u64 counter stops at its own
        // limit, which no context reaches.
        let next = self.seq.checked_add(1).ok_or(Error::MessageLimitReached)?;
        let nonce = aead::Nonce::from_sequence(&self.base_nonce, self.seq);
        Ok((nonce, next))
    }
}

const NONCE_LEN: usize = 12;

/// The longest serialized private key, P-521's.
const MAX_PRIVATE_LEN: usize = 66;

/// The longest KDF output, SHA-512's.
const MAX_HASH_LEN: usize = 64;

/// A KEM's shared secret, `Nsecret` bytes.
struct SharedSecret {
    kem: &'static Kem,
    bytes: [u8; MAX_HASH_LEN],
    len: usize,
}

impl SharedSecret {
    /// A DHKEM's `ExtractAndExpand` (RFC 9180 section 4.1), whose
    /// `kem_context` is `enc || pk_rm`.
    fn dh(
        kem: &'static Kem,
        kdf: &'static hkdf::Algorithm,
        dh: &[u8],
        enc: &[u8],
        pk_rm: &[u8],
    ) -> Self {
        let labels = Labels::for_kem(kem, kdf);
        let eae_prk = labels.extract_prk(b"", b"eae_prk", dh);
        let mut bytes = [0u8; MAX_HASH_LEN];
        let len = kdf.hash_len();
        #[expect(
            clippy::indexing_slicing,
            reason = "every KDF's hash output is at most MAX_HASH_LEN = bytes.len()"
        )]
        let secret = &mut bytes[..len];
        labels
            .expand(&eae_prk, b"shared_secret", enc, pk_rm, secret)
            .expect("Nsecret is one hash output");
        Self { kem, bytes, len }
    }

    /// A post-quantum KEM's shared secret, which HPKE takes as it is.
    #[expect(
        clippy::indexing_slicing,
        reason = "every post-quantum KEM's secret is 32 bytes, below MAX_HASH_LEN = bytes.len()"
    )]
    fn kem(kem: &'static Kem, secret: &[u8]) -> Self {
        let mut bytes = [0u8; MAX_HASH_LEN];
        bytes[..secret.len()].copy_from_slice(secret);
        Self {
            kem,
            bytes,
            len: secret.len(),
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`dh` and `kem` set len to at most MAX_HASH_LEN = bytes.len()"
    )]
    fn as_ref(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

/// The key schedule's `secret` and `key_schedule_context` (RFC 9180 section
/// 5.1), in base mode.
struct KeySchedule {
    secret: Prk,
    /// `mode || psk_id_hash || info_hash`.
    context: [u8; 1 + 2 * MAX_HASH_LEN],
    context_len: usize,
}

impl KeySchedule {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "the parts are a byte and two hash outputs, at most 1 + 2 MAX_HASH_LEN = context.len()"
    )]
    fn new(labels: &Labels, shared_secret: &SharedSecret, info: &[u8]) -> Self {
        const MODE_BASE: u8 = 0x00;
        let psk_id_hash = labels.extract(b"", b"psk_id_hash", b"");
        let psk_id_hash = psk_id_hash.as_ref();
        let info_hash = labels.extract(b"", b"info_hash", info);
        let info_hash = info_hash.as_ref();
        let mut context = [0u8; 1 + 2 * MAX_HASH_LEN];
        context[0] = MODE_BASE;
        let info_start = 1 + psk_id_hash.len();
        let context_len = info_start + info_hash.len();
        context[1..info_start].copy_from_slice(psk_id_hash);
        context[info_start..context_len].copy_from_slice(info_hash);
        Self {
            secret: labels.extract_prk(shared_secret.as_ref(), b"secret", b""),
            context,
            context_len,
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "new sets context_len to the bytes it wrote into context"
    )]
    fn context(&self) -> &[u8] {
        &self.context[..self.context_len]
    }

    fn exporter(&self, labels: &Labels) -> Exporter {
        let mut secret = [0u8; MAX_HASH_LEN];
        #[expect(
            clippy::indexing_slicing,
            reason = "every KDF's hash output is at most MAX_HASH_LEN = secret.len()"
        )]
        let secret = &mut secret[..labels.kdf.hash_len()];
        labels
            .expand(&self.secret, b"exp", self.context(), b"", secret)
            .expect("Nh is one hash output");
        Exporter {
            secret: Prk::new(labels.kdf, secret),
            suite_id: labels.suite_id,
        }
    }
}

/// The key schedule for `suite` after a KEM's shared secret.
fn schedule(suite: Suite, secret: &SharedSecret, info: &[u8]) -> (Sealing, Exporter) {
    let labels = Labels::hpke(secret.kem, suite.kdf, suite.aead.id);
    let schedule = KeySchedule::new(&labels, secret, info);
    let algorithm = suite.aead.algorithm;
    let mut key = [0u8; 32];
    #[expect(
        clippy::indexing_slicing,
        reason = "every AEAD's key is at most 32 bytes"
    )]
    let key = &mut key[..algorithm.key_len()];
    let mut base_nonce = [0u8; NONCE_LEN];
    labels
        .expand(&schedule.secret, b"key", schedule.context(), b"", key)
        .expect("an AEAD key fits in one hash output");
    labels
        .expand(
            &schedule.secret,
            b"base_nonce",
            schedule.context(),
            b"",
            &mut base_nonce,
        )
        .expect("a nonce is shorter than one hash output");
    let sealing = Sealing {
        key: aead::Key::new(algorithm, key).expect("the AEAD's key length"),
        base_nonce,
        seq: 0,
    };
    (sealing, schedule.exporter(&labels))
}

/// RFC 9180's `LabeledExtract` and `LabeledExpand` (section 4) under one
/// `suite_id`: a KEM's within it, a whole suite's in the key schedule.
struct Labels {
    kdf: &'static hkdf::Algorithm,
    suite_id: [u8; 10],
    suite_id_len: usize,
}

impl Labels {
    /// `"KEM" || I2OSP(kem_id, 2)`, with a DHKEM's own KDF.
    fn for_kem(kem: &Kem, kdf: &'static hkdf::Algorithm) -> Self {
        let mut suite_id = [0u8; 10];
        suite_id[..3].copy_from_slice(b"KEM");
        suite_id[3..5].copy_from_slice(&kem.id.to_be_bytes());
        Self {
            kdf,
            suite_id,
            suite_id_len: 5,
        }
    }

    /// `"HPKE" || I2OSP(kem_id, 2) || I2OSP(kdf_id, 2) || I2OSP(aead_id, 2)`.
    fn hpke(kem: &Kem, kdf: &'static Kdf, aead_id: u16) -> Self {
        let mut suite_id = [0u8; 10];
        suite_id[..4].copy_from_slice(b"HPKE");
        suite_id[4..6].copy_from_slice(&kem.id.to_be_bytes());
        suite_id[6..8].copy_from_slice(&kdf.id.to_be_bytes());
        suite_id[8..].copy_from_slice(&aead_id.to_be_bytes());
        Self {
            kdf: kdf.hkdf,
            suite_id,
            suite_id_len: 10,
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "suite_id_len is 5 or 10, at most suite_id.len()"
    )]
    fn suite_id(&self) -> &[u8] {
        &self.suite_id[..self.suite_id_len]
    }

    /// `LabeledExtract(salt, label, ikm)`.
    // The streaming state is a copy inside the call, so it goes unwiped, as
    // HKDF's does; callers have entered.
    fn extract(&self, salt: &[u8], label: &[u8], ikm: &[u8]) -> Digest {
        let key = hmac::Key::new(self.kdf.hmac(), salt);
        let mut ctx = key.start();
        ctx.update(VERSION);
        ctx.update(self.suite_id());
        ctx.update(label);
        ctx.update(ikm);
        ctx.finish()
    }

    /// `LabeledExtract(salt, label, ikm)`, as a key to expand.
    fn extract_prk(&self, salt: &[u8], label: &[u8], ikm: &[u8]) -> Prk {
        Prk::new(self.kdf, self.extract(salt, label, ikm).as_ref())
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "DHKEM scalars fit in MAX_PRIVATE_LEN"
    )]
    #[expect(
        clippy::expect_used,
        reason = "at most 66 bytes, below every KDF's 255-block limit"
    )]
    fn expand_scalar(
        &self,
        prk: &Prk,
        label: &[u8],
        info: &[u8],
        len: usize,
        mask: u8,
    ) -> [u8; MAX_PRIVATE_LEN] {
        let mut bytes = [0u8; MAX_PRIVATE_LEN];
        self.expand(prk, label, info, b"", &mut bytes[..len])
            .expect("DHKEM scalar fits in 255 hash outputs");
        bytes[0] &= mask;
        bytes
    }

    /// `LabeledExpand(prk, label, info || info_tail, len(out))`, as
    /// [`labeled_expand`].
    fn expand(
        &self,
        prk: &Prk,
        label: &[u8],
        info: &[u8],
        info_tail: &[u8],
        out: &mut [u8],
    ) -> Result<(), Error> {
        labeled_expand(self.suite_id(), prk, label, info, info_tail, out)
    }
}

/// `LabeledExpand(prk, label, info || info_tail, len(out))` into `out`: the
/// info is given in two parts, as a DHKEM's `kem_context` is `enc || pk_rm`,
/// and a caller with one passes an empty tail, which adds nothing.
///
/// Fails with [`Error::WrongLength`], leaving `out` unchanged, past 255 hash
/// outputs.
fn labeled_expand(
    suite_id: &[u8],
    prk: &Prk,
    label: &[u8],
    info: &[u8],
    info_tail: &[u8],
    out: &mut [u8],
) -> Result<(), Error> {
    let len = match u16::try_from(out.len()) {
        Ok(len) => len.to_be_bytes(),
        Err(_) => return Err(Error::WrongLength),
    };
    prk.fill(&[&len, VERSION, suite_id, label, info, info_tail], out)
}

/// draft-ietf-hpke-pq's `DeriveKeyPair` seed: `SHAKE256.LabeledDerive(ikm,
/// "DeriveKeyPair", "", len(out))` (draft-ietf-hpke-hpke section 4), under
/// the KEM's `suite_id`, `"KEM" || I2OSP(kem_id, 2)`.
fn labeled_derive_seed(kem: &Kem, ikm: &[u8], out: &mut [u8]) -> Result<(), Error> {
    const LABEL: &[u8] = b"DeriveKeyPair";
    let len = u16::try_from(out.len()).map_err(|_| Error::WrongLength)?;
    // The sponge's state is a copy inside the call, as `Labels::extract`'s.
    let mut shake = Shake256Sponge::new();
    shake.absorb(ikm);
    shake.absorb(VERSION);
    shake.absorb(b"KEM");
    shake.absorb(&kem.id.to_be_bytes());
    shake.absorb(&[0, 13]);
    shake.absorb(LABEL);
    shake.absorb(&len.to_be_bytes());
    const { assert!(LABEL.len() == 13) };
    shake.finish().squeeze(out);
    Ok(())
}

const VERSION: &[u8] = b"HPKE-v1";

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use serde::Deserialize;

    use super::*;
    use crate::test::Expected;

    const KEMS: [&Kem; 8] = [
        &DHKEM_X25519_HKDF_SHA256,
        &DHKEM_P256_HKDF_SHA256,
        &DHKEM_P384_HKDF_SHA384,
        &DHKEM_P521_HKDF_SHA512,
        &ML_KEM_512,
        &ML_KEM_768,
        &ML_KEM_1024,
        &MLKEM768_X25519,
    ];
    const KDFS: [&Kdf; 3] = [&HKDF_SHA256, &HKDF_SHA384, &HKDF_SHA512];
    const AEADS: [&Aead; 3] = [&AES_128_GCM, &AES_256_GCM, &CHACHA20_POLY1305];

    fn kem(id: u16) -> Option<&'static Kem> {
        KEMS.into_iter().find(|kem| kem.id == id)
    }

    fn kdf(id: u16) -> &'static Kdf {
        try_kdf(id).unwrap()
    }

    /// The KDF `id` names, unless it is one rind's HPKE lacks, such as
    /// draft-ietf-hpke-pq's SHAKE256.
    fn try_kdf(id: u16) -> Option<&'static Kdf> {
        KDFS.into_iter().find(|kdf| kdf.id == id)
    }

    fn dh_key(key: &PrivateKey) -> &agreement::PrivateKey {
        match &key.key {
            Decap::Dh(key, _) => key,
            _ => panic!("{:?} is no DHKEM", key.kem()),
        }
    }

    fn aead(id: u16) -> Option<&'static Aead> {
        AEADS.into_iter().find(|aead| aead.id == id)
    }

    fn suites() -> impl Iterator<Item = Suite> {
        KDFS.into_iter()
            .flat_map(|kdf| AEADS.into_iter().map(move |aead| Suite { kdf, aead }))
    }

    /// Bytes derived from a secret, released for comparing.
    fn public(bytes: &[u8]) -> Vec<u8> {
        let mut bytes = bytes.to_vec();
        low::ct::public_slice(&mut bytes);
        bytes
    }

    fn exported(export: impl FnOnce(&mut [u8]) -> Result<(), Error>, len: usize) -> Vec<u8> {
        let mut out = vec![0u8; len];
        export(&mut out).unwrap();
        public(&out)
    }

    fn opened(recipient: &mut Recipient, aad: &[u8], ct: &[u8]) -> Result<Vec<u8>, Error> {
        let mut in_out = ct.to_vec();
        recipient
            .open_in_place(aad, &mut in_out)
            .map(|pt| public(pt))
    }

    /// `Encap` with the test vectors' `ikmE`: a DHKEM's ephemeral key
    /// `DeriveKeyPair(ikmE)`, ML-KEM's message `m`, and X-Wing's `eseed`.
    fn encapsulate_with(
        public_key: &PublicKey,
        ikm_e: &[u8],
    ) -> Result<(EncapsulatedKey, SharedSecret), Error> {
        fn message<A: kem::MlKem>(
            kem: &'static Kem,
            key: &kem::EncapsulationKey<A>,
            m: &[u8],
        ) -> Result<(EncapsulatedKey, SharedSecret), Error> {
            let mut m: [u8; 32] = m.try_into().map_err(|_| Error::WrongLength)?;
            let (ciphertext, secret) = kem::Message::from_random_bytes(&mut m).encapsulate(key);
            Ok((
                EncapsulatedKey(Enc::kem(ciphertext.as_ref())),
                SharedSecret::kem(kem, secret.as_ref()),
            ))
        }

        let kem = public_key.kem();
        let ephemeral = match &public_key.key {
            Encap::Dh(..) => Some(PrivateKey::derive(kem, ikm_e)?),
            _ => None,
        };
        let _entry = low::Entry::new_secret();
        match &public_key.key {
            Encap::Dh(peer, dh) => {
                public_key.encapsulate_dh(peer, dh.get(), dh_key(ephemeral.as_ref().unwrap()))
            }
            Encap::MlKem512(key) => message(kem, key.0.get(), ikm_e),
            Encap::MlKem768(key) => message(kem, key.0.get(), ikm_e),
            Encap::MlKem1024(key) => message(kem, key.0.get(), ikm_e),
            Encap::XWing(key) => {
                let eseed = ikm_e.try_into().map_err(|_| Error::WrongLength)?;
                let (ciphertext, secret) = key.0.get().encapsulate_with(&eseed);
                Ok((
                    EncapsulatedKey(Enc::kem(ciphertext.as_ref())),
                    SharedSecret::kem(kem, secret.as_ref()),
                ))
            }
        }
    }

    /// `SetupBaseS` with the test vectors' `ikmE`, as [`encapsulate_with`].
    fn sender_with(
        suite: Suite,
        public_key: &PublicKey,
        ikm_e: &[u8],
        info: &[u8],
    ) -> Result<(EncapsulatedKey, Sender), Error> {
        let (enc, secret) = encapsulate_with(public_key, ikm_e)?;
        let _entry = low::Entry::new_secret();
        Ok((enc, Sender::schedule(suite, &secret, info)))
    }

    /// A context's `Export`, as `(exporter_context, out)`.
    type Export<'a> = &'a dyn Fn(&[u8], &mut [u8]) -> Result<(), Error>;

    #[derive(Deserialize)]
    struct Rfc9180 {
        kem_id: u16,
        kdf_id: u16,
        aead_id: u16,
        #[serde(with = "hex::serde")]
        info: Vec<u8>,
        #[serde(rename = "ikmR", with = "hex::serde")]
        ikm_r: Vec<u8>,
        #[serde(rename = "ikmE", with = "hex::serde")]
        ikm_e: Vec<u8>,
        #[serde(rename = "skRm", with = "hex::serde")]
        sk_rm: Vec<u8>,
        #[serde(rename = "pkRm", with = "hex::serde")]
        pk_rm: Vec<u8>,
        #[serde(rename = "pkEm", with = "hex::serde")]
        pk_em: Vec<u8>,
        #[serde(with = "hex::serde")]
        enc: Vec<u8>,
        encryptions: Vec<Rfc9180Encryption>,
        exports: Vec<Rfc9180Export>,
    }

    #[derive(Deserialize)]
    struct Rfc9180Encryption {
        #[serde(with = "hex::serde")]
        aad: Vec<u8>,
        #[serde(with = "hex::serde")]
        ct: Vec<u8>,
        #[serde(with = "hex::serde")]
        pt: Vec<u8>,
    }

    #[derive(Deserialize)]
    struct Rfc9180Export {
        #[serde(with = "hex::serde")]
        exporter_context: Vec<u8>,
        #[serde(rename = "L")]
        len: usize,
        #[serde(with = "hex::serde")]
        exported_value: Vec<u8>,
    }

    #[test]
    fn rfc9180() {
        let path = format!(
            "{}/../thirdparty/vectors/rfc9180/test-vectors.json.zst",
            env!("CARGO_MANIFEST_DIR")
        );
        let file = crate::test::open_zst(&path);
        let mut count = 0;
        for vector in serde_json::Deserializer::from_reader(file).into_iter::<Rfc9180>() {
            let v = vector.unwrap();
            let kem = kem(v.kem_id).unwrap();
            let kdf = kdf(v.kdf_id);
            count += 1;

            let private_key = PrivateKey::derive(kem, &v.ikm_r).unwrap();
            assert_eq!(public(private_key.to_bytes().as_ref()), v.sk_rm);
            assert_eq!(private_key.public_key().as_ref(), v.pk_rm);
            let loaded = PrivateKey::from_bytes(kem, &v.sk_rm).unwrap();
            assert_eq!(loaded.public_key().as_ref(), v.pk_rm);
            let ephemeral = PrivateKey::derive(kem, &v.ikm_e).unwrap();
            assert_eq!(ephemeral.public_key().as_ref(), v.pk_em);

            let public_key = PublicKey::new(kem, &v.pk_rm).unwrap();
            let exports = |export: Export<'_>| {
                for e in &v.exports {
                    let value = exported(|out| export(&e.exporter_context, out), e.len);
                    assert_eq!(value, e.exported_value);
                }
            };

            let Some(aead) = aead(v.aead_id) else {
                assert_eq!(v.aead_id, EXPORT_ONLY);
                let (enc, secret) = encapsulate_with(&public_key, &v.ikm_e).unwrap();
                let exporter = {
                    let _entry = low::Entry::new_secret();
                    Exporter::schedule(kdf, &secret, &v.info)
                };
                assert_eq!(enc.as_ref(), v.enc);
                exports(&|c, out| exporter.export(c, out));
                let recipient = Exporter::recipient(kdf, &loaded, &v.enc, &v.info).unwrap();
                exports(&|c, out| recipient.export(c, out));
                continue;
            };

            let suite = Suite { kdf, aead };
            let (enc, mut sender) = sender_with(suite, &public_key, &v.ikm_e, &v.info).unwrap();
            assert_eq!(enc.as_ref(), v.enc);
            let mut recipient = Recipient::new(suite, &loaded, &v.enc, &v.info).unwrap();
            for e in &v.encryptions {
                let mut ct = e.pt.clone();
                sender.seal_in_place_append_tag(&e.aad, &mut ct).unwrap();
                assert_eq!(ct, e.ct);
                assert_eq!(opened(&mut recipient, &e.aad, &e.ct).unwrap(), e.pt);
            }
            exports(&|c, out| sender.export(c, out));
            exports(&|c, out| recipient.export(c, out));
        }
        // X25519, P-256, and P-521, each with SHA-256 and SHA-512 and four
        // AEADs.
        assert_eq!(count, 3 * 2 * 4);
    }

    #[derive(Deserialize)]
    struct HpkePq {
        kem_id: u16,
        kdf_id: u16,
        aead_id: u16,
        #[serde(with = "hex::serde")]
        info: Vec<u8>,
        #[serde(rename = "ikmR", with = "hex::serde")]
        ikm_r: Vec<u8>,
        #[serde(rename = "ikmE", with = "hex::serde")]
        ikm_e: Vec<u8>,
        #[serde(rename = "skRm", with = "hex::serde")]
        sk_rm: Vec<u8>,
        #[serde(rename = "pkRm", with = "hex::serde")]
        pk_rm: Vec<u8>,
        #[serde(with = "hex::serde")]
        enc: Vec<u8>,
        #[serde(with = "hex::serde")]
        shared_secret: Vec<u8>,
        encryptions: Vec<Rfc9180Encryption>,
        exports: Vec<Rfc9180Export>,
    }

    // draft-ietf-hpke-pq-05's Appendix A: each KEM's `DeriveKeyPair`, `Encap`
    // with the vector's randomness, and `Decap`, then the messages and
    // exports of each suite whose KDF rind has (not SHAKE256's or
    // TurboSHAKE256's).
    #[test]
    fn hpke_pq() {
        let path = format!(
            "{}/../thirdparty/vectors/hpke-pq/test-vectors.json.zst",
            env!("CARGO_MANIFEST_DIR")
        );
        let file = crate::test::open_zst(&path);
        let mut suites = Vec::new();
        for vector in serde_json::Deserializer::from_reader(file).into_iter::<HpkePq>() {
            let v = vector.unwrap();
            let kem = kem(v.kem_id).unwrap();

            let private_key = PrivateKey::derive(kem, &v.ikm_r).unwrap();
            assert_eq!(public(private_key.to_bytes().as_ref()), v.sk_rm);
            assert_eq!(private_key.public_key().as_ref(), v.pk_rm);
            let loaded = PrivateKey::from_bytes(kem, &v.sk_rm).unwrap();
            assert_eq!(loaded.public_key().as_ref(), v.pk_rm);

            let public_key = PublicKey::new(kem, &v.pk_rm).unwrap();
            let (enc, secret) = encapsulate_with(&public_key, &v.ikm_e).unwrap();
            assert_eq!(enc.as_ref(), v.enc);
            assert_eq!(public(secret.as_ref()), v.shared_secret);
            let received = {
                let _entry = low::Entry::new_secret();
                loaded.decapsulate(&v.enc).unwrap()
            };
            assert_eq!(public(received.as_ref()), v.shared_secret);

            let Some(kdf) = try_kdf(v.kdf_id) else {
                continue;
            };
            let suite = Suite {
                kdf,
                aead: aead(v.aead_id).unwrap(),
            };
            suites.push((v.kem_id, v.kdf_id, v.aead_id));
            let mut sender = {
                let _entry = low::Entry::new_secret();
                Sender::schedule(suite, &secret, &v.info)
            };
            let mut recipient = Recipient::new(suite, &loaded, &v.enc, &v.info).unwrap();
            for e in &v.encryptions {
                let mut ct = e.pt.clone();
                sender.seal_in_place_append_tag(&e.aad, &mut ct).unwrap();
                assert_eq!(ct, e.ct);
                assert_eq!(opened(&mut recipient, &e.aad, &e.ct).unwrap(), e.pt);
            }
            for e in &v.exports {
                let sent = exported(|out| sender.export(&e.exporter_context, out), e.len);
                assert_eq!(sent, e.exported_value);
                let received = exported(|out| recipient.export(&e.exporter_context, out), e.len);
                assert_eq!(received, e.exported_value);
            }
        }
        assert_eq!(
            suites,
            [
                (0x0040, 1, 1),
                (0x0041, 1, 1),
                (0x0042, 2, 2),
                (0x647a, 1, 3)
            ]
        );
    }

    /// One of the edge-case vectors in the IETF revision of RFC 9180,
    /// appendix "Edge-Case Test Vectors" of draft-ietf-hpke-hpke at
    /// hpkewg/hpke e298f94 (2026-06-29). The draft publishes them in Markdown
    /// only, so `admin/sync-vectors` cannot fetch them; they are copied here
    /// by hand. Every one uses HKDF-SHA256 and AES-128-GCM.
    struct EdgeVector {
        name: &'static str,
        kem_id: u16,
        kdf_id: u16,
        aead_id: u16,
        info: &'static str,
        ikm_e: &'static str,
        ikm_r: &'static str,
        sk_rm: &'static str,
        pk_rm: &'static str,
        enc: &'static str,
        shared_secret: &'static str,
        /// The key schedule's `base_nonce`, for a base-mode vector, which rind
        /// runs end to end; `None` for the PSK vector, whose KEM half alone is
        /// checked, as rind offers no PSK mode. The draft's `key`
        /// and `exporter_secret` are opaque here, so the ciphertexts and
        /// exported values check them.
        base_nonce: Option<&'static str>,
        /// `(pt, aad, ct)` for sequence numbers 0, 1, ...
        encryptions: &'static [(&'static str, &'static str, &'static str)],
        /// `(exporter_context, exported_value)`, each 32 bytes.
        exports: &'static [(&'static str, &'static str)],
    }

    const PT: &str = "4265617574792069732074727574682c20747275746820626561757479";
    const AAD: &str = "436f756e742d30";
    const INFO: &str = "4f6465206f6e2061204772656369616e2055726e";
    const CONTEXT: &str = "54657374436f6e74657874";

    const X25519_IKM_E: &str = "7268600d403fce431561aef583ee1613527cff655c1343f29812e66706df3234";
    const X25519_IKM_R: &str = "6db9df30aa07dd42ee5e8181afdb977e538f5e1fec8a06223f33f7013e525037";
    const X25519_SK_RM: &str = "4612c550263fc8ad58375df3f557aac531d26850903e55a9f23f21d8534e8ac8";
    const X25519_PK_RM: &str = "3948cfe0ad1ddb695d780e59077195da6c56506b027329794ab02bca80815c4d";
    const X25519_ENC: &str = "37fda3567bdbd628e88668c3c8d7e97d1d1253b6d4ea6d44c150f741f1bf4431";
    const X25519_SHARED: &str = "fe0e18c9f024ce43799ae393c7e8fe8fce9d218875e8227b0187c04e7d2ea1fc";

    const EDGE_VECTORS: [EdgeVector; 5] = [
        EdgeVector {
            name: "KEM Key Derivation with Rejection Sampling",
            kem_id: 0x0010,
            kdf_id: 0x0001,
            aead_id: 0x0001,
            info: INFO,
            ikm_e: "4270e54ffd08d79d5928020af4686d8f6b7d35dbe470265f1f5aa22816ce860e",
            ikm_r: "68706b652d656467652d703235362d72656a656374696f6e00000001c6be4ce7",
            sk_rm: "d9cbff7adaa1c604a2e4fcfb762c9e1c5ed7d2e33b15fcad4c6c3f23a9637325",
            pk_rm: "04d3bec6a691f47bbedd5caa1d51c7228f6afeeec5576495b855bbe6595e49643570be\
                    005fc177b3d80f6eeef280b1cf8a565d7ca28116dee2e875550ef3050ca8",
            enc: "04a92719c6195d5085104f469a8b9814d5838ff72b60501e2c4466e5e67b325ac98536\
                  d7b61a1af4b78e5b7f951c0900be863c403ce65c9bfcb9382657222d18c4",
            shared_secret: "1f38c13d9156ad1439d1edf648a12bf9c62cecb95cbb2087e16683636744251a",
            base_nonce: Some("d4967824655d4887a04b3d87"),
            encryptions: &[(
                PT,
                AAD,
                "bcf25d5db84780b5b222eb26a63d8fb489c6a0bf1f6281cbc10c633707dbcda9af7cee\
                 7a57abdb59ce4c9d4162",
            )],
            exports: &[(
                CONTEXT,
                "abd921fc81dae75036e9146d2e5826e3ea075b410c1c46a0a0533a9e3e685490",
            )],
        },
        EdgeVector {
            name: "Empty and Zero-Byte AEAD Inputs",
            kem_id: 0x0020,
            kdf_id: 0x0001,
            aead_id: 0x0001,
            info: INFO,
            ikm_e: X25519_IKM_E,
            ikm_r: X25519_IKM_R,
            sk_rm: X25519_SK_RM,
            pk_rm: X25519_PK_RM,
            enc: X25519_ENC,
            shared_secret: X25519_SHARED,
            base_nonce: Some("56d890e5accaaf011cff4b7d"),
            encryptions: &[
                ("", AAD, "3f431133aa05608a56675bec51d03e0f"),
                (
                    PT,
                    "",
                    "af2d7e9ac9ae7e270f46ba1f975be53c09f8d875bdc8535458c2494e8aa7d2bb71109b\
                     5730bb714a8e64e5cc16",
                ),
                (
                    "00010002000300",
                    AAD,
                    "0be99ddcad54aabf548b3dbae884aff7aaeb0afc9ab60f",
                ),
                (
                    PT,
                    "00ff00ff00",
                    "6b0f4cd351730cd25993d8ad0f11bff1ef2c3a957cb4d8694bb06c60a2f65e4f4cf8c1\
                     ae35431071bb18eff3e8",
                ),
            ],
            exports: &[
                (
                    "",
                    "3853fe2b4035195a573ffc53856e77058e15d9ea064de3e59f4961d0095250ee",
                ),
                (
                    "00",
                    "2e8f0b54673c7029649d4eb9d5e33bf1872cf76d623ff164ac185da9e88c21a5",
                ),
                (
                    "0011002200",
                    "73ac25f70dd55c215b4220e6978533ee2d3a559a48c507b11e200af81e64337a",
                ),
            ],
        },
        EdgeVector {
            name: "Empty info",
            kem_id: 0x0020,
            kdf_id: 0x0001,
            aead_id: 0x0001,
            info: "",
            ikm_e: X25519_IKM_E,
            ikm_r: X25519_IKM_R,
            sk_rm: X25519_SK_RM,
            pk_rm: X25519_PK_RM,
            enc: X25519_ENC,
            shared_secret: X25519_SHARED,
            base_nonce: Some("0816b7f1635cce3ee2a7f611"),
            encryptions: &[(
                PT,
                AAD,
                "2a19b5c53b9bc4d52723cfa64b0c0532b9fd5473e8c1105285be1a5fd763463c3d3423\
                 6f5d26ebfe906277e094",
            )],
            exports: &[(
                CONTEXT,
                "8a02de446479bb7d27490ed85a69c6bbaddd0969fbc84f7661ab038c9008f053",
            )],
        },
        EdgeVector {
            name: "info with Embedded Zero Bytes",
            kem_id: 0x0020,
            kdf_id: 0x0001,
            aead_id: 0x0001,
            info: "f0000f00ff",
            ikm_e: X25519_IKM_E,
            ikm_r: X25519_IKM_R,
            sk_rm: X25519_SK_RM,
            pk_rm: X25519_PK_RM,
            enc: X25519_ENC,
            shared_secret: X25519_SHARED,
            base_nonce: Some("626c42fcd01b1690bf10cb44"),
            encryptions: &[(
                PT,
                AAD,
                "dccc58fdd5dd0f80a162809a6bd47bf881ce2821b5ab718892dd568e2dcef6c98750fa\
                 1dc39a6182802ef3416c",
            )],
            exports: &[(
                CONTEXT,
                "b16979c789e60ff4a21a3975b785ed3114d44525a3f660a4a848891dcf54446a",
            )],
        },
        // PSK mode (psk 0000000000000000111111111111111100000000000000002222222222222222,
        // psk_id 0050534b00696400), which rind does not offer: only
        // `DeriveKeyPair`, `Encap`, and `Decap` are checked.
        EdgeVector {
            name: "psk and psk_id with Embedded Zero Bytes",
            kem_id: 0x0020,
            kdf_id: 0x0001,
            aead_id: 0x0001,
            info: INFO,
            ikm_e: "78628c354e46f3e169bd231be7b2ff1c77aa302460a26dbfa15515684c00130b",
            ikm_r: "d4a09d09f575fef425905d2ab396c1449141463f698f8efdb7accfaff8995098",
            sk_rm: "c5eb01eb457fe6c6f57577c5413b931550a162c71a03ac8d196babbd4e5ce0fd",
            pk_rm: "9fed7e8c17387560e92cc6462a68049657246a09bfa8ade7aefe589672016366",
            enc: "0ad0950d9fb9588e59690b74f1237ecdf1d775cd60be2eca57af5a4b0471c91b",
            shared_secret: "727699f009ffe3c076315019c69648366b69171439bd7dd0807743bde76986cd",
            base_nonce: None,
            encryptions: &[],
            exports: &[],
        },
    ];

    #[test]
    fn rfc9180_edge_cases() {
        let h = |s: &str| hex::decode(s).unwrap();
        let suite = Suite {
            kdf: &HKDF_SHA256,
            aead: &AES_128_GCM,
        };
        for v in &EDGE_VECTORS {
            let kem = kem(v.kem_id).unwrap();
            assert_eq!(
                (v.kdf_id, v.aead_id),
                (suite.kdf.id, suite.aead.id),
                "{}",
                v.name
            );
            let (info, ikm_e, enc) = (h(v.info), h(v.ikm_e), h(v.enc));

            let private_key = PrivateKey::derive(kem, &h(v.ikm_r)).unwrap();
            assert_eq!(
                public(private_key.to_bytes().as_ref()),
                h(v.sk_rm),
                "{}",
                v.name
            );
            assert_eq!(private_key.public_key().as_ref(), h(v.pk_rm), "{}", v.name);
            let loaded = PrivateKey::from_bytes(kem, &h(v.sk_rm)).unwrap();
            assert_eq!(loaded.public_key().as_ref(), h(v.pk_rm), "{}", v.name);

            let public_key = PublicKey::new(kem, &h(v.pk_rm)).unwrap();
            let (sent, secret) = encapsulate_with(&public_key, &ikm_e).unwrap();
            let received = {
                let _entry = low::Entry::new_secret();
                loaded.decapsulate(&enc).unwrap()
            };
            assert_eq!(sent.as_ref(), enc, "{}", v.name);
            assert_eq!(public(secret.as_ref()), h(v.shared_secret), "{}", v.name);
            assert_eq!(public(received.as_ref()), h(v.shared_secret), "{}", v.name);
            let Some(base_nonce) = v.base_nonce else {
                continue;
            };

            let mut sender = {
                let _entry = low::Entry::new_secret();
                Sender::schedule(suite, &secret, &info)
            };
            assert_eq!(
                public(&sender.sealing.base_nonce),
                h(base_nonce),
                "{}",
                v.name
            );
            let mut recipient = Recipient::new(suite, &loaded, &enc, &info).unwrap();
            for (pt, aad, ct) in v.encryptions {
                let (pt, aad, ct) = (h(pt), h(aad), h(ct));
                let mut sealed = pt.clone();
                sender.seal_in_place_append_tag(&aad, &mut sealed).unwrap();
                assert_eq!(sealed, ct, "{}", v.name);
                assert_eq!(opened(&mut recipient, &aad, &ct).unwrap(), pt, "{}", v.name);
            }
            for (context, value) in v.exports {
                let context = h(context);
                let value = h(value);
                let sent = exported(|out| sender.export(&context, out), 32);
                assert_eq!(sent, value, "{}", v.name);
                let received = exported(|out| recipient.export(&context, out), 32);
                assert_eq!(received, value, "{}", v.name);
            }
        }
    }

    #[test]
    fn derive_rejects_a_candidate_at_or_above_the_order() {
        // The rejection-sampling vector's ikmR: its counter 0 candidate is
        // above P-256's order, so `DeriveKeyPair` keeps counter 1's. Both
        // candidates are the draft's: counter 0's is its published
        // `rejected_candidate`, and counter 1's its `skRm`.
        let v = &EDGE_VECTORS[0];
        let kem = kem(v.kem_id).unwrap();
        assert_eq!(kem.id, DHKEM_P256_HKDF_SHA256.id);
        let ikm = hex::decode(v.ikm_r).unwrap();
        let dh = kem.dh.unwrap();
        let labels = Labels::for_kem(kem, dh.kdf);
        let dkp_prk = {
            let _entry = low::Entry::new_secret();
            labels.extract_prk(b"", b"dkp_prk", &ikm)
        };
        let mut candidate = [0u8; 32];
        for (counter, wanted, in_range) in [
            (
                0u8,
                "ffffffffc6e92ab863d8293933c849d280fc9a40f07471a06702bdf2eac30fa2",
                false,
            ),
            (
                1,
                "d9cbff7adaa1c604a2e4fcfb762c9e1c5ed7d2e33b15fcad4c6c3f23a9637325",
                true,
            ),
        ] {
            labels
                .expand(&dkp_prk, b"candidate", &[counter], b"", &mut candidate)
                .unwrap();
            candidate[0] &= dh.candidate_mask.unwrap();
            assert_eq!(public(&candidate), hex::decode(wanted).unwrap());
            assert_eq!(PrivateKey::from_bytes(kem, &candidate).is_ok(), in_range);
        }
        let key = PrivateKey::derive(kem, &ikm).unwrap();
        assert_eq!(public(key.to_bytes().as_ref()), candidate);
    }

    #[derive(Deserialize, Debug)]
    struct WycheproofTest {
        #[serde(rename = "tcId")]
        id: usize,
        #[serde(rename = "skRm", default, with = "hex::serde")]
        sk_rm: Vec<u8>,
        #[serde(rename = "pkRm", with = "hex::serde")]
        pk_rm: Vec<u8>,
        #[serde(rename = "ikmE", default, with = "hex::serde")]
        ikm_e: Vec<u8>,
        #[serde(with = "hex::serde")]
        info: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        aad: Vec<u8>,
        #[serde(with = "hex::serde")]
        enc: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        ct: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        pt: Vec<u8>,
        #[serde(default)]
        decryptions: Vec<WycheproofDecryption>,
        result: Expected,
    }

    #[derive(Deserialize, Debug)]
    struct WycheproofDecryption {
        #[serde(rename = "sequenceNumber")]
        seq: u64,
        #[serde(with = "hex::serde")]
        aad: Vec<u8>,
        #[serde(with = "hex::serde")]
        ct: Vec<u8>,
        #[serde(with = "hex::serde")]
        pt: Vec<u8>,
        result: Expected,
    }

    #[derive(Deserialize)]
    struct WycheproofGroup {
        #[serde(rename = "kdfId")]
        kdf: u16,
        #[serde(rename = "aeadId")]
        aead: u16,
        tests: Vec<WycheproofTest>,
    }

    /// Each test of a Wycheproof HPKE file with its group's suite.
    fn wycheproof_hpke(name: &str) -> Vec<(Suite, WycheproofTest)> {
        // `crate::test::wycheproof` reads tests alone; these need their
        // group's suite.
        let path = format!(
            "{}/../thirdparty/vectors/wycheproof/testvectors_v1/{name}.zst",
            env!("CARGO_MANIFEST_DIR")
        );
        #[derive(Deserialize)]
        struct TestFile {
            #[serde(rename = "testGroups")]
            groups: Vec<WycheproofGroup>,
        }
        let file: TestFile = serde_json::from_reader(crate::test::open_zst(&path)).unwrap();
        let tests: Vec<_> = file
            .groups
            .into_iter()
            .flat_map(|group| {
                let suite = Suite {
                    kdf: kdf(group.kdf),
                    aead: aead(group.aead).unwrap(),
                };
                group.tests.into_iter().map(move |test| (suite, test))
            })
            .collect();
        assert!(!tests.is_empty());
        tests
    }

    /// Each KEM's Wycheproof encap, decrypt, and sequence files: X25519's,
    /// and C2SP/wycheproof#273's draft-ietf-hpke-pq-05 ML-KEM ones.
    const WYCHEPROOF: [(&Kem, [&str; 3]); 4] = [
        (
            &DHKEM_X25519_HKDF_SHA256,
            [
                "hpke_x25519_encap_test.json",
                "hpke_x25519_decrypt_test.json",
                "hpke_x25519_sequence_test.json",
            ],
        ),
        (
            &ML_KEM_512,
            [
                "hpke_mlkem512_encap_test.json",
                "hpke_mlkem512_decrypt_test.json",
                "hpke_mlkem512_sequence_test.json",
            ],
        ),
        (
            &ML_KEM_768,
            [
                "hpke_mlkem768_encap_test.json",
                "hpke_mlkem768_decrypt_test.json",
                "hpke_mlkem768_sequence_test.json",
            ],
        ),
        (
            &ML_KEM_1024,
            [
                "hpke_mlkem1024_encap_test.json",
                "hpke_mlkem1024_decrypt_test.json",
                "hpke_mlkem1024_sequence_test.json",
            ],
        ),
    ];

    #[test]
    fn wycheproof_encap() {
        for (kem, files) in WYCHEPROOF {
            let name = files[0];
            for (suite, test) in wycheproof_hpke(name) {
                let result = PublicKey::new(kem, &test.pk_rm).and_then(|public_key| {
                    sender_with(suite, &public_key, &test.ikm_e, &test.info)
                });
                match (test.result, result) {
                    (Expected::Valid | Expected::Acceptable, Ok((enc, mut sender))) => {
                        assert_eq!(enc.as_ref(), test.enc, "{name} {}", test.id);
                        let mut ct = test.pt.clone();
                        sender.seal_in_place_append_tag(&test.aad, &mut ct).unwrap();
                        assert_eq!(ct, test.ct, "{name} {}", test.id);
                        if !test.sk_rm.is_empty() {
                            let private_key = PrivateKey::from_bytes(kem, &test.sk_rm).unwrap();
                            let mut recipient =
                                Recipient::new(suite, &private_key, enc.as_ref(), &test.info)
                                    .unwrap();
                            assert_eq!(opened(&mut recipient, &test.aad, &ct).unwrap(), test.pt);
                        }
                    }
                    (Expected::Invalid, Err(Error::KeyRejected(_))) => {}
                    (expected, result) => panic!(
                        "{name} {}: expected {expected:?}, got {:?}",
                        test.id,
                        result.map(|_| ())
                    ),
                }
            }
        }
    }

    #[test]
    fn wycheproof_decrypt() {
        for (kem, files) in WYCHEPROOF {
            let name = files[1];
            for (suite, test) in wycheproof_hpke(name) {
                let private_key = PrivateKey::from_bytes(kem, &test.sk_rm).unwrap();
                assert_eq!(
                    private_key.public_key().as_ref(),
                    test.pk_rm,
                    "{name} {}",
                    test.id
                );
                let result = Recipient::new(suite, &private_key, &test.enc, &test.info)
                    .and_then(|mut recipient| opened(&mut recipient, &test.aad, &test.ct));
                match (test.result, result) {
                    (Expected::Valid | Expected::Acceptable, Ok(pt)) => {
                        assert_eq!(pt, test.pt, "{name} {}", test.id)
                    }
                    (Expected::Invalid | Expected::Acceptable, Err(_)) => {}
                    (expected, result) => {
                        panic!("{name} {}: expected {expected:?}, got {result:?}", test.id)
                    }
                }

                // An honest sender's message seals the same way here.
                if !test.ikm_e.is_empty() {
                    let public_key = PublicKey::new(kem, &test.pk_rm).unwrap();
                    let (enc, mut sender) =
                        sender_with(suite, &public_key, &test.ikm_e, &test.info).unwrap();
                    assert_eq!(enc.as_ref(), test.enc, "{name} {}", test.id);
                    let mut ct = test.pt.clone();
                    sender.seal_in_place_append_tag(&test.aad, &mut ct).unwrap();
                    assert_eq!(ct, test.ct, "{name} {}", test.id);
                }
            }
        }
    }

    #[test]
    fn wycheproof_sequence() {
        for (kem, files) in WYCHEPROOF {
            let name = files[2];
            for (suite, test) in wycheproof_hpke(name) {
                assert_eq!(test.result, Expected::Valid, "{name} {}", test.id);
                let private_key = PrivateKey::from_bytes(kem, &test.sk_rm).unwrap();
                let mut recipient =
                    Recipient::new(suite, &private_key, &test.enc, &test.info).unwrap();
                for d in &test.decryptions {
                    assert_eq!(recipient.sealing.seq, d.seq, "{name} {}", test.id);
                    match (d.result, opened(&mut recipient, &d.aad, &d.ct)) {
                        (Expected::Valid, Ok(pt)) => assert_eq!(pt, d.pt, "{name} {}", test.id),
                        (Expected::Invalid, Err(Error::DecryptFailed)) => {}
                        (expected, result) => {
                            panic!("{name} {}: expected {expected:?}, got {result:?}", test.id)
                        }
                    }
                }

                if !test.ikm_e.is_empty() {
                    let public_key = PublicKey::new(kem, &test.pk_rm).unwrap();
                    let (_, mut sender) =
                        sender_with(suite, &public_key, &test.ikm_e, &test.info).unwrap();
                    for d in &test.decryptions {
                        let mut ct = d.pt.clone();
                        sender.seal_in_place_append_tag(&d.aad, &mut ct).unwrap();
                        assert_eq!(ct, d.ct, "{name} {}", test.id);
                    }
                }
            }
        }
    }

    #[test]
    fn every_suite_round_trips() {
        for kem in KEMS {
            let private_key = PrivateKey::generate(kem).unwrap();
            let public_key = private_key.public_key();
            assert_eq!(public_key.as_ref().len(), kem.public_len);
            assert_eq!(
                public(private_key.to_bytes().as_ref()).len(),
                kem.private_len
            );
            for suite in suites() {
                let (enc, mut sender) = Sender::new(suite, public_key, b"info").unwrap();
                let mut recipient =
                    Recipient::new(suite, &private_key, enc.as_ref(), b"info").unwrap();
                for message in [&b""[..], b"one", &[7; 1000]] {
                    let mut in_out = message.to_vec();
                    sender
                        .seal_in_place_append_tag(b"aad", &mut in_out)
                        .unwrap();
                    assert_eq!(in_out.len(), message.len() + 16);
                    assert_eq!(opened(&mut recipient, b"aad", &in_out).unwrap(), message);
                }
                let len = 255 * suite.kdf.hkdf.hash_len();
                assert_eq!(
                    exported(|out| sender.export(b"ctx", out), len),
                    exported(|out| recipient.export(b"ctx", out), len),
                );
                assert_eq!(
                    sender.export(b"ctx", &mut vec![0; len + 1]),
                    Err(Error::WrongLength)
                );

                let (enc, exporter) = Exporter::sender(suite.kdf, public_key, b"info").unwrap();
                let other =
                    Exporter::recipient(suite.kdf, &private_key, enc.as_ref(), b"info").unwrap();
                assert_eq!(
                    exported(|out| exporter.export(b"", out), 0),
                    exported(|out| other.export(b"", out), 0),
                );
                assert_eq!(
                    exported(|out| exporter.export(b"ctx", out), 42),
                    exported(|out| other.export(b"ctx", out), 42),
                );
            }
        }
    }

    /// `point`, an uncompressed NIST point, compressed.
    fn compressed(point: &[u8]) -> Vec<u8> {
        let mut compressed = vec![2 | (point[point.len() - 1] & 1)];
        compressed.extend(&point[1..1 + point.len() / 2]);
        compressed
    }

    // Agreement normalizes both encodings. The KEM transcript must retain the wire bytes.
    #[test]
    fn opens_noncanonical_enc() {
        let suite = Suite {
            kdf: &HKDF_SHA256,
            aead: &AES_128_GCM,
        };
        for kem in KEMS {
            let Some(dh) = kem.dh.filter(|dh| dh.candidate_mask.is_some()) else {
                continue;
            };
            let private_key = PrivateKey::generate(kem).unwrap();
            let pk_rm = private_key.public_key();
            let ephemeral = PrivateKey::generate(kem).unwrap();
            let point = ephemeral.public_key().as_ref();
            let shared = dh_key(&ephemeral).agree(pk_rm.as_ref()).unwrap();
            let mut hybrid = point.to_vec();
            hybrid[0] = 6 | (point[point.len() - 1] & 1);
            for enc in [compressed(point), hybrid] {
                assert!(PublicKey::new(kem, &enc).is_err());
                let mut sender = {
                    let _entry = low::Entry::new_secret();
                    let secret =
                        SharedSecret::dh(kem, dh.kdf, shared.as_ref(), &enc, pk_rm.as_ref());
                    Sender::schedule(suite, &secret, b"info")
                };
                let mut sealed = b"message".to_vec();
                sender.seal_in_place_append_tag(b"", &mut sealed).unwrap();

                let mut recipient = Recipient::new(suite, &private_key, &enc, b"info").unwrap();
                assert_eq!(opened(&mut recipient, b"", &sealed).unwrap(), b"message");
                // Its uncompressed form is another `enc`.
                let mut recipient = Recipient::new(suite, &private_key, point, b"info").unwrap();
                assert_eq!(
                    opened(&mut recipient, b"", &sealed),
                    Err(Error::DecryptFailed)
                );
            }
        }
    }

    #[test]
    fn refuses_malformed_keys() {
        for kem in KEMS {
            let private_key = PrivateKey::generate(kem).unwrap();
            let public_key = private_key.public_key();
            let suite = Suite {
                kdf: &HKDF_SHA256,
                aead: &AES_128_GCM,
            };
            let rejected = |result: Result<(), Error>| {
                assert!(matches!(result, Err(Error::KeyRejected(_))), "{kem:?}")
            };

            let bytes = public_key.as_ref();
            let mut long = bytes.to_vec();
            long.push(0);
            for bad in [&bytes[..bytes.len() - 1], &long, &[]] {
                rejected(PublicKey::new(kem, bad).map(|_| ()));
                rejected(Recipient::new(suite, &private_key, bad, b"").map(|_| ()));
                rejected(Exporter::recipient(&HKDF_SHA256, &private_key, bad, b"").map(|_| ()));
            }
            let candidate_mask = kem.dh.map(|dh| dh.candidate_mask);
            if candidate_mask.is_some_and(|mask| mask.is_some()) {
                // RFC 9180 serializes a point uncompressed, and no
                // recipient opens what is sealed to a compressed one (see
                // `opens_noncanonical_enc`).
                rejected(PublicKey::new(kem, &compressed(bytes)).map(|_| ()));

                let mut off_curve = bytes.to_vec();
                off_curve[kem.public_len - 1] ^= 1;
                rejected(PublicKey::new(kem, &off_curve).map(|_| ()));
                rejected(Recipient::new(suite, &private_key, &off_curve, b"").map(|_| ()));

                rejected(PrivateKey::from_bytes(kem, &vec![0; kem.private_len]).map(|_| ()));
                rejected(PrivateKey::from_bytes(kem, &vec![0xff; kem.private_len]).map(|_| ()));
            } else if candidate_mask.is_some() {
                // A small-order point gives an all-zero shared secret.
                let small_order = vec![0; kem.public_len];
                let public_key = PublicKey::new(kem, &small_order).unwrap();
                rejected(Sender::new(suite, &public_key, b"").map(|_| ()));
                rejected(Exporter::sender(&HKDF_SHA256, &public_key, b"").map(|_| ()));
                rejected(Recipient::new(suite, &private_key, &small_order, b"").map(|_| ()));
            } else {
                // Every coefficient of ML-KEM's key is 4095, at or above q.
                rejected(PublicKey::new(kem, &vec![0xff; bytes.len()]).map(|_| ()));
                let short = vec![1; kem.private_len - 1];
                rejected(PrivateKey::from_bytes(kem, &short).map(|_| ()));
            }
            rejected(PrivateKey::from_bytes(kem, &vec![1; kem.private_len + 1]).map(|_| ()));
        }
    }

    #[test]
    fn message_limit() {
        let private_key = PrivateKey::generate(&DHKEM_X25519_HKDF_SHA256).unwrap();
        let suite = Suite {
            kdf: &HKDF_SHA256,
            aead: &AES_256_GCM,
        };
        let (enc, mut sender) = Sender::new(suite, private_key.public_key(), b"").unwrap();
        let mut recipient = Recipient::new(suite, &private_key, enc.as_ref(), b"").unwrap();
        sender.sealing.seq = u64::MAX - 1;
        recipient.sealing.seq = u64::MAX - 1;

        let mut last = b"last".to_vec();
        sender.seal_in_place_append_tag(b"", &mut last).unwrap();
        assert_eq!(opened(&mut recipient, b"", &last).unwrap(), b"last");

        let mut refused = b"refused".to_vec();
        assert_eq!(
            sender.seal_in_place_append_tag(b"", &mut refused),
            Err(Error::MessageLimitReached)
        );
        assert_eq!(refused, b"refused");
        assert_eq!(
            opened(&mut recipient, b"", &last),
            Err(Error::MessageLimitReached)
        );
    }

    #[test]
    fn derives_from_any_length() {
        for kem in KEMS {
            // MLS's P-521 suite derives keys from 64 bytes.
            for len in [0, 1, kem.private_len - 2, kem.private_len, 200] {
                let ikm = vec![0x42; len];
                let key = PrivateKey::derive(kem, &ikm).unwrap();
                let again = PrivateKey::derive(kem, &ikm).unwrap();
                assert_eq!(key.public_key().as_ref(), again.public_key().as_ref());
            }
        }
    }
}

#[cfg(test)]
mod test;
