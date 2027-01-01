//! Public key signatures: ECDSA on P-256 and P-384, RSA, and Ed25519.
//!
//! Calls that take a [`rand::SecureRandom`] to generate a key or sign draw
//! from the system random source inside rind, which `rng`, the only
//! `SecureRandom`, also is. ECDSA and RSA-PSS signatures are randomized, so
//! a signature never matches one a fixed source would give.

use core::fmt;

/// An RSA public key as its big-endian modulus and exponent.
#[cfg(feature = "alloc")]
pub use crate::rsa::PublicKeyComponents as RsaPublicKeyComponents;
#[cfg(feature = "alloc")]
pub use crate::rsa::{
    RsaParameters,
    padding::{
        RSA_PKCS1_SHA256, RSA_PKCS1_SHA384, RSA_PKCS1_SHA512, RSA_PSS_SHA256, RSA_PSS_SHA384,
        RSA_PSS_SHA512, RsaEncoding,
    },
    verification::{
        RSA_PKCS1_1024_8192_SHA1_FOR_LEGACY_USE_ONLY,
        RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY,
        RSA_PKCS1_1024_8192_SHA512_FOR_LEGACY_USE_ONLY,
        RSA_PKCS1_2048_8192_SHA1_FOR_LEGACY_USE_ONLY, RSA_PKCS1_2048_8192_SHA256,
        RSA_PKCS1_2048_8192_SHA384, RSA_PKCS1_2048_8192_SHA512, RSA_PKCS1_3072_8192_SHA384,
        RSA_PSS_2048_8192_SHA256, RSA_PSS_2048_8192_SHA384, RSA_PSS_2048_8192_SHA512,
    },
};
use crate::{der, error, pkcs8, rand, sealed};

/// An RSA key pair, for signing.
#[cfg(feature = "alloc")]
pub type RsaKeyPair = crate::rsa::KeyPair;

/// A signature from an ECDSA or Ed25519 key pair.
#[derive(Clone, Copy)]
pub struct Signature {
    value: [u8; MAX_LEN],
    len: usize,
}

// ring's capacity, for a P-384 ASN.1 signature: a SEQUENCE, with two bytes
// allowed for its length, of two INTEGERs, each with a tag, a length, and a
// sign byte. The longest DER encoding needs one length byte, so 104 bytes.
const MAX_LEN: usize = 3 + 2 * (3 + 48);

impl Signature {
    fn new(signature: &[u8]) -> Result<Self, error::Unspecified> {
        let mut value = [0; MAX_LEN];
        value
            .get_mut(..signature.len())
            .ok_or(error::Unspecified)?
            .copy_from_slice(signature);
        Ok(Self {
            value,
            len: signature.len(),
        })
    }
}

impl AsRef<[u8]> for Signature {
    #[expect(clippy::expect_used, reason = "`new` held the length to the buffer's")]
    fn as_ref(&self) -> &[u8] {
        self.value
            .get(..self.len)
            .expect("`new` held the length to the buffer's")
    }
}

/// A key pair, whose public key verifies what it signs.
pub trait KeyPair: fmt::Debug + Send + Sized + Sync {
    /// The public key's type.
    type PublicKey: AsRef<[u8]> + fmt::Debug + Clone + Send + Sized + Sync;

    /// Returns the public key.
    fn public_key(&self) -> &Self::PublicKey;
}

/// A signature verification algorithm.
pub trait VerificationAlgorithm: fmt::Debug + Sync + sealed::Sealed {
    /// Verifies `signature` over `msg` with the encoded `public_key`.
    fn verify(
        &self,
        public_key: untrusted::Input<'_>,
        msg: untrusted::Input<'_>,
        signature: untrusted::Input<'_>,
    ) -> Result<(), error::Unspecified>;
}

/// Maps rind's verdict on a key and signature to ring's.
pub(crate) fn verified(result: Result<(), rind::Error>) -> Result<(), error::Unspecified> {
    result.map_err(|_| error::Unspecified)
}

/// A peer's encoded public key, parsed only when it verifies.
#[derive(Clone, Copy)]
pub struct UnparsedPublicKey<B> {
    algorithm: &'static dyn VerificationAlgorithm,
    bytes: B,
}

impl<B> UnparsedPublicKey<B> {
    /// Wraps the encoded key for `algorithm`.
    pub fn new(algorithm: &'static dyn VerificationAlgorithm, bytes: B) -> Self {
        Self { algorithm, bytes }
    }

    /// Verifies `signature` over `message`, failing for a malformed key or signature.
    pub fn verify(&self, message: &[u8], signature: &[u8]) -> Result<(), error::Unspecified>
    where
        B: AsRef<[u8]>,
    {
        self.algorithm.verify(
            untrusted::Input::from(self.bytes.as_ref()),
            untrusted::Input::from(message),
            untrusted::Input::from(signature),
        )
    }
}

impl<B: AsRef<[u8]>> AsRef<[u8]> for UnparsedPublicKey<B> {
    fn as_ref(&self) -> &[u8] {
        self.bytes.as_ref()
    }
}

impl<B: AsRef<[u8]> + fmt::Debug> fmt::Debug for UnparsedPublicKey<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnparsedPublicKey")
            .field("algorithm", &self.algorithm)
            .field("bytes", &crate::Hex(self.bytes.as_ref()))
            .finish()
    }
}

mod public_key {
    use core::fmt;

    /// An ECDSA key pair's uncompressed point. `Copy`, as ring's is, and
    /// a type of its own, as ring's is, apart from [`Ed25519PublicKey`].
    #[derive(Clone, Copy)]
    pub struct PublicKey {
        bytes: [u8; MAX_LEN],
        len: usize,
    }

    // P-384's uncompressed point.
    const MAX_LEN: usize = 1 + 2 * 48;

    impl PublicKey {
        /// Copies `key`, which rind encoded for a curve rind-ring offers.
        #[expect(
            clippy::expect_used,
            reason = "P-384's point, the longest, fills the buffer"
        )]
        pub(crate) fn new(key: &[u8]) -> Self {
            let mut bytes = [0; MAX_LEN];
            bytes
                .get_mut(..key.len())
                .expect("P-384's point, the longest, fills the buffer")
                .copy_from_slice(key);
            Self {
                bytes,
                len: key.len(),
            }
        }

        pub(crate) fn wipe(&mut self) {
            zeroize::Zeroize::zeroize(&mut self.bytes[..]);
            zeroize::Zeroize::zeroize(&mut self.len);
        }
    }

    impl AsRef<[u8]> for PublicKey {
        #[expect(clippy::expect_used, reason = "`new` held the length to the buffer's")]
        fn as_ref(&self) -> &[u8] {
            self.bytes
                .get(..self.len)
                .expect("`new` held the length to the buffer's")
        }
    }

    impl fmt::Debug for PublicKey {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_tuple("PublicKey")
                .field(&crate::Hex(self.as_ref()))
                .finish()
        }
    }

    /// An Ed25519 key pair's 32 bytes. `Copy`, as ring's is.
    #[derive(Clone, Copy)]
    pub struct Ed25519PublicKey([u8; 32]);

    impl Ed25519PublicKey {
        /// Copies `key`, rind's 32-byte encoding.
        pub(crate) fn new(key: &[u8]) -> Self {
            let mut bytes = [0; 32];
            bytes.copy_from_slice(key);
            Self(bytes)
        }

        pub(crate) fn wipe(&mut self) {
            zeroize::Zeroize::zeroize(&mut self.0[..]);
        }
    }

    impl AsRef<[u8]> for Ed25519PublicKey {
        fn as_ref(&self) -> &[u8] {
            &self.0
        }
    }

    impl fmt::Debug for Ed25519PublicKey {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_tuple("PublicKey")
                .field(&crate::Hex(self.as_ref()))
                .finish()
        }
    }
}

use public_key::{Ed25519PublicKey, PublicKey};

/// An ECDSA verification algorithm: a curve, a hash, and a signature encoding.
pub struct EcdsaVerificationAlgorithm {
    rind: &'static rind::ecdsa::VerificationAlgorithm,
    id: &'static str,
}

impl fmt::Debug for EcdsaVerificationAlgorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.id)
    }
}

impl sealed::Sealed for EcdsaVerificationAlgorithm {}

impl VerificationAlgorithm for EcdsaVerificationAlgorithm {
    fn verify(
        &self,
        public_key: untrusted::Input<'_>,
        msg: untrusted::Input<'_>,
        signature: untrusted::Input<'_>,
    ) -> Result<(), error::Unspecified> {
        let public_key = public_key.as_slice_less_safe();
        // ring takes the point uncompressed only, where rind also takes it
        // compressed or hybrid.
        if public_key.first() != Some(&0x04) {
            return Err(error::Unspecified);
        }
        let key = rind::ecdsa::PublicKey::new(self.rind, public_key);
        verified(
            key.and_then(|key| {
                key.verify(msg.as_slice_less_safe(), signature.as_slice_less_safe())
            }),
        )
    }
}

macro_rules! ecdsa_verification {
    ($name:ident, $rind:ident, $doc:expr) => {
        #[doc = $doc]
        pub static $name: EcdsaVerificationAlgorithm = EcdsaVerificationAlgorithm {
            rind: &rind::ecdsa::verify::$rind,
            id: stringify!($name),
        };
    };
}

ecdsa_verification!(
    ECDSA_P256_SHA256_ASN1,
    P256_SHA256_ASN1,
    "ECDSA on P-256 with SHA-256, ASN.1 DER signatures."
);
ecdsa_verification!(
    ECDSA_P256_SHA256_FIXED,
    P256_SHA256_FIXED,
    "ECDSA on P-256 with SHA-256, `r || s` signatures."
);
ecdsa_verification!(
    ECDSA_P256_SHA384_ASN1,
    P256_SHA384_ASN1,
    "ECDSA on P-256 with SHA-384, ASN.1 DER signatures."
);
ecdsa_verification!(
    ECDSA_P384_SHA256_ASN1,
    P384_SHA256_ASN1,
    "ECDSA on P-384 with SHA-256, ASN.1 DER signatures."
);
ecdsa_verification!(
    ECDSA_P384_SHA384_ASN1,
    P384_SHA384_ASN1,
    "ECDSA on P-384 with SHA-384, ASN.1 DER signatures."
);
ecdsa_verification!(
    ECDSA_P384_SHA384_FIXED,
    P384_SHA384_FIXED,
    "ECDSA on P-384 with SHA-384, `r || s` signatures."
);

/// An ECDSA signing algorithm, which an [`EcdsaKeyPair`] is bound to.
pub struct EcdsaSigningAlgorithm {
    rind: &'static rind::ecdsa::SigningAlgorithm,
    pkcs8: &'static pkcs8::Template,
    id: &'static str,
}

impl fmt::Debug for EcdsaSigningAlgorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.id)
    }
}

impl PartialEq for EcdsaSigningAlgorithm {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for EcdsaSigningAlgorithm {}

macro_rules! ecdsa_signing {
    ($name:ident, $curve:ident, $rind:ident, $doc:expr) => {
        #[doc = $doc]
        pub static $name: EcdsaSigningAlgorithm = EcdsaSigningAlgorithm {
            rind: &rind::ecdsa::sign::$rind,
            pkcs8: &pkcs8::$curve,
            id: stringify!($name),
        };
    };
}

ecdsa_signing!(
    ECDSA_P256_SHA256_ASN1_SIGNING,
    P256,
    P256_SHA256_ASN1,
    "ECDSA on P-256 with SHA-256, ASN.1 DER signatures."
);
ecdsa_signing!(
    ECDSA_P256_SHA256_FIXED_SIGNING,
    P256,
    P256_SHA256_FIXED,
    "ECDSA on P-256 with SHA-256, `r || s` signatures."
);
ecdsa_signing!(
    ECDSA_P384_SHA384_ASN1_SIGNING,
    P384,
    P384_SHA384_ASN1,
    "ECDSA on P-384 with SHA-384, ASN.1 DER signatures."
);
ecdsa_signing!(
    ECDSA_P384_SHA384_FIXED_SIGNING,
    P384,
    P384_SHA384_FIXED,
    "ECDSA on P-384 with SHA-384, `r || s` signatures."
);

/// An ECDSA private key and its public key, bound to one signing algorithm.
pub struct EcdsaKeyPair {
    key: rind::ecdsa::KeyPair,
    public_key: PublicKey,
}

impl EcdsaKeyPair {
    /// Generates a key pair for `alg` and returns it as PKCS#8.
    pub fn generate_pkcs8(
        alg: &'static EcdsaSigningAlgorithm,
        rng: &dyn rand::SecureRandom,
    ) -> Result<pkcs8::Document, error::Unspecified> {
        let _ = rng;
        let key = rind::ecdsa::KeyPair::generate(alg.rind).map_err(|_| error::Unspecified)?;
        Ok(pkcs8::Document::new(
            alg.pkcs8,
            key.to_scalar().as_ref(),
            key.public_key().as_ref(),
        ))
    }

    /// Loads a PKCS#8 `ECPrivateKey` on `alg`'s curve, refused unless it
    /// carries its public key as an uncompressed point.
    pub fn from_pkcs8(
        alg: &'static EcdsaSigningAlgorithm,
        pkcs8: &[u8],
        rng: &dyn rand::SecureRandom,
    ) -> Result<Self, error::KeyRejected> {
        let _ = rng;
        der::pkcs8_v1_only(pkcs8)?;
        let key =
            rind::ecdsa::KeyPair::from_pkcs8(alg.rind, pkcs8).map_err(error::KeyRejected::rind)?;
        // ring requires the public key, uncompressed, where rind also takes
        // it compressed or hybrid.
        match der::ecdsa_pkcs8_public_key(pkcs8) == Some(key.public_key().as_ref()) {
            true => Ok(Self::new(key)),
            false => Err(error::KeyRejected::invalid_encoding()),
        }
    }

    /// Loads a big-endian private scalar, refused unless `public_key`, an
    /// uncompressed point, is its public key.
    pub fn from_private_key_and_public_key(
        alg: &'static EcdsaSigningAlgorithm,
        private_key: &[u8],
        public_key: &[u8],
        rng: &dyn rand::SecureRandom,
    ) -> Result<Self, error::KeyRejected> {
        let _ = rng;
        let key =
            rind::ecdsa::KeyPair::from_scalar_and_public_key(alg.rind, private_key, public_key)
                .map_err(error::KeyRejected::rind)?;
        // rind also takes the point compressed or hybrid, which ring refuses.
        match key.public_key().as_ref() == public_key {
            true => Ok(Self::new(key)),
            false => Err(error::KeyRejected::inconsistent_components()),
        }
    }

    fn new(key: rind::ecdsa::KeyPair) -> Self {
        let public_key = PublicKey::new(key.public_key().as_ref());
        Self { key, public_key }
    }

    /// Signs `message` with a fresh random nonce.
    pub fn sign(
        &self,
        rng: &dyn rand::SecureRandom,
        message: &[u8],
    ) -> Result<Signature, error::Unspecified> {
        let _ = rng;
        let signature = self.key.sign(message).map_err(|_| error::Unspecified)?;
        Signature::new(signature.as_ref())
    }
}

impl KeyPair for EcdsaKeyPair {
    type PublicKey = PublicKey;

    fn public_key(&self) -> &PublicKey {
        &self.public_key
    }
}

impl fmt::Debug for EcdsaKeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EcdsaKeyPair")
            .field("public_key", &self.public_key)
            .finish()
    }
}

impl Drop for EcdsaKeyPair {
    fn drop(&mut self) {
        self.public_key.wipe();
    }
}

/// Ed25519 verification.
pub struct EdDSAParameters;

impl fmt::Debug for EdDSAParameters {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ring::signature::ED25519")
    }
}

impl sealed::Sealed for EdDSAParameters {}

impl VerificationAlgorithm for EdDSAParameters {
    fn verify(
        &self,
        public_key: untrusted::Input<'_>,
        msg: untrusted::Input<'_>,
        signature: untrusted::Input<'_>,
    ) -> Result<(), error::Unspecified> {
        let key = rind::ed25519::PublicKey::new(public_key.as_slice_less_safe());
        verified(
            key.and_then(|key| {
                key.verify(msg.as_slice_less_safe(), signature.as_slice_less_safe())
            }),
        )
    }
}

/// Ed25519 verification, with 32-byte public keys.
pub static ED25519: EdDSAParameters = EdDSAParameters;

/// The length of an Ed25519 public key, in bytes.
pub const ED25519_PUBLIC_KEY_LEN: usize = 32;

/// An Ed25519 private key and its public key.
pub struct Ed25519KeyPair {
    key: rind::ed25519::KeyPair,
    public_key: Ed25519PublicKey,
}

impl Ed25519KeyPair {
    /// Generates a key pair and returns it as PKCS#8 v2, with its public key.
    pub fn generate_pkcs8(
        rng: &dyn rand::SecureRandom,
    ) -> Result<pkcs8::Document, error::Unspecified> {
        let _ = rng;
        let key = rind::ed25519::KeyPair::generate().map_err(|_| error::Unspecified)?;
        Ok(pkcs8::Document::new(
            &pkcs8::ED25519,
            key.to_seed().as_ref(),
            key.public_key().as_ref(),
        ))
    }

    /// Loads a PKCS#8 v2 key, refused unless its public key matches.
    ///
    /// A v1 document, which carries no public key, is refused: load it with
    /// [`Self::from_pkcs8_maybe_unchecked`].
    pub fn from_pkcs8(pkcs8: &[u8]) -> Result<Self, error::KeyRejected> {
        Self::from_pkcs8_(pkcs8, false)
    }

    /// Loads a PKCS#8 v1 key, or a v2 key, refused unless its public key matches.
    pub fn from_pkcs8_maybe_unchecked(pkcs8: &[u8]) -> Result<Self, error::KeyRejected> {
        Self::from_pkcs8_(pkcs8, true)
    }

    fn from_pkcs8_(pkcs8: &[u8], v1: bool) -> Result<Self, error::KeyRejected> {
        let key = der::ed25519_pkcs8(pkcs8, v1)?;
        match key.public_key {
            Some(public_key) => Self::from_seed_and_public_key(key.seed, public_key),
            None => Self::from_seed_unchecked(key.seed),
        }
    }

    /// Loads a 32-byte seed, refused unless `public_key` is its public key.
    pub fn from_seed_and_public_key(
        seed: &[u8],
        public_key: &[u8],
    ) -> Result<Self, error::KeyRejected> {
        let pair = Self::from_seed_unchecked(seed)?;
        if public_key.len() != ED25519_PUBLIC_KEY_LEN {
            return Err(error::KeyRejected::invalid_encoding());
        }
        if pair.public_key().as_ref() != public_key {
            return Err(error::KeyRejected::inconsistent_components());
        }
        Ok(pair)
    }

    /// Loads a 32-byte seed, computing its public key.
    pub fn from_seed_unchecked(seed: &[u8]) -> Result<Self, error::KeyRejected> {
        let seed: &[u8; 32] = seed
            .try_into()
            .map_err(|_| error::KeyRejected::invalid_encoding())?;
        Ok(Self::new(rind::ed25519::KeyPair::from_seed(seed)))
    }

    fn new(key: rind::ed25519::KeyPair) -> Self {
        let public_key = Ed25519PublicKey::new(key.public_key().as_ref());
        Self { key, public_key }
    }

    /// Signs `msg`.
    #[expect(clippy::expect_used, reason = "an Ed25519 signature is 64 bytes")]
    pub fn sign(&self, msg: &[u8]) -> Signature {
        Signature::new(self.key.sign(msg).as_ref()).expect("an Ed25519 signature is 64 bytes")
    }
}

impl KeyPair for Ed25519KeyPair {
    type PublicKey = Ed25519PublicKey;

    fn public_key(&self) -> &Ed25519PublicKey {
        &self.public_key
    }
}

impl fmt::Debug for Ed25519KeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Ed25519KeyPair")
            .field("public_key", &self.public_key)
            .finish()
    }
}

impl Drop for Ed25519KeyPair {
    fn drop(&mut self) {
        self.public_key.wipe();
    }
}

#[cfg(test)]
mod tests {
    use super::Signature;

    #[test]
    fn signature_buffer_holds_105_bytes() {
        // ring's capacity, which allows a two-byte SEQUENCE length that P-384's
        // longest DER signature (104 bytes) never needs. `Signature::new`
        // checks only capacity.
        let longest = [0x30; 105];
        assert!(Signature::new(&longest).is_ok());
        let mut longer = longest.to_vec();
        longer.push(0x30);
        assert!(Signature::new(&longer).is_err());
    }
}
