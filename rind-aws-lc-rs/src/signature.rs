//! Public key signatures: ECDSA on P-256, P-384, and P-521, RSA, Ed25519,
//! and ML-DSA.
//!
//! Calls that take a [`rand::SecureRandom`] to sign draw from the system
//! random source inside rind, which `rng`, the only `SecureRandom`, also is.

use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec;
use alloc::vec::Vec;
use core::any::Any;
use core::fmt;
use core::marker::PhantomData;
use core::ops::Deref;

use crate::digest::{self, AlgorithmId, Digest};
use crate::encoding::{
    AsBigEndian, AsDer, Curve25519SeedBin, EcPrivateKeyBin, EcPrivateKeyRfc5915Der,
    EcPublicKeyCompressedBin, EcPublicKeyUncompressedBin, Pkcs8V1Der, Pkcs8V2Der, PublicKeyX509Der,
};
use crate::error::{KeyRejected, Unspecified, unspecified};
#[cfg(feature = "unstable")]
pub use crate::pqdsa::PqdsaVerifier;
pub use crate::pqdsa::{
    PqdsaKeyPair, PqdsaPrivateKey, PqdsaPublicKey, PqdsaSigningAlgorithm,
    PqdsaVerificationAlgorithm,
};
use crate::refused::{self, Wanted};
pub use crate::rsa::signing::{
    RSA_PKCS1_SHA256, RSA_PKCS1_SHA384, RSA_PKCS1_SHA512, RSA_PSS_SHA256, RSA_PSS_SHA384,
    RSA_PSS_SHA512, RsaEncoding, RsaSignatureEncoding,
};
pub use crate::rsa::verification::{
    RSA_PKCS1_1024_8192_SHA1_FOR_LEGACY_USE_ONLY, RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY,
    RSA_PKCS1_1024_8192_SHA512_FOR_LEGACY_USE_ONLY, RSA_PKCS1_2048_8192_SHA1_FOR_LEGACY_USE_ONLY,
    RSA_PKCS1_2048_8192_SHA256, RSA_PKCS1_2048_8192_SHA384, RSA_PKCS1_2048_8192_SHA512,
    RSA_PKCS1_3072_8192_SHA384, RSA_PSS_2048_8192_SHA256, RSA_PSS_2048_8192_SHA384,
    RSA_PSS_2048_8192_SHA512,
};
pub use crate::rsa::{
    KeyPair as RsaKeyPair, PublicKey as RsaSubjectPublicKey,
    PublicKeyComponents as RsaPublicKeyComponents, RsaParameters, RsaPssSaltLength,
    RsaSignaturePadding,
};
use crate::spki::{self, Curve, Spki};
use crate::wipe::Wiped;
use crate::{pkcs8, rand, sealed};

/// A signature.
#[derive(Clone, Copy)]
pub struct Signature(SignatureBytes);

/// rind's signature, of whichever algorithm signed it.
#[derive(Clone, Copy)]
enum SignatureBytes {
    Ecdsa(rind::ecdsa::Signature),
    Ed25519(rind::ed25519::Signature),
}

impl AsRef<[u8]> for Signature {
    fn as_ref(&self) -> &[u8] {
        match &self.0 {
            SignatureBytes::Ecdsa(signature) => signature.as_ref(),
            SignatureBytes::Ed25519(signature) => signature.as_ref(),
        }
    }
}

/// A key pair, whose public key verifies what it signs.
pub trait KeyPair: fmt::Debug + Send + Sized + Sync {
    /// The public key's type.
    type PublicKey: AsRef<[u8]> + fmt::Debug + Clone + Send + Sized + Sync;

    /// The public key.
    fn public_key(&self) -> &Self::PublicKey;
}

/// The longest context string an ML-DSA signature takes, in bytes.
#[cfg(feature = "unstable")]
pub const MAX_SIGNATURE_CONTEXT_LEN: usize = 255;

pub(crate) use private::ParsedKey;

pub(crate) mod private {
    use rind::ml_dsa::{MlDsa44, MlDsa65, MlDsa87};

    use crate::digest::Digest;
    use crate::error::{KeyRejected, Unspecified};

    /// A public key rind parsed, of the algorithm that parsed it.
    pub(crate) enum ParsedKey {
        Ecdsa(rind::ecdsa::PublicKey),
        Ed25519(rind::ed25519::PublicKey),
        MlDsa44(rind::ml_dsa::PublicKey<MlDsa44>),
        MlDsa65(rind::ml_dsa::PublicKey<MlDsa65>),
        MlDsa87(rind::ml_dsa::PublicKey<MlDsa87>),
        Rsa(crate::rsa::PublicEngine),
        RsaPss(crate::rsa::pss::PssOnly),
    }

    impl ParsedKey {
        /// The key as a `SubjectPublicKeyInfo`, which fails for an
        /// `id-RSASSA-PSS` key, as AWS-LC does not encode one either.
        pub(crate) fn to_spki(&self) -> Result<alloc::vec::Vec<u8>, Unspecified> {
            Ok(match self {
                Self::Ecdsa(key) => key.to_spki().as_ref().to_vec(),
                Self::Ed25519(key) => key.to_spki().as_ref().to_vec(),
                Self::MlDsa44(key) => key.to_spki().as_ref().to_vec(),
                Self::MlDsa65(key) => key.to_spki().as_ref().to_vec(),
                Self::MlDsa87(key) => key.to_spki().as_ref().to_vec(),
                Self::Rsa(key) => key.to_spki(),
                Self::RsaPss(_) => return Err(Unspecified),
            })
        }
    }

    /// How a verification algorithm parses keys and verifies with rind. It
    /// also seals [`super::VerificationAlgorithm`], whose one private
    /// supertrait it is, as aws-lc-rs's has one. It is `pub(crate)`, since
    /// code bounded by the subtrait could otherwise call these methods,
    /// which aws-lc-rs's sealing trait does not have.
    pub(crate) trait Verify: crate::sealed::Sealed {
        /// Parses an encoded public key.
        ///
        /// An RSA key outside the algorithm's range parses, as aws-lc-rs
        /// keeps it, and fails each verification.
        fn parse(&self, public_key: &[u8]) -> Result<ParsedKey, KeyRejected>;

        /// Verifies `signature` over `msg`.
        fn verify_parsed(
            &self,
            key: &ParsedKey,
            msg: &[u8],
            signature: &[u8],
        ) -> Result<(), Unspecified>;

        /// Verifies `signature` over the message `digest` hashes.
        fn verify_parsed_digest(
            &self,
            key: &ParsedKey,
            digest: &Digest,
            signature: &[u8],
        ) -> Result<(), Unspecified>;
    }
}

/// A signature verification algorithm.
#[expect(
    private_bounds,
    reason = "sealed, as aws-lc-rs's is: callers cannot implement it"
)]
pub trait VerificationAlgorithm: fmt::Debug + Sync + Any + private::Verify {
    /// Verifies `signature` over `msg` with the encoded `public_key`.
    #[cfg(feature = "ring-sig-verify")]
    #[deprecated(
        since = "1.0.0",
        note = "please use `VerificationAlgorithm::verify_sig` instead"
    )]
    fn verify(
        &self,
        public_key: untrusted::Input<'_>,
        msg: untrusted::Input<'_>,
        signature: untrusted::Input<'_>,
    ) -> Result<(), Unspecified>;

    /// Verifies `signature` over `msg` with the encoded `public_key`.
    fn verify_sig(
        &self,
        public_key: &[u8],
        msg: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified>;

    /// Verifies `signature` over the message `digest` hashes with the
    /// encoded `public_key`. Only ECDSA verifies over a digest.
    fn verify_digest_sig(
        &self,
        public_key: &[u8],
        digest: &Digest,
        signature: &[u8],
    ) -> Result<(), Unspecified>;
}

/// Implements [`VerificationAlgorithm`] through [`private::Verify`].
macro_rules! verification_algorithm {
    ($ty:ty) => {
        impl $crate::sealed::Sealed for $ty {}

        impl $crate::signature::VerificationAlgorithm for $ty {
            #[cfg(feature = "ring-sig-verify")]
            fn verify(
                &self,
                public_key: untrusted::Input<'_>,
                msg: untrusted::Input<'_>,
                signature: untrusted::Input<'_>,
            ) -> Result<(), $crate::error::Unspecified> {
                self.verify_sig(
                    public_key.as_slice_less_safe(),
                    msg.as_slice_less_safe(),
                    signature.as_slice_less_safe(),
                )
            }

            fn verify_sig(
                &self,
                public_key: &[u8],
                msg: &[u8],
                signature: &[u8],
            ) -> Result<(), $crate::error::Unspecified> {
                use $crate::signature::private::Verify;
                let key = self
                    .parse(public_key)
                    .map_err(|_| $crate::error::Unspecified)?;
                self.verify_parsed(&key, msg, signature)
            }

            fn verify_digest_sig(
                &self,
                public_key: &[u8],
                digest: &$crate::digest::Digest,
                signature: &[u8],
            ) -> Result<(), $crate::error::Unspecified> {
                use $crate::signature::private::Verify;
                let key = self
                    .parse(public_key)
                    .map_err(|_| $crate::error::Unspecified)?;
                self.verify_parsed_digest(&key, digest, signature)
            }
        }
    };
}
pub(crate) use verification_algorithm;

/// A peer's encoded public key, parsed only when it verifies.
#[derive(Clone)]
pub struct UnparsedPublicKey<B: AsRef<[u8]>> {
    algorithm: &'static dyn VerificationAlgorithm,
    bytes: B,
}

impl<B: Copy + AsRef<[u8]>> Copy for UnparsedPublicKey<B> {}

impl<B: AsRef<[u8]>> UnparsedPublicKey<B> {
    /// Wraps the encoded key for `algorithm`.
    pub fn new(algorithm: &'static dyn VerificationAlgorithm, bytes: B) -> Self {
        Self { algorithm, bytes }
    }

    /// Verifies `signature` over `message`.
    pub fn verify(&self, message: &[u8], signature: &[u8]) -> Result<(), Unspecified> {
        self.algorithm
            .verify_sig(self.bytes.as_ref(), message, signature)
    }

    /// Verifies `signature` over the message `digest` hashes.
    pub fn verify_digest(&self, digest: &Digest, signature: &[u8]) -> Result<(), Unspecified> {
        self.algorithm
            .verify_digest_sig(self.bytes.as_ref(), digest, signature)
    }

    /// Parses the key, to verify many signatures.
    pub fn parse(&self) -> Result<ParsedPublicKey, KeyRejected> {
        ParsedPublicKey::new(self.algorithm, self.bytes.as_ref())
    }
}

impl<B: AsRef<[u8]>> AsRef<[u8]> for UnparsedPublicKey<B> {
    fn as_ref(&self) -> &[u8] {
        self.bytes.as_ref()
    }
}

impl<B: AsRef<[u8]>> fmt::Debug for UnparsedPublicKey<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "UnparsedPublicKey {{ algorithm: {:?}, bytes: ",
            self.algorithm
        )?;
        fmt::Debug::fmt(&crate::Hex(self.bytes.as_ref()), f)?;
        f.write_str(" }")
    }
}

/// A public key, parsed once to verify many signatures.
#[derive(Clone)]
pub struct ParsedPublicKey {
    algorithm: &'static dyn VerificationAlgorithm,
    key: Arc<ParsedKey>,
    bytes: Box<[u8]>,
}

impl ParsedPublicKey {
    /// Parses `bytes` for `algorithm`.
    pub fn new<B: AsRef<[u8]>>(
        algorithm: &'static dyn VerificationAlgorithm,
        bytes: B,
    ) -> Result<Self, KeyRejected> {
        let key = algorithm.parse(bytes.as_ref())?;
        Ok(Self::from_parts(algorithm, key, bytes.as_ref()))
    }

    pub(crate) fn from_parts(
        algorithm: &'static dyn VerificationAlgorithm,
        key: ParsedKey,
        bytes: &[u8],
    ) -> Self {
        Self {
            algorithm,
            key: Arc::new(key),
            bytes: bytes.into(),
        }
    }

    /// The key's algorithm.
    #[must_use]
    pub fn algorithm(&self) -> &'static dyn VerificationAlgorithm {
        self.algorithm
    }

    /// The parsed key, to share.
    #[cfg(feature = "unstable")]
    pub(crate) fn key(&self) -> &Arc<ParsedKey> {
        &self.key
    }

    /// Verifies `signature` over `message`.
    pub fn verify_sig(&self, message: &[u8], signature: &[u8]) -> Result<(), Unspecified> {
        self.algorithm.verify_parsed(&self.key, message, signature)
    }

    /// Verifies `signature` over the message `digest` hashes.
    pub fn verify_digest_sig(&self, digest: &Digest, signature: &[u8]) -> Result<(), Unspecified> {
        self.algorithm
            .verify_parsed_digest(&self.key, digest, signature)
    }
}

impl AsDer<PublicKeyX509Der<'static>> for ParsedPublicKey {
    fn as_der(&self) -> Result<PublicKeyX509Der<'static>, Unspecified> {
        Ok(PublicKeyX509Der::new(self.key.to_spki()?))
    }
}

impl AsRef<[u8]> for ParsedPublicKey {
    /// The bytes the key was parsed from.
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}

impl fmt::Debug for ParsedPublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "ParsedPublicKey {{ algorithm: {:?}, bytes: ",
            self.algorithm
        )?;
        fmt::Debug::fmt(&crate::Hex(&self.bytes), f)?;
        f.write_str(" }")
    }
}

/// How an ECDSA signature is encoded.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
#[non_exhaustive]
pub enum EcdsaSignatureFormat {
    /// An ASN.1 DER `ECDSA-Sig-Value`.
    ASN1,
    /// `r || s`, each the curve's length.
    Fixed,
}

/// A curve ECDSA signs on.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
#[non_exhaustive]
pub enum EcdsaCurve {
    /// NIST P-256.
    P256,
    /// NIST P-384.
    P384,
    /// NIST P-521.
    P521,
    /// secp256k1, for which rind has no algorithm.
    P256K1,
}

/// A curve under the name aws-lc-rs's `Debug` output gives it.
#[expect(
    non_camel_case_types,
    reason = "named as aws-lc-rs names its algorithms"
)]
#[derive(Debug)]
enum CurveId {
    ECDSA_P256,
    ECDSA_P384,
    ECDSA_P521,
}

/// An ECDSA verification algorithm: a curve, a hash, and a signature
/// encoding.
///
/// It takes a public key as an X9.62 point, uncompressed, compressed, or
/// hybrid, or as a `SubjectPublicKeyInfo`, as aws-lc-rs does.
pub struct EcdsaVerificationAlgorithm {
    id: CurveId,
    digest: &'static digest::Algorithm,
    sig_format: EcdsaSignatureFormat,
    /// rind's algorithm, one for each combination of the fields above.
    rind: &'static rind::ecdsa::VerificationAlgorithm,
}

/// An [`EcdsaVerificationAlgorithm`], by its fields.
macro_rules! verification {
    ($id:ident, $digest:ident, $format:ident, $rind:ident) => {
        EcdsaVerificationAlgorithm {
            id: CurveId::$id,
            digest: &digest::$digest,
            sig_format: EcdsaSignatureFormat::$format,
            rind: &rind::ecdsa::verify::$rind,
        }
    };
}

impl PartialEq for EcdsaVerificationAlgorithm {
    fn eq(&self, other: &Self) -> bool {
        core::ptr::eq(self.rind, other.rind)
    }
}

impl Eq for EcdsaVerificationAlgorithm {}

impl fmt::Debug for EcdsaVerificationAlgorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EcdsaVerificationAlgorithm")
            .field("id", &self.id)
            .field("digest", &self.digest)
            .field("sig_format", &self.sig_format)
            .finish()
    }
}

impl EcdsaVerificationAlgorithm {
    /// The algorithm for `curve`, `digest`, and `sig_format`.
    ///
    /// `None` for what rind does not verify ECDSA with: secp256k1, and any
    /// digest but SHA-256, SHA-384, and SHA-512.
    #[must_use]
    #[inline]
    pub const fn get(
        curve: EcdsaCurve,
        digest: &digest::Algorithm,
        sig_format: EcdsaSignatureFormat,
    ) -> Option<&'static Self> {
        match EcdsaSigningAlgorithm::get(curve, digest, sig_format) {
            Some(algorithm) => Some(algorithm.0),
            None => None,
        }
    }

    /// The curve.
    #[must_use]
    #[inline]
    pub const fn curve(&self) -> EcdsaCurve {
        match self.id {
            CurveId::ECDSA_P256 => EcdsaCurve::P256,
            CurveId::ECDSA_P384 => EcdsaCurve::P384,
            CurveId::ECDSA_P521 => EcdsaCurve::P521,
        }
    }

    /// The hash of the message.
    #[must_use]
    #[inline]
    pub const fn digest_algorithm(&self) -> &'static digest::Algorithm {
        self.digest
    }

    /// How signatures are encoded.
    #[must_use]
    #[inline]
    pub const fn signature_format(&self) -> EcdsaSignatureFormat {
        self.sig_format
    }

    /// The curve, as a `SubjectPublicKeyInfo` names it.
    fn spki_curve(&self) -> &'static Curve {
        match self.id {
            CurveId::ECDSA_P256 => &spki::P256,
            CurveId::ECDSA_P384 => &spki::P384,
            CurveId::ECDSA_P521 => &spki::P521,
        }
    }

    /// `scalar` in the curve's full width, which rind asks for, or `None`
    /// unless it is in range. AWS-LC reads it as a big-endian integer of any
    /// width.
    fn full_width(&self, scalar: &[u8]) -> Option<Wiped<Vec<u8>>> {
        use rind::agreement::{self, PrivateKey};

        fn pad(
            algorithm: &'static agreement::Algorithm,
            scalar: &[u8],
            len: usize,
        ) -> Option<Wiped<Vec<u8>>> {
            // Split by public length. The low `len` bytes, left-padded with
            // zeros, represent the input iff every excess byte is zero.
            let (excess, low) = scalar.split_at(scalar.len().saturating_sub(len));
            let mut padded = Wiped::new(vec![0; len]);
            for (out, byte) in padded.iter_mut().rev().zip(low.iter().rev()) {
                *out = *byte;
            }
            let invalid = PrivateKey::from_scalar(algorithm, &padded).is_err();
            // OR consumes the entire prefix, without locating its first
            // nonzero byte. Reveal only the combined refusal decision.
            let high = excess.iter().fold(0u8, |acc, byte| acc | byte);
            rind::constant_time::verify(&[high, u8::from(invalid)], &[0, 0])
                .is_ok()
                .then_some(padded)
        }

        match self.id {
            CurveId::ECDSA_P256 => pad(&agreement::ECDH_P256, scalar, 32),
            CurveId::ECDSA_P384 => pad(&agreement::ECDH_P384, scalar, 48),
            CurveId::ECDSA_P521 => pad(&agreement::ECDH_P521, scalar, 66),
        }
    }

    /// Why aws-lc-rs refuses `public_key`, a point or a
    /// `SubjectPublicKeyInfo`.
    fn refused(&self, public_key: &[u8]) -> KeyRejected {
        match public_key {
            // The point at infinity, which it decodes and then refuses.
            [0] => KeyRejected::inconsistent_components(),
            _ => refused::ec_public(self.spki_curve(), public_key),
        }
    }
}

impl private::Verify for EcdsaVerificationAlgorithm {
    fn parse(&self, public_key: &[u8]) -> Result<ParsedKey, KeyRejected> {
        // A `SubjectPublicKeyInfo` that names the curve, as aws-lc reads
        // one, or else the raw point.
        let point = Spki::Curve(self.spki_curve())
            .key(public_key)
            .unwrap_or(public_key);
        rind::ecdsa::PublicKey::new(self.rind, point)
            .map(ParsedKey::Ecdsa)
            .map_err(|error| self.refused(public_key).because(error))
    }

    fn verify_parsed(
        &self,
        key: &ParsedKey,
        msg: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        let ParsedKey::Ecdsa(key) = key else {
            return Err(Unspecified);
        };
        key.verify(msg, signature).map_err(unspecified)
    }

    fn verify_parsed_digest(
        &self,
        key: &ParsedKey,
        digest: &Digest,
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        let ParsedKey::Ecdsa(key) = key else {
            return Err(Unspecified);
        };
        key.verify_digest(digest.signing(), signature)
            .map_err(unspecified)
    }
}

verification_algorithm!(EcdsaVerificationAlgorithm);

/// An ECDSA signing algorithm, which an [`EcdsaKeyPair`] is bound to.
pub struct EcdsaSigningAlgorithm(
    &'static EcdsaVerificationAlgorithm,
    &'static rind::ecdsa::SigningAlgorithm,
);

impl PartialEq for EcdsaSigningAlgorithm {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for EcdsaSigningAlgorithm {}

impl fmt::Debug for EcdsaSigningAlgorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("EcdsaSigningAlgorithm")
            .field(self.0)
            .finish()
    }
}

impl EcdsaSigningAlgorithm {
    /// The algorithm for `curve`, `digest`, and `sig_format`.
    ///
    /// `None` for what rind does not sign ECDSA with: secp256k1, and any
    /// digest but SHA-256, SHA-384, and SHA-512.
    #[must_use]
    #[inline]
    pub const fn get(
        curve: EcdsaCurve,
        digest: &digest::Algorithm,
        sig_format: EcdsaSignatureFormat,
    ) -> Option<&'static Self> {
        macro_rules! lookup {
            ($($curve:ident $id:ident $digest:ident $format:ident $rind:ident;)+) => {
                match (curve, digest.id, sig_format) {
                    $((EcdsaCurve::$curve, AlgorithmId::$digest, EcdsaSignatureFormat::$format) => {
                        Some(const {
                            &Self(
                                &verification!($id, $digest, $format, $rind),
                                &rind::ecdsa::sign::$rind,
                            )
                        })
                    })+
                    _ => None,
                }
            };
        }
        lookup!(
            P256 ECDSA_P256 SHA256 ASN1 P256_SHA256_ASN1;
            P256 ECDSA_P256 SHA256 Fixed P256_SHA256_FIXED;
            P256 ECDSA_P256 SHA384 ASN1 P256_SHA384_ASN1;
            P256 ECDSA_P256 SHA384 Fixed P256_SHA384_FIXED;
            P256 ECDSA_P256 SHA512 ASN1 P256_SHA512_ASN1;
            P256 ECDSA_P256 SHA512 Fixed P256_SHA512_FIXED;
            P384 ECDSA_P384 SHA256 ASN1 P384_SHA256_ASN1;
            P384 ECDSA_P384 SHA256 Fixed P384_SHA256_FIXED;
            P384 ECDSA_P384 SHA384 ASN1 P384_SHA384_ASN1;
            P384 ECDSA_P384 SHA384 Fixed P384_SHA384_FIXED;
            P384 ECDSA_P384 SHA512 ASN1 P384_SHA512_ASN1;
            P384 ECDSA_P384 SHA512 Fixed P384_SHA512_FIXED;
            P521 ECDSA_P521 SHA256 ASN1 P521_SHA256_ASN1;
            P521 ECDSA_P521 SHA256 Fixed P521_SHA256_FIXED;
            P521 ECDSA_P521 SHA384 ASN1 P521_SHA384_ASN1;
            P521 ECDSA_P521 SHA384 Fixed P521_SHA384_FIXED;
            P521 ECDSA_P521 SHA512 ASN1 P521_SHA512_ASN1;
            P521 ECDSA_P521 SHA512 Fixed P521_SHA512_FIXED;
        )
    }

    // `Deref` is not `const`, so the target's accessors are here too.

    /// The curve.
    #[must_use]
    #[inline]
    pub const fn curve(&self) -> EcdsaCurve {
        self.0.curve()
    }

    /// The hash of the message.
    #[must_use]
    #[inline]
    pub const fn digest_algorithm(&self) -> &'static digest::Algorithm {
        self.0.digest_algorithm()
    }

    /// How signatures are encoded.
    #[must_use]
    #[inline]
    pub const fn signature_format(&self) -> EcdsaSignatureFormat {
        self.0.signature_format()
    }

    /// The algorithm that verifies what this one signs.
    #[must_use]
    #[inline]
    pub const fn verification_algorithm(&self) -> &EcdsaVerificationAlgorithm {
        self.0
    }
}

impl Deref for EcdsaSigningAlgorithm {
    type Target = EcdsaVerificationAlgorithm;

    fn deref(&self) -> &Self::Target {
        self.0
    }
}

impl sealed::Sealed for EcdsaSigningAlgorithm {}

macro_rules! ecdsa {
    ($verify:ident, $curve:ident, $digest:ident, $format:ident, $rind:ident, $doc:expr) => {
        #[doc = $doc]
        pub const $verify: EcdsaVerificationAlgorithm =
            verification!($curve, $digest, $format, $rind);
    };
    ($verify:ident, $sign:ident, $curve:ident, $digest:ident, $format:ident, $rind:ident, $doc:expr) => {
        ecdsa!($verify, $curve, $digest, $format, $rind, $doc);

        #[doc = $doc]
        pub const $sign: EcdsaSigningAlgorithm =
            EcdsaSigningAlgorithm(&$verify, &rind::ecdsa::sign::$rind);
    };
}

ecdsa!(
    ECDSA_P256_SHA256_ASN1,
    ECDSA_P256_SHA256_ASN1_SIGNING,
    ECDSA_P256,
    SHA256,
    ASN1,
    P256_SHA256_ASN1,
    "ECDSA on P-256 with SHA-256, ASN.1 DER signatures."
);
ecdsa!(
    ECDSA_P256_SHA256_FIXED,
    ECDSA_P256_SHA256_FIXED_SIGNING,
    ECDSA_P256,
    SHA256,
    Fixed,
    P256_SHA256_FIXED,
    "ECDSA on P-256 with SHA-256, `r || s` signatures."
);
ecdsa!(
    ECDSA_P256_SHA384_ASN1,
    ECDSA_P256,
    SHA384,
    ASN1,
    P256_SHA384_ASN1,
    "ECDSA on P-256 with SHA-384, ASN.1 DER signatures."
);
ecdsa!(
    ECDSA_P256_SHA512_ASN1,
    ECDSA_P256,
    SHA512,
    ASN1,
    P256_SHA512_ASN1,
    "ECDSA on P-256 with SHA-512, ASN.1 DER signatures."
);
ecdsa!(
    ECDSA_P384_SHA256_ASN1,
    ECDSA_P384,
    SHA256,
    ASN1,
    P384_SHA256_ASN1,
    "ECDSA on P-384 with SHA-256, ASN.1 DER signatures."
);
ecdsa!(
    ECDSA_P384_SHA384_ASN1,
    ECDSA_P384_SHA384_ASN1_SIGNING,
    ECDSA_P384,
    SHA384,
    ASN1,
    P384_SHA384_ASN1,
    "ECDSA on P-384 with SHA-384, ASN.1 DER signatures."
);
ecdsa!(
    ECDSA_P384_SHA384_FIXED,
    ECDSA_P384_SHA384_FIXED_SIGNING,
    ECDSA_P384,
    SHA384,
    Fixed,
    P384_SHA384_FIXED,
    "ECDSA on P-384 with SHA-384, `r || s` signatures."
);
ecdsa!(
    ECDSA_P384_SHA512_ASN1,
    ECDSA_P384,
    SHA512,
    ASN1,
    P384_SHA512_ASN1,
    "ECDSA on P-384 with SHA-512, ASN.1 DER signatures."
);
ecdsa!(
    ECDSA_P521_SHA256_ASN1,
    ECDSA_P521_SHA256_ASN1_SIGNING,
    ECDSA_P521,
    SHA256,
    ASN1,
    P521_SHA256_ASN1,
    "ECDSA on P-521 with SHA-256, ASN.1 DER signatures."
);
ecdsa!(
    ECDSA_P521_SHA256_FIXED,
    ECDSA_P521_SHA256_FIXED_SIGNING,
    ECDSA_P521,
    SHA256,
    Fixed,
    P521_SHA256_FIXED,
    "ECDSA on P-521 with SHA-256, `r || s` signatures."
);
ecdsa!(
    ECDSA_P521_SHA384_ASN1,
    ECDSA_P521_SHA384_ASN1_SIGNING,
    ECDSA_P521,
    SHA384,
    ASN1,
    P521_SHA384_ASN1,
    "ECDSA on P-521 with SHA-384, ASN.1 DER signatures."
);
ecdsa!(
    ECDSA_P521_SHA384_FIXED,
    ECDSA_P521_SHA384_FIXED_SIGNING,
    ECDSA_P521,
    SHA384,
    Fixed,
    P521_SHA384_FIXED,
    "ECDSA on P-521 with SHA-384, `r || s` signatures."
);
ecdsa!(
    ECDSA_P521_SHA512_ASN1,
    ECDSA_P521_SHA512_ASN1_SIGNING,
    ECDSA_P521,
    SHA512,
    ASN1,
    P521_SHA512_ASN1,
    "ECDSA on P-521 with SHA-512, ASN.1 DER signatures."
);
ecdsa!(
    ECDSA_P521_SHA512_FIXED,
    ECDSA_P521_SHA512_FIXED_SIGNING,
    ECDSA_P521,
    SHA512,
    Fixed,
    P521_SHA512_FIXED,
    "ECDSA on P-521 with SHA-512, `r || s` signatures."
);

/// An ECDSA private key and its public key, bound to one signing algorithm.
#[derive(Clone)]
pub struct EcdsaKeyPair {
    algorithm: &'static EcdsaSigningAlgorithm,
    key: Arc<rind::ecdsa::KeyPair>,
    public_key: EcdsaPublicKey,
}

impl EcdsaKeyPair {
    fn new(algorithm: &'static EcdsaSigningAlgorithm, key: rind::ecdsa::KeyPair) -> Self {
        let public_key = EcdsaPublicKey {
            point: key.public_key().as_ref().into(),
            spki: key.public_key().to_spki().as_ref().into(),
        };
        Self {
            algorithm,
            key: Arc::new(key),
            public_key,
        }
    }

    /// Generates a key pair for `alg` from the system random source.
    pub fn generate(alg: &'static EcdsaSigningAlgorithm) -> Result<Self, Unspecified> {
        let key = rind::ecdsa::KeyPair::generate(alg.1).map_err(unspecified)?;
        Ok(Self::new(alg, key))
    }

    /// Loads a PKCS#8 `ECPrivateKey` on `alg`'s curve.
    pub fn from_pkcs8(
        alg: &'static EcdsaSigningAlgorithm,
        pkcs8: &[u8],
    ) -> Result<Self, KeyRejected> {
        let key = rind::ecdsa::KeyPair::from_pkcs8(alg.1, pkcs8).map_err(|error| {
            refused::pkcs8(Wanted::Curve(alg.0.spki_curve()), pkcs8).because(error)
        })?;
        Ok(Self::new(alg, key))
    }

    /// Generates a key pair for `alg` and returns it as PKCS#8 v1.
    pub fn generate_pkcs8(
        alg: &'static EcdsaSigningAlgorithm,
        rng: &dyn rand::SecureRandom,
    ) -> Result<pkcs8::Document, Unspecified> {
        let _ = rng;
        Self::generate(alg)?.to_pkcs8v1()
    }

    /// Encodes the key pair as PKCS#8 v1.
    pub fn to_pkcs8v1(&self) -> Result<pkcs8::Document, Unspecified> {
        Ok(pkcs8::Document::new(self.key.to_pkcs8().as_ref()))
    }

    /// Loads a big-endian private scalar, refused unless `public_key`, an
    /// X9.62 point, is its public key.
    pub fn from_private_key_and_public_key(
        alg: &'static EcdsaSigningAlgorithm,
        private_key: &[u8],
        public_key: &[u8],
    ) -> Result<Self, KeyRejected> {
        let load = |scalar: &[u8]| {
            rind::ecdsa::KeyPair::from_scalar_and_public_key(alg.1, scalar, public_key)
        };
        let key = load(private_key).or_else(|error| {
            let Some(scalar) = alg.0.full_width(private_key) else {
                return Err(KeyRejected::invalid_encoding().because(error));
            };
            // rind has refused a scalar of the full width already.
            let padded = if private_key.len() == scalar.len() {
                Err(error)
            } else {
                load(&scalar)
            };
            padded.map_err(|error| {
                match rind::ecdsa::PublicKey::new(alg.0.rind, public_key) {
                    Err(_) if public_key != [0] => KeyRejected::invalid_encoding(),
                    // Sound keys that disagree, or the point at infinity.
                    _ => KeyRejected::inconsistent_components(),
                }
                .because(error)
            })
        })?;
        Ok(Self::new(alg, key))
    }

    /// Loads a private key from PKCS#8 or a SEC1 (RFC 5915) `ECPrivateKey`.
    pub fn from_private_key_der(
        alg: &'static EcdsaSigningAlgorithm,
        private_key: &[u8],
    ) -> Result<Self, KeyRejected> {
        let key = rind::ecdsa::KeyPair::from_pkcs8(alg.1, private_key)
            .or_else(|_| rind::ecdsa::KeyPair::from_sec1(alg.1, private_key))
            .map_err(|error| refused::ec_private(alg.0.spki_curve(), private_key).because(error))?;
        Ok(Self::new(alg, key))
    }

    /// The private key, to serialize.
    #[must_use]
    pub fn private_key(&self) -> EcdsaPrivateKey<'_> {
        EcdsaPrivateKey(self)
    }

    /// The key pair's algorithm.
    #[must_use]
    pub fn algorithm(&self) -> &'static EcdsaSigningAlgorithm {
        self.algorithm
    }

    /// The same key pair, to sign with `alg`, which must be on its curve.
    ///
    /// rind binds a key to its algorithm, so another algorithm loads the key
    /// again.
    pub fn with_algorithm(&self, alg: &'static EcdsaSigningAlgorithm) -> Result<Self, KeyRejected> {
        if alg.curve() != self.algorithm.curve() {
            return Err(KeyRejected::wrong_algorithm());
        }
        let key = match alg == self.algorithm {
            true => Arc::clone(&self.key),
            false => Arc::new(
                rind::ecdsa::KeyPair::from_scalar_and_public_key(
                    alg.1,
                    self.key.to_scalar().as_ref(),
                    &self.public_key.point,
                )
                // The scalar and its public key were already loaded once.
                .or(Err(KeyRejected::unexpected_error()))?,
            ),
        };
        Ok(Self {
            algorithm: alg,
            key,
            public_key: self.public_key.clone(),
        })
    }

    /// Signs `message` with a fresh random nonce.
    pub fn sign(
        &self,
        rng: &dyn rand::SecureRandom,
        message: &[u8],
    ) -> Result<Signature, Unspecified> {
        let _ = rng;
        self.key
            .sign(message)
            .map(|signature| Signature(SignatureBytes::Ecdsa(signature)))
            .map_err(unspecified)
    }

    /// Signs the message `digest` hashes, which must be the algorithm's hash.
    pub fn sign_digest(&self, digest: &Digest) -> Result<Signature, Unspecified> {
        self.key
            .sign_digest(digest.signing())
            .map(|signature| Signature(SignatureBytes::Ecdsa(signature)))
            .map_err(unspecified)
    }
}

impl KeyPair for EcdsaKeyPair {
    type PublicKey = EcdsaPublicKey;

    fn public_key(&self) -> &EcdsaPublicKey {
        &self.public_key
    }
}

impl fmt::Debug for EcdsaKeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "EcdsaKeyPair {{ public_key: {:?} }}", self.public_key)
    }
}

/// An [`EcdsaKeyPair`]'s private key, to serialize.
pub struct EcdsaPrivateKey<'a>(&'a EcdsaKeyPair);

impl fmt::Debug for EcdsaPrivateKey<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "EcdsaPrivateKey({:?})", self.0.algorithm.id)
    }
}

impl AsBigEndian<EcPrivateKeyBin<'static>> for EcdsaPrivateKey<'_> {
    /// The big-endian scalar, the curve's length.
    fn as_be_bytes(&self) -> Result<EcPrivateKeyBin<'static>, Unspecified> {
        Ok(EcPrivateKeyBin::new(
            self.0.key.to_scalar().as_ref().to_vec(),
        ))
    }
}

impl AsDer<EcPrivateKeyRfc5915Der<'static>> for EcdsaPrivateKey<'_> {
    /// A SEC1 (RFC 5915) `ECPrivateKey` naming its curve and holding its
    /// public key.
    fn as_der(&self) -> Result<EcPrivateKeyRfc5915Der<'static>, Unspecified> {
        Ok(EcPrivateKeyRfc5915Der::new(
            self.0.key.to_sec1().as_ref().to_vec(),
        ))
    }
}

/// An ECDSA public key, whose bytes are its uncompressed point.
#[derive(Clone)]
pub struct EcdsaPublicKey {
    point: Box<[u8]>,
    spki: Box<[u8]>,
}

impl Drop for EcdsaPublicKey {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        self.point.zeroize();
        self.spki.zeroize();
    }
}

impl AsRef<[u8]> for EcdsaPublicKey {
    fn as_ref(&self) -> &[u8] {
        &self.point
    }
}

impl fmt::Debug for EcdsaPublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("EcdsaPublicKey(")?;
        fmt::Debug::fmt(&crate::Hex(&self.point), f)?;
        f.write_str(")")
    }
}

impl AsDer<PublicKeyX509Der<'static>> for EcdsaPublicKey {
    fn as_der(&self) -> Result<PublicKeyX509Der<'static>, Unspecified> {
        Ok(PublicKeyX509Der::new(self.spki.to_vec()))
    }
}

impl AsBigEndian<EcPublicKeyCompressedBin<'static>> for EcdsaPublicKey {
    fn as_be_bytes(&self) -> Result<EcPublicKeyCompressedBin<'static>, Unspecified> {
        Ok(EcPublicKeyCompressedBin::new(crate::agreement::compress(
            &self.point,
        )))
    }
}

impl AsBigEndian<EcPublicKeyUncompressedBin<'static>> for EcdsaPublicKey {
    fn as_be_bytes(&self) -> Result<EcPublicKeyUncompressedBin<'static>, Unspecified> {
        Ok(EcPublicKeyUncompressedBin::new(self.point.to_vec()))
    }
}

/// Ed25519 verification.
///
/// It takes a public key as its 32 bytes or as a `SubjectPublicKeyInfo`, as
/// aws-lc-rs does. A key of small order verifies no signature.
#[derive(Debug, Eq, PartialEq)]
pub struct EdDSAParameters;

impl private::Verify for EdDSAParameters {
    fn parse(&self, public_key: &[u8]) -> Result<ParsedKey, KeyRejected> {
        match public_key.len() {
            ED25519_PUBLIC_KEY_LEN => rind::ed25519::PublicKey::new(public_key),
            _ => rind::ed25519::PublicKey::from_spki(public_key),
        }
        .map(ParsedKey::Ed25519)
        .map_err(|error| refused::spki(Wanted::Ed25519, public_key).because(error))
    }

    fn verify_parsed(
        &self,
        key: &ParsedKey,
        msg: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        let ParsedKey::Ed25519(key) = key else {
            return Err(Unspecified);
        };
        key.verify(msg, signature).map_err(unspecified)
    }

    fn verify_parsed_digest(&self, _: &ParsedKey, _: &Digest, _: &[u8]) -> Result<(), Unspecified> {
        Err(Unspecified)
    }
}

verification_algorithm!(EdDSAParameters);

/// Ed25519 verification.
pub const ED25519: EdDSAParameters = EdDSAParameters;

/// The length of an Ed25519 public key, in bytes.
pub const ED25519_PUBLIC_KEY_LEN: usize = 32;

/// An Ed25519 private key and its public key.
#[derive(Clone)]
pub struct Ed25519KeyPair {
    key: Arc<rind::ed25519::KeyPair>,
    public_key: Ed25519PublicKey,
}

impl Ed25519KeyPair {
    fn new(key: rind::ed25519::KeyPair) -> Self {
        let mut public_key = [0; ED25519_PUBLIC_KEY_LEN];
        public_key.copy_from_slice(key.public_key().as_ref());
        Self {
            key: Arc::new(key),
            public_key: Ed25519PublicKey(public_key),
        }
    }

    /// Generates a key pair from the system random source.
    pub fn generate() -> Result<Self, Unspecified> {
        Ok(Self::new(
            rind::ed25519::KeyPair::generate().map_err(unspecified)?,
        ))
    }

    /// Generates a key pair and returns it as PKCS#8 v2, with its public key.
    pub fn generate_pkcs8(rng: &dyn rand::SecureRandom) -> Result<pkcs8::Document, Unspecified> {
        let _ = rng;
        Self::generate()?.to_pkcs8()
    }

    /// Encodes the key pair as PKCS#8 v2, with its public key.
    pub fn to_pkcs8(&self) -> Result<pkcs8::Document, Unspecified> {
        Ok(pkcs8::Document::new(self.key.to_pkcs8().as_ref()))
    }

    /// Generates a key pair and returns it as PKCS#8 v1, without its public
    /// key.
    pub fn generate_pkcs8v1(rng: &dyn rand::SecureRandom) -> Result<pkcs8::Document, Unspecified> {
        let _ = rng;
        Self::generate()?.to_pkcs8v1()
    }

    /// Encodes the private key as PKCS#8 v1, without its public key.
    pub fn to_pkcs8v1(&self) -> Result<pkcs8::Document, Unspecified> {
        Ok(pkcs8::Document::new(self.key.to_pkcs8v1().as_ref()))
    }

    /// Loads a 32-byte seed, refused unless `public_key` is its public key.
    pub fn from_seed_and_public_key(seed: &[u8], public_key: &[u8]) -> Result<Self, KeyRejected> {
        let pair = Self::from_seed_unchecked(seed)?;
        if pair.public_key().as_ref() != public_key {
            return Err(KeyRejected::inconsistent_components());
        }
        Ok(pair)
    }

    /// Loads a 32-byte seed, deriving its public key.
    pub fn from_seed_unchecked(seed: &[u8]) -> Result<Self, KeyRejected> {
        let seed: &[u8; 32] = seed.try_into().map_err(|_| Self::refused_seed(seed))?;
        Ok(Self::new(rind::ed25519::KeyPair::from_seed(seed)))
    }

    /// Why aws-lc-rs refuses `seed`, or a public key that is not its own.
    fn refused_seed(seed: &[u8]) -> KeyRejected {
        match seed.len() {
            0..=32 => KeyRejected::inconsistent_components(),
            _ => KeyRejected::unspecified(),
        }
    }

    /// Loads a PKCS#8 v1 or v2 key, refused if a v2 public key does not
    /// match.
    pub fn from_pkcs8(pkcs8: &[u8]) -> Result<Self, KeyRejected> {
        rind::ed25519::KeyPair::from_pkcs8(pkcs8)
            .map(Self::new)
            .map_err(|error| refused::pkcs8(Wanted::Ed25519, pkcs8).because(error))
    }

    /// Loads a PKCS#8 v1 or v2 key, as [`Self::from_pkcs8`] does.
    pub fn from_pkcs8_maybe_unchecked(pkcs8: &[u8]) -> Result<Self, KeyRejected> {
        Self::from_pkcs8(pkcs8)
    }

    /// Signs `msg`.
    #[must_use]
    pub fn sign(&self, msg: &[u8]) -> Signature {
        Signature(SignatureBytes::Ed25519(self.key.sign(msg)))
    }

    /// Signs `msg`, which never fails.
    pub fn try_sign(&self, msg: &[u8]) -> Result<Signature, Unspecified> {
        Ok(self.sign(msg))
    }

    /// The private key's seed.
    pub fn seed(&self) -> Result<Ed25519Seed<'static>, Unspecified> {
        let mut seed = Wiped::new([0; 32]);
        seed.copy_from_slice(self.key.to_seed().as_ref());
        Ok(Ed25519Seed {
            bytes: seed,
            phantom: PhantomData,
        })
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
        write!(f, "Ed25519KeyPair {{ public_key: {:?} }}", self.public_key)
    }
}

impl AsDer<Pkcs8V1Der<'static>> for Ed25519KeyPair {
    fn as_der(&self) -> Result<Pkcs8V1Der<'static>, Unspecified> {
        Ok(Pkcs8V1Der::new(self.key.to_pkcs8v1().as_ref().to_vec()))
    }
}

impl AsDer<Pkcs8V2Der<'static>> for Ed25519KeyPair {
    fn as_der(&self) -> Result<Pkcs8V2Der<'static>, Unspecified> {
        Ok(Pkcs8V2Der::new(self.key.to_pkcs8().as_ref().to_vec()))
    }
}

/// An Ed25519 private key's seed; wiped on drop.
#[derive(Clone)]
pub struct Ed25519Seed<'a> {
    bytes: Wiped<[u8; 32]>,
    phantom: PhantomData<&'a [u8]>,
}

impl AsBigEndian<Curve25519SeedBin<'static>> for Ed25519Seed<'_> {
    fn as_be_bytes(&self) -> Result<Curve25519SeedBin<'static>, Unspecified> {
        Ok(Curve25519SeedBin::new(self.bytes.to_vec()))
    }
}

impl fmt::Debug for Ed25519Seed<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Ed25519Seed()")
    }
}

/// An Ed25519 public key's 32 bytes.
#[derive(Clone)]
pub struct Ed25519PublicKey([u8; ED25519_PUBLIC_KEY_LEN]);

impl Drop for Ed25519PublicKey {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        self.0.zeroize();
    }
}

impl AsRef<[u8]> for Ed25519PublicKey {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl fmt::Debug for Ed25519PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("PublicKey(")?;
        fmt::Debug::fmt(&crate::Hex(&self.0), f)?;
        f.write_str(")")
    }
}

impl AsDer<PublicKeyX509Der<'static>> for Ed25519PublicKey {
    fn as_der(&self) -> Result<PublicKeyX509Der<'static>, Unspecified> {
        // RFC 8410's `SubjectPublicKeyInfo` prefix for an Ed25519 key.
        const PREFIX: [u8; 12] = [
            0x30, 0x2a, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x03, 0x21, 0x00,
        ];
        let mut der = PREFIX.to_vec();
        der.extend_from_slice(&self.0);
        Ok(PublicKeyX509Der::new(der))
    }
}

/// ML-DSA-44 verification.
pub const ML_DSA_44: PqdsaVerificationAlgorithm = PqdsaVerificationAlgorithm {
    id: &crate::pqdsa::AlgorithmID::ML_DSA_44,
};

/// ML-DSA-65 verification.
pub const ML_DSA_65: PqdsaVerificationAlgorithm = PqdsaVerificationAlgorithm {
    id: &crate::pqdsa::AlgorithmID::ML_DSA_65,
};

/// ML-DSA-87 verification.
pub const ML_DSA_87: PqdsaVerificationAlgorithm = PqdsaVerificationAlgorithm {
    id: &crate::pqdsa::AlgorithmID::ML_DSA_87,
};

/// ML-DSA-44 signing.
pub const ML_DSA_44_SIGNING: PqdsaSigningAlgorithm = PqdsaSigningAlgorithm(&ML_DSA_44);

/// ML-DSA-65 signing.
pub const ML_DSA_65_SIGNING: PqdsaSigningAlgorithm = PqdsaSigningAlgorithm(&ML_DSA_65);

/// ML-DSA-87 signing.
pub const ML_DSA_87_SIGNING: PqdsaSigningAlgorithm = PqdsaSigningAlgorithm(&ML_DSA_87);
