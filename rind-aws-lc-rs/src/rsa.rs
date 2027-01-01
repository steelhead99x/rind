//! RSA signatures and RSA-OAEP encryption.
//!
//! PKCS#1 v1.5 encryption (`Pkcs1PublicEncryptingKey`,
//! `Pkcs1PrivateDecryptingKey`) is not offered, since it invites
//! padding-oracle attacks and rind refuses it, nor is `KeyPair::sign_digest`,
//! since rind signs only digests it computed.

use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::convert::Infallible;
use core::fmt;

pub(crate) use engine::PublicEngine;
use signing::RsaEncoding;

mod engine;
pub(crate) mod pss;
#[cfg(test)]
mod test;

use engine::is_spki;

use crate::digest::{self, AlgorithmId, Digest};
use crate::encoding::{AsDer, Pkcs8V1Der, PublicKeyX509Der};
use crate::error::{KeyRejected, Unspecified, unspecified};
#[cfg(feature = "ring-io")]
use crate::io;
use crate::refused::{self, Wanted};
use crate::signature::{self, ParsedKey, ParsedPublicKey, private};
use crate::wipe::Wiped;
use crate::{once::OnceBox, rand, sealed};

/// An RSA key size.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeySize {
    /// A 2048-bit modulus.
    Rsa2048,
    /// A 3072-bit modulus.
    Rsa3072,
    /// A 4096-bit modulus.
    Rsa4096,
    /// An 8192-bit modulus.
    Rsa8192,
}

impl KeySize {
    /// The modulus's length in bytes.
    #[must_use]
    pub fn len(self) -> usize {
        match self {
            Self::Rsa2048 => 256,
            Self::Rsa3072 => 384,
            Self::Rsa4096 => 512,
            Self::Rsa8192 => 1024,
        }
    }

    fn rind(self) -> rind::rsa::KeySize {
        match self {
            Self::Rsa2048 => rind::rsa::KeySize::Rsa2048,
            Self::Rsa3072 => rind::rsa::KeySize::Rsa3072,
            Self::Rsa4096 => rind::rsa::KeySize::Rsa4096,
            Self::Rsa8192 => rind::rsa::KeySize::Rsa8192,
        }
    }
}

/// Refuses a modulus outside 2048 to 8192 bits, as aws-lc-rs does.
fn check_bits(bits: usize) -> Result<(), KeyRejected> {
    refused::rsa_size(2048, bits).map_or(Ok(()), Err)
}

/// An RSA private key and its public key, for signing.
#[derive(Clone)]
pub struct KeyPair {
    key: Arc<rind::rsa::KeyPair>,
    public: PublicKey,
}

impl sealed::Sealed for KeyPair {}

impl KeyPair {
    fn new(key: rind::rsa::KeyPair) -> Result<Self, KeyRejected> {
        let public_key = key.public_key();
        check_bits(public_key.modulus_bits())?;
        let public = PublicKey::from_rind(public_key);
        Ok(Self {
            key: Arc::new(key),
            public,
        })
    }

    /// Generates a key pair of `size` from the system random source.
    pub fn generate(size: KeySize) -> Result<Self, Unspecified> {
        let key = rind::rsa::KeyPair::generate(size.rind()).map_err(unspecified)?;
        Ok(Self::new(key)?)
    }

    /// Loads a PKCS#8 v1 RSA private key.
    pub fn from_pkcs8(pkcs8: &[u8]) -> Result<Self, KeyRejected> {
        rind::rsa::KeyPair::from_pkcs8(pkcs8)
            .map_err(|error| refused::pkcs8(Wanted::Rsa(2048), pkcs8).because(error))
            .and_then(Self::new)
    }

    /// Loads a PKCS#1 `RSAPrivateKey`.
    pub fn from_der(input: &[u8]) -> Result<Self, KeyRejected> {
        rind::rsa::KeyPair::from_pkcs1(input)
            .map_err(|error| refused::pkcs1_private(input).because(error))
            .and_then(Self::new)
    }

    /// Loads a private key from its big-endian integers, refusing one whose
    /// integers disagree.
    pub fn from_components<Public, Private>(
        components: &KeyPairComponents<Public, Private>,
    ) -> Result<Self, KeyRejected>
    where
        Public: AsRef<[u8]>,
        Private: AsRef<[u8]>,
    {
        let public_key = &components.public_key;
        let components = ::rind::rsa::KeyPairComponents {
            public_key: ::rind::rsa::PublicKeyComponents {
                n: public_key.n.as_ref(),
                e: public_key.e.as_ref(),
            },
            d: components.d.as_ref(),
            p: components.p.as_ref(),
            q: components.q.as_ref(),
            dp: components.dP.as_ref(),
            dq: components.dQ.as_ref(),
            qi: components.qInv.as_ref(),
        };
        let key = ::rind::rsa::KeyPair::from_components(&components).map_err(|error| {
            let ::rind::rsa::PublicKeyComponents { n, e } = components.public_key;
            refused::rsa_components(n, e).because(error)
        })?;
        Self::new(key)
    }

    /// Signs `msg` with `padding_alg` into `signature`, which must be
    /// [`Self::public_modulus_len`] bytes.
    ///
    /// rind draws a PSS salt from the system random source itself, which
    /// `rng`, the only [`rand::SecureRandom`], also is.
    pub fn sign(
        &self,
        padding_alg: &dyn RsaEncoding,
        rng: &dyn rand::SecureRandom,
        msg: &[u8],
        signature: &mut [u8],
    ) -> Result<(), Unspecified> {
        let _ = rng;
        if signature.len() != self.public_modulus_len() {
            return Err(Unspecified);
        }
        let signed = padding_alg.encoding().sign(&self.key, msg)?;
        signature
            .get_mut(..signed.as_ref().len())
            .ok_or(Unspecified)?
            .copy_from_slice(signed.as_ref());
        Ok(())
    }

    /// The modulus's length in bytes, which every signature has.
    #[must_use]
    pub fn public_modulus_len(&self) -> usize {
        self.public.n.len()
    }
}

impl signature::KeyPair for KeyPair {
    type PublicKey = PublicKey;

    fn public_key(&self) -> &PublicKey {
        &self.public
    }
}

impl fmt::Debug for KeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "RsaKeyPair {{ public_key: {:?} }}", self.public)
    }
}

impl AsDer<Pkcs8V1Der<'static>> for KeyPair {
    fn as_der(&self) -> Result<Pkcs8V1Der<'static>, Unspecified> {
        Ok(Pkcs8V1Der::new(self.key.to_pkcs8().as_ref().to_vec()))
    }
}

/// An RSA private key as its big-endian integers.
#[expect(non_snake_case, reason = "named as aws-lc-rs names the CRT components")]
#[derive(Clone, Copy)]
pub struct KeyPairComponents<Public, Private = Public> {
    /// The modulus and public exponent.
    pub public_key: PublicKeyComponents<Public>,
    /// The private exponent.
    pub d: Private,
    /// The first prime factor of the modulus.
    pub p: Private,
    /// The second prime factor of the modulus.
    pub q: Private,
    /// `d` mod `p - 1`.
    pub dP: Private,
    /// `d` mod `q - 1`.
    pub dQ: Private,
    /// The inverse of `q` mod `p`.
    pub qInv: Private,
}

impl<Public, Private> fmt::Debug for KeyPairComponents<Public, Private>
where
    PublicKeyComponents<Public>: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // As aws-lc-rs, leaving out the private integers.
        f.debug_struct("KeyPairComponents")
            .field("public_key", &self.public_key)
            .finish()
    }
}

/// The `rsaEncryption` `SubjectPublicKeyInfo` holding a PKCS#1 `RSAPublicKey`.
fn spki(pkcs1: &[u8]) -> Result<PublicKeyX509Der<'static>, Unspecified> {
    let key = PublicEngine::from_der(pkcs1).map_err(unspecified)?;
    Ok(PublicKeyX509Der::new(key.to_spki()))
}

/// The key in `input`, a PKCS#1 `RSAPublicKey` or a `SubjectPublicKeyInfo`,
/// without the restrictions of one for PSS alone.
fn load_unrestricted(input: &[u8]) -> Result<PublicEngine, KeyRejected> {
    match pss::PssOnly::from_spki(input, 1024) {
        Some(key) => key.map(pss::PssOnly::into_key),
        None => PublicEngine::from_der(input),
    }
}

/// An RSA public key, whose bytes are its PKCS#1 `RSAPublicKey` DER.
#[derive(Clone)]
pub struct PublicKey {
    der: Box<[u8]>,
    n: Box<[u8]>,
    e: Box<[u8]>,
}

impl Drop for PublicKey {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        self.der.zeroize();
        self.n.zeroize();
        self.e.zeroize();
    }
}

impl PublicKey {
    /// Wraps a public key that rind has already parsed.
    fn from_rind(key: &rind::rsa::PublicKey) -> Self {
        Self {
            der: key.as_ref().into(),
            n: key.modulus().into(),
            e: key.exponent().into(),
        }
    }

    /// Parses a PKCS#1 `RSAPublicKey` or a `SubjectPublicKeyInfo`.
    ///
    /// This type holds only the modulus and exponent, so an `id-RSASSA-PSS`
    /// key (RFC 4055) loses its restriction to PSS and its parameters. To
    /// verify within them, pass its `SubjectPublicKeyInfo` to
    /// [`UnparsedPublicKey::new`](crate::signature::UnparsedPublicKey::new) or
    /// [`ParsedPublicKey::new`](crate::signature::ParsedPublicKey::new).
    pub fn from_der(input: &[u8]) -> Result<Self, KeyRejected> {
        load_unrestricted(input).map(|key| Self::from_rind(&key.rind))
    }

    /// The modulus.
    #[cfg(feature = "ring-io")]
    #[must_use]
    pub fn modulus(&self) -> io::Positive<'_> {
        io::Positive::new(&self.n)
    }

    /// The public exponent.
    #[cfg(feature = "ring-io")]
    #[must_use]
    pub fn exponent(&self) -> io::Positive<'_> {
        io::Positive::new(&self.e)
    }

    /// The modulus's length in bytes.
    #[cfg(feature = "ring-io")]
    #[must_use]
    pub fn modulus_len(&self) -> usize {
        self.n.len()
    }
}

impl AsRef<[u8]> for PublicKey {
    fn as_ref(&self) -> &[u8] {
        &self.der
    }
}

impl fmt::Debug for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("RsaPublicKey(")?;
        fmt::Debug::fmt(&crate::Hex(&self.der), f)?;
        f.write_str(")")
    }
}

impl AsDer<PublicKeyX509Der<'static>> for PublicKey {
    fn as_der(&self) -> Result<PublicKeyX509Der<'static>, Unspecified> {
        spki(&self.der)
    }
}

/// An RSA public key as its big-endian modulus and exponent, without leading
/// zero bytes.
#[derive(Clone)]
pub struct PublicKeyComponents<B> {
    /// The modulus.
    pub n: B,
    /// The public exponent.
    pub e: B,
}

impl<B: fmt::Debug> fmt::Debug for PublicKeyComponents<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RsaPublicKeyComponents")
            .field("n", &self.n)
            .field("e", &self.e)
            .finish()
    }
}

impl<B: Copy> Copy for PublicKeyComponents<B> {}

impl<B: AsRef<[u8]>> PublicKeyComponents<B> {
    /// The modulus and exponent, refusing a leading zero byte, as aws-lc-rs does.
    fn checked(&self) -> Result<(&[u8], &[u8]), Unspecified> {
        let (n, e) = (self.n.as_ref(), self.e.as_ref());
        if n.first().is_none_or(|top| *top == 0) || e.first().is_none_or(|top| *top == 0) {
            return Err(Unspecified);
        }
        Ok((n, e))
    }

    fn parse(&self) -> Result<PublicEngine, Unspecified> {
        let (n, e) = self.checked()?;
        PublicEngine::from_components(n, e)
    }

    /// Verifies `signature` over `message` with this key and `params`.
    pub fn verify(
        &self,
        params: &RsaParameters,
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        let key = self.parse()?;
        params.verify_with(&key, message, signature)
    }

    /// Parses the key once, for `params`, to verify many signatures.
    pub fn to_parsed_public_key(
        &self,
        params: &'static RsaParameters,
    ) -> Result<ParsedPublicKey, KeyRejected> {
        self.checked().or(Err(KeyRejected::invalid_encoding()))?;
        // aws-lc-rs keeps a key outside the range and fails at verify, as
        // this does.
        let key = self
            .parse()
            .or(Err(KeyRejected::inconsistent_components()))?;
        let spki = key.to_spki();
        Ok(ParsedPublicKey::from_parts(
            params,
            ParsedKey::Rsa(key),
            &spki,
        ))
    }
}

#[cfg(feature = "ring-io")]
impl From<&PublicKey> for PublicKeyComponents<Vec<u8>> {
    fn from(public_key: &PublicKey) -> Self {
        Self {
            n: public_key.n.to_vec(),
            e: public_key.e.to_vec(),
        }
    }
}

// aws-lc-rs implements `TryInto` rather than `TryFrom`, so
// `PublicEncryptingKey::try_from(components)` does not build there either.
impl<B: AsRef<[u8]>> TryInto<PublicEncryptingKey> for PublicKeyComponents<B> {
    type Error = Unspecified;

    fn try_into(self) -> Result<PublicEncryptingKey, Unspecified> {
        let (n, e) = self.checked()?;
        let components = ::rind::rsa::PublicKeyComponents { n, e };
        let key =
            ::rind::rsa::EncryptingKey::from_components(&::rind::rsa::OAEP_SHA256, &components)
                .map_err(unspecified)?;
        Ok(PublicEncryptingKey::new(&key)?)
    }
}

impl<B: AsRef<[u8]>> AsDer<PublicKeyX509Der<'static>> for PublicKeyComponents<B> {
    fn as_der(&self) -> Result<PublicKeyX509Der<'static>, Unspecified> {
        let key = self.parse()?;
        Ok(PublicKeyX509Der::new(key.to_spki()))
    }
}

/// An RSA-PSS salt length.
#[non_exhaustive]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum RsaPssSaltLength {
    /// As long as the hash's output.
    #[default]
    Digest,
    /// The longest the modulus allows.
    Max,
    /// This many bytes.
    Custom(u16),
}

impl RsaPssSaltLength {
    /// rind's salt length, or `None` for the hash's length, which rind's
    /// `RSA_PSS_*` algorithms use.
    const fn rind(self) -> Option<::rind::rsa::PssSaltLength> {
        match self {
            Self::Digest => None,
            Self::Max => Some(::rind::rsa::PssSaltLength::Max),
            Self::Custom(len) => Some(::rind::rsa::PssSaltLength::Custom(len)),
        }
    }

    /// Ends an algorithm's `Debug` with a salt length that is not the hash's.
    fn fmt_unless_default(self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Digest => Ok(()),
            _ => write!(f, ", RSA-PSS salt length: {self:?}"),
        }
    }
}

/// An RSA signature padding.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
#[non_exhaustive]
pub enum RsaSignaturePadding {
    /// PKCS#1 v1.5.
    PKCS1,
    /// PSS, whose MGF1 uses the message's hash.
    PSS,
}

/// The largest modulus any [`RsaParameters`] accepts, in bits.
const MAX_MODULUS_BITS: u32 = 8192;

/// An RSA verification algorithm: a padding, a hash, a PSS salt length, and
/// the moduli it accepts, up to 8192 bits.
///
/// Two are equal when all of those are.
// Neither `Clone` nor `Copy`, as aws-lc-rs's is not: either would change what
// a caller's `.clone()` on a reference returns.
#[derive(Eq, PartialEq)]
pub struct RsaParameters {
    digest: &'static digest::Algorithm,
    padding: RsaSignaturePadding,
    pss_salt_length: RsaPssSaltLength,
    min_modulus_bits: u32,
}

impl RsaParameters {
    const fn new(
        padding: RsaSignaturePadding,
        digest: &'static digest::Algorithm,
        min_modulus_bits: u32,
    ) -> Self {
        Self {
            digest,
            padding,
            pss_salt_length: RsaPssSaltLength::Digest,
            min_modulus_bits,
        }
    }

    /// The parameters for `padding`, `digest`, and moduli of `min_key_size`
    /// to 8192 bits, with a PSS salt as long as the digest.
    ///
    /// `None` for a digest rind does not verify RSA with: any but SHA-256,
    /// SHA-384, and SHA-512. SHA-1 has only the constants for legacy use.
    #[must_use]
    #[inline]
    pub const fn get(
        padding: RsaSignaturePadding,
        digest: &digest::Algorithm,
        min_key_size: KeySize,
    ) -> Option<&'static Self> {
        macro_rules! lookup {
            ($($padding:ident, $size:ident, $bits:literal;)+) => {
                match (padding, min_key_size, digest.id) {
                    $(
                        (RsaSignaturePadding::$padding, KeySize::$size, AlgorithmId::SHA256) => {
                            Some(const { &Self::new(RsaSignaturePadding::$padding, &digest::SHA256, $bits) })
                        }
                        (RsaSignaturePadding::$padding, KeySize::$size, AlgorithmId::SHA384) => {
                            Some(const { &Self::new(RsaSignaturePadding::$padding, &digest::SHA384, $bits) })
                        }
                        (RsaSignaturePadding::$padding, KeySize::$size, AlgorithmId::SHA512) => {
                            Some(const { &Self::new(RsaSignaturePadding::$padding, &digest::SHA512, $bits) })
                        }
                    )+
                    _ => None,
                }
            };
        }
        lookup!(
            PKCS1, Rsa2048, 2048;
            PKCS1, Rsa3072, 3072;
            PKCS1, Rsa4096, 4096;
            PKCS1, Rsa8192, 8192;
            PSS, Rsa2048, 2048;
            PSS, Rsa3072, 3072;
            PSS, Rsa4096, 4096;
            PSS, Rsa8192, 8192;
        )
    }

    /// The hash of the message.
    #[must_use]
    #[inline]
    pub const fn digest_algorithm(&self) -> &'static digest::Algorithm {
        self.digest
    }

    /// The padding.
    #[must_use]
    #[inline]
    pub const fn padding(&self) -> RsaSignaturePadding {
        self.padding
    }

    /// The PSS salt length, which PKCS#1 v1.5 ignores.
    #[must_use]
    #[inline]
    pub const fn pss_salt_length(&self) -> RsaPssSaltLength {
        self.pss_salt_length
    }

    /// Sets the PSS salt length; PKCS#1 v1.5 has none.
    #[must_use]
    pub const fn with_pss_salt_length(mut self, saltlen: RsaPssSaltLength) -> Self {
        self.pss_salt_length = saltlen;
        self
    }

    /// As [`Self::with_pss_salt_length`], from a reference, such as
    /// [`Self::get`] returns.
    #[must_use]
    pub const fn copy_with_pss_salt_length(&self, saltlen: RsaPssSaltLength) -> Self {
        Self {
            pss_salt_length: saltlen,
            ..*self
        }
    }

    /// The bit length of the modulus of a PKCS#1 `RSAPublicKey`.
    pub fn public_modulus_len(public_key: &[u8]) -> Result<u32, Unspecified> {
        // This API accepts PKCS#1 alone, as aws-lc-rs does.
        PublicEngine::from_pkcs1(public_key)
            .map_err(unspecified)?
            .bits()
    }

    /// The smallest modulus accepted, in bits.
    #[must_use]
    pub const fn min_modulus_len(&self) -> u32 {
        self.min_modulus_bits
    }

    /// The largest modulus accepted, in bits.
    #[must_use]
    pub const fn max_modulus_len(&self) -> u32 {
        MAX_MODULUS_BITS
    }

    /// Verifies with `key` and these parameters.
    fn verify_with(
        &self,
        key: &PublicEngine,
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        // rind has no algorithm for each floor, so check it here.
        if !(self.min_modulus_bits..=MAX_MODULUS_BITS).contains(&key.bits()?) {
            return Err(Unspecified);
        }
        key.verify(self, message, signature)
    }
}

impl fmt::Debug for RsaParameters {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{{ RSA_{:?}_{}_{MAX_MODULUS_BITS}_{:?}",
            self.padding, self.min_modulus_bits, self.digest
        )?;
        if self.min_modulus_bits < 2048 || self.digest.id == AlgorithmId::SHA1 {
            f.write_str("_FOR_LEGACY_USE_ONLY")?;
        }
        self.pss_salt_length.fmt_unless_default(f)?;
        f.write_str(" }")
    }
}

impl private::Verify for RsaParameters {
    fn parse(&self, public_key: &[u8]) -> Result<ParsedKey, KeyRejected> {
        match pss::PssOnly::from_spki(public_key, 1024) {
            Some(key) => key.map(ParsedKey::RsaPss),
            None => PublicEngine::from_der(public_key).map(ParsedKey::Rsa),
        }
    }

    fn verify_parsed(
        &self,
        key: &ParsedKey,
        msg: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        let key = match key {
            ParsedKey::Rsa(key) => key,
            ParsedKey::RsaPss(key) => key.for_verifying(self)?,
            _ => return Err(Unspecified),
        };
        self.verify_with(key, msg, signature)
    }

    /// rind verifies RSA only over a message it hashes itself.
    fn verify_parsed_digest(&self, _: &ParsedKey, _: &Digest, _: &[u8]) -> Result<(), Unspecified> {
        Err(Unspecified)
    }
}

signature::verification_algorithm!(RsaParameters);

pub(crate) mod verification {
    use super::{RsaParameters, RsaSignaturePadding};
    use crate::digest;

    macro_rules! rsa_params {
        ($name:ident, $padding:ident, $digest:ident, $min_bits:literal, $doc:expr) => {
            #[doc = $doc]
            pub const $name: RsaParameters =
                RsaParameters::new(RsaSignaturePadding::$padding, &digest::$digest, $min_bits);
        };
    }

    rsa_params!(
        RSA_PKCS1_1024_8192_SHA1_FOR_LEGACY_USE_ONLY,
        PKCS1,
        SHA1_FOR_LEGACY_USE_ONLY,
        1024,
        "PKCS#1 v1.5 with SHA-1 and a modulus of 1024 to 8192 bits, for legacy protocols only."
    );
    rsa_params!(
        RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY,
        PKCS1,
        SHA256,
        1024,
        "PKCS#1 v1.5 with SHA-256 and a modulus of 1024 to 8192 bits, for legacy protocols only."
    );
    rsa_params!(
        RSA_PKCS1_1024_8192_SHA512_FOR_LEGACY_USE_ONLY,
        PKCS1,
        SHA512,
        1024,
        "PKCS#1 v1.5 with SHA-512 and a modulus of 1024 to 8192 bits, for legacy protocols only."
    );
    rsa_params!(
        RSA_PKCS1_2048_8192_SHA1_FOR_LEGACY_USE_ONLY,
        PKCS1,
        SHA1_FOR_LEGACY_USE_ONLY,
        2048,
        "PKCS#1 v1.5 with SHA-1 and a modulus of 2048 to 8192 bits, for legacy protocols only."
    );
    rsa_params!(
        RSA_PKCS1_2048_8192_SHA256,
        PKCS1,
        SHA256,
        2048,
        "PKCS#1 v1.5 with SHA-256 and a modulus of 2048 to 8192 bits."
    );
    rsa_params!(
        RSA_PKCS1_2048_8192_SHA384,
        PKCS1,
        SHA384,
        2048,
        "PKCS#1 v1.5 with SHA-384 and a modulus of 2048 to 8192 bits."
    );
    rsa_params!(
        RSA_PKCS1_2048_8192_SHA512,
        PKCS1,
        SHA512,
        2048,
        "PKCS#1 v1.5 with SHA-512 and a modulus of 2048 to 8192 bits."
    );
    rsa_params!(
        RSA_PKCS1_3072_8192_SHA384,
        PKCS1,
        SHA384,
        3072,
        "PKCS#1 v1.5 with SHA-384 and a modulus of 3072 to 8192 bits."
    );
    rsa_params!(
        RSA_PSS_2048_8192_SHA256,
        PSS,
        SHA256,
        2048,
        "PSS with SHA-256, MGF1, and a modulus of 2048 to 8192 bits."
    );
    rsa_params!(
        RSA_PSS_2048_8192_SHA384,
        PSS,
        SHA384,
        2048,
        "PSS with SHA-384, MGF1, and a modulus of 2048 to 8192 bits."
    );
    rsa_params!(
        RSA_PSS_2048_8192_SHA512,
        PSS,
        SHA512,
        2048,
        "PSS with SHA-512, MGF1, and a modulus of 2048 to 8192 bits."
    );
}

pub(crate) mod signing {
    use core::fmt;

    use super::{RsaPssSaltLength, RsaSignaturePadding};
    use crate::digest::{self, AlgorithmId};
    use crate::error::{Unspecified, unspecified};
    use crate::sealed;

    /// An RSA signature encoding: a padding, a hash, and a PSS salt length.
    ///
    /// Two are equal when all of those are.
    // Neither `Clone` nor `Copy`, as [`super::RsaParameters`] is not.
    #[derive(Eq, PartialEq)]
    pub struct RsaSignatureEncoding {
        digest: &'static digest::Algorithm,
        padding: RsaSignaturePadding,
        pss_salt_length: RsaPssSaltLength,
    }

    impl RsaSignatureEncoding {
        const fn new(padding: RsaSignaturePadding, digest: &'static digest::Algorithm) -> Self {
            Self {
                digest,
                padding,
                pss_salt_length: RsaPssSaltLength::Digest,
            }
        }

        /// The encoding for `padding` and `digest`, with a PSS salt as long
        /// as the digest.
        ///
        /// `None` for a digest rind does not sign RSA with: any but SHA-256,
        /// SHA-384, and SHA-512.
        #[must_use]
        #[inline]
        pub const fn get(
            padding: RsaSignaturePadding,
            digest: &digest::Algorithm,
        ) -> Option<&'static Self> {
            use RsaSignaturePadding::{PKCS1, PSS};
            match (padding, digest.id) {
                (PKCS1, AlgorithmId::SHA256) => Some(const { &RSA_PKCS1_SHA256 }),
                (PKCS1, AlgorithmId::SHA384) => Some(const { &RSA_PKCS1_SHA384 }),
                (PKCS1, AlgorithmId::SHA512) => Some(const { &RSA_PKCS1_SHA512 }),
                (PSS, AlgorithmId::SHA256) => Some(const { &RSA_PSS_SHA256 }),
                (PSS, AlgorithmId::SHA384) => Some(const { &RSA_PSS_SHA384 }),
                (PSS, AlgorithmId::SHA512) => Some(const { &RSA_PSS_SHA512 }),
                _ => None,
            }
        }

        /// The hash of the message.
        #[must_use]
        #[inline]
        pub const fn digest_algorithm(&self) -> &'static digest::Algorithm {
            self.digest
        }

        /// The padding.
        #[must_use]
        #[inline]
        pub const fn padding(&self) -> RsaSignaturePadding {
            self.padding
        }

        /// The PSS salt length, which PKCS#1 v1.5 ignores.
        #[must_use]
        #[inline]
        pub const fn pss_salt_length(&self) -> RsaPssSaltLength {
            self.pss_salt_length
        }

        /// Sets the PSS salt length; PKCS#1 v1.5 has none.
        #[must_use]
        pub const fn with_pss_salt_length(mut self, saltlen: RsaPssSaltLength) -> Self {
            self.pss_salt_length = saltlen;
            self
        }

        /// As [`Self::with_pss_salt_length`], from a reference, such as
        /// [`Self::get`] returns.
        #[must_use]
        pub const fn copy_with_pss_salt_length(&self, saltlen: RsaPssSaltLength) -> Self {
            Self {
                pss_salt_length: saltlen,
                ..*self
            }
        }

        /// Signs `msg` with `key`.
        pub(super) fn sign(
            &self,
            key: &rind::rsa::KeyPair,
            msg: &[u8],
        ) -> Result<rind::rsa::Signature, Unspecified> {
            use RsaSignaturePadding::{PKCS1, PSS};
            use rind::rsa::{SigningAlgorithm as Alg, sign};
            let with_salt;
            let algorithm = match (self.padding, self.digest.id, self.pss_salt_length.rind()) {
                (PKCS1, AlgorithmId::SHA256, _) => &sign::PKCS1_SHA256,
                (PKCS1, AlgorithmId::SHA384, _) => &sign::PKCS1_SHA384,
                (PKCS1, AlgorithmId::SHA512, _) => &sign::PKCS1_SHA512,
                (PSS, AlgorithmId::SHA256, None) => &sign::PSS_SHA256,
                (PSS, AlgorithmId::SHA384, None) => &sign::PSS_SHA384,
                (PSS, AlgorithmId::SHA512, None) => &sign::PSS_SHA512,
                (PSS, id, Some(salt)) => {
                    with_salt = match id {
                        AlgorithmId::SHA256 => Alg::pss_sha256(salt),
                        AlgorithmId::SHA384 => Alg::pss_sha384(salt),
                        AlgorithmId::SHA512 => Alg::pss_sha512(salt),
                        _ => return Err(Unspecified),
                    };
                    &with_salt
                }
                // No constant or lookup gives any other hash.
                _ => return Err(Unspecified),
            };
            key.sign(algorithm, msg).map_err(unspecified)
        }
    }

    impl sealed::Sealed for RsaSignatureEncoding {}

    /// An RSA signature encoding, for [`super::KeyPair::sign`].
    pub trait RsaEncoding: 'static + Sync + sealed::Sealed + fmt::Debug {
        /// The encoding.
        fn encoding(&self) -> &RsaSignatureEncoding;
    }

    impl RsaEncoding for RsaSignatureEncoding {
        fn encoding(&self) -> &RsaSignatureEncoding {
            self
        }
    }

    impl fmt::Debug for RsaSignatureEncoding {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "{{ RSA_{:?}_{:?}", self.padding, self.digest)?;
            self.pss_salt_length.fmt_unless_default(f)?;
            f.write_str(" }")
        }
    }

    macro_rules! encoding {
        ($name:ident, $padding:ident, $digest:ident, $doc:expr) => {
            #[doc = $doc]
            pub const $name: RsaSignatureEncoding =
                RsaSignatureEncoding::new(RsaSignaturePadding::$padding, &digest::$digest);
        };
    }

    encoding!(
        RSA_PKCS1_SHA256,
        PKCS1,
        SHA256,
        "PKCS#1 v1.5 signatures with SHA-256."
    );
    encoding!(
        RSA_PKCS1_SHA384,
        PKCS1,
        SHA384,
        "PKCS#1 v1.5 signatures with SHA-384."
    );
    encoding!(
        RSA_PKCS1_SHA512,
        PKCS1,
        SHA512,
        "PKCS#1 v1.5 signatures with SHA-512."
    );
    encoding!(
        RSA_PSS_SHA256,
        PSS,
        SHA256,
        "PSS signatures with SHA-256, MGF1, and a random salt."
    );
    encoding!(
        RSA_PSS_SHA384,
        PSS,
        SHA384,
        "PSS signatures with SHA-384, MGF1, and a random salt."
    );
    encoding!(
        RSA_PSS_SHA512,
        PSS,
        SHA512,
        "PSS signatures with SHA-512, MGF1, and a random salt."
    );
}

/// An RSA encryption algorithm's identifier.
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum EncryptionAlgorithmId {
    /// RSA-OAEP with SHA-1 and MGF1 with SHA-1.
    OaepSha1Mgf1sha1,
    /// RSA-OAEP with SHA-256 and MGF1 with SHA-256.
    OaepSha256Mgf1sha256,
    /// RSA-OAEP with SHA-384 and MGF1 with SHA-384.
    OaepSha384Mgf1sha384,
    /// RSA-OAEP with SHA-512 and MGF1 with SHA-512.
    OaepSha512Mgf1sha512,
}

/// An RSA-OAEP algorithm: a hash, which MGF1 also uses.
pub struct OaepAlgorithm {
    id: EncryptionAlgorithmId,
    hash: &'static digest::Algorithm,
}

impl OaepAlgorithm {
    /// The algorithm's identifier.
    #[must_use]
    pub fn id(&self) -> EncryptionAlgorithmId {
        self.id
    }

    fn rind(&self) -> &'static ::rind::rsa::OaepAlgorithm {
        match self.id {
            EncryptionAlgorithmId::OaepSha1Mgf1sha1 => &::rind::rsa::legacy::OAEP_SHA1,
            EncryptionAlgorithmId::OaepSha256Mgf1sha256 => &::rind::rsa::OAEP_SHA256,
            EncryptionAlgorithmId::OaepSha384Mgf1sha384 => &::rind::rsa::OAEP_SHA384,
            EncryptionAlgorithmId::OaepSha512Mgf1sha512 => &::rind::rsa::OAEP_SHA512,
        }
    }

    /// This algorithm's slot in `keys`, which holds one per algorithm.
    fn slot<'a, T>(&self, keys: &'a [T; 4]) -> &'a T {
        let [sha1, sha256, sha384, sha512] = keys;
        match self.id {
            EncryptionAlgorithmId::OaepSha1Mgf1sha1 => sha1,
            EncryptionAlgorithmId::OaepSha256Mgf1sha256 => sha256,
            EncryptionAlgorithmId::OaepSha384Mgf1sha384 => sha384,
            EncryptionAlgorithmId::OaepSha512Mgf1sha512 => sha512,
        }
    }
}

impl fmt::Debug for OaepAlgorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.id, f)
    }
}

/// RSA-OAEP with SHA-1 and MGF1 with SHA-1.
pub const OAEP_SHA1_MGF1SHA1: OaepAlgorithm = OaepAlgorithm {
    id: EncryptionAlgorithmId::OaepSha1Mgf1sha1,
    hash: &digest::SHA1_FOR_LEGACY_USE_ONLY,
};

/// RSA-OAEP with SHA-256 and MGF1 with SHA-256.
pub const OAEP_SHA256_MGF1SHA256: OaepAlgorithm = OaepAlgorithm {
    id: EncryptionAlgorithmId::OaepSha256Mgf1sha256,
    hash: &digest::SHA256,
};

/// RSA-OAEP with SHA-384 and MGF1 with SHA-384.
pub const OAEP_SHA384_MGF1SHA384: OaepAlgorithm = OaepAlgorithm {
    id: EncryptionAlgorithmId::OaepSha384Mgf1sha384,
    hash: &digest::SHA384,
};

/// RSA-OAEP with SHA-512 and MGF1 with SHA-512.
pub const OAEP_SHA512_MGF1SHA512: OaepAlgorithm = OaepAlgorithm {
    id: EncryptionAlgorithmId::OaepSha512Mgf1sha512,
    hash: &digest::SHA512,
};

struct DecryptingInner {
    /// The key as PKCS#8, from which each algorithm's key is loaded.
    pkcs8: Wiped<Vec<u8>>,
    /// The key loaded for each algorithm, by [`OaepAlgorithm::slot`].
    keys: [OnceBox<::rind::rsa::DecryptingKey>; 4],
    public: PublicEncryptingKey,
}

/// An RSA private key for decryption, with a modulus of 2048 to 8192 bits.
///
/// rind binds a key to one RSA-OAEP algorithm, so this loads the key for
/// each algorithm it first decrypts with, and keeps it.
#[derive(Clone)]
pub struct PrivateDecryptingKey(Arc<DecryptingInner>);

impl PrivateDecryptingKey {
    fn new(key: ::rind::rsa::DecryptingKey) -> Result<Self, KeyRejected> {
        let public = PublicEncryptingKey::new(key.public_key())?;
        let keys = [const { OnceBox::new() }; 4];
        let pkcs8 = Wiped::new(key.to_pkcs8().as_ref().to_vec());
        let Ok(_) = OAEP_SHA256_MGF1SHA256
            .slot(&keys)
            .get_or_try_init(|| Ok::<_, Infallible>(key));
        Ok(Self(Arc::new(DecryptingInner {
            pkcs8,
            keys,
            public,
        })))
    }

    /// Generates a key of `size` from the system random source.
    pub fn generate(size: KeySize) -> Result<Self, Unspecified> {
        let key = ::rind::rsa::DecryptingKey::generate(&::rind::rsa::OAEP_SHA256, size.rind())
            .map_err(unspecified)?;
        Ok(Self::new(key)?)
    }

    /// Loads a PKCS#8 v1 RSA private key.
    pub fn from_pkcs8(pkcs8: &[u8]) -> Result<Self, KeyRejected> {
        ::rind::rsa::DecryptingKey::from_pkcs8(&::rind::rsa::OAEP_SHA256, pkcs8)
            .map_err(|error| refused::pkcs8(Wanted::Rsa(2048), pkcs8).because(error))
            .and_then(Self::new)
    }

    /// The modulus's length in bytes.
    #[must_use]
    pub fn key_size_bytes(&self) -> usize {
        self.0.public.key_size_bytes()
    }

    /// The modulus's length in bits.
    #[must_use]
    pub fn key_size_bits(&self) -> usize {
        self.0.public.key_size_bits()
    }

    /// The public key.
    #[must_use]
    pub fn public_key(&self) -> PublicEncryptingKey {
        self.0.public.clone()
    }

    fn key(&self, algorithm: &OaepAlgorithm) -> Result<&::rind::rsa::DecryptingKey, Unspecified> {
        algorithm.slot(&self.0.keys).get_or_try_init(|| {
            ::rind::rsa::DecryptingKey::from_pkcs8(algorithm.rind(), &self.0.pkcs8)
                .map_err(unspecified)
        })
    }
}

impl fmt::Debug for PrivateDecryptingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PrivateDecryptingKey").finish()
    }
}

impl AsDer<Pkcs8V1Der<'static>> for PrivateDecryptingKey {
    fn as_der(&self) -> Result<Pkcs8V1Der<'static>, Unspecified> {
        Ok(Pkcs8V1Der::new(self.0.pkcs8.to_vec()))
    }
}

struct EncryptingInner {
    /// The key's PKCS#1 `RSAPublicKey` DER.
    der: Wiped<Box<[u8]>>,
    bits: usize,
    /// Whether the key was loaded as one for PSS alone, which encrypts
    /// nothing and does not encode, as in AWS-LC.
    pss_only: bool,
}

/// An RSA public key for encryption, with a modulus of 2048 to 8192 bits.
#[derive(Clone)]
pub struct PublicEncryptingKey(Arc<EncryptingInner>);

impl PublicEncryptingKey {
    /// Wraps a key that rind has already parsed.
    fn new(key: &::rind::rsa::EncryptingKey) -> Result<Self, KeyRejected> {
        Self::from_pkcs1(key.as_ref(), key.modulus_bits(), false)
    }

    /// Wraps the PKCS#1 `RSAPublicKey` of a validated key whose modulus is
    /// `bits` long.
    fn from_pkcs1(pkcs1: &[u8], bits: usize, pss_only: bool) -> Result<Self, KeyRejected> {
        check_bits(bits)?;
        Ok(Self(Arc::new(EncryptingInner {
            der: Wiped::new(pkcs1.into()),
            bits,
            pss_only,
        })))
    }

    /// Parses a `SubjectPublicKeyInfo`.
    ///
    /// One for an `id-RSASSA-PSS` key (RFC 4055) loads, but encrypting with it
    /// and encoding it fail.
    pub fn from_der(value: &[u8]) -> Result<Self, KeyRejected> {
        if let Some(key) = pss::PssOnly::from_spki(value, 2048) {
            let key = key?.into_key();
            return Self::from_pkcs1(key.pkcs1(), key.rind.modulus_bits(), true);
        }
        if !is_spki(value) {
            return Err(KeyRejected::invalid_encoding());
        }
        let key = ::rind::rsa::EncryptingKey::from_spki(&::rind::rsa::OAEP_SHA256, value)
            .map_err(|error| refused::spki(Wanted::Rsa(2048), value).because(error))?;
        Self::new(&key)
    }

    /// The modulus's length in bytes.
    #[must_use]
    pub fn key_size_bytes(&self) -> usize {
        self.0.bits.div_ceil(8)
    }

    /// The modulus's length in bits.
    #[must_use]
    pub fn key_size_bits(&self) -> usize {
        self.0.bits
    }

    // Keep the parsed key on the stack. A cached box would free a second
    // copy of the DER unwiped, since rind only wipes it inside a decrypting key.
    fn key(&self, algorithm: &OaepAlgorithm) -> Result<::rind::rsa::EncryptingKey, Unspecified> {
        if self.0.pss_only {
            return Err(Unspecified);
        }
        ::rind::rsa::EncryptingKey::from_pkcs1(algorithm.rind(), &self.0.der).map_err(unspecified)
    }
}

impl fmt::Debug for PublicEncryptingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PublicEncryptingKey").finish()
    }
}

impl AsDer<PublicKeyX509Der<'static>> for PublicEncryptingKey {
    fn as_der(&self) -> Result<PublicKeyX509Der<'static>, Unspecified> {
        match self.0.pss_only {
            true => Err(Unspecified),
            false => spki(&self.0.der),
        }
    }
}

/// An RSA-OAEP public key, which encrypts with any [`OaepAlgorithm`].
pub struct OaepPublicEncryptingKey {
    public_key: PublicEncryptingKey,
}

impl OaepPublicEncryptingKey {
    /// Wraps `public_key` for RSA-OAEP.
    pub fn new(public_key: PublicEncryptingKey) -> Result<Self, Unspecified> {
        Ok(Self { public_key })
    }

    /// Encrypts `plaintext` with `algorithm` and `label` into the start of
    /// `ciphertext`, which must hold [`Self::ciphertext_size`] bytes,
    /// returning the ciphertext.
    pub fn encrypt<'ciphertext>(
        &self,
        algorithm: &'static OaepAlgorithm,
        plaintext: &[u8],
        ciphertext: &'ciphertext mut [u8],
        label: Option<&[u8]>,
    ) -> Result<&'ciphertext mut [u8], Unspecified> {
        let output = ciphertext
            .get_mut(..self.ciphertext_size())
            .ok_or(Unspecified)?;
        let encrypted = self
            .public_key
            .key(algorithm)?
            .encrypt(
                plaintext,
                ::rind::rsa::OaepLabel::new(label.unwrap_or_default()),
            )
            .map_err(unspecified)?;
        output.copy_from_slice(encrypted.as_ref());
        Ok(output)
    }

    /// The modulus's length in bytes.
    #[must_use]
    pub fn key_size_bytes(&self) -> usize {
        self.public_key.key_size_bytes()
    }

    /// The modulus's length in bits.
    #[must_use]
    pub fn key_size_bits(&self) -> usize {
        self.public_key.key_size_bits()
    }

    /// The longest plaintext `algorithm` encrypts with this key.
    #[must_use]
    pub fn max_plaintext_size(&self, algorithm: &'static OaepAlgorithm) -> usize {
        self.key_size_bytes()
            .saturating_sub(algorithm.hash.output_len().saturating_mul(2))
            .saturating_sub(2)
    }

    /// The ciphertext's length, the modulus's.
    #[must_use]
    pub fn ciphertext_size(&self) -> usize {
        self.key_size_bytes()
    }
}

impl fmt::Debug for OaepPublicEncryptingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OaepPublicEncryptingKey")
            .finish_non_exhaustive()
    }
}

/// An RSA-OAEP private key, which decrypts with any [`OaepAlgorithm`].
pub struct OaepPrivateDecryptingKey {
    private_key: PrivateDecryptingKey,
}

impl OaepPrivateDecryptingKey {
    /// Wraps `private_key` for RSA-OAEP.
    pub fn new(private_key: PrivateDecryptingKey) -> Result<Self, Unspecified> {
        Ok(Self { private_key })
    }

    /// Decrypts `ciphertext` with `algorithm` and `label` into the start of
    /// `plaintext`, which must hold [`Self::min_output_size`] bytes,
    /// returning the plaintext.
    ///
    /// A wrong key, label, or padding fails alike, and bad padding takes as
    /// long to find as good.
    pub fn decrypt<'plaintext>(
        &self,
        algorithm: &'static OaepAlgorithm,
        ciphertext: &[u8],
        plaintext: &'plaintext mut [u8],
        label: Option<&[u8]>,
    ) -> Result<&'plaintext mut [u8], Unspecified> {
        if plaintext.len() < self.min_output_size() {
            return Err(Unspecified);
        }
        let decrypted = self
            .private_key
            .key(algorithm)?
            .decrypt(
                ciphertext,
                ::rind::rsa::OaepLabel::new(label.unwrap_or_default()),
            )
            .map_err(unspecified)?;
        let output = plaintext
            .get_mut(..decrypted.as_ref().len())
            .ok_or(Unspecified)?;
        output.copy_from_slice(decrypted.as_ref());
        Ok(output)
    }

    /// The modulus's length in bytes.
    #[must_use]
    pub fn key_size_bytes(&self) -> usize {
        self.private_key.key_size_bytes()
    }

    /// The modulus's length in bits.
    #[must_use]
    pub fn key_size_bits(&self) -> usize {
        self.private_key.key_size_bits()
    }

    /// The shortest `plaintext` buffer [`Self::decrypt`] takes: the
    /// modulus's length.
    #[must_use]
    pub fn min_output_size(&self) -> usize {
        self.key_size_bytes()
    }
}

impl fmt::Debug for OaepPrivateDecryptingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OaepPrivateDecryptingKey")
            .finish_non_exhaustive()
    }
}
