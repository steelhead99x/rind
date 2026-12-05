//! RSA signatures and RSA-OAEP encryption.
//!
//! PKCS#1 v1.5 encryption (`Pkcs1PublicEncryptingKey`,
//! `Pkcs1PrivateDecryptingKey`) is not offered, since it invites
//! padding-oracle attacks and rind refuses it, nor is `KeyPair::sign_digest`,
//! since rind signs only digests it computed.

use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::fmt;
use core::ops::RangeInclusive;

use engine::Pkcs1;
pub(crate) use engine::PublicEngine;
use once_cell::race::OnceBox;
// With `fips`, the approved services run in rind-fips's module, whose API is
// rind's less what FIPS 140-3 does not approve.
#[cfg(feature = "fips")]
use rind_fips as rind;
use signing::RsaEncoding;

mod engine;

use crate::digest::{self, Digest};
use crate::encoding::{AsDer, Pkcs8V1Der, PublicKeyX509Der};
use crate::error::{KeyRejected, Unspecified, unspecified};
#[cfg(feature = "ring-io")]
use crate::io;
use crate::signature::{self, ParsedKey, ParsedPublicKey, private};
use crate::wipe::Wiped;
use crate::{der, pqdsa, rand, sealed};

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

    /// The size for rind itself, which RSA-OAEP keys use even with `fips`.
    fn rind_only(self) -> ::rind::rsa::KeySize {
        match self {
            Self::Rsa2048 => ::rind::rsa::KeySize::Rsa2048,
            Self::Rsa3072 => ::rind::rsa::KeySize::Rsa3072,
            Self::Rsa4096 => ::rind::rsa::KeySize::Rsa4096,
            Self::Rsa8192 => ::rind::rsa::KeySize::Rsa8192,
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
    match bits {
        2048..=8192 => Ok(()),
        0..=2047 => Err(KeyRejected::too_small()),
        _ => Err(KeyRejected::too_large()),
    }
}

/// RFC 8017 `rsaEncryption`.
const RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
/// RFC 4055 `id-RSAES-OAEP`.
const RSAES_OAEP: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x07];
/// RFC 4055 `id-RSASSA-PSS`.
const RSASSA_PSS: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a];
/// X.509's `id-ea-rsa`.
const ID_EA_RSA: &[u8] = &[0x55, 0x08, 0x01, 0x01];

/// Whether a public key's modulus and exponent pass AWS-LC's
/// `is_public_component_of_rsa_key_good` (`crypto/fipsmodule/rsa/rsa.c`),
/// which `RSA_parse_public_key` runs before aws-lc-rs checks the size: an
/// odd modulus of at most 16384 bits and an odd exponent of 2 to 33 bits.
/// Both are minimal big-endian magnitudes, so neither is empty.
fn public_components_ok(n: &[u8], e: &[u8]) -> bool {
    let odd = |v: &[u8]| v.last().is_some_and(|low| low & 1 == 1);
    odd(n) && der::bits(n) <= 16384 && odd(e) && (2..=33).contains(&der::bits(e))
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
        // rind's encoding of a key it loaded always parses.
        let public = PublicKey::from_pkcs1(key.public_key().as_ref())
            .or(Err(KeyRejected::unexpected_error()))?;
        check_bits(der::bits(&public.n))?;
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
            .map_err(KeyRejected::rind)
            .and_then(Self::new)
    }

    /// Loads a PKCS#1 `RSAPrivateKey`.
    pub fn from_der(input: &[u8]) -> Result<Self, KeyRejected> {
        rind::rsa::KeyPair::from_pkcs1(input)
            .map_err(KeyRejected::rind)
            .and_then(Self::new)
    }

    /// Loads a private key from its big-endian integers, refusing one whose
    /// integers disagree.
    ///
    /// With `fips`, always refused: the module takes a key only as an
    /// encoding it parses in constant time, and rind's checks of these
    /// integers are not, so a key from components never reaches the module.
    pub fn from_components<Public, Private>(
        components: &KeyPairComponents<Public, Private>,
    ) -> Result<Self, KeyRejected>
    where
        Public: AsRef<[u8]>,
        Private: AsRef<[u8]>,
    {
        #[cfg(feature = "fips")]
        {
            let _ = components;
            Err(KeyRejected::unspecified())
        }
        #[cfg(not(feature = "fips"))]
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
            let key =
                ::rind::rsa::KeyPair::from_components(&components).map_err(KeyRejected::rind)?;
            Self::new(key)
        }
    }

    /// Signs `msg` with `padding_alg` into `signature`, which must be
    /// [`Self::public_modulus_len`] bytes.
    ///
    /// rind draws a PSS salt from the system random source itself, which
    /// `rng`, the only [`rand::SecureRandom`], also is.
    pub fn sign(
        &self,
        padding_alg: &'static dyn RsaEncoding,
        rng: &dyn rand::SecureRandom,
        msg: &[u8],
        signature: &mut [u8],
    ) -> Result<(), Unspecified> {
        let _ = rng;
        if signature.len() != self.public_modulus_len() {
            return Err(Unspecified);
        }
        let signed = padding_alg
            .encoding()
            .with_rind(|algorithm| self.key.sign(algorithm, msg))?
            .map_err(unspecified)?;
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
#[allow(non_snake_case, reason = "named as aws-lc-rs names the CRT components")]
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

/// An RSA public key, whose bytes are its PKCS#1 `RSAPublicKey` DER.
#[derive(Clone)]
pub struct PublicKey {
    der: Box<[u8]>,
    n: Box<[u8]>,
    #[cfg_attr(
        not(feature = "ring-io"),
        allow(dead_code, reason = "only `ring-io`'s `exponent` reads it")
    )]
    e: Box<[u8]>,
}

impl PublicKey {
    /// Wraps a PKCS#1 `RSAPublicKey` that rind has already parsed.
    fn from_pkcs1(der: &[u8]) -> Result<Self, Unspecified> {
        let (n, e) = der::rsa_public_key(der)?;
        Ok(Self {
            der: der.into(),
            n: n.into(),
            e: e.into(),
        })
    }

    /// Parses a PKCS#1 `RSAPublicKey` or an `rsaEncryption`
    /// `SubjectPublicKeyInfo`.
    pub fn from_der(input: &[u8]) -> Result<Self, KeyRejected> {
        PublicEngine::from_der(input)
            .map_err(unspecified)
            .and_then(|key| Self::from_pkcs1(key.pkcs1()))
            .map_err(|_| KeyRejected::invalid_encoding())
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
        PublicEngine::from_components(n, e).map_err(unspecified)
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
        // aws-lc-rs keeps a key outside the range and fails at verify, as
        // rind does.
        let key = self
            .parse()
            .map_err(|_| KeyRejected::inconsistent_components())?;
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
#[allow(
    clippy::from_over_into,
    reason = "aws-lc-rs implements `TryInto`, as the comment above says"
)]
impl<B: AsRef<[u8]>> TryInto<PublicEncryptingKey> for PublicKeyComponents<B> {
    type Error = Unspecified;

    fn try_into(self) -> Result<PublicEncryptingKey, Unspecified> {
        // RSA-OAEP is not in the module, so this runs in rind.
        let (n, e) = self.checked()?;
        let components = ::rind::rsa::PublicKeyComponents { n, e };
        let key =
            ::rind::rsa::EncryptingKey::from_components(&::rind::rsa::OAEP_SHA256, &components)
                .map_err(unspecified)?;
        Ok(PublicEncryptingKey::new(key.as_ref())?)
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
    /// Whether this names `hash`'s output length, the one salt the module
    /// signs and verifies with, whether as `Digest` or as a `Custom` of it.
    #[cfg(feature = "fips")]
    fn is_digest_of(self, hash: PssHash) -> bool {
        match self {
            Self::Digest => true,
            Self::Max => false,
            Self::Custom(len) => usize::from(len) == hash.digest_len(),
        }
    }

    /// rind's salt length, or `None` for the hash's length, which rind's
    /// `RSA_PSS_*` algorithms use.
    const fn rind(self) -> Option<::rind::rsa::PssSaltLength> {
        match self {
            Self::Digest => None,
            Self::Max => Some(::rind::rsa::PssSaltLength::Max),
            Self::Custom(len) => Some(::rind::rsa::PssSaltLength::Custom(len)),
        }
    }
}

/// A PSS hash, which MGF1 also uses.
#[derive(Clone, Copy, PartialEq, Eq)]
enum PssHash {
    Sha256,
    Sha384,
    Sha512,
}

impl PssHash {
    /// The hash's output length, the default salt.
    #[cfg(feature = "fips")]
    const fn digest_len(self) -> usize {
        match self {
            Self::Sha256 => 32,
            Self::Sha384 => 48,
            Self::Sha512 => 64,
        }
    }
}

/// What an [`RsaParameters`] verifies.
#[derive(Clone, Copy)]
enum Verification {
    /// PKCS#1 v1.5, with the hash and modulus floor.
    Pkcs1(Pkcs1),
    /// PSS, with the salt length the parameters name.
    Pss(PssHash),
}

/// An RSA verification algorithm: a padding, a hash, a PSS salt length, and
/// the moduli it accepts, up to 8192 bits.
pub struct RsaParameters {
    verification: Verification,
    pss_salt_length: RsaPssSaltLength,
    range: RangeInclusive<u32>,
    id: &'static str,
}

impl RsaParameters {
    /// Sets the PSS salt length; PKCS#1 v1.5 has none.
    #[must_use]
    pub const fn with_pss_salt_length(mut self, saltlen: RsaPssSaltLength) -> Self {
        self.pss_salt_length = saltlen;
        self
    }

    /// The bit length of the modulus of a PKCS#1 `RSAPublicKey`.
    pub fn public_modulus_len(public_key: &[u8]) -> Result<u32, Unspecified> {
        // aws-lc-rs takes PKCS#1 alone here, which `der` checks.
        let (n, _) = der::rsa_public_key(public_key)?;
        PublicEngine::from_der(public_key).map_err(unspecified)?;
        Ok(u32::try_from(der::bits(n))?)
    }

    /// The smallest modulus accepted, in bits.
    #[must_use]
    pub fn min_modulus_len(&self) -> u32 {
        *self.range.start()
    }

    /// The largest modulus accepted, in bits.
    #[must_use]
    pub fn max_modulus_len(&self) -> u32 {
        *self.range.end()
    }

    /// Verifies with `key` and these parameters.
    fn verify_with(
        &self,
        key: &PublicEngine,
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        key.verify(self.verification, self.pss_salt_length, message, signature)
    }
}

impl PartialEq for RsaParameters {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id && self.pss_salt_length == other.pss_salt_length
    }
}

impl Eq for RsaParameters {}

impl fmt::Debug for RsaParameters {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{ {}", self.id)?;
        if self.pss_salt_length != RsaPssSaltLength::Digest {
            write!(f, ", RSA-PSS salt length: {:?}", self.pss_salt_length)?;
        }
        f.write_str(" }")
    }
}

impl private::Verify for RsaParameters {
    fn parse(&self, public_key: &[u8]) -> Result<ParsedKey, KeyRejected> {
        PublicEngine::from_der(public_key).map(ParsedKey::Rsa)
    }

    fn verify_parsed(
        &self,
        key: &ParsedKey,
        msg: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        let ParsedKey::Rsa(key) = key else {
            return Err(Unspecified);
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
    use super::{Pkcs1, PssHash, RsaParameters, RsaPssSaltLength, Verification};

    macro_rules! rsa_params {
        ($name:ident, $verification:expr, $range:expr, $doc:expr) => {
            #[doc = $doc]
            pub const $name: RsaParameters = RsaParameters {
                verification: $verification,
                pss_salt_length: RsaPssSaltLength::Digest,
                range: $range,
                id: stringify!($name),
            };
        };
    }

    rsa_params!(
        RSA_PKCS1_1024_8192_SHA1_FOR_LEGACY_USE_ONLY,
        Verification::Pkcs1(Pkcs1::Sha1From1024),
        1024..=8192,
        "PKCS#1 v1.5 with SHA-1 and a modulus of 1024 to 8192 bits, for legacy protocols only."
    );
    rsa_params!(
        RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY,
        Verification::Pkcs1(Pkcs1::Sha256From1024),
        1024..=8192,
        "PKCS#1 v1.5 with SHA-256 and a modulus of 1024 to 8192 bits, for legacy protocols only."
    );
    rsa_params!(
        RSA_PKCS1_1024_8192_SHA512_FOR_LEGACY_USE_ONLY,
        Verification::Pkcs1(Pkcs1::Sha512From1024),
        1024..=8192,
        "PKCS#1 v1.5 with SHA-512 and a modulus of 1024 to 8192 bits, for legacy protocols only."
    );
    rsa_params!(
        RSA_PKCS1_2048_8192_SHA1_FOR_LEGACY_USE_ONLY,
        Verification::Pkcs1(Pkcs1::Sha1),
        2048..=8192,
        "PKCS#1 v1.5 with SHA-1 and a modulus of 2048 to 8192 bits, for legacy protocols only."
    );
    rsa_params!(
        RSA_PKCS1_2048_8192_SHA256,
        Verification::Pkcs1(Pkcs1::Sha256),
        2048..=8192,
        "PKCS#1 v1.5 with SHA-256 and a modulus of 2048 to 8192 bits."
    );
    rsa_params!(
        RSA_PKCS1_2048_8192_SHA384,
        Verification::Pkcs1(Pkcs1::Sha384),
        2048..=8192,
        "PKCS#1 v1.5 with SHA-384 and a modulus of 2048 to 8192 bits."
    );
    rsa_params!(
        RSA_PKCS1_2048_8192_SHA512,
        Verification::Pkcs1(Pkcs1::Sha512),
        2048..=8192,
        "PKCS#1 v1.5 with SHA-512 and a modulus of 2048 to 8192 bits."
    );
    rsa_params!(
        RSA_PKCS1_3072_8192_SHA384,
        Verification::Pkcs1(Pkcs1::Sha384From3072),
        3072..=8192,
        "PKCS#1 v1.5 with SHA-384 and a modulus of 3072 to 8192 bits."
    );
    rsa_params!(
        RSA_PSS_2048_8192_SHA256,
        Verification::Pss(PssHash::Sha256),
        2048..=8192,
        "PSS with SHA-256, MGF1, and a modulus of 2048 to 8192 bits."
    );
    rsa_params!(
        RSA_PSS_2048_8192_SHA384,
        Verification::Pss(PssHash::Sha384),
        2048..=8192,
        "PSS with SHA-384, MGF1, and a modulus of 2048 to 8192 bits."
    );
    rsa_params!(
        RSA_PSS_2048_8192_SHA512,
        Verification::Pss(PssHash::Sha512),
        2048..=8192,
        "PSS with SHA-512, MGF1, and a modulus of 2048 to 8192 bits."
    );
}

pub(crate) mod signing {
    use core::fmt;

    #[cfg(feature = "fips")]
    use rind_fips as rind;

    use super::{PssHash, RsaPssSaltLength};
    use crate::error::Unspecified;
    use crate::sealed;

    /// What an [`RsaSignatureEncoding`] signs with.
    #[derive(Clone, Copy)]
    enum Scheme {
        Pkcs1(&'static rind::rsa::SigningAlgorithm),
        Pss(PssHash),
    }

    /// An RSA signature encoding: a padding, a hash, and a PSS salt length.
    pub struct RsaSignatureEncoding {
        scheme: Scheme,
        pss_salt_length: RsaPssSaltLength,
        id: &'static str,
    }

    impl RsaSignatureEncoding {
        /// Sets the PSS salt length; PKCS#1 v1.5 has none.
        #[must_use]
        pub const fn with_pss_salt_length(mut self, saltlen: RsaPssSaltLength) -> Self {
            self.pss_salt_length = saltlen;
            self
        }

        /// Calls `f` with rind's algorithm for this encoding.
        ///
        /// With `fips`, the module signs PSS only with a salt the hash's
        /// length, and the key cannot leave it, so another salt is refused.
        pub(crate) fn with_rind<R>(
            &self,
            f: impl FnOnce(&rind::rsa::SigningAlgorithm) -> R,
        ) -> Result<R, Unspecified> {
            #[cfg(not(feature = "fips"))]
            use rind::rsa::SigningAlgorithm as Alg;
            use rind::rsa::sign;
            // The salt the module signs, however it is named.
            #[cfg(feature = "fips")]
            let salt = match self.scheme {
                Scheme::Pss(hash) if self.pss_salt_length.is_digest_of(hash) => None,
                _ => self.pss_salt_length.rind(),
            };
            #[cfg(not(feature = "fips"))]
            let salt = self.pss_salt_length.rind();
            match (self.scheme, salt) {
                (Scheme::Pkcs1(algorithm), _) => Ok(f(algorithm)),
                (Scheme::Pss(PssHash::Sha256), None) => Ok(f(&sign::PSS_SHA256)),
                (Scheme::Pss(PssHash::Sha384), None) => Ok(f(&sign::PSS_SHA384)),
                (Scheme::Pss(PssHash::Sha512), None) => Ok(f(&sign::PSS_SHA512)),
                #[cfg(feature = "fips")]
                (Scheme::Pss(_), Some(_)) => Err(Unspecified),
                #[cfg(not(feature = "fips"))]
                (Scheme::Pss(PssHash::Sha256), Some(salt)) => Ok(f(&Alg::pss_sha256(salt))),
                #[cfg(not(feature = "fips"))]
                (Scheme::Pss(PssHash::Sha384), Some(salt)) => Ok(f(&Alg::pss_sha384(salt))),
                #[cfg(not(feature = "fips"))]
                (Scheme::Pss(PssHash::Sha512), Some(salt)) => Ok(f(&Alg::pss_sha512(salt))),
            }
        }
    }

    impl sealed::Sealed for RsaSignatureEncoding {}

    /// An RSA signature encoding, for [`super::KeyPair::sign`].
    pub trait RsaEncoding: 'static + Sync + sealed::Sealed + fmt::Debug {
        /// The encoding.
        fn encoding(&'static self) -> &'static RsaSignatureEncoding;
    }

    impl RsaEncoding for RsaSignatureEncoding {
        fn encoding(&'static self) -> &'static RsaSignatureEncoding {
            self
        }
    }

    impl fmt::Debug for RsaSignatureEncoding {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "{{ {}", self.id)?;
            if self.pss_salt_length != RsaPssSaltLength::Digest {
                write!(f, ", RSA-PSS salt length: {:?}", self.pss_salt_length)?;
            }
            f.write_str(" }")
        }
    }

    macro_rules! encoding {
        ($name:ident, $scheme:expr, $doc:expr) => {
            #[doc = $doc]
            pub const $name: RsaSignatureEncoding = RsaSignatureEncoding {
                scheme: $scheme,
                pss_salt_length: RsaPssSaltLength::Digest,
                id: stringify!($name),
            };
        };
    }

    use rind::rsa::sign;

    encoding!(
        RSA_PKCS1_SHA256,
        Scheme::Pkcs1(&sign::PKCS1_SHA256),
        "PKCS#1 v1.5 signatures with SHA-256."
    );
    encoding!(
        RSA_PKCS1_SHA384,
        Scheme::Pkcs1(&sign::PKCS1_SHA384),
        "PKCS#1 v1.5 signatures with SHA-384."
    );
    encoding!(
        RSA_PKCS1_SHA512,
        Scheme::Pkcs1(&sign::PKCS1_SHA512),
        "PKCS#1 v1.5 signatures with SHA-512."
    );
    encoding!(
        RSA_PSS_SHA256,
        Scheme::Pss(PssHash::Sha256),
        "PSS signatures with SHA-256, MGF1, and a random salt."
    );
    encoding!(
        RSA_PSS_SHA384,
        Scheme::Pss(PssHash::Sha384),
        "PSS signatures with SHA-384, MGF1, and a random salt."
    );
    encoding!(
        RSA_PSS_SHA512,
        Scheme::Pss(PssHash::Sha512),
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
    /// The key loaded for each algorithm, by [`OaepAlgorithm::index`].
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
        let public = PublicEncryptingKey::new(key.public_key().as_ref())?;
        let keys = [const { OnceBox::new() }; 4];
        let pkcs8 = Wiped::new(key.to_pkcs8().as_ref().to_vec());
        let _ = OAEP_SHA256_MGF1SHA256.slot(&keys).set(Box::new(key));
        Ok(Self(Arc::new(DecryptingInner {
            pkcs8,
            keys,
            public,
        })))
    }

    /// Generates a key of `size` from the system random source.
    pub fn generate(size: KeySize) -> Result<Self, Unspecified> {
        let key = ::rind::rsa::DecryptingKey::generate(&::rind::rsa::OAEP_SHA256, size.rind_only())
            .map_err(unspecified)?;
        Ok(Self::new(key)?)
    }

    /// Loads a PKCS#8 v1 RSA private key.
    pub fn from_pkcs8(pkcs8: &[u8]) -> Result<Self, KeyRejected> {
        ::rind::rsa::DecryptingKey::from_pkcs8(&::rind::rsa::OAEP_SHA256, pkcs8)
            .map_err(KeyRejected::rind)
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
                .map(Box::new)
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
    der: Box<[u8]>,
    bits: usize,
    /// The key parsed for each algorithm, by [`OaepAlgorithm::index`].
    keys: [OnceBox<::rind::rsa::EncryptingKey>; 4],
}

/// An RSA public key for encryption, with a modulus of 2048 to 8192 bits.
#[derive(Clone)]
pub struct PublicEncryptingKey(Arc<EncryptingInner>);

impl PublicEncryptingKey {
    /// Wraps a PKCS#1 `RSAPublicKey` that rind has already parsed.
    fn new(pkcs1: &[u8]) -> Result<Self, KeyRejected> {
        let (n, _) = der::rsa_public_key(pkcs1).or(Err(KeyRejected::invalid_encoding()))?;
        let bits = der::bits(n);
        check_bits(bits)?;
        Ok(Self(Arc::new(EncryptingInner {
            der: pkcs1.into(),
            bits,
            keys: [const { OnceBox::new() }; 4],
        })))
    }

    /// Parses an RSA `SubjectPublicKeyInfo`.
    pub fn from_der(value: &[u8]) -> Result<Self, KeyRejected> {
        // aws-lc-rs parses the key as RSA, then as RSA-PSS, and only then
        // checks its size (`decode_public_key_der` and `validate_rsa_key` in
        // aws-lc-rs 1.19.0 `src/rsa/`), so the framing, the algorithm, and
        // the key's encoding each pick their refusal before the size does.
        let spki = der::spki_parts(value).ok_or_else(KeyRejected::invalid_encoding)?;
        let rsa = match spki.oid {
            // `rsa_pub_decode` (`p_rsa_asn1.c`) ignores the parameters.
            RSA_ENCRYPTION | RSAES_OAEP | ID_EA_RSA => true,
            RSASSA_PSS => pqdsa::pss_parameters_ok(spki.parameters),
            _ => false,
        };
        if !rsa {
            return Err(match pqdsa::parses_as_other_public_key(&spki) {
                true => KeyRejected::wrong_algorithm(),
                false => KeyRejected::invalid_encoding(),
            });
        }
        let (n, e) = der::rsa_public_key(spki.key).or(Err(KeyRejected::invalid_encoding()))?;
        if !public_components_ok(n, e) {
            return Err(KeyRejected::invalid_encoding());
        }
        check_bits(der::bits(n))?;
        // OAEP encryption is not a module service, so with `fips` this
        // check runs in rind, as `key` does (README, "FIPS").
        let key = ::rind::rsa::EncryptingKey::new(&::rind::rsa::OAEP_SHA256, spki.key)
            .map_err(KeyRejected::rind)?;
        Self::new(key.as_ref())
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

    fn key(&self, algorithm: &OaepAlgorithm) -> Result<&::rind::rsa::EncryptingKey, Unspecified> {
        algorithm.slot(&self.0.keys).get_or_try_init(|| {
            ::rind::rsa::EncryptingKey::new(algorithm.rind(), &self.0.der)
                .map(Box::new)
                .map_err(unspecified)
        })
    }
}

impl fmt::Debug for PublicEncryptingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PublicEncryptingKey").finish()
    }
}

impl AsDer<PublicKeyX509Der<'static>> for PublicEncryptingKey {
    fn as_der(&self) -> Result<PublicKeyX509Der<'static>, Unspecified> {
        spki(&self.0.der)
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
        let encrypted = self
            .public_key
            .key(algorithm)?
            .encrypt(plaintext, label.unwrap_or_default())
            .map_err(unspecified)?;
        let output = ciphertext
            .get_mut(..encrypted.as_ref().len())
            .ok_or(Unspecified)?;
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
            .decrypt(ciphertext, label.unwrap_or_default())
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
