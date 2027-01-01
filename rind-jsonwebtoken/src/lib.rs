#![doc = include_str!("../README.md")]
// Library code never panics by accident: what can fail returns an error, and
// what cannot states why it holds. Tests may panic (clippy.toml).
#![warn(
    clippy::allow_attributes,
    clippy::allow_attributes_without_reason,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::todo,
    clippy::unimplemented,
    clippy::unwrap_used,
    missing_docs
)]
#![cfg_attr(
    not(test),
    warn(
        clippy::arithmetic_side_effects,
        clippy::string_slice,
        clippy::unreachable
    )
)]
use jsonwebtoken::crypto::{CryptoProvider, JwtSigner, JwtVerifier, KeyUtils};
use jsonwebtoken::errors::{Error, ErrorKind, Result};
use jsonwebtoken::jwk::{EllipticCurve, ThumbprintHash};
use jsonwebtoken::signature::{self, Signer, Verifier};
use jsonwebtoken::{Algorithm, DecodingKey, DecodingKeyKind, EncodingKey};
use rind::ecdsa::{KeyPair as EcdsaKeyPair, SigningAlgorithm as EcdsaSigningAlgorithm};
use rind::ed25519::KeyPair as Ed25519KeyPair;
use rind::rsa::{
    KeyPair as RsaKeyPair, PublicKeyComponents, SigningAlgorithm as RsaSigningAlgorithm,
    VerificationAlgorithm as RsaVerificationAlgorithm,
};
use rind::{digest, ecdsa, ed25519, hmac, rsa};

/// The jsonwebtoken [`CryptoProvider`] that signs and verifies every algorithm
/// with rind.
pub static DEFAULT_PROVIDER: CryptoProvider = CryptoProvider {
    signer_factory: new_signer,
    verifier_factory: new_verifier,
    key_utils: KeyUtils {
        rsa_pub_components_from_private_key,
        rsa_pub_components_from_public_key,
        ec_pub_components_from_private_key,
        ed_pub_components_from_private_key,
        compute_digest,
    },
};

type RindResult<T> = std::result::Result<T, rind::Error>;

/// A key that signs for exactly one algorithm.
trait Sign {
    fn sign_message(&self, message: &[u8]) -> RindResult<Vec<u8>>;
}

/// A key that verifies for exactly one algorithm.
trait Verify {
    fn verify_message(&self, message: &[u8], signature: &[u8]) -> RindResult<()>;
}

/// A key tagged with the algorithm jsonwebtoken asked for.
struct Keyed<K> {
    algorithm: Algorithm,
    key: K,
}

fn signer<K: Sign + 'static>(algorithm: Algorithm, key: K) -> Box<dyn JwtSigner> {
    Box::new(Keyed { algorithm, key })
}

// Parse once, but report rejected keys at verify or try_sign, as aws_lc does.
// Keep only the error on failure, never a copy of the supplied DER.
fn verifier<K: Verify + 'static>(algorithm: Algorithm, key: RindResult<K>) -> Box<dyn JwtVerifier> {
    match key {
        Ok(key) => Box::new(Keyed { algorithm, key }),
        Err(error) => Box::new(Keyed {
            algorithm,
            key: error,
        }),
    }
}

impl Verify for rind::Error {
    fn verify_message(&self, _message: &[u8], _signature: &[u8]) -> RindResult<()> {
        Err(*self)
    }
}

struct RejectedRsaSigner {
    algorithm: Algorithm,
    error: Error,
}

impl Signer<Vec<u8>> for RejectedRsaSigner {
    fn try_sign(&self, _message: &[u8]) -> std::result::Result<Vec<u8>, signature::Error> {
        Err(signature::Error::from_source(self.error.clone()))
    }
}

impl JwtSigner for RejectedRsaSigner {
    fn algorithm(&self) -> Algorithm {
        self.algorithm
    }
}

fn new_signer(algorithm: &Algorithm, key: &EncodingKey) -> Result<Box<dyn JwtSigner>> {
    if key.family() != algorithm.family() {
        return Err(ErrorKind::InvalidKeyFormat.into());
    }

    let algorithm = *algorithm;
    let der = key.as_bytes();
    let ecdsa = |signing: &'static EcdsaSigningAlgorithm| -> Result<Box<dyn JwtSigner>> {
        let key = EcdsaKeyPair::from_pkcs8(signing, der).map_err(|_| ErrorKind::InvalidEcdsaKey)?;
        Ok(signer(algorithm, key))
    };
    let rsa = |padding: &'static RsaSigningAlgorithm| -> Box<dyn JwtSigner> {
        match rsa_private_key(der) {
            Ok(key) => signer(algorithm, (key, padding)),
            Err(error) => Box::new(RejectedRsaSigner { algorithm, error }),
        }
    };

    Ok(match algorithm {
        // HMAC keeps the keyed state rather than a copy of the secret.
        Algorithm::HS256 => signer(algorithm, hmac::Key::new(&hmac::HMAC_SHA256, der)),
        Algorithm::HS384 => signer(algorithm, hmac::Key::new(&hmac::HMAC_SHA384, der)),
        Algorithm::HS512 => signer(algorithm, hmac::Key::new(&hmac::HMAC_SHA512, der)),
        Algorithm::ES256 => ecdsa(&ecdsa::sign::P256_SHA256_FIXED)?,
        Algorithm::ES384 => ecdsa(&ecdsa::sign::P384_SHA384_FIXED)?,
        Algorithm::EdDSA => signer(
            algorithm,
            Ed25519KeyPair::from_pkcs8(der).map_err(|_| ErrorKind::InvalidEddsaKey)?,
        ),
        Algorithm::RS256 => rsa(&rsa::sign::PKCS1_SHA256),
        Algorithm::RS384 => rsa(&rsa::sign::PKCS1_SHA384),
        Algorithm::RS512 => rsa(&rsa::sign::PKCS1_SHA512),
        Algorithm::PS256 => rsa(&rsa::sign::PSS_SHA256),
        Algorithm::PS384 => rsa(&rsa::sign::PSS_SHA384),
        Algorithm::PS512 => rsa(&rsa::sign::PSS_SHA512),
        _ => return Err(ErrorKind::InvalidAlgorithm.into()),
    })
}

fn new_verifier(algorithm: &Algorithm, key: &DecodingKey) -> Result<Box<dyn JwtVerifier>> {
    if key.family() != algorithm.family() {
        return Err(ErrorKind::InvalidKeyFormat.into());
    }

    let algorithm = *algorithm;
    let ecdsa = |verification: &'static ecdsa::VerificationAlgorithm| {
        let der = key.try_get_as_bytes()?;
        // The point or SPKI, as aws-lc-rs's verifier takes either.
        let key = ecdsa::PublicKey::new(verification, der)
            .or_else(|_| ecdsa::PublicKey::from_spki(verification, der));
        Ok::<_, Error>(verifier(algorithm, key))
    };
    let rsa = |verification: &'static RsaVerificationAlgorithm| {
        let key = match key.kind() {
            // PKCS#1 or SPKI, as aws-lc-rs's verifier takes either.
            DecodingKeyKind::SecretOrDer(der) => rsa_public_key(der),
            DecodingKeyKind::RsaModulusExponent { n, e } => {
                rsa::PublicKey::from_components(&PublicKeyComponents { n, e })
            }
        };
        verifier(algorithm, key.map(|key| (key, verification)))
    };

    let hmac = |hmac_algorithm| -> Result<Box<dyn JwtVerifier>> {
        let key = hmac::Key::new(hmac_algorithm, key.try_get_as_bytes()?);
        Ok(verifier(algorithm, Ok(key)))
    };

    Ok(match algorithm {
        Algorithm::HS256 => hmac(&hmac::HMAC_SHA256)?,
        Algorithm::HS384 => hmac(&hmac::HMAC_SHA384)?,
        Algorithm::HS512 => hmac(&hmac::HMAC_SHA512)?,
        Algorithm::ES256 => ecdsa(&ecdsa::verify::P256_SHA256_FIXED)?,
        Algorithm::ES384 => ecdsa(&ecdsa::verify::P384_SHA384_FIXED)?,
        Algorithm::EdDSA => {
            // The raw key or SPKI, as aws-lc-rs's verifier takes either.
            let der = key.try_get_as_bytes()?;
            let key = ed25519::PublicKey::new(der).or_else(|_| ed25519::PublicKey::from_spki(der));
            verifier(algorithm, key)
        }
        Algorithm::RS256 => rsa(&rsa::verify::PKCS1_SHA256),
        Algorithm::RS384 => rsa(&rsa::verify::PKCS1_SHA384),
        Algorithm::RS512 => rsa(&rsa::verify::PKCS1_SHA512),
        Algorithm::PS256 => rsa(&rsa::verify::PSS_SHA256),
        Algorithm::PS384 => rsa(&rsa::verify::PSS_SHA384),
        Algorithm::PS512 => rsa(&rsa::verify::PSS_SHA512),
        _ => return Err(ErrorKind::InvalidAlgorithm.into()),
    })
}

impl Sign for hmac::Key {
    fn sign_message(&self, message: &[u8]) -> RindResult<Vec<u8>> {
        Ok(hmac::sign(self, message).as_ref().to_vec())
    }
}

impl Verify for hmac::Key {
    fn verify_message(&self, message: &[u8], signature: &[u8]) -> RindResult<()> {
        hmac::verify(self, message, signature)
    }
}

impl Sign for EcdsaKeyPair {
    fn sign_message(&self, message: &[u8]) -> RindResult<Vec<u8>> {
        Ok(self.sign(message)?.as_ref().to_vec())
    }
}

impl Sign for Ed25519KeyPair {
    fn sign_message(&self, message: &[u8]) -> RindResult<Vec<u8>> {
        Ok(self.sign(message).as_ref().to_vec())
    }
}

// An RSA key serves six algorithms, so it carries the padding it was made for.
impl Sign for (RsaKeyPair, &'static RsaSigningAlgorithm) {
    fn sign_message(&self, message: &[u8]) -> RindResult<Vec<u8>> {
        let (key, padding) = self;
        Ok(key.sign(padding, message)?.as_ref().to_vec())
    }
}

impl Verify for ecdsa::PublicKey {
    fn verify_message(&self, message: &[u8], signature: &[u8]) -> RindResult<()> {
        self.verify(message, signature)
    }
}

impl Verify for ed25519::PublicKey {
    fn verify_message(&self, message: &[u8], signature: &[u8]) -> RindResult<()> {
        self.verify(message, signature)
    }
}

// An RSA public key serves six algorithms, so it carries the one it verifies.
impl Verify for (rsa::PublicKey, &'static RsaVerificationAlgorithm) {
    fn verify_message(&self, message: &[u8], signature: &[u8]) -> RindResult<()> {
        let (key, algorithm) = self;
        key.verify(algorithm, message, signature)
    }
}

impl<K: Sign> Signer<Vec<u8>> for Keyed<K> {
    fn try_sign(&self, message: &[u8]) -> std::result::Result<Vec<u8>, signature::Error> {
        self.key
            .sign_message(message)
            .map_err(signature::Error::from_source)
    }
}

impl<K: Verify> Verifier<Vec<u8>> for Keyed<K> {
    fn verify(
        &self,
        message: &[u8],
        signature: &Vec<u8>,
    ) -> std::result::Result<(), signature::Error> {
        self.key
            .verify_message(message, signature)
            .map_err(signature::Error::from_source)
    }
}

impl<K: Sign> JwtSigner for Keyed<K> {
    fn algorithm(&self) -> Algorithm {
        self.algorithm
    }
}

impl<K: Verify> JwtVerifier for Keyed<K> {
    fn algorithm(&self) -> Algorithm {
        self.algorithm
    }
}

fn invalid_rsa(error: impl std::fmt::Display) -> Error {
    ErrorKind::InvalidRsaKey(error.to_string()).into()
}

/// Loads a PKCS#1 private key, refusing a modulus under 2048 bits as aws-lc
/// does, though rind loads one of 2047.
fn rsa_private_key(der: &[u8]) -> Result<RsaKeyPair> {
    let key = RsaKeyPair::from_pkcs1(der).map_err(invalid_rsa)?;
    if key.public_key().modulus_bits() < 2048 {
        return Err(invalid_rsa("TooSmall"));
    }
    Ok(key)
}

fn rsa_pub_components_from_private_key(der: &[u8]) -> Result<(Vec<u8>, Vec<u8>)> {
    let key = rsa_private_key(der)?;
    Ok(rsa_pub_components(key.public_key()))
}

fn rsa_public_key(der: &[u8]) -> RindResult<rsa::PublicKey> {
    rsa::PublicKey::from_pkcs1(der).or_else(|_| rsa::PublicKey::from_spki(der))
}

fn rsa_pub_components_from_public_key(der: &[u8]) -> Result<(Vec<u8>, Vec<u8>)> {
    // Normalize PKCS#1 and X.509 SPKI through rind.
    let public = rsa_public_key(der).map_err(invalid_rsa)?;
    Ok(rsa_pub_components(&public))
}

fn rsa_pub_components(public: &rsa::PublicKey) -> (Vec<u8>, Vec<u8>) {
    (public.modulus().to_vec(), public.exponent().to_vec())
}

fn ec_pub_components_from_private_key(
    der: &[u8],
    algorithm: Algorithm,
) -> Result<(EllipticCurve, Vec<u8>, Vec<u8>)> {
    let (curve, signing) = match algorithm {
        Algorithm::ES256 => (EllipticCurve::P256, &ecdsa::sign::P256_SHA256_FIXED),
        Algorithm::ES384 => (EllipticCurve::P384, &ecdsa::sign::P384_SHA384_FIXED),
        _ => return Err(ErrorKind::InvalidEcdsaKey.into()),
    };
    let key = EcdsaKeyPair::from_pkcs8(signing, der).map_err(|_| ErrorKind::InvalidEcdsaKey)?;

    // An uncompressed point is 0x04 || x || y.
    let point = key
        .public_key()
        .as_ref()
        .get(1..)
        .ok_or(ErrorKind::InvalidEcdsaKey)?;
    let (x, y) = point.split_at(point.len() / 2);
    Ok((curve, x.to_vec(), y.to_vec()))
}

fn ed_pub_components_from_private_key(der: &[u8], curve: &EllipticCurve) -> Result<Vec<u8>> {
    match curve {
        EllipticCurve::Ed25519 => Ok(Ed25519KeyPair::from_pkcs8(der)
            .map_err(|_| ErrorKind::InvalidEddsaKey)?
            .public_key()
            .as_ref()
            .to_vec()),
        _ => Err(ErrorKind::InvalidAlgorithm.into()),
    }
}

fn compute_digest(data: &[u8], hash: ThumbprintHash) -> Result<Vec<u8>> {
    let algorithm = match hash {
        ThumbprintHash::SHA256 => &digest::SHA256,
        ThumbprintHash::SHA384 => &digest::SHA384,
        ThumbprintHash::SHA512 => &digest::SHA512,
        _ => return Err(ErrorKind::InvalidAlgorithm.into()),
    };
    Ok(digest::digest(algorithm, data).as_ref().to_vec())
}
