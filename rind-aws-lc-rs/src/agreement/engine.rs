//! A key agreement key, held in rind.

use alloc::vec::Vec;

use super::{Algorithm, AlgorithmId};
use crate::error::{KeyRejected, Unspecified, unspecified};
use crate::wipe::Wiped;

/// A private key, wiped on drop.
pub(super) struct PrivateEngine(rind::agreement::PrivateKey);

impl PrivateEngine {
    pub(super) fn generate(alg: &Algorithm) -> Result<Self, Unspecified> {
        rind::agreement::PrivateKey::generate(alg.rind())
            .map(Self)
            .map_err(unspecified)
    }

    /// Loads PKCS#8, or SEC1 if `sec1`.
    pub(super) fn from_der(alg: &Algorithm, der: &[u8], sec1: bool) -> Result<Self, KeyRejected> {
        rind::agreement::PrivateKey::from_pkcs8(alg.rind(), der)
            .or_else(|error| {
                if sec1 {
                    rind::agreement::PrivateKey::from_sec1(alg.rind(), der)
                } else {
                    Err(error)
                }
            })
            .map(Self)
            .map_err(KeyRejected::rind)
    }

    pub(super) fn from_scalar(alg: &Algorithm, scalar: &[u8]) -> Result<Self, KeyRejected> {
        rind::agreement::PrivateKey::from_scalar(alg.rind(), scalar)
            .map(Self)
            .map_err(KeyRejected::rind)
    }

    pub(super) fn public_key(&self) -> PublicEngine {
        PublicEngine(self.0.public_key().clone())
    }

    /// Agrees with the peer's encoded public key, returning `kdf` of the
    /// secret, or `None` if the agreement fails.
    pub(super) fn agree<R>(&self, peer: &[u8], kdf: impl FnOnce(&[u8]) -> R) -> Option<R> {
        self.0.agree(peer).ok().map(|secret| kdf(secret.as_ref()))
    }

    pub(super) fn to_pkcs8(&self) -> Vec<u8> {
        self.0.to_pkcs8().as_ref().to_vec()
    }

    pub(super) fn to_scalar(&self) -> Vec<u8> {
        self.0.to_scalar().as_ref().to_vec()
    }

    /// The key as a SEC1 `ECPrivateKey`, through the ECDSA key pair on its
    /// curve; `None` for X25519.
    pub(super) fn to_sec1(&self, id: AlgorithmId) -> Result<Vec<u8>, Unspecified> {
        let pkcs8 = Wiped::new(self.to_pkcs8());
        use rind::ecdsa::sign;
        let algorithm = match id {
            AlgorithmId::EcdhP256 => &sign::P256_SHA256_ASN1,
            AlgorithmId::EcdhP384 => &sign::P384_SHA384_ASN1,
            AlgorithmId::EcdhP521 => &sign::P521_SHA512_ASN1,
            AlgorithmId::X25519 => return Err(Unspecified),
        };
        let pair = rind::ecdsa::KeyPair::from_pkcs8(algorithm, &pkcs8).map_err(unspecified)?;
        Ok(pair.to_sec1().as_ref().to_vec())
    }
}

/// A public key.
#[derive(Clone)]
pub(super) struct PublicEngine(rind::agreement::PublicKey);

impl PublicEngine {
    pub(super) fn new(alg: &Algorithm, bytes: &[u8]) -> Option<Self> {
        rind::agreement::PublicKey::new(alg.rind(), bytes)
            .ok()
            .map(Self)
    }

    pub(super) fn to_spki(&self) -> Vec<u8> {
        self.0.to_spki().as_ref().to_vec()
    }
}

impl AsRef<[u8]> for PublicEngine {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl core::fmt::Debug for PublicEngine {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(&self.0, f)
    }
}
