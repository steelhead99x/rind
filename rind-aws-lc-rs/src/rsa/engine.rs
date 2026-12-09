//! An RSA public key, which rind validates, holds, and verifies with.

use alloc::vec::Vec;

use super::{PssHash, RsaPssSaltLength, Verification};
use crate::der;
use crate::error::{KeyRejected, Unspecified, unspecified};

/// The PKCS#1 v1.5 verification algorithms, each a hash and a modulus floor.
#[derive(Clone, Copy)]
pub(super) enum Pkcs1 {
    Sha1,
    Sha1From1024,
    Sha256From1024,
    Sha512From1024,
    Sha256,
    Sha384,
    Sha512,
    Sha384From3072,
}

impl Pkcs1 {
    fn rind(self) -> &'static rind::rsa::VerificationAlgorithm {
        use rind::rsa::verify::{self, legacy};
        match self {
            Self::Sha1 => &legacy::PKCS1_SHA1,
            Self::Sha1From1024 => &legacy::PKCS1_1024_SHA1,
            Self::Sha256From1024 => &legacy::PKCS1_1024_SHA256,
            Self::Sha512From1024 => &legacy::PKCS1_1024_SHA512,
            Self::Sha256 => &verify::PKCS1_SHA256,
            Self::Sha384 => &verify::PKCS1_SHA384,
            Self::Sha512 => &verify::PKCS1_SHA512,
            Self::Sha384From3072 => &legacy::PKCS1_3072_SHA384,
        }
    }
}

/// A public key rind validated.
#[derive(Clone)]
pub(crate) struct PublicEngine {
    rind: rind::rsa::PublicKey,
}

impl PublicEngine {
    /// Loads a PKCS#1 `RSAPublicKey` or an `rsaEncryption` `SubjectPublicKeyInfo`
    /// with a modulus of 1024 to 8192 bits, refusing what AWS-LC's
    /// `RSA_check_key` does, such as an even modulus or an exponent of 1.
    pub(crate) fn from_der(der: &[u8]) -> Result<Self, KeyRejected> {
        if der::is_spki(der) {
            rind::rsa::PublicKey::from_spki(der)
        } else {
            rind::rsa::PublicKey::new(der)
        }
        .map(|rind| Self { rind })
        .map_err(KeyRejected::rind)
    }

    pub(crate) fn from_components(n: &[u8], e: &[u8]) -> Result<Self, KeyRejected> {
        rind::rsa::PublicKey::from_components(&rind::rsa::PublicKeyComponents { n, e })
            .map(|rind| Self { rind })
            .map_err(KeyRejected::rind)
    }

    /// The key as a PKCS#1 `RSAPublicKey`.
    pub(crate) fn pkcs1(&self) -> &[u8] {
        self.rind.as_ref()
    }

    /// The key as a `SubjectPublicKeyInfo`.
    pub(crate) fn to_spki(&self) -> Vec<u8> {
        self.rind.to_spki().as_ref().to_vec()
    }

    /// Verifies `signature` over `message` with the algorithm `verification`
    /// and `salt` name.
    pub(super) fn verify(
        &self,
        verification: Verification,
        salt: RsaPssSaltLength,
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        use rind::rsa::{VerificationAlgorithm as Alg, verify};
        let algorithm = match (verification, salt.rind()) {
            (Verification::Pkcs1(algorithm), _) => {
                return self
                    .rind
                    .verify(algorithm.rind(), message, signature)
                    .map_err(unspecified);
            }
            (Verification::Pss(PssHash::Sha256), None) => {
                return self
                    .rind
                    .verify(&verify::PSS_SHA256, message, signature)
                    .map_err(unspecified);
            }
            (Verification::Pss(PssHash::Sha384), None) => {
                return self
                    .rind
                    .verify(&verify::PSS_SHA384, message, signature)
                    .map_err(unspecified);
            }
            (Verification::Pss(PssHash::Sha512), None) => {
                return self
                    .rind
                    .verify(&verify::PSS_SHA512, message, signature)
                    .map_err(unspecified);
            }
            (Verification::Pss(PssHash::Sha256), Some(salt)) => Alg::pss_sha256(salt),
            (Verification::Pss(PssHash::Sha384), Some(salt)) => Alg::pss_sha384(salt),
            (Verification::Pss(PssHash::Sha512), Some(salt)) => Alg::pss_sha512(salt),
        };
        self.rind
            .verify(&algorithm, message, signature)
            .map_err(unspecified)
    }
}
