//! QUIC header protection (RFC 9001).

use core::fmt;

use rind::aead::Algorithm as _;
use rind::aead::quic::HeaderProtectionKey as RindKey;

use crate::{error, hkdf};

/// A header-protection sample.
pub type Sample = [u8; SAMPLE_LEN];

const SAMPLE_LEN: usize = rind::aead::quic::SAMPLE_LEN;

/// A header-protection cipher, chosen by one of this module's constants.
pub struct Algorithm {
    id: AlgorithmId,
}

#[expect(
    non_camel_case_types,
    reason = "named as aws-lc-rs names its algorithms"
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AlgorithmId {
    AES_128,
    AES_256,
    CHACHA20,
}

impl AlgorithmId {
    fn key_len(self) -> usize {
        match self {
            Self::AES_128 => rind::aead::Aes128Gcm::KEY_LEN,
            Self::AES_256 => rind::aead::Aes256Gcm::KEY_LEN,
            Self::CHACHA20 => rind::aead::ChaCha20Poly1305::KEY_LEN,
        }
    }
}

impl Algorithm {
    /// The length of a key, in bytes.
    pub fn key_len(&self) -> usize {
        self.id.key_len()
    }

    /// The length of a sample, in bytes.
    pub fn sample_len(&self) -> usize {
        SAMPLE_LEN
    }
}

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.id.fmt(f)
    }
}

impl PartialEq for Algorithm {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for Algorithm {}

/// A header-protection key is [`Algorithm::key_len`] bytes.
impl hkdf::KeyType for &'static Algorithm {
    fn len(&self) -> usize {
        self.key_len()
    }
}

/// AES-128 header protection.
pub const AES_128: Algorithm = Algorithm {
    id: AlgorithmId::AES_128,
};

/// AES-256 header protection.
pub const AES_256: Algorithm = Algorithm {
    id: AlgorithmId::AES_256,
};

/// ChaCha20 header protection.
pub const CHACHA20: Algorithm = Algorithm {
    id: AlgorithmId::CHACHA20,
};

/// An expanded key of the algorithm picked at runtime; each kind wipes itself on
/// drop.
enum Key {
    Aes128Gcm(RindKey<rind::aead::Aes128Gcm>),
    Aes256Gcm(RindKey<rind::aead::Aes256Gcm>),
    ChaCha20Poly1305(RindKey<rind::aead::ChaCha20Poly1305>),
}

impl Key {
    /// Expands `key`, failing unless it is `algorithm`'s key length.
    fn new(algorithm: AlgorithmId, key: &[u8]) -> Result<Self, error::Unspecified> {
        Ok(match algorithm {
            AlgorithmId::AES_128 => Self::Aes128Gcm(RindKey::new(key.try_into()?)),
            AlgorithmId::AES_256 => Self::Aes256Gcm(RindKey::new(key.try_into()?)),
            AlgorithmId::CHACHA20 => Self::ChaCha20Poly1305(RindKey::new(key.try_into()?)),
        })
    }

    fn mask(&self, sample: &Sample) -> [u8; 5] {
        match self {
            Self::Aes128Gcm(key) => key.mask(sample),
            Self::Aes256Gcm(key) => key.mask(sample),
            Self::ChaCha20Poly1305(key) => key.mask(sample),
        }
    }
}

/// A header-protection key; wiped on drop.
pub struct HeaderProtectionKey {
    key: Key,
    algorithm: &'static Algorithm,
}

impl HeaderProtectionKey {
    /// Expands `key_bytes` for `algorithm`, failing unless it is [`Algorithm::key_len`] bytes.
    pub fn new(
        algorithm: &'static Algorithm,
        key_bytes: &[u8],
    ) -> Result<Self, error::Unspecified> {
        Ok(Self {
            key: Key::new(algorithm.id, key_bytes)?,
            algorithm,
        })
    }

    /// Returns the five-byte mask for `sample`, failing unless it is a sample's length.
    pub fn new_mask(&self, sample: &[u8]) -> Result<[u8; 5], error::Unspecified> {
        let sample = sample.try_into()?;
        Ok(self.key.mask(sample))
    }

    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &'static Algorithm {
        self.algorithm
    }
}

impl From<hkdf::Okm<'_, &'static Algorithm>> for HeaderProtectionKey {
    #[expect(
        clippy::expect_used,
        reason = "every key_len is at most 32, and that many bytes are a valid key"
    )]
    fn from(okm: hkdf::Okm<'_, &'static Algorithm>) -> Self {
        let algorithm = *okm.len();
        let mut key = [0u8; 32];
        let key = key
            .get_mut(..algorithm.key_len())
            .expect("every key_len is at most 32");
        okm.fill_exact(key);
        Self::new(algorithm, key).expect("key_len bytes are a valid key")
    }
}
