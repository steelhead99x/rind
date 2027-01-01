//! TLS 1.2 key derivation (RFC 5246 section 5 and RFC 7627).

use alloc::vec::Vec;
use core::fmt;

use rind::hmac;
use zeroize::Zeroize;

use crate::digest::AlgorithmId;
use crate::error::Unspecified;

/// A TLS 1.2 `P_hash` algorithm.
pub struct Algorithm(&'static hmac::Algorithm, AlgorithmId);

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.1.fmt(f)
    }
}

/// The TLS 1.2 PRF using HMAC-SHA256.
pub const P_SHA256: Algorithm = Algorithm(&hmac::HMAC_SHA256, AlgorithmId::SHA256);

/// The TLS 1.2 PRF using HMAC-SHA384.
pub const P_SHA384: Algorithm = Algorithm(&hmac::HMAC_SHA384, AlgorithmId::SHA384);

/// The TLS 1.2 PRF using HMAC-SHA512.
pub const P_SHA512: Algorithm = Algorithm(&hmac::HMAC_SHA512, AlgorithmId::SHA512);

/// Secret bytes paired with their PRF algorithm and wiped on drop.
pub struct Secret {
    algorithm: &'static Algorithm,
    bytes: Vec<u8>,
}

impl Secret {
    /// Copies a nonempty secret for use with `algorithm`.
    pub fn new(algorithm: &'static Algorithm, secret: &[u8]) -> Result<Self, Unspecified> {
        let mut bytes = secret_buffer(secret.len())?;
        bytes.extend_from_slice(secret);
        Ok(Self { algorithm, bytes })
    }

    /// Derives a nonempty secret of `output` bytes using `label || seed`.
    pub fn derive(self, label: &[u8], seed: &[u8], output: usize) -> Result<Secret, Unspecified> {
        self.derive_with_seed_concatination(label, seed, &[], output)
    }

    /// Derives a nonempty secret of `len` bytes using `label || seed1 || seed2`.
    #[expect(clippy::expect_used, reason = "each chunk is at most one tag long")]
    pub fn derive_with_seed_concatination(
        self,
        label: &[u8],
        seed1: &[u8],
        seed2: &[u8],
        len: usize,
    ) -> Result<Secret, Unspecified> {
        let mut output = Self {
            algorithm: self.algorithm,
            bytes: secret_buffer(len)?,
        };
        output.bytes.resize(len, 0);

        // RFC 5246's seed is the exact concatenation, including the label.
        // RFC 7627 uses the same PRF with a different label and seed.
        let seed = [label, seed1, seed2];
        let key = hmac::Key::new(self.algorithm.0, self.as_ref());
        let mut context = hmac::Context::with_key(&key);
        for part in seed {
            context.update(part);
        }
        let mut a = context.sign_reset();

        let mut chunks = output.bytes.chunks_mut(self.algorithm.0.tag_len());
        while let Some(chunk) = chunks.next() {
            context.update(a.as_ref());
            for part in seed {
                context.update(part);
            }
            let tag = context.sign_reset();
            let prefix = tag
                .as_ref()
                .get(..chunk.len())
                .expect("each chunk is at most one tag long");
            chunk.copy_from_slice(prefix);
            if chunks.len() != 0 {
                context.update(a.as_ref());
                a = context.sign_reset();
            }
        }

        Ok(output)
    }
}

impl Drop for Secret {
    fn drop(&mut self) {
        self.bytes.zeroize();
    }
}

impl AsRef<[u8]> for Secret {
    fn as_ref(&self) -> &[u8] {
        self.bytes.as_slice()
    }
}

impl<const L: usize> TryFrom<Secret> for [u8; L] {
    type Error = Unspecified;

    fn try_from(value: Secret) -> Result<Self, Self::Error> {
        value.as_ref().try_into().map_err(|_| Unspecified)
    }
}

impl fmt::Debug for Secret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Secret")
            .field("algorithm", &self.algorithm)
            .finish()
    }
}

fn secret_buffer(len: usize) -> Result<Vec<u8>, Unspecified> {
    if len == 0 {
        return Err(Unspecified);
    }
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(len).map_err(|_| Unspecified)?;
    Ok(bytes)
}
