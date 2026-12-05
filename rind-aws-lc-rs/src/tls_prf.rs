//! The TLS 1.2 PRF of [RFC 5246](https://www.rfc-editor.org/rfc/rfc5246#section-5),
//! as TLS 1.2 and [RFC 7627](https://www.rfc-editor.org/rfc/rfc7627)'s extended
//! master secret use it.
//!
//! `P_hash` is built here on [`hmac`], so with `fips` each HMAC runs in the
//! module, though the PRF itself is not a module service.
//!
//! # Example
//!
//! ```rust
//! # use std::error::Error;
//! #
//! # fn main() -> Result<(), Box<dyn Error>> {
//! use rind_aws_lc_rs::tls_prf::{P_SHA256, Secret};
//!
//! let pre_master_secret = &[42; 32]; // Value is established during key exchange
//! let session_hash = &[7; 32]; // Session hash of handshake log
//!
//! let secret = Secret::new(&P_SHA256, pre_master_secret)?;
//!
//! let derived_secret = secret.derive(b"extended master secret", session_hash, 48)?;
//!
//! let derived_secret_bytes = derived_secret.as_ref();
//!
//! assert_eq!(derived_secret_bytes.len(), 48);
//! # Ok(())
//! # }
//! ```

use alloc::boxed::Box;
use alloc::vec::Vec;
use core::fmt;

use crate::wipe::Wiped;
use crate::{error, hmac};

/// A TLS PRF `P_hash` algorithm, chosen by one of this module's constants.
pub struct Algorithm(hmac::Algorithm);

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // aws-lc-rs prints the hash's id, as `digest::Algorithm` does.
        fmt::Debug::fmt(self.0.digest_algorithm(), f)
    }
}

/// `P_SHA256`.
pub const P_SHA256: Algorithm = Algorithm(hmac::HMAC_SHA256);

/// `P_SHA384`.
pub const P_SHA384: Algorithm = Algorithm(hmac::HMAC_SHA384);

/// `P_SHA512`.
pub const P_SHA512: Algorithm = Algorithm(hmac::HMAC_SHA512);

/// A PRF secret, or a PRF output, under its algorithm; wiped on drop.
pub struct Secret {
    algorithm: &'static Algorithm,
    secret: Wiped<Box<[u8]>>,
}

impl Secret {
    /// Holds `secret` for `algorithm`, failing if it is empty.
    pub fn new(algorithm: &'static Algorithm, secret: &[u8]) -> Result<Self, error::Unspecified> {
        if secret.is_empty() {
            return Err(error::Unspecified);
        }
        let mut copy = buffer(secret.len())?;
        copy.copy_from_slice(secret);
        Ok(Self {
            algorithm,
            secret: copy,
        })
    }

    /// Returns `output` bytes of `PRF(secret, label, seed)`, failing if
    /// `output` is 0.
    pub fn derive(
        self,
        label: &[u8],
        seed: &[u8],
        output: usize,
    ) -> Result<Secret, error::Unspecified> {
        prf(self.algorithm, &self.secret, label, &[seed], output)
    }

    /// Returns `len` bytes of `PRF(secret, label, seed1 || seed2)`, failing
    /// if `len` is 0.
    pub fn derive_with_seed_concatination(
        self,
        label: &[u8],
        seed1: &[u8],
        seed2: &[u8],
        len: usize,
    ) -> Result<Secret, error::Unspecified> {
        prf(self.algorithm, &self.secret, label, &[seed1, seed2], len)
    }
}

impl AsRef<[u8]> for Secret {
    fn as_ref(&self) -> &[u8] {
        &self.secret
    }
}

/// `len` zero bytes, wiped on drop, failing if `len` is 0 or the allocation
/// is refused, so a caller's length cannot abort the process.
fn buffer(len: usize) -> Result<Wiped<Box<[u8]>>, error::Unspecified> {
    if len == 0 {
        return Err(error::Unspecified);
    }
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(len)
        .map_err(|_| error::Unspecified)?;
    bytes.resize(len, 0);
    Ok(Wiped::new(bytes.into_boxed_slice()))
}

/// Copies a secret of exactly `L` bytes out, failing for any other length.
impl<const L: usize> TryFrom<Secret> for [u8; L] {
    type Error = error::Unspecified;

    fn try_from(value: Secret) -> Result<Self, Self::Error> {
        <[u8; L]>::try_from(&**value.secret).map_err(error::unspecified)
    }
}

impl fmt::Debug for Secret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Secret")
            .field("algorithm", &self.algorithm)
            .finish()
    }
}

/// RFC 5246's `P_hash(secret, label || seed)`, truncated to `len` bytes.
fn prf(
    algorithm: &'static Algorithm,
    secret: &[u8],
    label: &[u8],
    seed: &[&[u8]],
    len: usize,
) -> Result<Secret, error::Unspecified> {
    let mut output = buffer(len)?;
    let key = hmac::Key::new(algorithm.0, secret);
    let seeded = |mut context: hmac::Context| {
        context.update(label);
        seed.iter().for_each(|part| context.update(part));
        context.sign()
    };
    // A(1) = HMAC(secret, label || seed).
    let mut a = seeded(hmac::Context::with_key(&key));
    let mut blocks = output.chunks_mut(algorithm.0.tag_len()).peekable();
    while let Some(block) = blocks.next() {
        let mut context = hmac::Context::with_key(&key);
        context.update(a.as_ref());
        // A(i + 1) = HMAC(secret, A(i)), forked from this block's context
        // before the seed, and skipped after the last block.
        let next = blocks.peek().map(|_| context.clone());
        let tag = seeded(context);
        block.copy_from_slice(
            tag.as_ref()
                .get(..block.len())
                .expect("each block is at most a tag long"),
        );
        if let Some(next) = next {
            a = next.sign();
        }
    }
    Ok(Secret {
        algorithm,
        secret: output,
    })
}
