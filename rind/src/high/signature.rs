// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! What the signature modules share: the owned encodings every key type
//! exports, and the fixed-capacity buffer they encode into and signatures
//! sit in.

use alloc::boxed::Box;
use core::fmt;

use super::curve::MAX_UNCOMPRESSED_PUBLIC_KEY_LEN;
use super::sec1;
use crate::error::Error;
use crate::low::{self, zeroable};

pub(crate) mod any;
pub(crate) mod ecdsa;
pub(crate) mod ed25519;
#[cfg(feature = "ml-dsa")]
pub(crate) mod ml_dsa;
pub(crate) mod rsa;
#[cfg(feature = "slh-dsa")]
pub(crate) mod slh_dsa;

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests;

/// The hash a signature algorithm applies to the message.
///
/// No variant is SHA-1, so SHA-1 never reaches signing or ECDSA: only
/// [`rsa::VerificationAlgorithm`]'s PKCS#1 v1.5 with SHA-1 takes it.
#[derive(Clone, Copy, Debug, PartialEq)]
#[repr(u8)]
enum HashId {
    Sha256,
    Sha384,
    Sha512,
}

impl HashId {
    /// The hash's output length, in bytes.
    const fn len(self) -> usize {
        match self {
            Self::Sha256 => 32,
            Self::Sha384 => 48,
            Self::Sha512 => 64,
        }
    }
}

/// Runs `$body` with `$H` naming the hash type for `$hash`.
macro_rules! with_hash {
    ($hash:expr, |$H:ident| $body:expr) => {
        match $hash {
            HashId::Sha256 => {
                type $H = crate::high::hash::Sha256;
                $body
            }
            HashId::Sha384 => {
                type $H = crate::high::hash::Sha384;
                $body
            }
            HashId::Sha512 => {
                type $H = crate::high::hash::Sha512;
                $body
            }
        }
    };
}
use with_hash;

/// Verifies with a key: `(key, signature, message)`.
type Verify<K> = fn(&K, &[u8], &[u8]) -> Result<(), Error>;

/// Signs a message into the start of an output and returns the signature:
/// `(key, output, message)`.
type Sign<K> = for<'a> fn(&K, &'a mut [u8], &[u8]) -> Result<&'a [u8], Error>;

/// Writes to the start of an output and returns the written span.
type Write<K> = for<'a> fn(&K, &'a mut [u8]) -> Result<&'a [u8], Error>;

/// Up to `N` bytes, as the owned encodings and signatures hold them.
#[derive(Clone, Copy)]
pub(super) struct Buffer<const N: usize> {
    bytes: [u8; N],
    len: usize,
}

impl<const N: usize> Buffer<N> {
    fn new() -> Self {
        Self {
            bytes: [0; N],
            len: 0,
        }
    }

    /// Copies an encoding whose maximum length the caller bounded by N.
    pub(super) fn from_slice(bytes: &[u8]) -> Self {
        let mut buffer = Self::new();
        buffer.bytes[..bytes.len()].copy_from_slice(bytes);
        buffer.len = bytes.len();
        buffer
    }

    /// Runs `write`, which writes to the start of its argument and returns
    /// the written span.
    pub(super) fn write(
        write: impl FnOnce(&mut [u8]) -> Result<&[u8], Error>,
    ) -> Result<Self, Error> {
        let mut buffer = Self::new();
        buffer.len = write(&mut buffer.bytes)?.len();
        Ok(buffer)
    }

    /// Runs `encode` as [`Self::write`] does, for an encoder `N` is sized
    /// for.
    ///
    /// Every `N` holds the encoding of the largest key a loader accepts, so
    /// an encoder that runs out of room is a bug in rind, not bad input.
    pub(super) fn encode(encode: impl FnOnce(&mut [u8]) -> Result<&[u8], Error>) -> Self {
        Self::write(encode).expect("sized for the largest key")
    }
}

impl<const N: usize> AsRef<[u8]> for Buffer<N> {
    fn as_ref(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

// SAFETY: bytes and a length, both valid at zero.
zeroable!(unsafe impl<const N: usize> Zeroable for Buffer<N>);

impl<const N: usize> Default for Buffer<N> {
    fn default() -> Self {
        Self::new()
    }
}

/// The longest PKCS#8 private key on a curve: a P-521 key with its public
/// key, longer than X25519's and Ed25519's.
pub(super) const MAX_CURVE_PKCS8_LEN: usize = sec1::MAX_LEN + 32;

/// The longest `SubjectPublicKeyInfo` of a curve's key: an uncompressed
/// P-521 point after its algorithm identifier.
pub(super) const MAX_CURVE_SPKI_LEN: usize = MAX_UNCOMPRESSED_PUBLIC_KEY_LEN + 32;

/// A private key encoded as PKCS#8 DER, wiped on drop.
pub struct Pkcs8(
    /// The encoding, `None` only once wiped.
    Option<Box<[u8]>>,
);

impl Pkcs8 {
    /// Runs `encode` as [`Buffer::encode`] does, into `N` bytes on the
    /// stack, and keeps the written span.
    pub(super) fn encode<const N: usize>(
        encode: impl FnOnce(&mut [u8]) -> Result<&[u8], Error>,
    ) -> Self {
        Self(Some(Buffer::<N>::encode(encode).as_ref().into()))
    }
}

impl AsRef<[u8]> for Pkcs8 {
    fn as_ref(&self) -> &[u8] {
        self.0.as_deref().unwrap_or_default()
    }
}

impl fmt::Debug for Pkcs8 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Pkcs8").finish_non_exhaustive()
    }
}

impl Drop for Pkcs8 {
    fn drop(&mut self) {
        if let Some(mut bytes) = self.0.take() {
            low::zeroise(&mut bytes);
        }
        low::zeroise_value(self);
    }
}

// SAFETY: `None` once wiped.
zeroable!(unsafe impl Zeroable for Pkcs8);

/// A public key encoded as a `SubjectPublicKeyInfo` in DER.
#[derive(Clone)]
pub struct Spki(Box<[u8]>);

impl Spki {
    /// Runs `encode` as [`Buffer::encode`] does, into `N` bytes on the
    /// stack, and keeps the written span.
    pub(super) fn encode<const N: usize>(
        encode: impl FnOnce(&mut [u8]) -> Result<&[u8], Error>,
    ) -> Self {
        Self(Buffer::<N>::encode(encode).as_ref().into())
    }
}

impl AsRef<[u8]> for Spki {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl fmt::Debug for Spki {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Spki").field(&self.as_ref()).finish()
    }
}

/// An ECDSA private key encoded as a SEC1 (RFC 5915) `ECPrivateKey` in
/// DER, wiped on drop.
pub struct Sec1(Buffer<{ sec1::MAX_LEN }>);

impl AsRef<[u8]> for Sec1 {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl fmt::Debug for Sec1 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Sec1").finish_non_exhaustive()
    }
}

impl Drop for Sec1 {
    fn drop(&mut self) {
        low::zeroise_value(&mut self.0);
    }
}
