//! `signature` 3's traits on rind: `Signer` and `Verifier` for Ed25519, ECDSA,
//! ML-DSA, and RSA.
//!
//! Each module keeps the names, paths, and re-exports of the RustCrypto crate
//! it stands in for (`ed25519_dalek`'s in [`ed25519`], `p256::ecdsa` and its
//! siblings, `ml_dsa`, `rsa`), so code written against those runs on rind by
//! naming a different crate. Every type is a thin wrapper that calls rind;
//! nothing here is a primitive or an encoding. The README lists what rind
//! cannot back.
#![no_std]
// Library code never panics by accident: what can fail returns an error, and
// what cannot states why it holds. Tests may panic (clippy.toml).
#![warn(
    clippy::allow_attributes_without_reason,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::unwrap_used
)]
#![cfg_attr(not(test), warn(clippy::arithmetic_side_effects))]

// Ed25519's and RSA's `MultipartSigner` join a message's parts, and a
// verifying key's SEC1 encoding is boxed, as RustCrypto's are.
extern crate alloc;

#[cfg(any(feature = "p256", feature = "p384", feature = "p521"))]
mod ecdsa;
#[cfg(feature = "ed25519")]
pub mod ed25519;
#[cfg(feature = "ml-dsa")]
pub mod ml_dsa;
// RSA names its hashes with rind-digest's `sha2` types, as `rsa` does with
// `sha2`'s.
#[cfg(feature = "rsa")]
pub mod rsa;

/// A message's parts joined into one buffer, for the signatures rind takes
/// only whole: an error, not a panic or an abort, where their total length
/// overflows or the buffer cannot be had.
#[cfg(any(feature = "ed25519", feature = "rsa"))]
fn joined(parts: &[&[u8]]) -> Result<alloc::vec::Vec<u8>, signature::Error> {
    let mut message = buffer_for(parts.iter().map(|part| part.len()))?;
    for part in parts {
        message.extend_from_slice(part);
    }
    Ok(message)
}

/// An empty buffer with room for parts of `lengths`, or an error where
/// their total overflows or the allocation fails.
#[cfg(any(feature = "ed25519", feature = "rsa"))]
fn buffer_for(
    lengths: impl IntoIterator<Item = usize>,
) -> Result<alloc::vec::Vec<u8>, signature::Error> {
    let len = lengths
        .into_iter()
        .try_fold(0usize, usize::checked_add)
        .ok_or_else(signature::Error::new)?;
    let mut buffer = alloc::vec::Vec::new();
    buffer
        .try_reserve_exact(len)
        .map_err(|_| signature::Error::new())?;
    Ok(buffer)
}

#[cfg(all(test, any(feature = "ed25519", feature = "rsa")))]
mod tests {
    use super::*;

    /// Lengths whose total overflows, or that no allocation can hold, are
    /// errors, where `concat` panics or aborts.
    #[test]
    fn a_join_too_long_is_an_error() {
        assert!(buffer_for([usize::MAX, 1]).is_err());
        assert!(buffer_for([usize::MAX / 2 + 1, usize::MAX / 2 + 1]).is_err());
        assert!(buffer_for([isize::MAX as usize + 1]).is_err());
        assert!(buffer_for([3, 0, 4]).unwrap().capacity() >= 7);
        assert_eq!(joined(&[b"ab", b"", b"c"]).unwrap(), b"abc");
        assert!(joined(&[]).unwrap().is_empty());
    }
}

#[cfg(feature = "p256")]
pub use ecdsa::p256;
#[cfg(feature = "p384")]
pub use ecdsa::p384;
#[cfg(feature = "p521")]
pub use ecdsa::p521;
