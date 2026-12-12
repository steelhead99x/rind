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

// `MultipartSigner` joins an Ed25519 or RSA message's parts, and a verifying
// key's SEC1 encoding is boxed, as RustCrypto's are.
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

#[cfg(feature = "p256")]
pub use ecdsa::p256;
#[cfg(feature = "p384")]
pub use ecdsa::p384;
#[cfg(feature = "p521")]
pub use ecdsa::p521;

/// A multipart message's parts joined into one buffer, for Ed25519 and RSA,
/// which rind takes only as one slice: a length past `isize::MAX` or an
/// allocation that fails is an error, not a panic or an abort.
#[cfg(any(feature = "ed25519", feature = "rsa"))]
fn concat(msg: &[&[u8]]) -> Result<alloc::vec::Vec<u8>, signature::Error> {
    let len = joined_len(msg.iter().map(|part| part.len())).ok_or_else(signature::Error::new)?;
    let mut joined = alloc::vec::Vec::new();
    joined
        .try_reserve_exact(len)
        .map_err(|_| signature::Error::new())?;
    for part in msg {
        joined.extend_from_slice(part);
    }
    Ok(joined)
}

/// The sum of the parts' lengths, `None` past `usize::MAX`.
#[cfg(any(feature = "ed25519", feature = "rsa"))]
fn joined_len(lens: impl IntoIterator<Item = usize>) -> Option<usize> {
    lens.into_iter().try_fold(0usize, usize::checked_add)
}

#[cfg(all(test, any(feature = "ed25519", feature = "rsa")))]
mod tests {
    // Real slices cannot sum past `usize::MAX` on a 64-bit host, so the
    // overflow is checked on the lengths alone.
    #[test]
    fn joined_len_refuses_overflow() {
        assert_eq!(super::joined_len([]), Some(0));
        assert_eq!(super::joined_len([3, 0, 4]), Some(7));
        assert_eq!(super::joined_len([usize::MAX, 0]), Some(usize::MAX));
        assert_eq!(super::joined_len([usize::MAX, 1]), None);
        assert_eq!(super::joined_len([usize::MAX / 2 + 1; 2]), None);
    }

    #[test]
    fn concat_joins_in_order() {
        assert_eq!(super::concat(&[]).unwrap(), b"");
        assert_eq!(super::concat(&[b"", b"ab", b"", b"c"]).unwrap(), b"abc");
    }
}
