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

// `MultipartSigner` joins a message's parts, and a verifying key's SEC1
// encoding is boxed, as RustCrypto's are.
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
