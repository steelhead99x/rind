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
use dimpl::crypto::CryptoProvider;

mod digest;
mod kx;
mod sign;
mod spki;
mod suite;

/// Returns a dimpl [`CryptoProvider`] backed by rind.
///
/// It negotiates DTLS 1.2 ECDHE-ECDSA and DTLS 1.3 with AES-128-GCM,
/// AES-256-GCM, and ChaCha20-Poly1305, over X25519, P-256, and P-384, and
/// signs with ECDSA P-256 or P-384 keys in PKCS#8 or SEC1, as DER or PEM. It prefers
/// ChaCha20-Poly1305 where rind runs AES without CPU instructions.
pub fn default_provider() -> CryptoProvider {
    let (cipher_suites, dtls13_cipher_suites) = if rind::cpu::has_aes_hardware() {
        (suite::DTLS12, suite::DTLS13)
    } else {
        (suite::DTLS12_CHACHA20_FIRST, suite::DTLS13_CHACHA20_FIRST)
    };
    CryptoProvider {
        kx_groups: kx::ALL,
        signature_verification: &sign::VERIFIER,
        key_provider: &sign::KEYS,
        secure_random: &digest::RANDOM,
        hash_provider: &digest::HASH,
        hmac_provider: &digest::HMAC,
        cipher_suites,
        dtls13_cipher_suites,
    }
}
