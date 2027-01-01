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
use str0m::crypto::CryptoProvider;

mod dtls;
mod hash;
mod srtp;

/// Returns a str0m [`CryptoProvider`] backed by rind.
///
/// It protects SRTP with AES-128-CM-HMAC-SHA1-80, AEAD-AES-128-GCM, and
/// AEAD-AES-256-GCM, signs STUN with HMAC-SHA1, hashes certificate
/// fingerprints with SHA-1 and SHA-256, and runs DTLS 1.2 and 1.3 through
/// dimpl on rind-dimpl with a self-signed ECDSA P-256 certificate.
pub fn default_provider() -> CryptoProvider {
    CryptoProvider {
        srtp_provider: &srtp::SRTP,
        sha1_hmac_provider: &hash::SHA1_HMAC,
        sha1_provider: &hash::SHA1,
        sha256_provider: &hash::SHA256,
        dtls_provider: &dtls::DTLS,
    }
}

/// Returns the dimpl [`CryptoProvider`](dimpl::crypto::CryptoProvider) that
/// DTLS runs on, for callers that build their own `dimpl::Config`.
pub fn dimpl_crypto_provider() -> dimpl::crypto::CryptoProvider {
    rind_dimpl::default_provider()
}
