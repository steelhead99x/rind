#![doc = include_str!("../README.md")]
#![no_std]
#![cfg_attr(docsrs, feature(doc_cfg))]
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

extern crate alloc;
#[cfg(test)]
extern crate std;

use alloc::sync::Arc;

use rustls::SignatureScheme;
use rustls::SupportedCipherSuite;
use rustls::crypto::{CryptoProvider, KeyProvider, SupportedKxGroup, WebPkiSupportedAlgorithms};
use rustls::pki_types::PrivateKeyDer;
use rustls::sign::SigningKey;
use zeroize::Zeroizing;

mod aead;
mod hash;
mod hmac;
mod quic;
mod verify;

/// Every cipher suite this crate supports.
pub mod cipher_suite;

/// Every HPKE suite this crate supports, for Encrypted Client Hello.
pub mod hpke;

/// Every key exchange group this crate supports.
pub mod kx_group;

/// Loading software keys to sign with.
pub mod sign;

#[cfg(feature = "std")]
mod ticketer;
#[cfg(feature = "std")]
pub use ticketer::Ticketer;

/// Returns a rustls [`CryptoProvider`] using cryptography from rind.
///
/// This offers the same cipher suites and key exchange groups as the rustls
/// aws-lc-rs provider's defaults, and verifies and signs the same signature
/// schemes, all in the same order on every CPU.
pub fn default_provider() -> CryptoProvider {
    CryptoProvider {
        cipher_suites: DEFAULT_CIPHER_SUITES.to_vec(),
        kx_groups: DEFAULT_KX_GROUPS.to_vec(),
        signature_verification_algorithms: SUPPORTED_SIG_ALGS,
        secure_random: &Rind,
        key_provider: &Rind,
    }
}

/// The cipher suites [`default_provider`] offers, in its order.
pub static DEFAULT_CIPHER_SUITES: &[SupportedCipherSuite] = ALL_CIPHER_SUITES;

/// Every cipher suite this crate supports, in preference order.
pub static ALL_CIPHER_SUITES: &[SupportedCipherSuite] = &[
    cipher_suite::TLS13_AES_256_GCM_SHA384,
    cipher_suite::TLS13_AES_128_GCM_SHA256,
    cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
];

/// The key exchange groups [`default_provider`] offers, in its order.
pub static DEFAULT_KX_GROUPS: &[&dyn SupportedKxGroup] = &[
    kx_group::X25519MLKEM768,
    kx_group::SECP384R1,
    kx_group::X25519,
    kx_group::SECP256R1,
];

/// Every key exchange group this crate supports, in preference order.
pub static ALL_KX_GROUPS: &[&dyn SupportedKxGroup] = &[
    kx_group::X25519MLKEM768,
    kx_group::SECP256R1MLKEM768,
    kx_group::SECP384R1MLKEM1024,
    kx_group::SECP384R1,
    kx_group::X25519,
    kx_group::SECP256R1,
    kx_group::MLKEM768,
    kx_group::MLKEM1024,
];

/// Every signature verification algorithm this crate supports, in the order of
/// rustls's aws-lc-rs provider, whose `mapping` order a ClientHello offers.
static SUPPORTED_SIG_ALGS: WebPkiSupportedAlgorithms = WebPkiSupportedAlgorithms {
    all: &[
        verify::ECDSA_P256_SHA256,
        verify::ECDSA_P256_SHA384,
        verify::ECDSA_P256_SHA512,
        verify::ECDSA_P384_SHA256,
        verify::ECDSA_P384_SHA384,
        verify::ECDSA_P384_SHA512,
        verify::ECDSA_P521_SHA256,
        verify::ECDSA_P521_SHA384,
        verify::ECDSA_P521_SHA512,
        verify::ED25519,
        verify::RSA_PSS_SHA256,
        verify::RSA_PSS_SHA384,
        verify::RSA_PSS_SHA512,
        verify::RSA_PKCS1_SHA256,
        verify::RSA_PKCS1_SHA384,
        verify::RSA_PKCS1_SHA512,
        verify::RSA_PKCS1_SHA256_ABSENT_PARAMS,
        verify::RSA_PKCS1_SHA384_ABSENT_PARAMS,
        verify::RSA_PKCS1_SHA512_ABSENT_PARAMS,
        verify::ML_DSA_44,
        verify::ML_DSA_65,
        verify::ML_DSA_87,
    ],
    // TLS 1.2 lets any curve sign with any of these hashes, so each lists
    // every curve; TLS 1.3 binds the curve and uses only the first.
    mapping: &[
        (
            SignatureScheme::ECDSA_NISTP384_SHA384,
            &[
                verify::ECDSA_P384_SHA384,
                verify::ECDSA_P256_SHA384,
                verify::ECDSA_P521_SHA384,
            ],
        ),
        (
            SignatureScheme::ECDSA_NISTP256_SHA256,
            &[
                verify::ECDSA_P256_SHA256,
                verify::ECDSA_P384_SHA256,
                verify::ECDSA_P521_SHA256,
            ],
        ),
        (
            SignatureScheme::ECDSA_NISTP521_SHA512,
            &[
                verify::ECDSA_P521_SHA512,
                verify::ECDSA_P384_SHA512,
                verify::ECDSA_P256_SHA512,
            ],
        ),
        (SignatureScheme::ED25519, &[verify::ED25519]),
        (SignatureScheme::RSA_PSS_SHA512, &[verify::RSA_PSS_SHA512]),
        (SignatureScheme::RSA_PSS_SHA384, &[verify::RSA_PSS_SHA384]),
        (SignatureScheme::RSA_PSS_SHA256, &[verify::RSA_PSS_SHA256]),
        (
            SignatureScheme::RSA_PKCS1_SHA512,
            &[verify::RSA_PKCS1_SHA512],
        ),
        (
            SignatureScheme::RSA_PKCS1_SHA384,
            &[verify::RSA_PKCS1_SHA384],
        ),
        (
            SignatureScheme::RSA_PKCS1_SHA256,
            &[verify::RSA_PKCS1_SHA256],
        ),
        (SignatureScheme::ML_DSA_44, &[verify::ML_DSA_44]),
        (SignatureScheme::ML_DSA_65, &[verify::ML_DSA_65]),
        (SignatureScheme::ML_DSA_87, &[verify::ML_DSA_87]),
    ],
};

#[derive(Debug)]
struct Rind;

impl rustls::crypto::SecureRandom for Rind {
    fn fill(&self, bytes: &mut [u8]) -> Result<(), rustls::crypto::GetRandomFailed> {
        rind::rand::fill(bytes).map_err(|_| rustls::crypto::GetRandomFailed)
    }
}

impl KeyProvider for Rind {
    fn load_private_key(
        &self,
        key_der: PrivateKeyDer<'static>,
    ) -> Result<Arc<dyn SigningKey>, rustls::Error> {
        // Owned DER is wiped on drop, loaded or not, as aws-lc-rs's provider does.
        let key_der = Zeroizing::new(key_der);
        sign::any_supported_type(&key_der)
    }
}

#[cfg(test)]
mod test;
