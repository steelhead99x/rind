//! <h1 align="center">rind-rustls</h1>
//! <img width="40%" align="right" src="https://raw.githubusercontent.com/kixel-ai/rind/main/admin/logo.png">
//!
//! This crate provides an integration between [rustls](https://github.com/rustls/rustls) and [rind](https://github.com/kixel-ai/rind/), a fork of [Graviola](https://github.com/ctz/graviola/).
//!
//! Use it like:
//!
//! ```rust
//! rind_rustls::default_provider().install_default().unwrap();
//! ```
//!
//! And then use rustls as normal.
//!
//! Its API is rustls's `crypto::aws_lc_rs` provider's, item for item.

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

extern crate alloc;
// The module's QUIC packet keys lock a `std::sync::Mutex`; `fips` implies `std`.
#[cfg(any(test, feature = "fips"))]
extern crate std;

use alloc::sync::Arc;

use rustls::SignatureScheme;
use rustls::SupportedCipherSuite;
use rustls::crypto::{CryptoProvider, KeyProvider, SupportedKxGroup, WebPkiSupportedAlgorithms};
use rustls::pki_types::PrivateKeyDer;
use rustls::sign::SigningKey;
use zeroize::Zeroizing;

// rind-fips builds its module only for glibc Linux on x86_64 and aarch64. A
// build that succeeded elsewhere would offer a `fips` provider that runs
// nothing in a module.
#[cfg(all(
    feature = "fips",
    not(all(
        target_os = "linux",
        target_env = "gnu",
        target_endian = "little",
        target_pointer_width = "64",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))
))]
compile_error!(
    "rind-rustls's `fips` feature needs glibc Linux on little-endian x86_64 or aarch64, where rind-fips builds its module"
);

#[cfg(not(feature = "fips"))]
use rind as backend;
/// The crate whose digests, HMAC, and AES-GCM the provider runs: rind-fips's
/// module under `fips`, rind otherwise. Their APIs agree where this crate
/// uses them.
#[cfg(feature = "fips")]
use rind_fips as backend;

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
/// schemes.
/// It prefers ChaCha20-Poly1305 where rind runs AES without CPU instructions.
pub fn default_provider() -> CryptoProvider {
    // The module's AES-GCM is the same speed either way, so `fips` keeps one order.
    #[cfg(not(feature = "fips"))]
    let cipher_suites = if rind::cpu::has_aes_hardware() {
        DEFAULT_CIPHER_SUITES
    } else {
        CHACHA20_FIRST
    };
    #[cfg(feature = "fips")]
    let cipher_suites = DEFAULT_CIPHER_SUITES;
    CryptoProvider {
        cipher_suites: cipher_suites.to_vec(),
        kx_groups: DEFAULT_KX_GROUPS.to_vec(),
        signature_verification_algorithms: SUPPORTED_SIG_ALGS,
        secure_random: &Rind,
        key_provider: &Rind,
    }
}

/// The cipher suites [`default_provider`] offers, in its order where rind runs
/// AES on CPU instructions; elsewhere it puts ChaCha20-Poly1305 first.
#[cfg(not(feature = "fips"))]
pub static DEFAULT_CIPHER_SUITES: &[SupportedCipherSuite] = ALL_CIPHER_SUITES;

/// The cipher suites [`default_provider`] offers: only those that run in the
/// module, so TLS 1.3 AES-GCM alone, with no ChaCha20-Poly1305, as rustls's
/// aws-lc-rs provider does under its own `fips`, and no TLS 1.2 suite, which
/// the module cannot seal.
#[cfg(feature = "fips")]
pub static DEFAULT_CIPHER_SUITES: &[SupportedCipherSuite] = &[
    cipher_suite::TLS13_AES_128_GCM_SHA256,
    cipher_suite::TLS13_AES_256_GCM_SHA384,
];

/// Every cipher suite this crate supports, in preference order.
pub static ALL_CIPHER_SUITES: &[SupportedCipherSuite] = &[
    cipher_suite::TLS13_AES_128_GCM_SHA256,
    cipher_suite::TLS13_AES_256_GCM_SHA384,
    cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
];

/// [`DEFAULT_CIPHER_SUITES`] with ChaCha20-Poly1305 first, which outruns AES
/// without AES instructions.
#[cfg(not(feature = "fips"))]
static CHACHA20_FIRST: &[SupportedCipherSuite] = &[
    cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
    cipher_suite::TLS13_AES_128_GCM_SHA256,
    cipher_suite::TLS13_AES_256_GCM_SHA384,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
    #[cfg(feature = "tls12")]
    cipher_suite::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
];

/// The key exchange groups [`default_provider`] offers, in its order.
#[cfg(not(feature = "fips"))]
pub static DEFAULT_KX_GROUPS: &[&dyn SupportedKxGroup] = &[
    kx_group::X25519MLKEM768,
    kx_group::X25519,
    kx_group::SECP256R1,
    kx_group::SECP384R1,
];

/// The key exchange groups [`default_provider`] offers, in its order: none
/// that is bare X25519, which no module approves.
#[cfg(feature = "fips")]
pub static DEFAULT_KX_GROUPS: &[&dyn SupportedKxGroup] = &[
    kx_group::X25519MLKEM768,
    kx_group::SECP256R1,
    kx_group::SECP384R1,
];

/// Every key exchange group this crate supports, in preference order.
pub static ALL_KX_GROUPS: &[&dyn SupportedKxGroup] = &[
    kx_group::X25519MLKEM768,
    kx_group::SECP256R1MLKEM768,
    kx_group::X25519,
    kx_group::SECP256R1,
    kx_group::SECP384R1,
    kx_group::MLKEM768,
    kx_group::MLKEM1024,
];

/// Every signature verification algorithm this crate supports, in the order
/// [`default_provider`] verifies with them.
static SUPPORTED_SIG_ALGS: WebPkiSupportedAlgorithms = WebPkiSupportedAlgorithms {
    all: &[
        verify::ECDSA_P256_SHA512,
        verify::ECDSA_P256_SHA384,
        verify::ECDSA_P256_SHA256,
        verify::ECDSA_P384_SHA512,
        verify::ECDSA_P384_SHA384,
        verify::ECDSA_P384_SHA256,
        verify::ECDSA_P521_SHA512,
        verify::ECDSA_P521_SHA384,
        verify::ECDSA_P521_SHA256,
        verify::ED25519,
        verify::RSA_PSS_SHA512,
        verify::RSA_PSS_SHA384,
        verify::RSA_PSS_SHA256,
        verify::RSA_PKCS1_SHA512,
        verify::RSA_PKCS1_SHA384,
        verify::RSA_PKCS1_SHA256,
        verify::RSA_PKCS1_SHA512_ABSENT_PARAMS,
        verify::RSA_PKCS1_SHA384_ABSENT_PARAMS,
        verify::RSA_PKCS1_SHA256_ABSENT_PARAMS,
        verify::ML_DSA_44,
        verify::ML_DSA_65,
        verify::ML_DSA_87,
    ],
    // TLS 1.2 lets any curve sign with any of these hashes, so each lists
    // every curve; TLS 1.3 binds the curve and uses only the first.
    mapping: &[
        (
            SignatureScheme::ECDSA_NISTP256_SHA256,
            &[
                verify::ECDSA_P256_SHA256,
                verify::ECDSA_P384_SHA256,
                verify::ECDSA_P521_SHA256,
            ],
        ),
        (
            SignatureScheme::ECDSA_NISTP384_SHA384,
            &[
                verify::ECDSA_P384_SHA384,
                verify::ECDSA_P256_SHA384,
                verify::ECDSA_P521_SHA384,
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
        backend::rand::fill(bytes).map_err(|_| rustls::crypto::GetRandomFailed)
    }

    /// The module's DRBG under `fips`.
    fn fips(&self) -> bool {
        cfg!(feature = "fips")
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
mod tests {
    #[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
    use wasm_bindgen_test::wasm_bindgen_test as test;

    use super::*;

    // `fips` never offers ChaCha20-Poly1305: tests/fips.rs checks that.
    #[cfg(not(feature = "fips"))]
    #[test]
    fn prefers_chacha20_without_aes_hardware() {
        // CI runs armv7 on a CPU model with the crypto extension and one
        // without, and aarch64 and x86_64 with AES hardware and with it denied,
        // and names which, so both orders are checked.
        let expected = match cfg!(target_arch = "x86_64") {
            true => std::env::var_os("RIND_TEST_X86_AES_HARDWARE"),
            false => std::env::var_os("RIND_TEST_ARM_CRYPTO_EXT"),
        };
        if let Some(expected) = expected {
            assert_eq!(rind::cpu::has_aes_hardware(), expected == "1");
        }

        let expected = if rind::cpu::has_aes_hardware() {
            DEFAULT_CIPHER_SUITES
        } else {
            CHACHA20_FIRST
        };
        assert_eq!(default_provider().cipher_suites, expected);
    }

    // Everything rustls's aws-lc-rs provider offers, this crate offers too.
    // Tests build rustls with `tls12`, so its TLS 1.2 suites are there to
    // compare.
    // aws-lc-rs does not build for wasm.
    #[cfg(all(feature = "tls12", not(target_family = "wasm")))]
    #[test]
    fn aws_lc_rs_parity() {
        use std::vec::Vec;

        use rustls::NamedGroup;
        use rustls::crypto::aws_lc_rs;
        use rustls::pki_types::SignatureVerificationAlgorithm;
        use rustls::pki_types::alg_id;

        // Compared as sets. rind lists AES-128-GCM before AES-256-GCM,
        // post-quantum groups first, and SHA-512 before SHA-256, where
        // aws-lc-rs's default build does not, so a positional compare would
        // fail on differences this crate keeps on purpose.
        fn sorted<T: Ord>(items: impl IntoIterator<Item = T>) -> Vec<T> {
            let mut items = items.into_iter().collect::<Vec<_>>();
            items.sort();
            items
        }
        let suites = |suites: &[SupportedCipherSuite]| {
            sorted(suites.iter().map(|suite| u16::from(suite.suite())))
        };
        let groups = |groups: &[&dyn SupportedKxGroup]| {
            sorted(groups.iter().map(|group| u16::from(group.name())))
        };
        // Each algorithm's key and signature identifiers.
        let ids = |algs: &[&dyn SignatureVerificationAlgorithm]| {
            sorted(algs.iter().map(|alg| {
                let (key, sig) = (alg.public_key_alg_id(), alg.signature_alg_id());
                (key.as_ref().to_vec(), sig.as_ref().to_vec())
            }))
        };

        // `fips` drops what the module lacks from the defaults.
        if !cfg!(feature = "fips") {
            assert_eq!(
                suites(DEFAULT_CIPHER_SUITES),
                suites(aws_lc_rs::DEFAULT_CIPHER_SUITES)
            );
            assert_eq!(
                groups(DEFAULT_KX_GROUPS),
                groups(aws_lc_rs::DEFAULT_KX_GROUPS)
            );
        }
        assert_eq!(
            suites(ALL_CIPHER_SUITES),
            suites(aws_lc_rs::ALL_CIPHER_SUITES)
        );

        assert_eq!(groups(ALL_KX_GROUPS), groups(aws_lc_rs::ALL_KX_GROUPS));
        // Pure ML-KEM stays last, and out of the defaults, on both providers.
        // The sorted compare above would still pass if one of them moved.
        let pure_mlkem = [NamedGroup::MLKEM768, NamedGroup::MLKEM1024];
        for listed in [ALL_KX_GROUPS, aws_lc_rs::ALL_KX_GROUPS] {
            let tail = listed[listed.len() - pure_mlkem.len()..]
                .iter()
                .map(|group| group.name())
                .collect::<Vec<_>>();
            assert_eq!(tail, pure_mlkem);
        }
        for listed in [DEFAULT_KX_GROUPS, aws_lc_rs::DEFAULT_KX_GROUPS] {
            assert!(
                listed
                    .iter()
                    .all(|group| !pure_mlkem.contains(&group.name()))
            );
        }

        let ours = default_provider().signature_verification_algorithms;
        let theirs = aws_lc_rs::default_provider().signature_verification_algorithms;
        assert_eq!(ids(ours.all), ids(theirs.all));

        let hpke_suites = |suites: &[&dyn rustls::crypto::hpke::Hpke]| {
            suites.iter().map(|suite| suite.suite()).collect::<Vec<_>>()
        };
        assert_eq!(
            hpke_suites(hpke::ALL_SUPPORTED_SUITES),
            hpke_suites(aws_lc_rs::hpke::ALL_SUPPORTED_SUITES)
        );

        // Each scheme verifies with the same algorithms, the first for the
        // scheme's own curve, which is the only one TLS 1.3 uses.
        assert_eq!(ours.mapping.len(), theirs.mapping.len());
        for (scheme, theirs) in theirs.mapping {
            let (_, ours) = ours
                .mapping
                .iter()
                .find(|(ours, _)| ours == scheme)
                .unwrap();
            assert_eq!(ids(&ours[..1]), ids(&theirs[..1]), "{scheme:?}");
            assert_eq!(ids(ours), ids(theirs), "{scheme:?}");
        }

        // ML-DSA is last in `all` and in `mapping`, in this order, on both.
        let ml_dsa_ids = [alg_id::ML_DSA_44, alg_id::ML_DSA_65, alg_id::ML_DSA_87];
        let ml_dsa_schemes = [
            SignatureScheme::ML_DSA_44,
            SignatureScheme::ML_DSA_65,
            SignatureScheme::ML_DSA_87,
        ];
        for algs in [ours, theirs] {
            let id_tail = algs.all[algs.all.len() - ml_dsa_ids.len()..]
                .iter()
                .map(|alg| alg.public_key_alg_id())
                .collect::<Vec<_>>();
            assert_eq!(id_tail, ml_dsa_ids);
            let scheme_tail = algs.mapping[algs.mapping.len() - ml_dsa_schemes.len()..]
                .iter()
                .map(|(scheme, _)| *scheme)
                .collect::<Vec<_>>();
            assert_eq!(scheme_tail, ml_dsa_schemes);
        }
    }

    // Every public item of rustls's aws-lc-rs provider, doc-hidden ones
    // included, has the same name and type here. This fails to compile on a
    // divergence.
    // aws-lc-rs does not build for wasm.
    #[cfg(all(feature = "std", feature = "tls12", not(target_family = "wasm")))]
    #[test]
    fn aws_lc_rs_items() {
        use rustls::crypto::aws_lc_rs as theirs;

        // An array coerces its fn items to one fn pointer, or fails.
        macro_rules! same {
            ($($($name:ident)::+),* $(,)?) => {
                $(let _ = [crate::$($name)::+, theirs::$($name)::+];)*
            };
        }
        same!(
            default_provider,
            DEFAULT_CIPHER_SUITES,
            ALL_CIPHER_SUITES,
            DEFAULT_KX_GROUPS,
            ALL_KX_GROUPS,
            cipher_suite::TLS13_AES_128_GCM_SHA256,
            cipher_suite::TLS13_AES_256_GCM_SHA384,
            cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
            cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
            cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
            cipher_suite::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
            cipher_suite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
            cipher_suite::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
            cipher_suite::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
            kx_group::X25519,
            kx_group::SECP256R1,
            kx_group::SECP384R1,
            kx_group::X25519MLKEM768,
            kx_group::SECP256R1MLKEM768,
            kx_group::MLKEM768,
            kx_group::MLKEM1024,
            sign::any_supported_type,
            sign::any_ecdsa_type,
            sign::any_eddsa_type,
            Ticketer::new,
        );
        let _ = (Ticketer {}, theirs::Ticketer {});

        macro_rules! same_hpke {
            ($($name:ident),* $(,)?) => {
                $(let _: [&dyn rustls::crypto::hpke::Hpke; 2] = [hpke::$name, theirs::hpke::$name];)*
            };
        }
        same_hpke!(
            DH_KEM_P256_HKDF_SHA256_AES_128,
            DH_KEM_P256_HKDF_SHA256_AES_256,
            DH_KEM_P256_HKDF_SHA256_CHACHA20_POLY1305,
            DH_KEM_P384_HKDF_SHA384_AES_128,
            DH_KEM_P384_HKDF_SHA384_AES_256,
            DH_KEM_P384_HKDF_SHA384_CHACHA20_POLY1305,
            DH_KEM_P521_HKDF_SHA512_AES_128,
            DH_KEM_P521_HKDF_SHA512_AES_256,
            DH_KEM_P521_HKDF_SHA512_CHACHA20_POLY1305,
            DH_KEM_X25519_HKDF_SHA256_AES_128,
            DH_KEM_X25519_HKDF_SHA256_AES_256,
            DH_KEM_X25519_HKDF_SHA256_CHACHA20_POLY1305,
        );
        let _: [&[&dyn rustls::crypto::hpke::Hpke]; 2] = [
            hpke::ALL_SUPPORTED_SUITES,
            theirs::hpke::ALL_SUPPORTED_SUITES,
        ];

        fn rsa_signing_key<K: SigningKey + std::fmt::Debug>(
            _: fn(&PrivateKeyDer<'_>) -> Result<K, rustls::Error>,
        ) {
        }
        rsa_signing_key(sign::RsaSigningKey::new);
        rsa_signing_key(theirs::sign::RsaSigningKey::new);
    }

    #[cfg(not(feature = "fips"))]
    #[test]
    fn chacha20_first_reorders_every_suite() {
        let mut all = DEFAULT_CIPHER_SUITES.to_vec();
        let mut chacha20_first = CHACHA20_FIRST.to_vec();
        for suites in [&mut all, &mut chacha20_first] {
            suites.sort_by_key(|suite| u16::from(suite.suite()));
        }
        assert_eq!(all, chacha20_first);
    }
}
