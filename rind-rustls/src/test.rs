#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
use wasm_bindgen_test::wasm_bindgen_test as test;

use super::*;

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

    // Only suites and signature algorithms have a different preference
    // order here, so compare those as sets.
    fn sorted<T: Ord>(items: impl IntoIterator<Item = T>) -> Vec<T> {
        let mut items = items.into_iter().collect::<Vec<_>>();
        items.sort();
        items
    }
    let suites = |suites: &[SupportedCipherSuite]| {
        sorted(suites.iter().map(|suite| u16::from(suite.suite())))
    };
    let groups = |groups: &[&dyn SupportedKxGroup]| {
        groups.iter().map(|group| group.name()).collect::<Vec<_>>()
    };
    // Each algorithm's key and signature identifiers.
    let ids = |algs: &[&dyn SignatureVerificationAlgorithm]| {
        sorted(algs.iter().map(|alg| {
            let (key, sig) = (alg.public_key_alg_id(), alg.signature_alg_id());
            (key.as_ref().to_vec(), sig.as_ref().to_vec())
        }))
    };

    assert_eq!(
        suites(DEFAULT_CIPHER_SUITES),
        suites(aws_lc_rs::DEFAULT_CIPHER_SUITES)
    );
    assert_eq!(
        suites(ALL_CIPHER_SUITES),
        suites(aws_lc_rs::ALL_CIPHER_SUITES)
    );

    let default = groups(DEFAULT_KX_GROUPS);
    let all = groups(ALL_KX_GROUPS);
    assert_eq!(default, groups(aws_lc_rs::DEFAULT_KX_GROUPS));
    assert_eq!(all, groups(aws_lc_rs::ALL_KX_GROUPS));
    // Pure ML-KEM stays last and out of the defaults.
    let pure_mlkem = [NamedGroup::MLKEM768, NamedGroup::MLKEM1024];
    assert!(all.ends_with(&pure_mlkem));
    assert!(default.iter().all(|group| !pure_mlkem.contains(group)));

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

#[test]
fn chacha20_first_reorders_every_suite() {
    let mut all = DEFAULT_CIPHER_SUITES.to_vec();
    let mut chacha20_first = CHACHA20_FIRST.to_vec();
    for suites in [&mut all, &mut chacha20_first] {
        suites.sort_by_key(|suite| u16::from(suite.suite()));
    }
    assert_eq!(all, chacha20_first);
}
