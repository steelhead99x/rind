// Copyright 2017 Brian Smith.
// SPDX-License-Identifier: ISC
// Modifications copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

use std::collections::HashSet;

use aws_lc_rs::digest::{SHA1_FOR_LEGACY_USE_ONLY, SHA256, SHA384, SHA512};
use aws_lc_rs::encoding::{AsDer, Pkcs8V1Der, PublicKeyX509Der};
use aws_lc_rs::rand::SystemRandom;
use aws_lc_rs::rsa::{
    EncryptionAlgorithmId, KeyPairComponents as RsaKeyPairComponents, KeySize, OAEP_SHA1_MGF1SHA1,
    OAEP_SHA256_MGF1SHA256, OAEP_SHA384_MGF1SHA384, OAEP_SHA512_MGF1SHA512,
    OaepPrivateDecryptingKey, OaepPublicEncryptingKey, PrivateDecryptingKey, PublicEncryptingKey,
};
use aws_lc_rs::signature::{
    KeyPair, ParsedPublicKey, RsaKeyPair, RsaParameters, RsaPublicKeyComponents,
    RsaSubjectPublicKey, UnparsedPublicKey,
};
use aws_lc_rs::{digest, rand, signature};

use crate::test::to_hex_upper;
use crate::{test, test_file};

#[test]
fn rsa_traits() {
    test::compile_time_assert_send::<RsaKeyPair>();
    test::compile_time_assert_sync::<RsaKeyPair>();
    test::compile_time_assert_clone::<RsaKeyPair>();
    test::compile_time_assert_send::<RsaSubjectPublicKey>();
    test::compile_time_assert_sync::<RsaSubjectPublicKey>();
    test::compile_time_assert_send::<RsaPublicKeyComponents<&[u8]>>();
    test::compile_time_assert_sync::<RsaPublicKeyComponents<&[u8]>>();
    test::compile_time_assert_send::<RsaPublicKeyComponents<Vec<u8>>>();
    test::compile_time_assert_sync::<RsaPublicKeyComponents<Vec<u8>>>();

    // Hazmat encryption types
    test::compile_time_assert_send::<PrivateDecryptingKey>();
    test::compile_time_assert_sync::<PrivateDecryptingKey>();
    test::compile_time_assert_send::<PublicEncryptingKey>();
    test::compile_time_assert_sync::<PublicEncryptingKey>();
    test::compile_time_assert_send::<OaepPrivateDecryptingKey>();
    test::compile_time_assert_sync::<OaepPrivateDecryptingKey>();
    test::compile_time_assert_send::<OaepPublicEncryptingKey>();
    test::compile_time_assert_sync::<OaepPublicEncryptingKey>();

    test::compile_time_assert_eq::<RsaParameters>();
}

#[test]
fn rsa_parameters_equality() {
    let all = [
        &signature::RSA_PKCS1_1024_8192_SHA1_FOR_LEGACY_USE_ONLY,
        &signature::RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY,
        &signature::RSA_PKCS1_1024_8192_SHA512_FOR_LEGACY_USE_ONLY,
        &signature::RSA_PKCS1_2048_8192_SHA1_FOR_LEGACY_USE_ONLY,
        &signature::RSA_PKCS1_2048_8192_SHA256,
        &signature::RSA_PKCS1_2048_8192_SHA384,
        &signature::RSA_PKCS1_2048_8192_SHA512,
        &signature::RSA_PKCS1_3072_8192_SHA384,
        &signature::RSA_PSS_2048_8192_SHA256,
        &signature::RSA_PSS_2048_8192_SHA384,
        &signature::RSA_PSS_2048_8192_SHA512,
    ];

    // Every algorithm equals itself, and no two distinct algorithms compare
    // equal.
    for (i, a) in all.iter().enumerate() {
        for (j, b) in all.iter().enumerate() {
            if i == j {
                assert_eq!(a, b, "params compared unequal to itself: {a:?}");
            } else {
                assert_ne!(a, b, "distinct params compared equal: {a:?} vs {b:?}");
            }
        }
    }

    // Each field participates in the comparison.

    // Same digest and modulus range, different padding.
    assert_ne!(
        &signature::RSA_PKCS1_2048_8192_SHA256,
        &signature::RSA_PSS_2048_8192_SHA256
    );

    // Same digest and padding, different modulus range.
    assert_ne!(
        &signature::RSA_PKCS1_2048_8192_SHA256,
        &signature::RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY
    );

    // Same padding and modulus range, different digest.
    assert_ne!(
        &signature::RSA_PKCS1_2048_8192_SHA384,
        &signature::RSA_PKCS1_2048_8192_SHA512
    );
}

#[test]
fn rsa_key_pair_clone() {
    const PRIVATE_KEY: &[u8] = include_bytes!("data/rsa_test_private_key_2048.p8");
    const MESSAGE: &[u8] = b"hello, world";

    let rng = rand::SystemRandom::new();
    let key_pair = RsaKeyPair::from_pkcs8(PRIVATE_KEY).unwrap();
    let cloned = key_pair.clone();
    assert_eq!(key_pair.public_key().as_ref(), cloned.public_key().as_ref());
    let public_key = cloned.public_key().as_ref().to_vec();

    // The clone must remain usable after the original is dropped.
    drop(key_pair);

    let mut sig = vec![0; cloned.public_modulus_len()];
    cloned
        .sign(&signature::RSA_PKCS1_SHA256, &rng, MESSAGE, &mut sig)
        .unwrap();
    UnparsedPublicKey::new(&signature::RSA_PKCS1_2048_8192_SHA256, &public_key)
        .verify(MESSAGE, &sig)
        .unwrap();
}

#[test]
fn rsa_from_pkcs8_test() {
    let mut odd_keys = 0;
    test::run(
        test_file!("data/rsa_from_pkcs8_tests.txt"),
        |section, test_case| {
            assert_eq!(section, "");

            let input = test_case.consume_bytes("Input");
            let error = test_case.consume_optional_string("Error");

            // rind-aws-lc-rs: with `fips`, the module holds only keys of an
            // even number of bits, from 2048 to 8192: the vectors of 2049 and
            // 2303 bits are refused, and every other valid one loads.
            // Only valid vectors parse, so only they are measured.
            let odd = error.is_none() && pkcs8_modulus_bits(&input) % 2 == 1;
            odd_keys += usize::from(odd);
            let module_refuses = cfg!(feature = "fips") && odd;
            match (RsaKeyPair::from_pkcs8(&input), error) {
                (Ok(_), None) => assert!(!module_refuses, "loaded an odd-length key under fips"),
                (Err(_), None) if module_refuses => (),
                (Err(e), None) => panic!("Failed with error \"{e}\", but expected to succeed"),
                (Ok(_), Some(e)) => panic!("Succeeded, but expected error \"{e}\""),
                // rind-aws-lc-rs: only that the key is refused, since a
                // `KeyRejected` from rind's own checks gives rind's reason.
                (Err(_), Some(_)) => (),
            }

            Ok(())
        },
    );
    assert_eq!(odd_keys, 2, "the 2049-bit and 2303-bit vectors");
}

/// The bit length of the modulus of a PKCS#8 RSA private key.
fn pkcs8_modulus_bits(pkcs8: &[u8]) -> usize {
    // One DER element: its tag, its contents, and what follows it.
    fn element(der: &[u8]) -> (u8, &[u8], &[u8]) {
        let (len, header) = match der[1] {
            n if n < 0x80 => (usize::from(n), 2),
            n => {
                let count = usize::from(n & 0x7f);
                let len = der[2..2 + count]
                    .iter()
                    .fold(0, |len, &b| len << 8 | usize::from(b));
                (len, 2 + count)
            }
        };
        (der[0], &der[header..header + len], &der[header + len..])
    }
    let (_, info, _) = element(pkcs8);
    let (_, _, info) = element(info); // version
    let (_, _, info) = element(info); // algorithm
    let (tag, key, _) = element(info);
    assert_eq!(tag, 0x04, "privateKey is an OCTET STRING");
    let (_, key, _) = element(key);
    let (_, _, key) = element(key); // version
    let (tag, modulus, _) = element(key);
    assert_eq!(tag, 0x02, "the modulus is an INTEGER");
    let modulus = &modulus[modulus.iter().take_while(|&&b| b == 0).count()..];
    modulus.len() * 8 - modulus[0].leading_zeros() as usize
}

#[test]
fn test_signature_rsa_pkcs1_sign() {
    let rng = rand::SystemRandom::new();
    // Under `disable_slow_tests`, one representative vector per digest is
    // enough to exercise the signing path for MSan.  The `Fail-Invalid-Key`
    // early-return above still runs on every vector, so input-validation
    // coverage is preserved.
    let mut signed_digests = HashSet::new();
    test::run(
        test_file!("data/rsa_pkcs1_sign_tests.txt"),
        |section, test_case| {
            assert_eq!(section, "");
            let digest_name = test_case.consume_string("Digest");
            let (alg, verification_alg, _digest_alg) = match digest_name.as_ref() {
                "SHA256" => (
                    &signature::RSA_PKCS1_SHA256,
                    &signature::RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY,
                    &SHA256,
                ),
                "SHA384" => (
                    &signature::RSA_PKCS1_SHA384,
                    &signature::RSA_PKCS1_2048_8192_SHA384,
                    &SHA384,
                ),
                "SHA512" => (
                    &signature::RSA_PKCS1_SHA512,
                    &signature::RSA_PKCS1_1024_8192_SHA512_FOR_LEGACY_USE_ONLY,
                    &SHA512,
                ),
                _ => panic!("Unsupported digest: {digest_name}"),
            };

            let private_key = test_case.consume_bytes("Key");
            let debug_msg = format!("Key = {}", test::to_hex(&private_key));
            let msg = test_case.consume_bytes("Msg");
            let expected = test_case.consume_bytes("Sig");
            let result = test_case.consume_string("Result");

            let key_pair = RsaKeyPair::from_der(&private_key);
            if result == "Fail-Invalid-Key" {
                assert!(key_pair.is_err(), "{}", &debug_msg);
                return Ok(());
            }
            if cfg!(disable_slow_tests) && !signed_digests.insert(digest_name) {
                return Ok(());
            }
            let key_pair = key_pair.expect(&debug_msg);
            let public_key = key_pair.public_key();
            {
                let upk = UnparsedPublicKey::new(verification_alg, public_key.as_ref());
                assert_eq!(public_key.as_ref(), upk.as_ref());

                let mut actual = vec![0u8; key_pair.public_modulus_len()];
                key_pair
                    .sign(alg, &rng, &msg, actual.as_mut_slice())
                    .expect(&debug_msg);
                assert_eq!(actual.as_slice() == &expected[..], result == "Pass");
                assert!(upk.verify(&msg, actual.as_slice()).is_ok());

                // rind-aws-lc-rs: rind offers no `RsaKeyPair::sign_digest`.
            }

            {
                let ppk = ParsedPublicKey::new(verification_alg, public_key.as_ref()).unwrap();
                assert_eq!(public_key.as_ref(), ppk.as_ref());

                let mut actual = vec![0u8; key_pair.public_modulus_len()];
                key_pair
                    .sign(alg, &rng, &msg, actual.as_mut_slice())
                    .expect(&debug_msg);
                assert_eq!(actual.as_slice() == &expected[..], result == "Pass");
                assert!(ppk.verify_sig(&msg, actual.as_slice()).is_ok());

                // rind-aws-lc-rs: rind offers no `RsaKeyPair::sign_digest`.
            }

            Ok(())
        },
    );
}

#[test]
fn test_signature_rsa_pss_sign() {
    // Under `disable_slow_tests`, one representative vector per digest is
    // enough to exercise the signing path for MSan.
    let mut signed_digests = HashSet::new();
    test::run(
        test_file!("data/rsa_pss_sign_tests.txt"),
        |section, test_case| {
            assert_eq!(section, "");

            let digest_name = test_case.consume_string("Digest");
            let (encoding, verification_alg, _digest_alg) = match digest_name.as_ref() {
                "SHA256" => (
                    &signature::RSA_PSS_SHA256,
                    &signature::RSA_PSS_2048_8192_SHA256,
                    &SHA256,
                ),
                "SHA384" => (
                    &signature::RSA_PSS_SHA384,
                    &signature::RSA_PSS_2048_8192_SHA384,
                    &SHA384,
                ),
                "SHA512" => (
                    &signature::RSA_PSS_SHA512,
                    &signature::RSA_PSS_2048_8192_SHA512,
                    &SHA512,
                ),
                _ => panic!("Unsupported digest: {digest_name}"),
            };

            let result = test_case.consume_string("Result");
            let private_key = test_case.consume_bytes("Key");
            let key_pair = RsaKeyPair::from_der(&private_key);
            if key_pair.is_err() && result == "Fail-Invalid-Key" {
                return Ok(());
            }
            let msg = test_case.consume_bytes("Msg");
            if cfg!(disable_slow_tests) && !signed_digests.insert(digest_name) {
                return Ok(());
            }
            let key_pair = key_pair.unwrap();
            let public_key = key_pair.public_key();
            let rng = SystemRandom::new();

            {
                let upk = UnparsedPublicKey::new(verification_alg, public_key.as_ref());
                let mut actual = vec![0u8; key_pair.public_modulus_len()];

                key_pair.sign(encoding, &rng, &msg, actual.as_mut_slice())?;
                upk.verify(&msg, actual.as_slice())?;

                // rind-aws-lc-rs: rind offers no `RsaKeyPair::sign_digest`.
            }

            {
                let ppk = ParsedPublicKey::new(verification_alg, public_key.as_ref()).unwrap();
                let mut actual = vec![0u8; key_pair.public_modulus_len()];

                key_pair.sign(encoding, &rng, &msg, actual.as_mut_slice())?;
                ppk.verify_sig(&msg, actual.as_slice())?;

                // rind-aws-lc-rs: rind offers no `RsaKeyPair::sign_digest`.
            }

            Ok(())
        },
    );
}

#[test]
fn test_signature_rsa_pkcs1_verify() {
    let sha1_params = &[
        &signature::RSA_PKCS1_1024_8192_SHA1_FOR_LEGACY_USE_ONLY,
        &signature::RSA_PKCS1_2048_8192_SHA1_FOR_LEGACY_USE_ONLY,
    ];
    let sha256_params = &[
        &signature::RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY,
        &signature::RSA_PKCS1_2048_8192_SHA256,
    ];
    let sha384_params = &[
        &signature::RSA_PKCS1_2048_8192_SHA384,
        &signature::RSA_PKCS1_3072_8192_SHA384,
    ];
    let sha512_params = &[
        &signature::RSA_PKCS1_1024_8192_SHA512_FOR_LEGACY_USE_ONLY,
        &signature::RSA_PKCS1_2048_8192_SHA512,
    ];
    test::run(
        test_file!("data/rsa_pkcs1_verify_tests.txt"),
        |section, test_case| {
            assert_eq!(section, "");

            let digest_name = test_case.consume_string("Digest");
            let (params, digest_alg) = match digest_name.as_ref() {
                "SHA1" => (sha1_params, &SHA1_FOR_LEGACY_USE_ONLY),
                "SHA256" => (sha256_params, &SHA256),
                "SHA384" => (sha384_params, &SHA384),
                "SHA512" => (sha512_params, &SHA512),
                _ => panic!("Unsupported digest: {digest_name}"),
            };
            let public_key = test_case.consume_bytes("Key");
            let msg = test_case.consume_bytes("Msg");
            let sig = test_case.consume_bytes("Sig");
            let is_valid = test_case.consume_string("Result") == "P";

            let key_bits = RsaParameters::public_modulus_len(&public_key);
            if key_bits.is_err() {
                assert!(!is_valid);
                return Ok(());
            }
            let key_bits = key_bits.unwrap();

            for &alg in params {
                let width_ok = key_bits >= alg.min_modulus_len();
                let width_ok = width_ok && key_bits <= alg.max_modulus_len();
                let upk = UnparsedPublicKey::new(alg, &public_key);
                let actual_result = upk.verify(&msg, &sig);
                assert_eq!(actual_result.is_ok(), is_valid && width_ok);

                // rind-aws-lc-rs: rind verifies RSA only over a message it
                // hashes itself.
                let digest = digest::digest(digest_alg, &msg);
                let actual_digest_result = upk.verify_digest(&digest, &sig);
                assert!(actual_digest_result.is_err());
            }

            Ok(())
        },
    );
}

#[test]
fn test_signature_rsa_pss_verify() {
    test::run(
        test_file!("data/rsa_pss_verify_tests.txt"),
        |section, test_case| {
            assert_eq!(section, "");

            let digest_name = test_case.consume_string("Digest");
            let (alg, digest_alg) = match digest_name.as_ref() {
                "SHA256" => (&signature::RSA_PSS_2048_8192_SHA256, &SHA256),
                "SHA384" => (&signature::RSA_PSS_2048_8192_SHA384, &SHA384),
                "SHA512" => (&signature::RSA_PSS_2048_8192_SHA512, &SHA512),
                _ => panic!("Unsupported digest: {digest_name}"),
            };

            let public_key = test_case.consume_bytes("Key");
            let msg = test_case.consume_bytes("Msg");
            let sig = test_case.consume_bytes("Sig");
            let is_valid = test_case.consume_string("Result") == "P";

            let upk = UnparsedPublicKey::new(alg, &public_key);

            let actual_result = upk.verify(&msg, &sig);
            assert_eq!(actual_result.is_ok(), is_valid);

            // rind-aws-lc-rs: rind verifies RSA only over a message it hashes
            // itself.
            let digest = digest::digest(digest_alg, &msg);
            let actual_digest_result = upk.verify_digest(&digest, &sig);
            assert!(actual_digest_result.is_err());

            Ok(())
        },
    );
}

// Test for `primitive::verify()`. Read public key parts from a file
// and use them to verify a signature.
#[test]
fn test_signature_rsa_primitive_verification() {
    test::run(
        test_file!("data/rsa_primitive_verify_tests.txt"),
        |section, test_case| {
            assert_eq!(section, "");
            let n = test_case.consume_bytes("n");
            let e = test_case.consume_bytes("e");
            let msg = test_case.consume_bytes("Msg");
            let sig = test_case.consume_bytes("Sig");
            let expected = test_case.consume_string("Result");
            let public_key = RsaPublicKeyComponents { n: &n, e: &e };
            let result = public_key.verify(&signature::RSA_PKCS1_2048_8192_SHA256, &msg, &sig);
            assert_eq!(
                result.is_ok(),
                expected == "Pass",
                "N = {}",
                to_hex_upper(n)
            );
            Ok(())
        },
    );
}

// Exercises `RsaPublicKeyComponents::to_parsed_public_key` across the same
// vectors as `test_signature_rsa_primitive_verification`.  The
// `ParsedPublicKey` produced from the components must accept the same
// signatures that `RsaPublicKeyComponents::verify` accepts on the same inputs.
#[test]
fn test_rsa_public_key_components_to_parsed_public_key() {
    test::run(
        test_file!("data/rsa_primitive_verify_tests.txt"),
        |section, test_case| {
            assert_eq!(section, "");
            let n = test_case.consume_bytes("n");
            let e = test_case.consume_bytes("e");
            let msg = test_case.consume_bytes("Msg");
            let sig = test_case.consume_bytes("Sig");
            let expected = test_case.consume_string("Result");
            let components = RsaPublicKeyComponents {
                n: n.as_slice(),
                e: e.as_slice(),
            };
            let built = components.to_parsed_public_key(&signature::RSA_PKCS1_2048_8192_SHA256);
            if let Ok(parsed) = built {
                let result = parsed.verify_sig(&msg, &sig);
                assert_eq!(
                    result.is_ok(),
                    expected == "Pass",
                    "N = {}",
                    to_hex_upper(n)
                );
            } else {
                assert_ne!(
                    expected,
                    "Pass",
                    "to_parsed_public_key rejected a Pass vector: N = {}",
                    to_hex_upper(n)
                );
            }
            Ok(())
        },
    );
}

// Zero or empty modulus/exponent are invalid RSA components and must be
// rejected before any DER parsing happens. The error must describe the
// problem as inconsistent components rather than invalid encoding.
#[test]
fn test_rsa_public_key_components_to_parsed_public_key_rejects_empty_modulus() {
    let n: [u8; 0] = [];
    let e: [u8; 3] = [0x01, 0x00, 0x01];
    let components = RsaPublicKeyComponents {
        n: n.as_slice(),
        e: e.as_slice(),
    };
    let err = components
        .to_parsed_public_key(&signature::RSA_PKCS1_2048_8192_SHA256)
        .expect_err("empty modulus should be rejected");
    assert_eq!(err.description_(), "InconsistentComponents");
}

// `AsDer<PublicKeyX509Der>` must also reject invalid components.
#[test]
fn test_rsa_public_key_components_as_der_rejects_empty_modulus() {
    let n: [u8; 0] = [];
    let e: [u8; 3] = [0x01, 0x00, 0x01];
    let components = RsaPublicKeyComponents {
        n: n.as_slice(),
        e: e.as_slice(),
    };
    let result: Result<PublicKeyX509Der<'_>, _> = components.as_der();
    assert!(result.is_err(), "as_der should reject empty modulus");
}

// Empty exponents (and exponents with a leading zero byte, since big-endian
// components are expected without leading zeros) are invalid RSA components
// and must be rejected on both the `to_parsed_public_key` and `as_der` paths.
// This is the symmetric case of the empty-modulus tests above: `build_rsa`
// applies the same validation to `e` as it does to `n`, so both surfaces are
// exercised here.
#[test]
fn test_rsa_public_key_components_rejects_invalid_exponent() {
    // 2048-bit modulus of `data/rsa_test_private_key_2048.p8`.
    const N_HEX: &str = concat!(
        "c8a78500a5a250db8ed36c85b8dcf83c4be1953114faaac7616e0ea24922fa6b",
        "7ab01f85582c815cc3bdeb5ed46762bc536accaa8b72705b00cef316b2ec508f",
        "b9697241b9e34238419cccf7339eeb8b062147af4f5932f613d9bc0ae70bf6d5",
        "6d4432e83e13767587531bfa9dd56531741244be75e8bc9226b9fa44b4b8a101",
        "358d7e8bb75d0c724a4f11ece77776263faefe79612eb1d71646e77e8982866b",
        "e1400eafc3580d3139b41aaa7380187372f22e35bd55b288496165c881ed154d",
        "5811245c52d56cc09d4916d4f2a50bcf5ae0a2637f4cfa6bf9daafc113dba838",
        "3b6dd7da6dd8db22d8510a8d3115983308909a1a0332517aa55e896e154249b3",
    );
    let n = crate::test::from_hex(N_HEX).unwrap();

    for bad_e in [&[][..], &[0x00, 0x01, 0x00, 0x01][..]] {
        let components = RsaPublicKeyComponents {
            n: n.as_slice(),
            e: bad_e,
        };
        let err = components
            .to_parsed_public_key(&signature::RSA_PKCS1_2048_8192_SHA256)
            .expect_err("invalid exponent should be rejected by to_parsed_public_key");
        assert_eq!(err.description_(), "InconsistentComponents");
        let der_result: Result<PublicKeyX509Der<'_>, _> = components.as_der();
        assert!(
            der_result.is_err(),
            "invalid exponent should be rejected by as_der"
        );
    }
}

// A 1024-bit RSA key is below the algorithm's accepted range
// (`RSA_PKCS1_2048_8192_SHA256` accepts 2048..=8192).
#[test]
fn test_rsa_public_key_components_to_parsed_public_key_small_key_fails_at_verify() {
    // 1024-bit modulus taken from a valid RSA key.
    const N_HEX: &str = concat!(
        "a8b3b284af8eb50b387034a860f146c4919f318763cd6c5598c8ae4811a1e0ab",
        "c4c7e0b082d693a5e7fced675cf4668512772c0cbc64a742c6c630f533c8cc72",
        "f62ae833c40bf25842e984bb78bdbf97c0107d55bdb662f5c4e0fab9845cb514",
        "8ef7392dd3aaff93ae1e6b667bb3d4247616d4f5ba10d4cfd226de88d39f16fb",
    );
    let n = crate::test::from_hex(N_HEX).unwrap();
    let e: [u8; 3] = [0x01, 0x00, 0x01];
    let components = RsaPublicKeyComponents {
        n: n.as_slice(),
        e: e.as_slice(),
    };
    // Construction succeeds: RSA SPKI parsing does not enforce the
    // algorithm's bit-size range.
    let parsed = components
        .to_parsed_public_key(&signature::RSA_PKCS1_2048_8192_SHA256)
        .expect("construction should succeed; bit-range check is deferred to verify");
    // Verification fails because 1024 is outside `RSA_PKCS1_2048_8192_SHA256`'s
    // 2048..=8192 range. The signature bytes are irrelevant -- the bit-range
    // check short-circuits before any cryptographic work is attempted.
    let fake_sig = vec![0u8; n.len()];
    assert!(parsed.verify_sig(b"anything", &fake_sig).is_err());
}

// `AsDer<PublicKeyX509Der>` on `RsaPublicKeyComponents` must produce X.509
// SubjectPublicKeyInfo DER that re-parses as the same RSA key. This test
// does not rely on the `ring-io`-gated `From<&PublicKey>` conversion, so it
// exercises the `AsDer` impl in the default feature configuration.
#[test]
fn test_rsa_public_key_components_as_der_round_trip_no_ring_io() {
    // 2048-bit modulus of `data/rsa_test_private_key_2048.p8`, taken from
    // `data/rsa_test_public_key_2048_debug.txt`.
    const N_HEX: &str = concat!(
        "c8a78500a5a250db8ed36c85b8dcf83c4be1953114faaac7616e0ea24922fa6b",
        "7ab01f85582c815cc3bdeb5ed46762bc536accaa8b72705b00cef316b2ec508f",
        "b9697241b9e34238419cccf7339eeb8b062147af4f5932f613d9bc0ae70bf6d5",
        "6d4432e83e13767587531bfa9dd56531741244be75e8bc9226b9fa44b4b8a101",
        "358d7e8bb75d0c724a4f11ece77776263faefe79612eb1d71646e77e8982866b",
        "e1400eafc3580d3139b41aaa7380187372f22e35bd55b288496165c881ed154d",
        "5811245c52d56cc09d4916d4f2a50bcf5ae0a2637f4cfa6bf9daafc113dba838",
        "3b6dd7da6dd8db22d8510a8d3115983308909a1a0332517aa55e896e154249b3",
    );
    let n = crate::test::from_hex(N_HEX).unwrap();
    let e: [u8; 3] = [0x01, 0x00, 0x01];
    let components = RsaPublicKeyComponents {
        n: n.as_slice(),
        e: e.as_slice(),
    };
    // The `AsDer` output must be parseable as an X.509 SubjectPublicKeyInfo.
    let der: PublicKeyX509Der<'_> = components.as_der().unwrap();
    let parsed_from_der =
        ParsedPublicKey::new(&signature::RSA_PKCS1_2048_8192_SHA256, der.as_ref()).unwrap();
    let parsed_from_components = components
        .to_parsed_public_key(&signature::RSA_PKCS1_2048_8192_SHA256)
        .unwrap();
    // Both paths must produce byte-for-byte identical canonical DER.
    assert_eq!(der.as_ref(), parsed_from_components.as_ref());
    // Both constructors must accept a signature produced by the matching
    // private key.
    let key_pair =
        RsaKeyPair::from_pkcs8(include_bytes!("data/rsa_test_private_key_2048.p8")).unwrap();
    let message = b"hello, world";
    let mut signature = vec![0u8; key_pair.public_modulus_len()];
    let rng = rand::SystemRandom::new();
    key_pair
        .sign(&signature::RSA_PKCS1_SHA256, &rng, message, &mut signature)
        .unwrap();
    parsed_from_der.verify_sig(message, &signature).unwrap();
    parsed_from_components
        .verify_sig(message, &signature)
        .unwrap();
}

// PSS coverage for `to_parsed_public_key`: the rustdoc example cites
// `RSA_PSS_2048_8192_SHA256`, so the path must actually work for PSS too.
#[test]
fn test_rsa_public_key_components_to_parsed_public_key_pss() {
    const N_HEX: &str = concat!(
        "c8a78500a5a250db8ed36c85b8dcf83c4be1953114faaac7616e0ea24922fa6b",
        "7ab01f85582c815cc3bdeb5ed46762bc536accaa8b72705b00cef316b2ec508f",
        "b9697241b9e34238419cccf7339eeb8b062147af4f5932f613d9bc0ae70bf6d5",
        "6d4432e83e13767587531bfa9dd56531741244be75e8bc9226b9fa44b4b8a101",
        "358d7e8bb75d0c724a4f11ece77776263faefe79612eb1d71646e77e8982866b",
        "e1400eafc3580d3139b41aaa7380187372f22e35bd55b288496165c881ed154d",
        "5811245c52d56cc09d4916d4f2a50bcf5ae0a2637f4cfa6bf9daafc113dba838",
        "3b6dd7da6dd8db22d8510a8d3115983308909a1a0332517aa55e896e154249b3",
    );
    let n = crate::test::from_hex(N_HEX).unwrap();
    let e: [u8; 3] = [0x01, 0x00, 0x01];
    let components = RsaPublicKeyComponents {
        n: n.as_slice(),
        e: e.as_slice(),
    };
    let parsed = components
        .to_parsed_public_key(&signature::RSA_PSS_2048_8192_SHA256)
        .unwrap();
    // The `algorithm` stored on the resulting `ParsedPublicKey` must be the
    // `RsaParameters` instance passed in, not e.g. a silently-substituted
    // PKCS#1 default. Compare via `Debug` output because `VerificationAlgorithm`
    // is a trait object and does not implement `PartialEq`; `RsaParameters`'s
    // `Debug` impl uses its `RsaVerificationAlgorithmId`, which is unique per
    // algorithm constant.
    assert_eq!(
        format!("{:?}", parsed.algorithm()),
        format!("{:?}", &signature::RSA_PSS_2048_8192_SHA256),
    );
    let key_pair =
        RsaKeyPair::from_pkcs8(include_bytes!("data/rsa_test_private_key_2048.p8")).unwrap();
    let message = b"hello, world";
    let mut signature = vec![0u8; key_pair.public_modulus_len()];
    let rng = rand::SystemRandom::new();
    key_pair
        .sign(&signature::RSA_PSS_SHA256, &rng, message, &mut signature)
        .unwrap();
    parsed.verify_sig(message, &signature).unwrap();
    // A tampered message must not verify.
    assert!(parsed.verify_sig(b"goodbye, world", &signature).is_err());
    // And a PKCS#1-produced signature must not verify against a PSS-parsed
    // key: this pins down that the `RsaParameters` passed at construction is
    // actually what drives verification.
    let mut pkcs1_sig = vec![0u8; key_pair.public_modulus_len()];
    key_pair
        .sign(&signature::RSA_PKCS1_SHA256, &rng, message, &mut pkcs1_sig)
        .unwrap();
    assert!(parsed.verify_sig(message, &pkcs1_sig).is_err());
}

// `AsDer<PublicKeyX509Der>` on `RsaPublicKeyComponents` must round-trip when
// paired with the `ring-io`-gated `From<&PublicKey>` accessor: deconstruct a
// real RSA public key into components, re-encode them as X.509, and confirm
// both the re-parsed DER and the direct `to_parsed_public_key` path accept a
// signature produced by the matching private key. The default-feature (no
// `ring-io`) `AsDer` path is covered by
// `test_rsa_public_key_components_as_der_round_trip_no_ring_io`.
#[cfg(feature = "ring-io")]
#[test]
fn test_rsa_public_key_components_as_der_round_trip() {
    let key_pair =
        RsaKeyPair::from_pkcs8(include_bytes!("data/rsa_test_private_key_2048.p8")).unwrap();
    let pubkey = key_pair.public_key();
    let components: RsaPublicKeyComponents<Vec<u8>> = pubkey.into();
    let der: PublicKeyX509Der<'_> = components.as_der().unwrap();
    let parsed_from_der =
        ParsedPublicKey::new(&signature::RSA_PKCS1_2048_8192_SHA256, der.as_ref()).unwrap();
    let parsed_from_components = components
        .to_parsed_public_key(&signature::RSA_PKCS1_2048_8192_SHA256)
        .unwrap();
    // Both constructors should accept the same signature.
    let message = b"hello, world";
    let mut signature = vec![0u8; key_pair.public_modulus_len()];
    let rng = rand::SystemRandom::new();
    key_pair
        .sign(&signature::RSA_PKCS1_SHA256, &rng, message, &mut signature)
        .unwrap();
    parsed_from_der.verify_sig(message, &signature).unwrap();
    parsed_from_components
        .verify_sig(message, &signature)
        .unwrap();
}

#[test]
fn rsa_test_public_key_coverage() {
    const PRIVATE_KEY: &[u8] = include_bytes!("data/rsa_test_private_key_2048.p8");
    const PUBLIC_KEY: &[u8] = include_bytes!("data/rsa_test_public_key_2048.der");
    const PUBLIC_KEY_DEBUG: &str = include_str!("data/rsa_test_public_key_2048_debug.txt");

    let key_pair = RsaKeyPair::from_pkcs8(PRIVATE_KEY).unwrap();

    let pubkey = key_pair.public_key();
    // Test `AsRef<[u8]>`
    assert_eq!(pubkey.as_ref(), PUBLIC_KEY);

    // Test `Clone`.
    #[allow(let_underscore_drop)]
    let _: RsaSubjectPublicKey = pubkey.clone();

    #[cfg(feature = "ring-io")]
    assert_eq!(
        &[0x01, 0x00, 0x01],
        key_pair
            .public_key()
            .exponent()
            .big_endian_without_leading_zero()
    );

    // Test `Debug`
    assert_eq!(PUBLIC_KEY_DEBUG, format!("{:?}", key_pair.public_key()));
    assert_eq!(
        format!("RsaKeyPair {{ public_key: {:?} }}", key_pair.public_key()),
        format!("{key_pair:?}")
    );
}

#[test]
fn keysize_len() {
    assert_eq!(KeySize::Rsa2048.len(), 256);
    assert_eq!(KeySize::Rsa3072.len(), 384);
    assert_eq!(KeySize::Rsa4096.len(), 512);
    assert_eq!(KeySize::Rsa8192.len(), 1024);
}

macro_rules! generate_encode_decode {
    ($name:ident, $size:expr) => {
        #[test]
        fn $name() {
            let private_key = RsaKeyPair::generate($size).expect("generation");

            let pkcs8v1 = private_key.as_der().expect("encoded");

            let private_key = RsaKeyPair::from_pkcs8(pkcs8v1.as_ref()).expect("decoded");

            let public_key = signature::KeyPair::public_key(&private_key);

            let _ = public_key.as_ref();
        }
    };
}

generate_encode_decode!(rsa2048_generate_encode_decode, KeySize::Rsa2048);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
generate_encode_decode!(rsa3072_generate_encode_decode, KeySize::Rsa3072);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
generate_encode_decode!(rsa4096_generate_encode_decode, KeySize::Rsa4096);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
generate_encode_decode!(rsa8192_generate_encode_decode, KeySize::Rsa8192);

macro_rules! encryption_generate_encode_decode {
    ($name:ident, $size:expr) => {
        #[test]
        fn $name() {
            let private_key = PrivateDecryptingKey::generate($size).expect("generation");

            let pkcs8v1 = private_key.as_der().expect("encoded");

            let private_key = PrivateDecryptingKey::from_pkcs8(pkcs8v1.as_ref()).expect("decoded");

            let public_key = private_key.public_key();

            drop(private_key);

            let public_key_der = public_key.as_der().expect("encoded");

            let _public_key =
                PublicEncryptingKey::from_der(public_key_der.as_ref()).expect("decoded");
        }
    };
}

encryption_generate_encode_decode!(rsa2048_encryption_generate_encode_decode, KeySize::Rsa2048);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
encryption_generate_encode_decode!(rsa3072_encryption_generate_encode_decode, KeySize::Rsa3072);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
encryption_generate_encode_decode!(rsa4096_encryption_generate_encode_decode, KeySize::Rsa4096);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
encryption_generate_encode_decode!(rsa8192_encryption_generate_encode_decode, KeySize::Rsa8192);

#[test]
fn public_key_components_clone_debug() {
    let pkc = RsaPublicKeyComponents::<&[u8]> {
        n: &[0x63, 0x61, 0x6d, 0x65, 0x6c, 0x6f, 0x74],
        e: &[0x61, 0x76, 0x61, 0x6c, 0x6f, 0x6e],
    };
    assert_eq!(
        "RsaPublicKeyComponents { n: [99, 97, 109, 101, 108, 111, 116], e: [97, 118, 97, 108, 111, 110] }",
        format!("{pkc:?}")
    );
}

#[test]
fn encryption_algorithm_id() {
    assert_eq!(
        OAEP_SHA1_MGF1SHA1.id(),
        EncryptionAlgorithmId::OaepSha1Mgf1sha1
    );
    assert_eq!(
        OAEP_SHA256_MGF1SHA256.id(),
        EncryptionAlgorithmId::OaepSha256Mgf1sha256
    );
    assert_eq!(
        OAEP_SHA384_MGF1SHA384.id(),
        EncryptionAlgorithmId::OaepSha384Mgf1sha384
    );
    assert_eq!(
        OAEP_SHA512_MGF1SHA512.id(),
        EncryptionAlgorithmId::OaepSha512Mgf1sha512
    );
}

#[test]
fn encryption_algorithm_debug() {
    assert_eq!("OaepSha1Mgf1sha1", format!("{OAEP_SHA1_MGF1SHA1:?}"));
}

macro_rules! round_trip_oaep_algorithm {
    ($name:ident, $alg:expr, $keysize:expr) => {
        #[test]
        fn $name() {
            const MESSAGE: &[u8] = b"Hello World!";

            let private_key = PrivateDecryptingKey::generate($keysize).expect("generation");
            let public_key = private_key.public_key();

            let (byte_len, bit_len) = match $keysize {
                KeySize::Rsa2048 => (256, 2048),
                KeySize::Rsa3072 => (384, 3072),
                KeySize::Rsa4096 => (512, 4096),
                KeySize::Rsa8192 => (1024, 8192),
                _ => panic!("missing KeySize match arm"),
            };

            assert_eq!(private_key.key_size_bytes(), byte_len);
            assert_eq!(public_key.key_size_bytes(), byte_len);
            assert_eq!(private_key.key_size_bits(), bit_len);
            assert_eq!(public_key.key_size_bits(), bit_len);

            let public_key = OaepPublicEncryptingKey::new(public_key)
                .expect("RSA-OAEP public key from public key");
            let private_key = OaepPrivateDecryptingKey::new(private_key)
                .expect("RSA-OAEP private key from private key");

            assert_eq!(private_key.key_size_bytes(), byte_len);
            assert_eq!(public_key.key_size_bytes(), byte_len);
            assert_eq!(private_key.key_size_bits(), bit_len);
            assert_eq!(public_key.key_size_bits(), bit_len);

            // fixed message, None (empty label)
            {
                let mut ciphertext = vec![0u8; public_key.ciphertext_size()];

                let ciphertext = public_key
                    .encrypt($alg, MESSAGE, ciphertext.as_mut(), None)
                    .expect("encrypted");

                let mut plaintext = vec![0u8; private_key.min_output_size()];

                let plaintext = private_key
                    .decrypt($alg, ciphertext, &mut plaintext, None)
                    .expect("decrypted");

                assert_eq!(MESSAGE, plaintext);
            }

            // fixed message, Some(&[0u8; 0])
            {
                let mut ciphertext = vec![0u8; public_key.ciphertext_size()];

                let ciphertext = public_key
                    .encrypt($alg, MESSAGE, ciphertext.as_mut(), Some(&[0u8; 0]))
                    .expect("encrypted");

                let mut plaintext = vec![0u8; private_key.min_output_size()];

                let plaintext = private_key
                    .decrypt($alg, ciphertext, &mut plaintext, Some(&[0u8; 0]))
                    .expect("decrypted");

                assert_eq!(MESSAGE, plaintext);
            }

            // fixed message, Some(label)
            {
                let mut ciphertext = vec![0u8; public_key.ciphertext_size()];

                let label: &[u8] = br"Testing Data Label";

                let ciphertext = public_key
                    .encrypt($alg, MESSAGE, ciphertext.as_mut(), Some(label))
                    .expect("encrypted");

                let mut plaintext = vec![0u8; private_key.min_output_size()];

                let plaintext = private_key
                    .decrypt($alg, ciphertext, &mut plaintext, Some(label))
                    .expect("decrypted");

                assert_eq!(MESSAGE, plaintext);
            }

            // zero-length message
            {
                let message: &[u8] = &[1u8; 0];
                let mut ciphertext = vec![0u8; public_key.ciphertext_size()];

                let ciphertext = public_key
                    .encrypt($alg, message, ciphertext.as_mut(), None)
                    .expect("encrypted");

                let mut plaintext = vec![0u8; private_key.min_output_size()];

                let plaintext = private_key
                    .decrypt($alg, ciphertext, &mut plaintext, None)
                    .expect("decrypted");

                assert_eq!(message, plaintext);
            }

            // max_plaintext_size message
            {
                let message = vec![1u8; public_key.max_plaintext_size($alg)];
                let mut ciphertext = vec![0u8; public_key.ciphertext_size()];

                let ciphertext = public_key
                    .encrypt($alg, &message, ciphertext.as_mut(), None)
                    .expect("encrypted");

                let mut plaintext = vec![0u8; private_key.min_output_size()];

                let plaintext = private_key
                    .decrypt($alg, ciphertext, &mut plaintext, None)
                    .expect("decrypted");

                assert_eq!(message, plaintext);
            }

            // max_plaintext_size+1 message
            {
                let message = vec![1u8; public_key.max_plaintext_size($alg) + 1];
                let mut ciphertext = vec![0u8; private_key.min_output_size()];

                public_key
                    .encrypt($alg, &message, ciphertext.as_mut(), None)
                    .expect_err("plaintext too large");
            }
        }
    };
}

round_trip_oaep_algorithm!(
    rsa2048_oaep_sha1_mgf1sha1,
    &OAEP_SHA1_MGF1SHA1,
    KeySize::Rsa2048
);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
round_trip_oaep_algorithm!(
    rsa3072_oaep_sha1_mgf1sha1,
    &OAEP_SHA1_MGF1SHA1,
    KeySize::Rsa3072
);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
round_trip_oaep_algorithm!(
    rsa4096_oaep_sha1_mgf1sha1,
    &OAEP_SHA1_MGF1SHA1,
    KeySize::Rsa4096
);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
round_trip_oaep_algorithm!(
    rsa8192_oaep_sha1_mgf1sha1,
    &OAEP_SHA1_MGF1SHA1,
    KeySize::Rsa8192
);

round_trip_oaep_algorithm!(
    rsa2048_oaep_sha256_mgf1sha256,
    &OAEP_SHA256_MGF1SHA256,
    KeySize::Rsa2048
);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
round_trip_oaep_algorithm!(
    rsa3072_oaep_sha256_mgf1sha256,
    &OAEP_SHA256_MGF1SHA256,
    KeySize::Rsa3072
);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
round_trip_oaep_algorithm!(
    rsa4096_oaep_sha256_mgf1sha256,
    &OAEP_SHA256_MGF1SHA256,
    KeySize::Rsa4096
);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
round_trip_oaep_algorithm!(
    rsa8192_oaep_sha256_mgf1sha256,
    &OAEP_SHA256_MGF1SHA256,
    KeySize::Rsa8192
);

round_trip_oaep_algorithm!(
    rsa2048_oaep_sha384_mgf1sha384,
    &OAEP_SHA384_MGF1SHA384,
    KeySize::Rsa2048
);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
round_trip_oaep_algorithm!(
    rsa3072_oaep_sha384_mgf1sha384,
    &OAEP_SHA384_MGF1SHA384,
    KeySize::Rsa3072
);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
round_trip_oaep_algorithm!(
    rsa4096_oaep_sha384_mgf1sha384,
    &OAEP_SHA384_MGF1SHA384,
    KeySize::Rsa4096
);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
round_trip_oaep_algorithm!(
    rsa8192_oaep_sha384_mgf1sha384,
    &OAEP_SHA384_MGF1SHA384,
    KeySize::Rsa8192
);

round_trip_oaep_algorithm!(
    rsa2048_oaep_sha512_mgf1sha512,
    &OAEP_SHA512_MGF1SHA512,
    KeySize::Rsa2048
);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
round_trip_oaep_algorithm!(
    rsa3072_oaep_sha512_mgf1sha512,
    &OAEP_SHA512_MGF1SHA512,
    KeySize::Rsa3072
);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
round_trip_oaep_algorithm!(
    rsa4096_oaep_sha512_mgf1sha512,
    &OAEP_SHA512_MGF1SHA512,
    KeySize::Rsa4096
);
// Key generation for large RSA keys is very slow
#[cfg(not(disable_slow_tests))]
round_trip_oaep_algorithm!(
    rsa8192_oaep_sha512_mgf1sha512,
    &OAEP_SHA512_MGF1SHA512,
    KeySize::Rsa8192
);

#[test]
fn encrypting_keypair_debug() {
    let private_key = PrivateDecryptingKey::generate(KeySize::Rsa2048).expect("generation");

    assert_eq!("PrivateDecryptingKey", format!("{private_key:?}"));

    let public_key = private_key.public_key();

    assert_eq!("PublicEncryptingKey", format!("{public_key:?}"));

    let oaep_private_key =
        OaepPrivateDecryptingKey::new(private_key.clone()).expect("oaep private key");

    assert_eq!(
        "OaepPrivateDecryptingKey { .. }",
        format!("{oaep_private_key:?}")
    );

    let oaep_public_key =
        OaepPublicEncryptingKey::new(public_key.clone()).expect("oaep public key");

    assert_eq!(
        "OaepPublicEncryptingKey { .. }",
        format!("{oaep_public_key:?}")
    );
}

#[test]
fn clone_then_drop() {
    const MESSAGE: &[u8] = b"Hello World!";

    let private_key = PrivateDecryptingKey::generate(KeySize::Rsa2048).expect("generation");
    let public_key = private_key.public_key();

    let oaep_priv_key =
        OaepPrivateDecryptingKey::new(private_key.clone()).expect("oaep private key");
    let oaep_pub_key = OaepPublicEncryptingKey::new(public_key.clone()).expect("oaep public key");

    drop(private_key);
    drop(public_key);

    let mut ciphertext = vec![0u8; oaep_pub_key.ciphertext_size()];

    let ciphertext = oaep_pub_key
        .encrypt(&OAEP_SHA256_MGF1SHA256, MESSAGE, ciphertext.as_mut(), None)
        .expect("encrypted");

    let mut plaintext = vec![0u8; oaep_priv_key.key_size_bytes()];

    let plaintext = oaep_priv_key
        .decrypt(&OAEP_SHA256_MGF1SHA256, ciphertext, &mut plaintext, None)
        .expect("decrypted");

    assert_eq!(MESSAGE, plaintext);
}

#[test]
fn encrypt_decrypt_key_size() {
    let private_key = PrivateDecryptingKey::generate(KeySize::Rsa2048).expect("generation");
    let public_key = private_key.public_key();
    assert_eq!(private_key.key_size_bytes(), public_key.key_size_bytes());
    assert_eq!(private_key.key_size_bits(), public_key.key_size_bits());

    let oaep_priv_key =
        OaepPrivateDecryptingKey::new(private_key.clone()).expect("oaep private key");
    let oaep_pub_key = OaepPublicEncryptingKey::new(public_key.clone()).expect("oaep public key");
    assert_eq!(
        oaep_priv_key.key_size_bytes(),
        oaep_pub_key.key_size_bytes()
    );
    assert_eq!(oaep_priv_key.key_size_bits(), oaep_pub_key.key_size_bits());

    assert_eq!(private_key.key_size_bytes(), oaep_priv_key.key_size_bytes());
    assert_eq!(private_key.key_size_bits(), oaep_priv_key.key_size_bits());
}

#[test]
fn too_small_encrypt_key() {
    const PRIVATE_KEY: &[u8] = include_bytes!("data/rsa_test_private_key_1024.p8");
    const PUBLIC_KEY: &[u8] = include_bytes!("data/rsa_test_public_key_1024.x509");
    let private_err =
        PrivateDecryptingKey::from_pkcs8(PRIVATE_KEY).expect_err("private key too small");
    let public_err = PublicEncryptingKey::from_der(PUBLIC_KEY).expect_err("public key too small");

    // rind-aws-lc-rs: only that the keys are refused, since a `KeyRejected`
    // from rind's own checks gives rind's reason.
    let _ = (private_err, public_err);
}

#[test]
fn too_small_signing_key_reports_too_small() {
    const PRIVATE_KEY: &[u8] = include_bytes!("data/rsa_test_private_key_1024.p8");

    // rind-aws-lc-rs: only that the key is refused, since a `KeyRejected`
    // from rind's own checks gives rind's reason.
    RsaKeyPair::from_pkcs8(PRIVATE_KEY).expect_err("signing key too small");
}

#[test]
fn min_encrypt_key() {
    const PRIVATE_KEY: &[u8] = include_bytes!("data/rsa_test_private_key_2048.p8");
    const PUBLIC_KEY: &[u8] = include_bytes!("data/rsa_test_public_key_2048.x509");

    let parsed_private_key = PrivateDecryptingKey::from_pkcs8(PRIVATE_KEY).expect("key supported");
    let signing_priv_key = RsaKeyPair::from_pkcs8(PRIVATE_KEY).expect("key supported");
    let parsed_public_key = PublicEncryptingKey::from_der(PUBLIC_KEY).expect("key supported");
    let parsed_signing_public_key =
        RsaSubjectPublicKey::from_der(PUBLIC_KEY).expect("key supported");

    let derived_public_key = parsed_private_key.public_key();
    let derived_signing_public_key = signing_priv_key.public_key();

    let private_key_bytes =
        AsDer::<Pkcs8V1Der>::as_der(&parsed_private_key).expect("serializeable");
    let signing_private_key_bytes =
        AsDer::<Pkcs8V1Der>::as_der(&signing_priv_key).expect("serializeable");
    let parsed_public_key_bytes =
        AsDer::<PublicKeyX509Der>::as_der(&parsed_public_key).expect("serializeable");
    let parsed_signing_public_key_bytes =
        AsDer::<PublicKeyX509Der>::as_der(&parsed_signing_public_key).expect("serializeable");
    let derived_public_key_bytes =
        AsDer::<PublicKeyX509Der>::as_der(&derived_public_key).expect("serializeable");
    let derived_signing_public_key_bytes =
        AsDer::<PublicKeyX509Der>::as_der(derived_signing_public_key).expect("serializeable");

    assert_eq!(PRIVATE_KEY, private_key_bytes.as_ref());
    assert_eq!(PRIVATE_KEY, signing_private_key_bytes.as_ref());
    assert_eq!(PUBLIC_KEY, parsed_public_key_bytes.as_ref());
    assert_eq!(PUBLIC_KEY, parsed_signing_public_key_bytes.as_ref());
    assert_eq!(PUBLIC_KEY, derived_public_key_bytes.as_ref());
    assert_eq!(PUBLIC_KEY, derived_signing_public_key_bytes.as_ref());

    let oaep_parsed_private =
        OaepPrivateDecryptingKey::new(parsed_private_key.clone()).expect("supported key");
    let oaep_parsed_public =
        OaepPublicEncryptingKey::new(parsed_public_key.clone()).expect("supported key");

    let message = vec![42u8; oaep_parsed_public.max_plaintext_size(&OAEP_SHA256_MGF1SHA256)];

    let mut ciphertext = vec![0u8; oaep_parsed_public.ciphertext_size()];
    let ciphertext = oaep_parsed_public
        .encrypt(&OAEP_SHA256_MGF1SHA256, &message, &mut ciphertext, None)
        .expect("encrypted");

    let mut plaintext = vec![0u8; oaep_parsed_private.min_output_size()];
    let plaintext = oaep_parsed_private
        .decrypt(&OAEP_SHA256_MGF1SHA256, ciphertext, &mut plaintext, None)
        .expect("decrypted");

    assert_eq!(message, plaintext);

    // rind-aws-lc-rs: rind offers no PKCS#1 v1.5 encryption.
}

#[test]
fn max_encrypt_key() {
    const PRIVATE_KEY: &[u8] = include_bytes!("data/rsa_test_private_key_8192.p8");
    const PUBLIC_KEY: &[u8] = include_bytes!("data/rsa_test_public_key_8192.x509");

    let parsed_private_key = PrivateDecryptingKey::from_pkcs8(PRIVATE_KEY).expect("key supported");
    let parsed_public_key = PublicEncryptingKey::from_der(PUBLIC_KEY).expect("key supported");

    let public_key = parsed_private_key.public_key();

    let private_key_bytes =
        AsDer::<Pkcs8V1Der>::as_der(&parsed_private_key).expect("serializeable");
    let public_key_bytes = AsDer::<PublicKeyX509Der>::as_der(&public_key).expect("serializeable");

    assert_eq!(PRIVATE_KEY, private_key_bytes.as_ref());
    assert_eq!(PUBLIC_KEY, public_key_bytes.as_ref());

    let oaep_parsed_private =
        OaepPrivateDecryptingKey::new(parsed_private_key.clone()).expect("supported key");
    let oaep_parsed_public =
        OaepPublicEncryptingKey::new(parsed_public_key.clone()).expect("supported key");

    let message = vec![42u8; oaep_parsed_public.max_plaintext_size(&OAEP_SHA256_MGF1SHA256)];

    let mut ciphertext = vec![0u8; oaep_parsed_public.ciphertext_size()];
    let ciphertext = oaep_parsed_public
        .encrypt(&OAEP_SHA256_MGF1SHA256, &message, &mut ciphertext, None)
        .expect("encrypted");

    let mut plaintext = vec![0u8; oaep_parsed_private.key_size_bytes()];
    let plaintext = oaep_parsed_private
        .decrypt(&OAEP_SHA256_MGF1SHA256, ciphertext, &mut plaintext, None)
        .expect("decrypted");

    assert_eq!(message, plaintext);

    // rind-aws-lc-rs: rind offers no PKCS#1 v1.5 encryption.
}

#[test]
fn errors_on_larger_than_max_plaintext() {
    const PUBLIC_KEY: &[u8] = include_bytes!("data/rsa_test_public_key_2048.x509");

    let parsed_public_key = PublicEncryptingKey::from_der(PUBLIC_KEY).expect("key supported");

    let oaep_parsed_public =
        OaepPublicEncryptingKey::new(parsed_public_key.clone()).expect("supported key");

    let message = vec![42u8; oaep_parsed_public.max_plaintext_size(&OAEP_SHA256_MGF1SHA256) + 1];

    let mut ciphertext = vec![0u8; oaep_parsed_public.ciphertext_size()];
    oaep_parsed_public
        .encrypt(&OAEP_SHA256_MGF1SHA256, &message, &mut ciphertext, None)
        .expect_err("plaintext too large");

    // rind-aws-lc-rs: rind offers no PKCS#1 v1.5 encryption.
}

#[test]
fn too_big_encrypt_key() {
    const PRIVATE_KEY: &[u8] = include_bytes!("data/rsa_test_private_key_16384.p8");
    // rind-aws-lc-rs: only that the key is refused, since a `KeyRejected`
    // from rind's own checks gives rind's reason.
    PrivateDecryptingKey::from_pkcs8(PRIVATE_KEY).expect_err("key too big");
}

#[test]
fn too_large_signing_key_reports_too_large() {
    const PRIVATE_KEY: &[u8] = include_bytes!("data/rsa_test_private_key_16384.p8");

    // rind-aws-lc-rs: only that the key is refused, since a `KeyRejected`
    // from rind's own checks gives rind's reason.
    RsaKeyPair::from_pkcs8(PRIVATE_KEY).expect_err("signing key too large");
}

// Components of the RSA private key in "data/rsa_test_private_key_2048.der",
// big-endian-encoded without leading zeros.
mod test_key_components {
    pub const N: &str = "c8a78500a5a250db8ed36c85b8dcf83c4be1953114faaac7616e0ea24922fa6b7ab01f85582c815cc3bdeb5ed46762bc536accaa8b72705b00cef316b2ec508fb9697241b9e34238419cccf7339eeb8b062147af4f5932f613d9bc0ae70bf6d56d4432e83e13767587531bfa9dd56531741244be75e8bc9226b9fa44b4b8a101358d7e8bb75d0c724a4f11ece77776263faefe79612eb1d71646e77e8982866be1400eafc3580d3139b41aaa7380187372f22e35bd55b288496165c881ed154d5811245c52d56cc09d4916d4f2a50bcf5ae0a2637f4cfa6bf9daafc113dba8383b6dd7da6dd8db22d8510a8d3115983308909a1a0332517aa55e896e154249b3";
    pub const E: &str = "010001";
    pub const D: &str = "23a4ee9190dae6b63a0700ce386ab8862d8ca32e16e5f894769050752fbcd0f36ad602a37368648a90131acebbb8a9e77e82085d7b6c16dd73a54fb5868f48385fdd85787b870d6a64ed6fd3b20dd715d93eec370e4770301a92a13ee6904f86d664390edc882490f83b214b41e27899725f146b2912f0fc9d788826d05bc3eddc3336d42516304d67d3c481df92aeeeb9752cd739f78469b52aedd6210a3f7b7fb2d5e89e7124ea26aac61962ed66307aebcf5ce7d448d25793ea3338b62cce210dc19145c07ad9ff1d115b29945c345861d1eefe1ba408553157ff05c76cb66c25690fcc7c4d5f6512a16aa0a679a08866521936c0b7f089e3dd8d797d0af1";
    pub const P: &str = "f85ba8dc29502396ee922ab8559613bc45d8d8b38202f8c8b8ff57b286f0ad82d3e1ac7c566ffe731cfae5619aeddc4e6b761bdcb2136470e33d712d4cc703c29c9b21b3e7969e35f0925fad5b2ddc7aba1cdb5c4086ef571eb3ea34bbb25f4e181d5fc1d11836dda0befc2f1a4268a4ab7d3278bc45a538b3d2341d48382717";
    pub const Q: &str = "ced417ee88c401a0344361f531dcd7f0257730e405fcd54eb6e4e53968e65ce56042dc8fc5e16e52e6bdc3dc26ec8ae9c3f891b1c44b91fb11634a29f14244fd850fd58e9e4f5f9df02755a619098cfd5c8195237a86d7c247f63cadaf67b94895d6aa61953adc91dcb5c18d95ade2bf446dd065c15196b96ffa6156197693c5";
    pub const DP: &str = "bfc98087ab7b905030a13d4e260183f202fa26b5d0735d0d1c174af0b955c897dbe94cdaa3a14e9c3447e7b4cd005bfd4eece12d3772d4407caae8e8337f07ff5412541f6a7a9c684903afd0de35772a6ae877d9309742e242fa6aa51840f16a0c233adc200d13e96805b416e7af5ac1b71032569c052846b64e602230aff437";
    pub const DQ: &str = "35bb8024263fd5b44b1f9e595704eacca6cf1a528303b65ee6c0fc94379e714fddfc40d4d131c9b99bdc7cffbad50519ca21cfa8013928c9b330ba59bf25da4a8ac11c581ae4c010860d9200becc6e667c1be624fb7600a3a692601d374e9922345b3a947372814f1ba9d488f5f3e0ce93f67b8793fba04eb8bab182eec69189";
    pub const Q_INV: &str = "b2349a56b39729dc8dd658abc18d9cdf07690bbab8c6a1932d5c8098e73792d2abc8c2d37804847c323e51529a32955c3d049f6632402e5d11902d15d7bbe8424c02ab54dd96c40c00d8ff41f56a3720b843d45c1b5ecbfc50db2e6d5a0b17b5a1743de21f6a61a5802da90271fbda6e4c6d12ae33922252a97fa973653ab7aa";
}

#[allow(non_snake_case)]
fn rsa_test_key_pair_components() -> RsaKeyPairComponents<Vec<u8>> {
    use test::from_hex;
    use test_key_components::{D, DP, DQ, E, N, P, Q, Q_INV};
    RsaKeyPairComponents {
        public_key: RsaPublicKeyComponents {
            n: from_hex(N).unwrap(),
            e: from_hex(E).unwrap(),
        },
        d: from_hex(D).unwrap(),
        p: from_hex(P).unwrap(),
        q: from_hex(Q).unwrap(),
        dP: from_hex(DP).unwrap(),
        dQ: from_hex(DQ).unwrap(),
        qInv: from_hex(Q_INV).unwrap(),
    }
}

// rind-aws-lc-rs: with `fips`, `RsaKeyPair::from_components` refuses every key
// (tests/fips.rs).
#[cfg(not(feature = "fips"))]
#[test]
fn rsa_keypair_from_components() {
    const MESSAGE: &[u8] = b"hello, world";
    let components = rsa_test_key_pair_components();
    let key_pair = RsaKeyPair::from_components(&components).expect("valid components");

    // The public key must match the same key parsed from DER.
    let from_der =
        RsaKeyPair::from_der(include_bytes!("data/rsa_test_private_key_2048.der")).unwrap();
    assert_eq!(
        key_pair.public_key().as_ref(),
        from_der.public_key().as_ref()
    );

    // Sign with the constructed key; verify with the DER-parsed public key.
    let rng = SystemRandom::new();
    let mut sig = vec![0u8; key_pair.public_modulus_len()];
    key_pair
        .sign(&signature::RSA_PKCS1_SHA256, &rng, MESSAGE, &mut sig)
        .unwrap();
    UnparsedPublicKey::new(
        &signature::RSA_PKCS1_2048_8192_SHA256,
        from_der.public_key(),
    )
    .verify(MESSAGE, &sig)
    .unwrap();
}

#[test]
fn rsa_keypair_components_traits() {
    test::compile_time_assert_clone::<RsaKeyPairComponents<&[u8]>>();
    test::compile_time_assert_copy::<RsaKeyPairComponents<&[u8]>>();
    test::compile_time_assert_clone::<RsaKeyPairComponents<Vec<u8>>>();
    test::compile_time_assert_send::<RsaKeyPairComponents<Vec<u8>>>();
    test::compile_time_assert_sync::<RsaKeyPairComponents<Vec<u8>>>();

    // The `Debug` output must contain only the public components.
    let components = rsa_test_key_pair_components();
    let debug = format!("{components:?}");
    assert!(debug.starts_with("KeyPairComponents { public_key:"));
    assert!(!debug.contains(" d:"));
    assert!(!debug.contains(" p:"));
    assert!(!debug.contains(" q:"));
    assert!(!debug.contains("dP"));
    assert!(!debug.contains("dQ"));
    assert!(!debug.contains("qInv"));
}

// Like ring, the component types are not required to implement `Debug`;
// `AsRef<[u8]>` alone must suffice for `from_components`.
// rind-aws-lc-rs: with `fips`, `RsaKeyPair::from_components` refuses every key
// (tests/fips.rs).
#[cfg(not(feature = "fips"))]
#[test]
fn rsa_keypair_from_components_non_debug_bytes() {
    struct NonDebugBytes(Vec<u8>);
    impl AsRef<[u8]> for NonDebugBytes {
        fn as_ref(&self) -> &[u8] {
            &self.0
        }
    }

    let components = rsa_test_key_pair_components();
    let components = RsaKeyPairComponents {
        public_key: RsaPublicKeyComponents {
            n: NonDebugBytes(components.public_key.n),
            e: NonDebugBytes(components.public_key.e),
        },
        d: NonDebugBytes(components.d),
        p: NonDebugBytes(components.p),
        q: NonDebugBytes(components.q),
        dP: NonDebugBytes(components.dP),
        dQ: NonDebugBytes(components.dQ),
        qInv: NonDebugBytes(components.qInv),
    };
    RsaKeyPair::from_components(&components).expect("valid components");
}

#[test]
fn rsa_keypair_from_components_rejects_inconsistent() {
    fn corrupt_last_byte(component: &mut [u8]) {
        component[component.len() - 1] ^= 0x02;
    }

    fn expect_inconsistent(components: &RsaKeyPairComponents<Vec<u8>>, what: &str) {
        // rind-aws-lc-rs: only that the key is refused, since a `KeyRejected`
        // from rind's own checks gives rind's reason.
        RsaKeyPair::from_components(components).expect_err(what);
    }

    // n != p * q
    let mut components = rsa_test_key_pair_components();
    corrupt_last_byte(&mut components.public_key.n);
    expect_inconsistent(&components, "modified n");

    // p and q swapped: n == q * p still holds, but the CRT parameters are
    // inconsistent with the swapped factors.
    let mut components = rsa_test_key_pair_components();
    std::mem::swap(&mut components.p, &mut components.q);
    expect_inconsistent(&components, "swapped p and q");

    // d inconsistent with e.
    let mut components = rsa_test_key_pair_components();
    corrupt_last_byte(&mut components.d);
    expect_inconsistent(&components, "modified d");

    // Inconsistent CRT parameters.
    let mut components = rsa_test_key_pair_components();
    corrupt_last_byte(&mut components.dP);
    expect_inconsistent(&components, "modified dP");

    let mut components = rsa_test_key_pair_components();
    corrupt_last_byte(&mut components.dQ);
    expect_inconsistent(&components, "modified dQ");

    let mut components = rsa_test_key_pair_components();
    corrupt_last_byte(&mut components.qInv);
    expect_inconsistent(&components, "modified qInv");
}

// A `PublicKeyComponents` value must be accepted (or rejected) consistently by
// every API that consumes it: the type documents `n` and `e` as being encoded
// without leading zeros, so `from_components` must enforce that too rather than
// accepting keys that the public-key APIs go on to reject.
#[test]
fn rsa_keypair_from_components_rejects_leading_zero_public_components() {
    type MutateComponents = fn(&mut RsaKeyPairComponents<Vec<u8>>);

    let cases: [(&str, MutateComponents); 4] = [
        ("leading zero on n", |c| c.public_key.n.insert(0, 0u8)),
        ("leading zero on e", |c| c.public_key.e.insert(0, 0u8)),
        ("empty n", |c| c.public_key.n.clear()),
        ("empty e", |c| c.public_key.e.clear()),
    ];

    for (label, mutate) in cases {
        let mut components = rsa_test_key_pair_components();
        mutate(&mut components);

        // rind-aws-lc-rs: only that the key is refused, since a `KeyRejected`
        // from rind's own checks gives rind's reason.
        RsaKeyPair::from_components(&components).expect_err(label);

        // The pre-existing public-key APIs must agree.
        let public_key = RsaPublicKeyComponents {
            n: components.public_key.n.clone(),
            e: components.public_key.e.clone(),
        };
        assert!(
            AsDer::<PublicKeyX509Der>::as_der(&public_key).is_err(),
            "{label}: as_der accepted what from_components rejected"
        );
        let encrypting_key: Result<PublicEncryptingKey, _> = public_key.try_into();
        assert!(
            encrypting_key.is_err(),
            "{label}: PublicEncryptingKey accepted what from_components rejected"
        );
    }
}

// Leading zeros on the *private* components are accepted: the type makes no
// claim about their encoding, and the integers they decode to are unchanged.
// rind-aws-lc-rs: with `fips`, `RsaKeyPair::from_components` refuses every key
// (tests/fips.rs).
#[cfg(not(feature = "fips"))]
#[test]
fn rsa_keypair_from_components_allows_leading_zero_private_components() {
    let mut components = rsa_test_key_pair_components();
    for component in [
        &mut components.d,
        &mut components.p,
        &mut components.q,
        &mut components.dP,
        &mut components.dQ,
        &mut components.qInv,
    ] {
        component.insert(0, 0u8);
    }

    let key_pair = RsaKeyPair::from_components(&components).expect("valid components");
    let from_der =
        RsaKeyPair::from_der(include_bytes!("data/rsa_test_private_key_2048.der")).unwrap();
    assert_eq!(
        key_pair.public_key().as_ref(),
        from_der.public_key().as_ref()
    );
}

// Exercises the accepted key-size window (2048 to 8192 bits) and the component
// encoding rules against real keys. Kept in a test-vector file because the
// components of the larger keys are bulky.
// rind-aws-lc-rs: with `fips`, `RsaKeyPair::from_components` refuses every key
// (tests/fips.rs).
#[cfg(not(feature = "fips"))]
#[test]
fn rsa_from_components_test() {
    test::run(
        test_file!("data/rsa_from_components_tests.txt"),
        |section, test_case| {
            assert_eq!(section, "");

            let components = RsaKeyPairComponents {
                public_key: RsaPublicKeyComponents {
                    n: test_case.consume_bytes("N"),
                    e: test_case.consume_bytes("E"),
                },
                d: test_case.consume_bytes("D"),
                p: test_case.consume_bytes("P"),
                q: test_case.consume_bytes("Q"),
                dP: test_case.consume_bytes("DP"),
                dQ: test_case.consume_bytes("DQ"),
                qInv: test_case.consume_bytes("QInv"),
            };
            let error = test_case.consume_optional_string("Error");

            match (RsaKeyPair::from_components(&components), error) {
                (Ok(_), None) => (),
                (Err(e), None) => panic!("Failed with error \"{e}\", but expected to succeed"),
                (Ok(_), Some(e)) => panic!("Succeeded, but expected error \"{e}\""),
                // rind-aws-lc-rs: only that the key is refused, since a
                // `KeyRejected` from rind's own checks gives rind's reason.
                (Err(_), Some(_)) => (),
            }

            Ok(())
        },
    );
}
