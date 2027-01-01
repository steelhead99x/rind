//! Calls rind's provider and jsonwebtoken's aws-lc-rs provider side by side,
//! since only one provider can be installed per process.

use jsonwebtoken::crypto::{CryptoProvider, aws_lc};
use jsonwebtoken::errors::ErrorKind;
use jsonwebtoken::jwk::{EllipticCurve, ThumbprintHash};
use jsonwebtoken::{Algorithm, DecodingKey, EncodingKey};
use rind_test_support::vectors::der;

use crate::common;
use crate::common::Key;

const AWS_LC: &CryptoProvider = &aws_lc::DEFAULT_PROVIDER;

fn rind() -> &'static CryptoProvider {
    &rind_jsonwebtoken::DEFAULT_PROVIDER
}

const MESSAGE: &[u8] = b"eyJhbGciOiJub25lIn0.eyJzdWIiOiJyaW5kIn0";

fn sign(provider: &CryptoProvider, key: &Key, message: &[u8]) -> Vec<u8> {
    (provider.signer_factory)(&key.algorithm, &key.encoding)
        .unwrap_or_else(|e| panic!("{}: {e}", key.label()))
        .try_sign(message)
        .unwrap_or_else(|e| panic!("{}: {e}", key.label()))
}

fn verifies(provider: &CryptoProvider, key: &Key, message: &[u8], signature: &[u8]) -> bool {
    (provider.verifier_factory)(&key.algorithm, &key.decoding)
        .unwrap_or_else(|e| panic!("{}: {e}", key.label()))
        .verify(message, &signature.to_vec())
        .is_ok()
}

#[test]
fn signatures_verify_across_providers() {
    for key in common::all() {
        for (signer, verifier, direction) in [
            (rind(), AWS_LC, "rind to aws-lc-rs"),
            (AWS_LC, rind(), "aws-lc-rs to rind"),
            (rind(), rind(), "rind to rind"),
        ] {
            let label = format!("{} ({direction})", key.label());
            let signature = sign(signer, &key, MESSAGE);
            assert!(verifies(verifier, &key, MESSAGE, &signature), "{label}");
            assert!(!verifies(verifier, &key, b"other", &signature), "{label}");
        }
    }
}

#[test]
fn altered_signatures_fail_on_both_providers() {
    for key in common::all() {
        let signature = sign(rind(), &key, MESSAGE);

        let mut flipped = signature.clone();
        *flipped.last_mut().unwrap() ^= 1;
        let mut prepended = vec![0];
        prepended.extend_from_slice(&signature);
        let mut appended = signature.clone();
        appended.push(0);

        for (altered, how) in [
            (&flipped[..], "flipped bit"),
            (&prepended[..], "prepended zero"),
            (&appended[..], "appended zero"),
            (&signature[1..], "first byte removed"),
            (&signature[..signature.len() - 1], "last byte removed"),
            (&[][..], "empty"),
        ] {
            for (provider, name) in [(rind(), "rind"), (AWS_LC, "aws-lc-rs")] {
                assert!(
                    !verifies(provider, &key, MESSAGE, altered),
                    "{} accepted with a {how} by {name}",
                    key.label()
                );
            }
        }
    }
}

#[test]
fn key_of_another_family_is_refused() {
    let keys = common::all();
    for algorithm in keys.iter().map(|key| key.algorithm) {
        for key in keys
            .iter()
            .filter(|key| key.encoding.family() != algorithm.family())
        {
            let signer = (rind().signer_factory)(&algorithm, &key.encoding);
            assert_eq!(
                signer.err().map(|e| e.into_kind()),
                Some(ErrorKind::InvalidKeyFormat),
                "{algorithm:?} signer with {}",
                key.label()
            );
            let verifier = (rind().verifier_factory)(&algorithm, &key.decoding);
            assert_eq!(
                verifier.err().map(|e| e.into_kind()),
                Some(ErrorKind::InvalidKeyFormat),
                "{algorithm:?} verifier with {}",
                key.label()
            );
        }
    }
}

#[test]
fn malformed_keys_are_errors() {
    let (private, public) = common::rsa_key();
    let truncated = |der: &[u8]| der[..der.len() - 1].to_vec();
    let garbage = [0x30, 0x03, 0x02, 0x01, 0x00];

    for (algorithm, key, expected) in [
        (
            Algorithm::ES256,
            EncodingKey::from_ec_der(&garbage),
            ErrorKind::InvalidEcdsaKey,
        ),
        (
            Algorithm::ES384,
            EncodingKey::from_ec_der(&garbage),
            ErrorKind::InvalidEcdsaKey,
        ),
        (
            Algorithm::EdDSA,
            EncodingKey::from_ed_der(&garbage),
            ErrorKind::InvalidEddsaKey,
        ),
    ] {
        for provider in [rind(), AWS_LC] {
            let error = (provider.signer_factory)(&algorithm, &key).err().unwrap();
            assert_eq!(error.into_kind(), expected, "{algorithm:?}");
        }
    }

    for der in [&garbage[..], &truncated(private)] {
        let key = EncodingKey::from_rsa_der(der);
        for provider in [rind(), AWS_LC] {
            let signer = (provider.signer_factory)(&Algorithm::RS256, &key).unwrap();
            assert!(signer.try_sign(MESSAGE).is_err());
        }
    }

    let verifiers = [
        (Algorithm::ES256, DecodingKey::from_ec_der(&garbage)),
        // A P-384 point is the wrong size for P-256, and the reverse.
        (Algorithm::ES256, common_point(Algorithm::ES384)),
        (Algorithm::ES384, common_point(Algorithm::ES256)),
        (Algorithm::EdDSA, DecodingKey::from_ed_der(&garbage)),
        (Algorithm::RS256, DecodingKey::from_rsa_der(&garbage)),
        (
            Algorithm::RS256,
            DecodingKey::from_rsa_der(&truncated(public)),
        ),
        (
            Algorithm::RS256,
            DecodingKey::from_rsa_raw_components(&[], &[1, 0, 1]),
        ),
    ];
    for (algorithm, key) in verifiers {
        for provider in [rind(), AWS_LC] {
            let verifier = (provider.verifier_factory)(&algorithm, &key).unwrap();
            assert!(
                verifier.verify(MESSAGE, &Vec::new()).is_err(),
                "{algorithm:?}"
            );
        }
    }

    // rind refuses moduli under 2048 bits as it verifies, as aws-lc-rs does.
    let small = DecodingKey::from_rsa_raw_components(&[0xff; 128], &[1, 0, 1]);
    for provider in [rind(), AWS_LC] {
        let verifier = (provider.verifier_factory)(&Algorithm::RS256, &small).unwrap();
        assert!(verifier.verify(MESSAGE, &vec![0; 128]).is_err());
    }
}

#[test]
fn rsa_spki_verifies_on_both_providers() {
    // aws-lc-rs's verifier takes an RSA key as PKCS#1 or SPKI DER.
    let (private, public) = common::rsa_key();
    let spki = rind::rsa::PublicKey::from_pkcs1(public).unwrap().to_spki();
    let signer = EncodingKey::from_rsa_der(private);
    let signature = (rind().signer_factory)(&Algorithm::RS256, &signer)
        .unwrap()
        .try_sign(MESSAGE)
        .unwrap();
    for der in [public, spki.as_ref()] {
        let key = DecodingKey::from_rsa_der(der);
        for provider in [rind(), AWS_LC] {
            (provider.verifier_factory)(&Algorithm::RS256, &key)
                .unwrap()
                .verify(MESSAGE, &signature)
                .unwrap();
        }
    }
}

#[test]
fn aws_lc_public_api() {
    AWS_LC.install_default().unwrap();
    common::public_api();
}

/// rind reads an EC `SubjectPublicKeyInfo` strictly, refusing bytes after
/// it and a curve written out as domain parameters, both of which
/// jsonwebtoken's aws-lc-rs provider takes, as the README says.
#[test]
fn ec_spki_is_strict_where_aws_lc_is_not() {
    // A P-256 PKCS#8 key whose curve is written out: its
    // `AlgorithmIdentifier` is the one its public key's SPKI carries.
    let pkcs8 = include_bytes!("../../../rind-rcgen/tests/data/p256-explicit.pkcs8.der");
    let (_, body, _) = tlv(pkcs8);
    let (_, _, after_version) = tlv(body);
    let (_, identifier, after) = tlv(after_version);
    let algorithm_identifier = &after_version[..after_version.len() - after.len()];
    // `id-ecPublicKey`, then the curve's parameters rather than its name.
    assert_eq!(
        identifier[..9],
        [0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]
    );
    assert_eq!(identifier[9], 0x30);

    let signer = EncodingKey::from_ec_der(pkcs8);
    let signature = (AWS_LC.signer_factory)(&Algorithm::ES256, &signer)
        .unwrap()
        .try_sign(MESSAGE)
        .unwrap();
    let point = (AWS_LC.key_utils.ec_pub_components_from_private_key)(pkcs8, Algorithm::ES256)
        .map(|(_, x, y)| [&[0x04][..], &x, &y].concat())
        .unwrap();
    let named = rind::ecdsa::PublicKey::new(&rind::ecdsa::verify::P256_SHA256_FIXED, &point)
        .unwrap()
        .to_spki();
    let bit_string = [&[0x03, point.len() as u8 + 1, 0x00][..], &point].concat();
    let explicit_spki = der(0x30, &[algorithm_identifier, &bit_string].concat());
    let trailing = [named.as_ref(), &[0x00]].concat();

    // Both providers verify under the named curve's SPKI, and only
    // aws-lc-rs's under the others.
    for (spki, rind_takes) in [
        (named.as_ref(), true),
        (&explicit_spki[..], false),
        (&trailing[..], false),
    ] {
        let key = DecodingKey::from_ec_der(spki);
        let theirs = (AWS_LC.verifier_factory)(&Algorithm::ES256, &key).unwrap();
        assert!(theirs.verify(MESSAGE, &signature).is_ok());
        let ours = (rind().verifier_factory)(&Algorithm::ES256, &key);
        assert_eq!(
            ours.is_ok_and(|v| v.verify(MESSAGE, &signature).is_ok()),
            rind_takes
        );
    }
}

/// rind refuses bytes after an RSA or Ed25519 `SubjectPublicKeyInfo`, and an
/// `id-RSASSA-PSS` one, where jsonwebtoken's aws-lc-rs provider verifies under
/// them, as the README says.
#[test]
fn rsa_and_ed25519_spki_are_strict_where_aws_lc_is_not() {
    let verifies =
        |provider: &CryptoProvider, algorithm, key: &DecodingKey, signature: &Vec<u8>| {
            (provider.verifier_factory)(&algorithm, key)
                .is_ok_and(|verifier| verifier.verify(MESSAGE, signature).is_ok())
        };

    let (private, public) = common::rsa_key();
    let spki = rind::rsa::PublicKey::from_pkcs1(public).unwrap().to_spki();
    let trailing = [spki.as_ref(), &[0]].concat();
    let id_rsassa_pss = der(0x06, &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 1, 10]);
    let bits = der(0x03, &[&[0], public].concat());
    let pss = der(0x30, &[der(0x30, &id_rsassa_pss), bits].concat());
    let signature = (AWS_LC.signer_factory)(&Algorithm::PS256, &EncodingKey::from_rsa_der(private))
        .unwrap()
        .try_sign(MESSAGE)
        .unwrap();
    for (what, spki, rind_takes) in [
        ("as written", spki.as_ref(), true),
        ("bytes after", &trailing, false),
        ("id-RSASSA-PSS", &pss, false),
    ] {
        let key = DecodingKey::from_rsa_der(spki);
        assert!(
            verifies(AWS_LC, Algorithm::PS256, &key, &signature),
            "{what}"
        );
        assert_eq!(
            verifies(rind(), Algorithm::PS256, &key, &signature),
            rind_takes,
            "{what}"
        );
        assert!(
            (AWS_LC.key_utils.rsa_pub_components_from_public_key)(spki).is_ok(),
            "{what}"
        );
        assert_eq!(
            (rind().key_utils.rsa_pub_components_from_public_key)(spki).is_ok(),
            rind_takes,
            "{what}"
        );
    }

    for key in common::all()
        .iter()
        .filter(|key| key.algorithm == Algorithm::EdDSA)
    {
        let public = (AWS_LC.key_utils.ed_pub_components_from_private_key)(
            key.encoding.as_bytes(),
            &EllipticCurve::Ed25519,
        )
        .unwrap();
        let spki = rind::ed25519::PublicKey::new(&public).unwrap().to_spki();
        let trailing = [spki.as_ref(), &[0]].concat();
        let signature = sign(AWS_LC, key, MESSAGE);
        for (spki, rind_takes) in [(spki.as_ref(), true), (&trailing, false)] {
            let key = DecodingKey::from_ed_der(spki);
            assert!(verifies(AWS_LC, Algorithm::EdDSA, &key, &signature));
            assert_eq!(
                verifies(rind(), Algorithm::EdDSA, &key, &signature),
                rind_takes
            );
        }
    }
}

/// rind refuses bytes after a private key, which jsonwebtoken's aws-lc-rs
/// provider ignores, as the README says.
#[test]
fn private_keys_are_strict_where_aws_lc_is_not() {
    for key in common::all() {
        let trailing = [key.encoding.as_bytes(), &[0]].concat();
        let encoding = match key.algorithm {
            Algorithm::HS256 | Algorithm::HS384 | Algorithm::HS512 => continue,
            Algorithm::ES256 | Algorithm::ES384 => EncodingKey::from_ec_der(&trailing),
            Algorithm::EdDSA => EncodingKey::from_ed_der(&trailing),
            _ => EncodingKey::from_rsa_der(&trailing),
        };
        for (provider, takes) in [(AWS_LC, true), (rind(), false)] {
            let signs = (provider.signer_factory)(&key.algorithm, &encoding)
                .is_ok_and(|signer| signer.try_sign(MESSAGE).is_ok());
            assert_eq!(signs, takes, "{}", key.label());
        }
    }
}

/// The key utility reads RSA public keys of the sizes rind loads, fewer than
/// jsonwebtoken's aws-lc-rs provider does, as the README says.
#[test]
fn rsa_public_components_are_bounded() {
    for (bits, rind_takes, aws_lc_takes) in [
        (512usize, false, true),
        (1016, false, true),
        (1017, true, true),
        (8192, true, true),
        (8200, false, true),
        (16384, false, true),
        (16392, false, false),
    ] {
        // A leading zero byte, or a first byte with its high bit clear.
        let mut n = vec![0xff; bits / 8 + 1];
        n[0] = (1 << (bits % 8)) - 1;
        let key = der(0x30, &[der(0x02, &n), der(0x02, &[1, 0, 1])].concat());
        for (provider, takes) in [(rind(), rind_takes), (AWS_LC, aws_lc_takes)] {
            assert_eq!(
                (provider.key_utils.rsa_pub_components_from_public_key)(&key).is_ok(),
                takes,
                "{bits}"
            );
        }
    }
}

/// The first DER element of `der`: its tag, its body, and what follows it.
fn tlv(der: &[u8]) -> (u8, &[u8], &[u8]) {
    let (len, at) = match der[1] {
        0x81 => (der[2] as usize, 3),
        0x82 => ((der[2] as usize) << 8 | der[3] as usize, 4),
        len => (len as usize, 2),
    };
    (der[0], &der[at..at + len], &der[at + len..])
}

fn common_point(algorithm: Algorithm) -> DecodingKey {
    common::all()
        .into_iter()
        .find(|key| key.algorithm == algorithm)
        .unwrap()
        .decoding
}

/// aws-lc-rs refuses a 2047-bit modulus, which rind loads, so the provider
/// refuses it to sign, whether when it builds the signer or when it signs, and
/// to give its public components, with its reason.
#[test]
fn a_2047_bit_private_key_is_refused_as_aws_lc_refuses_it() {
    let der = include_bytes!("../../../rind/src/high/rsa/rsa2047.der");
    assert!(rind::rsa::KeyPair::from_pkcs1(der).is_ok());
    let key = EncodingKey::from_rsa_der(der);
    for algorithm in [Algorithm::RS256, Algorithm::RS512, Algorithm::PS384] {
        for provider in [AWS_LC, rind()] {
            let signed = (provider.signer_factory)(&algorithm, &key)
                .is_ok_and(|signer| signer.try_sign(MESSAGE).is_ok());
            assert!(!signed, "{algorithm:?}");
        }
    }
    let theirs = (AWS_LC.key_utils.rsa_pub_components_from_private_key)(der).unwrap_err();
    let ours = (rind().key_utils.rsa_pub_components_from_private_key)(der).unwrap_err();
    assert_eq!(ours.kind(), theirs.kind());
}

#[test]
fn key_utils_match_aws_lc() {
    let (private, public) = common::rsa_key();
    assert_eq!(
        (rind().key_utils.rsa_pub_components_from_private_key)(private).unwrap(),
        (AWS_LC.key_utils.rsa_pub_components_from_private_key)(private).unwrap(),
    );
    assert_eq!(
        (rind().key_utils.rsa_pub_components_from_public_key)(public).unwrap(),
        (AWS_LC.key_utils.rsa_pub_components_from_public_key)(public).unwrap(),
    );

    for key in common::all() {
        let der = key.encoding.as_bytes();
        match key.algorithm {
            Algorithm::ES256 | Algorithm::ES384 => assert_eq!(
                (rind().key_utils.ec_pub_components_from_private_key)(der, key.algorithm).unwrap(),
                (AWS_LC.key_utils.ec_pub_components_from_private_key)(der, key.algorithm).unwrap(),
                "{}",
                key.label()
            ),
            Algorithm::EdDSA => assert_eq!(
                (rind().key_utils.ed_pub_components_from_private_key)(der, &EllipticCurve::Ed25519)
                    .unwrap(),
                (AWS_LC.key_utils.ed_pub_components_from_private_key)(der, &EllipticCurve::Ed25519)
                    .unwrap(),
                "{}",
                key.label()
            ),
            _ => {}
        }
    }

    for hash in [
        ThumbprintHash::SHA256,
        ThumbprintHash::SHA384,
        ThumbprintHash::SHA512,
    ] {
        assert_eq!(
            (rind().key_utils.compute_digest)(MESSAGE, hash.clone()).unwrap(),
            (AWS_LC.key_utils.compute_digest)(MESSAGE, hash).unwrap(),
        );
    }
}
