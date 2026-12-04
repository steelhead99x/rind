//! Calls rind's provider and jsonwebtoken's aws-lc-rs provider side by side,
//! since only one provider can be installed per process.

mod common;

use common::Key;
use jsonwebtoken::crypto::{CryptoProvider, aws_lc};
use jsonwebtoken::errors::ErrorKind;
use jsonwebtoken::jwk::{EllipticCurve, ThumbprintHash};
use jsonwebtoken::{Algorithm, DecodingKey, EncodingKey};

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

    let signers = [
        (Algorithm::ES256, EncodingKey::from_ec_der(&garbage)),
        (Algorithm::ES384, EncodingKey::from_ec_der(&garbage)),
        (Algorithm::EdDSA, EncodingKey::from_ed_der(&garbage)),
        (Algorithm::RS256, EncodingKey::from_rsa_der(&garbage)),
        (
            Algorithm::RS256,
            EncodingKey::from_rsa_der(&truncated(private)),
        ),
    ];
    for (algorithm, key) in signers {
        assert!(
            (rind().signer_factory)(&algorithm, &key).is_err(),
            "{algorithm:?}"
        );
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
        assert!(
            (rind().verifier_factory)(&algorithm, &key).is_err(),
            "{algorithm:?}"
        );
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
    let spki = rind::rsa::PublicKey::new(public).unwrap().to_spki();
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
    let der = include_bytes!("../../rind/src/high/rsa/rsa2047.der");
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

/// A DER element: `tag`, a length, and `contents`.
fn der(tag: u8, contents: &[u8]) -> Vec<u8> {
    let len = contents.len();
    let mut out = vec![tag];
    match len {
        0..0x80 => out.push(len as u8),
        0x80..0x100 => out.extend([0x81, len as u8]),
        _ => out.extend([0x82, (len >> 8) as u8, len as u8]),
    }
    out.extend_from_slice(contents);
    out
}

/// An EC `SubjectPublicKeyInfo` holding `point`, with the algorithm
/// identifier of the SPKI `template`.
fn spki_with(template: &[u8], point: &[u8]) -> Vec<u8> {
    // rind's P-256 and P-384 SPKIs use short-form lengths.
    assert!(template[1] < 0x80 && template[3] < 0x80);
    let algorithm = &template[2..4 + usize::from(template[3])];
    let key = der(0x03, &[&[0][..], point].concat());
    der(0x30, &[algorithm, &key[..]].concat())
}

/// Every form of an EC key aws-lc-rs's verifier reads, a point
/// uncompressed, compressed, or hybrid, bare or in an SPKI, and malformed
/// neighbours, gets the same verdict from both providers.
#[test]
fn ec_key_forms_match_aws_lc() {
    for (algorithm, signing, other) in [
        (
            Algorithm::ES256,
            &rind::ecdsa::sign::P256_SHA256_FIXED,
            &rind::ecdsa::sign::P384_SHA384_FIXED,
        ),
        (
            Algorithm::ES384,
            &rind::ecdsa::sign::P384_SHA384_FIXED,
            &rind::ecdsa::sign::P256_SHA256_FIXED,
        ),
    ] {
        let pair = rind::ecdsa::KeyPair::generate(signing).unwrap();
        let signature = pair.sign(MESSAGE).unwrap().as_ref().to_vec();
        let point = pair.public_key().as_ref();
        let template = pair.public_key().to_spki();
        let template = template.as_ref();
        let parity = point[point.len() - 1] & 1;
        let with_prefix = |bytes: &[u8], prefix: u8| [&[prefix][..], &bytes[1..]].concat();
        let compressed = with_prefix(&point[..point.len().div_ceil(2)], 2 | parity);
        let hybrid = with_prefix(point, 6 | parity);
        let mut off_curve = point.to_vec();
        *off_curve.last_mut().unwrap() ^= 1;
        let other_curve = rind::ecdsa::KeyPair::generate(other).unwrap();
        let spki = |point: &[u8]| spki_with(template, point);

        let forms: [(&str, Vec<u8>, bool); 19] = [
            ("uncompressed", point.to_vec(), true),
            ("compressed", compressed.clone(), true),
            ("hybrid", hybrid.clone(), true),
            (
                "compressed, other y",
                with_prefix(&compressed, 5 - compressed[0]),
                false,
            ),
            ("compressed, long", [&compressed[..], &[0]].concat(), false),
            (
                "hybrid, wrong parity",
                with_prefix(point, 7 - parity),
                false,
            ),
            ("hybrid, short", hybrid[..hybrid.len() - 1].to_vec(), false),
            ("prefix 5", with_prefix(point, 5), false),
            ("off the curve", off_curve.clone(), false),
            ("uncompressed, long", [point, &[0]].concat(), false),
            ("infinity", vec![0], false),
            ("empty", Vec::new(), false),
            (
                "other curve",
                other_curve.public_key().as_ref().to_vec(),
                false,
            ),
            ("SPKI", spki(point), true),
            ("SPKI, compressed", spki(&compressed), true),
            ("SPKI, hybrid", spki(&hybrid), true),
            (
                "SPKI, hybrid, wrong parity",
                spki(&with_prefix(point, 7 - parity)),
                false,
            ),
            ("SPKI, off the curve", spki(&off_curve), false),
            (
                "SPKI, other curve",
                other_curve.public_key().to_spki().as_ref().to_vec(),
                false,
            ),
        ];
        for (form, der, expected) in forms {
            let key = DecodingKey::from_ec_der(&der);
            let verdict = |provider: &CryptoProvider| {
                (provider.verifier_factory)(&algorithm, &key)
                    .is_ok_and(|verifier| verifier.verify(MESSAGE, &signature).is_ok())
            };
            assert_eq!(verdict(AWS_LC), expected, "aws-lc-rs: {algorithm:?} {form}");
            assert_eq!(verdict(rind()), expected, "rind: {algorithm:?} {form}");
        }
    }
}
