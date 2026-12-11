//! Calls rind's provider and jsonwebtoken's aws-lc-rs provider side by side,
//! since only one provider can be installed per process.

use jsonwebtoken::crypto::{CryptoProvider, aws_lc};
use jsonwebtoken::errors::ErrorKind;
use jsonwebtoken::jwk::{EllipticCurve, ThumbprintHash};
use jsonwebtoken::{Algorithm, DecodingKey, EncodingKey};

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

/// The first DER element of `der`: its tag, its body, and what follows it.
fn tlv(der: &[u8]) -> (u8, &[u8], &[u8]) {
    let (len, at) = match der[1] {
        0x81 => (der[2] as usize, 3),
        0x82 => ((der[2] as usize) << 8 | der[3] as usize, 4),
        len => (len as usize, 2),
    };
    (der[0], &der[at..at + len], &der[at + len..])
}

/// A DER element of `tag` holding `body`, under 65536 bytes.
fn der(tag: u8, body: &[u8]) -> Vec<u8> {
    let len = body.len();
    let length = match len {
        0..0x80 => vec![len as u8],
        0x80..0x100 => vec![0x81, len as u8],
        _ => vec![0x82, (len >> 8) as u8, len as u8],
    };
    [&[tag][..], &length, body].concat()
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

fn hex(digits: &str) -> Vec<u8> {
    (0..digits.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&digits[i..i + 2], 16).unwrap())
        .collect()
}

/// 1.2.840.10045.2.1, `id-ecPublicKey`.
const ID_EC_PUBLIC_KEY: &[u8] = &[0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
/// 1.3.132.1.12, `id-ecDH`.
const ID_EC_DH: &[u8] = &[0x06, 0x05, 0x2b, 0x81, 0x04, 0x01, 0x0c];

/// A NIST curve's SEC 2 domain parameters, as hex.
struct Domain {
    p: &'static str,
    a: &'static str,
    b: &'static str,
    gx: &'static str,
    gy: &'static str,
    n: &'static str,
}

const P256: Domain = Domain {
    p: "ffffffff00000001000000000000000000000000ffffffffffffffffffffffff",
    a: "ffffffff00000001000000000000000000000000fffffffffffffffffffffffc",
    b: "5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b",
    gx: "6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296",
    gy: "4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5",
    n: "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
};

const P384: Domain = Domain {
    p: "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff",
    a: "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000fffffffc",
    b: "b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef",
    gx: "aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7",
    gy: "3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f",
    n: "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
};

impl Domain {
    /// The curve as a `SpecifiedECDomain` (RFC 3279 section 2.3.5), its `a`
    /// written with `a_zeros` leading zeros and its `b` replaced by `b`'s
    /// last byte XOR `b_xor`.
    fn explicit(&self, a_zeros: usize, b_xor: u8) -> Vec<u8> {
        let integer = |digits: &str| der(0x02, &[&[0][..], &hex(digits)].concat());
        let prime_field = [0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x01, 0x01];
        let field = der(0x30, &[&prime_field[..], &integer(self.p)].concat());
        let a = [vec![0; a_zeros], hex(self.a)].concat();
        let mut b = hex(self.b);
        *b.last_mut().unwrap() ^= b_xor;
        let curve = der(0x30, &[der(0x04, &a), der(0x04, &b)].concat());
        let base = der(0x04, &[vec![4], hex(self.gx), hex(self.gy)].concat());
        let fields = [
            der(0x02, &[1]),
            field,
            curve,
            base,
            integer(self.n),
            der(0x02, &[1]),
        ];
        der(0x30, &fields.concat())
    }
}

/// A `SubjectPublicKeyInfo` naming `oid` and `parameters`, its key `point`
/// after a first byte of `unused` bits.
fn spki(oid: &[u8], parameters: &[u8], unused: u8, point: &[u8]) -> Vec<u8> {
    let algorithm = der(0x30, &[oid, parameters].concat());
    let key = der(0x03, &[&[unused][..], point].concat());
    der(0x30, &[algorithm, key].concat())
}

/// Every form of an EC key aws-lc-rs's verifier reads, a point
/// uncompressed, compressed, or hybrid, bare or in an SPKI with a named or
/// explicit curve and bytes after it, and malformed neighbours, gets the
/// same verdict from both providers.
#[test]
fn ec_key_forms_match_aws_lc() {
    for (algorithm, signing, other, domain) in [
        (
            Algorithm::ES256,
            &rind::ecdsa::sign::P256_SHA256_FIXED,
            &rind::ecdsa::sign::P384_SHA384_FIXED,
            &P256,
        ),
        (
            Algorithm::ES384,
            &rind::ecdsa::sign::P384_SHA384_FIXED,
            &rind::ecdsa::sign::P256_SHA256_FIXED,
            &P384,
        ),
    ] {
        let pair = rind::ecdsa::KeyPair::generate(signing).unwrap();
        let signature = pair.sign(MESSAGE).unwrap().as_ref().to_vec();
        let point = pair.public_key().as_ref();
        let named = pair.public_key().to_spki();
        let named = named.as_ref();
        // rind's P-256 and P-384 SPKIs use short-form lengths; the curve's
        // OID ends the algorithm identifier.
        assert!(named[1] < 0x80 && named[3] < 0x80);
        let curve_oid = &named[4 + ID_EC_PUBLIC_KEY.len()..4 + usize::from(named[3])];
        let parity = point[point.len() - 1] & 1;
        let with_prefix = |bytes: &[u8], prefix: u8| [&[prefix][..], &bytes[1..]].concat();
        let compressed = with_prefix(&point[..point.len().div_ceil(2)], 2 | parity);
        let hybrid = with_prefix(point, 6 | parity);
        let mut off_curve = point.to_vec();
        *off_curve.last_mut().unwrap() ^= 1;
        let other_curve = rind::ecdsa::KeyPair::generate(other).unwrap();
        let in_spki = |point: &[u8]| spki(ID_EC_PUBLIC_KEY, curve_oid, 0, point);
        let explicit = domain.explicit(0, 0);
        assert_eq!(in_spki(point), named);

        let forms: [(&str, Vec<u8>, bool); 29] = [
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
            ("SPKI", in_spki(point), true),
            ("SPKI, compressed", in_spki(&compressed), true),
            ("SPKI, hybrid", in_spki(&hybrid), true),
            (
                "SPKI, hybrid, wrong parity",
                in_spki(&with_prefix(point, 7 - parity)),
                false,
            ),
            ("SPKI, off the curve", in_spki(&off_curve), false),
            (
                "SPKI, other curve",
                other_curve.public_key().to_spki().as_ref().to_vec(),
                false,
            ),
            ("SPKI, a byte after it", [named, &[0]].concat(), true),
            (
                "SPKI, an element after its key",
                {
                    let mut inner = named[2..].to_vec();
                    inner.extend([5, 0]);
                    der(0x30, &inner)
                },
                false,
            ),
            (
                "SPKI, unused bits",
                spki(ID_EC_PUBLIC_KEY, curve_oid, 1, point),
                false,
            ),
            ("SPKI, id-ecDH", spki(ID_EC_DH, curve_oid, 0, point), false),
            (
                "SPKI, explicit curve",
                spki(ID_EC_PUBLIC_KEY, &explicit, 0, point),
                true,
            ),
            (
                "SPKI, explicit curve, compressed",
                spki(ID_EC_PUBLIC_KEY, &explicit, 0, &compressed),
                true,
            ),
            (
                "SPKI, explicit curve, a byte after it",
                [spki(ID_EC_PUBLIC_KEY, &explicit, 0, point), vec![0]].concat(),
                true,
            ),
            (
                "SPKI, explicit curve, leading zero in a",
                spki(ID_EC_PUBLIC_KEY, &domain.explicit(1, 0), 0, point),
                true,
            ),
            (
                "SPKI, explicit curve, wrong b",
                spki(ID_EC_PUBLIC_KEY, &domain.explicit(0, 1), 0, point),
                false,
            ),
            (
                "SPKI, explicit curve after the name",
                spki(ID_EC_PUBLIC_KEY, &[curve_oid, &explicit].concat(), 0, point),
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
