// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;

use crate::error::{Error, KeyFormatError};
use crate::high::asn1::{self, Type, pkix};
use crate::high::ed25519::Ed25519SigningKey;
#[cfg(any(feature = "ml-dsa", feature = "slh-dsa"))]
use crate::high::pkcs8;
use crate::high::spki;
use crate::low;
#[cfg(feature = "ml-dsa")]
use crate::ml_dsa::{self, MlDsa44, MlDsa65, MlDsa87, ParameterSet};
#[cfg(feature = "slh-dsa")]
use crate::slh_dsa::{
    self, SlhDsaSha2_128f, SlhDsaSha2_192f, SlhDsaSha2_256f, SlhDsaShake128f, SlhDsaShake192f,
    SlhDsaShake256f,
};
use crate::{ecdsa, ed25519, rsa};

const ECDSA_SIGNING: [&ecdsa::SigningAlgorithm; 6] = [
    &ecdsa::sign::P256_SHA256_ASN1,
    &ecdsa::sign::P256_SHA256_FIXED,
    &ecdsa::sign::P384_SHA384_ASN1,
    &ecdsa::sign::P384_SHA384_FIXED,
    &ecdsa::sign::P521_SHA512_ASN1,
    &ecdsa::sign::P521_SHA512_FIXED,
];

fn rejected(result: Result<impl fmt::Debug, Error>) -> Error {
    result.expect_err("accepted")
}

#[test]
fn public_keys_refuse_malformed_keys() {
    let pair = ecdsa::KeyPair::generate(&ecdsa::sign::P256_SHA256_ASN1).unwrap();
    let point = pair.public_key().as_ref();
    for (algorithm, bytes) in [
        (&ecdsa::verify::P256_SHA256_ASN1, &point[1..]),
        (&ecdsa::verify::P384_SHA384_ASN1, point),
    ] {
        assert!(
            ecdsa::PublicKey::new(algorithm, bytes).is_err(),
            "{algorithm:?}"
        );
    }
    assert!(ed25519::PublicKey::new(&point[..31]).is_err());
    assert!(rsa::PublicKey::from_pkcs1(point).is_err());

    // An Ed25519 encoding of the right length but off the curve.
    let off_curve = ed25519::PublicKey::new(&[0xff; 32]);
    assert_eq!(off_curve.err(), Some(KeyFormatError::NotOnCurve.into()));
}

#[test]
fn ecdsa_private_key_round_trips() {
    for signing in ECDSA_SIGNING {
        let pair = ecdsa::KeyPair::generate(signing).unwrap();
        let len = signing.scalar_len();
        // The scalar stays secret, so ctgrind checks the copy out and the
        // load back in.
        let scalar = pair.to_scalar();
        let scalar = scalar.as_ref();
        assert_eq!(scalar.len(), len);

        let public = pair.public_key().as_ref();
        let reloaded = ecdsa::KeyPair::from_scalar_and_public_key(signing, scalar, public).unwrap();
        assert_eq!(reloaded.public_key().as_ref(), public);
        assert_eq!(reloaded.to_pkcs8().as_ref(), pair.to_pkcs8().as_ref());

        // The scalar must be exactly the curve's length, even with a zero
        // byte added or removed.
        let padded = [&[0][..], scalar].concat();
        for scalar in [&padded[..], &scalar[1..]] {
            assert_eq!(
                rejected(ecdsa::KeyPair::from_scalar_and_public_key(
                    signing, scalar, public
                )),
                KeyFormatError::WrongLength.into()
            );
        }

        // Zero and anything at or above the order are refused.
        for scalar in [[0u8; 66], [0xff; 66]] {
            assert_eq!(
                rejected(ecdsa::KeyPair::from_scalar_and_public_key(
                    signing,
                    &scalar[..len],
                    public
                )),
                KeyFormatError::ScalarOutOfRange.into()
            );
        }

        // Another key's point, or the point truncated, is refused.
        let other = ecdsa::KeyPair::generate(signing).unwrap();
        for public in [other.public_key().as_ref(), &public[..public.len() - 1]] {
            assert_eq!(
                rejected(ecdsa::KeyPair::from_scalar_and_public_key(
                    signing, scalar, public
                )),
                KeyFormatError::MismatchedPublicKey.into()
            );
        }
    }
}

/// A scalar with its negation's point, which has the same x and the other
/// y, is refused: n - d's point is -(dG).
#[test]
fn ecdsa_p256_refuses_the_negated_point() {
    const N: [u8; 32] = [
        0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xbc, 0xe6, 0xfa, 0xad, 0xa7, 0x17, 0x9e, 0x84, 0xf3, 0xb9, 0xca, 0xc2, 0xfc, 0x63,
        0x25, 0x51,
    ];
    let signing = &ecdsa::sign::P256_SHA256_FIXED;
    let pair = ecdsa::KeyPair::generate(signing).unwrap();
    // The subtraction below branches on the scalar in a debug build.
    let scalar = pair.to_scalar();
    let scalar = low::ct::public_bytes(scalar.as_ref());
    let mut negated = [0u8; 32];
    let mut borrow = 0;
    for i in (0..32).rev() {
        let difference = i16::from(N[i]) - i16::from(scalar.as_ref()[i]) - borrow;
        negated[i] = difference as u8;
        borrow = i16::from(difference < 0);
    }
    assert_eq!(
        rejected(ecdsa::KeyPair::from_scalar_and_public_key(
            signing,
            &negated,
            pair.public_key().as_ref()
        )),
        KeyFormatError::MismatchedPublicKey.into()
    );
}

#[test]
fn ecdsa_key_is_bound_to_its_curve() {
    use crate::ecdsa::{KeyPair, PublicKey, sign, verify};

    let p256 = include_bytes!("../ecdsa/secp256r1.pkcs8.der");
    let p384 = include_bytes!("../ecdsa/secp384r1.pkcs8.der");
    let p521 = include_bytes!("../ecdsa/secp521r1.pkcs8.der");
    KeyPair::from_pkcs8(&sign::P256_SHA256_ASN1, p256).unwrap();
    KeyPair::from_pkcs8(&sign::P384_SHA384_ASN1, p384).unwrap();
    KeyPair::from_pkcs8(&sign::P521_SHA512_ASN1, p521).unwrap();
    assert!(KeyPair::from_pkcs8(&sign::P256_SHA256_ASN1, p384).is_err());
    assert!(KeyPair::from_pkcs8(&sign::P384_SHA384_ASN1, p256).is_err());
    assert!(KeyPair::from_pkcs8(&sign::P384_SHA384_ASN1, p521).is_err());
    assert!(KeyPair::from_pkcs8(&sign::P521_SHA512_ASN1, p384).is_err());

    let p256 = include_bytes!("../ecdsa/secp256r1.der");
    let p384 = include_bytes!("../ecdsa/secp384r1.der");
    KeyPair::from_sec1(&sign::P256_SHA256_ASN1, p256).unwrap();
    assert!(KeyPair::from_sec1(&sign::P256_SHA256_ASN1, p384).is_err());

    // A P-384 point is the wrong length for a P-256 key.
    let pair = KeyPair::from_pkcs8(
        &sign::P384_SHA384_ASN1,
        include_bytes!("../ecdsa/secp384r1.pkcs8.der"),
    )
    .unwrap();
    assert_eq!(
        rejected(PublicKey::new(
            &verify::P256_SHA384_ASN1,
            pair.public_key().as_ref()
        )),
        KeyFormatError::WrongLength.into()
    );
}

#[test]
fn key_loaders_refuse_trailing_bytes() {
    type Load = fn(&[u8]) -> Result<(), Error>;
    let cases: [(&[u8], Load); 8] = [
        (include_bytes!("../ecdsa/secp256r1.pkcs8.der"), |der| {
            ecdsa::KeyPair::from_pkcs8(&ecdsa::sign::P256_SHA256_ASN1, der).map(drop)
        }),
        (include_bytes!("../ecdsa/secp384r1.pkcs8.der"), |der| {
            ecdsa::KeyPair::from_pkcs8(&ecdsa::sign::P384_SHA384_ASN1, der).map(drop)
        }),
        (include_bytes!("../ecdsa/secp521r1.pkcs8.der"), |der| {
            ecdsa::KeyPair::from_pkcs8(&ecdsa::sign::P521_SHA512_ASN1, der).map(drop)
        }),
        (include_bytes!("../ecdsa/secp256r1.der"), |der| {
            ecdsa::KeyPair::from_sec1(&ecdsa::sign::P256_SHA256_ASN1, der).map(drop)
        }),
        (include_bytes!("../rsa/rsa2048.pkcs8.der"), |der| {
            rsa::KeyPair::from_pkcs8(der).map(drop)
        }),
        (include_bytes!("../rsa/rsa2048.der"), |der| {
            rsa::KeyPair::from_pkcs1(der).map(drop)
        }),
        (include_bytes!("../rsa/rsa2047.pub.der"), |der| {
            rsa::PublicKey::from_pkcs1(der).map(drop)
        }),
        (include_bytes!("../asn1/testdata/ed25519-p8v2.bin"), |der| {
            ed25519::KeyPair::from_pkcs8(der).map(drop)
        }),
    ];
    for (der, load) in cases {
        load(der).unwrap();
        assert_eq!(
            rejected(load(&[der, &[0x00]].concat())),
            KeyFormatError::Asn1(asn1::Error::UnexpectedTrailingData).into(),
            "{der:02x?}",
        );
    }
}

#[test]
fn rsa_public_key_components() {
    use crate::rsa::{KeyPair, PublicKey, PublicKeyComponents, sign, verify};

    let pair = KeyPair::from_pkcs1(include_bytes!("../rsa/rsa2048.der")).unwrap();
    let signature = pair.sign(&sign::PKCS1_SHA256, b"message").unwrap();
    let signature = signature.as_ref();

    let der = pair.public_key();
    let parsed = pkix::RSAPublicKey::from_bytes(der.as_ref()).unwrap();
    let n = parsed.modulus.as_ref().strip_prefix(&[0]).unwrap();
    let e = parsed.publicExponent.as_ref();
    let key = PublicKeyComponents { n, e };
    let public_key = PublicKey::from_components(&key).unwrap();
    assert_eq!(public_key.as_ref(), der.as_ref());
    for algorithm in [&verify::PKCS1_SHA256, &verify::legacy::PKCS1_1024_SHA256] {
        public_key.verify(algorithm, b"message", signature).unwrap();
        assert_eq!(
            public_key.verify(algorithm, b"other", signature),
            Err(Error::BadSignature)
        );
    }
    for algorithm in [
        &verify::legacy::PKCS1_SHA1,
        &verify::legacy::PKCS1_1024_SHA512,
    ] {
        assert_eq!(
            public_key.verify(algorithm, b"message", signature),
            Err(Error::BadSignature)
        );
    }

    // A 2048-bit key is below this algorithm's floor.
    assert_eq!(
        public_key.verify(&verify::legacy::PKCS1_3072_SHA384, b"message", signature),
        Err(KeyFormatError::RsaModulus.into())
    );

    let n0 = [&[0], n].concat();
    let e0 = [&[0], e].concat();
    let malformed: [(&[u8], &[u8], Error); 5] = [
        (&n0, e, KeyFormatError::LeadingZero.into()),
        (n, &e0, KeyFormatError::LeadingZero.into()),
        (n, &[2, 0, 0, 0, 1], KeyFormatError::RsaExponent.into()),
        (&[], e, KeyFormatError::RsaModulus.into()),
        (n, &[], KeyFormatError::RsaExponent.into()),
    ];
    for (n, e, expected) in malformed {
        let key = PublicKeyComponents { n, e };
        assert_eq!(rejected(PublicKey::from_components(&key)), expected);
    }
}

#[cfg(feature = "ml-dsa")]
/// A PKCS#8 ML-DSA key of `oid` holding `private_key`, and `public_key` if
/// given (v2).
fn ml_dsa_pkcs8(
    oid: &asn1::ObjectId,
    private_key: pkix::MlDsaPrivateKey<'_>,
    public_key: Option<&[u8]>,
) -> Vec<u8> {
    let mut inner = vec![0; 10_000];
    let len = private_key.encode(&mut inner, 0).unwrap();
    assert_eq!(private_key.encoded_len(), len);
    let mut out = vec![0; 20_000];
    let der = pkcs8::Key::construct(&inner[..len], public_key, oid.clone(), None)
        .encode(&mut out)
        .unwrap();
    der.to_vec()
}

#[cfg(feature = "ml-dsa")]
#[test]
fn ml_dsa_encodings() {
    fn check<P: ParameterSet>(other: &asn1::ObjectId) {
        use crate::ml_dsa::{KeyPair, PublicKey};

        // This compares encodings of the key, so declassifies them.
        let pair = KeyPair::<P>::generate().unwrap();
        let seed: [u8; 32] = pair.to_seed().unwrap().as_ref().try_into().unwrap();
        let seed = low::ct::into_public(seed);
        let seed = asn1::OctetString::new(&seed);
        let sk = low::ct::into_public(pair.inner().secret_key().clone());
        let sk = sk.as_ref();
        let expanded = asn1::OctetString::new(sk);
        let pk = pair.public_key().as_ref();
        let oid = KeyPair::<P>::oid();
        let load = |der: &[u8]| KeyPair::<P>::from_pkcs8(der);
        let seed_form = ml_dsa_pkcs8(oid, pkix::MlDsaPrivateKey::Seed(seed.clone()), None);
        assert_eq!(pair.to_pkcs8().as_ref(), seed_form);

        // Each form loads, and a key without its seed writes the expanded
        // form.
        let both = |expanded| {
            pkix::MlDsaPrivateKey::Both(pkix::MlDsaSeedAndKey {
                seed: seed.clone(),
                expandedKey: expanded,
            })
        };
        let expanded_form = ml_dsa_pkcs8(
            oid,
            pkix::MlDsaPrivateKey::ExpandedKey(expanded.clone()),
            None,
        );
        for (der, has_seed) in [
            (seed_form.clone(), true),
            (expanded_form.clone(), false),
            (ml_dsa_pkcs8(oid, both(expanded.clone()), None), true),
            (ml_dsa_pkcs8(oid, both(expanded.clone()), Some(pk)), true),
        ] {
            let key = load(&der).unwrap();
            assert_eq!(key.public_key().as_ref(), pk);
            assert_eq!(key.to_seed().is_some(), has_seed);
            assert_eq!(key.has_seed(), has_seed);
            let written = key.to_pkcs8();
            let want = if has_seed { &seed_form } else { &expanded_form };
            assert_eq!(written.as_ref(), want);
        }

        // A seed and expanded key that disagree.
        let mut wrong = sk.to_vec();
        wrong[sk.len() - 1] ^= 1;
        let der = ml_dsa_pkcs8(oid, both(asn1::OctetString::new(&wrong)), None);
        assert_eq!(
            rejected(load(&der)),
            KeyFormatError::MismatchedMlDsaSeed.into()
        );
        let der = ml_dsa_pkcs8(oid, both(asn1::OctetString::new(&sk[1..])), None);
        assert_eq!(
            rejected(load(&der)),
            KeyFormatError::MismatchedMlDsaSeed.into()
        );

        // An expanded key whose parts disagree: its `t0`, its `tr`.
        let der = ml_dsa_pkcs8(
            oid,
            pkix::MlDsaPrivateKey::ExpandedKey(asn1::OctetString::new(&wrong)),
            None,
        );
        assert_eq!(rejected(load(&der)), KeyFormatError::MlDsaSecretKey.into());
        let mut wrong = sk.to_vec();
        wrong[2 * 32] ^= 1;
        let der = ml_dsa_pkcs8(
            oid,
            pkix::MlDsaPrivateKey::ExpandedKey(asn1::OctetString::new(&wrong)),
            None,
        );
        assert_eq!(rejected(load(&der)), KeyFormatError::MlDsaSecretKey.into());

        // A public key (v2) that does not match.
        let other_pair = KeyPair::<P>::generate().unwrap();
        let der = ml_dsa_pkcs8(
            oid,
            pkix::MlDsaPrivateKey::Seed(seed.clone()),
            Some(other_pair.public_key().as_ref()),
        );
        assert_eq!(
            rejected(load(&der)),
            KeyFormatError::MismatchedPkcs8PublicKey.into()
        );

        // Lengths, another parameter set, and trailing bytes.
        for bad in [&sk[..31], &[0; 33][..]] {
            let der = ml_dsa_pkcs8(
                oid,
                pkix::MlDsaPrivateKey::Seed(asn1::OctetString::new(bad)),
                None,
            );
            assert_eq!(rejected(load(&der)), KeyFormatError::WrongLength.into());
            assert_eq!(
                rejected(KeyPair::<P>::from_seed(bad)),
                KeyFormatError::WrongLength.into()
            );
        }
        let der = ml_dsa_pkcs8(
            oid,
            pkix::MlDsaPrivateKey::ExpandedKey(asn1::OctetString::new(&sk[1..])),
            None,
        );
        assert_eq!(rejected(load(&der)), KeyFormatError::WrongLength.into());
        let der = ml_dsa_pkcs8(other, pkix::MlDsaPrivateKey::Seed(seed.clone()), None);
        assert_eq!(
            rejected(load(&der)),
            KeyFormatError::MismatchedPkcs8Algorithm.into()
        );
        let mut der = seed_form.clone();
        der.push(0);
        assert!(load(&der).is_err());
        // A private key of another tag, such as an explicit `[0]`.
        let mut der = seed_form.clone();
        let tag = der.len() - 34;
        assert_eq!(der[tag], 0x80);
        der[tag] = 0xa0;
        assert!(load(&der).is_err());

        // Public keys: lengths, and another parameter set's SPKI.
        let spki = pair.public_key().to_spki();
        let parsed = PublicKey::<P>::from_spki(spki.as_ref()).unwrap();
        assert_eq!(parsed.as_ref(), pk);
        for bad in [&pk[1..], &[pk, &[0]].concat()] {
            assert_eq!(
                rejected(PublicKey::<P>::new(bad)),
                KeyFormatError::WrongLength.into()
            );
        }
        let mut out = vec![0; 4096];
        let other_spki = spki::encode(pk, other, None, &mut out).unwrap();
        assert_eq!(
            rejected(PublicKey::<P>::from_spki(other_spki)),
            KeyFormatError::MismatchedSpkiAlgorithm.into()
        );
        let signature = pair.sign(b"", b"message").unwrap();
        parsed.verify(b"", b"message", signature.as_ref()).unwrap();
        assert_eq!(
            parsed.verify(b"", b"other", signature.as_ref()),
            Err(Error::BadSignature)
        );
    }
    check::<MlDsa44>(&asn1::oid::id_ml_dsa_65);
    // The other parameter sets run the same encoding code, too slowly for
    // Miri.
    if !cfg!(miri) {
        check::<MlDsa65>(&asn1::oid::id_ml_dsa_87);
        check::<MlDsa87>(&asn1::oid::id_ml_dsa_44);
    }
}

#[cfg(feature = "slh-dsa")]
/// A PKCS#8 SLH-DSA key of `oid` holding `private_key`, and `public_key`
/// if given (v2).
fn slh_dsa_pkcs8(oid: &asn1::ObjectId, private_key: &[u8], public_key: Option<&[u8]>) -> Vec<u8> {
    let mut out = vec![0; 1024];
    let der = pkcs8::Key::construct(private_key, public_key, oid.clone(), None)
        .encode(&mut out)
        .unwrap();
    der.to_vec()
}

#[cfg(feature = "slh-dsa")]
#[test]
fn slh_dsa_encodings() {
    // Only the f sets: an s set's key costs a tenth of a second to load
    // in a debug build, and its signature seconds. The differential
    // tests match every set's encodings with RustCrypto's.
    fn check<P: slh_dsa::ParameterSet>(other: &asn1::ObjectId) {
        // This compares encodings of the key, so declassifies them.
        let pair = slh_dsa::KeyPair::<P>::generate().unwrap();
        let sk = low::ct::into_public(pair.inner().secret_key().clone());
        let sk = sk.as_ref();
        let pk = pair.inner().public_key();
        let oid = slh_dsa::KeyPair::<P>::oid();
        let load = |der: &[u8]| slh_dsa::KeyPair::<P>::from_pkcs8(der);
        let v1 = slh_dsa_pkcs8(oid, sk, None);
        assert_eq!(pair.to_pkcs8().as_ref(), v1);
        assert_eq!(pair.public_key().as_ref(), pk);
        for der in [&v1, &slh_dsa_pkcs8(oid, sk, Some(pk))] {
            let key = load(der).unwrap();
            assert_eq!(key.public_key().as_ref(), pk);
            assert_eq!(key.to_pkcs8().as_ref(), v1);
        }

        // A root its seeds do not make, and a public key (v2) that does
        // not match.
        let mut wrong = sk.to_vec();
        wrong[sk.len() - 1] ^= 1;
        assert_eq!(
            rejected(load(&slh_dsa_pkcs8(oid, &wrong, None))),
            KeyFormatError::MismatchedPublicKey.into()
        );
        assert_eq!(
            rejected(load(&slh_dsa_pkcs8(
                oid,
                sk,
                Some(&wrong[wrong.len() / 2..])
            ))),
            KeyFormatError::MismatchedPkcs8PublicKey.into()
        );

        // Lengths, another parameter set, and trailing bytes.
        for bad in [&sk[1..], &[sk, &[0]].concat()] {
            assert_eq!(
                rejected(load(&slh_dsa_pkcs8(oid, bad, None))),
                KeyFormatError::WrongLength.into()
            );
        }
        assert_eq!(
            rejected(load(&slh_dsa_pkcs8(other, sk, None))),
            KeyFormatError::MismatchedPkcs8Algorithm.into()
        );
        let mut der = v1.clone();
        der.push(0);
        assert!(load(&der).is_err());

        // Public keys: lengths and another parameter set's SPKI.
        let spki = pair.public_key().to_spki();
        let parsed = slh_dsa::PublicKey::<P>::from_spki(spki.as_ref()).unwrap();
        assert_eq!(parsed.as_ref(), pk);
        for bad in [&pk[1..], &[pk, &[0]].concat()] {
            assert_eq!(
                rejected(slh_dsa::PublicKey::<P>::new(bad)),
                KeyFormatError::WrongLength.into()
            );
        }
        let mut out = vec![0; 1024];
        let other_spki = spki::encode(pk, other, None, &mut out).unwrap();
        assert_eq!(
            rejected(slh_dsa::PublicKey::<P>::from_spki(other_spki)),
            KeyFormatError::MismatchedSpkiAlgorithm.into()
        );
        // A signature takes Miri half an hour; the native runs sign.
        if cfg!(miri) {
            return;
        }
        let signature = pair.sign(&[], b"message").unwrap();
        assert_eq!(signature.as_ref().len(), P::SIG_LEN);
        parsed.verify(&[], b"message", signature.as_ref()).unwrap();
        assert_eq!(
            parsed.verify(&[], b"massage", signature.as_ref()),
            Err(Error::BadSignature)
        );
    }
    check::<SlhDsaSha2_128f>(&asn1::oid::id_slh_dsa_shake_128f);
    // The other sets run the same encoding code, too slowly for Miri.
    if cfg!(miri) {
        return;
    }
    check::<SlhDsaShake128f>(&asn1::oid::id_slh_dsa_sha2_128f);
    if crate::test::CTGRIND_DEBUG {
        return;
    }
    check::<SlhDsaSha2_192f>(&asn1::oid::id_slh_dsa_sha2_192s);
    check::<SlhDsaSha2_256f>(&asn1::oid::id_slh_dsa_sha2_128f);
    check::<SlhDsaShake192f>(&asn1::oid::id_slh_dsa_shake_256f);
    check::<SlhDsaShake256f>(&asn1::oid::id_slh_dsa_shake_192f);
}

#[test]
fn ed25519_seed_and_public_key() {
    use crate::ed25519::KeyPair;

    let seed = [7u8; 32];
    let public = Ed25519SigningKey::from_bytes(&seed)
        .unwrap()
        .public_key()
        .as_bytes();
    let pair = KeyPair::from_seed_and_public_key(&seed, &public).unwrap();
    let encoded = pair.public_key();
    assert_eq!(encoded.as_ref(), public);
    let signature = pair.sign(b"message");
    assert_eq!(signature.as_ref().len(), 64);
    encoded.verify(b"message", signature.as_ref()).unwrap();

    let other = KeyPair::generate().unwrap();
    for public in [other.public_key().as_ref(), &public[..31]] {
        assert_eq!(
            rejected(KeyPair::from_seed_and_public_key(&seed, public)),
            KeyFormatError::MismatchedPublicKey.into()
        );
    }
    for seed in [&seed[..31], &[seed.as_slice(), &[0]].concat()] {
        assert_eq!(
            rejected(KeyPair::from_seed_and_public_key(seed, &public)),
            KeyFormatError::WrongLength.into()
        );
    }
}

#[test]
fn ed25519_seed_loads_alone() {
    use crate::ed25519::KeyPair;

    // The seed stays secret, so ctgrind checks the load and both PKCS#8
    // encodings.
    let pair = KeyPair::generate().unwrap();
    let seed = pair.to_seed();
    let reloaded = KeyPair::from_seed(seed.as_ref()).unwrap();
    assert_eq!(reloaded.public_key().as_ref(), pair.public_key().as_ref());
    assert_eq!(reloaded.to_pkcs8().as_ref(), pair.to_pkcs8().as_ref());

    // v1 is RFC 8410's fixed prefix and the seed, which loads back.
    let v1 = pair.to_pkcs8v1();
    assert_eq!(v1.as_ref().len(), 48);
    assert_eq!(
        v1.as_ref()[..16],
        include_bytes!("../asn1/testdata/ed25519-p8v1.bin")[..16]
    );
    let reloaded = KeyPair::from_pkcs8(v1.as_ref()).unwrap();
    assert_eq!(reloaded.public_key().as_ref(), pair.public_key().as_ref());

    for seed in [&[0; 31][..], &[0; 33]] {
        assert_eq!(
            rejected(KeyPair::from_seed(seed)),
            KeyFormatError::WrongLength.into()
        );
    }
}

#[test]
fn ecdsa_sec1_round_trips() {
    for signing in ECDSA_SIGNING {
        // The key is secret, so ctgrind checks the encoding.
        let pair = ecdsa::KeyPair::generate(signing).unwrap();
        let sec1 = pair.to_sec1();
        let reloaded = ecdsa::KeyPair::from_sec1(signing, sec1.as_ref()).unwrap();
        assert_eq!(reloaded.to_pkcs8().as_ref(), pair.to_pkcs8().as_ref());

        // It names its curve and holds its public key, as the
        // `ECPrivateKey` inside PKCS#8 does, which names neither.
        let decoded = pkix::EcPrivateKey::from_bytes(sec1.as_ref()).unwrap();
        assert_eq!(decoded.parameters.0, Some(signing.curve_oid()));
        assert_eq!(
            decoded.publicKey.0.as_ref().map(|key| key.as_octets()),
            Some(pair.public_key().as_ref())
        );
    }
}

#[test]
fn ecdsa_spki_decompresses() {
    use crate::ecdsa::{KeyPair, PublicKey, sign, verify};

    for (signing, verification) in [
        (&sign::P256_SHA256_ASN1, &verify::P256_SHA256_ASN1),
        (&sign::P384_SHA384_ASN1, &verify::P384_SHA384_ASN1),
        (&sign::P521_SHA512_ASN1, &verify::P521_SHA512_ASN1),
    ] {
        let pair = KeyPair::generate(signing).unwrap();
        let point = pair.public_key().as_ref();
        let (x, y) = point[1..].split_at(point.len() / 2);
        let curve = Some(asn1::Any::ObjectId(signing.curve_oid()));
        let spki = |key: &[u8]| {
            let mut der = [0; 256];
            let der = spki::encode(key, &asn1::oid::id_ecPublicKey, curve.clone(), &mut der);
            der.unwrap().to_vec()
        };

        let compressed = [&[2 | (y[y.len() - 1] & 1)][..], x].concat();
        let parsed = PublicKey::from_spki(verification, &spki(&compressed)).unwrap();
        assert_eq!(parsed.as_ref(), point);
        let signature = pair.sign(b"message").unwrap();
        parsed.verify(b"message", signature.as_ref()).unwrap();

        // `new` takes the same forms bare, each read as the uncompressed
        // point, and a hybrid point only with its prefix's parity.
        let hybrid = [&[6 | (y[y.len() - 1] & 1)][..], &point[1..]].concat();
        let other_y = [&[7 ^ (y[y.len() - 1] & 1)][..], &point[1..]].concat();
        for encoded in [&compressed, &hybrid] {
            for parsed in [
                PublicKey::new(verification, encoded).unwrap(),
                PublicKey::from_spki(verification, &spki(encoded)).unwrap(),
            ] {
                assert_eq!(parsed.as_ref(), point);
                assert_eq!(parsed.to_spki().as_ref(), spki(point));
                parsed.verify(b"message", signature.as_ref()).unwrap();
            }
        }
        assert_eq!(
            rejected(PublicKey::new(verification, &other_y)),
            KeyFormatError::PointEncoding.into()
        );
        assert_eq!(
            rejected(PublicKey::from_spki(verification, &spki(&other_y))),
            KeyFormatError::PointEncoding.into()
        );

        // `id-ecDH` names an ECDH key, not an ECDSA one.
        let mut der = [0; 256];
        let ecdh = spki::encode(point, &asn1::oid::id_ecDH, curve.clone(), &mut der).unwrap();
        assert_eq!(
            rejected(PublicKey::from_spki(verification, ecdh)),
            KeyFormatError::MismatchedSpkiAlgorithm.into()
        );
    }
}

// The owned encodings are sized for the largest key each loader takes, so
// encoding one must not run out of room.
#[test]
fn encodings_fit_the_largest_keys() {
    let rsa = rsa::KeyPair::from_pkcs1(include_bytes!("../rsa/rsa8192.der")).unwrap();
    let pkcs8 = rsa.to_pkcs8();
    assert_eq!(pkcs8.as_ref(), include_bytes!("../rsa/rsa8192.pkcs8.der"));
    let spki = rsa.public_key().to_spki();
    let parsed = pkix::SubjectPublicKeyInfo::from_bytes(spki.as_ref()).unwrap();
    assert_eq!(
        parsed.subjectPublicKey.as_octets(),
        rsa.public_key().as_ref()
    );
    let signature = rsa.sign(&rsa::sign::PSS_SHA512, b"message").unwrap();
    assert_eq!(signature.as_ref().len(), 1024);
    rsa.public_key()
        .verify(&rsa::verify::PSS_SHA512, b"message", signature.as_ref())
        .unwrap();

    let p521 = include_bytes!("../ecdsa/secp521r1.pkcs8.der");
    let signing = &ecdsa::sign::P521_SHA512_ASN1;
    let ecdsa = ecdsa::KeyPair::from_pkcs8(signing, p521).unwrap();
    let reloaded = ecdsa::KeyPair::from_pkcs8(signing, ecdsa.to_pkcs8().as_ref()).unwrap();
    assert_eq!(reloaded.public_key().as_ref(), ecdsa.public_key().as_ref());
    let spki = ecdsa.public_key().to_spki();
    let parsed = pkix::SubjectPublicKeyInfo::from_bytes(spki.as_ref()).unwrap();
    assert_eq!(
        parsed.subjectPublicKey.as_octets(),
        ecdsa.public_key().as_ref()
    );

    #[cfg(feature = "ml-dsa")]
    {
        let ml_dsa = ml_dsa::KeyPair::<MlDsa87>::generate().unwrap();
        let spki = ml_dsa.public_key().to_spki();
        let parsed = pkix::SubjectPublicKeyInfo::from_bytes(spki.as_ref()).unwrap();
        assert_eq!(
            parsed.subjectPublicKey.as_octets(),
            ml_dsa.public_key().as_ref()
        );
    }

    let ed25519 = ed25519::KeyPair::generate().unwrap();
    let reloaded = ed25519::KeyPair::from_pkcs8(ed25519.to_pkcs8().as_ref()).unwrap();
    assert_eq!(
        reloaded.public_key().as_ref(),
        ed25519.public_key().as_ref()
    );
    let spki = ed25519.public_key().to_spki();
    let parsed = pkix::SubjectPublicKeyInfo::from_bytes(spki.as_ref()).unwrap();
    assert_eq!(
        parsed.subjectPublicKey.as_octets(),
        ed25519.public_key().as_ref()
    );
}
