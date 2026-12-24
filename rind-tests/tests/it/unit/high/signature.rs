// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;

#[cfg(feature = "ml-dsa")]
use rind::ml_dsa::{self, MlDsa44, MlDsa65, MlDsa87, ParameterSet};
#[cfg(feature = "slh-dsa")]
use rind::slh_dsa::{self, SlhDsaSha2_128f, SlhDsaSha2_128s};
use rind::{Error, ecdsa, ed25519, rsa};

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

// Each reader of a generated key pair's public key sees the same key,
// whichever reads first.
#[test]
fn ecdsa_generated_public_key_agrees_whichever_reads_first() {
    type Reader = fn(&'static ecdsa::SigningAlgorithm, &ecdsa::KeyPair) -> Vec<u8>;
    let readers: [Reader; 4] = [
        |_, pair| pair.public_key().as_ref().to_vec(),
        |_, pair| pair.public_key().to_spki().as_ref().to_vec(),
        |signing, pair| {
            let pkcs8 = pair.to_pkcs8();
            let loaded = ecdsa::KeyPair::from_pkcs8(signing, pkcs8.as_ref()).unwrap();
            loaded.public_key().to_spki().as_ref().to_vec()
        },
        |signing, pair| {
            let sec1 = pair.to_sec1();
            let loaded = ecdsa::KeyPair::from_sec1(signing, sec1.as_ref()).unwrap();
            loaded.public_key().to_spki().as_ref().to_vec()
        },
    ];
    for signing in ECDSA_SIGNING {
        for first in 0..readers.len() {
            let pair = ecdsa::KeyPair::generate(signing).unwrap();
            readers[first](signing, &pair);
            let point = pair.public_key().as_ref().to_vec();
            let spki = pair.public_key().to_spki().as_ref().to_vec();
            for (i, reader) in readers.iter().enumerate() {
                let read = reader(signing, &pair);
                let expected = if i == 0 { &point } else { &spki };
                assert_eq!(&read, expected, "{signing:?}, {first} first, {i}");
            }
        }
    }
}

// Keys that keep a value their uses build, an ECDSA key pair's public key and
// an ML-DSA public key's expansion, shared by threads that race to build it,
// sign and verify as on one thread: ThreadSanitizer, in `sanitizers.yml`,
// fails a read of the kept value that races its build.
#[test]
// wasm32-wasip2 cannot spawn threads.
#[cfg(not(target_family = "wasm"))]
fn keys_shared_across_threads() {
    let pair = ecdsa::KeyPair::generate(&ecdsa::sign::P256_SHA256_ASN1).unwrap();
    #[cfg(feature = "ml-dsa")]
    let (public, signature) = {
        let signer = ml_dsa::KeyPair::<MlDsa44>::generate().unwrap();
        let public = ml_dsa::PublicKey::<MlDsa44>::new(signer.public_key().as_ref()).unwrap();
        (public, signer.sign(b"", b"message").unwrap())
    };
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                for _ in 0..2 {
                    let ecdsa = pair.sign(b"message").unwrap();
                    pair.public_key()
                        .verify(b"message", ecdsa.as_ref())
                        .unwrap();
                    #[cfg(feature = "ml-dsa")]
                    public.verify(b"", b"message", signature.as_ref()).unwrap();
                }
            });
        }
    });
}

fn ecdsa_algorithms() -> [(
    &'static ecdsa::SigningAlgorithm,
    &'static ecdsa::VerificationAlgorithm,
    &'static rind::digest::Algorithm,
); 18] {
    use rind::digest::{SHA256, SHA384, SHA512};
    use rind::ecdsa::{sign, verify};

    macro_rules! case {
        ($name:ident, $hash:ident) => {
            (&sign::$name, &verify::$name, &$hash)
        };
    }
    [
        case!(P256_SHA256_ASN1, SHA256),
        case!(P256_SHA256_FIXED, SHA256),
        case!(P256_SHA384_ASN1, SHA384),
        case!(P256_SHA384_FIXED, SHA384),
        case!(P256_SHA512_ASN1, SHA512),
        case!(P256_SHA512_FIXED, SHA512),
        case!(P384_SHA256_ASN1, SHA256),
        case!(P384_SHA256_FIXED, SHA256),
        case!(P384_SHA384_ASN1, SHA384),
        case!(P384_SHA384_FIXED, SHA384),
        case!(P384_SHA512_ASN1, SHA512),
        case!(P384_SHA512_FIXED, SHA512),
        case!(P521_SHA256_ASN1, SHA256),
        case!(P521_SHA256_FIXED, SHA256),
        case!(P521_SHA384_ASN1, SHA384),
        case!(P521_SHA384_FIXED, SHA384),
        case!(P521_SHA512_ASN1, SHA512),
        case!(P521_SHA512_FIXED, SHA512),
    ]
}

#[test]
fn ecdsa_verifies_only_under_its_algorithm() {
    for (i, (signing, _, _)) in ecdsa_algorithms().into_iter().enumerate() {
        let pair = ecdsa::KeyPair::generate(signing).unwrap();
        let signature = pair.sign(b"message").unwrap();
        let encoded = pair.public_key();
        for (j, (_, algorithm, _)) in ecdsa_algorithms().into_iter().enumerate() {
            let result = ecdsa::PublicKey::new(algorithm, encoded.as_ref())
                .and_then(|key| key.verify(b"message", signature.as_ref()));
            assert_eq!(result.is_ok(), i == j, "{signing:?} {algorithm:?}");
        }
        encoded.verify(b"message", signature.as_ref()).unwrap();
        assert_eq!(
            encoded.verify(b"other", signature.as_ref()),
            Err(Error::BadSignature)
        );
    }
}

// Wycheproof lacks P-256/SHA-384 and P-521/SHA-256 or SHA-384 vectors.
#[test]
#[cfg(not(any(miri, target_family = "wasm")))]
fn ecdsa_verification_matches_aws_lc_rs() {
    use aws_lc_rs::signature as theirs;
    use rind::ecdsa::sign;

    let algorithms: [(_, &'static theirs::EcdsaVerificationAlgorithm); 12] = [
        (&sign::P256_SHA256_ASN1, &theirs::ECDSA_P256_SHA256_ASN1),
        (&sign::P256_SHA384_ASN1, &theirs::ECDSA_P256_SHA384_ASN1),
        (&sign::P256_SHA512_ASN1, &theirs::ECDSA_P256_SHA512_ASN1),
        (&sign::P384_SHA256_ASN1, &theirs::ECDSA_P384_SHA256_ASN1),
        (&sign::P384_SHA384_ASN1, &theirs::ECDSA_P384_SHA384_ASN1),
        (&sign::P384_SHA512_ASN1, &theirs::ECDSA_P384_SHA512_ASN1),
        (&sign::P521_SHA256_ASN1, &theirs::ECDSA_P521_SHA256_ASN1),
        (&sign::P521_SHA384_ASN1, &theirs::ECDSA_P521_SHA384_ASN1),
        (&sign::P521_SHA512_ASN1, &theirs::ECDSA_P521_SHA512_ASN1),
        (&sign::P256_SHA256_FIXED, &theirs::ECDSA_P256_SHA256_FIXED),
        (&sign::P384_SHA384_FIXED, &theirs::ECDSA_P384_SHA384_FIXED),
        (&sign::P521_SHA512_FIXED, &theirs::ECDSA_P521_SHA512_FIXED),
    ];
    for (signing, theirs) in algorithms {
        let pair = ecdsa::KeyPair::generate(signing).unwrap();
        let signature = pair.sign(b"message").unwrap();
        let encoded = pair.public_key();
        theirs::UnparsedPublicKey::new(theirs, encoded.as_ref())
            .verify(b"message", signature.as_ref())
            .unwrap_or_else(|_| panic!("aws-lc-rs refused {signing:?}"));

        encoded.verify(b"message", signature.as_ref()).unwrap();
        assert_eq!(
            encoded.verify(b"other", signature.as_ref()),
            Err(Error::BadSignature)
        );
    }
}

#[test]
fn ecdsa_pins_the_digest_hash() {
    use rind::digest::{
        self, SHA3_256, SHA3_384, SHA3_512, SHA256, SHA384, SHA512, SHA512_256, legacy::SHA1,
    };

    use crate::unit::ct;

    for (signing, verification, hash) in ecdsa_algorithms() {
        let pair = ecdsa::KeyPair::generate(signing).unwrap();
        let parsed = ecdsa::PublicKey::new(verification, pair.public_key().as_ref()).unwrap();
        // ctgrind marks the key secret too. Only the hash identifier is public.
        let mut message = [0xa5; 100];
        ct::secret_slice(&mut message);
        let digest = digest::digest(hash, &message);
        let signature = ct::into_public(pair.sign_digest(&digest).unwrap());
        let digest = ct::into_public(digest);
        let message = ct::into_public(message);
        parsed.verify(&message, signature.as_ref()).unwrap();
        let signed_message = pair.sign(&message).unwrap();
        parsed
            .verify_digest(&digest, signed_message.as_ref())
            .unwrap();
        for algorithm in [
            &SHA1,
            &SHA512_256,
            &SHA3_256,
            &SHA3_384,
            &SHA3_512,
            &SHA256,
            &SHA384,
            &SHA512,
        ] {
            let other = digest::digest(algorithm, b"other");
            let error = if core::ptr::eq(algorithm, hash) {
                Error::BadSignature
            } else {
                assert_eq!(rejected(pair.sign_digest(&other)), Error::Unsupported);
                Error::Unsupported
            };
            for key in [&parsed, pair.public_key()] {
                assert_eq!(key.verify_digest(&other, signature.as_ref()), Err(error));
            }
        }
    }
}

#[test]
fn rsa_signs_as_long_as_the_modulus() {
    use rind::rsa::{KeyPair, PublicKey, sign, verify};

    let pair = KeyPair::from_pkcs1(include_bytes!(
        "../../../../../rind/src/high/rsa/rsa2048.der"
    ))
    .unwrap();
    let signature = pair.sign(&sign::PSS_SHA256, b"message").unwrap();
    assert_eq!(signature.as_ref().len(), 256);

    let public_key = pair.public_key();
    public_key
        .verify(&verify::PSS_SHA256, b"message", signature.as_ref())
        .unwrap();
    assert_eq!(
        public_key.verify(&verify::PSS_SHA256, b"other", signature.as_ref()),
        Err(Error::BadSignature)
    );
    assert_eq!(
        public_key.verify(&verify::PKCS1_SHA256, b"message", signature.as_ref()),
        Err(Error::BadSignature)
    );

    // The encoding parses back.
    PublicKey::from_pkcs1(public_key.as_ref())
        .unwrap()
        .verify(&verify::PSS_SHA256, b"message", signature.as_ref())
        .unwrap();
}

#[cfg(feature = "slh-dsa")]
#[test]
fn slh_dsa_context() {
    let pair = slh_dsa::KeyPair::<SlhDsaSha2_128f>::generate().unwrap();
    let public = pair.public_key();
    let message = b"message";
    let too_long = [0xa5; 256];

    for context in [b"".as_slice(), &too_long[..255]] {
        let signature = pair.sign(context, message).unwrap();
        public.verify(context, message, signature.as_ref()).unwrap();
        assert_eq!(
            public.verify(&too_long, message, signature.as_ref()),
            Err(Error::BadSignature)
        );
    }

    let signature = pair.sign(b"context", message).unwrap();
    public
        .verify(b"context", message, signature.as_ref())
        .unwrap();
    for other in [b"contexT".as_slice(), b""] {
        assert_eq!(
            public.verify(other, message, signature.as_ref()),
            Err(Error::BadSignature)
        );
    }
    assert_eq!(
        pair.sign(&too_long, message).err(),
        Some(Error::WrongLength)
    );
}

#[cfg(feature = "slh-dsa")]
/// RFC 9909's examples: a key pair, and a certificate it signs itself.
#[test]
fn slh_dsa_rfc9909() {
    // Its key is a 128s one, so slow to load under ctgrind's debug build.
    if cfg!(all(feature = "__ctgrind", debug_assertions)) {
        return;
    }
    let read = |name: &str| {
        std::fs::read(format!(
            "{}/../thirdparty/vectors/rfc9909/{name}",
            env!("CARGO_MANIFEST_DIR")
        ))
        .unwrap()
    };
    let (public, private, certificate) = (
        read("public-key.der"),
        read("private-key.der"),
        read("certificate.der"),
    );
    let pair = slh_dsa::KeyPair::<SlhDsaSha2_128s>::from_pkcs8(&private).unwrap();
    assert_eq!(pair.to_pkcs8().as_ref(), private);
    assert_eq!(pair.public_key().to_spki().as_ref(), public);

    // Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm,
    // signatureValue BIT STRING }, each long enough for a two-byte
    // length.
    let field = |der: &[u8], tag: u8| -> usize {
        assert_eq!(der[..2], [tag, 0x82]);
        4 + usize::from(u16::from_be_bytes([der[2], der[3]]))
    };
    let body = &certificate[4..field(&certificate, 0x30)];
    let tbs = &body[..field(body, 0x30)];
    let algorithm = &body[tbs.len()..][..13];
    assert_eq!(algorithm[..4], [0x30, 11, 6, 9]);
    let signature = &body[tbs.len() + 13..];
    let signature = &signature[..field(signature, 0x03)][5..];
    let key = slh_dsa::PublicKey::<SlhDsaSha2_128s>::from_spki(&public).unwrap();
    key.verify(&[], tbs, signature).unwrap();
}

#[test]
fn ed25519_seed_round_trips() {
    use rind::ed25519::KeyPair;

    // The seed stays secret, so ctgrind checks the copy out and the load
    // back in.
    let pair = KeyPair::generate().unwrap();
    let seed = pair.to_seed();
    let public = pair.public_key();
    let reloaded = KeyPair::from_seed_and_public_key(seed.as_ref(), public.as_ref()).unwrap();
    assert_eq!(reloaded.to_pkcs8().as_ref(), pair.to_pkcs8().as_ref());
}

#[test]
fn public_keys_round_trip_through_spki() {
    /// Parses an SPKI as one kind of key, returning its encoding.
    type Parse = fn(&[u8]) -> Result<Vec<u8>, Error>;

    let rsa = rsa::KeyPair::from_pkcs1(include_bytes!(
        "../../../../../rind/src/high/rsa/rsa2048.der"
    ))
    .unwrap();
    let ed25519 = ed25519::KeyPair::generate().unwrap();
    // Each kind of key: its encoding, its SPKI, and its parser.
    let mut keys: Vec<(String, Vec<u8>, Vec<u8>, Parse)> = vec![
        (
            "RSA".into(),
            rsa.public_key().as_ref().to_vec(),
            rsa.public_key().to_spki().as_ref().to_vec(),
            |der| rsa::PublicKey::from_spki(der).map(|key| key.as_ref().to_vec()),
        ),
        (
            "Ed25519".into(),
            ed25519.public_key().as_ref().to_vec(),
            ed25519.public_key().to_spki().as_ref().to_vec(),
            |der| ed25519::PublicKey::from_spki(der).map(|key| key.as_ref().to_vec()),
        ),
    ];
    #[cfg(feature = "ml-dsa")]
    {
        let ml_dsa = ml_dsa::KeyPair::<MlDsa44>::generate().unwrap();
        keys.push((
            "ML-DSA-44".into(),
            ml_dsa.public_key().as_ref().to_vec(),
            ml_dsa.public_key().to_spki().as_ref().to_vec(),
            |der| ml_dsa::PublicKey::<MlDsa44>::from_spki(der).map(|key| key.as_ref().to_vec()),
        ));
    }
    let parsers: [Parse; 3] = [
        |der| {
            ecdsa::PublicKey::from_spki(&ecdsa::verify::P256_SHA256_ASN1, der)
                .map(|key| key.as_ref().to_vec())
        },
        |der| {
            ecdsa::PublicKey::from_spki(&ecdsa::verify::P384_SHA384_ASN1, der)
                .map(|key| key.as_ref().to_vec())
        },
        |der| {
            ecdsa::PublicKey::from_spki(&ecdsa::verify::P521_SHA512_ASN1, der)
                .map(|key| key.as_ref().to_vec())
        },
    ];
    for (signing, parse) in [ECDSA_SIGNING[0], ECDSA_SIGNING[2], ECDSA_SIGNING[4]]
        .into_iter()
        .zip(parsers)
    {
        let pair = ecdsa::KeyPair::generate(signing).unwrap();
        let public = pair.public_key();
        keys.push((
            format!("{signing:?}"),
            public.as_ref().to_vec(),
            public.to_spki().as_ref().to_vec(),
            parse,
        ));
    }

    for (kind, key, spki, parse) in &keys {
        assert_eq!(parse(spki).unwrap(), *key, "{kind}");
        // The bare key is no SPKI.
        assert!(parse(key).is_err(), "{kind}");
        // Nor is another kind's.
        for (other, _, other_spki, _) in &keys {
            assert_eq!(kind == other, parse(other_spki).is_ok(), "{kind} {other}");
        }
    }
}

/// A cloned public key verifies what the original does, with an expansion
/// of its own, and a cloned signature is the same bytes.
#[cfg(all(feature = "ml-dsa", feature = "slh-dsa"))]
#[test]
fn post_quantum_clones_verify() {
    let key = ml_dsa::KeyPair::<MlDsa44>::generate().unwrap();
    let signature = key.sign(b"", b"message").unwrap();
    let copy = signature.clone();
    assert_eq!(copy.as_ref(), signature.as_ref());
    let public_key = key.public_key().clone();
    for _ in 0..2 {
        public_key.verify(b"", b"message", copy.as_ref()).unwrap();
    }
    assert_eq!(public_key.as_ref(), key.public_key().as_ref());
    let clone = public_key.clone();
    clone.verify(b"", b"message", signature.as_ref()).unwrap();

    let key = slh_dsa::KeyPair::<SlhDsaSha2_128f>::generate().unwrap();
    let signature = key.sign(&[], b"message").unwrap();
    let copy = signature.clone();
    assert_eq!(copy.as_ref(), signature.as_ref());
    let public_key = key.public_key().clone();
    assert_eq!(public_key.as_ref(), key.public_key().as_ref());
    public_key.verify(&[], b"message", copy.as_ref()).unwrap();
}

/// Ed25519 and RSA signatures show as their bytes.
#[test]
fn signatures_debug_as_bytes() {
    let key = ed25519::KeyPair::from_seed(&[7; 32]).unwrap();
    let signature = key.sign(b"message");
    assert_eq!(
        format!("{signature:?}"),
        format!("Signature({:?})", signature.as_ref())
    );
    let key = rsa::KeyPair::from_pkcs8(include_bytes!(
        "../../../../../rind/src/high/rsa/rsa2048.pkcs8.der"
    ))
    .unwrap();
    let signature = key.sign(&rsa::sign::PKCS1_SHA256, b"message").unwrap();
    assert_eq!(
        format!("{signature:?}"),
        format!("Signature({:?})", signature.as_ref())
    );
}

/// A modulus a bit under an algorithm's floor verifies only once the floor is
/// counted in whole bytes, as ring counts it.
#[test]
fn byte_floor_takes_a_modulus_a_bit_short() {
    let key = rsa::KeyPair::from_pkcs1(include_bytes!(
        "../../../../../rind/src/high/rsa/rsa2047.der"
    ))
    .unwrap();
    assert_eq!(key.public_key().modulus_bits(), 2047);
    let signature = key.sign(&rsa::sign::PKCS1_SHA256, b"message").unwrap();
    let public = key.public_key();

    let bits = rsa::verify::PKCS1_SHA256.floor_in_bytes();
    assert!(
        public
            .verify(&rsa::verify::PKCS1_SHA256, b"message", signature.as_ref())
            .is_err()
    );
    public
        .verify(&bits, b"message", signature.as_ref())
        .unwrap();
}

/// A message given in pieces takes a context of at most 255 bytes, as one
/// given whole does; a signer's or verifier's clone goes on from the same
/// pieces; and neither shows more than its algorithm.
#[test]
#[cfg(feature = "ml-dsa")]
fn ml_dsa_streams() {
    ml_dsa_streams_as::<MlDsa44>("ML-DSA-44");
    ml_dsa_streams_as::<MlDsa65>("ML-DSA-65");
    ml_dsa_streams_as::<MlDsa87>("ML-DSA-87");
}

#[cfg(feature = "ml-dsa")]
fn ml_dsa_streams_as<P: ParameterSet>(name: &str) {
    let pair = ml_dsa::KeyPair::<P>::generate().unwrap();
    let public = pair.public_key();
    assert_eq!(
        format!("{public:?}"),
        format!(
            "PublicKey {{ algorithm: {name}, bytes: {:?} }}",
            public.as_ref()
        )
    );
    let context = [7; 256];
    assert_eq!(rejected(pair.signer(&context)), Error::WrongLength);
    assert_eq!(rejected(public.verifier(&context)), Error::WrongLength);

    let mut signer = pair.signer(&context[1..]).unwrap();
    assert_eq!(
        format!("{signer:?}"),
        format!("Signer {{ algorithm: {name}, .. }}")
    );
    signer.update(b"mess");
    let mut other = signer.clone();
    signer.update(b"age");
    other.update(b"ing");
    let signature = signer.sign().unwrap();
    public
        .verify(&context[1..], b"messing", other.sign().unwrap().as_ref())
        .unwrap();

    let mut verifier = public.verifier(&context[1..]).unwrap();
    assert_eq!(
        format!("{verifier:?}"),
        format!("Verifier {{ algorithm: {name}, .. }}")
    );
    verifier.update(b"mess");
    let mut other = verifier.clone();
    verifier.update(b"age");
    other.update(b"ing");
    verifier.verify(signature.as_ref()).unwrap();
    assert_eq!(
        rejected(other.verify(signature.as_ref())),
        Error::BadSignature
    );
}

#[test]
fn ecdsa_cloned_public_key_outlives_signer() {
    for signing in ECDSA_SIGNING {
        let pair = ecdsa::KeyPair::generate(signing).unwrap();
        let signature = pair.sign(b"message").unwrap();
        let original = pair.public_key();
        original.verify(b"message", signature.as_ref()).unwrap();
        let cloned = original.clone();
        assert_eq!(cloned.as_ref(), original.as_ref());
        drop(pair);
        cloned.verify(b"message", signature.as_ref()).unwrap();
        assert_eq!(
            cloned.verify(b"changed", signature.as_ref()),
            Err(Error::BadSignature)
        );
    }
}

#[cfg(feature = "slh-dsa")]
#[test]
fn slh_dsa_small_signature_encodings() {
    // The small-signature sets build large trees even for key generation.
    if std::env::var_os("SLOW_TESTS").is_none() {
        return;
    }
    use slh_dsa::*;
    fn check<P: ParameterSet>() {
        let pair = KeyPair::<P>::generate().unwrap();
        let der = pair.to_pkcs8();
        let loaded = KeyPair::<P>::from_pkcs8(der.as_ref()).unwrap();
        let spki = pair.public_key().to_spki();
        let public = PublicKey::<P>::from_spki(spki.as_ref()).unwrap();
        assert_eq!(loaded.public_key().as_ref(), public.as_ref());
    }
    check::<SlhDsaSha2_128s>();
    check::<SlhDsaSha2_192s>();
    check::<SlhDsaSha2_256s>();
    check::<SlhDsaShake128s>();
    check::<SlhDsaShake192s>();
    check::<SlhDsaShake256s>();
}
