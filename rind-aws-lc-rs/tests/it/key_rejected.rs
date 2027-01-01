//! `KeyRejected::description_()` against aws-lc-rs's, for the same refused
//! keys given to every call that loads one.

use aws_lc_rs as theirs;
use rind_aws_lc_rs as ours;

use super::der;

/// Why a key was refused, if it was.
type Outcome = Result<(), &'static str>;
type Load = (String, Box<dyn Fn(&[u8]) -> Outcome>);

/// Every call that loads a key from one slice, named, in crate `$c`.
macro_rules! loads {
    ($c:ident) => {{
        use $c::agreement::{self, PrivateKey};
        use $c::kem::{self, DecapsulationKey, EncapsulationKey};
        use $c::rsa;
        use $c::signature::{self as sig, EcdsaKeyPair, Ed25519KeyPair, PqdsaKeyPair};

        let mut loads: Vec<Load> = Vec::new();
        macro_rules! load {
            ($name:expr, |$key:ident| $load:expr) => {
                loads.push((
                    $name.to_string(),
                    Box::new(move |$key: &[u8]| match $load {
                        Ok(_) => Ok(()),
                        Err(error) => Err(error.description_()),
                    }),
                ));
            };
        }
        load!("rsa::KeyPair::from_pkcs8", |key| rsa::KeyPair::from_pkcs8(
            key
        ));
        load!("rsa::KeyPair::from_der", |key| rsa::KeyPair::from_der(key));
        load!("PrivateDecryptingKey", |key| {
            rsa::PrivateDecryptingKey::from_pkcs8(key)
        });
        load!("rsa::PublicKey", |key| rsa::PublicKey::from_der(key));
        load!("PublicEncryptingKey", |key| {
            rsa::PublicEncryptingKey::from_der(key)
        });
        for alg in [
            &sig::ECDSA_P256_SHA256_ASN1_SIGNING,
            &sig::ECDSA_P384_SHA384_ASN1_SIGNING,
            &sig::ECDSA_P521_SHA512_ASN1_SIGNING,
        ] {
            load!(format!("EcdsaKeyPair::from_pkcs8 {alg:?}"), |key| {
                EcdsaKeyPair::from_pkcs8(alg, key)
            });
            load!(
                format!("EcdsaKeyPair::from_private_key_der {alg:?}"),
                |key| EcdsaKeyPair::from_private_key_der(alg, key)
            );
        }
        load!("Ed25519KeyPair::from_pkcs8", |key| {
            Ed25519KeyPair::from_pkcs8(key)
        });
        load!("Ed25519KeyPair::from_pkcs8_maybe_unchecked", |key| {
            Ed25519KeyPair::from_pkcs8_maybe_unchecked(key)
        });
        load!("Ed25519KeyPair::from_seed_unchecked", |key| {
            Ed25519KeyPair::from_seed_unchecked(key)
        });
        for alg in [
            &sig::ML_DSA_44_SIGNING,
            &sig::ML_DSA_65_SIGNING,
            &sig::ML_DSA_87_SIGNING,
        ] {
            load!(format!("PqdsaKeyPair::from_pkcs8 {alg:?}"), |key| {
                PqdsaKeyPair::from_pkcs8(alg, key)
            });
            load!(
                format!("PqdsaKeyPair::from_raw_private_key {alg:?}"),
                |key| PqdsaKeyPair::from_raw_private_key(alg, key)
            );
            load!(format!("PqdsaKeyPair::from_seed {alg:?}"), |key| {
                PqdsaKeyPair::from_seed(alg, key)
            });
        }
        for alg in [
            &agreement::X25519,
            &agreement::ECDH_P256,
            &agreement::ECDH_P384,
            &agreement::ECDH_P521,
        ] {
            load!(format!("PrivateKey::from_private_key_der {alg:?}"), |key| {
                PrivateKey::from_private_key_der(alg, key)
            });
            load!(format!("PrivateKey::from_private_key {alg:?}"), |key| {
                PrivateKey::from_private_key(alg, key)
            });
            load!(format!("agreement::ParsedPublicKey {alg:?}"), |key| {
                agreement::ParsedPublicKey::try_from(agreement::UnparsedPublicKey::new(alg, key))
            });
        }
        let algorithms: [&'static dyn sig::VerificationAlgorithm; 8] = [
            &sig::RSA_PKCS1_2048_8192_SHA256,
            &sig::ECDSA_P256_SHA256_ASN1,
            &sig::ECDSA_P384_SHA384_ASN1,
            &sig::ECDSA_P521_SHA512_ASN1,
            &sig::ED25519,
            &sig::ML_DSA_44,
            &sig::ML_DSA_65,
            &sig::ML_DSA_87,
        ];
        for alg in algorithms {
            load!(format!("signature::ParsedPublicKey {alg:?}"), |key| {
                sig::ParsedPublicKey::new(alg, key)
            });
        }
        for alg in [&kem::ML_KEM_512, &kem::ML_KEM_768, &kem::ML_KEM_1024] {
            load!(format!("DecapsulationKey {alg:?}"), |key| {
                DecapsulationKey::new(alg, key)
            });
            load!(format!("EncapsulationKey {alg:?}"), |key| {
                EncapsulationKey::new(alg, key)
            });
        }
        loads
    }};
}

/// Sound keys of every kind aws-lc-rs loads or makes, in each encoding, and
/// strings of bytes that are none.
fn keys() -> Vec<(String, Vec<u8>)> {
    use theirs::encoding::{AsBigEndian, AsDer, AsRawBytes};
    use theirs::encoding::{EcPrivateKeyBin, EcPrivateKeyRfc5915Der, PqdsaPrivateKeyRaw};
    use theirs::signature::{self as sig, KeyPair as _};
    use theirs::{agreement, kem};

    let mut keys: Vec<(String, Vec<u8>)> = Vec::new();
    let mut add = |name: String, key: &[u8]| keys.push((name, key.to_vec()));
    macro_rules! files {
        ($($file:literal),* $(,)?) => {
            $(add($file.into(), include_bytes!(concat!("../data/aws-lc-rs/", $file)));)*
        };
    }
    files!(
        "ecdsa_test_private_key_p256.p8",
        "ed25519_test_private_key.p8",
        "ed25519_test_public_key.bin",
        "ed25519_test_public_key.der",
        "rsa_test_private_key_1024.p8",
        "rsa_test_private_key_16384.p8",
        "rsa_test_private_key_2048.der",
        "rsa_test_private_key_2048.p8",
        "rsa_test_private_key_8192.p8",
        "rsa_test_public_key_1024.x509",
        "rsa_test_public_key_2048.der",
        "rsa_test_public_key_2048.x509",
        "rsa_test_public_key_8192.x509",
    );
    for alg in [
        &sig::ECDSA_P256_SHA256_ASN1_SIGNING,
        &sig::ECDSA_P384_SHA384_ASN1_SIGNING,
        &sig::ECDSA_P521_SHA512_ASN1_SIGNING,
        &sig::ECDSA_P256K1_SHA256_ASN1_SIGNING,
    ] {
        let key = sig::EcdsaKeyPair::generate(alg).unwrap();
        let sec1: EcPrivateKeyRfc5915Der<'_> = key.private_key().as_der().unwrap();
        let scalar: EcPrivateKeyBin<'_> = key.private_key().as_be_bytes().unwrap();
        let public = key.public_key();
        add(
            format!("{alg:?} PKCS#8"),
            key.to_pkcs8v1().unwrap().as_ref(),
        );
        add(format!("{alg:?} SEC1"), sec1.as_ref());
        add(format!("{alg:?} scalar"), scalar.as_ref());
        add(format!("{alg:?} point"), public.as_ref());
        add(format!("{alg:?} SPKI"), public.as_der().unwrap().as_ref());
    }
    let key = sig::Ed25519KeyPair::generate().unwrap();
    add(
        "Ed25519 SPKI".into(),
        key.public_key().as_der().unwrap().as_ref(),
    );
    let v1 = key.to_pkcs8v1().unwrap();
    add("Ed25519 PKCS#8 v1".into(), v1.as_ref());
    add("Ed25519 PKCS#8 v2".into(), key.to_pkcs8().unwrap().as_ref());
    // X25519's differs only in its OID's last byte, and aws-lc-rs writes none.
    let mut x25519 = v1.as_ref().to_vec();
    assert_eq!(x25519[9..12], [0x2b, 0x65, 0x70]);
    x25519[11] = 0x6e;
    add("X25519 PKCS#8".into(), &x25519);
    let key = agreement::PrivateKey::generate(&agreement::X25519).unwrap();
    let public = key.compute_public_key().unwrap();
    add("X25519 SPKI".into(), public.as_der().unwrap().as_ref());
    for alg in [
        &sig::ML_DSA_44_SIGNING,
        &sig::ML_DSA_65_SIGNING,
        &sig::ML_DSA_87_SIGNING,
    ] {
        let key = sig::PqdsaKeyPair::generate(alg).unwrap();
        let raw: PqdsaPrivateKeyRaw<'_> = key.private_key().as_raw_bytes().unwrap();
        let public = key.public_key();
        add(
            format!("{alg:?} PKCS#8"),
            key.to_pkcs8v1().unwrap().as_ref(),
        );
        add(format!("{alg:?} expanded"), raw.as_ref());
        add(format!("{alg:?} public"), public.as_ref());
        add(format!("{alg:?} SPKI"), public.as_der().unwrap().as_ref());
    }
    for alg in [&kem::ML_KEM_512, &kem::ML_KEM_768, &kem::ML_KEM_1024] {
        let key = kem::DecapsulationKey::generate(alg).unwrap();
        let public = key.encapsulation_key().unwrap();
        add(
            format!("{alg:?} decapsulation"),
            key.key_bytes().unwrap().as_ref(),
        );
        add(
            format!("{alg:?} encapsulation"),
            public.key_bytes().unwrap().as_ref(),
        );
    }
    for len in [
        0, 1, 31, 32, 33, 48, 65, 66, 1312, 1952, 2560, 2592, 4032, 4896,
    ] {
        add(format!("{len} zeros"), &vec![0; len]);
        add(format!("{len} ones"), &vec![0xff; len]);
    }
    keys
}

/// `key` cut short, extended, given other PKCS#8 versions, and with a bit
/// flipped: in each byte of a short key, or a few of a long one.
fn altered(key: &[u8]) -> Vec<(String, Vec<u8>)> {
    let Some(last) = key.len().checked_sub(1) else {
        return Vec::new();
    };
    let mut altered = vec![
        ("cut short".into(), key[..last].to_vec()),
        ("extended".into(), [key, &[0]].concat()),
    ];
    let bytes = match last {
        0..260 => (0..=last).collect(),
        _ => vec![0, last / 2, last],
    };
    for at in bytes {
        let mut key = key.to_vec();
        key[at] ^= 1 << (at % 8);
        altered.push((format!("bit flipped in byte {at}"), key));
    }
    if let Some(at) = key.windows(3).take(6).position(|w| w == [2, 1, 0]) {
        for version in [1, 2] {
            let mut key = key.to_vec();
            key[at + 2] = version;
            altered.push((format!("version {version}"), key));
        }
    }
    altered
}

/// Runs `check` on each call's outcome for `key` from ours, then aws-lc-rs.
/// Keys that aws-lc-rs takes are left out, since rind refuses some of them,
/// such as one with bytes after it.
fn compare(name: &str, key: &[u8], loads: &[(Load, Load)], check: fn(&str, &str) -> bool) {
    for ((load, ours), (_, theirs)) in loads {
        match (ours(key), theirs(key)) {
            (Ok(()), Ok(())) | (Err(_), Ok(())) => {}
            (Ok(()), Err(theirs)) => panic!("{load} takes {name}, which is {theirs}"),
            (Err(ours), Err(theirs)) => assert!(
                check(ours, theirs),
                "{load} calls {name} {ours}, which is {theirs}"
            ),
        }
    }
}

#[test]
fn one_slice() {
    let loads: Vec<(Load, Load)> = loads!(ours).into_iter().zip(loads!(theirs)).collect();
    for (name, key) in keys() {
        compare(&name, &key, &loads, |ours, theirs| ours == theirs);
        for (how, altered) in altered(&key) {
            // A malformed key of another algorithm or size may be named for
            // that instead, as the README says.
            compare(
                &format!("{name}, {how}"),
                &altered,
                &loads,
                |ours, theirs| {
                    ours == theirs
                        || matches!(ours, "WrongAlgorithm" | "TooSmall" | "TooLarge")
                            && matches!(theirs, "InvalidEncoding" | "UnexpectedError")
                },
            );
        }
    }
}

/// Public keys named `id-RSASSA-PSS`, of sizes either side of each limit.
#[test]
fn pss_only_sizes() {
    let loads: Vec<(Load, Load)> = loads!(ours).into_iter().zip(loads!(theirs)).collect();
    for bits in [
        512, 1016, 1024, 2040, 2047, 2048, 8192, 8200, 16384, 16392usize,
    ] {
        let mut n = vec![0xff; bits.div_ceil(8)];
        if bits % 8 != 0 {
            n[0] >>= 8 - bits % 8;
        } else {
            n.insert(0, 0);
        }
        for (what, e) in [("65537", &[1, 0, 1][..]), ("an even exponent", &[2])] {
            let key = der(0x30, &[&der(0x02, &[&n]), &der(0x02, &[e])]);
            let id = der(0x06, &[&[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 1, 10]]);
            let spki = der(0x30, &[&der(0x30, &[&id]), &der(0x03, &[&[0], &key])]);
            compare(
                &format!("a PSS key of {bits} bits, {what}"),
                &spki,
                &loads,
                |ours, theirs| ours == theirs,
            );
        }
    }
}

/// `$body` with `$c` naming each crate gives the same outcome.
macro_rules! same {
    ($what:expr, |$c:ident| $body:expr) => {{
        let ours = {
            use rind_aws_lc_rs as $c;
            $body.map(drop).map_err(|error| error.description_())
        };
        let theirs = {
            use aws_lc_rs as $c;
            $body.map(drop).map_err(|error| error.description_())
        };
        assert_eq!(ours, theirs, "{}", $what);
        ours
    }};
}

#[test]
fn ed25519_seed_and_public_key() {
    use theirs::signature::KeyPair as _;

    let seed = [7; 32];
    let key = theirs::signature::Ed25519KeyPair::from_seed_unchecked(&seed).unwrap();
    let public = key.public_key().as_ref();
    let long = [7; 33];
    for (what, seed, public) in [
        ("sound", &seed[..], public),
        ("mismatched", &seed, &[7; 32]),
        ("short public key", &seed, &public[..31]),
        ("long public key", &seed, &[public, &[0]].concat()),
        ("short seed", &seed[..31], public),
        ("no seed", &[], public),
        ("long seed", &long, public),
        ("long seed, mismatched", &long, &[7; 32]),
    ] {
        let _ = same!(what, |c| {
            c::signature::Ed25519KeyPair::from_seed_and_public_key(seed, public)
        });
    }
}

#[test]
fn ecdsa_private_and_public_key() {
    use theirs::encoding::{AsBigEndian, EcPrivateKeyBin};
    use theirs::signature::KeyPair as _;

    for index in 0..3 {
        macro_rules! algorithm {
            ($c:ident) => {
                [
                    &$c::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
                    &$c::signature::ECDSA_P384_SHA384_ASN1_SIGNING,
                    &$c::signature::ECDSA_P521_SHA512_ASN1_SIGNING,
                ][index]
            };
        }
        let generate = || theirs::signature::EcdsaKeyPair::generate(algorithm!(theirs)).unwrap();
        let (key, other) = (generate(), generate());
        let scalar: EcPrivateKeyBin<'_> = key.private_key().as_be_bytes().unwrap();
        let scalar = scalar.as_ref();
        let public = key.public_key().as_ref();
        let mut off_curve = public.to_vec();
        *off_curve.last_mut().unwrap() ^= 1;
        let zero = vec![0; scalar.len()];
        let ones = vec![0xff; scalar.len()];
        let short = vec![1; scalar.len() - 1];
        let padded = [&[0, 0][..], scalar].concat();
        let oversized = [&[1, 0][..], scalar].concat();
        // The scalar 1's public key, the curve's generator.
        let mut one = zero.clone();
        *one.last_mut().unwrap() = 1;
        let agreement = [
            &theirs::agreement::ECDH_P256,
            &theirs::agreement::ECDH_P384,
            &theirs::agreement::ECDH_P521,
        ][index];
        let generator = theirs::agreement::PrivateKey::from_private_key(agreement, &one)
            .unwrap()
            .compute_public_key()
            .unwrap();
        for (what, scalar, public) in [
            ("short scalar, mismatched", short.as_slice(), public),
            (
                "leading zeros, mismatched",
                &padded,
                other.public_key().as_ref(),
            ),
            ("leading zeros", &padded, public),
            ("shortened", &[1], generator.as_ref()),
            ("oversized scalar", &oversized, public),
            ("sound", scalar, public),
            ("mismatched", scalar, other.public_key().as_ref()),
            ("off the curve", scalar, &off_curve),
            ("infinity", scalar, &[0]),
            ("no point", scalar, &[]),
            ("zero scalar", &zero, public),
            ("scalar over the order", &ones, public),
            ("no scalar", &[], public),
            ("both malformed", &ones, &off_curve),
            ("zero scalar and infinity", &zero, &[0]),
        ] {
            let _ = same!(format!("{what}, {index}"), |c| {
                c::signature::EcdsaKeyPair::from_private_key_and_public_key(
                    algorithm!(c),
                    scalar,
                    public,
                )
            });
        }
    }
}

/// One modified qInv, checked as DER and as individual components.
#[test]
fn inconsistent_crt() {
    use p256::pkcs8::der::{Decode, Error, Reader, SliceReader, asn1::UintRef};

    let mut key = *include_bytes!("../data/aws-lc-rs/rsa_test_private_key_2048.der");
    *key.last_mut().unwrap() ^= 1;
    assert_eq!(
        same!("PKCS#1", |c| c::rsa::KeyPair::from_der(&key)),
        Err("UnexpectedError")
    );
    let [_, n, e, d, p, q, dp, dq, qi] = SliceReader::new(&key)
        .unwrap()
        .sequence(|reader| {
            Ok::<_, Error>(core::array::from_fn(|_| {
                UintRef::decode(reader).unwrap().as_bytes()
            }))
        })
        .unwrap();
    assert_eq!(
        same!("components", |c| {
            use c::rsa::{KeyPair, KeyPairComponents, PublicKeyComponents};
            KeyPair::from_components(&KeyPairComponents {
                public_key: PublicKeyComponents { n, e },
                d,
                p,
                q,
                dP: dp,
                dQ: dq,
                qInv: qi,
            })
        }),
        Err("InconsistentComponents")
    );
}

/// RFC 9881's `both` form must agree even when a different set was requested.
#[test]
fn other_ml_dsa_set() {
    use theirs::encoding::AsRawBytes;

    use super::der;

    let key =
        theirs::signature::PqdsaKeyPair::from_seed(&theirs::signature::ML_DSA_44_SIGNING, &[7; 32])
            .unwrap();
    let expanded = key.private_key().as_raw_bytes().unwrap();
    let oid = der(6, &[&[0x60, 0x86, 0x48, 1, 0x65, 3, 4, 3, 17]]);
    for (seed, reason) in [(7, "Unspecified"), (8, "InvalidEncoding")] {
        let both = der(
            0x30,
            &[&der(4, &[&[seed; 32]]), &der(4, &[expanded.as_ref()])],
        );
        let pkcs8 = der(0x30, &[&[2, 1, 0], &der(0x30, &[&oid]), &der(4, &[&both])]);
        assert_eq!(
            same!("ML-DSA-44 as ML-DSA-65", |c| {
                c::signature::PqdsaKeyPair::from_pkcs8(&c::signature::ML_DSA_65_SIGNING, &pkcs8)
            }),
            Err(reason)
        );
    }
}

fn rejected(
    ours: Result<(), ours::error::KeyRejected>,
    theirs: Result<(), theirs::error::KeyRejected>,
) -> (ours::error::KeyRejected, theirs::error::KeyRejected) {
    (
        ours.expect_err("rind accepted malformed key"),
        theirs.expect_err("aws-lc-rs accepted malformed key"),
    )
}

#[test]
fn key_rejected_partial_eq_matches_aws_lc_rs() {
    let ours_unspecified = ours::error::KeyRejected::from(ours::error::Unspecified);
    let theirs_unspecified = theirs::error::KeyRejected::from(theirs::error::Unspecified);

    let rsa_1024 = include_bytes!("../data/aws-lc-rs/rsa_test_private_key_1024.p8");
    let rsa_2047 = include_bytes!("../../../rind/src/high/rsa/rsa2047.pkcs8.der");
    let (ours_1024, theirs_1024) = rejected(
        ours::rsa::KeyPair::from_pkcs8(rsa_1024).map(drop),
        theirs::rsa::KeyPair::from_pkcs8(rsa_1024).map(drop),
    );
    let (ours_2047, theirs_2047) = rejected(
        ours::rsa::KeyPair::from_pkcs8(rsa_2047).map(drop),
        theirs::rsa::KeyPair::from_pkcs8(rsa_2047).map(drop),
    );
    assert_eq!(ours_1024.description_(), "TooSmall");
    assert_eq!(ours_2047.description_(), "TooSmall");
    assert_eq!(theirs_1024.description_(), "TooSmall");
    assert_eq!(theirs_2047.description_(), "TooSmall");
    assert_eq!(ours_1024 == ours_2047, theirs_1024 == theirs_2047);
    assert_eq!(
        ours_1024 == ours_unspecified,
        theirs_1024 == theirs_unspecified
    );

    let (ours_ecdsa, theirs_ecdsa) = rejected(
        ours::signature::EcdsaKeyPair::from_pkcs8(
            &ours::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
            &[],
        )
        .map(drop),
        theirs::signature::EcdsaKeyPair::from_pkcs8(
            &theirs::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
            &[],
        )
        .map(drop),
    );
    let (ours_ed25519, theirs_ed25519) = rejected(
        ours::signature::Ed25519KeyPair::from_pkcs8(&[]).map(drop),
        theirs::signature::Ed25519KeyPair::from_pkcs8(&[]).map(drop),
    );
    let (ours_pqdsa, theirs_pqdsa) = rejected(
        ours::signature::PqdsaKeyPair::from_pkcs8(&ours::signature::ML_DSA_44_SIGNING, &[])
            .map(drop),
        theirs::signature::PqdsaKeyPair::from_pkcs8(&theirs::signature::ML_DSA_44_SIGNING, &[])
            .map(drop),
    );
    for (ours, theirs) in [
        (&ours_ecdsa, &theirs_ecdsa),
        (&ours_ed25519, &theirs_ed25519),
        (&ours_pqdsa, &theirs_pqdsa),
    ] {
        assert_eq!(ours.description_(), "InvalidEncoding");
        assert_eq!(theirs.description_(), "InvalidEncoding");
        assert_eq!(ours == &ours_ecdsa, theirs == &theirs_ecdsa);
        assert_eq!(ours == &ours_unspecified, theirs == &theirs_unspecified);
    }
    assert_ne!(ours_1024, ours_ecdsa);
    assert_ne!(theirs_1024, theirs_ecdsa);

    let key =
        theirs::signature::PqdsaKeyPair::from_seed(&theirs::signature::ML_DSA_44_SIGNING, &[7; 32])
            .unwrap();
    let pkcs8 = key.to_pkcs8v1().unwrap();
    let (ours_mismatch, theirs_mismatch) = rejected(
        ours::signature::PqdsaKeyPair::from_pkcs8(
            &ours::signature::ML_DSA_65_SIGNING,
            pkcs8.as_ref(),
        )
        .map(drop),
        theirs::signature::PqdsaKeyPair::from_pkcs8(
            &theirs::signature::ML_DSA_65_SIGNING,
            pkcs8.as_ref(),
        )
        .map(drop),
    );
    assert_eq!(ours_mismatch.description_(), "Unspecified");
    assert_eq!(theirs_mismatch.description_(), "Unspecified");
    assert_eq!(
        ours_mismatch == ours_unspecified,
        theirs_mismatch == theirs_unspecified
    );
    assert_eq!(ours_mismatch, ours_unspecified);
    assert_eq!(theirs_mismatch, theirs_unspecified);
}
