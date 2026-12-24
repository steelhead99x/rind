//! Secret-safe debug output and public error messages.

#[test]
fn errors_describe_the_failure() {
    use rind::Error;

    for (error, reason) in [
        (Error::WrongLength, "wrong length"),
        (Error::BadSignature, "did not verify"),
        (Error::DecryptFailed, "did not authenticate"),
        (Error::RngFailed, "random source failed"),
        (Error::NotEqual, "not equal"),
        (Error::Fault, "consistency check failed"),
        (Error::MessageLimitReached, "message limit"),
        (Error::Unsupported, "algorithm"),
        (Error::OutOfMemory, "memory"),
    ] {
        assert!(error.to_string().contains(reason), "{error:?}: {error}");
    }

    use rind::agreement::{PrivateKey, X25519};
    let key = PrivateKey::generate(&X25519).unwrap();
    let error = rind::KeyPair::from_pkcs8(key.to_pkcs8().as_ref()).unwrap_err();
    assert!(error.to_string().contains("X25519 key, which cannot sign"));
}

#[test]
fn p256_rejections_describe_the_encoding() {
    use rind::agreement::{ECDH_P256, PrivateKey, PublicKey};
    use rind::hpke::{self, DHKEM_P256_HKDF_SHA256};

    use crate::common::der;

    // ECPrivateKey version 1 with a correctly sized, zero scalar.
    let sec1 = der(0x30, &[&[2, 1, 1][..], &der(4, &[0; 32])].concat());
    let error = PrivateKey::from_sec1(&ECDH_P256, &sec1).unwrap_err();
    assert!(error.to_string().contains("private scalar of zero"));

    // A valid hybrid point for ECDH is not an RFC 9180 public key.
    let key = PrivateKey::generate(&ECDH_P256).unwrap();
    let mut hybrid = key.public_key().as_ref().to_vec();
    hybrid[0] = 0x06 | (hybrid[64] & 1);
    PublicKey::new(&ECDH_P256, &hybrid).unwrap();
    let error = hpke::PublicKey::new(&DHKEM_P256_HKDF_SHA256, &hybrid).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("neither compressed nor uncompressed")
    );
}

/// Formats `value`, whose secret bytes are all 0xff, failing if they show.
fn show(value: &impl core::fmt::Debug) -> String {
    let shown = format!("{value:?}");
    assert!(!shown.contains("255") && !shown.contains("ff"), "{shown}");
    shown
}

#[test]
fn aead() {
    use rind::aead::{
        AES_128_GCM, AES_192_GCM, AES_256_GCM, CHACHA20_POLY1305, Key, Nonce, RandomizedNonceKey,
        Sealer,
    };
    for (algorithm, name) in [
        (&AES_128_GCM, "Aes128Gcm"),
        (&AES_192_GCM, "Aes192Gcm"),
        (&AES_256_GCM, "Aes256Gcm"),
        (&CHACHA20_POLY1305, "ChaCha20Poly1305"),
    ] {
        assert_eq!(
            format!("{algorithm:?}"),
            format!("Algorithm {{ id: {name} }}")
        );
        let key = Key::new(algorithm, &[0xff; 32][..algorithm.key_len()]).unwrap();
        assert_eq!(show(&key), format!("Key {{ algorithm: {name}, .. }}"));
        let mut sealer =
            Sealer::new(&key, Nonce::assume_unique_for_key([0xff; 12]), &[0xff]).unwrap();
        sealer.update(&mut [0xff; 3]).unwrap();
        assert_eq!(show(&sealer), format!("Sealer {{ algorithm: {name}, .. }}"));
    }
    let nonce = Nonce::assume_unique_for_key([0xff; 12]);
    assert_eq!(show(&nonce), "Nonce(..)");
    let key = RandomizedNonceKey::new(&[0xff; 32]);
    assert_eq!(show(&key), "RandomizedNonceKey { .. }");

    use rind::aead::gcm::{self, Iv, TagLength};
    use rind::cipher;
    for (algorithm, len) in [(&cipher::AES_128, 16), (&cipher::AES_256, 32)] {
        let key = gcm::Key::new(algorithm, &[0xff; 32][..len], TagLength::Full).unwrap();
        let algorithm = format!("Algorithm {{ key_len: {len} }}");
        assert_eq!(show(&key), format!("Key {{ algorithm: {algorithm}, .. }}"));
    }
    let iv = Iv::assume_unique_for_key(&[0xff; 12]).unwrap();
    assert_eq!(show(&iv), "Iv(..)");
    let key = gcm::Key::new(&cipher::AES_128, &[0xff; 16], TagLength::Full).unwrap();
    let iv = Iv::assume_unique_for_key(&[0xff; 12]).unwrap();
    let tag = key.seal_in_place_separate_tag(iv, &[], &mut []).unwrap();
    assert_eq!(show(&tag), "Tag { len: 16, .. }");

    use rind::aead::quic::{AES_128, AES_256, CHACHA20, HeaderProtectionKey};
    for (algorithm, name) in [
        (&AES_128, "Aes128"),
        (&AES_256, "Aes256"),
        (&CHACHA20, "ChaCha20"),
    ] {
        assert_eq!(
            format!("{algorithm:?}"),
            format!("Algorithm {{ id: {name} }}")
        );
        let key = HeaderProtectionKey::new(algorithm, &[0xff; 32][..algorithm.key_len()]).unwrap();
        let expected = format!("HeaderProtectionKey {{ algorithm: {name}, .. }}");
        assert_eq!(show(&key), expected);
    }
}

#[test]
fn cipher() {
    use rind::cipher::{AES_128, AES_256, Aes, AesCtr, ChaCha20};
    use rind::key_wrap::{self, AesKek};
    for (algorithm, kek, len) in [
        (&AES_128, &key_wrap::AES_128, 16),
        (&AES_256, &key_wrap::AES_256, 32),
    ] {
        let key = &[0xff; 32][..len];
        let algorithm_shown = format!("Algorithm {{ key_len: {len} }}");
        let aes = Aes::new(algorithm, key).unwrap();
        assert_eq!(
            show(&aes),
            format!("Aes {{ algorithm: {algorithm_shown}, .. }}")
        );
        let ctr = AesCtr::new(algorithm, key, 128).unwrap();
        assert_eq!(
            show(&ctr),
            format!("AesCtr {{ algorithm: {algorithm_shown}, .. }}")
        );
        let kek = AesKek::new(kek, key).unwrap();
        assert_eq!(
            show(&kek),
            format!("AesKek {{ algorithm: {algorithm_shown}, .. }}")
        );
    }
    assert_eq!(show(&ChaCha20::new(&[0xff; 32])), "ChaCha20 { .. }");
}

#[test]
fn hmac() {
    use rind::{digest, hkdf, hmac, pbkdf2};
    let key = hmac::Key::new(&hmac::HMAC_SHA384, &[0xff; 32]);
    assert_eq!(show(&key), "Key { algorithm: Sha384, .. }");
    let mut ctx = hmac::Context::with_key(&key);
    ctx.update(&[0xff; 3]);
    assert_eq!(show(&ctx), "Context { algorithm: Sha384, .. }");
    assert_eq!(show(&ctx.sign()), "Tag { algorithm: Sha384, .. }");

    let mut ctx = digest::Context::new(&digest::SHA512_256);
    ctx.update(&[0xff; 3]);
    assert_eq!(show(&ctx), "Context { algorithm: Sha512_256, .. }");
    assert_eq!(
        format!("{:?}", digest::SHA256),
        "Algorithm { id: Sha256, output_len: 32 }"
    );
    let hash = digest::digest(&digest::SHA256, b"");
    let bytes = format!("{:?}", hash.as_ref());
    assert_eq!(
        format!("{hash:?}"),
        format!("Digest {{ algorithm: Sha256, value: {bytes} }}")
    );

    let salt = hkdf::Salt::new(&hkdf::HKDF_SHA256, &[0xff; 32]);
    assert_eq!(show(&salt), "Salt { algorithm: Sha256, .. }");
    let prk = salt.extract(&[0xff; 32]);
    assert_eq!(show(&prk), "Prk { algorithm: Sha256, .. }");

    let secret = pbkdf2::Secret::new(&pbkdf2::PBKDF2_HMAC_SHA512, &[0xff; 8]);
    assert_eq!(show(&secret), "Secret { algorithm: Sha512, .. }");
    assert_eq!(format!("{:?}", hmac::HMAC_SHA384), "Algorithm(Sha384)");
}

#[test]
fn kem() {
    use rind::kem::{Algorithm, DecapsulationKey, MlKem512, MlKem768, MlKem1024, XWing};
    fn check<A: Algorithm>() {
        let key = DecapsulationKey::<A>::generate().unwrap();
        assert_eq!(format!("{key:?}"), "DecapsulationKey { .. }");
        assert_eq!(format!("{:?}", key.to_seed().unwrap()), "Seed(..)");
        let public = key.public_key();
        let shown = format!("{:?}", public.as_ref());
        assert_eq!(format!("{public:?}"), format!("EncapsulationKey({shown})"));
        let (ciphertext, secret) = public.encapsulate().unwrap();
        let shown = format!("{:?}", ciphertext.as_ref());
        assert_eq!(format!("{ciphertext:?}"), format!("Ciphertext({shown})"));
        assert_eq!(format!("{secret:?}"), "SharedSecret(..)");
    }
    check::<MlKem512>();
    check::<MlKem768>();
    check::<MlKem1024>();
    check::<XWing>();
    let key = DecapsulationKey::<MlKem768>::from_seed(&[0xff; 64]).unwrap();
    assert_eq!(show(&key.to_bytes()), "DecapsulationKeyBytes(..)");
}

#[test]
fn rsa() {
    use rind::rsa::{DecryptingKey, OAEP_SHA256};
    assert_eq!(format!("{OAEP_SHA256:?}"), "OaepAlgorithm(Sha256)");
    let der = include_bytes!("../../../rind/src/high/rsa/rsa2048.der");
    let key = DecryptingKey::from_pkcs1(&OAEP_SHA256, der).unwrap();
    assert_eq!(
        format!("{key:?}"),
        "DecryptingKey { algorithm: OaepAlgorithm(Sha256), .. }"
    );
    let public = key.public_key();
    let bytes = format!("{:?}", public.as_ref());
    assert_eq!(
        format!("{public:?}"),
        format!("EncryptingKey {{ algorithm: OaepAlgorithm(Sha256), bytes: {bytes} }}")
    );
    let ciphertext = public.encrypt(&[0xff; 4], b"").unwrap();
    let bytes = format!("{:?}", ciphertext.as_ref());
    assert_eq!(format!("{ciphertext:?}"), format!("Ciphertext({bytes})"));
    let plaintext = key.decrypt(ciphertext.as_ref(), b"").unwrap();
    assert_eq!(show(&plaintext), "Plaintext(..)");

    use rind::rsa::{KeyPairComponents, PublicKeyComponents};
    let private = [0xffu8];
    let components = KeyPairComponents {
        public_key: PublicKeyComponents {
            n: &[1u8][..],
            e: &[3],
        },
        d: &private,
        p: &private,
        q: &private,
        dp: &private,
        dq: &private,
        qi: &private,
    };
    assert_eq!(
        show(&components),
        "KeyPairComponents { public_key: PublicKeyComponents { n: [1], e: [3] }, .. }"
    );
}

#[test]
fn signature() {
    use rind::{ecdsa, ed25519, ml_dsa, rsa};
    let ecdsa = r#"Ecdsa { curve: P256, hash: Sha256, encoding: Asn1 }"#;
    assert_eq!(
        format!("{:?}", ecdsa::verify::P256_SHA256_ASN1),
        format!("VerificationAlgorithm({ecdsa})")
    );
    let rsa = "VerificationAlgorithm { verification: Scheme(RsaScheme { padding: Pkcs1, hash: Sha256 }), min_bits: 2048 }";
    assert_eq!(format!("{:?}", rsa::verify::PKCS1_SHA256), rsa);

    let algorithm = &ecdsa::sign::P256_SHA256_ASN1;
    assert_eq!(
        format!("{algorithm:?}"),
        format!("SigningAlgorithm({ecdsa})")
    );
    let pair = ecdsa::KeyPair::generate(algorithm).unwrap();
    let public = pair.public_key();
    let point = format!("{:?}", public.as_ref());
    assert_eq!(
        format!("{pair:?}"),
        format!("KeyPair {{ algorithm: {ecdsa}, public_key: {point}, .. }}")
    );
    assert_eq!(
        format!("{public:?}"),
        format!("PublicKey {{ algorithm: {ecdsa}, bytes: {point} }}")
    );
    let signature = pair.sign(b"").unwrap();
    let bytes = format!("{:?}", signature.as_ref());
    assert_eq!(format!("{signature:?}"), format!("Signature({bytes})"));
    let spki = public.to_spki();
    let bytes = format!("{:?}", spki.as_ref());
    assert_eq!(format!("{spki:?}"), format!("Spki({bytes})"));
    assert_eq!(format!("{:?}", pair.to_pkcs8()), "Pkcs8(..)");
    assert_eq!(format!("{:?}", pair.to_sec1()), "Sec1(..)");
    assert_eq!(format!("{:?}", pair.to_scalar()), "Scalar(..)");

    let pss = "RsaScheme { padding: Pss(Hash), hash: Sha256 }";
    assert_eq!(
        format!("{:?}", rsa::sign::PSS_SHA256),
        format!("SigningAlgorithm({pss})")
    );
    let pair = rsa::KeyPair::from_pkcs8(include_bytes!(
        "../../../rind/src/high/rsa/rsa2048.pkcs8.der"
    ))
    .unwrap();
    let public = pair.public_key();
    let bytes = format!("{:?}", public.as_ref());
    assert_eq!(
        format!("{pair:?}"),
        format!("KeyPair {{ public_key: {bytes}, .. }}")
    );
    assert_eq!(format!("{public:?}"), format!("PublicKey({bytes})"));

    let pair = ed25519::KeyPair::generate().unwrap();
    let bytes = format!("{:?}", pair.public_key().as_ref());
    assert_eq!(
        format!("{pair:?}"),
        format!("KeyPair {{ public_key: {bytes}, .. }}")
    );
    assert_eq!(
        format!("{:?}", pair.public_key()),
        format!("PublicKey({bytes})")
    );
    assert_eq!(format!("{:?}", pair.to_seed()), "Seed(..)");

    let pair = ml_dsa::KeyPair::<ml_dsa::MlDsa65>::generate().unwrap();
    assert_eq!(format!("{pair:?}"), "KeyPair { algorithm: ML-DSA-65, .. }");
    let public = pair.public_key();
    let bytes = format!("{:?}", public.as_ref());
    assert_eq!(
        format!("{public:?}"),
        format!("PublicKey {{ algorithm: ML-DSA-65, bytes: {bytes} }}")
    );
    let signature = pair.sign(b"", b"").unwrap();
    let bytes = format!("{:?}", signature.as_ref());
    assert_eq!(format!("{signature:?}"), format!("Signature({bytes})"));
    assert_eq!(format!("{:?}", pair.to_seed().unwrap()), "Seed(..)");
    assert_eq!(format!("{:?}", pair.to_pkcs8()), "Pkcs8(..)");

    use rind::slh_dsa::{self, SlhDsaShake128f};
    let pair = slh_dsa::KeyPair::<SlhDsaShake128f>::generate().unwrap();
    assert_eq!(
        format!("{pair:?}"),
        "KeyPair { algorithm: SLH-DSA-SHAKE-128f, .. }"
    );
    let public = pair.public_key();
    let bytes = format!("{:?}", public.as_ref());
    assert_eq!(
        format!("{public:?}"),
        format!("PublicKey {{ algorithm: SLH-DSA-SHAKE-128f, bytes: {bytes} }}")
    );
    assert_eq!(format!("{:?}", pair.to_pkcs8()), "Pkcs8(..)");
    // A signature takes Miri half an hour; the native runs sign.
    if cfg!(miri) {
        return;
    }
    let signature = pair.sign(&[], b"").unwrap();
    let bytes = format!("{:?}", signature.as_ref());
    assert_eq!(format!("{signature:?}"), format!("Signature({bytes})"));
}

#[test]
fn agreement() {
    use rind::agreement::{ECDH_P256, PrivateKey};
    assert_eq!(format!("{ECDH_P256:?}"), "EcdhP256");
    let key = PrivateKey::generate(&ECDH_P256).unwrap();
    assert_eq!(format!("{key:?}"), "PrivateKey { algorithm: EcdhP256, .. }");
    assert_eq!(format!("{:?}", key.to_scalar()), "Scalar(..)");
    let public = key.public_key();
    let bytes = format!("{:?}", public.as_ref());
    assert_eq!(format!("{public:?}"), format!("PublicKey({bytes})"));
    let secret = key.agree(public.as_ref()).unwrap();
    assert_eq!(format!("{secret:?}"), "SharedSecret(..)");
}

#[test]
fn agreement_algorithms_differ() {
    use rind::agreement::{ECDH_P256, ECDH_P384, ECDH_P521, X25519};
    let algorithms = [&X25519, &ECDH_P256, &ECDH_P384, &ECDH_P521];
    for (i, a) in algorithms.iter().enumerate() {
        for (j, b) in algorithms.iter().enumerate() {
            assert_eq!(a == b, i == j, "{a:?} {b:?}");
        }
    }
}
