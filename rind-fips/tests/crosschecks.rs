// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The module against aws-lc-rs, through its C ABI and its own optimized
//! build of rind: each side verifies, opens, decapsulates, or agrees on what
//! the other made, loads the other's stored keys, and derives, hashes,
//! encrypts, or wraps the same inputs to the same bytes.
#![cfg(rind_fips_module)]

use std::num::NonZeroU32;

use aws_lc_rs::signature::{self as theirs, KeyPair as _};
use rind_fips::{
    aead, agreement, cipher, digest, ecdsa, ed25519, hkdf, hmac, kem, ml_dsa, pbkdf2, rsa,
};

/// `len` random bytes, from the module.
fn random(len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    rind_fips::rand::fill(&mut out).unwrap();
    out
}

/// How many messages each pair signs or derives from.
const ROUNDS: usize = 8;

#[test]
fn ecdsa() {
    let rng = aws_lc_rs::rand::SystemRandom::new();
    for (ours_sign, ours_verify, theirs_sign, theirs_verify) in [
        (
            &ecdsa::sign::P256_SHA256_ASN1,
            &ecdsa::verify::P256_SHA256_ASN1,
            &theirs::ECDSA_P256_SHA256_ASN1_SIGNING,
            &theirs::ECDSA_P256_SHA256_ASN1,
        ),
        (
            &ecdsa::sign::P256_SHA256_FIXED,
            &ecdsa::verify::P256_SHA256_FIXED,
            &theirs::ECDSA_P256_SHA256_FIXED_SIGNING,
            &theirs::ECDSA_P256_SHA256_FIXED,
        ),
        (
            &ecdsa::sign::P384_SHA384_ASN1,
            &ecdsa::verify::P384_SHA384_ASN1,
            &theirs::ECDSA_P384_SHA384_ASN1_SIGNING,
            &theirs::ECDSA_P384_SHA384_ASN1,
        ),
        (
            &ecdsa::sign::P384_SHA384_FIXED,
            &ecdsa::verify::P384_SHA384_FIXED,
            &theirs::ECDSA_P384_SHA384_FIXED_SIGNING,
            &theirs::ECDSA_P384_SHA384_FIXED,
        ),
        (
            &ecdsa::sign::P521_SHA512_ASN1,
            &ecdsa::verify::P521_SHA512_ASN1,
            &theirs::ECDSA_P521_SHA512_ASN1_SIGNING,
            &theirs::ECDSA_P521_SHA512_ASN1,
        ),
        (
            &ecdsa::sign::P521_SHA512_FIXED,
            &ecdsa::verify::P521_SHA512_FIXED,
            &theirs::ECDSA_P521_SHA512_FIXED_SIGNING,
            &theirs::ECDSA_P521_SHA512_FIXED,
        ),
    ] {
        for _ in 0..ROUNDS {
            let message = random(100);

            // Theirs verifies ours.
            let ours = ecdsa::KeyPair::generate(ours_sign).unwrap();
            let ours_public = ours.public_key();
            let signature = ours.sign(&message).unwrap();
            theirs::UnparsedPublicKey::new(theirs_verify, ours_public.as_ref())
                .verify(&message, signature.as_ref())
                .unwrap();

            // Ours verifies theirs, and refuses it for another message.
            let theirs_key = theirs::EcdsaKeyPair::generate(theirs_sign).unwrap();
            let signature = theirs_key.sign(&rng, &message).unwrap();
            let verifier =
                ecdsa::PublicKey::new(ours_verify, theirs_key.public_key().as_ref()).unwrap();
            verifier.verify(&message, signature.as_ref()).unwrap();
            assert_eq!(
                verifier.verify(b"another message", signature.as_ref()),
                Err(rind_fips::Error::BadSignature)
            );

            // Each loads the other's PKCS#8 as the same key.
            let pkcs8 = theirs_key.to_pkcs8v1().unwrap();
            let loaded = ecdsa::KeyPair::from_pkcs8(ours_sign, pkcs8.as_ref()).unwrap();
            assert_eq!(
                loaded.public_key().as_ref(),
                theirs_key.public_key().as_ref()
            );
            let loaded =
                theirs::EcdsaKeyPair::from_pkcs8(theirs_sign, ours.to_pkcs8().as_ref()).unwrap();
            assert_eq!(loaded.public_key().as_ref(), ours_public.as_ref());
        }
    }
}

#[test]
fn ed25519() {
    for _ in 0..ROUNDS {
        let message = random(100);

        // Signing is deterministic, so one key signs alike on both sides.
        let ours = ed25519::KeyPair::generate().unwrap();
        let theirs_key = theirs::Ed25519KeyPair::from_pkcs8(ours.to_pkcs8().as_ref()).unwrap();
        let ours_public = ours.public_key();
        assert_eq!(ours_public.as_ref(), theirs_key.public_key().as_ref());
        let signature = ours.sign(&message);
        assert_eq!(signature.as_ref(), theirs_key.sign(&message).as_ref());
        theirs::UnparsedPublicKey::new(&theirs::ED25519, ours_public.as_ref())
            .verify(&message, signature.as_ref())
            .unwrap();

        // Ours loads theirs, and verifies what it signs.
        let theirs_key = theirs::Ed25519KeyPair::generate().unwrap();
        let pkcs8 = theirs_key.to_pkcs8().unwrap();
        let loaded = ed25519::KeyPair::from_pkcs8(pkcs8.as_ref()).unwrap();
        assert_eq!(
            loaded.public_key().as_ref(),
            theirs_key.public_key().as_ref()
        );
        let signature = theirs_key.sign(&message);
        ed25519::PublicKey::new(theirs_key.public_key().as_ref())
            .unwrap()
            .verify(&message, signature.as_ref())
            .unwrap();
    }
}

#[test]
fn rsa() {
    let rng = aws_lc_rs::rand::SystemRandom::new();
    // Key generation is slow, so two keys each sign every algorithm.
    let ours = rsa::KeyPair::generate(rsa::KeySize::Rsa2048).unwrap();
    let theirs_key = aws_lc_rs::rsa::KeyPair::generate(aws_lc_rs::rsa::KeySize::Rsa2048).unwrap();
    // PKCS#1 v1.5 signing is deterministic, so ours loaded into theirs
    // signs alike.
    let ours_in_theirs = aws_lc_rs::rsa::KeyPair::from_pkcs8(ours.to_pkcs8().as_ref()).unwrap();
    for (ours_sign, ours_verify, theirs_sign, theirs_verify, deterministic) in [
        (
            &rsa::sign::PKCS1_SHA256,
            &rsa::verify::PKCS1_SHA256,
            &theirs::RSA_PKCS1_SHA256,
            &theirs::RSA_PKCS1_2048_8192_SHA256,
            true,
        ),
        (
            &rsa::sign::PKCS1_SHA384,
            &rsa::verify::PKCS1_SHA384,
            &theirs::RSA_PKCS1_SHA384,
            &theirs::RSA_PKCS1_2048_8192_SHA384,
            true,
        ),
        (
            &rsa::sign::PKCS1_SHA512,
            &rsa::verify::PKCS1_SHA512,
            &theirs::RSA_PKCS1_SHA512,
            &theirs::RSA_PKCS1_2048_8192_SHA512,
            true,
        ),
        (
            &rsa::sign::PSS_SHA256,
            &rsa::verify::PSS_SHA256,
            &theirs::RSA_PSS_SHA256,
            &theirs::RSA_PSS_2048_8192_SHA256,
            false,
        ),
        (
            &rsa::sign::PSS_SHA384,
            &rsa::verify::PSS_SHA384,
            &theirs::RSA_PSS_SHA384,
            &theirs::RSA_PSS_2048_8192_SHA384,
            false,
        ),
        (
            &rsa::sign::PSS_SHA512,
            &rsa::verify::PSS_SHA512,
            &theirs::RSA_PSS_SHA512,
            &theirs::RSA_PSS_2048_8192_SHA512,
            false,
        ),
    ] {
        let message = random(100);

        // Theirs verifies ours, whose public key is its PKCS#1 DER.
        let signature = ours.sign(ours_sign, &message).unwrap();
        theirs::UnparsedPublicKey::new(theirs_verify, ours.public_key().as_ref())
            .verify(&message, signature.as_ref())
            .unwrap();
        if deterministic {
            let mut theirs_signature = vec![0; ours_in_theirs.public_modulus_len()];
            ours_in_theirs
                .sign(theirs_sign, &rng, &message, &mut theirs_signature)
                .unwrap();
            assert_eq!(signature.as_ref(), theirs_signature);
        }

        // Ours verifies theirs.
        let mut theirs_signature = vec![0; theirs_key.public_modulus_len()];
        theirs_key
            .sign(theirs_sign, &rng, &message, &mut theirs_signature)
            .unwrap();
        rsa::PublicKey::new(theirs_key.public_key().as_ref())
            .unwrap()
            .verify(ours_verify, &message, &theirs_signature)
            .unwrap();
    }
}

#[test]
fn ml_dsa() {
    use aws_lc_rs::signature::{
        ML_DSA_44, ML_DSA_44_SIGNING, ML_DSA_65, ML_DSA_65_SIGNING, ML_DSA_87, ML_DSA_87_SIGNING,
    };
    use rind_fips::ml_dsa::{MlDsa44, MlDsa65, MlDsa87};

    check::<MlDsa44>(&ML_DSA_44_SIGNING, &ML_DSA_44);
    check::<MlDsa65>(&ML_DSA_65_SIGNING, &ML_DSA_65);
    check::<MlDsa87>(&ML_DSA_87_SIGNING, &ML_DSA_87);
}

fn check<P: ml_dsa::ParameterSet>(
    theirs_signing: &'static theirs::PqdsaSigningAlgorithm,
    theirs_verifying: &'static theirs::PqdsaVerificationAlgorithm,
) {
    use aws_lc_rs::signature::PqdsaKeyPair;

    for _ in 0..ROUNDS {
        // One seed gives both sides the same key and encodings.
        let seed = random(32);
        let theirs_key = PqdsaKeyPair::from_seed(theirs_signing, &seed).unwrap();
        let ours = ml_dsa::KeyPair::<P>::from_seed(&seed).unwrap();
        let public = theirs_key.public_key().as_ref().to_vec();
        assert_eq!(ours.public_key().as_ref(), public);
        assert_eq!(
            ours.to_pkcs8().as_ref(),
            theirs_key.to_pkcs8v1().unwrap().as_ref()
        );

        // Signing is hedged, so each verifies the other's signature rather
        // than matching its bytes.
        let message = random(100);
        let signature = ours.sign(&message).unwrap();
        theirs::UnparsedPublicKey::new(theirs_verifying, &public)
            .verify(&message, signature.as_ref())
            .unwrap();
        let mut theirs_signature = vec![0; theirs_signing.signature_len()];
        theirs_key.sign(&message, &mut theirs_signature).unwrap();
        ml_dsa::PublicKey::<P>::new(&public)
            .unwrap()
            .verify(&message, &theirs_signature)
            .unwrap();
    }
}

#[test]
fn ecdh() {
    for (ours_algorithm, theirs_algorithm) in [
        (&agreement::ECDH_P256, &aws_lc_rs::agreement::ECDH_P256),
        (&agreement::ECDH_P384, &aws_lc_rs::agreement::ECDH_P384),
        (&agreement::ECDH_P521, &aws_lc_rs::agreement::ECDH_P521),
    ] {
        for _ in 0..ROUNDS {
            let ours = agreement::PrivateKey::generate(ours_algorithm).unwrap();
            let theirs_key = aws_lc_rs::agreement::PrivateKey::generate(theirs_algorithm).unwrap();
            let theirs_public = theirs_key.compute_public_key().unwrap();

            let ours_secret = ours.agree(theirs_public.as_ref()).unwrap();
            let theirs_secret = aws_lc_rs::agreement::agree(
                &theirs_key,
                aws_lc_rs::agreement::UnparsedPublicKey::new(
                    theirs_algorithm,
                    ours.public_key().as_ref(),
                ),
                (),
                |secret| Ok(secret.to_vec()),
            )
            .unwrap();
            assert_eq!(ours_secret.as_ref(), theirs_secret);
        }
    }
}

#[test]
fn ml_kem() {
    use aws_lc_rs::kem::{ML_KEM_512, ML_KEM_768, ML_KEM_1024};

    ml_kem_set::<kem::MlKem512>(&ML_KEM_512);
    ml_kem_set::<kem::MlKem768>(&ML_KEM_768);
    ml_kem_set::<kem::MlKem1024>(&ML_KEM_1024);
}

fn ml_kem_set<A: kem::Algorithm>(algorithm: &'static aws_lc_rs::kem::Algorithm) {
    use aws_lc_rs::kem::{Ciphertext, DecapsulationKey, EncapsulationKey};

    for _ in 0..ROUNDS {
        // Theirs decapsulates what ours encapsulates to it.
        let theirs_key = DecapsulationKey::generate(algorithm).unwrap();
        let theirs_public = theirs_key.encapsulation_key().unwrap().key_bytes().unwrap();
        let (ciphertext, secret) = kem::EncapsulationKey::<A>::new(theirs_public.as_ref())
            .unwrap()
            .encapsulate()
            .unwrap();
        let theirs_secret = theirs_key
            .decapsulate(Ciphertext::from(ciphertext.as_ref()))
            .unwrap();
        assert_eq!(secret.as_ref(), theirs_secret.as_ref());

        // Ours decapsulates what theirs encapsulates to it.
        let ours = kem::DecapsulationKey::<A>::generate().unwrap();
        let (ciphertext, theirs_secret) =
            EncapsulationKey::new(algorithm, ours.public_key().as_ref())
                .unwrap()
                .encapsulate()
                .unwrap();
        let ciphertext = kem::Ciphertext::new(ciphertext.as_ref()).unwrap();
        let secret = ours.decapsulate(&ciphertext);
        assert_eq!(secret.as_ref(), theirs_secret.as_ref());
    }
}

#[test]
fn hmac() {
    for (ours, theirs_algorithm) in [
        (
            &hmac::legacy::HMAC_SHA1,
            aws_lc_rs::hmac::HMAC_SHA1_FOR_LEGACY_USE_ONLY,
        ),
        (&hmac::HMAC_SHA256, aws_lc_rs::hmac::HMAC_SHA256),
        (&hmac::HMAC_SHA384, aws_lc_rs::hmac::HMAC_SHA384),
        (&hmac::HMAC_SHA512, aws_lc_rs::hmac::HMAC_SHA512),
    ] {
        // Keys shorter than, as long as, and longer than a hash block.
        for (key_len, message_len) in [(0, 0), (16, 1), (64, 64), (128, 200), (200, 1000)] {
            let (key, message) = (random(key_len), random(message_len));
            let tag = hmac::sign(&hmac::Key::new(ours, &key), &message);
            let theirs_tag =
                aws_lc_rs::hmac::sign(&aws_lc_rs::hmac::Key::new(theirs_algorithm, &key), &message);
            assert_eq!(tag.as_ref(), theirs_tag.as_ref());
        }
    }
}

/// aws-lc-rs's HKDF output length.
struct Len(usize);

impl aws_lc_rs::hkdf::KeyType for Len {
    fn len(&self) -> usize {
        self.0
    }
}

#[test]
fn hkdf() {
    for (ours, theirs_algorithm) in [
        (
            &hkdf::legacy::HKDF_SHA1,
            aws_lc_rs::hkdf::HKDF_SHA1_FOR_LEGACY_USE_ONLY,
        ),
        (&hkdf::HKDF_SHA256, aws_lc_rs::hkdf::HKDF_SHA256),
        (&hkdf::HKDF_SHA384, aws_lc_rs::hkdf::HKDF_SHA384),
        (&hkdf::HKDF_SHA512, aws_lc_rs::hkdf::HKDF_SHA512),
    ] {
        for (salt_len, secret_len, out_len) in [(16, 32, 16), (32, 64, 42), (100, 100, 300)] {
            let (salt, secret, info) = (random(salt_len), random(secret_len), random(20));
            let info = [&info[..10], &info[10..]];
            let mut out = vec![0u8; out_len];
            hkdf::Salt::new(ours, &salt)
                .extract(&secret)
                .unwrap()
                .fill(&info, &mut out)
                .unwrap();
            let mut theirs_out = vec![0u8; out_len];
            aws_lc_rs::hkdf::Salt::new(theirs_algorithm, &salt)
                .extract(&secret)
                .expand(&info, Len(out_len))
                .unwrap()
                .fill(&mut theirs_out)
                .unwrap();
            assert_eq!(out, theirs_out);

            // The secret taken as a PRK as it is, up to the 64 bytes
            // aws-lc-rs's `new_less_safe` holds before it panics.
            let prk = &secret[..secret.len().min(64)];
            hkdf::Prk::new(ours, prk).fill(&info, &mut out).unwrap();
            aws_lc_rs::hkdf::Prk::new_less_safe(theirs_algorithm, prk)
                .expand(&info, Len(out_len))
                .unwrap()
                .fill(&mut theirs_out)
                .unwrap();
            assert_eq!(out, theirs_out);
        }
    }
}

#[test]
fn pbkdf2() {
    for (ours, theirs_algorithm) in [
        (
            &pbkdf2::legacy::PBKDF2_HMAC_SHA1,
            aws_lc_rs::pbkdf2::PBKDF2_HMAC_SHA1,
        ),
        (
            &pbkdf2::PBKDF2_HMAC_SHA256,
            aws_lc_rs::pbkdf2::PBKDF2_HMAC_SHA256,
        ),
        (
            &pbkdf2::PBKDF2_HMAC_SHA384,
            aws_lc_rs::pbkdf2::PBKDF2_HMAC_SHA384,
        ),
        (
            &pbkdf2::PBKDF2_HMAC_SHA512,
            aws_lc_rs::pbkdf2::PBKDF2_HMAC_SHA512,
        ),
    ] {
        // At SP 800-132's floors and above them; outputs past one block.
        for (password_len, salt_len, iterations, out_len) in
            [(14, 16, 1000, 14), (32, 32, 1001, 100)]
        {
            let (password, salt) = (random(password_len), random(salt_len));
            let iterations = NonZeroU32::new(iterations).unwrap();
            let secret = pbkdf2::Secret::new(ours, &password);
            let mut out = vec![0u8; out_len];
            secret.derive(iterations, &salt, &mut out).unwrap();
            let mut theirs_out = vec![0u8; out_len];
            aws_lc_rs::pbkdf2::derive(
                theirs_algorithm,
                iterations,
                &salt,
                &password,
                &mut theirs_out,
            );
            assert_eq!(out, theirs_out);
        }
    }
}

#[test]
fn aes_gcm() {
    use aws_lc_rs::aead::{Aad, LessSafeKey, Nonce, UnboundKey};

    for (ours, theirs_algorithm) in [
        (&aead::AES_128_GCM, &aws_lc_rs::aead::AES_128_GCM),
        (&aead::AES_192_GCM, &aws_lc_rs::aead::AES_192_GCM),
        (&aead::AES_256_GCM, &aws_lc_rs::aead::AES_256_GCM),
    ] {
        for len in [0, 1, 16, 63, 64, 1000] {
            let key = random(ours.key_len());
            let nonce: [u8; 12] = random(12).try_into().unwrap();
            let (aad, message) = (random(len % 40), random(len));
            let theirs_key = LessSafeKey::new(UnboundKey::new(theirs_algorithm, &key).unwrap());
            let mut sealed = message.clone();
            theirs_key
                .seal_in_place_append_tag(
                    Nonce::assume_unique_for_key(nonce),
                    Aad::from(&aad),
                    &mut sealed,
                )
                .unwrap();

            let ours_key = aead::Key::new(ours, &key).unwrap();
            let opened = ours_key
                .open_in_place(aead::Nonce::assume_unique_for_key(nonce), &aad, &mut sealed)
                .unwrap();
            assert_eq!(opened, message);

            // What the module seals under a random nonce, aws-lc-rs opens.
            let ours_key = aead::RandomizedNonceKey::new(ours, &key).unwrap();
            let mut sealed = message.clone();
            let nonce = ours_key
                .seal_in_place_append_tag(&aad, &mut sealed)
                .unwrap();
            let nonce = Nonce::try_assume_unique_for_key(nonce.as_ref()).unwrap();
            let opened = theirs_key
                .open_in_place(nonce, Aad::from(&aad), &mut sealed)
                .unwrap();
            assert_eq!(opened, message);
        }
    }
}

/// A TLS 1.3 record key seals and refuses each record as aws-lc's does.
#[test]
fn tls13_records() {
    use aws_lc_rs::aead::{Aad, Nonce, TlsProtocolId, TlsRecordSealingKey};

    for (ours, theirs_algorithm) in [
        (&aead::AES_128_GCM, &aws_lc_rs::aead::AES_128_GCM),
        (&aead::AES_256_GCM, &aws_lc_rs::aead::AES_256_GCM),
    ] {
        let key = random(ours.key_len());
        let iv: [u8; 12] = random(12).try_into().unwrap();
        let mut ours_key =
            aead::TlsRecordSealingKey::new(ours, aead::TlsProtocolId::TLS13, &key).unwrap();
        let mut theirs_key =
            TlsRecordSealingKey::new(theirs_algorithm, TlsProtocolId::TLS13, &key).unwrap();
        // Increasing, repeated, decreasing, and wrapping sequence numbers,
        // then random ones.
        let mut seqs = vec![0, 0, 1, 2, 2, 1, 10, 9, u64::MAX, u64::MAX - 1, u64::MAX];
        let mut counter = 0u64;
        seqs.extend((0..64).map(|_| {
            counter = counter.wrapping_add(u64::from(random(1)[0] % 3));
            counter
        }));
        let mut ours_key_late =
            aead::TlsRecordSealingKey::new(ours, aead::TlsProtocolId::TLS13, &key).unwrap();
        let mut theirs_key_late =
            TlsRecordSealingKey::new(theirs_algorithm, TlsProtocolId::TLS13, &key).unwrap();
        for (i, seq) in seqs.into_iter().enumerate() {
            let mut nonce = iv;
            for (n, s) in nonce[4..].iter_mut().zip(seq.to_be_bytes()) {
                *n ^= s;
            }
            let (aad, message) = (random(13), random(i * 3));
            // The first keys see the fixed steps; fresh ones see the random
            // sequence from its start.
            let (ours_key, theirs_key) = match i < 11 {
                true => (&mut ours_key, &mut theirs_key),
                false => (&mut ours_key_late, &mut theirs_key_late),
            };
            let mut ours_out = message.clone();
            let ours_result = ours_key.seal_in_place_append_tag(
                aead::Nonce::assume_unique_for_key(nonce),
                &aad,
                &mut ours_out,
            );
            let mut theirs_out = message.clone();
            let theirs_result = theirs_key.seal_in_place_append_tag(
                Nonce::assume_unique_for_key(nonce),
                Aad::from(&aad),
                &mut theirs_out,
            );
            assert_eq!(
                ours_result.is_ok(),
                theirs_result.is_ok(),
                "record {i}, seq {seq}"
            );
            match ours_result {
                Ok(()) => assert_eq!(ours_out, theirs_out),
                Err(error) => {
                    // Both zero the record; aws-lc-rs also appends a zero tag.
                    assert_eq!(error, rind_fips::Error::MessageLimitReached);
                    assert!(ours_out.iter().all(|&b| b == 0));
                    assert_eq!(theirs_out, vec![0; message.len() + 16]);
                }
            }
        }
    }
}

/// A QUIC packet key seals as aws-lc-rs seals under the IV XORed with the
/// packet number, for both AES key sizes, in any order, and refuses a repeat
/// or a packet number 1024 or more below the highest sealed.
#[test]
fn quic_packets() {
    use aws_lc_rs::aead::{Aad, LessSafeKey, Nonce, UnboundKey};

    for (ours, theirs_algorithm) in [
        (&aead::AES_128_GCM, &aws_lc_rs::aead::AES_128_GCM),
        (&aead::AES_256_GCM, &aws_lc_rs::aead::AES_256_GCM),
    ] {
        let key = random(ours.key_len());
        let iv: [u8; 12] = random(12).try_into().unwrap();
        let mut ours_key = aead::quic::PacketSealingKey::new(ours, &key, &iv).unwrap();
        let theirs_key = LessSafeKey::new(UnboundKey::new(theirs_algorithm, &key).unwrap());
        let base = u64::from_be_bytes(random(8).try_into().unwrap()) >> 3;
        let steps = [
            (base + 1, true),
            (base, true),
            (base + 1, false),
            (base + 7, true),
            (base + 3, true),
            (base + 3, false),
            (base + 1031, true),
            (base + 8, true),
            (base + 7, false),
            (base + 6, false),
            (base + 2, false),
            (u64::MAX, true),
            (u64::MAX - 1023, true),
            (u64::MAX - 1024, false),
        ];
        for (i, (pn, seals)) in steps.into_iter().enumerate() {
            let mut nonce = iv;
            for (n, p) in nonce[4..].iter_mut().zip(pn.to_be_bytes()) {
                *n ^= p;
            }
            let (aad, message) = (random(13), random(i * 5));
            let mut ours_out = message.clone();
            let ours_result = ours_key.seal_in_place_separate_tag(pn, &aad, &mut ours_out);
            if !seals {
                assert_eq!(
                    ours_result.err(),
                    Some(rind_fips::Error::MessageLimitReached),
                    "step {i}, pn {pn}"
                );
                assert!(ours_out.iter().all(|&b| b == 0));
                continue;
            }
            let tag = ours_result.unwrap();
            let mut theirs_out = message.clone();
            theirs_key
                .seal_in_place_append_tag(
                    Nonce::assume_unique_for_key(nonce),
                    Aad::from(&aad),
                    &mut theirs_out,
                )
                .unwrap();
            ours_out.extend_from_slice(tag.as_ref());
            assert_eq!(ours_out, theirs_out, "step {i}, pn {pn}");
        }
    }
}

#[test]
fn digest() {
    use aws_lc_rs::digest as theirs;

    for (ours, theirs_algorithm) in [
        (&digest::SHA256, &theirs::SHA256),
        (&digest::SHA384, &theirs::SHA384),
        (&digest::SHA512, &theirs::SHA512),
        (&digest::SHA512_256, &theirs::SHA512_256),
        (&digest::SHA3_256, &theirs::SHA3_256),
        (&digest::SHA3_384, &theirs::SHA3_384),
        (&digest::SHA3_512, &theirs::SHA3_512),
    ] {
        // Each side of SHA-2's length field and SHA-3's padding byte.
        for len in [
            0, 1, 55, 56, 64, 71, 72, 103, 104, 111, 112, 128, 135, 136, 1000,
        ] {
            let message = random(len);
            let wanted = theirs::digest(theirs_algorithm, &message);
            assert_eq!(digest::digest(ours, &message).as_ref(), wanted.as_ref());
            let mut context = digest::Context::new(ours);
            let (head, tail) = message.split_at(len / 3);
            context.update(head);
            context.update(tail);
            assert_eq!(context.finish().as_ref(), wanted.as_ref());
        }
    }
}

/// aws-lc-rs's cipher key for `key`, by its length.
fn aws_cipher_key(key: &[u8]) -> aws_lc_rs::cipher::UnboundCipherKey {
    use aws_lc_rs::cipher::{AES_128, AES_192, AES_256, UnboundCipherKey};
    let algorithm = match key.len() {
        16 => &AES_128,
        24 => &AES_192,
        _ => &AES_256,
    };
    UnboundCipherKey::new(algorithm, key).unwrap()
}

/// Each AES key size, with its length.
const AES_KEYS: [(&cipher::Algorithm, usize); 3] = [
    (&cipher::AES_128, 16),
    (&cipher::AES_192, 24),
    (&cipher::AES_256, 32),
];

#[test]
fn aes_block() {
    use aws_lc_rs::cipher::{EncryptingKey, EncryptionContext};

    for (algorithm, key_len) in AES_KEYS {
        for _ in 0..ROUNDS {
            let key = random(key_len);
            let block: [u8; 16] = random(16).try_into().unwrap();
            let mut ours = block;
            cipher::Aes::new(algorithm, &key)
                .unwrap()
                .encrypt_block(&mut ours);
            let mut theirs = block;
            EncryptingKey::ecb(aws_cipher_key(&key))
                .unwrap()
                .less_safe_encrypt(&mut theirs, EncryptionContext::None)
                .unwrap();
            assert_eq!(ours, theirs);
        }
    }
}

#[test]
fn aes_ctr() {
    use aws_lc_rs::cipher::{EncryptingKey, EncryptionContext};

    for (algorithm, key_len) in AES_KEYS {
        // The last counter block wraps all 128 bits, as aws-lc-rs's does.
        for (len, counter_block) in [(1, None), (16, None), (1000, None), (100, Some([0xff; 16]))] {
            let key = random(key_len);
            let counter_block: [u8; 16] =
                counter_block.unwrap_or_else(|| random(16).try_into().unwrap());
            let message = random(len);
            let mut ours = message.clone();
            cipher::AesCtr::new(algorithm, &key, 128)
                .unwrap()
                .apply_keystream(&counter_block, &mut ours)
                .unwrap();
            let mut theirs = message.clone();
            EncryptingKey::ctr(aws_cipher_key(&key))
                .unwrap()
                .less_safe_encrypt(&mut theirs, EncryptionContext::Iv128(counter_block.into()))
                .unwrap();
            assert_eq!(ours, theirs);
        }
    }
}

#[test]
fn aes_cbc() {
    use aws_lc_rs::cipher::{
        DecryptionContext, EncryptionContext, PaddedBlockDecryptingKey, PaddedBlockEncryptingKey,
    };

    for (algorithm, key_len) in AES_KEYS {
        for len in [0, 1, 15, 16, 17, 1000] {
            let key = random(key_len);
            let iv: [u8; 16] = random(16).try_into().unwrap();
            let message = random(len);
            let mut ours = message.clone();
            cipher::AesCbcEncryptingKey::new(algorithm, &key)
                .unwrap()
                .encrypt(cipher::CbcIv::assume_unpredictable(iv), &mut ours)
                .unwrap();
            let mut theirs = message.clone();
            PaddedBlockEncryptingKey::cbc_pkcs7(aws_cipher_key(&key))
                .unwrap()
                .less_safe_encrypt(&mut theirs, EncryptionContext::Iv128(iv.into()))
                .unwrap();
            assert_eq!(ours, theirs);

            // Each decrypts what the other encrypted.
            let decrypting = cipher::AesCbcDecryptingKey::new(algorithm, &key).unwrap();
            assert_eq!(decrypting.decrypt(&iv, &mut theirs).unwrap(), &message[..]);
            let opened = PaddedBlockDecryptingKey::cbc_pkcs7(aws_cipher_key(&key))
                .unwrap()
                .decrypt(&mut ours, DecryptionContext::Iv128(iv.into()))
                .unwrap();
            assert_eq!(opened, &message[..]);
        }
    }
}

#[test]
fn key_wrap() {
    use aws_lc_rs::key_wrap::{AES_128, AES_256, AesKek, KeyWrap, KeyWrapPadded};
    use rind_fips::key_wrap::Mode;

    // aws-lc-rs offers no AES-192 key-encryption key.
    for (ours, theirs_algorithm, kek_len) in [
        (&rind_fips::key_wrap::AES_128, &AES_128, 16),
        (&rind_fips::key_wrap::AES_256, &AES_256, 32),
    ] {
        for len in [16, 24, 32, 40] {
            let (kek, key) = (random(kek_len), random(len));
            let ours_kek = rind_fips::key_wrap::AesKek::new(ours, &kek).unwrap();
            let theirs = || AesKek::new(theirs_algorithm, &kek).unwrap();

            let mut wrapped = vec![0u8; len + 8];
            ours_kek.wrap_key(Mode::Kw, &key, &mut wrapped).unwrap();
            let mut wanted = vec![0u8; len + 8];
            assert_eq!(theirs().wrap(&key, &mut wanted).unwrap(), &wrapped[..]);
            let mut unwrapped = vec![0u8; len];
            ours_kek
                .unwrap_key(Mode::Kw, &wanted, &mut unwrapped)
                .unwrap();
            assert_eq!(unwrapped, key);
        }
        for len in [1, 7, 8, 9, 31, 32] {
            let (kek, key) = (random(kek_len), random(len));
            let ours_kek = rind_fips::key_wrap::AesKek::new(ours, &kek).unwrap();
            let theirs = || AesKek::new(theirs_algorithm, &kek).unwrap();

            let mut wrapped = vec![0u8; len.next_multiple_of(8) + 8];
            ours_kek.wrap_key(Mode::Kwp, &key, &mut wrapped).unwrap();
            let mut wanted = vec![0u8; len + 15];
            let wanted = theirs().wrap_with_padding(&key, &mut wanted).unwrap();
            assert_eq!(wanted, &wrapped[..]);
            let mut unwrapped = vec![0u8; wanted.len() - 8];
            assert_eq!(
                ours_kek
                    .unwrap_key(Mode::Kwp, wanted, &mut unwrapped)
                    .unwrap(),
                &key[..]
            );
        }
    }
}

#[test]
fn quic_header_protection() {
    use aws_lc_rs::aead::quic;

    for (ours, theirs) in [
        (&aead::quic::AES_128, &quic::AES_128),
        (&aead::quic::AES_256, &quic::AES_256),
    ] {
        for _ in 0..ROUNDS {
            let key = random(ours.key_len());
            let sample: [u8; 16] = random(16).try_into().unwrap();
            let mask = aead::quic::HeaderProtectionKey::new(ours, &key)
                .unwrap()
                .mask(&sample);
            let wanted = quic::HeaderProtectionKey::new(theirs, &key)
                .unwrap()
                .new_mask(&sample)
                .unwrap();
            assert_eq!(mask, wanted);
        }
    }
}
