//! Constant-time checks for the secret paths rind-aws-lc-rs adds over rind,
//! run under valgrind by `admin/ctgrind`.
//!
//! Secret inputs are marked undefined, so memcheck flags any branch or memory
//! index that depends on them. Outputs that are public by design are marked
//! defined before the test checks them. rind itself marks the private keys it
//! generates or parses.

use std::num::NonZeroU32;

use rind::__ctgrind::{MemState, RunningMode, mark_memory, running_on_valgrind};
use rind_aws_lc_rs::aead::{self, quic};
use rind_aws_lc_rs::encoding::{AsBigEndian, EcPrivateKeyBin};
use rind_aws_lc_rs::kem;
use rind_aws_lc_rs::signature::{self, KeyPair};
use rind_aws_lc_rs::{cipher, hkdf, hmac, iv, key_wrap, pbkdf2, tls_prf};

/// Marks `value` secret: memcheck flags any branch or index that depends on it.
fn secret<T: ?Sized>(value: &T) {
    mark(value, MemState::Undefined);
}

/// Marks `value` public, so the test may branch on it.
fn public<T: ?Sized>(value: &T) {
    mark(value, MemState::Defined);
}

fn mark<T: ?Sized>(value: &T, state: MemState) {
    if let RunningMode::Valgrind = running_on_valgrind() {
        mark_memory((value as *const T).cast(), size_of_val(value), state).unwrap();
    }
}

/// Loading the key primes SHA-256. The first SHA-384 decryption fills a
/// different slot and the second reuses it. rind marks the parsed key secret.
#[test]
fn rsa_oaep_cache() {
    use rind_aws_lc_rs::rsa;

    let pkcs8 = include_bytes!("../../../rind/src/high/rsa/rsa2048.pkcs8.der");
    let key = rsa::PrivateDecryptingKey::from_pkcs8(pkcs8).unwrap();
    let encrypting = rsa::OaepPublicEncryptingKey::new(key.public_key()).unwrap();
    let decrypting = rsa::OaepPrivateDecryptingKey::new(key).unwrap();
    let algorithm = &rsa::OAEP_SHA384_MGF1SHA384;
    let mut ciphertext = [0; 256];
    let ciphertext = encrypting
        .encrypt(algorithm, b"message", &mut ciphertext, None)
        .unwrap();
    for _ in 0..2 {
        let mut out = [0; 256];
        let plaintext = decrypting
            .decrypt(algorithm, ciphertext, &mut out, None)
            .unwrap();
        public(plaintext);
        assert_eq!(plaintext, b"message");
    }
}

#[test]
fn tls_prf() {
    for algorithm in [&tls_prf::P_SHA256, &tls_prf::P_SHA384, &tls_prf::P_SHA512] {
        // The premaster exceeds every HMAC block size, and the output spans multiple tags.
        let premaster = [0x42; 200];
        let derive = |premaster: &[u8]| {
            tls_prf::Secret::new(algorithm, premaster)
                .unwrap()
                .derive(b"extended master secret", &[7; 32], 48)
                .unwrap()
                .derive_with_seed_concatination(b"key expansion", &[1; 32], &[2; 32], 200)
                .unwrap()
        };
        let expected = derive(&premaster);
        secret(&premaster);
        let actual = derive(&premaster);
        public(actual.as_ref());
        assert_eq!(actual.as_ref(), expected.as_ref(), "{algorithm:?}");
    }
}

struct Len(usize);

impl hkdf::KeyType for Len {
    fn len(&self) -> usize {
        self.0
    }
}

/// HKDF, built here on rind's HMAC, and the keys it fills.
#[test]
fn hkdf() {
    for algorithm in [
        hkdf::HKDF_SHA1_FOR_LEGACY_USE_ONLY,
        hkdf::HKDF_SHA256,
        hkdf::HKDF_SHA384,
        hkdf::HKDF_SHA512,
    ] {
        let ikm = [0x0b; 22];
        let info: [&[u8]; 2] = [b"label", b"context"];
        let derive = |ikm: &[u8], out: &mut [u8]| {
            let prk = hkdf::Salt::new(algorithm, b"salt").extract(ikm);
            prk.expand(&info, Len(out.len()))
                .unwrap()
                .fill(out)
                .unwrap();
            hkdf::Prk::from(prk.expand(&info, algorithm).unwrap())
        };
        // Three blocks of the longest hash, and a partial one.
        let mut expected = [0u8; 200];
        derive(&ikm, &mut expected);

        secret(&ikm);
        let mut okm = [0u8; 200];
        let prk = derive(&ikm, &mut okm);
        public(&okm);
        assert_eq!(okm, expected, "{algorithm:?}");

        // Each key a secret `Okm` fills, used once, and its output declassified.
        let key = hmac::Key::from(prk.expand(&info, algorithm.hmac_algorithm()).unwrap());
        let tag = hmac::sign(&key, b"message");
        public(tag.as_ref());

        let key = aead::LessSafeKey::new(aead::UnboundKey::from(
            prk.expand(&info, &aead::AES_256_GCM).unwrap(),
        ));
        let nonce = aead::Nonce::assume_unique_for_key([0; 12]);
        let mut sealed = b"message".to_vec();
        key.seal_in_place_append_tag(nonce, aead::Aad::empty(), &mut sealed)
            .unwrap();
        public(&sealed[..]);

        let key = quic::HeaderProtectionKey::from(prk.expand(&info, &quic::AES_128).unwrap());
        let mask = key.new_mask(&[0; 16]).unwrap();
        public(&mask);

        let key = cipher::UnboundCipherKey::from(prk.expand(&info, &cipher::AES_128).unwrap());
        let key = cipher::EncryptingKey::ctr(key).unwrap();
        let mut in_out = *b"message";
        let context = cipher::EncryptionContext::Iv128(iv::FixedLength::from([0; 16]));
        key.less_safe_encrypt(&mut in_out, context).unwrap();
        public(&in_out);
    }
}

/// A decapsulation key loaded from secret bytes, and saved again.
#[test]
fn kem_key_bytes() {
    let key = kem::DecapsulationKey::generate(&kem::ML_KEM_768).unwrap();
    let saved = key.key_bytes().unwrap();
    public(saved.as_ref());
    let expected = saved.as_ref().to_vec();

    let input = expected.clone();
    secret(input.as_slice());
    let loaded = kem::DecapsulationKey::new(&kem::ML_KEM_768, &input).unwrap();
    let saved = loaded.key_bytes().unwrap();
    public(saved.as_ref());
    assert_eq!(saved.as_ref(), expected);
}

/// `open_within` moves the plaintext to the front of the buffer.
#[test]
fn open_within() {
    let key_bytes = [0x42; 16];
    let key = |key_bytes: &[u8]| {
        aead::LessSafeKey::new(aead::UnboundKey::new(&aead::AES_128_GCM, key_bytes).unwrap())
    };
    let nonce = || aead::Nonce::assume_unique_for_key([1; 12]);
    let mut sealed = b"prefix--message".to_vec();
    key(&key_bytes)
        .seal_in_place_append_tag(nonce(), aead::Aad::empty(), &mut sealed)
        .unwrap();

    secret(&key_bytes);
    let key = key(&key_bytes);
    let mut in_out = [&b"header"[..], &sealed].concat();
    let plaintext = key
        .open_within(nonce(), aead::Aad::empty(), &mut in_out, 6..)
        .unwrap();
    public(plaintext);
    assert_eq!(plaintext, b"prefix--message");
}

/// Scattered sealing, which joins the message and `extra_in` and copies both back.
#[test]
fn seal_scatter() {
    for algorithm in [
        &aead::AES_128_GCM,
        &aead::AES_192_GCM,
        &aead::AES_256_GCM,
        &aead::CHACHA20_POLY1305,
    ] {
        let key_bytes = &[0x24u8; 32][..algorithm.key_len()];
        let (message, extra) = ([0x42u8; 150], [0x17u8; 40]);
        let seal = |extra: &[u8]| {
            let mut sealed = message.to_vec();
            let mut tail = vec![0; extra.len() + algorithm.tag_len()];
            aead::LessSafeKey::new(aead::UnboundKey::new(algorithm, key_bytes).unwrap())
                .seal_in_place_scatter(
                    aead::Nonce::assume_unique_for_key([1; 12]),
                    aead::Aad::from(b"header"),
                    &mut sealed,
                    extra,
                    &mut tail,
                )
                .unwrap();
            sealed.extend(tail);
            public(&sealed[..]);
            sealed
        };
        for extra in [&extra[..1], &extra] {
            let expected = seal(extra);
            secret(key_bytes);
            secret(&message);
            secret(extra);
            let sealed = seal(extra);
            public(key_bytes);
            public(&message);
            public(extra);
            assert_eq!(sealed, expected, "{algorithm:?}");
        }
    }
}

/// A private scalar whose public key is another's: naming the refusal looks at
/// the scalar again.
#[test]
fn mismatched_ecdsa_pair() {
    for algorithm in [
        &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        &signature::ECDSA_P384_SHA384_ASN1_SIGNING,
        &signature::ECDSA_P521_SHA512_ASN1_SIGNING,
    ] {
        let generate = || signature::EcdsaKeyPair::generate(algorithm).unwrap();
        let (key, other) = (generate(), generate());
        let scalar: EcPrivateKeyBin<'_> = key.private_key().as_be_bytes().unwrap();
        let scalar = scalar.as_ref();
        let short = vec![1; scalar.len() - 1];
        let padded = [&[0, 0][..], scalar].concat();
        let oversized = [&[1, 0][..], scalar].concat();
        for (scalar, reason) in [
            (scalar, "InconsistentComponents"),
            (&short, "InconsistentComponents"),
            (&padded, "InconsistentComponents"),
            (&oversized, "InvalidEncoding"),
        ] {
            secret(scalar);
            let refused = signature::EcdsaKeyPair::from_private_key_and_public_key(
                algorithm,
                scalar,
                other.public_key().as_ref(),
            )
            .unwrap_err();
            assert_eq!(refused.description_(), reason);
        }
        // The matching key, whose padded scalar loads.
        secret(&padded[..]);
        let _loaded = signature::EcdsaKeyPair::from_private_key_and_public_key(
            algorithm,
            &padded,
            key.public_key().as_ref(),
        )
        .unwrap();
    }
}

/// A stored PBKDF2 value shorter than the hash, which rind-aws-lc-rs
/// compares itself.
#[test]
fn pbkdf2_short() {
    let iterations = NonZeroU32::new(2).unwrap();
    let password = *b"password";
    let mut stored = [0u8; 16];
    pbkdf2::derive(
        pbkdf2::PBKDF2_HMAC_SHA256,
        iterations,
        b"salt",
        &password,
        &mut stored,
    );

    secret(&password);
    secret(&stored);
    let result = pbkdf2::verify(
        pbkdf2::PBKDF2_HMAC_SHA256,
        iterations,
        b"salt",
        &password,
        &stored,
    );
    public(&result);
    assert_eq!(result, Ok(()));
}

/// AES-CTR and AES-CBC, with and without padding, whose keys
/// rind-aws-lc-rs holds and whose blocks it drives.
#[test]
fn cipher() {
    for (algorithm, key_bytes) in [
        (&cipher::AES_128, &[0x24u8; 32][..16]),
        (&cipher::AES_192, &[0x24u8; 32][..24]),
        (&cipher::AES_256, &[0x24u8; 32][..]),
    ] {
        let context = || cipher::EncryptionContext::Iv128(iv::FixedLength::from([9; 16]));
        let key = || cipher::UnboundCipherKey::new(algorithm, key_bytes).unwrap();
        let mut expected = [0x42u8; 48];
        cipher::EncryptingKey::cbc(key())
            .unwrap()
            .less_safe_encrypt(&mut expected, context())
            .unwrap();

        secret(key_bytes);
        let mut message = [0x42u8; 48];
        secret(&message);
        let decryption = cipher::EncryptingKey::cbc(key())
            .unwrap()
            .less_safe_encrypt(&mut message, context())
            .unwrap();
        public(&message);
        assert_eq!(message, expected);
        let plaintext = cipher::DecryptingKey::cbc(key())
            .unwrap()
            .decrypt(&mut message, decryption)
            .unwrap();
        public(plaintext);
        assert_eq!(plaintext, [0x42; 48]);

        let mut message = b"a message not a multiple of the block".to_vec();
        secret(&message[..]);
        let decryption = cipher::PaddedBlockEncryptingKey::cbc_pkcs7(key())
            .unwrap()
            .less_safe_encrypt(&mut message, context())
            .unwrap();
        public(&message[..]);
        let plaintext = cipher::PaddedBlockDecryptingKey::cbc_pkcs7(key())
            .unwrap()
            .decrypt(&mut message, decryption)
            .unwrap();
        public(plaintext);
        assert_eq!(plaintext, b"a message not a multiple of the block");

        let mut message = [0x42u8; 37];
        secret(&message);
        cipher::EncryptingKey::ctr(key())
            .unwrap()
            .less_safe_encrypt(&mut message, context())
            .unwrap();
        public(&message);
        public(key_bytes);
    }
}

/// Key wrap, with and without padding, whose output buffers rind-aws-lc-rs
/// slices to rind's lengths.
#[test]
fn key_wrap() {
    use key_wrap::{KeyWrap, KeyWrapPadded};

    let kek_bytes = [0x11u8; 32];
    let key = [0x22u8; 24];
    let kek = |kek_bytes: &[u8]| key_wrap::AesKek::new(&key_wrap::AES_256, kek_bytes).unwrap();
    let (mut plain, mut padded) = ([0u8; 48], [0u8; 48]);
    let plain = kek(&kek_bytes).wrap(&key, &mut plain).unwrap().to_vec();
    let padded = kek(&kek_bytes)
        .wrap_with_padding(&key, &mut padded)
        .unwrap()
        .to_vec();

    secret(&kek_bytes);
    secret(&key);
    let mut out = [0u8; 48];
    let wrapped = kek(&kek_bytes).wrap(&key, &mut out).unwrap();
    public(wrapped);
    assert_eq!(wrapped, plain);
    let mut out = [0u8; 48];
    let wrapped = kek(&kek_bytes).wrap_with_padding(&key, &mut out).unwrap();
    public(wrapped);
    assert_eq!(wrapped, padded);
    // Unwrapping still runs on the secret key-encryption key.
    public(&key);

    let mut out = [0u8; 48];
    let unwrapped = kek(&kek_bytes).unwrap(&plain, &mut out).unwrap();
    public(unwrapped);
    assert_eq!(unwrapped, key);
    let mut out = [0u8; 48];
    let unwrapped = kek(&kek_bytes)
        .unwrap_with_padding(&padded, &mut out)
        .unwrap();
    public(unwrapped);
    assert_eq!(unwrapped, key);
}

/// An ML-DSA expanded key, which rind-aws-lc-rs wraps in PKCS#8 for rind to
/// load, and the seed.
#[test]
fn ml_dsa() {
    use aws_lc_rs::encoding::{AsRawBytes, PqdsaPrivateKeyRaw};
    use rind_aws_lc_rs::signature::{self, KeyPair, ML_DSA_65_SIGNING, PqdsaKeyPair};

    let seed = [0x33u8; 32];
    let raw: PqdsaPrivateKeyRaw<'static> = aws_lc_rs::signature::PqdsaKeyPair::from_seed(
        &aws_lc_rs::signature::ML_DSA_65_SIGNING,
        &seed,
    )
    .unwrap()
    .private_key()
    .as_raw_bytes()
    .unwrap();
    let raw = raw.as_ref().to_vec();

    secret(&seed);
    // The expanded key's first 32 bytes are the public seed `rho`.
    secret(&raw[32..]);
    let mut corrupted = raw.clone();
    *corrupted.last_mut().unwrap() ^= 1;
    for (bytes, reason) in [(&raw, "Unspecified"), (&corrupted, "InvalidEncoding")] {
        let refused =
            PqdsaKeyPair::from_raw_private_key(&signature::ML_DSA_44_SIGNING, bytes).unwrap_err();
        assert_eq!(refused.description_(), reason);
    }
    let msg = b"message";
    for key in [
        PqdsaKeyPair::from_seed(&ML_DSA_65_SIGNING, &seed).unwrap(),
        PqdsaKeyPair::from_raw_private_key(&ML_DSA_65_SIGNING, &raw).unwrap(),
    ] {
        let public_key = key.public_key().as_ref().to_vec();
        public(public_key.as_slice());
        let mut sig = [0u8; 3309];
        key.sign(msg, &mut sig).unwrap();
        public(&sig);
        let verifying =
            signature::ParsedPublicKey::new(&signature::ML_DSA_65, &public_key).unwrap();
        verifying.verify_sig(msg, &sig).unwrap();
        key.sign_with_context(msg, b"context", &mut sig).unwrap();
        public(&sig);
        signature::PqdsaVerifier::new(&verifying)
            .unwrap()
            .verify_with_context(msg, b"context", &sig)
            .unwrap();
    }

    let key = PqdsaKeyPair::from_seed(&ML_DSA_65_SIGNING, &seed).unwrap();
    let exported = key.seed().unwrap();
    public(exported.as_ref());
    assert_eq!(exported.as_ref(), [0x33; 32]);
}

/// An ECDSA key pair loaded again from its own scalar, for another algorithm
/// on its curve.
#[test]
fn ecdsa_with_algorithm() {
    use rind_aws_lc_rs::signature::{
        ECDSA_P256_SHA256_ASN1_SIGNING, ECDSA_P256_SHA256_FIXED, ECDSA_P256_SHA256_FIXED_SIGNING,
        ECDSA_P521_SHA256_ASN1_SIGNING, ECDSA_P521_SHA512_FIXED, ECDSA_P521_SHA512_FIXED_SIGNING,
        EcdsaKeyPair, KeyPair, UnparsedPublicKey,
    };

    let rng = rind_aws_lc_rs::rand::SystemRandom::new();
    for (first, second, verifying) in [
        (
            &ECDSA_P256_SHA256_ASN1_SIGNING,
            &ECDSA_P256_SHA256_FIXED_SIGNING,
            &ECDSA_P256_SHA256_FIXED,
        ),
        (
            &ECDSA_P521_SHA256_ASN1_SIGNING,
            &ECDSA_P521_SHA512_FIXED_SIGNING,
            &ECDSA_P521_SHA512_FIXED,
        ),
    ] {
        let key = EcdsaKeyPair::generate(first).unwrap();
        let key = key.with_algorithm(second).unwrap();
        let signature = key.sign(&rng, b"message").unwrap();
        public(signature.as_ref());
        UnparsedPublicKey::new(verifying, key.public_key().as_ref())
            .verify(b"message", signature.as_ref())
            .unwrap();
    }
}

/// Naming a rejected PKCS#1 key must not branch on the private coefficient.
#[test]
fn refused_rsa_private_key() {
    let mut key = *include_bytes!("../data/aws-lc-rs/rsa_test_private_key_2048.der");
    let (_, qi) = key.split_last_chunk_mut::<128>().unwrap();
    *qi.last_mut().unwrap() ^= 1;
    secret(qi);
    let refused = signature::RsaKeyPair::from_der(&key).unwrap_err();
    assert_eq!(refused.description_(), "UnexpectedError");
}

/// `seal_out_of_place_append` seals the plaintext in the output.
#[cfg(feature = "alloc")]
#[test]
fn seal_append() {
    let plaintext = [0x42; 40];
    let key_bytes = [0x24; 16];
    let nonce = || aead::Nonce::assume_unique_for_key([1; 12]);
    let seal = || {
        let mut out = b"header".to_vec();
        aead::TlsRecordSealingKey::new(&aead::AES_128_GCM, aead::TlsProtocolId::TLS13, &key_bytes)
            .unwrap()
            .seal_out_of_place_append(nonce(), aead::Aad::empty(), &plaintext, &[23], &mut out)
            .unwrap();
        aead::LessSafeKey::new(aead::UnboundKey::new(&aead::AES_128_GCM, &key_bytes).unwrap())
            .seal_out_of_place_append(nonce(), aead::Aad::empty(), &plaintext, &[23], &mut out)
            .unwrap();
        out
    };
    let expected = seal();
    secret(&plaintext);
    secret(&key_bytes);
    let sealed = seal();
    public(&sealed[..]);
    assert_eq!(sealed, expected);
}
