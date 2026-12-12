//! Constant-time checks for the secret paths rind-aws-lc-rs adds over rind,
//! run under valgrind by `admin/ctgrind`.
//!
//! Secret inputs are marked undefined, so memcheck flags any branch or memory
//! index that depends on them. Outputs that are public by design are marked
//! defined before the test checks them. rind itself marks the private keys it
//! generates or parses.

use std::num::NonZeroU32;

use crabgrind::memcheck::{self, MemState};
use crabgrind::valgrind::{self, RunningMode};
use rind_aws_lc_rs::aead::{self, quic};
#[cfg(not(feature = "fips"))]
use rind_aws_lc_rs::kem;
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
    if let RunningMode::Valgrind = valgrind::running_mode() {
        memcheck::mark_memory((value as *const T).cast(), size_of_val(value), state).unwrap();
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

/// The TLS 1.2 PRF, built here on rind's HMAC, from a secret pre-master
/// secret to a master secret and then a key block of several blocks and a
/// partial one, as TLS 1.2 chains it. The seed is marked secret too, though
/// TLS sends its randoms in the clear, so only the output length is public.
#[test]
fn tls_prf() {
    for algorithm in [&tls_prf::P_SHA256, &tls_prf::P_SHA384, &tls_prf::P_SHA512] {
        let pre_master = [0x0b; 48];
        let seed = [0x5a; 64];
        let derive = |pre_master: &[u8], seed: &[u8]| {
            let master = tls_prf::Secret::new(algorithm, pre_master)
                .unwrap()
                .derive_with_seed_concatination(b"master secret", seed, b"server random", 48)
                .unwrap();
            let master = tls_prf::Secret::new(algorithm, master.as_ref()).unwrap();
            let block: [u8; 200] = master
                .derive(b"key expansion", seed, 200)
                .unwrap()
                .try_into()
                .unwrap();
            block
        };
        let expected = derive(&pre_master, &seed);

        secret(&pre_master);
        secret(&seed);
        let block = derive(&pre_master, &seed);
        public(&block);
        assert_eq!(block, expected, "{algorithm:?}");
    }
}

/// A decapsulation key loaded from secret bytes, and saved again.
// With `fips` the module saves and loads no decapsulation key.
#[cfg(not(feature = "fips"))]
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
        signature::UnparsedPublicKey::new(&signature::ML_DSA_65, &public_key)
            .verify(msg, &sig)
            .unwrap();
    }
}

/// `PqdsaKeyPair::from_pkcs8` parses an Ed25519 key before refusing it.
/// The seed is marked secret. The OID is public.
#[cfg(not(any(miri, target_family = "wasm")))]
#[test]
fn ml_dsa_other_private_key() {
    use rind_aws_lc_rs::signature;

    let seed = [3u8; 32];
    let doc = aws_lc_rs::signature::Ed25519KeyPair::from_seed_unchecked(&seed)
        .unwrap()
        .to_pkcs8v1()
        .unwrap();
    let pkcs8 = doc.as_ref();
    let at = pkcs8
        .windows(seed.len())
        .position(|window| window == seed)
        .unwrap();
    secret(&pkcs8[at..at + seed.len()]);
    let err =
        signature::PqdsaKeyPair::from_pkcs8(&signature::ML_DSA_44_SIGNING, pkcs8).unwrap_err();
    public(err.description_().as_bytes());
    assert_eq!(err.description_(), "WrongAlgorithm");
    public(&pkcs8[..at]);
    public(&pkcs8[at + seed.len()..]);
}

/// `PqdsaKeyPair::from_raw_private_key` loads an ML-DSA-65 expanded key,
/// and one with a flipped byte, as ML-DSA-44 before refusing it. The secret
/// bytes are marked. The first 32 bytes are the public seed `rho`.
#[cfg(not(any(miri, target_family = "wasm")))]
#[test]
fn ml_dsa_other_set() {
    use aws_lc_rs::encoding::{AsRawBytes, PqdsaPrivateKeyRaw};
    use rind_aws_lc_rs::signature::{ML_DSA_44_SIGNING, PqdsaKeyPair};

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
    let mut corrupt = raw.clone();
    corrupt[100] ^= 0x01;

    // The expanded key's first 32 bytes are the public seed `rho`.
    secret(&raw[32..]);
    secret(&corrupt[32..]);

    let err = PqdsaKeyPair::from_raw_private_key(&ML_DSA_44_SIGNING, &raw).unwrap_err();
    public(err.description_().as_bytes());
    assert_eq!(err.description_(), "Unspecified");

    let err = PqdsaKeyPair::from_raw_private_key(&ML_DSA_44_SIGNING, &corrupt).unwrap_err();
    public(err.description_().as_bytes());
    assert_eq!(err.description_(), "InvalidEncoding");
}

/// `PqdsaKeyPair::from_pkcs8` loads an ML-DSA-65 key in full as ML-DSA-65
/// before refusing it as ML-DSA-44: its seed, its expanded key, one with a
/// flipped byte, and both together. The seed and the expanded key past its
/// public seed `rho` are marked secret; the framing is public.
#[cfg(not(any(miri, target_family = "wasm")))]
#[test]
fn ml_dsa_other_set_pkcs8() {
    use aws_lc_rs::encoding::{AsRawBytes, PqdsaPrivateKeyRaw};
    use rind_aws_lc_rs::signature::{ML_DSA_44_SIGNING, PqdsaKeyPair};

    let seed = [0x44u8; 32];
    let raw: PqdsaPrivateKeyRaw<'static> = aws_lc_rs::signature::PqdsaKeyPair::from_seed(
        &aws_lc_rs::signature::ML_DSA_65_SIGNING,
        &seed,
    )
    .unwrap()
    .private_key()
    .as_raw_bytes()
    .unwrap();
    let raw = raw.as_ref().to_vec();
    let mut flipped = raw.clone();
    flipped[100] ^= 0x01;

    let der = |tag: u8, body: &[u8]| {
        let mut out = vec![tag];
        match body.len() {
            0..0x80 => out.push(body.len() as u8),
            0x80..0x100 => out.extend([0x81, body.len() as u8]),
            n => out.extend([0x82, (n >> 8) as u8, n as u8]),
        }
        out.extend_from_slice(body);
        out
    };
    // id-ml-dsa-65, 2.16.840.1.101.3.4.3.18
    let algorithm = der(
        0x30,
        &der(
            0x06,
            &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x12],
        ),
    );
    let pkcs8 = |private_key: &[u8]| {
        der(
            0x30,
            &[&[0x02, 0x01, 0x00][..], &algorithm, &der(0x04, private_key)].concat(),
        )
    };
    let both = |expanded: &[u8]| der(0x30, &[der(0x04, &seed), der(0x04, expanded)].concat());

    for (doc, expected) in [
        (pkcs8(&der(0x80, &seed)), "Unspecified"),
        (pkcs8(&der(0x04, &raw)), "Unspecified"),
        (pkcs8(&der(0x04, &flipped)), "InvalidEncoding"),
        (pkcs8(&both(&raw)), "Unspecified"),
        (pkcs8(&both(&flipped)), "InvalidEncoding"),
    ] {
        // Every needle is found before any is marked, so the search reads
        // only defined bytes.
        let found: Vec<_> = [&seed[..], &raw[32..], &flipped[32..]]
            .into_iter()
            .filter_map(|needle| {
                let at = doc.windows(needle.len()).position(|w| w == needle)?;
                Some(at..at + needle.len())
            })
            .collect();
        for range in found {
            secret(&doc[range]);
        }
        let err = PqdsaKeyPair::from_pkcs8(&ML_DSA_44_SIGNING, &doc).unwrap_err();
        public(err.description_().as_bytes());
        assert_eq!(err.description_(), expected);
    }
}

/// The other secret paths `PqdsaKeyPair::from_pkcs8` takes: an ML-DSA key
/// of the caller's set that the adapter rebuilds without the tail aws-lc
/// ignores, a P-256 key whose short scalar the adapter left-pads, and RSA
/// keys of 2048 bits, which rind checks, and of 2047 bits, refused from the
/// public modulus length. The secret bytes are marked; the framing is public.
#[cfg(not(any(miri, target_family = "wasm")))]
#[test]
fn pkcs8_secret_paths() {
    use rind_aws_lc_rs::signature::{ML_DSA_44_SIGNING, ML_DSA_65_SIGNING, PqdsaKeyPair};

    let der = |tag: u8, body: &[u8]| {
        let mut out = vec![tag];
        match body.len() {
            0..0x80 => out.push(body.len() as u8),
            0x80..0x100 => out.extend([0x81, body.len() as u8]),
            n => out.extend([0x82, (n >> 8) as u8, n as u8]),
        }
        out.extend_from_slice(body);
        out
    };
    let pkcs8 = |algorithm: &[u8], private_key: &[u8]| {
        der(
            0x30,
            &[&[0x02, 0x01, 0x00][..], algorithm, &der(0x04, private_key)].concat(),
        )
    };

    // ML-DSA-65's seed with a byte after it, loaded as its own set.
    let seed = [0x55u8; 32];
    let mldsa65 = der(
        0x30,
        &der(
            0x06,
            &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x12],
        ),
    );
    let doc = pkcs8(&mldsa65, &[der(0x80, &seed), vec![0x00]].concat());
    let at = doc.windows(32).position(|w| w == seed).unwrap();
    secret(&doc[at..at + 32]);
    let key = PqdsaKeyPair::from_pkcs8(&ML_DSA_65_SIGNING, &doc);
    public(&key.is_ok());
    assert!(key.is_ok());

    // P-256 with a 31-byte scalar and no public key (RFC 5915).
    let scalar = [0x01u8; 31];
    let ec = der(
        0x30,
        &[
            der(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]),
            der(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]),
        ]
        .concat(),
    );
    let sec1 = der(0x30, &[der(0x02, &[1]), der(0x04, &scalar)].concat());
    let p256 = pkcs8(&ec, &sec1);
    let rsa2048 = include_bytes!("../../../rind/src/high/rsa/rsa2048.pkcs8.der").to_vec();
    let rsa2047 = include_bytes!("../../../rind/src/high/rsa/rsa2047.pkcs8.der").to_vec();
    for (doc, at, len) in [
        (
            p256.clone(),
            p256.windows(31).position(|w| w == scalar).unwrap(),
            31,
        ),
        // The last bytes are the CRT coefficient, which only the private key holds.
        (rsa2048.clone(), rsa2048.len() - 32, 32),
        (rsa2047.clone(), rsa2047.len() - 32, 32),
    ] {
        secret(&doc[at..at + len]);
        let err = PqdsaKeyPair::from_pkcs8(&ML_DSA_44_SIGNING, &doc).unwrap_err();
        public(err.description_().as_bytes());
        assert_eq!(err.description_(), "WrongAlgorithm");
    }
}

/// `PqdsaKeyPair::from_pkcs8` bounds the scalar of an EC key on a curve rind
/// cannot back, and a DSA key's `x`, before refusing either: in range as
/// `WrongAlgorithm`, out of range or, for `x`, not minimally encoded as
/// `InvalidEncoding`. The secret bytes are marked; the framing is public.
#[cfg(not(any(miri, target_family = "wasm")))]
#[test]
fn unbacked_private_keys() {
    use rind_aws_lc_rs::signature::{ML_DSA_44_SIGNING, PqdsaKeyPair};

    let der = |tag: u8, body: &[u8]| {
        let mut out = vec![tag];
        match body.len() {
            0..0x80 => out.push(body.len() as u8),
            0x80..0x100 => out.extend([0x81, body.len() as u8]),
            n => out.extend([0x82, (n >> 8) as u8, n as u8]),
        }
        out.extend_from_slice(body);
        out
    };
    let pkcs8 = |oid: &[u8], parameters: &[u8], private_key: &[u8]| {
        let algorithm = der(0x30, &[der(0x06, oid), parameters.to_vec()].concat());
        der(
            0x30,
            &[&[0x02, 0x01, 0x00][..], &algorithm, &der(0x04, private_key)].concat(),
        )
    };
    // secp256k1, and its order.
    let k1 = der(0x06, &[0x2b, 0x81, 0x04, 0x00, 0x0a]);
    let order = [
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xfe, 0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36,
        0x41, 0x41,
    ];
    let mut below = order;
    below[31] -= 1;
    let ec = |scalar: &[u8]| {
        let sec1 = der(0x30, &[der(0x02, &[1]), der(0x04, scalar)].concat());
        let doc = pkcs8(&[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01], &k1, &sec1);
        let at = doc.len() - scalar.len();
        (doc, at)
    };
    // DSA with a 1024-bit p, a 160-bit q, and g = 2, which aws-lc bounds
    // without checking primality.
    let p = [&[0x00, 0x80][..], &[0; 126], &[0x01]].concat();
    let q = [&[0x00, 0x80][..], &[0; 18], &[0x01]].concat();
    let params = der(
        0x30,
        &[der(0x02, &p), der(0x02, &q), der(0x02, &[2])].concat(),
    );
    let dsa = |x: &[u8]| {
        let doc = pkcs8(
            &[0x2a, 0x86, 0x48, 0xce, 0x38, 0x04, 0x01],
            &params,
            &der(0x02, x),
        );
        let at = doc.len() - x.len();
        (doc, at)
    };
    for ((doc, at), expected) in [
        (ec(&below), "WrongAlgorithm"),
        (ec(&order), "InvalidEncoding"),
        (ec(&[0; 32]), "InvalidEncoding"),
        (dsa(&[0x5a; 19]), "WrongAlgorithm"),
        (dsa(&q), "InvalidEncoding"),
        (dsa(&[0x00, 0x01]), "InvalidEncoding"),
        (dsa(&[0x00]), "InvalidEncoding"),
    ] {
        secret(&doc[at..]);
        let err = PqdsaKeyPair::from_pkcs8(&ML_DSA_44_SIGNING, &doc).unwrap_err();
        public(err.description_().as_bytes());
        assert_eq!(err.description_(), expected);
    }
}

/// `PqdsaKeyPair::from_pkcs8` checks that an RSA key below 2048 bits is
/// consistent before refusing it: `WrongAlgorithm` when it is,
/// `InvalidEncoding` when not. The six RSA private INTEGERs are marked
/// secret; framing, n, and e are public.
#[cfg(not(any(miri, target_family = "wasm")))]
#[test]
fn unbacked_key_consistency() {
    use rind_aws_lc_rs::signature::{ML_DSA_44_SIGNING, PqdsaKeyPair};

    let refuse = |doc: &[u8], secrets: &[core::ops::Range<usize>], expected: &str| {
        for range in secrets {
            secret(&doc[range.clone()]);
        }
        let err = PqdsaKeyPair::from_pkcs8(&ML_DSA_44_SIGNING, doc).unwrap_err();
        public(err.description_().as_bytes());
        assert_eq!(err.description_(), expected);
    };

    // RSA-1024 from Wycheproof, then with its CRT coefficient corrupted.
    let rsa = hex::decode("30820277020100300d06092a864886f70d0101010500048202613082025d02010002818100d8917628e8923e137bea7c3e38e8b3c9f450c7a367d600e1a8c11342f058ffe805489d4d92f8588d014f18e5c27cea30fa644e71d46696447c44503bb9dc52e51422a571a85bf4a905da23f9ea59ce30b5f2eec76dab1c16944ea8b48483028202d18480d7e0e3ce78d078a6b783c33431dac86e34faf55cb3b6e0211ff2424b02030100010281807957874d04826c259e989364899e589e1f35e3a5bad83d4632b77b83560787db089ad7085000b61ccb4ef63445f4978339c859eb8d86ad4b5215349f4254205d117f98e11bb3557e3c6c2f5b2858992e43c5e07c9434f40c3852bbbd3587eb6bb3cea25cbc90a71de1ce189b83ff90daa4e3155fcc623cc5eec74a942f1c8901024100fde3a3ce09c42388577b89b51f698f0bacb8901009b5e2dabc0ffd87603827b341fc7c9a6de912f4590eebb35efc4b8639fb8b1a7a68bdb8a6e10987783a8f79024100da5e63e8305a91c2137849ae4328e6dcff7e9b617777c991340e1e11ea5d244aafeaa0c0624a1c9a41ce4e4e47b84a8b202802135aa06e7704276ce2a698dae3024100b53d8bf1c986fad6999cd6f1353b65a22fea90ece201b5aff0107a2be9c42c930ac7f32b4acad77d17164fabfc629e87735cde3048b1fcbd94639129e3e9ea0102402246b4a9ea851ce1f8ca65ce5bae5ce68d9822ed9ea207daa9f0195a388e5c36f8fbfc359678099b50ff001d9b765b05118c161f5197631f7d606edff8c47f7f024100d84310b6d51b56e7e5f32aa5f09ef77ef2aa0d13a592228c418a9794276beea194345cdf5c1003ab48a83a1dd3c99ef87e6bd8b47dd3d5e423b348ac0da5ac7b").unwrap();
    // The six private INTEGERs' contents, after the version, n, and e.
    let mut secrets = Vec::new();
    let mut at = 30; // past the PKCS#8 header and the RSAPrivateKey's.
    for field in 0..9 {
        assert_eq!(rsa[at], 0x02);
        let (len, header) = match rsa[at + 1] {
            0x81 => (usize::from(rsa[at + 2]), 3),
            0x82 => (usize::from(rsa[at + 2]) << 8 | usize::from(rsa[at + 3]), 4),
            len => (usize::from(len), 2),
        };
        if field >= 3 {
            secrets.push(at + header..at + header + len);
        }
        at += header + len;
    }
    assert_eq!(at, rsa.len());
    refuse(&rsa, &secrets, "WrongAlgorithm");
    let mut bad = rsa.clone();
    *bad.last_mut().unwrap() ^= 1;
    refuse(&bad, &secrets, "InvalidEncoding");
}
