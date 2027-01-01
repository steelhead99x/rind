//! Verification that heap scratch derived from a private key is wiped before
//! it is freed.
//!
//! `tests/zeroing.rs` checks the bytes of each key value; this checks the
//! blocks an operation frees while it holds one. Messages, public values,
//! and encodings of public keys may be freed as they are, so a block is
//! judged by what it depends on rather than its content: each operation
//! runs under two keys with the same public inputs, and a freed block whose
//! bytes differ between the runs varies with the key, so is derived from it.
//! Key generation has no input but randomness, so everything it frees must
//! be zero.
//!
//! The allocator covers the whole binary, so this is a test binary of its
//! own. RSA key generation is slow, so it runs only under `SLOW_TESTS`.

use std::hint::black_box;

use rind_test_support::freed::{self, freed};

#[global_allocator]
static ALLOCATOR: freed::Record = freed::Record;

/// How the blocks freed under two keys differ.
#[derive(Debug)]
enum Difference {
    /// A different number or size of blocks: the key steered the allocations.
    Layout,
    /// Block `i` holds different bytes under each key.
    Bytes(usize),
}

/// How `left` and `right` differ, if they do.
fn difference(left: &[Vec<u8>], right: &[Vec<u8>]) -> Option<Difference> {
    let layout = |blocks: &[Vec<u8>]| blocks.iter().map(Vec::len).collect::<Vec<_>>();
    if layout(left) != layout(right) {
        return Some(Difference::Layout);
    }
    left.iter()
        .zip(right)
        .position(|(a, b)| a != b)
        .map(Difference::Bytes)
}

/// How the blocks freed under each of `keys` vary with the key, if they do.
fn independent<K, R>(keys: [K; 2], op: impl Fn(&K) -> R) -> Option<Difference> {
    // One unrecorded run keeps one-time setup, such as CPU detection, out of
    // the record.
    op(&keys[0]);
    let [left, right] = keys.map(|key| freed(|| op(&key)).1);
    difference(&left, &right)
}

/// Fails if `op` frees a block under one of `keys` whose bytes differ from
/// those of the block it frees at the same point under the other.
fn assert_independent<K, R>(what: &str, keys: [K; 2], op: impl Fn(&K) -> R) {
    match independent(keys, op) {
        None => {}
        Some(Difference::Layout) => panic!("{what}: the blocks freed depend on the key"),
        Some(Difference::Bytes(i)) => panic!("{what}: freed block {i} holds bytes of the key"),
    }
}

/// Index of the first block `op` frees that is not all zero, after one
/// unrecorded run. What `op` returns is not recorded.
fn first_nonzero<R>(op: impl Fn() -> R) -> Option<usize> {
    op();
    freed(op)
        .1
        .iter()
        .position(|block| block.iter().any(|&byte| byte != 0))
}

/// Fails if `op` frees a block that is not all zero.
fn assert_zeroed<R>(what: &str, op: impl Fn() -> R) {
    if let Some(i) = first_nonzero(op) {
        panic!("{what}: freed block {i} holds bytes of the key");
    }
}

/// The check sees key-derived bytes left on the heap, so a clean result
/// means something. These canaries call `independent` and
/// `first_nonzero`, the comparisons the real checks use, and report the
/// result instead of panicking:
/// wasm32-wasip2 aborts on panic, and a `should_panic` test cannot run there.
/// Native targets also have `should_panic` canaries that go through the
/// `assert_*` wrappers, so a no-op arm there cannot pass unnoticed.
#[test]
fn detects_a_leak() {
    let leaked = independent([[1u8; 32], [2u8; 32]], |key| {
        drop(black_box(key.map(|b| b ^ 0x5a).to_vec()))
    });
    // A layout difference would pass a weaker check without finding the
    // planted bytes, so only a byte difference counts.
    assert!(
        matches!(leaked, Some(Difference::Bytes(_))),
        "planted key bytes were not found in a freed block: {leaked:?}",
    );
}

#[test]
fn detects_a_leak_in_key_generation() {
    // Without black_box, the optimizer can drop the unused allocation, and
    // the check then has nothing to find.
    assert!(
        first_nonzero(|| drop(black_box(vec![1u8; 32]))).is_some(),
        "planted key bytes were not visible in a freed block",
    );
}

/// Native-only: a planted leak must fail through `assert_independent`, not
/// only through `independent`. wasm32-wasip2 aborts on panic, so this stays
/// off that target.
#[cfg(not(target_family = "wasm"))]
#[test]
#[should_panic(expected = "holds bytes of the key")]
fn detects_a_leak_through_assert_independent() {
    assert_independent("planted leak", [[1u8; 32], [2u8; 32]], |key| {
        drop(black_box(key.map(|b| b ^ 0x5a).to_vec()))
    });
}

/// Native-only: a planted leak must fail through `assert_zeroed`.
#[cfg(not(target_family = "wasm"))]
#[test]
#[should_panic(expected = "holds bytes of the key")]
fn detects_a_leak_in_key_generation_through_assert_zeroed() {
    assert_zeroed("planted leak", || drop(black_box(vec![1u8; 32])));
}

/// Two distinct PKCS#8 RSA keys of each size.
fn rsa_keys() -> impl Iterator<Item = [Vec<u8>; 2]> {
    use rind::rsa::KeyPair as RsaKeyPair;
    [
        (
            &include_bytes!("../../rind/src/high/rsa/rsa2048.pkcs8.der")[..],
            &include_bytes!("../../rind/src/high/rsa/rsa2048-other.der")[..],
        ),
        (
            include_bytes!("../../rind/src/high/rsa/rsa3072.pkcs8.der"),
            include_bytes!("../../rind/src/high/rsa/rsa3072-other.der"),
        ),
        (
            include_bytes!("../../rind/src/high/rsa/rsa4096.pkcs8.der"),
            include_bytes!("../../rind/src/high/rsa/rsa4096-other.der"),
        ),
        (
            include_bytes!("../../rind/src/high/rsa/rsa6144.pkcs8.der"),
            include_bytes!("../../rind/src/high/rsa/rsa6144-other.der"),
        ),
        (
            include_bytes!("../../rind/src/high/rsa/rsa8192.pkcs8.der"),
            include_bytes!("../../rind/src/high/rsa/rsa8192-other.der"),
        ),
    ]
    .into_iter()
    .map(|(pkcs8, pkcs1)| {
        let pkcs1 = RsaKeyPair::from_pkcs1(pkcs1).unwrap();
        assert_ne!(
            RsaKeyPair::from_pkcs8(pkcs8)
                .unwrap()
                .public_key()
                .to_spki()
                .as_ref(),
            pkcs1.public_key().to_spki().as_ref(),
        );
        [pkcs8.to_vec(), pkcs1.to_pkcs8().as_ref().to_vec()]
    })
}

#[test]
fn rsa() {
    use rind::rsa::{KeyPair as RsaKeyPair, sign};
    for pkcs8 in rsa_keys() {
        assert_independent("RSA load", pkcs8.clone(), |der| {
            RsaKeyPair::from_pkcs8(der).unwrap()
        });
        // A wrong CRT coefficient, the encoding's last bytes, parses but
        // fails the key's check, after the private values are loaded.
        let corrupt = pkcs8.clone().map(|mut der| {
            *der.last_mut().unwrap() ^= 1;
            der
        });
        assert_independent("RSA refused load", corrupt, |der| {
            RsaKeyPair::from_pkcs8(der).unwrap_err()
        });
        let keys = pkcs8.map(|der| RsaKeyPair::from_pkcs8(&der).unwrap());
        assert_independent("RSA export", keys.each_ref(), |key| key.to_pkcs8());
        for algorithm in [&sign::PKCS1_SHA256, &sign::PSS_SHA256] {
            assert_independent("RSA signing", keys.each_ref(), |key| {
                key.sign(algorithm, b"message").unwrap()
            });
        }
    }
}

#[test]
fn rsa_oaep() {
    use rind::rsa::{DecryptingKey, OAEP_SHA256};
    for pkcs8 in rsa_keys() {
        let keys = pkcs8.map(|der| {
            let key = DecryptingKey::from_pkcs8(&OAEP_SHA256, &der).unwrap();
            let ciphertext = key
                .public_key()
                .encrypt(b"message", rind::rsa::OaepLabel::EMPTY)
                .unwrap();
            (key, ciphertext)
        });
        assert_independent("RSA decryption", keys.each_ref(), |(key, ciphertext)| {
            key.decrypt(ciphertext.as_ref(), rind::rsa::OaepLabel::EMPTY)
                .unwrap()
        });
        // The first key's ciphertext, cleared in its top byte to fall below
        // both moduli and changed in its last so it is never the ciphertext
        // itself, which a top byte already zero would leave, fails the
        // padding check under each key.
        let mut forged = keys[0].1.as_ref().to_vec();
        forged[0] = 0;
        *forged.last_mut().unwrap() ^= 1;
        assert_independent("RSA refused decryption", keys, |(key, _)| {
            key.decrypt(&forged, rind::rsa::OaepLabel::EMPTY)
                .unwrap_err()
        });
    }
}

#[test]
fn rsa_generate() {
    use rind::rsa::KeyPair as RsaKeyPair;
    use rind::rsa::KeySize;
    if std::env::var_os("SLOW_TESTS").is_none() {
        return;
    }
    // Under wasmtime, where `just wasm` sets SLOW_TESTS, larger sizes take
    // far longer, so wasm generates RSA-2048 keys only. Key generation
    // allocates the same way at every size.
    let sizes: &[KeySize] = if cfg!(target_family = "wasm") {
        &[KeySize::Rsa2048]
    } else {
        &[KeySize::Rsa2048, KeySize::Rsa3072, KeySize::Rsa4096]
    };
    for &size in sizes {
        assert_zeroed("RSA key generation", || RsaKeyPair::generate(size).unwrap());
    }
}

#[test]
fn ecdsa() {
    use rind::ecdsa::{KeyPair as EcdsaKeyPair, sign};
    for algorithm in [
        &sign::P256_SHA256_ASN1,
        &sign::P384_SHA384_ASN1,
        &sign::P521_SHA512_ASN1,
    ] {
        assert_zeroed("ECDSA key generation", || {
            EcdsaKeyPair::generate(algorithm).unwrap()
        });
        let pkcs8 = [(); 2].map(|()| {
            let key = EcdsaKeyPair::generate(algorithm).unwrap();
            key.to_pkcs8().as_ref().to_vec()
        });
        assert_independent("ECDSA load", pkcs8.clone(), |der| {
            EcdsaKeyPair::from_pkcs8(algorithm, der).unwrap()
        });
        let keys = pkcs8.map(|der| EcdsaKeyPair::from_pkcs8(algorithm, &der).unwrap());
        assert_independent("ECDSA export", keys.each_ref(), |key| key.to_pkcs8());
        assert_independent("ECDSA signing", keys.each_ref(), |key| {
            key.sign(b"message").unwrap()
        });
    }
}

#[test]
fn ed25519() {
    use rind::ed25519::KeyPair as Ed25519KeyPair;
    assert_zeroed("Ed25519 key generation", || {
        Ed25519KeyPair::generate().unwrap()
    });
    let pkcs8 = [(); 2].map(|()| {
        let key = Ed25519KeyPair::generate().unwrap();
        key.to_pkcs8().as_ref().to_vec()
    });
    assert_independent("Ed25519 load", pkcs8.clone(), |der| {
        Ed25519KeyPair::from_pkcs8(der).unwrap()
    });
    let keys = pkcs8.map(|der| Ed25519KeyPair::from_pkcs8(&der).unwrap());
    assert_independent("Ed25519 export", keys.each_ref(), |key| key.to_pkcs8());
    assert_independent("Ed25519 signing", keys.each_ref(), |key| {
        key.sign(b"message")
    });
}

#[test]
fn ml_dsa() {
    use rind::ml_dsa::{MlDsa44, MlDsa65, MlDsa87};
    ml_dsa_set::<MlDsa44>();
    ml_dsa_set::<MlDsa65>();
    ml_dsa_set::<MlDsa87>();
}

/// The expanded-form load. rind writes that form only for a key loaded from
/// it, so the fixtures are aws-lc-rs's expansion of seeds `[1u8; 32]` and
/// `[2u8; 32]`. Miri skips the file I/O and the large encodings.
#[test]
#[cfg(not(miri))]
fn ml_dsa_expanded() {
    use rind::ml_dsa::{MlDsa44, MlDsa65, MlDsa87};
    ml_dsa_expanded_set::<MlDsa44>("44");
    ml_dsa_expanded_set::<MlDsa65>("65");
    ml_dsa_expanded_set::<MlDsa87>("87");
}

fn ml_dsa_set<P: rind::ml_dsa::ParameterSet>() {
    use rind::ml_dsa::KeyPair as MlDsaKeyPair;
    assert_zeroed("ML-DSA key generation", || {
        MlDsaKeyPair::<P>::generate().unwrap()
    });
    let seeds = [[1u8; 32], [2u8; 32]];
    assert_independent("ML-DSA seed load", seeds, |seed| {
        MlDsaKeyPair::<P>::from_seed(seed)
    });
    // A key pair's expansion is as good as its key, so its drop wipes it.
    assert_independent("ML-DSA key pair drop", seeds, |seed| {
        drop(MlDsaKeyPair::<P>::from_seed(seed))
    });
    let keys = seeds.map(|seed| MlDsaKeyPair::<P>::from_seed(&seed));
    assert_independent("ML-DSA export", keys.each_ref(), |key| key.to_pkcs8());
    // Signing is hedged, so even under one key its randomness varies: every
    // block it frees must be wiped.
    for key in &keys {
        assert_zeroed("ML-DSA signing", || {
            key.sign(rind::ml_dsa::Context::EMPTY, b"message").unwrap()
        });
        assert_zeroed("ML-DSA signing in pieces", || {
            let mut signer = key.signer(rind::ml_dsa::Context::EMPTY);
            signer.update(b"message");
            signer.sign().unwrap()
        });

        // A fresh verifier streams the matrix. A second use can cache it,
        // so measure only the first verification on this key.
        let signature = key.sign(rind::ml_dsa::Context::EMPTY, b"message").unwrap();
        let public = rind::ml_dsa::PublicKey::<P>::new(key.public_key().as_ref()).unwrap();
        let (result, blocks) =
            freed(|| public.verify(rind::ml_dsa::Context::EMPTY, b"message", signature.as_ref()));
        result.unwrap();
        assert!(blocks.is_empty(), "uncached ML-DSA freed heap scratch");
    }
}

/// The PKCS#8 path of one recorded expanded-form fixture.
#[cfg(not(miri))]
fn ml_dsa_fixture_path(set: &str, seed: u8) -> String {
    format!(
        "{}/tests/heap_scratch/ml-dsa-{set}-{seed}.pkcs8",
        env!("CARGO_MANIFEST_DIR")
    )
}

/// The expanded form, whose load checks the key. `set` is "44", "65", or "87".
#[cfg(not(miri))]
fn ml_dsa_expanded_set<P: rind::ml_dsa::ParameterSet>(set: &str) {
    use rind::ml_dsa::KeyPair as MlDsaKeyPair;
    let expanded = [1, 2].map(|seed| {
        let path = ml_dsa_fixture_path(set, seed);
        std::fs::read(&path).unwrap_or_else(|err| panic!("cannot read {path}: {err}"))
    });
    // Dropped inside the check: the expansion is freed then, and `freed`
    // stops recording before it drops the closure's result.
    assert_independent("ML-DSA expanded load", expanded, |der| {
        drop(MlDsaKeyPair::<P>::from_pkcs8(der).unwrap())
    });
}

/// PBKDF2's verification takes no heap, whatever the length of the key it is
/// given, so a long one cannot exhaust it: at most 256 bytes
/// pyca/verified-garbage's routine derives at once, where it runs, and a
/// longer key is checked block by block.
#[test]
fn pbkdf2() {
    use rind::pbkdf2::{
        PBKDF2_HMAC_SHA256, PBKDF2_HMAC_SHA384, PBKDF2_HMAC_SHA512, Secret,
        legacy::PBKDF2_HMAC_SHA1,
    };
    let iterations = std::num::NonZeroU32::new(2).unwrap();
    for algorithm in [
        &PBKDF2_HMAC_SHA1,
        &PBKDF2_HMAC_SHA256,
        &PBKDF2_HMAC_SHA384,
        &PBKDF2_HMAC_SHA512,
    ] {
        let secret = Secret::new(algorithm, b"password");
        for len in [133, 256, 257, 1000] {
            let mut stored = vec![0u8; len];
            secret.derive(iterations, b"saltsalt", &mut stored).unwrap();
            let (result, blocks) = freed(|| secret.verify(iterations, b"saltsalt", &stored));
            assert_eq!(result, Ok(()));
            assert!(blocks.is_empty(), "{algorithm:?}: {len} bytes");
        }
    }
}

#[test]
fn ecdh() {
    use rind::agreement::{ECDH_P256, ECDH_P384, ECDH_P521, PrivateKey, X25519};
    for algorithm in [&X25519, &ECDH_P256, &ECDH_P384, &ECDH_P521] {
        assert_zeroed("ECDH key generation", || {
            PrivateKey::generate(algorithm).unwrap()
        });
        let peer = PrivateKey::generate(algorithm).unwrap();
        let pkcs8 = [(); 2].map(|()| {
            let key = PrivateKey::generate(algorithm).unwrap();
            key.to_pkcs8().as_ref().to_vec()
        });
        assert_independent("ECDH load", pkcs8.clone(), |der| {
            PrivateKey::from_pkcs8(algorithm, der).unwrap()
        });
        let keys = pkcs8.map(|der| PrivateKey::from_pkcs8(algorithm, &der).unwrap());
        assert_independent("ECDH export", keys.each_ref(), |key| key.to_pkcs8());
        assert_independent("ECDH agreement", keys.each_ref(), |key| {
            key.agree(peer.public_key().as_ref()).unwrap()
        });
    }
}

#[test]
fn mlkem() {
    use rind::kem::{
        Algorithm, Ciphertext, DecapsulationKey, MlKem512, MlKem768, MlKem1024, XWing,
    };
    fn check<A: Algorithm>() {
        assert_zeroed("ML-KEM key generation", || {
            DecapsulationKey::<A>::generate().unwrap()
        });
        let keys = [(); 2].map(|()| {
            let key = DecapsulationKey::<A>::generate().unwrap();
            let (ciphertext, _) = key.public_key().encapsulate().unwrap();
            (key, ciphertext)
        });
        assert_independent(
            "ML-KEM decapsulation",
            keys.each_ref(),
            |(key, ciphertext)| key.decapsulate(ciphertext),
        );
        // The first key's ciphertext, changed, is neither key's own, so each
        // rejects it implicitly.
        let mut tampered = keys[0].1.as_ref().to_vec();
        tampered[0] ^= 1;
        let tampered = Ciphertext::<A>::new(&tampered).unwrap();
        assert_independent("ML-KEM implicit rejection", keys, |(key, _)| {
            key.decapsulate(&tampered)
        });
    }
    check::<MlKem512>();
    check::<MlKem768>();
    check::<MlKem1024>();
    check::<XWing>();

    // FIPS 203's expanded form, which only ML-KEM has.
    macro_rules! expanded {
        ($($set:ty),*) => {$(
            let keys = [(); 2].map(|()| DecapsulationKey::<$set>::generate().unwrap().to_bytes());
            assert_independent("ML-KEM expanded load", keys, |bytes| {
                DecapsulationKey::<$set>::new(bytes.as_ref()).unwrap()
            });
        )*};
    }
    expanded!(MlKem512, MlKem768, MlKem1024);
}

#[test]
fn hpke() {
    use rind::hpke::{
        AES_128_GCM, AES_256_GCM, CHACHA20_POLY1305, DHKEM_P256_HKDF_SHA256,
        DHKEM_P384_HKDF_SHA384, DHKEM_P521_HKDF_SHA512, DHKEM_X25519_HKDF_SHA256, Exporter,
        HKDF_SHA256, HKDF_SHA384, HKDF_SHA512, ML_KEM_512, ML_KEM_768, ML_KEM_1024,
        MLKEM768_X25519, PrivateKey, Recipient, Sender, Suite,
    };
    for kem in [
        &DHKEM_X25519_HKDF_SHA256,
        &DHKEM_P256_HKDF_SHA256,
        &DHKEM_P384_HKDF_SHA384,
        &DHKEM_P521_HKDF_SHA512,
        &ML_KEM_512,
        &ML_KEM_768,
        &ML_KEM_1024,
        &MLKEM768_X25519,
    ] {
        assert_zeroed("HPKE key generation", || PrivateKey::generate(kem).unwrap());
        let ikms = [[1u8; 64], [2u8; 64]];
        assert_independent("HPKE key derivation", ikms, |ikm| {
            PrivateKey::derive(kem, ikm).unwrap()
        });
        let keys = ikms.map(|ikm| PrivateKey::derive(kem, &ikm).unwrap());
        // One encapsulated key, which each key decapsulates to its own secret.
        let (enc, _) = Exporter::sender(&HKDF_SHA256, keys[0].public_key(), b"info").unwrap();
        for kdf in [&HKDF_SHA256, &HKDF_SHA384, &HKDF_SHA512] {
            for aead in [&AES_128_GCM, &AES_256_GCM, &CHACHA20_POLY1305] {
                let suite = Suite { kdf, aead };
                // The ephemeral key is random, so the sender must free nothing
                // unwiped. The encapsulated key, a post-quantum KEM's boxed
                // ciphertext, is public, and returned unrecorded.
                assert_zeroed("HPKE sender", || {
                    let (enc, mut sender) =
                        Sender::new(suite, keys[0].public_key(), b"info").unwrap();
                    // Room for the tag, so sealing does not move the message.
                    let mut message = Vec::with_capacity(64);
                    message.extend_from_slice(b"message");
                    sender
                        .seal_in_place_append_tag(b"aad", &mut message)
                        .unwrap();
                    let mut out = [0u8; 32];
                    sender.export(b"context", &mut out).unwrap();
                    (enc, message, out)
                });
                // The message is sealed to neither key, so both refuse it.
                assert_independent("HPKE recipient", keys.each_ref(), |key| {
                    let mut recipient = Recipient::new(suite, key, &enc, b"info").unwrap();
                    let mut sealed = [0x5au8; 48];
                    let refused = recipient.open_in_place(b"aad", &mut sealed).is_err();
                    let mut out = [0u8; 32];
                    recipient.export(b"context", &mut out).unwrap();
                    (refused, out)
                });
            }
            assert_zeroed("HPKE export-only sender", || {
                let (enc, exporter) = Exporter::sender(kdf, keys[0].public_key(), b"info").unwrap();
                let mut out = [0u8; 32];
                exporter.export(b"context", &mut out).unwrap();
                (enc, out)
            });
            assert_independent("HPKE export-only recipient", keys.each_ref(), |key| {
                let exporter = Exporter::recipient(kdf, key, &enc, b"info").unwrap();
                let mut out = [0u8; 32];
                exporter.export(b"context", &mut out).unwrap();
                out
            });
        }
    }
}

/// The AEADs, ciphers, key wrap, HKDF, and HMAC allocate nothing today; this
/// holds each to wiping if it starts to, on its success and refusal paths.
#[test]
fn symmetric() {
    use rind::aead::gcm::{AesGcmAlgorithm, Iv, TagLength};
    use rind::aead::quic::{HeaderProtectionKey, QuicAlgorithm};
    use rind::aead::*;
    use rind::cipher::{
        Aes, Aes128, Aes192, Aes256, AesCbcDecryptingKey, AesCbcEncryptingKey, AesCtr, CbcIv,
        ChaCha20, ChaChaNonce, CtrNonce,
    };
    use rind::key_wrap::{Kw, Kwp};
    let keys = [[0x11u8; 32], [0x22u8; 32]];
    // Associated data in one part, which the fused kernels take, and in two.
    const AADS: [&[&[u8]]; 2] = [&[b"aad"], &[b"a", b"ad"]];
    fn key<A: Algorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>(key: &[u8]) -> A::KeyBytes {
        A::KeyBytes::try_from(&key[..A::KEY_LEN]).ok().unwrap()
    }
    fn aead<A: Algorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>(name: &str, keys: [[u8; 32]; 2]) {
        for aad in AADS {
            assert_independent(name, keys, |bytes| {
                let key = Key::<A>::new(&key::<A>(bytes));
                let mut message = [0x33u8; 80];
                let nonce = Nonce::assume_unique_for_key([7; 12]);
                let tag = key
                    .seal_in_place_separate_tag(nonce, aad, &mut message)
                    .unwrap();
                let mut forged = [0x44u8; 96];
                let refused = key.open_in_place(&[7; 12], aad, &mut forged).is_err();
                (message, tag, refused)
            });
            assert_independent(name, keys, |bytes| {
                let key = Key::<A>::new(&key::<A>(bytes));
                let nonce = Nonce::assume_unique_for_key([7; 12]);
                let mut sealer = Sealer::new(&key, nonce, aad).unwrap();
                let mut message = [0x33u8; 80];
                for part in message.chunks_mut(17) {
                    sealer.update(part).unwrap();
                }
                (message, sealer.finish())
            });
        }
    }
    aead::<Aes128Gcm>("AES-128-GCM", keys);
    aead::<Aes192Gcm>("AES-192-GCM", keys);
    aead::<Aes256Gcm>("AES-256-GCM", keys);
    aead::<ChaCha20Poly1305>("ChaCha20-Poly1305", keys);
    for aad in AADS {
        assert_independent("XChaCha20-Poly1305", keys, |key| {
            let key = RandomizedNonceKey::new(key);
            let mut forged = [0x44u8; 96];
            key.open_in_place(&[7; 24], aad, &mut forged).is_err()
        });
    }
    fn long_iv<A: AesGcmAlgorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>(keys: [[u8; 32]; 2]) {
        for aad in AADS {
            assert_independent("AES-GCM with a long IV", keys, |bytes| {
                let key = gcm::Key::<A>::new(&key::<A>(bytes), TagLength::Truncated32);
                let iv = [7u8; 20];
                let mut message = [0x33u8; 80];
                let unique = Iv::assume_unique_for_key(&iv).unwrap();
                let tag = key
                    .seal_in_place_separate_tag(unique, aad, &mut message)
                    .unwrap();
                let mut forged = [0x44u8; 96];
                let refused = key.open_in_place(&iv, aad, &mut forged).is_err();
                (message, tag, refused)
            });
        }
    }
    long_iv::<Aes128Gcm>(keys);
    long_iv::<Aes192Gcm>(keys);
    long_iv::<Aes256Gcm>(keys);
    macro_rules! rind_aes {
        ($key:expr, |$A:ident, $k:ident| $body:block) => {{
            let $k = $key;
            match $k.len() {
                16 => {
                    type $A = Aes128;
                    $body
                }
                24 => {
                    type $A = Aes192;
                    $body
                }
                32 => {
                    type $A = Aes256;
                    $body
                }
                _ => unreachable!(),
            }
        }};
    }
    for len in [16, 24, 32] {
        use rind::key_wrap::AesKek;
        assert_independent("AES", keys, |key| {
            let mut block = [0x33u8; 16];
            let mut stream = [0x33u8; 80];
            rind_aes!(&key[..len], |A, key| {
                Aes::<A>::new(key.try_into().unwrap()).encrypt_block(&mut block);
                AesCtr::<A, 32>::new(key.try_into().unwrap())
                    .apply_keystream(CtrNonce::assume_unique_for_key([0; 16]), &mut stream)
                    .unwrap();
                let ctr = AesCtr::<A>::new(key.try_into().unwrap());
                let mut ctr = ctr.stream(CtrNonce::assume_unique_for_key([0; 16]));
                for part in stream.chunks_mut(17) {
                    ctr.apply_keystream(part).unwrap();
                }
            });
            (block, stream)
        });
        assert_independent("AES-CBC", keys, |key| {
            let mut blocks = [0x33u8; 80];
            rind_aes!(&key[..len], |A, key| {
                AesCbcEncryptingKey::<A>::new(key.try_into().unwrap())
                    .encrypt_blocks(CbcIv::assume_unpredictable([7; 16]), &mut blocks)
                    .unwrap();
            });
            // Its padding fails to check under either key.
            let mut padded = [0x44u8; 80];
            let refused = rind_aes!(&key[..len], |A, key| {
                AesCbcDecryptingKey::<A>::new(key.try_into().unwrap())
                    .decrypt(&[7; 16], &mut padded)
                    .is_err()
            });
            (blocks, refused)
        });
        assert_independent("AES key wrap", keys, |key| {
            let mut wrapped = [0u8; 40];
            let mut unwrapped = [0u8; 32];
            let refused = rind_aes!(&key[..len], |A, key| {
                let kek = AesKek::<A, Kw>::new(key.try_into().unwrap());
                kek.wrap_key(&[0x33; 32], &mut wrapped).unwrap();
                let kek = AesKek::<A, Kwp>::new(key.try_into().unwrap());
                kek.wrap_key(&[0x33; 32], &mut wrapped).unwrap();
                kek.unwrap_key(&[0x44; 40], &mut unwrapped).is_err()
            });
            (wrapped, refused)
        });
    }
    assert_independent("ChaCha20", keys, |key| {
        let mut stream = [0x33u8; 80];
        ChaCha20::new(key)
            .apply_keystream(ChaChaNonce::assume_unique_for_key([7; 12], 1), &mut stream)
            .unwrap();
        stream
    });
    fn header<A: QuicAlgorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>(keys: [[u8; 32]; 2]) {
        assert_independent("QUIC header protection", keys, |bytes| {
            HeaderProtectionKey::<A>::new(&key::<A>(bytes)).mask(&[0x33; 16])
        });
    }
    header::<Aes128Gcm>(keys);
    header::<Aes256Gcm>(keys);
    header::<ChaCha20Poly1305>(keys);

    use rind::hkdf::{HKDF_SHA256, HKDF_SHA384, HKDF_SHA512, Salt, legacy::HKDF_SHA1};
    use rind::hmac;
    for algorithm in [&HKDF_SHA1, &HKDF_SHA256, &HKDF_SHA384, &HKDF_SHA512] {
        assert_independent("HKDF", keys, |ikm| {
            let prk = Salt::new(algorithm, b"salt").extract(ikm);
            let info: &[&[u8]] = &[b"info"];
            let mut out = [0u8; 200];
            prk.fill(info, &mut out).unwrap();
            let next = prk.expand(info, algorithm);
            let key = prk.expand(info, core::marker::PhantomData::<Key<Aes256Gcm>>);
            (out, next, key)
        });
    }
    for algorithm in [
        &hmac::legacy::HMAC_SHA1,
        &hmac::HMAC_SHA256,
        &hmac::HMAC_SHA384,
        &hmac::HMAC_SHA512,
    ] {
        // A key longer than a block is hashed first.
        let keys = [[0x11u8; 200], [0x22u8; 200]];
        for len in [32, 200] {
            assert_independent("HMAC", keys, |key| {
                let key = hmac::Key::new(algorithm, &key[..len]);
                let mut ctx = hmac::Context::with_key(&key);
                ctx.update(&[0x33; 3]);
                let tag = ctx.sign();
                let refused = hmac::verify(&key, b"message", &[0x44; 64]).is_err();
                (tag, refused)
            });
        }
    }
}
