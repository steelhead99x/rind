// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The harnesses `admin/ct-binsec` checks under BINSEC: each runs one
//! primitive's secret paths through the public API in a single checked
//! region. A key is secret from where rind marks it, once parsed, and a
//! harness marks the other secrets it passes, such as a plaintext. A
//! harness ignores what a declassified check returns, since BINSEC takes
//! both of its values.

use core::hint::black_box;

use crate::low::ct;
use crate::low::ct_binsec::{checked, length};

/// `N` bytes of `fill`, marked secret.
fn secret<const N: usize>(fill: u8) -> [u8; N] {
    let mut bytes = [fill; N];
    ct::secret_slice(&mut bytes);
    bytes
}

// Messages take a whole block, then a partial one, through each cipher's
// tail handling. ChaCha20's take every length up to that; BINSEC cannot
// explore each length of the others in a scheduled run's time, where it reaches
// software AES, `malloc`, or a hash's buffering.
const MESSAGE: usize = 75;

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_aes_gcm() {
    use crate::aead::*;

    checked(|| {
        for algorithm in [&AES_128_GCM, &AES_192_GCM, &AES_256_GCM] {
            let key = Key::new(algorithm, &secret::<32>(1)[..algorithm.key_len()]).unwrap();
            let nonce = || Nonce::assume_unique_for_key([2; 12]);
            let mut msg = secret::<MESSAGE>(3);
            let tag = key
                .seal_in_place_separate_tag(nonce(), &[4; 21], &mut msg)
                .unwrap();
            black_box(
                key.open_in_place_separate_tag(nonce(), &[4; 21], tag, &mut msg)
                    .is_ok(),
            );
        }
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_chacha20_poly1305() {
    use crate::aead::*;

    checked(|| {
        let key = Key::new(&CHACHA20_POLY1305, &secret::<32>(1)).unwrap();
        let nonce = || Nonce::assume_unique_for_key([2; 12]);
        let mut msg = secret::<MESSAGE>(3);
        let msg = &mut msg[..length(MESSAGE)];
        let tag = key
            .seal_in_place_separate_tag(nonce(), &[4; 21], msg)
            .unwrap();
        black_box(
            key.open_in_place_separate_tag(nonce(), &[4; 21], tag, msg)
                .is_ok(),
        );
    });
}

// On x86_64 each update hands its whole blocks to verified-garbage's AVX2
// Poly1305 (BINSEC denies IFMA); on aarch64 the scalar code takes them. The
// second's last byte stays buffered until finish pads the ciphertext.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_chacha20_poly1305_sealer() {
    use crate::aead::*;

    checked(|| {
        let key = Key::new(&CHACHA20_POLY1305, &secret::<32>(1)).unwrap();
        let nonce = Nonce::assume_unique_for_key([2; 12]);
        let mut sealer = Sealer::new(&key, nonce, &[4; 21]).unwrap();
        sealer.update(&mut secret::<1024>(3)).unwrap();
        sealer.update(&mut secret::<1089>(5)).unwrap();
        black_box(sealer.finish());
    });
}

// The Rust around pyca/verified-garbage's SVE2 seal and open, each stubbed
// by its contract (`proofs/Rind/Aarch64/VgChaCha20Poly1305Ct.lean`), at
// every message length up to its bound. The AAD's length stays fixed: the
// Rust only passes it through, and a symbolic one would multiply the paths.
#[cfg(rind_backend = "aarch64")]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_chacha20_poly1305_vg() {
    use crate::aead::*;

    crate::low::force_vg_contracts();
    checked(|| {
        let key = Key::new(&CHACHA20_POLY1305, &secret::<32>(1)).unwrap();
        let nonce = || Nonce::assume_unique_for_key(secret::<12>(2));
        let aad = &secret::<21>(4);
        let mut msg = secret::<MESSAGE>(3);
        let msg = &mut msg[..length(MESSAGE)];
        let tag = key.seal_in_place_separate_tag(nonce(), aad, msg).unwrap();
        black_box(
            key.open_in_place_separate_tag(nonce(), aad, tag, msg)
                .is_ok(),
        );
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_xchacha20_poly1305() {
    use crate::aead::*;

    checked(|| {
        let key = RandomizedNonceKey::new(&secret::<32>(1));
        let mut msg = secret::<MESSAGE>(3).to_vec();
        let nonce = key.seal_in_place_append_tag(&[4; 21], &mut msg).unwrap();
        black_box(key.open_in_place(nonce, &[4; 21], &mut msg).is_ok());
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_quic_header_protection() {
    use crate::aead::quic::*;

    checked(|| {
        for algorithm in [&AES_128, &AES_256, &CHACHA20] {
            let key = HeaderProtectionKey::new(algorithm, &secret::<32>(1)[..algorithm.key_len()]);
            key.unwrap().mask(&[2; SAMPLE_LEN]);
        }
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_aes() {
    use crate::cipher::*;

    checked(|| {
        for algorithm in [&AES_128, &AES_192, &AES_256] {
            let key = &secret::<32>(1)[..algorithm.key_len];
            Aes::new(algorithm, key)
                .unwrap()
                .encrypt_block(&mut secret(2));
            let ctr = AesCtr::new(algorithm, key, 32).unwrap();
            ctr.apply_keystream(&[3; 16], &mut secret::<MESSAGE>(4))
                .unwrap();
        }
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_aes_cbc() {
    use crate::cipher::*;

    checked(|| {
        for algorithm in [&AES_128, &AES_192, &AES_256] {
            let key = &secret::<32>(1)[..algorithm.key_len];
            let mut msg = secret::<MESSAGE>(2).to_vec();
            let iv = CbcIv::assume_unpredictable([3; 16]);
            let encrypting = AesCbcEncryptingKey::new(algorithm, key).unwrap();
            encrypting.encrypt(iv, &mut msg).unwrap();
            let decrypting = AesCbcDecryptingKey::new(algorithm, key).unwrap();
            black_box(decrypting.decrypt(&[3; 16], &mut msg).is_ok());
        }
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_chacha20() {
    use crate::cipher::*;

    checked(|| {
        // Eight blocks through verified-garbage's routines and a tail,
        // then every shorter length, each of which takes its own path.
        let key = ChaCha20::new(&secret(1));
        key.apply_keystream(&[2; 12], 3, &mut secret::<{ 512 + MESSAGE }>(4))
            .unwrap();
        let mut msg = secret::<MESSAGE>(4);
        key.apply_keystream(&[2; 12], 3, &mut msg[..length(MESSAGE)])
            .unwrap();
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_aes_kw() {
    use crate::key_wrap::*;

    checked(|| {
        for algorithm in [&AES_128, &AES_192, &AES_256] {
            let kek = AesKek::new(algorithm, &secret::<32>(1)[..algorithm.key_len]).unwrap();
            let (mut wrapped, mut key) = ([0; 24], [0; 16]);
            kek.wrap_key(Mode::Kw, &secret::<16>(2), &mut wrapped)
                .unwrap();
            black_box(kek.unwrap_key(Mode::Kw, &wrapped, &mut key).is_ok());
            // The key buffer is 8 bytes shorter than the wrapped key, as
            // unwrapping requires, so the unwrap runs rather than refusing
            // the length.
            let (mut wrapped, mut key) = ([0; 32], [0; 24]);
            kek.wrap_key(Mode::Kwp, &secret::<20>(2), &mut wrapped)
                .unwrap();
            black_box(kek.unwrap_key(Mode::Kwp, &wrapped, &mut key).is_ok());
        }
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_digest() {
    use crate::digest::*;

    checked(|| {
        for algorithm in [&legacy::MD5, &legacy::SHA1, &SHA256, &SHA384, &SHA512]
            .into_iter()
            .chain([&SHA512_256, &SHA3_256, &SHA3_384, &SHA3_512])
        {
            black_box(digest(algorithm, &secret::<150>(1)));
        }
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_hmac() {
    use crate::hmac::*;

    checked(|| {
        for algorithm in [&legacy::HMAC_SHA1, &HMAC_SHA256, &HMAC_SHA384, &HMAC_SHA512] {
            let key = Key::new(algorithm, &secret::<200>(1));
            let tag = sign(&key, &secret::<150>(2));
            black_box(verify(&key, &secret::<150>(2), tag.as_ref()).is_ok());
        }
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_hkdf() {
    use crate::hkdf::*;

    checked(|| {
        let prk = Salt::new(&HKDF_SHA256, &[1; 32]).extract(&secret::<32>(2));
        let mut okm = [0; 80];
        prk.fill(&[b"info"], &mut okm).unwrap();
        Prk::new(&HKDF_SHA256, &secret::<32>(3))
            .fill(&[b"info"], &mut okm)
            .unwrap();
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_pbkdf2() {
    use crate::pbkdf2::*;

    checked(|| {
        let secret = Secret::new(&PBKDF2_HMAC_SHA256, &secret::<20>(1));
        let mut out = [0; 40];
        let iterations = core::num::NonZeroU32::new(2).unwrap();
        secret.derive(iterations, &[2; 16], &mut out).unwrap();
        black_box(secret.verify(iterations, &[2; 16], &out).is_ok());
    });
}

// Not on aarch64, where BINSEC cannot finish it in a nightly's time. Its
// NEON fill is checked instead by ctgrind's arm64 rows, which run
// `high::argon2::secret_password`, and by `ct_qemu_argon2`, which also
// covers the SHA3 fill.
#[cfg(not(rind_backend = "aarch64"))]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_argon2() {
    use crate::argon2::*;

    // The least memory, in one lane: two blocks of each slice, so both
    // halves of the first pass, and a second pass, run in a short search.
    // The data-dependent references are declassified, as Argon2id's
    // exception to the constant-time rule allows.
    let params = Params::new(Config {
        memory_kib: 8,
        passes: 2,
        lanes: 1,
    })
    .unwrap();
    checked(|| {
        let password = Secret::new(&secret::<20>(1));
        let mut out = [0; 32];
        password.derive(params, &[2; 16], &mut out).unwrap();
        black_box(password.verify(params, &[2; 16], &out).is_ok());
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_x25519() {
    use crate::agreement::*;

    let peer = PrivateKey::from_scalar(&X25519, &[7; 32]).unwrap();
    let peer = peer.public_key().as_ref().to_vec();
    checked(|| {
        let key = PrivateKey::from_scalar(&X25519, &[1; 32]).unwrap();
        black_box(key.agree(&peer).is_ok());
    });
}

fn ecdh(algorithm: &'static crate::agreement::Algorithm, len: usize) {
    use crate::agreement::*;

    // Each scalar is below its curve's order, P-521's having a top byte of 1.
    let mut scalar = vec![1; len];
    scalar[len - 1] = 2;
    let peer = PrivateKey::from_scalar(algorithm, &scalar).unwrap();
    let peer = peer.public_key().as_ref().to_vec();
    checked(|| {
        let key = PrivateKey::from_scalar(algorithm, &vec![1; len]).unwrap();
        black_box(key.agree(&peer).is_ok());
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ecdh_p256() {
    ecdh(&crate::agreement::ECDH_P256, 32);
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ecdh_p384() {
    ecdh(&crate::agreement::ECDH_P384, 48);
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ecdh_p521() {
    ecdh(&crate::agreement::ECDH_P521, 66);
}

fn mlkem<P: crate::mid::mlkem::Params>() {
    use crate::mid::mlkem::{DecapKey, Message};

    // A fixed message, so every run explores the same ciphertext: BINSEC's
    // term building stalls on a few, for as long as it is given, and a random
    // one made that a flaky check. Which ones stall moves with the compiled
    // code, so a change that stalls this one picks another.
    // See UPSTREAM.md, "BINSEC stalls on some ML-KEM ciphertexts".
    let (_, ciphertext) = DecapKey::<P>::keygen_internal(&[1; 64])
        .encapsulation_key()
        .encaps_internal(Message([0x01; 32]));
    checked(|| DecapKey::<P>::keygen_internal(&[1; 64]).decaps(&ciphertext));
}

// ML-KEM-512 samples its key's noise with `eta1 = 3`, and ML-KEM-1024
// compresses its re-encryption to 11 and 5 bits.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mlkem512() {
    mlkem::<crate::mid::mlkem::MlKem512>();
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mlkem768() {
    mlkem::<crate::mid::mlkem::MlKem768>();
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mlkem1024() {
    mlkem::<crate::mid::mlkem::MlKem1024>();
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ed25519() {
    use crate::ed25519::*;

    checked(|| {
        let key = KeyPair::from_seed(&[1; 32]).unwrap();
        key.sign(&secret::<40>(2))
    });
}

// Each key signs into both encodings: the fixed one, and ASN.1's DER, whose
// length depends on `r` and `s`, so it must encode them only once they are
// public.
fn ecdsa(algorithms: [&'static crate::ecdsa::SigningAlgorithm; 2], pkcs8: &[u8]) {
    use crate::ecdsa::*;

    checked(|| {
        for algorithm in algorithms {
            let key = KeyPair::from_pkcs8(algorithm, pkcs8).unwrap();
            black_box(key.sign(&secret::<40>(1)).is_ok());
        }
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ecdsa_p256() {
    use crate::ecdsa::sign::*;
    ecdsa(
        [&P256_SHA256_FIXED, &P256_SHA256_ASN1],
        include_bytes!("../high/ecdsa/secp256r1.pkcs8.der"),
    );
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ecdsa_p384() {
    use crate::ecdsa::sign::*;
    ecdsa(
        [&P384_SHA384_FIXED, &P384_SHA384_ASN1],
        include_bytes!("../high/ecdsa/secp384r1.pkcs8.der"),
    );
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ecdsa_p521() {
    use crate::ecdsa::sign::*;
    ecdsa(
        [&P521_SHA512_FIXED, &P521_SHA512_ASN1],
        include_bytes!("../high/ecdsa/secp521r1.pkcs8.der"),
    );
}

// The Montgomery products RSA-4096's private operation runs at its CRT
// width, 32 words: s2n-bignum's Karatsuba routines and `bn_mul4x_mont` and
// `bn_sqr8x_mont` on x86_64. BINSEC cannot finish the
// exponentiation that runs thousands of them, whose other code
// `ct_binsec_rsa2048_sign` checks at 16 words.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mont_mul() {
    use crate::low::{mont_mul, mont_sqr};

    checked(|| {
        let (mut x, mut y, mut z) = ([1u64; 32], [2u64; 32], [0u64; 32]);
        // CRT's modulus is a private prime, and its `-m^-1 mod 2^64` with
        // it; the concrete values are an odd modulus and its 1.
        let mut m = [u64::MAX; 32];
        ct::secret_slice(&mut x);
        ct::secret_slice(&mut y);
        ct::secret_slice(&mut m);
        let n0 = ct::into_secret(1u64);
        mont_mul(&mut z, &x, &y, &m, n0);
        mont_sqr(&mut y, &z, &m, n0);
        black_box(&y);
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_constant_time_verify() {
    black_box(checked(|| {
        crate::constant_time::verify(&secret::<33>(1), &secret::<33>(2)).is_ok()
    }));
}

// RSA's whole private operation, from loading the key, whose check reduces
// the private exponent, through the CRT exponentiations and recombination to
// the padding. RSA-2048's 16-word primes take x86_64's Karatsuba products
// and AVX2 gather, and RSA-3072's 24 its `bn_power5`.
fn rsa_sign(pkcs8: &[u8], algorithm: &'static crate::rsa::SigningAlgorithm) {
    use crate::rsa::*;

    checked(|| {
        let key = KeyPair::from_pkcs8(pkcs8).unwrap();
        black_box(key.sign(algorithm, &[1; 40]).is_ok());
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_rsa2048_sign() {
    rsa_sign(
        include_bytes!("../high/rsa/rsa2048.pkcs8.der"),
        &crate::rsa::sign::PKCS1_SHA256,
    );
}

// PSS's encoding, from its fresh salt through MGF1 to the masked block,
// on the same private operation.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_rsa2048_pss() {
    rsa_sign(
        include_bytes!("../high/rsa/rsa2048.pkcs8.der"),
        &crate::rsa::sign::PSS_SHA256,
    );
}

// Only x86_64 runs other code at 24 words than at 16.
#[cfg(rind_backend = "x86_64")]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_rsa3072_sign() {
    rsa_sign(
        include_bytes!("../high/rsa/rsa3072.pkcs8.der"),
        &crate::rsa::sign::PKCS1_SHA256,
    );
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_rsa2048_oaep() {
    use crate::rsa::*;

    let der = include_bytes!("../high/rsa/rsa2048.pkcs8.der");
    let key = DecryptingKey::from_pkcs8(&OAEP_SHA256, der).unwrap();
    let ciphertext = key.public_key().encrypt(&[1; 40], b"").unwrap();
    checked(|| {
        let key = DecryptingKey::from_pkcs8(&OAEP_SHA256, der).unwrap();
        black_box(key.decrypt(ciphertext.as_ref(), b"").is_ok());
    });
}

// One region per parameter set, so that each signs in a scheduled run's
// time.
#[cfg(feature = "ml-dsa")]
fn mldsa<P: crate::ml_dsa::ParameterSet>() {
    use crate::ml_dsa::*;

    checked(|| {
        let key = KeyPair::<P>::from_seed(&secret::<32>(1)).unwrap();
        black_box(key.sign(&[], &[2; 40]).is_ok());
    });
}

#[cfg(feature = "ml-dsa")]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mldsa_44() {
    mldsa::<crate::ml_dsa::MlDsa44>();
}

#[cfg(feature = "ml-dsa")]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mldsa_65() {
    mldsa::<crate::ml_dsa::MlDsa65>();
}

#[cfg(feature = "ml-dsa")]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mldsa_87() {
    mldsa::<crate::ml_dsa::MlDsa87>();
}

// Both ends of HPKE's base mode on X25519 and P-256: encapsulation,
// decapsulation, the key schedule, a message each way, and an export. It
// seals with ChaCha20-Poly1305. HPKE runs the same code around either AEAD.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_hpke() {
    use crate::hpke::*;

    let suite = Suite {
        kdf: &HKDF_SHA256,
        aead: &CHACHA20_POLY1305,
    };
    // The recipient's key, which the region loads again as a secret, so that
    // it opens what was sealed to it here.
    const KEY: u8 = 1;
    let mut sent = Vec::new();
    for (kem, len) in [
        (&DHKEM_X25519_HKDF_SHA256, 32),
        (&DHKEM_P256_HKDF_SHA256, 32),
    ] {
        let key = PrivateKey::from_bytes(kem, &vec![KEY; len]).unwrap();
        let (enc, mut sender) = Sender::new(suite, key.public_key(), b"info").unwrap();
        let mut message = [3; MESSAGE].to_vec();
        sender
            .seal_in_place_append_tag(b"aad", &mut message)
            .unwrap();
        sent.push((kem, len, key.public_key().as_ref().to_vec(), enc, message));
    }
    checked(|| {
        for (kem, len, public_key, enc, message) in &sent {
            let mut out = [0; 32];
            let key = PrivateKey::from_bytes(kem, &secret::<32>(KEY)[..*len]).unwrap();
            let mut recipient = Recipient::new(suite, &key, enc.as_ref(), b"info").unwrap();
            black_box(
                recipient
                    .open_in_place(b"aad", &mut message.clone())
                    .is_ok(),
            );
            recipient.export(b"context", &mut out).unwrap();
            let public_key = PublicKey::new(kem, public_key).unwrap();
            let (_, mut sender) = Sender::new(suite, &public_key, b"info").unwrap();
            let mut message = secret::<MESSAGE>(3).to_vec();
            sender
                .seal_in_place_append_tag(b"aad", &mut message)
                .unwrap();
            sender.export(b"context", &mut out).unwrap();
        }
    });
}

// Both NEON operations dispatch to VG at 641 bytes with SVE2 denied.
#[cfg(rind_backend = "aarch64")]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_chacha20_poly1305_neon() {
    use crate::aead::*;
    checked(|| {
        let key = Key::new(&CHACHA20_POLY1305, &secret::<32>(1)).unwrap();
        let nonce = || Nonce::assume_unique_for_key(secret::<12>(2));
        let aad = &secret::<21>(4);
        let mut msg = secret::<641>(3);
        let tag = key
            .seal_in_place_separate_tag(nonce(), aad, &mut msg)
            .unwrap();
        black_box(
            key.open_in_place_separate_tag(nonce(), aad, tag, &mut msg)
                .is_ok(),
        );
    });
}

// The baseline AArch64 and ADX x86-64 wrappers take the same inputs.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_vg_ec() {
    use crate::low::{p256_vg, p384_vg};
    let p256 = p256_vg::P256::check().unwrap();
    let p384 = p384_vg::MulBase::check().unwrap();
    let verify = p384_vg::Verify::check().unwrap();
    checked(|| {
        let d = secret::<32>(1);
        black_box(p256.public_key(&d));
        black_box(p256.ecdh(&d, &[2; 65]));
        black_box(p256.verify(&[2; 65], &[3; 32], &[4; 64]));
        black_box(p384.public_key(&secret::<48>(1)));
        black_box(verify.ecdsa_verify(&[2; 97], &[3; 48], &[4; 96]));
    });
}

#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_vg_rsa_precompute() {
    let vg = crate::low::rsa_vg::Precompute::check(2048).unwrap();
    checked(|| {
        let mut pre = [0; 64];
        black_box(vg.precompute(&mut pre, &[0xff; 256]));
        pre
    });
}
