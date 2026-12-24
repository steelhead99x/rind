// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The harnesses `admin/ct-qemu` traces for the portable backend on
//! loongarch64, which valgrind has no port for, as `binsec.rs`'s are
//! BINSEC's: each runs one primitive's secret paths through the public API
//! on secrets from [`bytes`], which steer each branch-prone idiom one way in
//! one seed's run and the other way in the other's. Two runs trace alike
//! only where their public paths agree, so each region keeps its public
//! inputs fixed, and an outcome rind reveals by design, such as a tag check
//! or a key check, comes out the same in both, but for the verdicts a
//! harness contrasts on purpose, such as [`ct_qemu_compare_and_select`]'s,
//! which the region holds as a value and never branches on. ML-KEM, ML-DSA, SLH-DSA, RSA,
//! and Argon2, whose public paths depend on more than their inputs, keep
//! their harnesses beside their internals.

use core::hint::black_box;

use crate::low::ct_qemu::{bytes, extreme, traced};

// A whole block, then a partial one, through each cipher's tail handling.
const MESSAGE: usize = 75;

#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_aes() {
    use crate::cipher::*;
    use crate::key_wrap::{AesKek, Mode};

    let s = bytes::<600>();

    for algorithm in [&AES_128, &AES_192, &AES_256] {
        let key = &s[..algorithm.key_len];
        traced(|| {
            let mut block: [u8; 16] = s[..16].try_into().unwrap();
            Aes::new(algorithm, key).unwrap().encrypt_block(&mut block);
            let ctr = AesCtr::new(algorithm, key, 32).unwrap();
            ctr.apply_keystream(&[3; 16], &mut s[..MESSAGE].to_vec())
                .unwrap();

            let mut msg = s[..MESSAGE].to_vec();
            let iv = CbcIv::assume_unpredictable([3; 16]);
            let encrypting = AesCbcEncryptingKey::new(algorithm, key).unwrap();
            encrypting.encrypt(iv, &mut msg).unwrap();
            let decrypting = AesCbcDecryptingKey::new(algorithm, key).unwrap();
            black_box(decrypting.decrypt(&[3; 16], &mut msg).is_ok());

            let kek = AesKek::new(algorithm, key).unwrap();
            let (mut wrapped, mut unwrapped) = ([0; 40], [0; 32]);
            kek.wrap_key(Mode::Kw, &s[..32], &mut wrapped).unwrap();
            black_box(kek.unwrap_key(Mode::Kw, &wrapped, &mut unwrapped).is_ok());
            // The key buffer is 8 bytes shorter than the wrapped key, as
            // unwrapping requires, so the unwrap runs rather than refusing
            // the length.
            let (mut wrapped, mut unwrapped) = ([0; 32], [0; 24]);
            kek.wrap_key(Mode::Kwp, &s[..20], &mut wrapped).unwrap();
            black_box(kek.unwrap_key(Mode::Kwp, &wrapped, &mut unwrapped).is_ok());
        });
    }
}

// `aes_nohw` and `ghash_nohw`, sealing and opening.
#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_aes_gcm() {
    use crate::aead::*;

    let s = bytes::<600>();

    for algorithm in [&AES_128_GCM, &AES_192_GCM, &AES_256_GCM] {
        traced(|| {
            let key = Key::new(algorithm, &s[..algorithm.key_len()]).unwrap();
            let nonce = || Nonce::assume_unique_for_key([2; 12]);
            let mut msg = s[..MESSAGE].to_vec();
            let tag = key
                .seal_in_place_separate_tag(nonce(), &[4; 21], &mut msg)
                .unwrap();
            black_box(
                key.open_in_place_separate_tag(nonce(), &[4; 21], tag, &mut msg)
                    .is_ok(),
            );
        });
    }
}

// ChaCha20 alone, with Poly1305, with XChaCha20's HChaCha20, and as QUIC's
// header protection, with AES's.
#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_chacha20_poly1305() {
    use crate::aead::*;

    let s = bytes::<600>();

    traced(|| {
        let key = crate::cipher::ChaCha20::new(&s[..32].try_into().unwrap());
        key.apply_keystream(&[2; 12], 3, &mut s[..512 + MESSAGE].to_vec())
            .unwrap();

        let key = Key::new(&CHACHA20_POLY1305, &s[..32]).unwrap();
        let nonce = || Nonce::assume_unique_for_key([2; 12]);
        let mut msg = s[..MESSAGE].to_vec();
        let tag = key
            .seal_in_place_separate_tag(nonce(), &[4; 21], &mut msg)
            .unwrap();
        black_box(
            key.open_in_place_separate_tag(nonce(), &[4; 21], tag, &mut msg)
                .is_ok(),
        );

        let key = RandomizedNonceKey::new(&s[..32].try_into().unwrap());
        let mut msg = s[..MESSAGE].to_vec();
        let nonce = key.seal_in_place_append_tag(&[4; 21], &mut msg).unwrap();
        black_box(key.open_in_place(nonce, &[4; 21], &mut msg).is_ok());

        for algorithm in [&quic::AES_128, &quic::AES_256, &quic::CHACHA20] {
            let key = quic::HeaderProtectionKey::new(algorithm, &s[..algorithm.key_len()]);
            black_box(key.unwrap().mask(&[2; quic::SAMPLE_LEN]));
        }
    });
}

#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_digest() {
    use crate::digest::*;

    let s = bytes::<600>();

    traced(|| {
        for algorithm in [&legacy::MD5, &legacy::SHA1, &SHA256, &SHA384, &SHA512]
            .into_iter()
            .chain([&SHA512_256, &SHA3_256, &SHA3_384, &SHA3_512])
        {
            black_box(digest(algorithm, &s[..150]));
        }
    });
}

// A key longer than a block, hashed first, and one shorter.
#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_hmac() {
    use crate::hmac::*;

    let s = bytes::<600>();

    traced(|| {
        for algorithm in [&legacy::HMAC_SHA1, &HMAC_SHA256, &HMAC_SHA384, &HMAC_SHA512] {
            for key in [&s[..200], &s[..40]] {
                let key = Key::new(algorithm, key);
                let tag = sign(&key, &s[..150]);
                black_box(verify(&key, &s[..150], tag.as_ref()).is_ok());
            }
        }
    });
}

#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_hkdf() {
    use crate::hkdf::*;

    let s = bytes::<600>();

    traced(|| {
        for algorithm in [&HKDF_SHA256, &HKDF_SHA384, &HKDF_SHA512] {
            let prk = Salt::new(algorithm, &[1; 32]).extract(&s[..32]);
            let mut okm = [0; 80];
            prk.fill(&[b"info"], &mut okm).unwrap();
            Prk::new(algorithm, &s[..64])
                .fill(&[b"info"], &mut okm)
                .unwrap();
        }
    });
}

#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_pbkdf2() {
    use crate::pbkdf2::*;

    let s = bytes::<600>();

    let iterations = core::num::NonZeroU32::new(2).unwrap();
    traced(|| {
        for algorithm in [
            &legacy::PBKDF2_HMAC_SHA1,
            &PBKDF2_HMAC_SHA256,
            &PBKDF2_HMAC_SHA384,
            &PBKDF2_HMAC_SHA512,
        ] {
            let secret = Secret::new(algorithm, &s[..20]);
            let mut out = [0; 40];
            secret.derive(iterations, &[2; 16], &mut out).unwrap();
            black_box(secret.verify(iterations, &[2; 16], &out).is_ok());
        }
    });
}

// Comparisons of equal secrets in the extreme run, of unequal ones in the
// other, and selections both ways.
#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_compare_and_select() {
    use crate::low::{ct_copy, ct_equal, ct_select_i16};

    let a = bytes::<33>();
    let b = match extreme() {
        true => a,
        false => [0x5a; 33],
    };
    let cond = u64::from(extreme());
    traced(|| {
        black_box(crate::constant_time::verify(&a, &b).is_ok());
        black_box(ct_equal(&a, &b));
        let mut out = a;
        ct_copy(cond, &mut out, &b);
        black_box(out);
        black_box(ct_select_i16(cond as u8, -1, 1));
    });
}

#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_x25519() {
    use crate::agreement::*;

    let s = bytes::<600>();

    let peer = PrivateKey::from_scalar(&X25519, &[7; 32]).unwrap();
    let peer = peer.public_key().as_ref().to_vec();
    traced(|| {
        let key = PrivateKey::from_scalar(&X25519, &s[..32]).unwrap();
        black_box(key.public_key());
        black_box(key.agree(&peer).is_ok());
    });
}

/// A scalar of `len` bytes below every NIST curve's order: one less than
/// the top byte `top` followed by all ones in the extreme run, which
/// carries through every limb and window, else 1, whose limbs and windows
/// but the lowest are zero.
fn nist_scalar(len: usize, top: u8) -> Vec<u8> {
    match extreme() {
        true => [vec![top], vec![0xff; len - 1]].concat(),
        false => [vec![0; len - 1], vec![1]].concat(),
    }
}

/// The NIST curves with their scalars' length and a top byte that keeps an
/// all-ones scalar below the order: P-521's order starts 0x01ff.
const NIST: [(usize, u8); 3] = [(32, 0x7f), (48, 0x7f), (66, 0x00)];

#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_ecdh() {
    use crate::agreement::*;

    for (algorithm, (len, top)) in [&ECDH_P256, &ECDH_P384, &ECDH_P521].into_iter().zip(NIST) {
        let mut peer = vec![1; len];
        peer[len - 1] = 2;
        let peer = PrivateKey::from_scalar(algorithm, &peer).unwrap();
        let peer = peer.public_key().as_ref().to_vec();
        let scalar = nist_scalar(len, top);
        traced(|| {
            let key = PrivateKey::from_scalar(algorithm, &scalar).unwrap();
            black_box(key.public_key());
            black_box(key.agree(&peer).is_ok());
        });
    }
}

// The fixed encoding only: DER's length depends on `r` and `s`, public once
// signed, but different between runs.
#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_ecdsa() {
    use crate::agreement::{ECDH_P256, ECDH_P384, ECDH_P521, PrivateKey};
    use crate::ecdsa::{KeyPair, sign::*};

    let curves = [
        (&ECDH_P256, &P256_SHA256_FIXED),
        (&ECDH_P384, &P384_SHA384_FIXED),
        (&ECDH_P521, &P521_SHA512_FIXED),
    ];
    for ((ecdh, algorithm), (len, top)) in curves.into_iter().zip(NIST) {
        let scalar = nist_scalar(len, top);
        let public = PrivateKey::from_scalar(ecdh, &scalar).unwrap();
        let public = public.public_key().as_ref().to_vec();
        traced(|| {
            let key = KeyPair::from_scalar_and_public_key(algorithm, &scalar, &public).unwrap();
            black_box(key.sign(&[1; 40]).unwrap());
        });
    }
}

#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_ed25519() {
    let s = bytes::<600>();
    traced(|| {
        let key = crate::ed25519::KeyPair::from_seed(&s[..32]).unwrap();
        black_box(key.sign(&s[..40]));
    });
}

// RSA's Montgomery products, and key generation's modular inverse and
// coprimality test, at RSA-2048's prime width: on all-ones operands in the
// extreme run, and on mostly zero limbs in the other, where the
// coprimality test's are not coprime. `high::rsa::ct_qemu_rsa` runs them
// on a key.
#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_bignum() {
    use crate::low::{bignum_coprime, bignum_modinv, mont_mul, mont_sqr};

    // An odd modulus m, -m^-1 mod 2^64, and x and y below it: 2^1024 - 1,
    // 1, 2^1024 - 3, and 2^1024 - 2; or 2^1023 + 1, 2^64 - 1, 5, and 15.
    // x and m are coprime, and x and y only in the extreme run.
    let (mut m, mut n0, mut x, mut y) = ([u64::MAX; 16], 1, [u64::MAX; 16], [u64::MAX; 16]);
    x[0] -= 2;
    y[0] -= 1;
    if !extreme() {
        (m, n0, x, y) = ([0; 16], u64::MAX, [0; 16], [0; 16]);
        m[0] = 1;
        m[15] = 1 << 63;
        x[0] = 5;
        y[0] = 15;
    }
    let (mut z, mut t) = ([0u64; 16], [0u64; 48]);
    traced(|| {
        mont_mul(&mut z, &x, &y, &m, n0);
        mont_sqr(&mut t[..16], &z, &m, n0);
        bignum_modinv(&mut z, &x, &m, &mut t);
        black_box(bignum_coprime(&x, &y, &mut t));
    });
    black_box(z);
}
