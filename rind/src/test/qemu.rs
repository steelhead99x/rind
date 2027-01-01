// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The harnesses `admin/ct-qemu` traces for the portable backend on i686, as
//! `binsec.rs`'s are BINSEC's: each runs one primitive's secret paths through
//! the public API on secrets from [`bytes`], which steer each branch-prone idiom one way in
//! one seed's run and the other way in the other's. Two runs trace alike
//! only where their public paths agree, so each region keeps its public
//! inputs fixed, and an outcome rind reveals by design, such as a tag check
//! or a key check, comes out the same in both, but for the verdicts a
//! harness contrasts on purpose, such as [`ct_qemu_compare_and_select`]'s,
//! which the region holds as a value and never branches on. ML-KEM, X-Wing,
//! ML-DSA, and RSA, whose public paths depend on more than their inputs,
//! keep their harnesses beside their internals.

#[cfg(target_os = "none")]
use alloc::vec::Vec;
use core::hint::black_box;

use crate::low::ct_qemu::{bytes, extreme, traced};

// A whole block, then a partial one, through each cipher's tail handling.
const MESSAGE: usize = 75;

#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_aes() {
    use crate::cipher::*;
    use crate::key_wrap::{AesKek, Kw, Kwp};

    let s = bytes::<600>();

    fn one<A: Algorithm>(key: &A::KeyBytes, s: &[u8; 600]) {
        traced(|| {
            let mut block: [u8; 16] = s[..16].try_into().unwrap();
            Aes::<A>::new(key).encrypt_block(&mut block);
            let ctr = AesCtr::<A, 32>::new(key);
            ctr.apply_keystream(
                CtrNonce::assume_unique_for_key([3; 16]),
                &mut s[..MESSAGE].to_vec(),
            )
            .unwrap();

            let mut msg = s[..MESSAGE].to_vec();
            let iv = CbcIv::assume_unpredictable([3; 16]);
            let encrypting = AesCbcEncryptingKey::<A>::new(key);
            encrypting.encrypt(iv, &mut msg).unwrap();
            let decrypting = AesCbcDecryptingKey::<A>::new(key);
            black_box(decrypting.decrypt(&[3; 16], &mut msg).is_ok());

            let kek = AesKek::<A, Kw>::new(key);
            let (mut wrapped, mut unwrapped) = ([0; 40], [0; 32]);
            kek.wrap_key(&s[..32], &mut wrapped).unwrap();
            black_box(kek.unwrap_key(&wrapped, &mut unwrapped).is_ok());
            let kek = AesKek::<A, Kwp>::new(key);
            let (mut wrapped, mut unwrapped) = ([0; 32], [0; 24]);
            kek.wrap_key(&s[..20], &mut wrapped).unwrap();
            black_box(kek.unwrap_key(&wrapped, &mut unwrapped).is_ok());
            // A key of one block or less is encrypted on its own, not wrapped.
            let (mut wrapped, mut unwrapped) = ([0; 16], [0; 8]);
            kek.wrap_key(&s[..5], &mut wrapped).unwrap();
            black_box(kek.unwrap_key(&wrapped, &mut unwrapped).is_ok());
        });
    }

    one::<Aes128>(&s[..16].try_into().unwrap(), &s);
    one::<Aes192>(&s[..24].try_into().unwrap(), &s);
    one::<Aes256>(&s[..32].try_into().unwrap(), &s);
}

// `aes_nohw` and `ghash_nohw`, sealing and opening.
#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_aes_gcm() {
    use crate::aead::*;

    let s = bytes::<600>();

    traced(|| seal_and_open(&Key::<Aes128Gcm>::new(&start(&s)), &s));
    traced(|| seal_and_open(&Key::<Aes192Gcm>::new(&start(&s)), &s));
    traced(|| seal_and_open(&Key::<Aes256Gcm>::new(&start(&s)), &s));
}

/// The first bytes of `s`, as a key's.
fn start<const N: usize>(s: &[u8]) -> [u8; N] {
    s[..N].try_into().unwrap()
}

/// Seals and opens a message with one part of associated data, and with two,
/// which take separate passes over the cipher and its hash.
fn seal_and_open<A: crate::aead::Algorithm>(key: &crate::aead::Key<A>, s: &[u8]) {
    for aad in [&[&[4; 21][..]][..], &[&[4; 5], &[4; 16]]] {
        let nonce = crate::aead::Nonce::assume_unique_for_key([2; 12]);
        let mut msg = s[..MESSAGE].to_vec();
        let tag = key
            .seal_in_place_separate_tag(nonce, aad, &mut msg)
            .unwrap();
        black_box(
            key.open_in_place_separate_tag(&[2; 12], aad, tag, &mut msg)
                .is_ok(),
        );
    }
}

// ChaCha20 alone, with Poly1305, with XChaCha20's HChaCha20, and as QUIC's
// header protection, with AES's.
#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_chacha20_poly1305() {
    use crate::aead::*;

    let s = bytes::<600>();

    traced(|| {
        let key = crate::cipher::ChaCha20::new(&s[..32].try_into().unwrap());
        key.apply_keystream(
            crate::cipher::ChaChaNonce::assume_unique_for_key([2; 12], 3),
            &mut s[..512 + MESSAGE].to_vec(),
        )
        .unwrap();

        seal_and_open(&Key::<ChaCha20Poly1305>::new(&start(&s)), &s);

        let key = RandomizedNonceKey::new(&s[..32].try_into().unwrap());
        let mut msg = s[..MESSAGE].to_vec();
        let nonce = key.seal_in_place_append_tag(&[&[4; 21]], &mut msg).unwrap();
        black_box(
            key.open_in_place(nonce.as_bytes(), &[&[4; 21]], &mut msg)
                .is_ok(),
        );

        fn mask<A: quic::QuicAlgorithm>(key: &quic::HeaderProtectionKey<A>) {
            black_box(key.mask(&[2; quic::SAMPLE_LEN]));
        }
        mask(&quic::HeaderProtectionKey::<Aes128Gcm>::new(&start(&s)));
        mask(&quic::HeaderProtectionKey::<Aes256Gcm>::new(&start(&s)));
        mask(&quic::HeaderProtectionKey::<ChaCha20Poly1305>::new(&start(
            &s,
        )));
    });
}

#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_digest() {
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
#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_hmac() {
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

#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_hkdf() {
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

#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_pbkdf2() {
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

#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_x25519() {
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

/// A scalar of `len` bytes below every NIST curve's order: the bytes `top`
/// followed by all ones in the extreme run, which carries through every limb
/// and window, else 1, whose limbs and windows but the lowest are zero.
fn nist_scalar(len: usize, top: [u8; 2]) -> Vec<u8> {
    match extreme() {
        true => [&top[..], &vec![0xff; len - 2]].concat(),
        false => [vec![0; len - 1], vec![1]].concat(),
    }
}

/// The NIST curves with their scalars' length and the top bytes that keep a
/// scalar of ones below the order: P-521's order starts 0x01ff.
const NIST: [(usize, [u8; 2]); 3] = [(32, [0x7f, 0xff]), (48, [0x7f, 0xff]), (66, [0x01, 0xfe])];

#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_ecdh() {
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
#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_ecdsa() {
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
            black_box(key.sign(&[1; 40]).unwrap().as_ref());
        });
    }
}

#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_ed25519() {
    let s = bytes::<600>();
    traced(|| {
        let key = crate::ed25519::KeyPair::from_seed(&start(&s));
        black_box(key.sign(&s[..40]).as_ref());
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

/// `mac` with one bit flipped: its first byte's in the extreme run and its
/// last's in the other, so a comparison that stops early stops elsewhere.
fn flipped(mac: &[u8]) -> Vec<u8> {
    let mut mac = mac.to_vec();
    let at = match extreme() {
        true => 0,
        false => mac.len() - 1,
    };
    mac[at] ^= 1;
    mac
}

// What unauthenticated input reaches, failing in both runs, but at a
// different place in each: opens and verifications whose tags differ at
// either end, a CBC padding whose length is bad and one whose bytes are, and
// unwraps of a key wrapped in the other mode, whose integrity check starts
// alike, and of a tampered one.
#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_failures() {
    use crate::aead::*;
    use crate::cipher::{self, AesCbcDecryptingKey};
    use crate::key_wrap::{AesKek, Kw, Kwp};
    use crate::{hmac, pbkdf2};

    let s = bytes::<600>();

    fn refuse<A: Algorithm>(key: &Key<A>, s: &[u8]) {
        for aad in [&[&[4; 21][..]][..], &[&[4; 5], &[4; 16]]] {
            let nonce = Nonce::assume_unique_for_key([2; 12]);
            let mut msg = s[..MESSAGE].to_vec();
            let tag = key.seal_in_place_separate_tag(nonce, aad, &mut msg);
            msg.extend(flipped(tag.unwrap().as_ref()));
            traced(|| assert!(key.open_in_place(&[2; 12], aad, &mut msg).is_err()));
        }
    }
    refuse(&Key::<Aes128Gcm>::new(&start(&s)), &s);
    refuse(&Key::<Aes256Gcm>::new(&start(&s)), &s);
    refuse(&Key::<ChaCha20Poly1305>::new(&start(&s)), &s);

    for (key, mode) in [(&s[..16], 0u8), (&s[..24], 1u8), (&s[..32], 2u8)] {
        // One block, under a zero IV.
        let mut bad = match extreme() {
            true => [0; 16],
            false => [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 5, 6, 5, 5],
        };
        macro_rules! typed {
            ($a:ty, $key:expr) => {{
                let key = $key;
                cipher::Aes::<$a>::new(key).encrypt_block(&mut bad);
                traced(|| {
                    let decrypting = AesCbcDecryptingKey::<$a>::new(key);
                    assert!(decrypting.decrypt(&[0; 16], &mut bad).is_err());
                });
                let kw = AesKek::<$a, Kw>::new(key);
                let kwp = AesKek::<$a, Kwp>::new(key);
                let (mut kw_wrapped, mut kwp_wrapped) = ([0; 32], [0; 32]);
                kw.wrap_key(&s[..24], &mut kw_wrapped).unwrap();
                kwp.wrap_key(&s[..24], &mut kwp_wrapped).unwrap();
                let mut kw_tampered = kw_wrapped;
                kw_tampered[16] ^= 1;
                let mut kwp_tampered = kwp_wrapped;
                kwp_tampered[16] ^= 1;
                let kw_input = if extreme() { kwp_wrapped } else { kw_tampered };
                let kwp_input = if extreme() { kw_wrapped } else { kwp_tampered };
                let mut unwrapped = [0; 24];
                traced(|| assert!(kw.unwrap_key(&kw_input, &mut unwrapped).is_err()));
                let mut unwrapped = [0; 24];
                traced(|| assert!(kwp.unwrap_key(&kwp_input, &mut unwrapped).is_err()));
            }};
        }
        match mode {
            0 => typed!(cipher::Aes128, key[..16].try_into().unwrap()),
            1 => typed!(cipher::Aes192, key[..24].try_into().unwrap()),
            _ => typed!(cipher::Aes256, key[..32].try_into().unwrap()),
        }
    }

    let key = hmac::Key::new(&hmac::HMAC_SHA256, &s[..32]);
    let tag = flipped(hmac::sign(&key, &s[..150]).as_ref());
    traced(|| assert!(hmac::verify(&key, &s[..150], &tag).is_err()));

    let iterations = core::num::NonZeroU32::new(1).unwrap();
    let secret = pbkdf2::Secret::new(&pbkdf2::PBKDF2_HMAC_SHA256, &s[..20]);
    let mut derived = [0; 40];
    secret.derive(iterations, &[2; 16], &mut derived).unwrap();
    let derived = flipped(&derived);
    traced(|| assert!(secret.verify(iterations, &[2; 16], &derived).is_err()));
}

// Sealing in pieces, which start and end inside a block, and GCM's IVs of
// other lengths, which it hashes, and shorter tags.
#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_aead_pieces() {
    use crate::aead::*;

    let s = bytes::<600>();

    fn seal<A: Algorithm>(key: &Key<A>, s: &[u8; 600]) {
        let nonce = Nonce::assume_unique_for_key([2; 12]);
        let mut sealer = Sealer::new(key, nonce, &[&[4; 5], &[4; 16]]).unwrap();
        let mut msg = *s;
        let mut rest = &mut msg[..];
        for len in [1, 7, 16, 33, 300, 243] {
            let (piece, after) = rest.split_at_mut(len);
            sealer.update(piece).unwrap();
            rest = after;
        }
        black_box(sealer.finish().as_ref());
        black_box(msg);
    }
    traced(|| seal(&Key::<Aes128Gcm>::new(&start(&s)), &s));
    traced(|| seal(&Key::<Aes192Gcm>::new(&start(&s)), &s));
    traced(|| seal(&Key::<Aes256Gcm>::new(&start(&s)), &s));
    traced(|| seal(&Key::<ChaCha20Poly1305>::new(&start(&s)), &s));

    fn any_iv<A: gcm::AesGcmAlgorithm>(key: &A::KeyBytes, s: &[u8]) {
        use gcm::{Iv, Key, TagLength};

        for (iv, tag_len) in [
            (&[2; 12][..], TagLength::Truncated96),
            (&[2; 20], TagLength::Full),
            (&[2; 8], TagLength::Truncated32),
        ] {
            let key = Key::<A>::new(key, tag_len);
            for aad in [&[&[4; 21][..]][..], &[&[4; 5], &[4; 16]]] {
                let unique = Iv::assume_unique_for_key(iv).unwrap();
                let mut msg = s[..MESSAGE].to_vec();
                key.seal_in_place_append_tag(unique, aad, &mut msg).unwrap();
                black_box(key.open_in_place(iv, aad, &mut msg).is_ok());
            }
        }
    }
    traced(|| any_iv::<Aes128Gcm>(&start(&s), &s));
    traced(|| any_iv::<Aes192Gcm>(&start(&s), &s));
    traced(|| any_iv::<Aes256Gcm>(&start(&s), &s));
}

// Digests and HMACs of input in pieces, and contexts used again.
#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_streaming() {
    use crate::{digest, hmac};

    let s = bytes::<600>();

    traced(|| {
        for algorithm in [
            &digest::legacy::MD5,
            &digest::legacy::SHA1,
            &digest::SHA256,
            &digest::SHA384,
            &digest::SHA512,
            &digest::SHA512_256,
            &digest::SHA3_256,
            &digest::SHA3_384,
            &digest::SHA3_512,
        ] {
            let mut context = digest::Context::new(algorithm);
            for piece in s.chunks(31) {
                context.update(piece);
            }
            black_box(context.finish_reset());
            context.update(&s[..40]);
            black_box(context.clone().finish());
        }
        for algorithm in [
            &hmac::legacy::HMAC_SHA1,
            &hmac::HMAC_SHA256,
            &hmac::HMAC_SHA384,
            &hmac::HMAC_SHA512,
        ] {
            let key = hmac::Key::new(algorithm, &s[..32]);
            let mut context = hmac::Context::with_key(&key.clone());
            for piece in s.chunks(31) {
                context.update(piece);
            }
            black_box(context.sign_reset());
            context.update(&s[..40]);
            black_box(context.clone().sign());
        }
    });
}

// Legacy SHA-1, and each kind of key HKDF expands into.
#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_hkdf_keys() {
    use core::marker::PhantomData;

    use crate::hkdf::*;
    use crate::{aead, hmac};

    let s = bytes::<600>();

    traced(|| {
        for algorithm in [&legacy::HKDF_SHA1, &HKDF_SHA256, &HKDF_SHA384, &HKDF_SHA512] {
            let prk = Salt::new(algorithm, &s[..32]).extract(&s[32..64]);
            let prk = prk.expand(&[b"info", b"parts"], algorithm);
            black_box(prk.expand(&[b"info"], PhantomData::<aead::Key<aead::Aes128Gcm>>));
            black_box(prk.expand(&[b"info"], PhantomData::<aead::Key<aead::ChaCha20Poly1305>>));
            black_box(prk.expand(&[b"info"], PhantomData::<aead::RandomizedNonceKey>));
            black_box(prk.expand(
                &[b"info"],
                PhantomData::<aead::quic::HeaderProtectionKey<aead::Aes256Gcm>>,
            ));
            black_box(prk.expand(&[b"info"], &hmac::HMAC_SHA384));
        }
    });
}

// Key agreement's keys, generated, and through each encoding.
#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_agreement_keys() {
    use crate::agreement::*;

    let s = bytes::<32>();
    let [p256, p384, p521] = NIST.map(|(len, top)| nist_scalar(len, top));
    for (algorithm, scalar) in [
        (&X25519, &s[..]),
        (&ECDH_P256, &p256),
        (&ECDH_P384, &p384),
        (&ECDH_P521, &p521),
    ] {
        traced(|| {
            let key = PrivateKey::from_scalar(algorithm, scalar).unwrap();
            black_box(key.to_scalar());
            let der = key.to_pkcs8();
            black_box(PrivateKey::from_pkcs8(algorithm, der.as_ref()).unwrap());
            black_box(PrivateKey::generate(algorithm).unwrap());
        });
    }

    let signing = [
        &crate::ecdsa::sign::P256_SHA256_FIXED,
        &crate::ecdsa::sign::P384_SHA384_FIXED,
        &crate::ecdsa::sign::P521_SHA512_FIXED,
    ];
    for ((algorithm, signing), scalar) in [&ECDH_P256, &ECDH_P384, &ECDH_P521]
        .into_iter()
        .zip(signing)
        .zip([&p256, &p384, &p521])
    {
        let public = PrivateKey::from_scalar(algorithm, scalar).unwrap();
        let public = public.public_key().as_ref().to_vec();
        let key = crate::ecdsa::KeyPair::from_scalar_and_public_key(signing, scalar, &public);
        let sec1 = key.unwrap().to_sec1();
        traced(|| black_box(PrivateKey::from_sec1(algorithm, sec1.as_ref()).unwrap()));
    }
}

// ECDSA's keys, generated, and through each encoding, and signing a secret
// message's digest, by each hash, of the curve's strength or another.
#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_ecdsa_keys() {
    use crate::agreement::{ECDH_P256, ECDH_P384, ECDH_P521, PrivateKey};
    use crate::digest::{SHA256, SHA384, SHA512, digest};
    use crate::ecdsa::{KeyPair, sign::*};

    let curves = [
        (
            &ECDH_P256,
            [&P256_SHA256_FIXED, &P256_SHA384_FIXED, &P256_SHA512_FIXED],
        ),
        (
            &ECDH_P384,
            [&P384_SHA256_FIXED, &P384_SHA384_FIXED, &P384_SHA512_FIXED],
        ),
        (
            &ECDH_P521,
            [&P521_SHA256_FIXED, &P521_SHA384_FIXED, &P521_SHA512_FIXED],
        ),
    ];
    let message = bytes::<40>();
    for ((ecdh, algorithms), (len, top)) in curves.into_iter().zip(NIST) {
        let scalar = nist_scalar(len, top);
        let public = PrivateKey::from_scalar(ecdh, &scalar).unwrap();
        let public = public.public_key().as_ref().to_vec();
        for (algorithm, hash) in algorithms.into_iter().zip([&SHA256, &SHA384, &SHA512]) {
            traced(|| {
                let key = KeyPair::from_scalar_and_public_key(algorithm, &scalar, &public).unwrap();
                let digest = digest(hash, &message);
                black_box(key.sign_digest(&digest).unwrap().as_ref());
            });
        }
        traced(|| {
            let [algorithm, ..] = algorithms;
            let key = KeyPair::from_scalar_and_public_key(algorithm, &scalar, &public).unwrap();
            black_box(key.to_scalar());
            let (pkcs8, sec1) = (key.to_pkcs8(), key.to_sec1());
            black_box(KeyPair::from_pkcs8(algorithm, pkcs8.as_ref()).unwrap());
            black_box(KeyPair::from_sec1(algorithm, sec1.as_ref()).unwrap());
            black_box(crate::KeyPair::from_pkcs8(pkcs8.as_ref()).unwrap());
            black_box(KeyPair::generate(algorithm).unwrap());
        });
    }
}

#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_ed25519_keys() {
    use crate::ed25519::KeyPair;

    let s = bytes::<600>();
    traced(|| {
        let key = KeyPair::from_seed(&start(&s));
        black_box(key.to_seed());
        let (v2, v1) = (key.to_pkcs8(), key.to_pkcs8v1());
        black_box(KeyPair::from_pkcs8(v2.as_ref()).unwrap());
        black_box(KeyPair::from_pkcs8(v1.as_ref()).unwrap());
        black_box(crate::KeyPair::from_pkcs8(v2.as_ref()).unwrap());
        black_box(KeyPair::generate().unwrap());
    });
}

// HPKE: a DHKEM's keys derived and loaded, and both sides of an exchange
// with each KEM, KDF, and AEAD. An ML-KEM key's seed fixes `d`, which its
// public matrix comes from, and takes `z` from the secret, and
// `mid::xwing::ct_qemu_xwing` traces X-Wing.
#[cfg_attr(not(target_os = "none"), test)]
#[cfg_attr(not(target_os = "none"), ignore = "admin/ct-qemu runs it under qemu")]
pub(crate) fn ct_qemu_hpke() {
    use crate::hpke::*;

    let s = bytes::<64>();
    let [p256, p384, p521] = NIST.map(|(len, top)| nist_scalar(len, top));
    let mut seed = [0x5a; 64];
    seed[32..].copy_from_slice(&s[..32]);

    let check = |kem: &'static Kem, bytes: &[u8], suite: Suite| {
        let peer = PrivateKey::from_bytes(kem, &[&[0], &[1; 65][..bytes.len() - 1]].concat());
        let peer = peer.unwrap();
        traced(|| {
            let (enc, mut sender) = Sender::new(suite, peer.public_key(), b"info").unwrap();
            let mut msg = s[..40].to_vec();
            sender.seal_in_place_append_tag(b"aad", &mut msg).unwrap();
            drop(black_box((enc, msg)));

            let key = PrivateKey::from_bytes(kem, bytes).unwrap();
            black_box(key.to_bytes());
            let (enc, mut sender) = Sender::new(suite, key.public_key(), b"info").unwrap();
            let mut msg = s[..40].to_vec();
            sender.seal_in_place_append_tag(b"aad", &mut msg).unwrap();
            let mut recipient = Recipient::new(suite, &key, &enc, b"info").unwrap();
            recipient.open_in_place(b"aad", &mut msg).unwrap();
            let mut detached = s[..40].to_vec();
            let tag = sender
                .seal_in_place_separate_tag(b"aad", &mut detached)
                .unwrap();
            recipient
                .open_in_place_separate_tag(b"aad", tag, &mut detached)
                .unwrap();
            drop(black_box(detached));
            let mut out = [0; 80];
            recipient.export(b"context", &mut out).unwrap();

            let (enc, sender) = Exporter::sender(suite.kdf, key.public_key(), b"info").unwrap();
            sender.export(b"context", &mut out).unwrap();
            let recipient = Exporter::recipient(suite.kdf, &key, &enc, b"info").unwrap();
            recipient.export(b"context", &mut out).unwrap();
        });
    };
    let suite = |kdf, aead| Suite { kdf, aead };
    let sha256 = suite(&HKDF_SHA256, &AES_128_GCM);
    let sha384 = suite(&HKDF_SHA384, &AES_256_GCM);
    let sha512 = suite(&HKDF_SHA512, &CHACHA20_POLY1305);
    check(&DHKEM_X25519_HKDF_SHA256, &s[..32], sha256);
    check(&DHKEM_P256_HKDF_SHA256, &p256, sha256);
    check(&DHKEM_P384_HKDF_SHA384, &p384, sha384);
    check(&DHKEM_P521_HKDF_SHA512, &p521, sha512);
    check(&ML_KEM_512, &seed, sha256);
    check(&ML_KEM_768, &seed, sha384);
    check(&ML_KEM_1024, &seed, sha512);

    // Neither run rejects a NIST candidate, which the outcome would show.
    for kem in [
        &DHKEM_X25519_HKDF_SHA256,
        &DHKEM_P256_HKDF_SHA256,
        &DHKEM_P384_HKDF_SHA384,
        &DHKEM_P521_HKDF_SHA512,
    ] {
        traced(|| black_box(PrivateKey::derive(kem, &s).unwrap()));
    }
}
