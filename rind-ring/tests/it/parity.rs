// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Differential API-parity tests comparing `rind-ring` directly against `ring`:
//! key/buffer/length error paths, streaming contexts, trait impls, `Debug`
//! formatting, and cross-crate interoperability.

// `ring` does not build for wasm.
#![cfg(not(target_family = "wasm"))]

use core::fmt::Debug;
use core::num::NonZeroU32;

use rind_ring as ours;
use ring as theirs;

macro_rules! both {
    (|$c:ident| $body:expr) => {{
        let ours = {
            use rind_ring as $c;
            $body
        };
        let theirs = {
            use ring as $c;
            $body
        };
        (ours, theirs)
    }};
}

fn assert_send_sync<T: Send + Sync>() {}
fn assert_send_sync_val<T: Send + Sync>(_: &T) {}
fn assert_copy_clone<T: Copy + Clone>() {}
fn assert_eq_clone<T: Eq + PartialEq + Clone>() {}
fn assert_partial_eq<T: PartialEq>() {}

#[track_caller]
fn same_debug(ours: &dyn Debug, theirs: &dyn Debug) {
    assert_eq!(format!("{ours:?}"), format!("{theirs:?}"));
}

#[test]
fn aead_api_parity() {
    macro_rules! counter {
        ($c:ident) => {{
            struct Counter {
                n: u64,
                limit: u64,
            }
            impl $c::aead::NonceSequence for Counter {
                fn advance(&mut self) -> Result<$c::aead::Nonce, $c::error::Unspecified> {
                    if self.n >= self.limit {
                        return Err($c::error::Unspecified);
                    }
                    self.n += 1;
                    let mut nonce = [0u8; 12];
                    nonce[4..].copy_from_slice(&self.n.to_be_bytes());
                    Ok($c::aead::Nonce::assume_unique_for_key(nonce))
                }
            }
            |limit| Counter { n: 0, limit }
        }};
    }

    // Wrong key lengths & Nonce::try_assume_unique_for_key lengths.
    let (o, t) = both!(|c| {
        let mut key_ok = Vec::new();
        for alg in [
            &c::aead::AES_128_GCM,
            &c::aead::AES_256_GCM,
            &c::aead::CHACHA20_POLY1305,
        ] {
            let k = alg.key_len();
            for len in [0, 1, k / 2, k - 1, k, k + 1, k * 2] {
                key_ok.push(c::aead::UnboundKey::new(alg, &vec![7u8; len]).is_ok());
            }
        }
        let nonce_ok: Vec<bool> = [0, 1, 6, 11, 12, 13, 16, 24]
            .into_iter()
            .map(|len| c::aead::Nonce::try_assume_unique_for_key(&vec![3u8; len]).is_ok())
            .collect();
        (key_ok, nonce_ok)
    });
    assert_eq!(o, t);

    // BoundKey (SealingKey / OpeningKey) + exhaustion + LessSafeKey operations
    // (append, separate tag, open_in_place, open_in_place_separate_tag,
    // open_within across prefix lengths, clone).
    let (o, t) = both!(|c| {
        use c::aead::BoundKey as _;

        let mut results = Vec::new();
        for alg in [
            &c::aead::AES_128_GCM,
            &c::aead::AES_256_GCM,
            &c::aead::CHACHA20_POLY1305,
        ] {
            let raw = vec![0x42u8; alg.key_len()];
            let mut sealer = c::aead::SealingKey::new(
                c::aead::UnboundKey::new(alg, &raw).unwrap(),
                counter!(c)(2),
            );
            let mut opener = c::aead::OpeningKey::new(
                c::aead::UnboundKey::new(alg, &raw).unwrap(),
                counter!(c)(2),
            );
            let aad = c::aead::Aad::from(b"header");
            let msg = b"aead differential payload";

            let mut buf = msg.to_vec();
            sealer.seal_in_place_append_tag(aad, &mut buf).unwrap();
            let sealed_1 = buf.clone();
            let opened_1 = opener.open_in_place(aad, &mut buf).unwrap().to_vec();

            let mut buf2 = msg.to_vec();
            let tag2 = sealer.seal_in_place_separate_tag(aad, &mut buf2).unwrap();
            let mut with_prefix = [b"12345".as_slice(), &buf2, tag2.as_ref()].concat();
            let opened_2 = opener
                .open_within(aad, &mut with_prefix, 5..)
                .unwrap()
                .to_vec();

            // Exhausted NonceSequence must fail.
            let mut extra = msg.to_vec();
            let exhausted_seal = sealer.seal_in_place_append_tag(aad, &mut extra).is_ok();
            let exhausted_open = opener.open_in_place(aad, &mut extra).is_ok();

            // LessSafeKey clone, separate tag, open_in_place_separate_tag, open_within.
            let lsk = c::aead::LessSafeKey::new(c::aead::UnboundKey::new(alg, &raw).unwrap());
            let cloned = lsk.clone();
            let nonce = || c::aead::Nonce::assume_unique_for_key([0x11; 12]);
            let mut ct = msg.to_vec();
            let tag = lsk
                .seal_in_place_separate_tag(nonce(), aad, &mut ct)
                .unwrap();
            let tag_from_slice = c::aead::Tag::try_from(tag.as_ref()).unwrap();
            let tag_from_arr = c::aead::Tag::from(<[u8; 16]>::try_from(tag.as_ref()).unwrap());
            assert_eq!(tag_from_slice.as_ref(), tag_from_arr.as_ref());
            assert!(c::aead::Tag::try_from(&[0u8; 15][..]).is_err());

            let mut shifted = [b"abcd".as_slice(), &ct].concat();
            let sep_opened = cloned
                .open_in_place_separate_tag(nonce(), aad, tag_from_slice, &mut shifted, 4..)
                .unwrap()
                .to_vec();

            let mut prefix_ok = Vec::new();
            for prefix_len in [0usize, 1, 5, 16, 65] {
                let mut combined = vec![0xaa; prefix_len];
                combined.extend_from_slice(&ct);
                combined.extend_from_slice(tag.as_ref());
                let pt = cloned
                    .open_within(nonce(), aad, &mut combined, prefix_len..)
                    .unwrap()
                    .to_vec();
                prefix_ok.push(pt == msg);
            }

            results.push((
                sealed_1,
                opened_1,
                opened_2,
                exhausted_seal,
                exhausted_open,
                sep_opened,
                prefix_ok,
            ));
        }
        results
    });
    assert_eq!(o, t);

    // Traits & exact Debug output.
    assert_send_sync::<ours::aead::Aad<&[u8]>>();
    assert_copy_clone::<ours::aead::Aad<&[u8]>>();
    assert_eq_clone::<ours::aead::Aad<Vec<u8>>>();
    assert_send_sync::<ours::aead::Nonce>();
    assert_send_sync::<ours::aead::Tag>();
    assert_copy_clone::<ours::aead::Tag>();
    assert_send_sync::<ours::aead::LessSafeKey>();
    assert_send_sync::<ours::aead::UnboundKey>();
    same_debug(
        &ours::aead::Aad::from(&[1u8, 2, 3][..]),
        &theirs::aead::Aad::from(&[1u8, 2, 3][..]),
    );
    let o_uk = ours::aead::UnboundKey::new(&ours::aead::AES_256_GCM, &[0; 32]).unwrap();
    let t_uk = theirs::aead::UnboundKey::new(&theirs::aead::AES_256_GCM, &[0; 32]).unwrap();
    same_debug(&o_uk, &t_uk);
    same_debug(
        &ours::aead::LessSafeKey::new(o_uk),
        &theirs::aead::LessSafeKey::new(t_uk),
    );
    use ours::aead::BoundKey as _;
    use theirs::aead::BoundKey as _;

    let o_sk = ours::aead::SealingKey::new(
        ours::aead::UnboundKey::new(&ours::aead::AES_128_GCM, &[0; 16]).unwrap(),
        counter!(ours)(1),
    );
    let t_sk = theirs::aead::SealingKey::new(
        theirs::aead::UnboundKey::new(&theirs::aead::AES_128_GCM, &[0; 16]).unwrap(),
        counter!(theirs)(1),
    );
    assert_send_sync_val(&o_sk);
    same_debug(&o_sk, &t_sk);
    let o_ok = ours::aead::OpeningKey::new(
        ours::aead::UnboundKey::new(&ours::aead::CHACHA20_POLY1305, &[0; 32]).unwrap(),
        counter!(ours)(1),
    );
    let t_ok = theirs::aead::OpeningKey::new(
        theirs::aead::UnboundKey::new(&theirs::aead::CHACHA20_POLY1305, &[0; 32]).unwrap(),
        counter!(theirs)(1),
    );
    assert_send_sync_val(&o_ok);
    same_debug(&o_ok, &t_ok);
}

/// Opening leaves the whole buffer as ring leaves it, wherever the ciphertext
/// starts. A forged tag zeroes the plaintext's place, at the front.
#[test]
fn aead_open_leaves_the_buffer_as_ring_does() {
    let results = both!(|c| {
        use c::aead::{Aad, LessSafeKey, Nonce, Tag, UnboundKey};
        let mut results = Vec::new();
        for alg in [
            &c::aead::AES_128_GCM,
            &c::aead::AES_256_GCM,
            &c::aead::CHACHA20_POLY1305,
        ] {
            let raw = vec![0x42u8; alg.key_len()];
            let key = LessSafeKey::new(UnboundKey::new(alg, &raw).unwrap());
            let nonce = || Nonce::assume_unique_for_key([0x11; 12]);
            for (len, start) in [(0usize, 5usize), (1, 1), (9, 0), (9, 3), (9, 40), (70, 16)] {
                let mut sealed = vec![0x5a; len];
                let tag = key
                    .seal_in_place_separate_tag(nonce(), Aad::empty(), &mut sealed)
                    .unwrap();
                let mut forged = <[u8; 16]>::try_from(tag.as_ref()).unwrap();
                forged[15] ^= 1;
                let mut buffer = vec![0xcc; start];
                buffer.extend_from_slice(&sealed);

                // Opened, the plaintext then what ring leaves after it.
                let opened = &mut buffer.clone();
                key.open_in_place_separate_tag(
                    nonce(),
                    Aad::empty(),
                    Tag::try_from(tag.as_ref()).unwrap(),
                    opened,
                    start..,
                )
                .unwrap();
                results.push((alg.key_len(), len, start, opened.clone()));

                let mut separate = buffer.clone();
                key.open_in_place_separate_tag(
                    nonce(),
                    Aad::empty(),
                    Tag::from(forged),
                    &mut separate,
                    start..,
                )
                .unwrap_err();
                assert_eq!(separate[..len], vec![0; len]);
                results.push((alg.key_len(), len, start, separate));

                buffer.extend_from_slice(&forged);
                key.open_within(nonce(), Aad::empty(), &mut buffer, start..)
                    .unwrap_err();
                assert_eq!(buffer[..len], vec![0; len]);
                results.push((alg.key_len(), len, start, buffer));
            }
        }
        results
    });
    for (ours, theirs) in results.0.iter().zip(&results.1) {
        assert_eq!(ours, theirs);
    }
}

#[test]
fn quic_api_parity() {
    let (o, t) = both!(|c| {
        let mut out = Vec::new();
        for alg in [
            &c::aead::quic::AES_128,
            &c::aead::quic::AES_256,
            &c::aead::quic::CHACHA20,
        ] {
            let k = alg.key_len();
            let key_ok: Vec<bool> = [0, k - 1, k, k + 1]
                .into_iter()
                .map(|len| c::aead::quic::HeaderProtectionKey::new(alg, &vec![5u8; len]).is_ok())
                .collect();
            let hp = c::aead::quic::HeaderProtectionKey::new(alg, &vec![5u8; k]).unwrap();
            let masks: Vec<Option<[u8; 5]>> = [0, 15, 16, 17]
                .into_iter()
                .map(|len| hp.new_mask(&vec![0x5a; len]).ok())
                .collect();
            out.push((key_ok, masks));
        }
        out
    });
    assert_eq!(o, t);
}

#[test]
fn agreement_api_parity() {
    let o_rng = ours::rand::SystemRandom::new();
    let t_rng = theirs::rand::SystemRandom::new();

    for (o_alg, t_alg) in [
        (&ours::agreement::X25519, &theirs::agreement::X25519),
        (&ours::agreement::ECDH_P256, &theirs::agreement::ECDH_P256),
        (&ours::agreement::ECDH_P384, &theirs::agreement::ECDH_P384),
    ] {
        // Cross-crate round-trip + EphemeralPrivateKey::algorithm() + Debug/traits.
        let o_priv = ours::agreement::EphemeralPrivateKey::generate(o_alg, &o_rng).unwrap();
        let t_priv = theirs::agreement::EphemeralPrivateKey::generate(t_alg, &t_rng).unwrap();
        assert_eq!(o_priv.algorithm(), o_alg);
        same_debug(&o_priv, &t_priv);
        let o_pub = o_priv.compute_public_key().unwrap();
        let t_pub = t_priv.compute_public_key().unwrap();
        let _ = o_pub.clone();

        let secret_a = ours::agreement::agree_ephemeral(
            o_priv,
            &ours::agreement::UnparsedPublicKey::new(o_alg, t_pub.as_ref()),
            |s| s.to_vec(),
        )
        .unwrap();
        let secret_b = theirs::agreement::agree_ephemeral(
            t_priv,
            &theirs::agreement::UnparsedPublicKey::new(t_alg, o_pub.as_ref()),
            |s| s.to_vec(),
        )
        .unwrap();
        assert_eq!(secret_a, secret_b);

        // Bad peer public keys: both refuse and neither calls the KDF closure.
        let mut bad_keys: Vec<Vec<u8>> = vec![
            vec![],
            vec![0x00; 32],
            vec![0x01; 65],
            vec![0x02; 33],
            vec![0x03; 49],
            vec![0x04; 64],
            vec![0x05; 65],
            vec![0xff; 97],
        ];
        // Valid uncompressed point with flipped last byte (off-curve) for NIST curves.
        if o_pub.as_ref().len() > 32 {
            let mut off = o_pub.as_ref().to_vec();
            *off.last_mut().unwrap() ^= 1;
            bad_keys.push(off);
        }
        for bad in &bad_keys {
            let o_priv = ours::agreement::EphemeralPrivateKey::generate(o_alg, &o_rng).unwrap();
            let t_priv = theirs::agreement::EphemeralPrivateKey::generate(t_alg, &t_rng).unwrap();
            let mut o_called = false;
            let mut t_called = false;
            let o_res = ours::agreement::agree_ephemeral(
                o_priv,
                &ours::agreement::UnparsedPublicKey::new(o_alg, bad),
                |_| o_called = true,
            );
            let t_res = theirs::agreement::agree_ephemeral(
                t_priv,
                &theirs::agreement::UnparsedPublicKey::new(t_alg, bad),
                |_| t_called = true,
            );
            assert_eq!(o_res.is_ok(), t_res.is_ok(), "{o_alg:?} {bad:02x?}");
            assert_eq!(o_called, t_called);
            assert!(o_res.is_err());
            assert!(!o_called);
        }
    }

    // Mismatched algorithm between private key and peer UnparsedPublicKey.
    let o_priv =
        ours::agreement::EphemeralPrivateKey::generate(&ours::agreement::X25519, &o_rng).unwrap();
    let t_priv =
        theirs::agreement::EphemeralPrivateKey::generate(&theirs::agreement::X25519, &t_rng)
            .unwrap();
    let o_err = ours::agreement::agree_ephemeral(
        o_priv,
        &ours::agreement::UnparsedPublicKey::new(&ours::agreement::ECDH_P256, [4u8; 65]),
        |_| {},
    );
    let t_err = theirs::agreement::agree_ephemeral(
        t_priv,
        &theirs::agreement::UnparsedPublicKey::new(&theirs::agreement::ECDH_P256, [4u8; 65]),
        |_| {},
    );
    assert_eq!(o_err.is_ok(), t_err.is_ok());
    assert!(o_err.is_err());

    assert_send_sync::<ours::agreement::EphemeralPrivateKey>();
    assert_send_sync::<ours::agreement::PublicKey>();
    assert_copy_clone::<ours::agreement::UnparsedPublicKey<&[u8]>>();
    assert_send_sync::<ours::agreement::UnparsedPublicKey<&[u8]>>();
    assert_send_sync::<ours::agreement::UnparsedPublicKey<Vec<u8>>>();
    let o_upk = ours::agreement::UnparsedPublicKey::new(&ours::agreement::X25519, &[1u8, 2, 3][..]);
    let t_upk =
        theirs::agreement::UnparsedPublicKey::new(&theirs::agreement::X25519, &[1u8, 2, 3][..]);
    assert_eq!(o_upk.as_ref(), t_upk.as_ref());
    same_debug(&o_upk, &t_upk);
}

#[allow(deprecated)]
#[test]
fn constant_time_api_parity() {
    for len in [0usize, 1, 2, 15, 16, 32, 64] {
        let a: Vec<u8> = (0..len).map(|i| i as u8).collect();
        let (o, t) = both!(|c| c::constant_time::verify_slices_are_equal(&a, &a).is_ok());
        assert_eq!((o, t), (true, true));
        let longer = [a.as_slice(), &[0]].concat();
        let (o, t) = both!(|c| (
            c::constant_time::verify_slices_are_equal(&a, &longer).is_ok(),
            c::constant_time::verify_slices_are_equal(&longer, &a).is_ok(),
        ));
        assert_eq!(o, t);
        assert_eq!(o, (false, false));

        for byte in 0..len {
            let mut b = a.clone();
            b[byte] ^= 1 << (byte % 8);
            let (o, t) = both!(|c| (
                c::constant_time::verify_slices_are_equal(&a, &b).is_ok(),
                c::constant_time::verify_slices_are_equal(&b, &a).is_ok(),
            ));
            assert_eq!(o, t);
            assert_eq!(o, (false, false));
        }
    }
}

#[test]
fn digest_api_parity() {
    let data: Vec<u8> = (0..300u16).map(|i| (i * 37) as u8).collect();
    let (o, t) = both!(|c| {
        let mut out = Vec::new();
        for alg in [
            &c::digest::SHA1_FOR_LEGACY_USE_ONLY,
            &c::digest::SHA256,
            &c::digest::SHA384,
            &c::digest::SHA512,
            &c::digest::SHA512_256,
        ] {
            let one_shot = c::digest::digest(alg, &data);
            let mut ctx = c::digest::Context::new(alg);
            ctx.update(b"");
            ctx.update(&data[..63]);
            let mut cloned = ctx.clone();
            ctx.update(&data[63..129]);
            ctx.update(&data[129..]);
            cloned.update(&data[63..]);
            let d1 = ctx.finish();
            let d2 = cloned.finish();
            out.push((
                format!("{alg:?}"),
                format!("{one_shot:?}"),
                one_shot.as_ref().to_vec(),
                d1.as_ref().to_vec(),
                d2.as_ref().to_vec(),
            ));
        }
        out
    });
    assert_eq!(o, t);
}

#[test]
fn hmac_hkdf_pbkdf2_api_parity() {
    // HMAC: Key::new across lengths, Context::update/clone/sign, verify errors, Debug.
    let (o, t) = both!(|c| {
        let mut out = Vec::new();
        for alg in [
            c::hmac::HMAC_SHA1_FOR_LEGACY_USE_ONLY,
            c::hmac::HMAC_SHA256,
            c::hmac::HMAC_SHA384,
            c::hmac::HMAC_SHA512,
        ] {
            for klen in [0usize, 1, 32, 64, 128, 150] {
                let key = c::hmac::Key::new(alg, &vec![0x36u8; klen]);
                let tag = c::hmac::sign(&key, b"hello world");
                let mut ctx = c::hmac::Context::with_key(&key);
                ctx.update(b"hello ");
                let mut cloned = ctx.clone();
                ctx.update(b"world");
                cloned.update(b"world");
                let mut bad_tag = tag.as_ref().to_vec();
                bad_tag[0] ^= 1;
                out.push((
                    format!("{key:?}"),
                    format!("{ctx:?}"),
                    tag.as_ref().to_vec(),
                    ctx.sign().as_ref().to_vec(),
                    cloned.sign().as_ref().to_vec(),
                    c::hmac::verify(&key, b"hello world", tag.as_ref()).is_ok(),
                    c::hmac::verify(&key, b"hello worle", tag.as_ref()).is_ok(),
                    c::hmac::verify(&key, b"hello world", &bad_tag).is_ok(),
                    c::hmac::verify(&key, b"hello world", &bad_tag[..bad_tag.len() - 1]).is_ok(),
                ));
            }
        }
        out
    });
    assert_eq!(o, t);

    // HKDF: Okm::fill wrong buffer len, Okm::len(), 0-length OKM, exact
    // 255*hash_len & +1, Prk::new_less_safe with key > hash_len, custom KeyType.
    struct Len(usize);
    impl ours::hkdf::KeyType for Len {
        fn len(&self) -> usize {
            self.0
        }
    }
    impl theirs::hkdf::KeyType for Len {
        fn len(&self) -> usize {
            self.0
        }
    }
    let (o, t) = both!(|c| {
        let mut out = Vec::new();
        for (alg, hash_len) in [
            (c::hkdf::HKDF_SHA1_FOR_LEGACY_USE_ONLY, 20usize),
            (c::hkdf::HKDF_SHA256, 32),
            (c::hkdf::HKDF_SHA384, 48),
            (c::hkdf::HKDF_SHA512, 64),
        ] {
            let prk = c::hkdf::Salt::new(alg, b"").extract(b"");
            let mut empty = [];
            let ok0 = prk
                .expand(&[], Len(0))
                .and_then(|okm| {
                    assert_eq!(okm.len().0, 0);
                    okm.fill(&mut empty)
                })
                .is_ok();
            let short_err = prk.expand(&[], Len(2)).unwrap().fill(&mut [0; 1]).is_ok();
            let long_err = prk.expand(&[], Len(2)).unwrap().fill(&mut [0; 3]).is_ok();
            let exact_ok = prk.expand(&[], Len(2)).unwrap().fill(&mut [0; 2]).is_ok();

            let max = 255 * hash_len;
            let mut max_buf = vec![0u8; max];
            let max_ok = prk
                .expand(&[b"a", b"b"], Len(max))
                .and_then(|okm| okm.fill(&mut max_buf))
                .is_ok();
            let over_ok = prk.expand(&[b"a", b"b"], Len(max + 1)).is_ok();

            // Prk::new_less_safe with key longer than hash_len.
            let wide_prk = c::hkdf::Prk::new_less_safe(alg, &[0x99u8; 100]);
            let mut wide_out = [0u8; 40];
            wide_prk
                .expand(&[b"ctx"], Len(40))
                .unwrap()
                .fill(&mut wide_out)
                .unwrap();

            out.push((
                ok0,
                short_err,
                long_err,
                exact_ok,
                max_ok,
                max_buf[..16].to_vec(),
                max_buf[max - 16..].to_vec(),
                over_ok,
                wide_out.to_vec(),
            ));
        }
        out
    });
    assert_eq!(o, t);

    // PBKDF2: empty output & 256-block output (8192 bytes) vs ring.
    let iter = NonZeroU32::new(1).unwrap();
    let (o, t) = both!(|c| {
        let mut empty = [];
        c::pbkdf2::derive(c::pbkdf2::PBKDF2_HMAC_SHA256, iter, b"s", b"p", &mut empty);
        let verify_empty =
            c::pbkdf2::verify(c::pbkdf2::PBKDF2_HMAC_SHA256, iter, b"s", b"p", &[]).is_ok();
        let mut big = vec![0u8; 8192];
        c::pbkdf2::derive(c::pbkdf2::PBKDF2_HMAC_SHA256, iter, b"s", b"p", &mut big);
        let verify_big =
            c::pbkdf2::verify(c::pbkdf2::PBKDF2_HMAC_SHA256, iter, b"s", b"p", &big).is_ok();
        (verify_empty, verify_big, big)
    });
    assert_eq!(o, t);
}

#[test]
fn ecdsa_api_parity() {
    use ours::signature::KeyPair as _;
    use rind_test_support::vectors::der;
    use theirs::signature::KeyPair as _;

    let o_rng = ours::rand::SystemRandom::new();
    let t_rng = theirs::rand::SystemRandom::new();
    let msg = b"ecdsa differential message";

    // generate_pkcs8, cross-crate load, sign, verify for all 4 signing algs.
    for (o_sign, t_sign, o_ver, t_ver) in [
        (
            &ours::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
            &theirs::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
            &ours::signature::ECDSA_P256_SHA256_ASN1,
            &theirs::signature::ECDSA_P256_SHA256_ASN1,
        ),
        (
            &ours::signature::ECDSA_P256_SHA256_FIXED_SIGNING,
            &theirs::signature::ECDSA_P256_SHA256_FIXED_SIGNING,
            &ours::signature::ECDSA_P256_SHA256_FIXED,
            &theirs::signature::ECDSA_P256_SHA256_FIXED,
        ),
        (
            &ours::signature::ECDSA_P384_SHA384_ASN1_SIGNING,
            &theirs::signature::ECDSA_P384_SHA384_ASN1_SIGNING,
            &ours::signature::ECDSA_P384_SHA384_ASN1,
            &theirs::signature::ECDSA_P384_SHA384_ASN1,
        ),
        (
            &ours::signature::ECDSA_P384_SHA384_FIXED_SIGNING,
            &theirs::signature::ECDSA_P384_SHA384_FIXED_SIGNING,
            &ours::signature::ECDSA_P384_SHA384_FIXED,
            &theirs::signature::ECDSA_P384_SHA384_FIXED,
        ),
    ] {
        let o_doc = ours::signature::EcdsaKeyPair::generate_pkcs8(o_sign, &o_rng).unwrap();
        let o_kp =
            ours::signature::EcdsaKeyPair::from_pkcs8(o_sign, o_doc.as_ref(), &o_rng).unwrap();
        let t_kp =
            theirs::signature::EcdsaKeyPair::from_pkcs8(t_sign, o_doc.as_ref(), &t_rng).unwrap();
        assert_eq!(o_kp.public_key().as_ref(), t_kp.public_key().as_ref());
        same_debug(o_kp.public_key(), t_kp.public_key());
        same_debug(&o_kp, &t_kp);
        let pk_copy = *o_kp.public_key();
        assert_eq!(pk_copy.as_ref(), o_kp.public_key().as_ref());

        let o_sig = o_kp.sign(&o_rng, msg).unwrap();
        let t_sig = t_kp.sign(&t_rng, msg).unwrap();
        theirs::signature::UnparsedPublicKey::new(t_ver, o_kp.public_key().as_ref())
            .verify(msg, o_sig.as_ref())
            .unwrap();
        ours::signature::UnparsedPublicKey::new(o_ver, t_kp.public_key().as_ref())
            .verify(msg, t_sig.as_ref())
            .unwrap();
        assert!(
            ours::signature::UnparsedPublicKey::new(o_ver, t_kp.public_key().as_ref())
                .verify(b"other", t_sig.as_ref())
                .is_err()
        );
    }

    // Cross-hash verifiers (P256+SHA384 and P384+SHA256).
    for (rind_alg, o_ver, t_ver) in [
        (
            &rind::ecdsa::sign::P256_SHA384_ASN1,
            &ours::signature::ECDSA_P256_SHA384_ASN1,
            &theirs::signature::ECDSA_P256_SHA384_ASN1,
        ),
        (
            &rind::ecdsa::sign::P384_SHA256_ASN1,
            &ours::signature::ECDSA_P384_SHA256_ASN1,
            &theirs::signature::ECDSA_P384_SHA256_ASN1,
        ),
    ] {
        let kp = rind::ecdsa::KeyPair::generate(rind_alg).unwrap();
        let sig = kp.sign(msg).unwrap();
        let pk = kp.public_key();
        assert!(
            ours::signature::UnparsedPublicKey::new(o_ver, pk.as_ref())
                .verify(msg, sig.as_ref())
                .is_ok()
        );
        assert!(
            theirs::signature::UnparsedPublicKey::new(t_ver, pk.as_ref())
                .verify(msg, sig.as_ref())
                .is_ok()
        );
    }

    // PKCS#8 edge cases: cross-curve mismatch, ECPrivateKey [0] parameters,
    // trailing NULL in ecPublicKey AlgId, rsaEncryption AlgId wrapping EC key.
    let p256_doc = ours::signature::EcdsaKeyPair::generate_pkcs8(
        &ours::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        &o_rng,
    )
    .unwrap();
    let p384_doc = ours::signature::EcdsaKeyPair::generate_pkcs8(
        &ours::signature::ECDSA_P384_SHA384_ASN1_SIGNING,
        &o_rng,
    )
    .unwrap();
    assert!(
        ours::signature::EcdsaKeyPair::from_pkcs8(
            &ours::signature::ECDSA_P384_SHA384_ASN1_SIGNING,
            p256_doc.as_ref(),
            &o_rng,
        )
        .is_err()
    );
    assert!(
        theirs::signature::EcdsaKeyPair::from_pkcs8(
            &theirs::signature::ECDSA_P384_SHA384_ASN1_SIGNING,
            p256_doc.as_ref(),
            &t_rng,
        )
        .is_err()
    );
    assert!(
        ours::signature::EcdsaKeyPair::from_pkcs8(
            &ours::signature::ECDSA_P256_SHA256_FIXED_SIGNING,
            p384_doc.as_ref(),
            &o_rng,
        )
        .is_err()
    );

    let key = rind::ecdsa::KeyPair::generate(&rind::ecdsa::sign::P256_SHA256_ASN1).unwrap();
    let scalar = key.to_scalar();
    let pub_bytes = key.public_key();
    let ec_pub_oid = der(0x06, &hex::decode("2a8648ce3d0201").unwrap());
    let rsa_oid = der(0x06, &hex::decode("2a864886f70d010101").unwrap());
    let p256_oid = der(0x06, &hex::decode("2a8648ce3d030107").unwrap());
    let p384_oid = der(0x06, &hex::decode("2b81040022").unwrap());
    let pub_field = der(0xa1, &der(0x03, &[&[0u8][..], pub_bytes.as_ref()].concat()));
    let make_doc = |alg_body: &[u8], inner_params: &[u8]| {
        let sec1 = der(
            0x30,
            &[
                &[0x02, 0x01, 0x01][..],
                &der(0x04, scalar.as_ref()),
                inner_params,
                &pub_field,
            ]
            .concat(),
        );
        der(
            0x30,
            &[
                &[0x02, 0x01, 0x00][..],
                &der(0x30, alg_body),
                &der(0x04, &sec1),
            ]
            .concat(),
        )
    };
    let cases = [
        // Matching [0] parameters OID inside ECPrivateKey.
        make_doc(
            &[&ec_pub_oid[..], &p256_oid].concat(),
            &der(0xa0, &p256_oid),
        ),
        // Mismatched [0] parameters OID inside ECPrivateKey.
        make_doc(
            &[&ec_pub_oid[..], &p256_oid].concat(),
            &der(0xa0, &p384_oid),
        ),
        // Trailing NULL in ecPublicKey AlgId.
        make_doc(&[&ec_pub_oid[..], &p256_oid, &[0x05, 0x00]].concat(), &[]),
        // rsaEncryption AlgId wrapping ECPrivateKey.
        make_doc(&[&rsa_oid[..], &[0x05, 0x00]].concat(), &[]),
    ];
    for doc in &cases {
        let o_ok = ours::signature::EcdsaKeyPair::from_pkcs8(
            &ours::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
            doc,
            &o_rng,
        )
        .is_ok();
        let t_ok = theirs::signature::EcdsaKeyPair::from_pkcs8(
            &theirs::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
            doc,
            &t_rng,
        )
        .is_ok();
        assert_eq!(o_ok, t_ok, "{doc:02x?}");
    }
}

#[test]
fn ed25519_and_signature_api_parity() {
    use ours::signature::KeyPair as _;
    use rind_test_support::vectors::der;
    use theirs::signature::KeyPair as _;

    let seed = [0x42u8; 32];
    let msg = b"ed25519 differential message";

    let o_kp = ours::signature::Ed25519KeyPair::from_seed_unchecked(&seed).unwrap();
    let t_kp = theirs::signature::Ed25519KeyPair::from_seed_unchecked(&seed).unwrap();
    assert_eq!(o_kp.public_key().as_ref(), t_kp.public_key().as_ref());
    same_debug(o_kp.public_key(), t_kp.public_key());
    same_debug(&o_kp, &t_kp);
    let o_sig = o_kp.sign(msg);
    let t_sig = t_kp.sign(msg);
    assert_eq!(o_sig.as_ref(), t_sig.as_ref());

    // Signature and UnparsedPublicKey traits & Debug.
    assert_send_sync::<ours::signature::Signature>();
    assert_copy_clone::<ours::signature::Signature>();
    let o_upk = ours::signature::UnparsedPublicKey::new(
        &ours::signature::ED25519,
        o_kp.public_key().as_ref(),
    );
    let t_upk = theirs::signature::UnparsedPublicKey::new(
        &theirs::signature::ED25519,
        t_kp.public_key().as_ref(),
    );
    assert_eq!(o_upk.as_ref(), t_upk.as_ref());
    same_debug(&o_upk, &t_upk);
    assert!(o_upk.verify(msg, o_sig.as_ref()).is_ok());
    let mut bad = o_sig.as_ref().to_vec();
    bad[0] ^= 1;
    assert!(o_upk.verify(msg, &bad).is_err());

    // from_seed_and_public_key valid & misuse.
    let pk = t_kp.public_key().as_ref();
    for (s, p) in [
        (&seed[..], pk),
        (&seed[..31], pk),
        (&seed[..], &pk[..31]),
        (pk, &seed[..]),
    ] {
        let o_ok = ours::signature::Ed25519KeyPair::from_seed_and_public_key(s, p).is_ok();
        let t_ok = theirs::signature::Ed25519KeyPair::from_seed_and_public_key(s, p).is_ok();
        assert_eq!(o_ok, t_ok);
    }

    // generate_pkcs8 encoding regression (83 bytes, [0x30, 0x51] RFC 8410 IMPLICIT).
    let o_rng = ours::rand::SystemRandom::new();
    let doc = ours::signature::Ed25519KeyPair::generate_pkcs8(&o_rng).unwrap();
    assert_eq!(doc.as_ref().len(), 83);
    assert_eq!(&doc.as_ref()[..2], [0x30, 0x51]);
    let o_loaded = ours::signature::Ed25519KeyPair::from_pkcs8(doc.as_ref()).unwrap();
    let t_loaded = theirs::signature::Ed25519KeyPair::from_pkcs8(doc.as_ref()).unwrap();
    assert_eq!(
        o_loaded.public_key().as_ref(),
        t_loaded.public_key().as_ref()
    );

    // PKCS#8 minor gaps: v1 with NULL AlgId param, v2 missing [1] publicKey, v1 with [1] publicKey.
    let oid = der(0x06, &[0x2b, 0x65, 0x70]);
    let key = der(0x04, &der(0x04, &seed));
    let pub_bits = der(0x81, &[&[0u8][..], pk].concat());
    let attrs = der(0xa0, &der(0x05, &[]));
    for doc in [
        der(
            0x30,
            &[
                &[0x02, 0x01, 0x00][..],
                &der(0x30, &[&oid[..], &[0x05, 0x00]].concat()),
                &key,
            ]
            .concat(),
        ),
        der(
            0x30,
            &[&[0x02, 0x01, 0x01][..], &der(0x30, &oid), &key].concat(),
        ),
        der(
            0x30,
            &[&[0x02, 0x01, 0x01][..], &der(0x30, &oid), &key, &attrs].concat(),
        ),
        der(
            0x30,
            &[&[0x02, 0x01, 0x00][..], &der(0x30, &oid), &key, &pub_bits].concat(),
        ),
    ] {
        assert_eq!(
            ours::signature::Ed25519KeyPair::from_pkcs8(&doc).is_ok(),
            theirs::signature::Ed25519KeyPair::from_pkcs8(&doc).is_ok(),
            "from_pkcs8 {doc:02x?}"
        );
        assert_eq!(
            ours::signature::Ed25519KeyPair::from_pkcs8_maybe_unchecked(&doc).is_ok(),
            theirs::signature::Ed25519KeyPair::from_pkcs8_maybe_unchecked(&doc).is_ok(),
            "from_pkcs8_maybe_unchecked {doc:02x?}"
        );
    }
}

#[test]
fn error_and_rand_api_parity() {
    use ours::rand::SecureRandom as _;

    assert_send_sync::<ours::error::Unspecified>();
    assert_copy_clone::<ours::error::Unspecified>();
    assert_partial_eq::<ours::error::Unspecified>();
    assert_send_sync::<ours::error::KeyRejected>();
    assert_copy_clone::<ours::error::KeyRejected>();
    same_debug(&ours::error::Unspecified, &theirs::error::Unspecified);
    assert_eq!(
        ours::error::Unspecified.to_string(),
        theirs::error::Unspecified.to_string()
    );
    #[cfg(feature = "std")]
    {
        fn assert_std_error<E: std::error::Error>() {}
        assert_std_error::<ours::error::Unspecified>();
        assert_std_error::<ours::error::KeyRejected>();
    }

    assert_send_sync::<ours::rand::SystemRandom>();
    let o_rng = ours::rand::SystemRandom::new();
    let t_rng = theirs::rand::SystemRandom::new();
    let _cloned = o_rng.clone();
    same_debug(&o_rng, &t_rng);
    for len in [0usize, 1, 2, 3, 96, 255, 256, 257, 4096, 65_536, 65_537] {
        let mut buf = vec![0u8; len];
        o_rng.fill(&mut buf).unwrap();
        if len >= 96 {
            assert!(buf.iter().any(|&b| b != 0));
        }
    }
    let val: [u8; 32] = ours::rand::generate(&o_rng).unwrap().expose();
    assert_ne!(val, [0u8; 32]);
}

#[cfg(feature = "alloc")]
#[test]
fn rsa_api_parity() {
    use ours::signature::KeyPair as _;
    use theirs::signature::KeyPair as _;

    let pkcs8 = include_bytes!("../../../rind/src/high/rsa/rsa2048.pkcs8.der");
    let o_kp = ours::rsa::KeyPair::from_pkcs8(pkcs8).unwrap();
    let t_kp = theirs::rsa::KeyPair::from_pkcs8(pkcs8).unwrap();
    let o_rng = ours::rand::SystemRandom::new();
    let t_rng = theirs::rand::SystemRandom::new();

    // KeyPair & PublicKey traits, Debug, PublicKeyComponents::from.
    let o_pk: &ours::rsa::PublicKey = o_kp.public_key();
    let t_pk: &theirs::rsa::PublicKey = t_kp.public_key();
    assert_eq!(o_pk.as_ref(), t_pk.as_ref());
    assert_eq!(o_pk.clone().as_ref(), o_pk.as_ref());
    same_debug(o_pk, t_pk);
    same_debug(&o_kp, &t_kp);
    let o_comp = ours::rsa::PublicKeyComponents::<Vec<u8>>::from(o_kp.public());
    let t_comp = theirs::rsa::PublicKeyComponents::<Vec<u8>>::from(t_kp.public());
    assert_eq!((o_comp.n, o_comp.e), (t_comp.n, t_comp.e));

    // Output buffer length mismatches fail cleanly without panicking.
    let mod_len = o_kp.public().modulus_len();
    for bad_len in [0, 1, mod_len - 1, mod_len + 1] {
        let mut buf = vec![0u8; bad_len];
        assert!(
            o_kp.sign(&ours::signature::RSA_PKCS1_SHA256, &o_rng, b"m", &mut buf)
                .is_err()
        );
        assert!(
            t_kp.sign(&theirs::signature::RSA_PKCS1_SHA256, &t_rng, b"m", &mut buf)
                .is_err()
        );
    }

    // All 6 RSA signing encodings (PKCS#1 exact match, PSS cross-verified).
    let msg = b"rsa differential message";
    for (o_enc, t_enc) in [
        (
            &ours::signature::RSA_PKCS1_SHA256,
            &theirs::signature::RSA_PKCS1_SHA256,
        ),
        (
            &ours::signature::RSA_PKCS1_SHA384,
            &theirs::signature::RSA_PKCS1_SHA384,
        ),
        (
            &ours::signature::RSA_PKCS1_SHA512,
            &theirs::signature::RSA_PKCS1_SHA512,
        ),
    ] {
        let (mut o_sig, mut t_sig) = (vec![0u8; mod_len], vec![0u8; mod_len]);
        o_kp.sign(o_enc, &o_rng, msg, &mut o_sig).unwrap();
        t_kp.sign(t_enc, &t_rng, msg, &mut t_sig).unwrap();
        assert_eq!(o_sig, t_sig);
    }
    for (o_enc, t_ver, t_enc, o_ver) in [
        (
            &ours::signature::RSA_PSS_SHA256,
            &theirs::signature::RSA_PSS_2048_8192_SHA256,
            &theirs::signature::RSA_PSS_SHA256,
            &ours::signature::RSA_PSS_2048_8192_SHA256,
        ),
        (
            &ours::signature::RSA_PSS_SHA384,
            &theirs::signature::RSA_PSS_2048_8192_SHA384,
            &theirs::signature::RSA_PSS_SHA384,
            &ours::signature::RSA_PSS_2048_8192_SHA384,
        ),
        (
            &ours::signature::RSA_PSS_SHA512,
            &theirs::signature::RSA_PSS_2048_8192_SHA512,
            &theirs::signature::RSA_PSS_SHA512,
            &ours::signature::RSA_PSS_2048_8192_SHA512,
        ),
    ] {
        let (mut o_sig, mut t_sig) = (vec![0u8; mod_len], vec![0u8; mod_len]);
        o_kp.sign(o_enc, &o_rng, msg, &mut o_sig).unwrap();
        t_kp.sign(t_enc, &t_rng, msg, &mut t_sig).unwrap();
        theirs::signature::UnparsedPublicKey::new(t_ver, t_pk.as_ref())
            .verify(msg, &o_sig)
            .unwrap();
        ours::signature::UnparsedPublicKey::new(o_ver, o_pk.as_ref())
            .verify(msg, &t_sig)
            .unwrap();
    }

    // from_pkcs8 edge cases: p < q accepted, truncated DER refused, e == 33 refused,
    // wrong-algorithm PKCS#8 (P-256) refused.
    let q_above_p = rind::rsa::KeyPair::from_pkcs1(include_bytes!(
        "../../../rind/src/high/rsa/rsa2048-q-above-p.der"
    ))
    .unwrap()
    .to_pkcs8();
    let e33 = include_bytes!("../../../rind/src/high/rsa/rsa2048-e33.pkcs8.der");
    let p256 = include_bytes!("../../../rind/src/high/ecdsa/secp256r1.pkcs8.der");
    for (label, doc) in [
        ("q > p", q_above_p.as_ref()),
        ("truncated", &pkcs8[..pkcs8.len() - 1]),
        ("e=33", e33.as_slice()),
        ("p256", p256.as_slice()),
    ] {
        assert_eq!(
            ours::rsa::KeyPair::from_pkcs8(doc).is_ok(),
            theirs::rsa::KeyPair::from_pkcs8(doc).is_ok(),
            "{label}"
        );
    }
}
