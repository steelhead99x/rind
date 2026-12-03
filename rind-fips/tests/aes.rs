// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! AES through the module agrees with rind's, which its own tests check
//! against Wycheproof and aws-lc-rs: the block cipher, CTR, CBC, key
//! wrapping, QUIC header protection, and AES-GCM: opening what rind seals,
//! and sealing what rind opens.
#![cfg(rind_fips_module)]

use rind_fips::{Error, aead, cipher, hkdf, key_wrap};

/// `len` bytes that differ for each `seed`.
fn bytes(seed: &str, len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    let mut counter = 0u32;
    while out.len() < len {
        let mut ctx = rind::digest::Context::new(&rind::digest::SHA256);
        ctx.update(seed.as_bytes());
        ctx.update(&counter.to_be_bytes());
        out.extend_from_slice(ctx.finish().as_ref());
        counter += 1;
    }
    out.truncate(len);
    out
}

/// Asserts both calls failed with the same error, or both succeeded.
#[track_caller]
fn same<T, U>(ours: &Result<T, Error>, theirs: &Result<U, rind::Error>) {
    assert_eq!(
        format!("{:?}", ours.as_ref().err()),
        format!("{:?}", theirs.as_ref().err())
    );
}

/// Asserts both values print alike.
#[track_caller]
fn same_debug(ours: &impl core::fmt::Debug, theirs: &impl core::fmt::Debug) {
    assert_eq!(format!("{ours:?}"), format!("{theirs:?}"));
}

/// Lengths around every block boundary that matters, and empty.
const LENGTHS: [usize; 12] = [0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 255, 1000];

const AEADS: [(&aead::Algorithm, &rind::aead::Algorithm); 3] = [
    (&aead::AES_128_GCM, &rind::aead::AES_128_GCM),
    (&aead::AES_192_GCM, &rind::aead::AES_192_GCM),
    (&aead::AES_256_GCM, &rind::aead::AES_256_GCM),
];

const CIPHERS: [(&cipher::Algorithm, &rind::cipher::Algorithm, usize); 3] = [
    (&cipher::AES_128, &rind::cipher::AES_128, 16),
    (&cipher::AES_192, &rind::cipher::AES_192, 24),
    (&cipher::AES_256, &rind::cipher::AES_256, 32),
];

#[test]
fn aead_opens_what_rind_seals() {
    for (ours, theirs) in AEADS {
        assert_eq!(ours.key_len(), theirs.key_len());
        assert_eq!(ours.tag_len(), theirs.tag_len());
        assert_eq!(ours.nonce_len(), theirs.nonce_len());
        same_debug(ours, theirs);
        for len in 0..=33 {
            let key = bytes("key", len);
            same(
                &aead::Key::new(ours, &key),
                &rind::aead::Key::new(theirs, &key),
            );
        }

        let key_value = bytes("key", ours.key_len());
        let key = aead::Key::new(ours, &key_value).unwrap();
        let reference = rind::aead::Key::new(theirs, &key_value).unwrap();
        same_debug(&key, &reference);
        for len in LENGTHS {
            for aad_len in [0, 1, 16, 17] {
                let plaintext = bytes("plaintext", len);
                let aad = bytes("aad", aad_len);
                let n: [u8; 12] = bytes(&format!("nonce {len} {aad_len}"), 12)
                    .try_into()
                    .unwrap();
                let theirs_nonce = || rind::aead::Nonce::assume_unique_for_key(n);
                let nonce = || aead::Nonce::assume_unique_for_key(n);
                let mut sealed = plaintext.clone();
                reference
                    .seal_in_place_append_tag(theirs_nonce(), &aad, &mut sealed)
                    .unwrap();

                let mut opened = sealed.clone();
                assert_eq!(
                    key.open_in_place(nonce(), &aad, &mut opened).unwrap(),
                    plaintext
                );

                let (ciphertext, tag) = sealed.split_at(len);
                let tag = aead::Tag::try_from(tag).unwrap();
                let mut separate = ciphertext.to_vec();
                assert_eq!(
                    key.open_in_place_separate_tag(nonce(), &aad, tag, &mut separate)
                        .unwrap(),
                    plaintext
                );

                // A flipped ciphertext, tag, or AAD byte fails as rind's
                // does, leaving the buffer as rind's leaves it.
                let mut cases = vec![(sealed.len() - 1, false)];
                if len > 0 {
                    cases.push((0, false));
                }
                if aad_len > 0 {
                    cases.push((0, true));
                }
                for (at, in_aad) in cases {
                    let (mut ours_buf, mut theirs_buf) = (sealed.clone(), sealed.clone());
                    let mut bad_aad = aad.clone();
                    if in_aad {
                        bad_aad[at] ^= 1;
                    } else {
                        ours_buf[at] ^= 1;
                        theirs_buf[at] ^= 1;
                    }
                    let result = key
                        .open_in_place(nonce(), &bad_aad, &mut ours_buf)
                        .map(|_| ());
                    let expected = reference
                        .open_in_place(theirs_nonce(), &bad_aad, &mut theirs_buf)
                        .map(|_| ());
                    assert_eq!(result, Err(Error::DecryptFailed));
                    same(&result, &expected);
                    assert_eq!(ours_buf, theirs_buf);
                }
            }
        }

        // Shorter than a tag: refused, unchanged.
        let mut short = [0xaa; 15];
        assert_eq!(
            key.open_in_place(aead::Nonce::assume_unique_for_key([0; 12]), &[], &mut short),
            Err(Error::DecryptFailed)
        );
        assert_eq!(short, [0xaa; 15]);
    }

    for len in 0..=17 {
        let tag = &[0u8; 17][..len];
        same(&aead::Tag::try_from(tag), &rind::aead::Tag::try_from(tag));
    }
    same_debug(
        &aead::Nonce::assume_unique_for_key([1; 12]),
        &rind::aead::Nonce::assume_unique_for_key([1; 12]),
    );
    same_debug(
        &aead::Tag::try_from(&[2; 16][..]).unwrap(),
        &rind::aead::Tag::try_from(&[2; 16][..]).unwrap(),
    );
}

#[test]
fn gcm_opens_what_rind_seals() {
    use aead::gcm::{Iv, Key, TagLength};
    use rind::aead::gcm as theirs_gcm;

    let lengths = [
        (TagLength::Full, theirs_gcm::TagLength::Full),
        (TagLength::Truncated120, theirs_gcm::TagLength::Truncated120),
        (TagLength::Truncated112, theirs_gcm::TagLength::Truncated112),
        (TagLength::Truncated104, theirs_gcm::TagLength::Truncated104),
        (TagLength::Truncated96, theirs_gcm::TagLength::Truncated96),
        (TagLength::Truncated64, theirs_gcm::TagLength::Truncated64),
        (TagLength::Truncated32, theirs_gcm::TagLength::Truncated32),
    ];
    for (ours, theirs, key_len) in CIPHERS {
        for len in [0, 15, 16, 17, 24, 32, 33] {
            let key = bytes("key", len);
            same(
                &Key::new(ours, &key, TagLength::Full),
                &theirs_gcm::Key::new(theirs, &key, theirs_gcm::TagLength::Full),
            );
        }
        let key_value = bytes("key", key_len);
        for (tag_ours, tag_theirs) in lengths {
            same_debug(&tag_ours, &tag_theirs);
            let key = Key::new(ours, &key_value, tag_ours).unwrap();
            let reference = theirs_gcm::Key::new(theirs, &key_value, tag_theirs).unwrap();
            assert_eq!(key.tag_len(), reference.tag_len());
            same_debug(&key, &reference);
            let tag_len = key.tag_len();

            for iv_len in [1, 8, 12, 16, 60] {
                for len in [0, 1, 16, 17, 100] {
                    let iv = bytes("iv", iv_len);
                    let plaintext = bytes("plaintext", len);
                    let aad = bytes("aad", len % 7);
                    let theirs_iv = || theirs_gcm::Iv::assume_unique_for_key(&iv).unwrap();
                    let our_iv = || Iv::assume_unique_for_key(&iv).unwrap();
                    let mut sealed = plaintext.clone();
                    reference
                        .seal_in_place_append_tag(theirs_iv(), &aad, &mut sealed)
                        .unwrap();

                    let mut opened = sealed.clone();
                    assert_eq!(
                        key.open_in_place(our_iv(), &aad, &mut opened).unwrap(),
                        plaintext
                    );
                    let (ciphertext, tag) = sealed.split_at(len);
                    let mut separate = ciphertext.to_vec();
                    assert_eq!(
                        key.open_in_place_separate_tag(our_iv(), &aad, tag, &mut separate)
                            .unwrap(),
                        plaintext
                    );

                    // A tag of another length is refused, leaving the buffer.
                    let wrong = [tag, &[0]].concat();
                    let (mut ours_buf, mut theirs_buf) = (ciphertext.to_vec(), ciphertext.to_vec());
                    let result = key
                        .open_in_place_separate_tag(our_iv(), &aad, &wrong, &mut ours_buf)
                        .map(|_| ());
                    let expected = reference
                        .open_in_place_separate_tag(theirs_iv(), &aad, &wrong, &mut theirs_buf)
                        .map(|_| ());
                    assert_eq!(result, Err(Error::WrongLength));
                    same(&result, &expected);
                    assert_eq!(ours_buf, theirs_buf);

                    let (mut ours_buf, mut theirs_buf) = (sealed.clone(), sealed.clone());
                    ours_buf[0] ^= 1;
                    theirs_buf[0] ^= 1;
                    let result = key.open_in_place(our_iv(), &aad, &mut ours_buf).map(|_| ());
                    let expected = reference
                        .open_in_place(theirs_iv(), &aad, &mut theirs_buf)
                        .map(|_| ());
                    assert_eq!(result, Err(Error::DecryptFailed));
                    same(&result, &expected);
                    assert_eq!(ours_buf, theirs_buf);
                }
            }

            let mut short = vec![0xaa; tag_len - 1];
            assert_eq!(
                key.open_in_place(
                    Iv::assume_unique_for_key(&[0; 12]).unwrap(),
                    &[],
                    &mut short
                ),
                Err(Error::DecryptFailed)
            );
            assert_eq!(short, vec![0xaa; tag_len - 1]);
        }
    }
    same(
        &Iv::assume_unique_for_key(&[]),
        &theirs_gcm::Iv::assume_unique_for_key(&[]),
    );
    same_debug(
        &Iv::assume_unique_for_key(&[1]).unwrap(),
        &theirs_gcm::Iv::assume_unique_for_key(&[1]).unwrap(),
    );
}

#[test]
fn quic_masks_match_rind() {
    use aead::quic::{AES_128, AES_256, HeaderProtectionKey, SAMPLE_LEN};
    use rind::aead::quic as theirs_quic;
    assert_eq!(SAMPLE_LEN, theirs_quic::SAMPLE_LEN);

    for (ours, theirs) in [
        (&AES_128, &theirs_quic::AES_128),
        (&AES_256, &theirs_quic::AES_256),
    ] {
        assert_eq!(ours.key_len(), theirs.key_len());
        same_debug(ours, theirs);
        for len in [0, 15, 16, 17, 24, 32, 33] {
            let key = bytes("key", len);
            same(
                &HeaderProtectionKey::new(ours, &key),
                &theirs_quic::HeaderProtectionKey::new(theirs, &key),
            );
        }
        let key_value = bytes("key", ours.key_len());
        let key = HeaderProtectionKey::new(ours, &key_value).unwrap();
        let reference = theirs_quic::HeaderProtectionKey::new(theirs, &key_value).unwrap();
        same_debug(&key, &reference);
        for i in 0..64 {
            let sample: [u8; 16] = bytes(&format!("sample {i}"), 16).try_into().unwrap();
            assert_eq!(key.mask(&sample), reference.mask(&sample));
        }
    }
}

#[test]
fn block_cipher_and_ctr_match_rind() {
    for (ours, theirs, key_len) in CIPHERS {
        same_debug(ours, theirs);
        for len in [0, 15, 16, 17, 24, 31, 32, 33] {
            let key = bytes("key", len);
            let expected = rind::cipher::Aes::new(theirs, &key);
            same(&cipher::Aes::new(ours, &key), &expected);
            same(&cipher::AesCtr::new(ours, &key, 32), &expected);
            same(&cipher::AesCbcEncryptingKey::new(ours, &key), &expected);
            same(&cipher::AesCbcDecryptingKey::new(ours, &key), &expected);
            same(&key_wrap::AesKek::new(ours, &key), &expected);
        }

        let key_value = bytes("key", key_len);
        let aes = cipher::Aes::new(ours, &key_value).unwrap();
        let reference = rind::cipher::Aes::new(theirs, &key_value).unwrap();
        same_debug(&aes, &reference);
        for i in 0..16 {
            let mut block: [u8; 16] = bytes(&format!("block {i}"), 16).try_into().unwrap();
            let mut expected = block;
            aes.encrypt_block(&mut block);
            reference.encrypt_block(&mut expected);
            assert_eq!(block, expected);
        }

        for counter_bits in [0, 1, 2, 16, 32, 64, 127, 128, 129] {
            let ctr = cipher::AesCtr::new(ours, &key_value, counter_bits);
            let theirs_ctr = rind::cipher::AesCtr::new(theirs, &key_value, counter_bits);
            same(&ctr, &theirs_ctr);
            let (Ok(ctr), Ok(theirs_ctr)) = (ctr, theirs_ctr) else {
                continue;
            };
            same_debug(&ctr, &theirs_ctr);
            // Counter blocks about to wrap their counter, the low 32 bits,
            // and the whole block.
            for counter in [0u128, (1 << 32) - 2, u128::MAX - 1, 0x1234] {
                let counter_block = counter.to_be_bytes();
                for len in LENGTHS {
                    let mut ours_buf = bytes("ctr", len);
                    let mut theirs_buf = ours_buf.clone();
                    same(
                        &ctr.apply_keystream(&counter_block, &mut ours_buf),
                        &theirs_ctr.apply_keystream(&counter_block, &mut theirs_buf),
                    );
                    assert_eq!(
                        ours_buf, theirs_buf,
                        "{counter_bits} bits from {counter:#x}, {len} bytes"
                    );
                }
            }
        }
    }
}

#[test]
fn cbc_matches_rind() {
    for (ours, theirs, key_len) in CIPHERS {
        let key_value = bytes("key", key_len);
        let encrypting = cipher::AesCbcEncryptingKey::new(ours, &key_value).unwrap();
        let decrypting = cipher::AesCbcDecryptingKey::new(ours, &key_value).unwrap();
        let theirs_encrypting = rind::cipher::AesCbcEncryptingKey::new(theirs, &key_value).unwrap();
        let theirs_decrypting = rind::cipher::AesCbcDecryptingKey::new(theirs, &key_value).unwrap();
        same_debug(&encrypting, &theirs_encrypting);
        same_debug(&decrypting, &theirs_decrypting);

        for len in LENGTHS {
            let iv: [u8; 16] = bytes(&format!("iv {len}"), 16).try_into().unwrap();
            let ours_iv = || cipher::CbcIv::assume_unpredictable(iv);
            let theirs_iv = || rind::cipher::CbcIv::assume_unpredictable(iv);
            let plaintext = bytes("plaintext", len);

            // Padded, both ways.
            let mut ours_buf = plaintext.clone();
            let mut theirs_buf = plaintext.clone();
            same(
                &encrypting.encrypt(ours_iv(), &mut ours_buf),
                &theirs_encrypting.encrypt(theirs_iv(), &mut theirs_buf),
            );
            assert_eq!(ours_buf, theirs_buf);
            assert_eq!(decrypting.decrypt(&iv, &mut ours_buf).unwrap(), plaintext);

            // Unpadded.
            let mut ours_buf = plaintext.clone();
            let mut theirs_buf = plaintext.clone();
            same(
                &encrypting.encrypt_blocks(ours_iv(), &mut ours_buf),
                &theirs_encrypting.encrypt_blocks(theirs_iv(), &mut theirs_buf),
            );
            assert_eq!(ours_buf, theirs_buf);
            same(
                &decrypting.decrypt_blocks(&iv, &mut ours_buf),
                &theirs_decrypting.decrypt_blocks(&iv, &mut theirs_buf),
            );
            assert_eq!(ours_buf, theirs_buf);

            // Unpadded data as padded ciphertext: mostly malformed padding,
            // which fails and clears the buffer as rind's does.
            let mut ours_buf = plaintext.clone();
            let mut theirs_buf = plaintext.clone();
            let result = decrypting.decrypt(&iv, &mut ours_buf).map(|p| p.to_vec());
            let expected = theirs_decrypting
                .decrypt(&iv, &mut theirs_buf)
                .map(|p| p.to_vec());
            same(&result, &expected);
            assert_eq!(result.ok(), expected.ok());
            assert_eq!(ours_buf, theirs_buf);
        }
    }

    let (a, b) = (
        cipher::CbcIv::random().unwrap(),
        cipher::CbcIv::random().unwrap(),
    );
    assert_ne!(a.as_bytes(), b.as_bytes());
    same_debug(&a, &rind::cipher::CbcIv::assume_unpredictable([0; 16]));
}

/// A buffer that shows a fixed window, `extend` notwithstanding.
struct Window(Vec<u8>, usize);

impl AsMut<[u8]> for Window {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.0[..self.1]
    }
}

impl<'a> Extend<&'a u8> for Window {
    fn extend<I: IntoIterator<Item = &'a u8>>(&mut self, iter: I) {
        self.0.extend(iter);
    }
}

#[test]
fn cbc_refuses_a_buffer_padding_cannot_grow() {
    // Padding leaves a window of 1 or 17 bytes as it was, which then holds
    // no whole block, or one and a byte. Each is refused, as rind and
    // aws-lc-rs refuse it, and its plaintext stays as it was.
    let (ours, theirs, key_len) = CIPHERS[0];
    let key_value = bytes("key", key_len);
    let encrypting = cipher::AesCbcEncryptingKey::new(ours, &key_value).unwrap();
    let theirs_encrypting = rind::cipher::AesCbcEncryptingKey::new(theirs, &key_value).unwrap();
    for window in [1, 17] {
        let plaintext = bytes("plaintext", window);
        let mut ours_buf = Window(plaintext.clone(), window);
        let mut theirs_buf = Window(plaintext.clone(), window);
        let result =
            encrypting.encrypt(cipher::CbcIv::assume_unpredictable([3; 16]), &mut ours_buf);
        assert_eq!(result, Err(Error::WrongLength), "{window}");
        same(
            &result,
            &theirs_encrypting.encrypt(
                rind::cipher::CbcIv::assume_unpredictable([3; 16]),
                &mut theirs_buf,
            ),
        );
        assert_eq!(ours_buf.0[..window], plaintext);
        assert_eq!(ours_buf.0, theirs_buf.0);
    }
}

#[test]
fn key_wrap_matches_rind() {
    use key_wrap::Mode::{Kw, Kwp};
    use rind::key_wrap::Mode as Theirs;
    for (ours, theirs, key_len) in CIPHERS {
        let key_value = bytes("kek", key_len);
        let kek = key_wrap::AesKek::new(ours, &key_value).unwrap();
        let reference = rind::key_wrap::AesKek::new(theirs, &key_value).unwrap();
        same_debug(&kek, &reference);

        for len in [0, 8, 15, 16, 24, 32, 40, 64] {
            let key = bytes(&format!("key {len}"), len);
            for wrapped_len in [len + 8, len + 16, len] {
                let mut ours_buf = vec![0xaa; wrapped_len];
                let mut theirs_buf = ours_buf.clone();
                same(
                    &kek.wrap_key(Kw, &key, &mut ours_buf),
                    &reference.wrap_key(Theirs::Kw, &key, &mut theirs_buf),
                );
                assert_eq!(ours_buf, theirs_buf);
            }

            let mut wrapped = vec![0; len + 8];
            if reference.wrap_key(Theirs::Kw, &key, &mut wrapped).is_ok() {
                let mut unwrapped = vec![0; len];
                assert_eq!(kek.unwrap_key(Kw, &wrapped, &mut unwrapped).unwrap(), key);
                // Altered: refused, clearing the output as rind's does.
                wrapped[len / 2] ^= 1;
                let (mut ours_buf, mut theirs_buf) = (vec![0xaa; len], vec![0xaa; len]);
                let result = kek.unwrap_key(Kw, &wrapped, &mut ours_buf).map(|_| ());
                let expected = reference.unwrap_key(Theirs::Kw, &wrapped, &mut theirs_buf);
                assert_eq!(result, Err(Error::DecryptFailed));
                same(&result, &expected);
                assert_eq!(ours_buf, theirs_buf);
            }
            // Lengths refused as rind refuses them.
            let wrapped = bytes("wrapped", len);
            for key_len in [len.saturating_sub(8), len, len + 1] {
                let (mut ours_buf, mut theirs_buf) = (vec![0xaa; key_len], vec![0xaa; key_len]);
                same(
                    &kek.unwrap_key(Kw, &wrapped, &mut ours_buf),
                    &reference.unwrap_key(Theirs::Kw, &wrapped, &mut theirs_buf),
                );
                assert_eq!(ours_buf, theirs_buf);
            }
        }

        for len in 0..=41 {
            let key = bytes(&format!("padded {len}"), len);
            let wrapped_len = len.next_multiple_of(8) + 8;
            for out_len in [wrapped_len, wrapped_len + 8] {
                let mut ours_buf = vec![0xaa; out_len];
                let mut theirs_buf = ours_buf.clone();
                same(
                    &kek.wrap_key(Kwp, &key, &mut ours_buf),
                    &reference.wrap_key(Theirs::Kwp, &key, &mut theirs_buf),
                );
                assert_eq!(ours_buf, theirs_buf);
            }

            let mut wrapped = vec![0; wrapped_len];
            if reference.wrap_key(Theirs::Kwp, &key, &mut wrapped).is_ok() {
                let mut unwrapped = vec![0; wrapped_len - 8];
                assert_eq!(kek.unwrap_key(Kwp, &wrapped, &mut unwrapped).unwrap(), key);
                wrapped[0] ^= 1;
                let mut ours_buf = vec![0xaa; wrapped_len - 8];
                let mut theirs_buf = ours_buf.clone();
                let result = kek.unwrap_key(Kwp, &wrapped, &mut ours_buf).map(|_| ());
                let expected = reference.unwrap_key(Theirs::Kwp, &wrapped, &mut theirs_buf);
                assert_eq!(result, Err(Error::DecryptFailed));
                same(&result, &expected);
                assert_eq!(ours_buf, theirs_buf);
            }
            let wrapped = bytes("wrapped", len);
            for key_len in [len.saturating_sub(8), len] {
                let (mut ours_buf, mut theirs_buf) = (vec![0xaa; key_len], vec![0xaa; key_len]);
                let result = kek
                    .unwrap_key(Kwp, &wrapped, &mut ours_buf)
                    .map(|k| k.to_vec());
                let expected = reference
                    .unwrap_key(Theirs::Kwp, &wrapped, &mut theirs_buf)
                    .map(|k| k.to_vec());
                same(&result, &expected);
                assert_eq!(result.ok(), expected.ok());
                assert_eq!(ours_buf, theirs_buf);
            }
        }
    }
}

#[test]
fn hkdf_derives_the_keys_rind_does() {
    let hkdfs = [
        (&hkdf::legacy::HKDF_SHA1, &rind::hkdf::legacy::HKDF_SHA1),
        (&hkdf::HKDF_SHA256, &rind::hkdf::HKDF_SHA256),
        (&hkdf::HKDF_SHA384, &rind::hkdf::HKDF_SHA384),
        (&hkdf::HKDF_SHA512, &rind::hkdf::HKDF_SHA512),
    ];
    let quics = [
        (&aead::quic::AES_128, &rind::aead::quic::AES_128),
        (&aead::quic::AES_256, &rind::aead::quic::AES_256),
    ];
    for (ours, theirs) in hkdfs {
        let prk = hkdf::Salt::new(ours, b"salt").extract(b"secret").unwrap();
        let reference = rind::hkdf::Salt::new(theirs, b"salt")
            .extract(b"secret")
            .unwrap();
        // FIPS 140-3 approves no empty info.
        assert_eq!(
            prk.expand(&[], &aead::AES_128_GCM).unwrap_err(),
            Error::WrongLength
        );
        assert_eq!(
            prk.expand(&[], &aead::quic::AES_128).unwrap_err(),
            Error::WrongLength
        );
        let (a, b) = (bytes("a", 10), bytes("b", 300));
        let infos: [&[&[u8]]; 2] = [&[&a], &[&a, &b]];
        for info in infos {
            for (aead_ours, aead_theirs) in AEADS {
                let key = aead::Key::from(prk.expand(info, aead_ours).unwrap());
                let reference_key =
                    rind::aead::Key::from(reference.expand(info, aead_theirs).unwrap());
                same_debug(&key, &reference_key);
                let mut sealed = b"hello".to_vec();
                reference_key
                    .seal_in_place_append_tag(
                        rind::aead::Nonce::assume_unique_for_key([7; 12]),
                        b"",
                        &mut sealed,
                    )
                    .unwrap();
                let nonce = aead::Nonce::assume_unique_for_key([7; 12]);
                assert_eq!(
                    key.open_in_place(nonce, b"", &mut sealed).unwrap(),
                    b"hello"
                );
            }
            for (quic_ours, quic_theirs) in quics {
                let key =
                    aead::quic::HeaderProtectionKey::from(prk.expand(info, quic_ours).unwrap());
                let reference_key = rind::aead::quic::HeaderProtectionKey::from(
                    reference.expand(info, quic_theirs).unwrap(),
                );
                same_debug(&key, &reference_key);
                let sample = [0x5a; 16];
                assert_eq!(key.mask(&sample), reference_key.mask(&sample));
            }
        }
    }
}

#[test]
fn randomized_nonce_key_seals_what_rind_opens() {
    for (ours, theirs) in AEADS {
        for len in 0..=33 {
            let key = bytes("key", len);
            same(
                &aead::RandomizedNonceKey::new(ours, &key),
                &rind::aead::Key::new(theirs, &key),
            );
        }

        let key_value = bytes("key", ours.key_len());
        let key = aead::RandomizedNonceKey::new(ours, &key_value).unwrap();
        let reference = rind::aead::Key::new(theirs, &key_value).unwrap();
        assert!(format!("{key:?}").starts_with("RandomizedNonceKey { algorithm: Aes"));
        let mut nonces = std::collections::HashSet::new();
        for len in LENGTHS {
            for aad_len in [0, 1, 16, 17] {
                let plaintext = bytes("plaintext", len);
                let aad = bytes("aad", aad_len);
                let mut sealed = plaintext.clone();
                let nonce = key.seal_in_place_append_tag(&aad, &mut sealed).unwrap();
                let n: [u8; 12] = nonce.as_ref().try_into().unwrap();
                assert!(nonces.insert(n), "a nonce repeated");

                // rind opens it under the nonce returned.
                let mut opened = sealed.clone();
                let theirs_nonce = rind::aead::Nonce::assume_unique_for_key(n);
                assert_eq!(
                    reference
                        .open_in_place(theirs_nonce, &aad, &mut opened)
                        .unwrap(),
                    plaintext
                );

                // The key opens it too, under the nonce as received, and
                // refuses a flipped byte or another nonce.
                let mut opened = sealed.clone();
                assert_eq!(
                    key.open_in_place(aead::RandomNonce::from(n), &aad, &mut opened)
                        .unwrap(),
                    plaintext
                );
                let mut flipped = sealed.clone();
                *flipped.last_mut().unwrap() ^= 1;
                assert_eq!(
                    key.open_in_place(nonce, &aad, &mut flipped),
                    Err(Error::DecryptFailed)
                );
                let mut other = n;
                other[0] ^= 1;
                let mut opened = sealed.clone();
                assert_eq!(
                    key.open_in_place(aead::RandomNonce::from(other), &aad, &mut opened),
                    Err(Error::DecryptFailed)
                );

                // A separate tag is the one rind seals under the same nonce.
                let mut separate = plaintext.clone();
                let (nonce, tag) = key.seal_in_place_separate_tag(&aad, &mut separate).unwrap();
                let n: [u8; 12] = nonce.as_ref().try_into().unwrap();
                assert!(nonces.insert(n), "a nonce repeated");
                let mut expected = plaintext.clone();
                let expected_tag = reference
                    .seal_in_place_separate_tag(
                        rind::aead::Nonce::assume_unique_for_key(n),
                        &aad,
                        &mut expected,
                    )
                    .unwrap();
                assert_eq!(separate, expected);
                assert_eq!(tag.as_ref(), expected_tag.as_ref());
            }
        }

        let mut short = [0xaa; 15];
        assert_eq!(
            key.open_in_place(aead::RandomNonce::from([0; 12]), &[], &mut short),
            Err(Error::DecryptFailed)
        );
        assert_eq!(short, [0xaa; 15]);
    }
}

/// TLS 1.3's nonce for `seq` (RFC 8446 section 5.3).
fn tls13_nonce(iv: [u8; 12], seq: u64) -> aead::Nonce {
    aead::Nonce::from_sequence(&iv, seq)
}

#[test]
fn tls_record_sealing_key_seals_as_rind_does() {
    use aead::{TlsProtocolId, TlsRecordSealingKey};

    for (ours, theirs) in AEADS {
        for len in 0..=33 {
            let key = bytes("key", len);
            let result = TlsRecordSealingKey::new(ours, TlsProtocolId::TLS13, &key);
            if ours.key_len() == 24 {
                // No TLS 1.3 cipher suite is AES-192-GCM.
                assert_eq!(result.err(), Some(Error::Unsupported));
            } else {
                same(&result, &rind::aead::Key::new(theirs, &key));
            }
        }
        if ours.key_len() == 24 {
            continue;
        }

        let key_value = bytes("key", ours.key_len());
        let reference = rind::aead::Key::new(theirs, &key_value).unwrap();
        let iv: [u8; 12] = bytes("iv", 12).try_into().unwrap();
        let mut key = TlsRecordSealingKey::new(ours, TlsProtocolId::TLS13, &key_value).unwrap();
        assert!(format!("{key:?}").starts_with("TlsRecordSealingKey { algorithm: Aes"));

        // Sequence numbers that increase, skipping some, seal as rind does;
        // each one not above the last, or the one that would wrap, is
        // refused, zeroing the record.
        let steps = [
            (0, true),
            (0, false),
            (1, true),
            (5, true),
            (5, false),
            (3, false),
            (6, true),
            (u64::MAX, false),
            (u64::MAX - 1, true),
            (u64::MAX - 1, false),
            (u64::MAX, false),
            (7, false),
        ];
        for (i, (seq, sealed)) in steps.into_iter().enumerate() {
            let plaintext = bytes(&format!("record {i}"), i * 7);
            let aad = bytes(&format!("header {i}"), 5);
            let mut ours_out = plaintext.clone();
            let result = match i % 2 {
                0 => key.seal_in_place_append_tag(tls13_nonce(iv, seq), &aad, &mut ours_out),
                _ => key
                    .seal_in_place_separate_tag(tls13_nonce(iv, seq), &aad, &mut ours_out)
                    .map(|tag| ours_out.extend_from_slice(tag.as_ref())),
            };
            if !sealed {
                assert_eq!(result, Err(Error::MessageLimitReached), "seq {seq}");
                assert_eq!(ours_out, vec![0; plaintext.len()]);
                continue;
            }
            result.unwrap();
            let mut theirs_nonce = [0; 12];
            theirs_nonce[4..].copy_from_slice(&seq.to_be_bytes());
            for (n, v) in theirs_nonce.iter_mut().zip(iv) {
                *n ^= v;
            }
            let mut theirs_out = plaintext.clone();
            reference
                .seal_in_place_append_tag(
                    rind::aead::Nonce::assume_unique_for_key(theirs_nonce),
                    &aad,
                    &mut theirs_out,
                )
                .unwrap();
            assert_eq!(ours_out, theirs_out, "seq {seq}");
        }
    }

    // The first nonce is taken for the IV, so it is sequence number 0
    // whatever it is.
    let mut key =
        TlsRecordSealingKey::new(&aead::AES_128_GCM, TlsProtocolId::TLS13, &[1; 16]).unwrap();
    let mut record = Vec::new();
    for seq in [0, 1] {
        key.seal_in_place_append_tag(tls13_nonce([9; 12], seq), b"", &mut record)
            .unwrap();
    }
    assert_eq!(
        key.seal_in_place_append_tag(tls13_nonce([9; 12], 0), b"", &mut record),
        Err(Error::MessageLimitReached)
    );
}

/// A QUIC packet sealing key seals as rind does, in any order of packet
/// numbers, and never twice under one packet number.
#[test]
fn quic_packet_sealing_key_seals_out_of_order_as_rind_does() {
    use aead::quic::{PacketSealingKey, SEAL_WINDOW};

    for (ours, theirs) in AEADS {
        for len in 0..=33 {
            let key = bytes("key", len);
            let iv = [3; 12];
            let result = PacketSealingKey::new(ours, &key, &iv);
            if ours.key_len() == 24 {
                // No QUIC cipher suite is AES-192-GCM.
                assert_eq!(result.err(), Some(Error::Unsupported));
            } else {
                same(&result, &rind::aead::Key::new(theirs, &key));
            }
        }
        if ours.key_len() == 24 {
            continue;
        }

        let key_value = bytes("key", ours.key_len());
        let reference = rind::aead::Key::new(theirs, &key_value).unwrap();
        let opening = aead::Key::new(ours, &key_value).unwrap();
        let iv: [u8; 12] = bytes("iv", 12).try_into().unwrap();
        let mut key = PacketSealingKey::new(ours, &key_value, &iv).unwrap();
        assert!(format!("{key:?}").starts_with("PacketSealingKey { algorithm: Aes"));

        // The first packet number is anything; later ones come in any
        // order, each sealed once, however far below the highest. Each is
        // sealed as rind's key seals it.
        let base = 1u64 << 40;
        let steps = [
            (base + 1, true),
            (base, true),
            (base + 1, false),
            (base, false),
            (base + 5, true),
            (base + 3, true),
            (base + 4, true),
            (base + 3, false),
            (base + 6, true),
            (base + SEAL_WINDOW + 6, true),
            // Just inside the window below the highest, and below it: a
            // number never sealed seals, a repeat does not.
            (base + 7, true),
            (base + 6, false),
            (base + 5, false),
            (base + 2, true),
            (base + 2, false),
            ((1 << 62) - 1, true),
            ((1 << 62) - 1, false),
            (1 << 62, true),
            (1 << 62, false),
            (u64::MAX, true),
            (u64::MAX, false),
            (base + SEAL_WINDOW + 6, false),
            (0, true),
            (0, false),
            (base + 1, false),
        ];
        for (i, (pn, sealed)) in steps.into_iter().enumerate() {
            let plaintext = bytes(&format!("packet {i}"), i * 7);
            let aad = bytes(&format!("header {i}"), 5);
            let mut ours_out = plaintext.clone();
            let result = key.seal_in_place_separate_tag(pn, &aad, &mut ours_out);
            if !sealed {
                assert_eq!(result.err(), Some(Error::MessageLimitReached), "pn {pn}");
                assert_eq!(ours_out, vec![0; plaintext.len()]);
                continue;
            }
            let tag = result.unwrap();
            let mut theirs_nonce = [0; 12];
            theirs_nonce[4..].copy_from_slice(&pn.to_be_bytes());
            for (n, v) in theirs_nonce.iter_mut().zip(iv) {
                *n ^= v;
            }
            let mut theirs_out = plaintext.clone();
            reference
                .seal_in_place_append_tag(
                    rind::aead::Nonce::assume_unique_for_key(theirs_nonce),
                    &aad,
                    &mut theirs_out,
                )
                .unwrap();
            let mut mine = ours_out.clone();
            mine.extend_from_slice(tag.as_ref());
            assert_eq!(mine, theirs_out, "pn {pn}");
            // The module's own key opens it.
            let opened = opening
                .open_in_place_separate_tag(tls13_nonce(iv, pn), &aad, tag, &mut ours_out)
                .unwrap();
            assert_eq!(opened, plaintext);
        }
    }
}

/// Packet numbers sealed in order, as a connection mostly does, and a key
/// whose first packet number is one, all seal; a packet number's slot in the
/// module's window is reused only after the window has moved past it.
#[test]
fn quic_packet_sealing_key_window_slides() {
    use aead::quic::{PacketSealingKey, SEAL_WINDOW};

    let mut key = PacketSealingKey::new(&aead::AES_128_GCM, &[1; 16], &[9; 12]).unwrap();
    let seal = |key: &mut PacketSealingKey, pn| {
        key.seal_in_place_separate_tag(pn, b"", &mut [0u8; 4])
            .map(|_| ())
    };
    for pn in 1..=3 * SEAL_WINDOW {
        seal(&mut key, pn).unwrap();
    }
    let top = 3 * SEAL_WINDOW;
    for pn in 1..=top {
        assert_eq!(seal(&mut key, pn), Err(Error::MessageLimitReached), "{pn}");
    }
    // Packet number 0 was never sealed, though far below the window.
    seal(&mut key, 0).unwrap();
    assert_eq!(seal(&mut key, 0), Err(Error::MessageLimitReached));
    // A jump past the whole window forgets nothing it should remember.
    let jump = top + 10 * SEAL_WINDOW + 3;
    seal(&mut key, jump).unwrap();
    assert_eq!(seal(&mut key, jump), Err(Error::MessageLimitReached));
    seal(&mut key, jump - 1).unwrap();
    seal(&mut key, jump - SEAL_WINDOW + 1).unwrap();
    // Just below the window, and the gap the jump skipped, were never sealed.
    seal(&mut key, jump - SEAL_WINDOW).unwrap();
    seal(&mut key, top + 1).unwrap();
    for pn in [jump - SEAL_WINDOW, top + 1, top, jump - 1] {
        assert_eq!(seal(&mut key, pn), Err(Error::MessageLimitReached), "{pn}");
    }
}

/// Sparse packet numbers below the window become one retired range each.
/// Once the key holds [`SEAL_RANGE_LIMIT`] of them, a fresh packet number
/// still seals: the oldest range is dropped and every packet number below
/// that floor is refused. A number still in the table is a repeat.
#[test]
fn quic_packet_sealing_key_bounds_retired_ranges() {
    use aead::quic::{PacketSealingKey, SEAL_RANGE_LIMIT, SEAL_WINDOW};

    let mut key = PacketSealingKey::new(&aead::AES_128_GCM, &[3; 16], &[5; 12]).unwrap();
    let seal = |key: &mut PacketSealingKey, pn| {
        key.seal_in_place_separate_tag(pn, b"", &mut [0u8; 4])
            .map(|_| ())
    };
    // Each step is one window above the last, so the previous packet number
    // falls out of the bitmap as its own range. After `SEAL_RANGE_LIMIT`
    // such steps the key holds that many ranges and the latest number.
    for i in 0..=SEAL_RANGE_LIMIT as u64 {
        seal(&mut key, i * SEAL_WINDOW).unwrap();
    }
    let next = (SEAL_RANGE_LIMIT as u64 + 1) * SEAL_WINDOW;
    seal(&mut key, next).unwrap();
    // The table is full again here, so packet 0 would be refused even
    // without the floor.
    assert_eq!(seal(&mut key, 0), Err(Error::MessageLimitReached));
    let top = SEAL_RANGE_LIMIT as u64 * SEAL_WINDOW;
    assert_eq!(seal(&mut key, top), Err(Error::MessageLimitReached));
    assert_eq!(seal(&mut key, next), Err(Error::MessageLimitReached));
    assert_eq!(seal(&mut key, SEAL_WINDOW), Err(Error::MessageLimitReached));
    // Filling the gap between the two oldest held ranges merges them and
    // frees a slot, so only the floor can refuse packet 0 now: a fresh
    // isolated number above the floor takes that slot.
    for pn in SEAL_WINDOW + 1..2 * SEAL_WINDOW {
        seal(&mut key, pn).unwrap();
    }
    assert_eq!(seal(&mut key, 0), Err(Error::MessageLimitReached));
    seal(&mut key, 2).unwrap();
    assert_eq!(seal(&mut key, 4), Err(Error::MessageLimitReached));
    // A slide whose leaving packet extends the newest range on a full
    // table adds no range, so it drops none: packet 0 is still held, and
    // refused as a repeat.
    let mut key = PacketSealingKey::new(&aead::AES_128_GCM, &[3; 16], &[5; 12]).unwrap();
    for i in 0..=SEAL_RANGE_LIMIT as u64 {
        seal(&mut key, i * SEAL_WINDOW).unwrap();
    }
    let top = SEAL_RANGE_LIMIT as u64 * SEAL_WINDOW;
    seal(&mut key, top - SEAL_WINDOW + 1).unwrap();
    seal(&mut key, top + 1).unwrap();
    assert_eq!(seal(&mut key, 0), Err(Error::MessageLimitReached));
    seal(&mut key, top + 2).unwrap();
    assert_eq!(seal(&mut key, top + 2), Err(Error::MessageLimitReached));
    // So the oldest range survives such a slide, and a delayed first seal
    // that extends it still seals: here the oldest range starts at 1 and
    // packet 0 was never sealed.
    let mut key = PacketSealingKey::new(&aead::AES_128_GCM, &[3; 16], &[5; 12]).unwrap();
    for i in 0..=SEAL_RANGE_LIMIT as u64 {
        seal(&mut key, i * SEAL_WINDOW + 1).unwrap();
    }
    let top = SEAL_RANGE_LIMIT as u64 * SEAL_WINDOW + 1;
    seal(&mut key, top - SEAL_WINDOW + 1).unwrap();
    seal(&mut key, top + 1).unwrap();
    seal(&mut key, 0).unwrap();
    for pn in [0, 1, SEAL_WINDOW + 1] {
        assert_eq!(seal(&mut key, pn), Err(Error::MessageLimitReached), "{pn}");
    }
    // A packet number above the floor that joins no held range is refused
    // while the table is full.
    assert_eq!(seal(&mut key, 3), Err(Error::MessageLimitReached));
}

/// Against a set of every packet number sealed: runs in order, jumps of a
/// window or more, revisits inside the window and far below it, and the
/// ends of `u64`, in a seeded order. A packet number seals exactly when it
/// was never sealed under the key.
#[test]
fn quic_packet_sealing_key_refuses_exactly_the_repeats() {
    use aead::quic::{PacketSealingKey, SEAL_WINDOW};
    use std::collections::BTreeSet;

    let mut key = PacketSealingKey::new(&aead::AES_128_GCM, &[2; 16], &[4; 12]).unwrap();
    let mut sealed = BTreeSet::new();
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut top = 0u64;
    for i in 0..20_000u32 {
        let r = next();
        let pn = match r % 8 {
            // Mostly in order, sometimes skipping a few.
            0..=3 => top.saturating_add(1 + (r >> 8) % 3),
            // Inside the window.
            4 => top.saturating_sub((r >> 8) % SEAL_WINDOW),
            // Below it, near or far.
            5 => top.saturating_sub(SEAL_WINDOW + (r >> 8) % (4 * SEAL_WINDOW)),
            6 => (r >> 8) % top.max(1),
            // A jump of a window or more, rarely to the end of u64.
            _ if (r >> 8) % 64 == 0 => u64::MAX - (r >> 16) % 3,
            _ => top.saturating_add(SEAL_WINDOW + (r >> 8) % (3 * SEAL_WINDOW)),
        };
        let fresh = !sealed.contains(&pn);
        // A fresh number above the highest sealed or inside the window
        // never depends on retired history, so it must seal.
        let must_seal = fresh && (pn > top || top - pn < SEAL_WINDOW);
        let result = key.seal_in_place_separate_tag(pn, b"", &mut [0u8; 1]);
        if result.is_ok() {
            assert!(fresh, "step {i}, pn {pn} was already sealed");
            sealed.insert(pn);
            top = top.max(pn);
        } else {
            assert!(!must_seal, "step {i}, fresh pn {pn} near top {top} refused");
            // A repeat, a number below the key's retirement floor, or a fresh
            // number below the window that the key will not remember because
            // it already holds `SEAL_RANGE_LIMIT` retired ranges.
            assert_eq!(
                result.err(),
                Some(Error::MessageLimitReached),
                "step {i}, pn {pn}"
            );
        }
        if top > u64::MAX - 8 {
            // Start the next stretch on a fresh key, from low numbers.
            key = PacketSealingKey::new(&aead::AES_128_GCM, &[2; 16], &[4; 12]).unwrap();
            sealed.clear();
            top = 0;
        }
    }
}

/// The break build lowers a randomized-nonce key's limit from 2^32 seals
/// to 2^10, so this reaches it.
#[cfg(feature = "__break_tests")]
#[test]
fn randomized_nonce_key_stops_at_its_limit() {
    let key = aead::RandomizedNonceKey::new(&aead::AES_128_GCM, &[3; 16]).unwrap();
    let mut last = None;
    for i in 0..1 << 10 {
        let mut in_out = vec![i as u8];
        let nonce = key.seal_in_place_append_tag(b"", &mut in_out).unwrap();
        last = Some((nonce, in_out));
    }
    let mut in_out = b"one too many".to_vec();
    assert_eq!(
        key.seal_in_place_append_tag(b"", &mut in_out).err(),
        Some(Error::MessageLimitReached)
    );
    assert_eq!(in_out, [0; 12]);
    assert_eq!(
        key.seal_in_place_separate_tag(b"", &mut in_out).err(),
        Some(Error::MessageLimitReached)
    );

    // It still opens, and a new key seals again.
    let (nonce, mut sealed) = last.unwrap();
    assert_eq!(key.open_in_place(nonce, b"", &mut sealed).unwrap(), [0xff]);
    let key = aead::RandomizedNonceKey::new(&aead::AES_128_GCM, &[3; 16]).unwrap();
    key.seal_in_place_append_tag(b"", &mut in_out).unwrap();
}
