#![no_main]

//! Each AEAD sealing one message through `aead::Sealer`, in pieces the
//! fuzzer cuts it into, against aws-lc-rs's and RustCrypto's one-shot seals
//! of the whole message, and opened by rind's one-shot open.

use aes_gcm::aead::consts::U12;
use aes_gcm::aead::{AeadInOut, KeyInit};
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary, fuzz_target};
use rind::aead::{Key, Nonce, Sealer};

fuzz_target!(|input: Input| {
    let (ours, theirs, independent): (_, _, Independent) = match input.algorithm {
        Algorithm::Aes128Gcm => (
            &rind::aead::AES_128_GCM,
            &aws_lc_rs::aead::AES_128_GCM,
            rustcrypto::<aes_gcm::AesGcm<::aes::Aes128, U12>>,
        ),
        Algorithm::Aes192Gcm => (
            &rind::aead::AES_192_GCM,
            &aws_lc_rs::aead::AES_192_GCM,
            rustcrypto::<aes_gcm::AesGcm<::aes::Aes192, U12>>,
        ),
        Algorithm::Aes256Gcm => (
            &rind::aead::AES_256_GCM,
            &aws_lc_rs::aead::AES_256_GCM,
            rustcrypto::<aes_gcm::AesGcm<::aes::Aes256, U12>>,
        ),
        Algorithm::ChaCha20Poly1305 => (
            &rind::aead::CHACHA20_POLY1305,
            &aws_lc_rs::aead::CHACHA20_POLY1305,
            rustcrypto::<chacha20poly1305::ChaCha20Poly1305>,
        ),
    };
    let key = &input.key[..ours.key_len()];
    let nonce = || Nonce::assume_unique_for_key(input.nonce);
    let plain = input.pieces.concat();

    let ours = Key::new(ours, key).unwrap();
    let mut sealer = Sealer::new(&ours, nonce(), &input.aad).unwrap();
    let mut sealed = Vec::new();
    for mut piece in input.pieces {
        sealer.update(&mut piece).unwrap();
        sealed.extend(piece);
    }
    sealed.extend(sealer.finish().as_ref());

    let mut theirs_sealed = plain.clone();
    aws_lc_rs::aead::LessSafeKey::new(aws_lc_rs::aead::UnboundKey::new(theirs, key).unwrap())
        .seal_in_place_append_tag(
            aws_lc_rs::aead::Nonce::assume_unique_for_key(input.nonce),
            aws_lc_rs::aead::Aad::from(&input.aad),
            &mut theirs_sealed,
        )
        .unwrap();
    assert_eq!(sealed, theirs_sealed);
    assert_eq!(sealed, independent(key, &input.nonce, &input.aad, &plain));

    let opened = ours
        .open_in_place(nonce(), &input.aad, &mut sealed)
        .unwrap();
    assert_eq!(opened, plain);
});

/// RustCrypto's one-shot seal: the ciphertext, then the tag.
type Independent = fn(&[u8], &[u8; 12], &[u8], &[u8]) -> Vec<u8>;

fn rustcrypto<A: AeadInOut + KeyInit>(
    key: &[u8],
    nonce: &[u8; 12],
    aad: &[u8],
    plain: &[u8],
) -> Vec<u8> {
    let mut out = plain.to_vec();
    let tag = A::new_from_slice(key)
        .unwrap()
        .encrypt_inout_detached(
            nonce.as_slice().try_into().unwrap(),
            aad,
            out.as_mut_slice().into(),
        )
        .unwrap();
    out.extend_from_slice(&tag);
    out
}

#[derive(Arbitrary, Debug)]
struct Input {
    algorithm: Algorithm,
    key: [u8; 32],
    nonce: [u8; 12],
    aad: Vec<u8>,
    pieces: Vec<Vec<u8>>,
}

#[derive(Arbitrary, Debug)]
enum Algorithm {
    Aes128Gcm,
    Aes192Gcm,
    Aes256Gcm,
    ChaCha20Poly1305,
}
