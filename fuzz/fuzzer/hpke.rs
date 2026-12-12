#![no_main]

//! HPKE against rustls's aws-lc-rs provider, which builds RFC 9180 from
//! aws-lc's primitives (aws-lc-rs exposes no HPKE of its own), and hpke-rs
//! over RustCrypto, which shares no code with rind: each side opens what the
//! others seal, and a tampered encapsulated key or ciphertext fails on both
//! or opens to the same plaintext on both. hpke-rs's RustCrypto backend has
//! no P-521, and it checks only what rind opens. The post-quantum KEMs, which
//! neither rustls nor RustCrypto's backend has, run against hpke-rs over
//! libcrux alone, in every mode rind has: seal, open, export, and malformed
//! encapsulated keys, public keys, ciphertexts, and AAD.

use hpke_rs::hpke_types::{AeadAlgorithm, KdfAlgorithm, KemAlgorithm};
use hpke_rs::libcrux::HpkeLibcrux;
use hpke_rs::rustcrypto::HpkeRustCrypto;
use hpke_rs::{Hpke, Mode};
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary, fuzz_target};
use rind::hpke::*;
use rustls::crypto::aws_lc_rs::hpke::ALL_SUPPORTED_SUITES;
use rustls::crypto::hpke::{EncapsulatedSecret, HpkePrivateKey, HpkePublicKey};

mod edit;

/// Ours, in the order of aws-lc-rs's `ALL_SUPPORTED_SUITES`.
const SUITES: [(&Kem, Suite); 12] = [
    suite(&DHKEM_P256_HKDF_SHA256, &HKDF_SHA256, &AES_128_GCM),
    suite(&DHKEM_P256_HKDF_SHA256, &HKDF_SHA256, &AES_256_GCM),
    suite(&DHKEM_P256_HKDF_SHA256, &HKDF_SHA256, &CHACHA20_POLY1305),
    suite(&DHKEM_P384_HKDF_SHA384, &HKDF_SHA384, &AES_128_GCM),
    suite(&DHKEM_P384_HKDF_SHA384, &HKDF_SHA384, &AES_256_GCM),
    suite(&DHKEM_P384_HKDF_SHA384, &HKDF_SHA384, &CHACHA20_POLY1305),
    suite(&DHKEM_P521_HKDF_SHA512, &HKDF_SHA512, &AES_128_GCM),
    suite(&DHKEM_P521_HKDF_SHA512, &HKDF_SHA512, &AES_256_GCM),
    suite(&DHKEM_P521_HKDF_SHA512, &HKDF_SHA512, &CHACHA20_POLY1305),
    suite(&DHKEM_X25519_HKDF_SHA256, &HKDF_SHA256, &AES_128_GCM),
    suite(&DHKEM_X25519_HKDF_SHA256, &HKDF_SHA256, &AES_256_GCM),
    suite(&DHKEM_X25519_HKDF_SHA256, &HKDF_SHA256, &CHACHA20_POLY1305),
];

const fn suite(kem: &'static Kem, kdf: &'static Kdf, aead: &'static Aead) -> (&'static Kem, Suite) {
    (kem, Suite { kdf, aead })
}

/// hpke-rs's suite of `SUITES[index]`, or `None` for P-521's.
fn independent(index: usize) -> Option<Hpke<HpkeRustCrypto>> {
    let (kem, kdf) = match index / 3 {
        0 => (KemAlgorithm::DhKemP256, KdfAlgorithm::HkdfSha256),
        1 => (KemAlgorithm::DhKemP384, KdfAlgorithm::HkdfSha384),
        2 => return None,
        _ => (KemAlgorithm::DhKem25519, KdfAlgorithm::HkdfSha256),
    };
    let aead = [
        AeadAlgorithm::Aes128Gcm,
        AeadAlgorithm::Aes256Gcm,
        AeadAlgorithm::ChaCha20Poly1305,
    ][index % 3];
    Some(Hpke::new(Mode::Base, kem, kdf, aead))
}

/// The post-quantum KEMs and hpke-rs's names for them, which draft-ietf-hpke-pq
/// gives the same codepoints.
const PQ_KEMS: [(&Kem, KemAlgorithm); 4] = [
    (&ML_KEM_512, KemAlgorithm::MlKem512),
    (&ML_KEM_768, KemAlgorithm::MlKem768),
    (&ML_KEM_1024, KemAlgorithm::MlKem1024),
    (&MLKEM768_X25519, KemAlgorithm::XWingDraft06),
];
const KDFS: [(&Kdf, KdfAlgorithm); 3] = [
    (&HKDF_SHA256, KdfAlgorithm::HkdfSha256),
    (&HKDF_SHA384, KdfAlgorithm::HkdfSha384),
    (&HKDF_SHA512, KdfAlgorithm::HkdfSha512),
];
/// `None` is export-only.
const AEADS: [(Option<&Aead>, AeadAlgorithm); 4] = [
    (Some(&AES_128_GCM), AeadAlgorithm::Aes128Gcm),
    (Some(&AES_256_GCM), AeadAlgorithm::Aes256Gcm),
    (Some(&CHACHA20_POLY1305), AeadAlgorithm::ChaCha20Poly1305),
    (None, AeadAlgorithm::HpkeExport),
];

#[derive(Arbitrary, Debug)]
struct Input {
    suite: u8,
    ikm: Vec<u8>,
    info: Vec<u8>,
    aad: Vec<u8>,
    plaintext: Vec<u8>,
    enc: edit::Edit,
    ciphertext: edit::Edit,
    peer: Vec<u8>,
    // Only the post-quantum arms read these, after the fields the DHKEMs'
    // saved corpus decodes.
    kdf: u8,
    aead: u8,
    context: Vec<u8>,
    len: u16,
    public_key: edit::Edit,
}

fuzz_target!(|input: Input| {
    let index = usize::from(input.suite) % (SUITES.len() + PQ_KEMS.len());
    if let Some(pq) = index.checked_sub(SUITES.len()) {
        return post_quantum(PQ_KEMS[pq], &input);
    }
    let ((kem, suite), theirs) = (SUITES[index], ALL_SUPPORTED_SUITES[index]);
    let private_key = PrivateKey::derive(kem, &input.ikm).unwrap();
    let public_key = private_key.public_key();
    let their_private = || HpkePrivateKey::from(private_key.to_bytes().as_ref().to_vec());
    let their_public = HpkePublicKey(public_key.as_ref().to_vec());
    let mut independent = independent(index);
    let independent_private =
        hpke_rs::HpkePrivateKey::new(private_key.to_bytes().as_ref().to_vec());
    let independent_public = hpke_rs::HpkePublicKey::new(public_key.as_ref().to_vec());

    // hpke-rs derives the same key, where it takes the IKM.
    if let Some(Ok(pair)) = independent
        .as_ref()
        .map(|hpke| hpke.derive_key_pair(&input.ikm))
    {
        assert_eq!(pair.into_keys().1.as_slice(), public_key.as_ref());
    }

    // Ours opens what theirs seals, tampered with or not, as theirs does.
    let (enc, ciphertext) = theirs
        .seal(&input.info, &input.aad, &input.plaintext, &their_public)
        .unwrap();
    let mut enc = enc.0;
    let mut ciphertext = ciphertext;
    let changed = input.enc.apply(&mut enc) | input.ciphertext.apply(&mut ciphertext);
    let ours = Recipient::new(suite, &private_key, &enc, &input.info).and_then(|mut recipient| {
        let mut in_out = ciphertext.clone();
        recipient
            .open_in_place(&input.aad, &mut in_out)
            .map(|plaintext| plaintext.to_vec())
    });
    if !changed {
        assert_eq!(ours.as_deref(), Ok(&input.plaintext[..]));
    }
    // Both take or refuse `enc` alike, compressed and hybrid points included.
    let enc = EncapsulatedSecret(enc);
    assert_eq!(
        Recipient::new(suite, &private_key, &enc.0, &input.info).is_ok(),
        theirs
            .setup_opener(&enc, &input.info, &their_private())
            .is_ok(),
    );
    let theirs_opened = theirs.open(&enc, &input.info, &input.aad, &ciphertext, &their_private());
    if let (Ok(ours), Some(hpke)) = (&ours, &mut independent) {
        let opened = hpke
            .setup_receiver(&enc.0, &independent_private, &input.info, None, None, None)
            .and_then(|mut receiver| receiver.open(&input.aad, &ciphertext));
        assert_eq!(opened.as_ref(), Ok(ours));
    }
    assert_eq!(ours.ok(), theirs_opened.ok());

    // Theirs opens what ours seals.
    let (enc, mut sender) = Sender::new(suite, public_key, &input.info).unwrap();
    let mut sealed = input.plaintext.clone();
    sender
        .seal_in_place_append_tag(&input.aad, &mut sealed)
        .unwrap();
    let enc = EncapsulatedSecret(enc.as_ref().to_vec());
    let opened = theirs.open(&enc, &input.info, &input.aad, &sealed, &their_private());
    assert_eq!(opened.unwrap(), input.plaintext);

    // Each of rind and hpke-rs opens what the other seals.
    if let Some(hpke) = &mut independent {
        let mut receiver = hpke
            .setup_receiver(&enc.0, &independent_private, &input.info, None, None, None)
            .unwrap();
        assert_eq!(receiver.open(&input.aad, &sealed).unwrap(), input.plaintext);

        let (enc, mut sender) = hpke
            .setup_sender(&independent_public, &input.info, None, None, None)
            .unwrap();
        let mut sealed = sender.seal(&input.aad, &input.plaintext).unwrap();
        let mut recipient = Recipient::new(suite, &private_key, &enc, &input.info).unwrap();
        let opened = recipient.open_in_place(&input.aad, &mut sealed).unwrap();
        assert_eq!(opened, &input.plaintext[..]);
    }

    // Both take or refuse a peer's public key alike.
    let ours = PublicKey::new(kem, &input.peer)
        .and_then(|peer| Sender::new(suite, &peer, &input.info))
        .is_ok();
    if input.peer.len() == public_key.as_ref().len() && !hybrid(kem, &input.peer) {
        let theirs = theirs
            .setup_sealer(&input.info, &HpkePublicKey(input.peer))
            .is_ok();
        assert_eq!(ours, theirs);
    } else {
        assert!(!ours);
    }
});

/// Whether `point` is a NIST KEM's point in X9.62's hybrid form, which
/// aws-lc-rs takes as a public key and rind refuses, since RFC 9180 defines
/// only the uncompressed point and the KEM context hashes a key as sent, so
/// that no recipient opens what aws-lc-rs seals to one.
fn hybrid(kem: &Kem, point: &[u8]) -> bool {
    !core::ptr::eq(kem, &DHKEM_X25519_HKDF_SHA256) && matches!(point.first(), Some(6 | 7))
}

/// The post-quantum `kem` against hpke-rs over libcrux, the only HPKE that
/// runs draft-ietf-hpke-pq, in the suite `input` picks. Every input costs a
/// few KEM operations, so a long one only lengthens the hashes and the AEAD.
fn post_quantum((kem, their_kem): (&'static Kem, KemAlgorithm), input: &Input) {
    let (kdf, their_kdf) = KDFS[usize::from(input.kdf) % KDFS.len()];
    let (aead, their_aead) = AEADS[usize::from(input.aead) % AEADS.len()];
    // An export is at most 255 hash lengths; the cost is the hashing.
    let len = usize::from(input.len) % 1024;
    let mut theirs = Hpke::<HpkeLibcrux>::new(Mode::Base, their_kem, their_kdf, their_aead);
    let info = &input.info[..];
    let aad = &input.aad[..];
    let context = &input.context[..];

    // `DeriveKeyPair` gives the same key, whatever the length of the IKM.
    let private_key = PrivateKey::derive(kem, &input.ikm).unwrap();
    let public_key = private_key.public_key();
    let (their_private, their_public) = theirs.derive_key_pair(&input.ikm).unwrap().into_keys();
    assert_eq!(public_key.as_ref(), their_public.as_slice());
    let loaded = PrivateKey::from_bytes(kem, their_private.as_slice()).unwrap();
    assert_eq!(loaded.public_key().as_ref(), public_key.as_ref());
    let their_private = hpke_rs::HpkePrivateKey::new(private_key.to_bytes().as_ref().to_vec());
    let their_public = hpke_rs::HpkePublicKey::new(public_key.as_ref().to_vec());

    let export = |f: &mut dyn FnMut(&mut [u8]) -> Result<(), rind::Error>| {
        let mut out = vec![0; len];
        f(&mut out).map(|()| out)
    };

    // The plaintext and the export rind's recipient gives, each refused or
    // given, as an implicitly rejected ciphertext gives both sides the same
    // unrelated key. `None` is a refused setup.
    let ours_of = |enc: &[u8], ciphertext: &[u8]| match aead {
        Some(aead) => {
            let mut recipient =
                Recipient::new(Suite { kdf, aead }, &private_key, enc, info).ok()?;
            let mut in_out = ciphertext.to_vec();
            let opened = recipient
                .open_in_place(aad, &mut in_out)
                .ok()
                .map(|plaintext| plaintext.to_vec());
            Some((
                opened,
                export(&mut |out| recipient.export(context, out)).ok(),
            ))
        }
        None => {
            let recipient = Exporter::recipient(kdf, &private_key, enc, info).ok()?;
            Some((None, export(&mut |out| recipient.export(context, out)).ok()))
        }
    };

    // Their sender to our recipient: the sealed message opens with their
    // export, then, with `enc` and the ciphertext tampered with or not, both
    // refuse, or both agree on the plaintext and export.
    let (enc, mut their_sender) = theirs
        .setup_sender(&their_public, info, None, None, None)
        .unwrap();
    let their_export = their_sender.export(context, len).unwrap();
    let sealed = aead.map(|_| their_sender.seal(aad, &input.plaintext).unwrap());
    let clean = ours_of(&enc, sealed.as_deref().unwrap_or_default());
    assert_eq!(
        clean,
        Some((
            sealed.as_ref().map(|_| input.plaintext.clone()),
            Some(their_export)
        ))
    );
    let mut ciphertext = sealed.unwrap_or_default();
    let mut enc = enc;
    let changed = input.enc.apply(&mut enc) | input.ciphertext.apply(&mut ciphertext);
    if changed {
        let ours = ours_of(&enc, &ciphertext);
        let mut their_receiver =
            theirs.setup_receiver(&enc, &their_private, info, None, None, None);
        let theirs_out = their_receiver.as_mut().ok().map(|receiver| {
            (
                aead.and_then(|_| receiver.open(aad, &ciphertext).ok()),
                receiver.export(context, len).ok(),
            )
        });
        // libcrux refuses a well-formed X-Wing encapsulation whose X25519
        // share is non-contributory, which rind takes, and nothing else.
        let policy = ours.is_some() && theirs_out.is_none() && non_contributory(kem, &enc);
        if !policy {
            assert_eq!(ours, theirs_out, "an enc of {} bytes", enc.len());
        }
    }

    // Theirs opens what ours seals.
    let (enc, our_export, sealed) = match aead {
        Some(aead) => {
            let (enc, mut sender) = Sender::new(Suite { kdf, aead }, public_key, info).unwrap();
            let mut sealed = input.plaintext.clone();
            sender.seal_in_place_append_tag(aad, &mut sealed).unwrap();
            let exported = export(&mut |out| sender.export(context, out)).unwrap();
            (enc, exported, Some(sealed))
        }
        None => {
            let (enc, sender) = Exporter::sender(kdf, public_key, info).unwrap();
            (
                enc,
                export(&mut |out| sender.export(context, out)).unwrap(),
                None,
            )
        }
    };
    let mut receiver = theirs
        .setup_receiver(enc.as_ref(), &their_private, info, None, None, None)
        .unwrap();
    assert_eq!(receiver.export(context, len).unwrap(), our_export);
    if let (Some(sealed), Some(aead)) = (sealed, aead) {
        // Other AAD, with a receiver of each side that has opened nothing yet,
        // so that the AAD alone fails the open.
        let mut other = input.aad.clone();
        other.push(0);
        assert!(receiver.open(&other, &sealed).is_err());
        let mut recipient =
            Recipient::new(Suite { kdf, aead }, &private_key, enc.as_ref(), info).unwrap();
        assert!(
            recipient
                .open_in_place(&other, &mut sealed.clone())
                .is_err()
        );
        assert_eq!(receiver.open(aad, &sealed).unwrap(), input.plaintext);
    }

    // Both take or refuse a peer's public key alike, a fuzzer-written one or
    // a valid one tampered with, which reaches the modulus checks.
    let mut edited = public_key.as_ref().to_vec();
    input.public_key.apply(&mut edited);
    for peer in [&input.peer, &edited] {
        let ours = PublicKey::new(kem, peer)
            .and_then(|peer| match aead {
                Some(aead) => Sender::new(Suite { kdf, aead }, &peer, info).map(drop),
                None => Exporter::sender(kdf, &peer, info).map(drop),
            })
            .is_ok();
        let theirs = theirs
            .setup_sender(
                &hpke_rs::HpkePublicKey::new(peer.clone()),
                info,
                None,
                None,
                None,
            )
            .is_ok();
        // The same policy: rind takes a well-formed key libcrux refuses.
        if !(ours && !theirs && non_contributory(kem, peer)) {
            assert_eq!(ours, theirs, "public key of {} bytes", peer.len());
        }
    }
}

/// Whether `bytes` end in an X25519 share that gives an all-zero output, as
/// MLKEM768-X25519's encapsulated and public keys do. The draft takes it, as
/// rind does, and libcrux refuses it, the policy difference
/// `high::kem::xwing_non_contributory_shares` pins. The caller checks that rind
/// took the whole input, so its other parts are well formed.
fn non_contributory(kem: &Kem, bytes: &[u8]) -> bool {
    let Some(share) = core::ptr::eq(kem, &MLKEM768_X25519)
        .then(|| bytes.last_chunk::<32>())
        .flatten()
    else {
        return false;
    };
    libcrux_curve25519::ecdh(&mut [0; 32], share, &[1; 32]).is_err()
}
