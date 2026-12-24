// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::{Error, aead, hkdf, hpke::*};

use crate::unit::ct;

const KEMS: [&Kem; 8] = [
    &DHKEM_X25519_HKDF_SHA256,
    &DHKEM_P256_HKDF_SHA256,
    &DHKEM_P384_HKDF_SHA384,
    &DHKEM_P521_HKDF_SHA512,
    &ML_KEM_512,
    &ML_KEM_768,
    &ML_KEM_1024,
    &MLKEM768_X25519,
];

/// Bytes derived from a secret, released for comparing.
fn public(bytes: &[u8]) -> Vec<u8> {
    let mut bytes = bytes.to_vec();
    ct::public_slice(&mut bytes);
    bytes
}

fn exported(export: impl FnOnce(&mut [u8]) -> Result<(), Error>, len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    export(&mut out).unwrap();
    public(&out)
}

fn opened(recipient: &mut Recipient, aad: &[u8], ct: &[u8]) -> Result<Vec<u8>, Error> {
    let mut in_out = ct.to_vec();
    recipient
        .open_in_place(aad, &mut in_out)
        .map(|pt| public(pt))
}

#[test]
fn suite_and_info_bind() {
    let private_key = PrivateKey::generate(&DHKEM_P256_HKDF_SHA256).unwrap();
    let suite = Suite {
        kdf: &HKDF_SHA256,
        aead: &AES_128_GCM,
    };
    let (enc, mut sender) = Sender::new(suite, private_key.public_key(), b"info").unwrap();
    let mut sealed = b"hello".to_vec();
    sender.seal_in_place_append_tag(b"", &mut sealed).unwrap();

    let other_kdf = Suite {
        kdf: &HKDF_SHA384,
        ..suite
    };
    for (suite, info) in [(other_kdf, &b"info"[..]), (suite, b"other")] {
        let mut recipient = Recipient::new(suite, &private_key, enc.as_ref(), info).unwrap();
        assert_eq!(
            opened(&mut recipient, b"", &sealed),
            Err(Error::DecryptFailed)
        );
    }
}

#[test]
fn failed_open_keeps_sequence() {
    let private_key = PrivateKey::generate(&DHKEM_X25519_HKDF_SHA256).unwrap();
    let suite = Suite {
        kdf: &HKDF_SHA256,
        aead: &CHACHA20_POLY1305,
    };
    let (enc, mut sender) = Sender::new(suite, private_key.public_key(), b"").unwrap();
    let mut recipient = Recipient::new(suite, &private_key, enc.as_ref(), b"").unwrap();
    let mut first = b"first".to_vec();
    sender.seal_in_place_append_tag(b"", &mut first).unwrap();
    let mut second = b"second".to_vec();
    sender.seal_in_place_append_tag(b"", &mut second).unwrap();

    assert_eq!(
        opened(&mut recipient, b"", &second),
        Err(Error::DecryptFailed)
    );
    assert_eq!(
        opened(&mut recipient, b"", &[0; 15]),
        Err(Error::DecryptFailed)
    );
    assert_eq!(opened(&mut recipient, b"", &first).unwrap(), b"first");
    assert_eq!(
        opened(&mut recipient, b"", &first),
        Err(Error::DecryptFailed)
    );
    assert_eq!(opened(&mut recipient, b"", &second).unwrap(), b"second");
}

#[test]
// Catches the panic, which a `panic = "abort"` target such as wasm cannot.
#[cfg(panic = "unwind")]
fn panicking_append_spends_nonce() {
    /// A buffer with no room for a tag, whose `extend` panics.
    struct NoRoom(Vec<u8>);

    impl AsMut<[u8]> for NoRoom {
        fn as_mut(&mut self) -> &mut [u8] {
            &mut self.0
        }
    }

    impl<'a> Extend<&'a u8> for NoRoom {
        fn extend<I: IntoIterator<Item = &'a u8>>(&mut self, _: I) {
            panic!("no room for the tag");
        }
    }

    let private_key = PrivateKey::generate(&DHKEM_X25519_HKDF_SHA256).unwrap();
    let suite = Suite {
        kdf: &HKDF_SHA256,
        aead: &AES_128_GCM,
    };
    let (_, mut sender) = Sender::new(suite, private_key.public_key(), b"").unwrap();
    let mut lost = NoRoom(vec![0; 16]);
    let sealed = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
        sender.seal_in_place_append_tag(b"", &mut lost)
    }));
    assert!(sealed.is_err());

    // Both stream ciphers: the next message's keystream would repeat
    // the encrypted one's under the same nonce.
    let mut next = vec![0; 16];
    sender.seal_in_place_append_tag(b"", &mut next).unwrap();
    assert_ne!(lost.0, next[..16]);
}

#[test]
fn secret_decapsulation() {
    // Under `admin/ctgrind`, nothing may branch on or index by the
    // private key, the shared secret, or the keys and nonces derived from
    // it, opening a message included. `from_bytes` marks the key.
    let info = b"info";
    for kem in KEMS {
        let private_key = PrivateKey::generate(kem).unwrap();
        let scalar = public(private_key.to_bytes().as_ref());
        for suite in [
            Suite {
                kdf: &HKDF_SHA256,
                aead: &AES_128_GCM,
            },
            Suite {
                kdf: &HKDF_SHA512,
                aead: &CHACHA20_POLY1305,
            },
        ] {
            let (enc, mut sender) = Sender::new(suite, private_key.public_key(), info).unwrap();
            let mut sealed = b"message".to_vec();
            sender
                .seal_in_place_append_tag(b"aad", &mut sealed)
                .unwrap();

            let loaded = PrivateKey::from_bytes(kem, &scalar).unwrap();
            let mut recipient = Recipient::new(suite, &loaded, enc.as_ref(), info).unwrap();
            assert_eq!(opened(&mut recipient, b"aad", &sealed).unwrap(), b"message");
            assert_eq!(
                exported(|out| recipient.export(b"ctx", out), 32),
                exported(|out| sender.export(b"ctx", out), 32),
            );
            let exporter = Exporter::recipient(suite.kdf, &loaded, enc.as_ref(), info).unwrap();
            exported(|out| exporter.export(b"ctx", out), 32);
        }
    }
}

#[test]
fn secret_key_derivation() {
    // Under `admin/ctgrind`, nothing may branch on or index by `ikm` but
    // whether a NIST curve's candidate is in range, which is public.
    for kem in KEMS {
        let mut ikm = [0x5a; 66];
        let wanted = PrivateKey::derive(kem, &ikm).unwrap().public_key().clone();

        ct::secret_slice(&mut ikm);
        let key = PrivateKey::derive(kem, &ikm).unwrap();
        let scalar = public(key.to_bytes().as_ref());
        assert_eq!(key.public_key().as_ref(), wanted.as_ref());
        assert_eq!(
            PrivateKey::from_bytes(kem, &scalar)
                .unwrap()
                .public_key()
                .as_ref(),
            wanted.as_ref()
        );
    }
}

#[test]
fn debug_shows_no_secret() {
    let key = PrivateKey::derive(&DHKEM_P384_HKDF_SHA384, b"ikm").unwrap();
    assert_eq!(
        format!("{key:?}"),
        "PrivateKey { kem: DHKEM(P-384, HKDF-SHA384), .. }"
    );
    assert_eq!(format!("{:?}", key.to_bytes()), "PrivateKeyBytes(..)");
    let suite = Suite {
        kdf: &HKDF_SHA384,
        aead: &AES_256_GCM,
    };
    let (enc, sender) = Sender::new(suite, key.public_key(), b"").unwrap();
    assert_eq!(format!("{sender:?}"), "Sender { .. }");
    let recipient = Recipient::new(suite, &key, enc.as_ref(), b"").unwrap();
    assert_eq!(format!("{recipient:?}"), "Recipient { .. }");
    let (_, exporter) = Exporter::sender(&HKDF_SHA384, key.public_key(), b"").unwrap();
    assert_eq!(format!("{exporter:?}"), "Exporter { .. }");
}

#[test]
fn debug_shows_public_values() {
    // A suite's KDF and AEAD show as the algorithms they run.
    assert_eq!(
        format!("{HKDF_SHA384:?}"),
        format!("{:?}", hkdf::HKDF_SHA384)
    );
    assert_eq!(
        format!("{AES_256_GCM:?}"),
        format!("{:?}", aead::AES_256_GCM)
    );
    let key = PublicKey::new(&DHKEM_X25519_HKDF_SHA256, &[1; 32]).unwrap();
    assert_eq!(
        format!("{key:?}"),
        format!(
            "PublicKey {{ kem: DHKEM(X25519, HKDF-SHA256), key: {:?} }}",
            [1u8; 32]
        )
    );
    let suite = Suite {
        kdf: &HKDF_SHA256,
        aead: &AES_128_GCM,
    };
    let (enc, _) = Sender::new(suite, &key, b"").unwrap();
    assert_eq!(
        format!("{enc:?}"),
        format!("EncapsulatedKey({:?})", enc.as_ref())
    );
}
