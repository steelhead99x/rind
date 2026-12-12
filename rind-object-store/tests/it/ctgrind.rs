//! Constant-time checks for each secret path, run under valgrind by
//! `admin/ctgrind`.
//!
//! Secret inputs are marked undefined, so memcheck flags any branch or memory
//! index that depends on them. Outputs that are public by design are marked
//! defined before the test checks them. rind itself marks the private keys it
//! parses.

use aws_lc_rs::{hmac, rand, signature};
use crabgrind::memcheck::{self, MemState};
use crabgrind::valgrind::{self, RunningMode};
use object_store::client::{DigestAlgorithm, SigningAlgorithm};
use rustls_pki_types::PrivateKeyDer;
use rustls_pki_types::pem::PemObject;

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

#[test]
fn hmac() {
    let key = *b"AWS4wJalrXUtnFEMI/K7MDENG/bPxRfiCYEXAMPLEKEY";
    let expected = hmac::sign(&hmac::Key::new(hmac::HMAC_SHA256, &key), b"20260101");

    secret(&key);
    let mut context = rind_object_store::default_provider()
        .hmac(DigestAlgorithm::Sha256, &key)
        .unwrap();
    context.update(b"2026");
    context.update(b"0101");
    let tag = context.finish().unwrap();

    public(tag);
    assert_eq!(tag, expected.as_ref());
}

/// Marks secret each base64 character of `pem`'s RSA key whose bits all come
/// from its private integers, the private exponent through the CRT
/// coefficient. The DER structure around them stays public, as it does for
/// DER keys. `pem` is one LF-ended, 64-character-wrapped section.
fn secret_base64(pem: &[u8]) {
    let der = match PrivateKeyDer::from_pem_slice(pem).unwrap() {
        PrivateKeyDer::Pkcs8(key) => key.secret_pkcs8_der().to_vec(),
        PrivateKeyDer::Pkcs1(key) => key.secret_pkcs1_der().to_vec(),
        _ => unreachable!(),
    };
    // RSAPrivateKey, the SEQUENCE ending the DER that starts last (PKCS#8
    // wraps one): version, n, e, d, p, q, dp, dq, qinv.
    let mut at = (0..der.len() - 4)
        .rfind(|&s| {
            der[s..s + 2] == [0x30, 0x82]
                && s + 4 + usize::from(u16::from_be_bytes([der[s + 2], der[s + 3]])) == der.len()
        })
        .unwrap()
        + 4;
    let mut secret_bytes = Vec::new();
    for field in 0..9 {
        assert_eq!(der[at], 0x02, "INTEGER");
        let (len, header) = match der[at + 1] {
            n @ 0..=0x7f => (n as usize, 2),
            0x81 => (der[at + 2] as usize, 3),
            0x82 => (u16::from_be_bytes([der[at + 2], der[at + 3]]) as usize, 4),
            _ => unreachable!(),
        };
        if field >= 3 {
            secret_bytes.push(at + header..at + header + len);
        }
        at += header + len;
    }
    assert_eq!(at, der.len());
    let body = pem.iter().position(|&c| c == b'\n').unwrap() + 1;
    // Each base64 character carries 6 bits, 64 characters to a line.
    for c in 0..der.len() * 8 / 6 {
        let bits = 6 * c..6 * c + 6;
        if secret_bytes
            .iter()
            .any(|bytes| 8 * bytes.start <= bits.start && bits.end <= 8 * bytes.end)
        {
            secret(&pem[body + c + c / 64]);
        }
    }
}

#[test]
fn rs256() {
    for pem in [
        &include_bytes!("../data/rsa2048.pkcs8.pem")[..],
        &include_bytes!("../data/rsa2048.pkcs1.pem")[..],
    ] {
        let reference = match PrivateKeyDer::from_pem_slice(pem).unwrap() {
            PrivateKeyDer::Pkcs8(key) => {
                signature::RsaKeyPair::from_pkcs8(key.secret_pkcs8_der()).unwrap()
            }
            PrivateKeyDer::Pkcs1(key) => {
                signature::RsaKeyPair::from_der(key.secret_pkcs1_der()).unwrap()
            }
            _ => unreachable!(),
        };
        let pem = pem.to_vec();
        secret_base64(&pem);
        let signer = rind_object_store::default_provider()
            .sign(SigningAlgorithm::RS256, &pem)
            .unwrap();
        let signature = signer.sign(b"message").unwrap();
        public(&signature[..]);

        // RSASSA-PKCS1-v1_5 is deterministic, so the signatures must match exactly.
        let mut expected = vec![0; reference.public_modulus_len()];
        reference
            .sign(
                &signature::RSA_PKCS1_SHA256,
                &rand::SystemRandom::new(),
                b"message",
                &mut expected,
            )
            .unwrap();
        assert_eq!(signature, expected);
    }
}
