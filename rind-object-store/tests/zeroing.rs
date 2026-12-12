//! Checks that reading a PEM key for RS256 wipes the base64 and DER it copies
//! before freeing them, whether the key loads or not.
//!
//! It records the blocks freed while the call runs, as rind-aws-lc-rs's
//! `tests/zeroing.rs` does, and looks in them for the key's bytes. Its own
//! binary, since the recording allocator is global.

#[path = "../../rind/tests/freed/mod.rs"]
mod freed;

use object_store::client::SigningAlgorithm;
use rustls_pki_types::PrivateKeyDer;
use rustls_pki_types::pem::PemObject;

#[global_allocator]
static ALLOCATOR: freed::Record = freed::Record;

const PKCS8: &str = include_str!("data/rsa2048.pkcs8.pem");
const PKCS1: &str = include_str!("data/rsa2048.pkcs1.pem");

/// How many bytes of a secret are looked for.
const NEEDLE_LEN: usize = 16;

/// The check sees a secret left on the heap, so a clean result means something.
#[test]
fn detects_a_leak() {
    let copy = vec![7u8; 64];
    assert_eq!(freed::leaks(&[&[7; NEEDLE_LEN]], || drop(copy)), 1);
}

#[test]
fn rs256() {
    let provider = rind_object_store::default_provider();
    for pem in [PKCS8, PKCS1] {
        let der = match PrivateKeyDer::from_pem_slice(pem.as_bytes()).unwrap() {
            PrivateKeyDer::Pkcs8(key) => key.secret_pkcs8_der().to_vec(),
            PrivateKeyDer::Pkcs1(key) => key.secret_pkcs1_der().to_vec(),
            _ => unreachable!(),
        };
        // Past the modulus and public exponent, in the private integers.
        let middle = der.len() / 2;
        let der_needle = &der[middle..middle + NEEDLE_LEN];
        // A run of base64 from the middle of the body, within one line.
        let line = pem.lines().nth(pem.lines().count() / 2).unwrap();
        let base64_needle = &line.as_bytes()[..NEEDLE_LEN];
        let needles = [der_needle, base64_needle];

        // Invalid base64 after the private exponent has begun to decode, and
        // valid base64 of a key that does not parse.
        let mut bad_base64 = pem.to_owned();
        let at = pem.find(line).unwrap() + 40;
        bad_base64.replace_range(at..at + 1, "!");
        let mut bad_key = pem.to_owned();
        let at = pem.find('\n').unwrap() + 1;
        bad_key.replace_range(at..at + 1, "N");
        for (input, signs, what) in [
            (pem, true, "valid"),
            (bad_base64.as_str(), false, "invalid base64"),
            (bad_key.as_str(), false, "invalid key"),
        ] {
            let leaked = freed::leaks(&needles, || {
                let signer = provider.sign(SigningAlgorithm::RS256, input.as_bytes());
                assert_eq!(signer.is_ok(), signs, "{what}");
            });
            assert_eq!(leaked, 0, "{what}");
        }
    }
}
