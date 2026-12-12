//! Checks that the private-key copies rind-rcgen makes on the heap, beyond
//! the rind key it wraps, are wiped before they are freed: the PKCS#8 copy a
//! `KeyPair` keeps, the DER handed to it by value, and the base64 and DER its
//! PEM codec works through, whether the key loads or not.
//!
//! It records the blocks freed while each operation runs, as
//! rind-aws-lc-rs's `tests/zeroing.rs` does, and looks in them for the key's
//! bytes.

#[path = "../../rind/tests/freed/mod.rs"]
mod freed;

use rcgen::{PKCS_ED25519, PKCS_RSA_SHA256, SignatureAlgorithm};
use rind_rcgen::KeyPair;
use rustls_pki_types::PrivatePkcs8KeyDer;

#[global_allocator]
static ALLOCATOR: freed::Record = freed::Record;

/// How many bytes of a secret are looked for.
const NEEDLE_LEN: usize = 16;

const RSA: &[u8] = include_bytes!("../../rind/src/high/rsa/rsa2048.pkcs8.der");

/// Bytes unlikely to appear anywhere else.
fn distinct<const N: usize>(start: u8) -> [u8; N] {
    core::array::from_fn(|i| start.wrapping_add((i as u8).wrapping_mul(29)))
}

/// An Ed25519 PKCS#8 v1 key, RFC 8410's prefix then `seed`.
fn ed25519(seed: &[u8; 32]) -> Vec<u8> {
    let mut pkcs8 = vec![
        0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04,
        0x20,
    ];
    pkcs8.extend_from_slice(seed);
    pkcs8
}

/// The last bytes of the RSA key: its CRT coefficient, which only the private
/// key holds.
fn rsa_secret() -> &'static [u8] {
    &RSA[RSA.len() - NEEDLE_LEN..]
}

/// The check sees a secret left on the heap, so a clean result means something.
#[test]
fn detects_a_leak() {
    let secret: [u8; 32] = distinct(1);
    let copy = secret.to_vec();
    assert_eq!(freed::leaks(&[&secret[..NEEDLE_LEN]], || drop(copy)), 1);
}

/// Loads `pkcs8`, signs with it, and drops it, counting the freed blocks
/// that still hold `secret`. The caller's own copy outlives the count.
fn load_and_drop(pkcs8: &[u8], alg: &'static SignatureAlgorithm, secret: &[u8]) -> usize {
    let der = PrivatePkcs8KeyDer::from(pkcs8);
    freed::leaks(&[secret], || {
        let key = KeyPair::from_pkcs8_der_and_sign_algo(&der, alg).unwrap();
        rcgen::SigningKey::sign(&key, b"message").unwrap();
        assert_eq!(key.serialized_der(), pkcs8);
    })
}

#[test]
fn ed25519_pkcs8() {
    let seed: [u8; 32] = distinct(3);
    assert_eq!(load_and_drop(&ed25519(&seed), &PKCS_ED25519, &seed), 0);
}

#[test]
fn rsa_pkcs8() {
    assert_eq!(load_and_drop(RSA, &PKCS_RSA_SHA256, rsa_secret()), 0);
}

/// DER handed over by value is wiped, whether it loads or not.
#[test]
fn try_from_vec() {
    let seed: [u8; 32] = distinct(7);
    let valid = ed25519(&seed);
    let mut invalid = valid.clone();
    invalid[0] = 0x31;
    for (der, loads) in [(valid, true), (invalid, false)] {
        let leaked = freed::leaks(&[&seed[..NEEDLE_LEN]], || {
            assert_eq!(KeyPair::try_from(der).is_ok(), loads);
        });
        assert_eq!(leaked, 0, "loads: {loads}");
    }
}

/// The RSA key's PEM, as rcgen writes it.
fn rsa_pem() -> String {
    let key = KeyPair::try_from(RSA).unwrap();
    key.serialize_pem()
}

/// A run of the PEM's base64 from the middle of its body, within one line.
fn base64_needle(pem: &str) -> &[u8] {
    let line = pem.lines().nth(pem.lines().count() / 2).unwrap();
    &line.as_bytes()[..NEEDLE_LEN]
}

/// Each PEM constructor wipes the base64 and DER it decodes, on success and
/// on each way decoding fails.
#[test]
fn pem_constructors() {
    let pem = rsa_pem();
    let base64 = base64_needle(&pem);
    let needles = [rsa_secret(), base64];
    let middle = pem.find(std::str::from_utf8(base64).unwrap()).unwrap();

    // A character outside base64, after the key's start has decoded.
    let mut invalid_base64 = pem.clone();
    invalid_base64.replace_range(middle + 20..middle + 21, "!");
    // A blank line inside the base64, which `pem` reads as ending RFC 1421
    // headers, the base64 before it being a header line without a colon.
    let mut blank_line = pem.clone();
    blank_line.insert(middle, '\n');
    // Valid base64 of DER that holds no key: the key with its tag changed.
    let mut not_a_key = pem.clone();
    let body = pem.find('\n').unwrap() + 1;
    not_a_key.replace_range(body..body + 1, "N");

    type Constructor = fn(&str) -> Result<KeyPair, rcgen::Error>;
    let constructors: [(Constructor, &str); 3] = [
        (KeyPair::from_pem, "from_pem"),
        (
            |pem| KeyPair::from_pkcs8_pem_and_sign_algo(pem, &PKCS_RSA_SHA256),
            "from_pkcs8_pem_and_sign_algo",
        ),
        (
            |pem| KeyPair::from_pem_and_sign_algo(pem, &PKCS_RSA_SHA256),
            "from_pem_and_sign_algo",
        ),
    ];
    for (constructor, name) in constructors {
        for (input, loads, what) in [
            (&pem, true, "valid"),
            (&invalid_base64, false, "invalid base64"),
            (&blank_line, false, "blank line"),
            (&not_a_key, false, "not a key"),
        ] {
            let leaked = freed::leaks(&needles, || {
                // An error message naming the base64 would be freed here too.
                let result = constructor(input).map_err(|err| err.to_string());
                assert_eq!(result.is_ok(), loads, "{name} {what}");
            });
            assert_eq!(leaked, 0, "{name} {what}");
        }
    }
}

/// `serialize_pem` frees no partial copy of the key's DER or base64 as it
/// builds the PEM; only the result, which the caller owns, holds them.
#[test]
fn serialize_pem() {
    let pem = rsa_pem();
    let base64 = base64_needle(&pem);
    let key = KeyPair::try_from(RSA).unwrap();
    // The result, the caller's to wipe, is dropped after the recording stops.
    let (serialized, freed) = freed::freed(|| key.serialize_pem());
    assert_eq!(serialized, pem);
    for needle in [rsa_secret(), base64] {
        assert!(
            !freed
                .iter()
                .any(|block| block.windows(NEEDLE_LEN).any(|w| w == needle))
        );
    }
}

/// `zeroize` clears the PKCS#8 copy at once, as rcgen's does.
#[cfg(feature = "zeroize")]
#[test]
fn zeroize_clears() {
    use zeroize::Zeroize;
    let pkcs8 = ed25519(&distinct(5));
    let der = PrivatePkcs8KeyDer::from(pkcs8.as_slice());
    let mut key = KeyPair::from_pkcs8_der_and_sign_algo(&der, &PKCS_ED25519).unwrap();
    key.zeroize();
    assert!(key.serialized_der().is_empty());
}
