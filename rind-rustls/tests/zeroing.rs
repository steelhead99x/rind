//! TLS 1.3 HKDF frees no heap copy of a pseudorandom key.
//!
//! The key is a `rind::hkdf::Prk`, an HMAC key wiped on drop. Extracting,
//! expanding, and signing must not free a heap block that still holds it.

#![cfg(not(feature = "fips"))]
#![cfg(not(target_family = "wasm"))]

#[path = "../../rind/tests/freed/mod.rs"]
mod freed;

use rind_rustls::cipher_suite::{TLS13_AES_128_GCM_SHA256, TLS13_AES_256_GCM_SHA384};
use rustls::SupportedCipherSuite;
use rustls::crypto::tls13::{Hkdf, HkdfExpander, OkmBlock};

#[global_allocator]
static ALLOCATOR: freed::Record = freed::Record;

/// How many blocks freed while `drop` runs still hold `secret`.
fn leaks(secret: &[u8], drop: impl FnOnce()) -> usize {
    let ((), blocks) = freed::freed(drop);
    blocks
        .iter()
        .filter(|block| block.windows(secret.len()).any(|window| window == secret))
        .count()
}

/// Bytes unlikely to appear anywhere else.
fn distinct(start: u8, len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| start.wrapping_add((i as u8).wrapping_mul(29)))
        .collect()
}

/// The check sees a secret left on the heap, so a clean result means something.
#[test]
fn detects_an_unwiped_copy() {
    let secret = distinct(1, 32);
    let copy = secret.clone();
    assert_eq!(leaks(&secret, || drop(copy)), 1);
}

/// HKDF-Extract(salt, ikm), the pseudorandom key `Hkdf` stores.
fn extracted(hmac: &'static rind::hmac::Algorithm, salt: &[u8], ikm: &[u8]) -> Vec<u8> {
    rind::hmac::sign(&rind::hmac::Key::new(hmac, salt), ikm)
        .as_ref()
        .to_vec()
}

/// Expands, signs, and drops `expander`, as a handshake does with one key.
fn use_and_drop(hkdf: &dyn Hkdf, expander: Box<dyn HkdfExpander>) {
    let mut buf = [0u8; OkmBlock::MAX_LEN];
    let len = expander.hash_len();
    let Some(out) = buf.get_mut(..len) else {
        panic!("a hash output fits in OkmBlock");
    };
    expander.expand_slice(&[b"info"], out).unwrap();
    let block = expander.expand_block(&[b"info", b""]);
    let _tag = hkdf.hmac_sign(&block, b"message");
    drop(expander);
}

#[test]
fn extraction_frees_no_prk() {
    let cases = [
        (TLS13_AES_128_GCM_SHA256, &rind::hmac::HMAC_SHA256),
        (TLS13_AES_256_GCM_SHA384, &rind::hmac::HMAC_SHA384),
    ];
    for (suite, hmac) in cases {
        let SupportedCipherSuite::Tls13(suite) = suite else {
            panic!("TLS 1.3 suite");
        };
        let hkdf = suite.hkdf_provider;
        let hash_len = hmac.tag_len();
        let secret = distinct(9, 48);
        let salts: [Option<&[u8]>; 3] = [None, Some(&[]), Some(b"salt-value")];
        for salt in salts {
            let salt_bytes = match salt {
                Some(bytes) => bytes.to_vec(),
                None => vec![0u8; hash_len],
            };
            let prk = extracted(hmac, &salt_bytes, &secret);
            let leaked = leaks(&prk, || {
                use_and_drop(hkdf, hkdf.extract_from_secret(salt, &secret));
            });
            assert_eq!(leaked, 0, "extract_from_secret, {hash_len} bytes");

            let zero_ikm = vec![0u8; hash_len];
            let prk = extracted(hmac, &salt_bytes, &zero_ikm);
            let leaked = leaks(&prk, || {
                use_and_drop(hkdf, hkdf.extract_from_zero_ikm(salt));
            });
            assert_eq!(leaked, 0, "extract_from_zero_ikm, {hash_len} bytes");
        }

        // A resumed secret arrives as an OKM block and is itself the PRK.
        let okm_bytes = distinct(40, hash_len);
        let okm = OkmBlock::new(&okm_bytes);
        let leaked = leaks(&okm_bytes, || {
            use_and_drop(hkdf, hkdf.expander_for_okm(&okm));
        });
        assert_eq!(leaked, 0, "expander_for_okm, {hash_len} bytes");
    }
}
