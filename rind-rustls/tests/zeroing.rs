//! Checks that `load_private_key` wipes the owned DER it is handed before
//! freeing it, whether the key loads or not, as rustls's aws-lc-rs provider
//! does.
//!
//! It records the blocks freed while the call runs, as rind-aws-lc-rs's
//! `tests/zeroing.rs` does, and looks in them for the key's bytes.

// The recording allocator reads freed blocks, which wasm's tests have no
// reason to exercise; the rest of this crate's wasm tests run in Node.
#![cfg(not(target_family = "wasm"))]

#[path = "../../rind/tests/freed/mod.rs"]
mod freed;

use rustls::pki_types::pem::PemObject;
use rustls::pki_types::{PrivateKeyDer, PrivatePkcs8KeyDer};

#[global_allocator]
static ALLOCATOR: freed::Record = freed::Record;

/// How many bytes of a secret are looked for.
const NEEDLE_LEN: usize = 16;

/// The last bytes of a PKCS#8 key, which hold its secret scalar or the
/// public key derived from it, never the shared algorithm prefix.
fn needle(der: &[u8]) -> &[u8] {
    &der[der.len() - NEEDLE_LEN..]
}

/// The check sees a secret left on the heap, so a clean result means something.
#[test]
fn detects_a_leak() {
    let copy = vec![7u8; 64];
    assert_eq!(freed::leaks(&[&[7; NEEDLE_LEN]], || drop(copy)), 1);
}

#[test]
fn load_private_key() {
    let provider = rind_rustls::default_provider();
    let key = PrivateKeyDer::from_pem_slice(include_bytes!("keys/ecdsa-p256/end.key")).unwrap();
    let PrivateKeyDer::Pkcs8(pkcs8) = key else {
        panic!("not PKCS#8");
    };
    let der = pkcs8.secret_pkcs8_der().to_vec();

    let valid = PrivateKeyDer::Pkcs8(der.clone().into());
    let leaked = freed::leaks(&[needle(&der)], || {
        provider.key_provider.load_private_key(valid).unwrap();
    });
    assert_eq!(leaked, 0, "valid key");

    // A truncated key fails to parse; its owned bytes still need wiping.
    let truncated = der[..der.len() - 1].to_vec();
    let needle = truncated[truncated.len() - NEEDLE_LEN..].to_vec();
    let invalid = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(truncated));
    let leaked = freed::leaks(&[&needle], || {
        provider.key_provider.load_private_key(invalid).unwrap_err();
    });
    assert_eq!(leaked, 0, "invalid key");
}
