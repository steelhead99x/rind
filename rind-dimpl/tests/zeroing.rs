//! Checks that loading a PEM key wipes the DER it decodes before freeing it,
//! whether the key loads or not, and copies its base64 nowhere unwiped.
//!
//! It records the blocks freed while the call runs, as rind-aws-lc-rs's
//! `tests/zeroing.rs` does, and looks in them for the key's bytes.

#[path = "../../rind/tests/freed/mod.rs"]
mod freed;

#[global_allocator]
static ALLOCATOR: freed::Record = freed::Record;

/// How many bytes of a secret are looked for.
const NEEDLE_LEN: usize = 16;

/// The check sees a secret left on the heap, so a clean result means something.
#[test]
fn detects_a_leak() {
    let copy = vec![7u8; 64];
    assert_eq!(freed::leaks(&[&[7; NEEDLE_LEN]], || drop(copy)), 1);
}

#[test]
fn load_pem() {
    let provider = rind_dimpl::default_provider();
    let der = rcgen::KeyPair::generate_for(&rcgen::PKCS_ECDSA_P256_SHA256)
        .unwrap()
        .serialize_der();
    // ECPrivateKey's version INTEGER 1, then the 32-byte scalar OCTET STRING.
    let scalar = der
        .windows(5)
        .position(|w| w == [0x02, 0x01, 0x01, 0x04, 0x20])
        .unwrap()
        + 5;
    let der_needle = &der[scalar..scalar + NEEDLE_LEN];

    let lf = pem::EncodeConfig::new().set_line_ending(pem::LineEnding::LF);
    let pem = pem::encode_config(&pem::Pem::new("PRIVATE KEY", der.clone()), lf);
    let body = pem.find('\n').unwrap() + 1;
    // The second line's base64 encodes the scalar's end.
    let base64_needle = &pem.as_bytes()[body + 65..body + 65 + NEEDLE_LEN];
    let needles = [der_needle, base64_needle];

    // A key that loads, base64 that is invalid partway through the scalar
    // (after the scalar's start has decoded), and base64 that decodes to a
    // key that does not parse.
    let mut bad_base64 = pem.clone().into_bytes();
    bad_base64[body + 100] = b'!';
    let mut bad_key = der.clone();
    bad_key[0] ^= 1;
    let bad_key = pem::encode_config(&pem::Pem::new("PRIVATE KEY", bad_key), lf);
    for (input, loads, what) in [
        (pem.as_bytes(), true, "valid"),
        (&bad_base64[..], false, "invalid base64"),
        (bad_key.as_bytes(), false, "invalid key"),
    ] {
        let leaked = freed::leaks(&needles, || {
            let loaded = provider.key_provider.load_private_key(input);
            assert_eq!(loaded.is_ok(), loads, "{what}");
        });
        assert_eq!(leaked, 0, "{what}");
    }
}
