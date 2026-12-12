//! The TLS 1.2 PRF, which rind-aws-lc-rs builds on rind's HMAC, checked
//! against published vectors and against RustCrypto's HMAC and SHA-2, which
//! share no code with rind. tests/differential.rs compares it with aws-lc-rs.

use hmac::{Hmac, KeyInit, Mac};
use proptest::collection::vec;
use proptest::prelude::*;
use rind_aws_lc_rs::tls_prf::{Algorithm, P_SHA256, P_SHA384, P_SHA512, Secret};

/// RFC 5246's `P_hash(secret, label || seed)`, written from section 5 over
/// `hmac`, which returns the HMAC of its parts under the secret.
fn p_hash(hmac: impl Fn(&[&[u8]]) -> Vec<u8>, label: &[u8], seed: &[u8], len: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut a = hmac(&[label, seed]);
    while out.len() < len {
        out.extend(hmac(&[&a, label, seed]));
        a = hmac(&[&a]);
    }
    out.truncate(len);
    out
}

/// RustCrypto's HMAC over SHA-256, SHA-384, or SHA-512.
macro_rules! rustcrypto {
    ($hash:ty, $secret:expr) => {
        |parts: &[&[u8]]| {
            let mut mac = <Hmac<$hash> as KeyInit>::new_from_slice($secret).unwrap();
            parts.iter().for_each(|part| mac.update(part));
            mac.finalize().into_bytes().to_vec()
        }
    };
}

fn reference(algorithm: usize, secret: &[u8], label: &[u8], seed: &[u8], len: usize) -> Vec<u8> {
    match algorithm {
        0 => p_hash(rustcrypto!(sha2::Sha256, secret), label, seed, len),
        1 => p_hash(rustcrypto!(sha2::Sha384, secret), label, seed, len),
        _ => p_hash(rustcrypto!(sha2::Sha512, secret), label, seed, len),
    }
}

const ALGORITHMS: [&Algorithm; 3] = [&P_SHA256, &P_SHA384, &P_SHA512];

proptest! {
    // Outputs up to five blocks of SHA-512 and eight of SHA-256, so every
    // algorithm runs several `P_hash` blocks and a partial last one.
    #[test]
    fn matches_rustcrypto(
        algorithm in 0..3usize,
        secret in vec(any::<u8>(), 1..200),
        label in vec(any::<u8>(), 0..40),
        seed1 in vec(any::<u8>(), 0..100),
        seed2 in vec(any::<u8>(), 0..100),
        len in 1..320usize,
    ) {
        let seed = [seed1.as_slice(), &seed2].concat();
        let expected = reference(algorithm, &secret, &label, &seed, len);

        let derived = Secret::new(ALGORITHMS[algorithm], &secret)
            .unwrap()
            .derive(&label, &seed, len)
            .unwrap();
        prop_assert_eq!(derived.as_ref(), &expected[..]);

        let derived = Secret::new(ALGORITHMS[algorithm], &secret)
            .unwrap()
            .derive_with_seed_concatination(&label, &seed1, &seed2, len)
            .unwrap();
        prop_assert_eq!(derived.as_ref(), &expected[..]);
    }
}

/// The vectors posted to the TLS working group's list
/// (<https://mailarchive.ietf.org/arch/msg/tls/fzVCzk-z3FShgGJ6DOXqM1ydxms/>),
/// each several blocks long, as rustls's own PRF tests carry them.
#[test]
fn ietf_vectors() {
    let vectors: [(&Algorithm, &str, &str, &str); 3] = [
        (
            &P_SHA256,
            "9bbe436ba940f017b17652849a71db35",
            "a0ba9f936cda311827a6f796ffd5198c",
            "e3f229ba727be17b8d122620557cd453c2aab21d07c3d495329b52d4e61edb5a6b301791e90d35c9c9a46b4e14baf9af0fa022f7077def17abfd3797c0564bab4fbc91666e9def9b97fce34f796789baa48082d122ee42c5a72e5a5110fff70187347b66",
        ),
        (
            &P_SHA384,
            "b80b733d6ceefcdc71566ea48e5567df",
            "cd665cf6a8447dd6ff8b27555edb7465",
            "7b0c18e9ced410ed1804f2cfa34a336a1c14dffb4900bb5fd7942107e81c83cde9ca0faa60be9fe34f82b1233c9146a0e534cb400fed2700884f9dc236f80edd8bfa961144c9e8d792eca722a7b32fc3d416d473ebc2c5fd4abfdad05d9184259b5bf8cd4d90fa0d31e2dec479e4f1a26066f2eea9a69236a3e52655c9e9aee691c8f3a26854308d5eaa3be85e0990703d73e56f",
        ),
        (
            &P_SHA512,
            "b0323523c1853599584d88568bbb05eb",
            "d4640e12e4bcdbfb437f03e6ae418ee5",
            "1261f588c798c5c201ff036e7a9cb5edcd7fe3f94c669a122a4638d7d508b283042df6789875c7147e906d868bc75c45e20eb40c1cf4a1713b27371f68432592f7dc8ea8ef223e12ea8507841311bf68653d0cfc4056d811f025c45ddfa6e6fec702f054b409d6f28dd0a3233e498da41a3e75c5630eedbe22fe254e33a1b0e9f6b9826675bec7d01a845658dc9c397545401d40b9f46c7a400ee1b8f81ca0a60d1a397a1028bff5d2ef5066126842fb8da4197632bdb54ff6633f86bbc836e640d4d898",
        ),
    ];
    for (algorithm, secret, seed, expected) in vectors {
        let expected = hex::decode(expected).unwrap();
        let derived = Secret::new(algorithm, &hex::decode(secret).unwrap())
            .unwrap()
            .derive(b"test label", &hex::decode(seed).unwrap(), expected.len())
            .unwrap();
        assert_eq!(derived.as_ref(), expected, "{algorithm:?}");
    }
}

/// An empty secret and an empty output are refused, as aws-lc-rs refuses
/// them; an empty label and seed are not.
#[test]
fn refuses_empty_secret_and_output() {
    assert!(Secret::new(&P_SHA256, &[]).is_err());
    let secret = || Secret::new(&P_SHA256, &[1]).unwrap();
    assert!(secret().derive(b"label", b"seed", 0).is_err());
    assert!(
        secret()
            .derive_with_seed_concatination(b"label", b"seed", b"", 0)
            .is_err()
    );
    assert_eq!(secret().derive(b"", b"", 1).unwrap().as_ref().len(), 1);
}

/// An output too long to allocate is refused, not an abort, a secret copies
/// out only into an array of its length, and both types print as
/// aws-lc-rs's do.
#[test]
fn refuses_unallocatable_output_and_wrong_array_size() {
    use aws_lc_rs::tls_prf as aws;
    for (ours, theirs) in [
        (&P_SHA256, &aws::P_SHA256),
        (&P_SHA384, &aws::P_SHA384),
        (&P_SHA512, &aws::P_SHA512),
    ] {
        assert_eq!(format!("{ours:?}"), format!("{theirs:?}"));
        let secret = Secret::new(ours, b"secret").unwrap();
        let aws_secret = aws::Secret::new(theirs, b"secret").unwrap();
        assert_eq!(format!("{secret:?}"), format!("{aws_secret:?}"));
    }
    let secret = || Secret::new(&P_SHA256, b"secret").unwrap();
    assert!(secret().derive(b"", b"", usize::MAX).is_err());
    assert!(<[u8; 5]>::try_from(secret()).is_err());
    assert!(<[u8; 6]>::try_from(secret()).is_ok());
}
