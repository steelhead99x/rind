use hmac::{Hmac, KeyInit, Mac};
use rind_aws_lc_rs::tls_prf::{self, Secret};
use sha2::{Sha256, Sha384, Sha512};

fn reference<H: KeyInit + Mac>(secret: &[u8], seed: &[u8], len: usize) -> Vec<u8> {
    let mac = |message: &[u8]| {
        let mut mac = <H as KeyInit>::new_from_slice(secret).unwrap();
        mac.update(message);
        mac.finalize().into_bytes()
    };

    let mut out = Vec::new();
    let mut a = mac(seed);
    while out.len() < len {
        out.extend_from_slice(&mac(&[a.as_slice(), seed].concat()));
        a = mac(&a);
    }
    out.truncate(len);
    out
}

#[test]
fn matches_aws_lc_and_rustcrypto() {
    use aws_lc_rs::tls_prf as aws;

    let cases = [
        (
            &tls_prf::P_SHA256,
            &aws::P_SHA256,
            reference::<Hmac<Sha256>> as fn(&[u8], &[u8], usize) -> Vec<u8>,
        ),
        (
            &tls_prf::P_SHA384,
            &aws::P_SHA384,
            reference::<Hmac<Sha384>>,
        ),
        (
            &tls_prf::P_SHA512,
            &aws::P_SHA512,
            reference::<Hmac<Sha512>>,
        ),
    ];
    for (algorithm, aws_algorithm, reference) in cases {
        assert_eq!(format!("{algorithm:?}"), format!("{aws_algorithm:?}"));
        for (label, seed1, seed2) in [
            (b"extended master secret".as_slice(), &[7; 32][..], &[][..]),
            (b"label\0", b"", b"seed"),
            (b"", b"", b""),
        ] {
            let master = [42; 200];
            let len = 193; // Multiple full blocks and a partial block for each hash.
            let expected = reference(&master, &[label, seed1, seed2].concat(), len);
            let secret = Secret::new(algorithm, &master).unwrap();
            let aws_secret = aws::Secret::new(aws_algorithm, &master).unwrap();
            assert_eq!(format!("{secret:?}"), format!("{aws_secret:?}"));
            let ours = secret
                .derive_with_seed_concatination(label, seed1, seed2, len)
                .unwrap();
            let theirs = aws_secret
                .derive_with_seed_concatination(label, seed1, seed2, len)
                .unwrap();
            assert_eq!(ours.as_ref(), expected, "{algorithm:?}, {label:?}");
            assert_eq!(ours.as_ref(), theirs.as_ref(), "{algorithm:?}, {label:?}");
        }
    }
}

#[test]
fn rejects_empty_secret_invalid_output_length_and_wrong_array_size() {
    let algorithm = &tls_prf::P_SHA256;
    assert!(Secret::new(algorithm, b"").is_err());
    let secret = || Secret::new(algorithm, b"secret").unwrap();
    assert!(secret().derive(b"", b"", 0).is_err());
    assert!(secret().derive(b"", b"", usize::MAX).is_err());
    assert!(<[u8; 5]>::try_from(secret()).is_err());
}
