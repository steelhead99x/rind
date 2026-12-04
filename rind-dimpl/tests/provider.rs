//! Calls the provider's components directly, for edges a handshake between
//! well-behaved peers never reaches.

use dimpl::crypto::{
    Aad, Buf, CryptoProvider, HashAlgorithm, NamedGroup, Nonce, SignatureAlgorithm, TmpBuf,
    aws_lc_rs,
};
use dimpl::{CryptoError, CryptoOperation};

fn rind() -> CryptoProvider {
    rind_dimpl::default_provider()
}

fn certificate(algorithm: &'static rcgen::SignatureAlgorithm) -> (Vec<u8>, Vec<u8>) {
    let key = rcgen::KeyPair::generate_for(algorithm).unwrap();
    let cert = rcgen::CertificateParams::new(Vec::<String>::new())
        .unwrap()
        .self_signed(&key)
        .unwrap();
    (cert.der().to_vec(), key.serialize_der())
}

#[test]
fn prefers_chacha20_without_aes_hardware() {
    // CI runs armv7 on a CPU model with the crypto extension and one without,
    // and aarch64 and x86_64 with AES hardware and with it denied, and names
    // which, so both orders are checked.
    let expected = match cfg!(target_arch = "x86_64") {
        true => std::env::var_os("RIND_TEST_X86_AES_HARDWARE"),
        false => std::env::var_os("RIND_TEST_ARM_CRYPTO_EXT"),
    };
    if let Some(expected) = expected {
        assert_eq!(rind::cpu::has_aes_hardware(), expected == "1");
    }

    use dimpl::crypto::{Dtls12CipherSuite as Dtls12, Dtls13CipherSuite as Dtls13};
    let mut dtls12 = vec![
        Dtls12::ECDHE_ECDSA_AES128_GCM_SHA256,
        Dtls12::ECDHE_ECDSA_AES256_GCM_SHA384,
        Dtls12::ECDHE_ECDSA_CHACHA20_POLY1305_SHA256,
    ];
    let mut dtls13 = vec![
        Dtls13::AES_128_GCM_SHA256,
        Dtls13::AES_256_GCM_SHA384,
        Dtls13::CHACHA20_POLY1305_SHA256,
    ];
    if !rind::cpu::has_aes_hardware() {
        dtls12.rotate_right(1);
        dtls13.rotate_right(1);
    }

    let provider = rind();
    assert_eq!(
        provider
            .cipher_suites
            .iter()
            .map(|s| s.suite())
            .collect::<Vec<_>>(),
        dtls12
    );
    assert_eq!(
        provider
            .dtls13_cipher_suites
            .iter()
            .map(|s| s.suite())
            .collect::<Vec<_>>(),
        dtls13
    );
}

#[test]
fn record_number_masks_match_aws_lc() {
    let aws_lc = aws_lc_rs::default_provider();
    for suite in rind().dtls13_cipher_suites {
        let reference = aws_lc
            .dtls13_cipher_suites
            .iter()
            .find(|s| s.suite() == suite.suite())
            .unwrap();
        let key: Vec<u8> = (0..suite.key_len() as u8).collect();
        // The all-ones sample puts ChaCha20's block counter at its maximum.
        for sample in [[0u8; 16], [0xff; 16], *b"0123456789abcdef"] {
            // aws-lc-rs fills only the five bytes QUIC uses for ChaCha20;
            // dimpl masks at most a two-byte sequence number.
            assert_eq!(
                suite.encrypt_sn(&key, &sample)[..5],
                reference.encrypt_sn(&key, &sample)[..5],
                "{:?} {sample:?}",
                suite.suite()
            );
        }
    }
}

#[test]
fn records_are_rejected_when_short_or_altered() {
    let provider = rind();
    for suite in provider.dtls13_cipher_suites {
        let label = format!("{:?}", suite.suite());
        let key = vec![7u8; suite.key_len()];
        let nonce = Nonce([1; 12]);
        let mut cipher = suite.create_cipher(&key).unwrap();

        let mut record = Buf::new();
        record.extend_from_slice(b"record");
        cipher
            .encrypt(&mut record, Aad(Default::default()), nonce)
            .unwrap();
        assert_eq!(record.len(), 6 + 16, "{label}");

        let mut opened = record.to_vec();
        let mut buf = TmpBuf::new(&mut opened);
        cipher
            .decrypt(&mut buf, Aad(Default::default()), nonce)
            .unwrap();
        assert_eq!(buf.as_ref(), b"record", "{label}");

        for i in [0, record.len() - 1] {
            let mut altered = record.to_vec();
            altered[i] ^= 1;
            let mut buf = TmpBuf::new(&mut altered);
            assert_eq!(
                cipher.decrypt(&mut buf, Aad(Default::default()), nonce),
                Err(CryptoError::OperationFailed(CryptoOperation::Decrypt)),
                "{label} byte {i}"
            );
        }

        let mut short = [0u8; 15];
        let mut buf = TmpBuf::new(&mut short);
        assert_eq!(
            cipher.decrypt(&mut buf, Aad(Default::default()), nonce),
            Err(CryptoError::CiphertextTooShort {
                minimum: 16,
                actual: 15
            }),
            "{label}"
        );
    }
}

#[test]
fn cipher_keys_of_the_wrong_length_are_refused() {
    let provider = rind();
    for suite in provider.dtls13_cipher_suites {
        // An AES-128 suite must not quietly run AES-256, nor the reverse.
        for len in [0, 15, 16, 24, 32, 33] {
            if len == suite.key_len() {
                continue;
            }
            assert!(
                suite.create_cipher(&vec![0; len]).is_err(),
                "{:?} accepted a {len}-byte key",
                suite.suite()
            );
        }
    }
}

#[test]
fn invalid_key_shares_are_refused() {
    let mut off_curve = vec![0x04];
    off_curve.extend_from_slice(&[0; 64]);
    let mut compressed = vec![0x02];
    compressed.extend_from_slice(&[0x11; 32]);

    let cases: [(NamedGroup, &[u8]); 6] = [
        // A low-order point makes the shared secret zero.
        (NamedGroup::X25519, &[0; 32]),
        (NamedGroup::X25519, &[9; 31]),
        (NamedGroup::Secp256r1, &off_curve),
        (NamedGroup::Secp256r1, &compressed),
        (NamedGroup::Secp384r1, &off_curve),
        (NamedGroup::Secp384r1, &[]),
    ];
    let provider = rind();
    for (group, peer) in cases {
        let kx = provider
            .kx_groups
            .iter()
            .find(|kx| kx.name() == group)
            .unwrap();
        let exchange = kx.start_exchange(Buf::new()).unwrap();
        assert_eq!(
            exchange.complete(peer, &mut Buf::new()),
            Err(CryptoError::InvalidPublicKey(group)),
            "{group:?} {peer:?}"
        );
    }
}

fn accepts(provider: &CryptoProvider, group: NamedGroup, share: &[u8]) -> bool {
    provider
        .kx_groups
        .iter()
        .find(|kx| kx.name() == group)
        .unwrap()
        .start_exchange(Buf::new())
        .unwrap()
        .complete(share, &mut Buf::new())
        .is_ok()
}

/// rind-dimpl's public key and the secret it agrees on with `share`, if it
/// takes it.
fn agree(group: NamedGroup, share: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    let provider = rind();
    let kx = provider.kx_groups.iter().find(|kx| kx.name() == group);
    let exchange = kx.unwrap().start_exchange(Buf::new()).unwrap();
    let ours = exchange.pub_key().to_vec();
    let mut secret = Buf::new();
    exchange.complete(share, &mut secret).ok()?;
    Some((ours, secret.into_vec()))
}

/// `point`, an uncompressed NIST point, in SEC1 compressed form.
fn compress(point: &[u8]) -> Vec<u8> {
    let (x, y) = point[1..].split_at(point.len() / 2);
    let mut compressed = vec![2 | (y[y.len() - 1] & 1)];
    compressed.extend_from_slice(x);
    compressed
}

/// `point`, an uncompressed NIST point, in X9.62 hybrid form: prefix `0x06`
/// or `0x07` by `y`'s parity, then both coordinates.
fn hybrid(point: &[u8]) -> Vec<u8> {
    let mut hybrid = point.to_vec();
    hybrid[0] = 6 | (point[point.len() - 1] & 1);
    hybrid
}

/// `key` in a DER `SubjectPublicKeyInfo` with `spki`'s `AlgorithmIdentifier`.
fn rewrap(spki: &[u8], key: &[u8]) -> Vec<u8> {
    let mut body = spki[2..4 + usize::from(spki[3])].to_vec();
    body.extend([0x03, u8::try_from(key.len() + 1).unwrap(), 0]);
    body.extend_from_slice(key);
    let mut der = vec![0x30, u8::try_from(body.len()).unwrap()];
    der.extend(body);
    der
}

/// A peer's NIST share in each form aws-lc-rs reads, uncompressed,
/// compressed, or hybrid, raw or in a `SubjectPublicKeyInfo` with or without
/// bytes after it: rind-dimpl takes each, as dimpl's aws-lc-rs provider does,
/// and agrees on the secret RustCrypto's ECDH computes. A hybrid prefix
/// naming the other `y` is refused by both.
#[test]
fn nist_share_forms_match_aws_lc_and_rustcrypto() {
    use p256::pkcs8::EncodePublicKey;

    /// A curve, the peer's uncompressed point and `SubjectPublicKeyInfo`,
    /// and its ECDH with rind-dimpl's public key.
    type Peer = (
        NamedGroup,
        Box<[u8]>,
        Vec<u8>,
        Box<dyn Fn(&[u8]) -> Vec<u8>>,
    );
    let p256_key = p256::SecretKey::from_slice(&[7; 32]).unwrap();
    let p384_key = p384::SecretKey::from_slice(&[7; 48]).unwrap();
    let peers: [Peer; 2] = [
        (
            NamedGroup::Secp256r1,
            p256_key.public_key().to_sec1_bytes(),
            p256_key
                .public_key()
                .to_public_key_der()
                .unwrap()
                .into_vec(),
            Box::new(move |ours| {
                let ours = p256::PublicKey::from_sec1_bytes(ours).unwrap();
                let secret =
                    p256::ecdh::diffie_hellman(p256_key.to_nonzero_scalar(), ours.as_affine());
                secret.raw_secret_bytes().to_vec()
            }),
        ),
        (
            NamedGroup::Secp384r1,
            p384_key.public_key().to_sec1_bytes(),
            p384_key
                .public_key()
                .to_public_key_der()
                .unwrap()
                .into_vec(),
            Box::new(move |ours| {
                let ours = p384::PublicKey::from_sec1_bytes(ours).unwrap();
                let secret =
                    p384::ecdh::diffie_hellman(p384_key.to_nonzero_scalar(), ours.as_affine());
                secret.raw_secret_bytes().to_vec()
            }),
        ),
    ];
    let aws = aws_lc_rs::default_provider();
    for (group, point, spki, theirs) in peers {
        assert_eq!(point[0], 0x04);
        assert_eq!(rewrap(&spki, &point), spki);
        let mut shares = Vec::new();
        for raw in [point.to_vec(), compress(&point), hybrid(&point)] {
            let wrapped = rewrap(&spki, &raw);
            let trailing = [&wrapped[..], &[0x30, 0x00, 0xff]].concat();
            shares.extend([raw, wrapped, trailing]);
        }
        for share in &shares {
            assert!(accepts(&aws, group, share), "{group:?} {share:02x?}");
            let (ours, secret) = agree(group, share).expect("rind-dimpl takes the share");
            assert_eq!(secret, theirs(&ours), "{group:?} {share:02x?}");
        }

        let mut other_y = hybrid(&point);
        other_y[0] ^= 1;
        for share in [rewrap(&spki, &other_y), other_y] {
            assert!(!accepts(&aws, group, &share), "{group:?} {share:02x?}");
            assert!(agree(group, &share).is_none(), "{group:?} {share:02x?}");
        }
    }
}

/// Every malformed neighbour of a fresh compressed or hybrid NIST share, and
/// of a `0x05` one, gets the same verdict from rind-dimpl as from dimpl's
/// aws-lc-rs provider: the other `y`, `x` all ones (at least the field prime),
/// a flipped `x` bit, an off-curve `y`, one byte short or long, prefix
/// `0x05`, and the point at infinity alone or padded.
#[test]
fn nist_share_edges_match_aws_lc() {
    let aws = aws_lc_rs::default_provider();
    let rind = rind();
    for group in [NamedGroup::Secp256r1, NamedGroup::Secp384r1] {
        let kx = aws.kx_groups.iter().find(|kx| kx.name() == group).unwrap();
        let point = kx.start_exchange(Buf::new()).unwrap().pub_key().to_vec();
        let field = (point.len() - 1) / 2;
        let mut bases = vec![compress(&point), hybrid(&point)];
        let mut share = point.clone();
        share[0] = 0x05;
        bases.push(share);
        let mut shares = vec![vec![], vec![0], vec![0; point.len()]];
        for share in &bases {
            let mut x_max = share.clone();
            x_max[1..=field].fill(0xff);
            let mut x_flip = share.clone();
            x_flip[field] ^= 1;
            let mut other_y = share.clone();
            other_y[0] ^= 1;
            let mut long = share.clone();
            long.push(0);
            shares.extend([
                x_max,
                x_flip,
                other_y,
                long,
                share[..share.len() - 1].to_vec(),
            ]);
            if share.len() == point.len() {
                let mut off_curve = share.clone();
                off_curve[share.len() - 2] ^= 1;
                shares.push(off_curve);
            }
        }
        shares.extend(bases);
        for share in shares {
            assert_eq!(
                accepts(&rind, group, &share),
                accepts(&aws, group, &share),
                "{group:?} {share:02x?}"
            );
        }
    }
}

/// A share in a `SubjectPublicKeyInfo`, which aws-lc-rs tries before the raw
/// key: rind-dimpl agrees on aws-lc-rs's secret with it, with or without bytes
/// after it, and refuses a malformed one, or one naming another group, as
/// dimpl's aws-lc-rs provider does. X25519 reads a 32-byte share raw when the
/// `SubjectPublicKeyInfo` it starts with holds no 32-byte key.
#[test]
fn spki_shares_match_aws_lc() {
    use ::aws_lc_rs::agreement::{self, PrivateKey, UnparsedPublicKey};
    use ::aws_lc_rs::encoding::AsDer;

    let aws = aws_lc_rs::default_provider();
    let peers = [
        (NamedGroup::X25519, &agreement::X25519),
        (NamedGroup::Secp256r1, &agreement::ECDH_P256),
        (NamedGroup::Secp384r1, &agreement::ECDH_P384),
    ]
    .map(|(group, algorithm)| {
        let private = PrivateKey::generate(algorithm).unwrap();
        let public = private.compute_public_key().unwrap();
        let spki = AsDer::as_der(&public).unwrap().as_ref().to_vec();
        (group, algorithm, private, spki)
    });
    for (group, algorithm, private, spki) in &peers {
        let group = *group;
        let trailing = [&spki[..], &[0x05, 0x00]].concat();
        for share in [spki, &trailing] {
            let (ours, secret) = agree(group, share).expect("rind-dimpl takes the share");
            let theirs = agreement::agree(
                private,
                UnparsedPublicKey::new(algorithm, &ours),
                (),
                |secret| Ok(secret.to_vec()),
            );
            assert_eq!(Ok(secret), theirs, "{group:?} {share:02x?}");
        }

        let bit_string = 4 + usize::from(spki[3]);
        let mut padded = spki.clone();
        padded[bit_string + 2] = 1;
        let mut inner = spki.clone();
        inner[1] += 1;
        inner.push(0);
        let mut long_form = vec![0x30, 0x81];
        long_form.extend_from_slice(&spki[1..]);
        let mut shares = vec![
            (spki.clone(), true),
            (trailing, true),
            (spki[..spki.len() - 1].to_vec(), false),
            (padded, false),
            (inner, false),
            (long_form, false),
        ];
        for (other, _, _, other_spki) in &peers {
            shares.push((other_spki.clone(), *other == group));
        }
        if group == NamedGroup::X25519 {
            let params = [
                0x30, 0, 0x30, 0x07, 0x06, 0x03, 0x2b, 0x65, 0x6e, 0x05, 0x00,
            ];
            shares.push((rewrap(&params, &spki[12..]), false));
            let mut raw = vec![0x30, 0x0b];
            raw.extend_from_slice(&spki[2..9]);
            raw.extend([0x03, 0x02, 0x00]);
            raw.resize(32, 9);
            shares.push((raw, true));
        }
        let rind = rind();
        for (share, accepted) in shares {
            assert_eq!(
                accepts(&aws, group, &share),
                accepted,
                "{group:?} {share:02x?}"
            );
            assert_eq!(
                accepts(&rind, group, &share),
                accepted,
                "{group:?} {share:02x?}"
            );
        }
    }
}

#[test]
fn signatures_are_checked_against_the_certificate() {
    let provider = rind();
    let (cert, key) = certificate(&rcgen::PKCS_ECDSA_P256_SHA256);
    let mut key = provider.key_provider.load_private_key(&key).unwrap();
    let mut signature = Buf::new();

    // A key signs only with the hash it was loaded for.
    assert_eq!(key.supported_hash_algorithms(), [HashAlgorithm::SHA256]);
    assert_eq!(
        key.sign(b"transcript", HashAlgorithm::SHA384, &mut signature),
        Err(CryptoError::SigningKeyHashMismatch {
            key_hash: HashAlgorithm::SHA256,
            requested: HashAlgorithm::SHA384,
        })
    );
    key.sign(b"transcript", HashAlgorithm::SHA256, &mut signature)
        .unwrap();

    let verify = |cert: &[u8], data: &[u8], signature: &[u8], hash, algorithm| {
        provider
            .signature_verification
            .verify_signature(cert, data, signature, hash, algorithm)
    };
    let ecdsa = SignatureAlgorithm::ECDSA;
    verify(
        &cert,
        b"transcript",
        &signature,
        HashAlgorithm::SHA256,
        ecdsa,
    )
    .unwrap();

    let failed = |hash| {
        Err(CryptoError::SignatureVerificationFailed {
            signature: ecdsa,
            hash,
            group: NamedGroup::Secp256r1,
        })
    };
    assert_eq!(
        verify(&cert, b"other", &signature, HashAlgorithm::SHA256, ecdsa),
        failed(HashAlgorithm::SHA256)
    );
    assert_eq!(
        verify(
            &cert,
            b"transcript",
            &signature,
            HashAlgorithm::SHA384,
            ecdsa
        ),
        failed(HashAlgorithm::SHA384)
    );
    let mut altered = signature.to_vec();
    *altered.last_mut().unwrap() ^= 1;
    assert_eq!(
        verify(&cert, b"transcript", &altered, HashAlgorithm::SHA256, ecdsa),
        failed(HashAlgorithm::SHA256)
    );

    assert_eq!(
        verify(
            &cert,
            b"transcript",
            &signature,
            HashAlgorithm::SHA512,
            ecdsa
        ),
        Err(CryptoError::UnsupportedSignatureVerification {
            signature: ecdsa,
            hash: HashAlgorithm::SHA512,
            group: NamedGroup::Secp256r1,
        })
    );
    assert_eq!(
        verify(
            &cert,
            b"transcript",
            &signature,
            HashAlgorithm::SHA256,
            SignatureAlgorithm::RSA
        ),
        Err(CryptoError::UnsupportedSignatureAlgorithm(
            SignatureAlgorithm::RSA
        ))
    );
    assert_eq!(
        verify(
            &cert[1..],
            b"transcript",
            &signature,
            HashAlgorithm::SHA256,
            ecdsa
        ),
        Err(CryptoError::CertificateParseFailed)
    );
    let (ed25519, _) = certificate(&rcgen::PKCS_ED25519);
    assert_eq!(
        verify(
            &ed25519,
            b"transcript",
            &signature,
            HashAlgorithm::SHA256,
            ecdsa
        ),
        Err(CryptoError::UnsupportedPublicKeyAlgorithm)
    );
}

/// A certificate whose public key is off its curve is refused as one, before
/// any signature is checked.
#[test]
fn certificates_with_invalid_points_are_refused() {
    let key = rcgen::KeyPair::generate_for(&rcgen::PKCS_ECDSA_P256_SHA256).unwrap();
    let cert = rcgen::CertificateParams::new(Vec::<String>::new())
        .unwrap()
        .self_signed(&key)
        .unwrap();
    let mut cert = cert.der().to_vec();
    let point = key.public_key_raw();
    let at = cert.windows(point.len()).position(|w| w == point).unwrap();
    cert[at + point.len() - 1] ^= 1;
    assert_eq!(
        rind().signature_verification.verify_signature(
            &cert,
            b"transcript",
            &[0; 64],
            HashAlgorithm::SHA256,
            SignatureAlgorithm::ECDSA
        ),
        Err(CryptoError::InvalidPublicKey(NamedGroup::Secp256r1))
    );
}

#[test]
fn only_ecdsa_keys_load() {
    let provider = rind();
    let (_, ed25519) = certificate(&rcgen::PKCS_ED25519);
    let (_, p256) = certificate(&rcgen::PKCS_ECDSA_P256_SHA256);
    let pem = rcgen::KeyPair::try_from(p256.as_slice())
        .unwrap()
        .serialize_pem();
    assert!(
        provider
            .key_provider
            .load_private_key(pem.as_bytes())
            .is_ok()
    );

    for (key, what) in [
        (&ed25519[..], "Ed25519"),
        (&pem.as_bytes()[..pem.len() - 30], "truncated PEM"),
        (&p256[..p256.len() - 1], "truncated"),
        (&[], "empty"),
    ] {
        assert_eq!(
            provider.key_provider.load_private_key(key).err(),
            Some(CryptoError::InvalidPrivateKey),
            "{what}"
        );
    }
}

#[test]
fn ecdsa_key_encodings_load_as_aws_lc() {
    use ::aws_lc_rs::encoding::AsDer;
    use ::aws_lc_rs::signature::{
        ECDSA_P256_SHA256_ASN1_SIGNING, ECDSA_P384_SHA384_ASN1_SIGNING, EcdsaKeyPair,
    };

    let reference = aws_lc_rs::default_provider();
    let lf = pem::EncodeConfig::new().set_line_ending(pem::LineEnding::LF);
    for (algorithm, signing) in [
        (
            &rcgen::PKCS_ECDSA_P256_SHA256,
            &ECDSA_P256_SHA256_ASN1_SIGNING,
        ),
        (
            &rcgen::PKCS_ECDSA_P384_SHA384,
            &ECDSA_P384_SHA384_ASN1_SIGNING,
        ),
    ] {
        let (_, pkcs8) = certificate(algorithm);
        let sec1 = EcdsaKeyPair::from_pkcs8(signing, &pkcs8)
            .unwrap()
            .private_key()
            .as_der()
            .unwrap()
            .as_ref()
            .to_vec();
        // dimpl's providers ignore the label, so unusual ones load too.
        for (label, der) in [
            ("PRIVATE KEY", pkcs8.clone()),
            ("EC PRIVATE KEY", sec1.clone()),
            ("UNUSUAL KEY", pkcs8),
            ("CERTIFICATE", sec1),
        ] {
            let pem = pem::encode_config(&pem::Pem::new(label, der.clone()), lf);
            let mut bad_base64 = pem.clone().into_bytes();
            bad_base64[label.len() + 20] = b'!';
            let trailing = format!("{pem}garbage\n");
            let leading = format!("text\n{pem}");
            let unterminated = format!("text {pem}");
            let crlf = format!("{}\r\n", pem.trim_end());
            let blank_line = format!("{pem}\n");
            let space = format!("{pem} ");
            let nul = format!("\0\n{pem}");
            let second_footer = format!("{pem}-----END {label}-----\n");
            for (key, loads, what) in [
                (&der[..], true, "DER"),
                (pem.as_bytes(), true, "PEM"),
                (&pem.as_bytes()[..pem.len() - 30], false, "truncated PEM"),
                (&bad_base64[..], false, "invalid base64"),
                (trailing.as_bytes(), false, "trailing garbage"),
                (leading.as_bytes(), true, "leading text"),
                (
                    unterminated.as_bytes(),
                    false,
                    "preamble without a line feed",
                ),
                (crlf.as_bytes(), true, "CRLF ending"),
                (blank_line.as_bytes(), false, "trailing blank line"),
                (space.as_bytes(), false, "trailing space"),
                (nul.as_bytes(), false, "NUL in the preamble"),
                (second_footer.as_bytes(), false, "second footer"),
                (&der[..der.len() - 1], false, "truncated DER"),
            ] {
                let rind = rind().key_provider.load_private_key(key).is_ok();
                let aws_lc = reference.key_provider.load_private_key(key).is_ok();
                assert_eq!((rind, aws_lc), (loads, loads), "{label} {what}");
            }
            for bad in ["PRIVATE  KEY", " KEY", "KEY \t", "A-B", "K\x01EY"] {
                let key = pem::encode_config(&pem::Pem::new(bad, der.clone()), lf);
                let rind = rind().key_provider.load_private_key(key.as_bytes()).is_ok();
                let aws_lc = reference
                    .key_provider
                    .load_private_key(key.as_bytes())
                    .is_ok();
                assert_eq!((rind, aws_lc), (false, false), "label {bad:?}");
            }
        }
    }
}

/// Every public key in Wycheproof's ECDH and X25519 suites, raw or in a
/// `SubjectPublicKeyInfo`, gets the same verdict from rind-dimpl as from
/// dimpl's aws-lc-rs provider. Each side agrees with a fresh key of its own,
/// so only whether it takes the key compares.
#[test]
fn wycheproof_public_keys_match_aws_lc() {
    let aws = aws_lc_rs::default_provider();
    let rind = rind();
    let dir = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../thirdparty/vectors/wycheproof/testvectors_v1/"
    );
    for (file, group) in [
        ("ecdh_secp256r1_test.json", NamedGroup::Secp256r1),
        ("ecdh_secp384r1_test.json", NamedGroup::Secp384r1),
        ("ecdh_secp256r1_ecpoint_test.json", NamedGroup::Secp256r1),
        ("ecdh_secp384r1_ecpoint_test.json", NamedGroup::Secp384r1),
        ("x25519_test.json", NamedGroup::X25519),
        ("x25519_asn_test.json", NamedGroup::X25519),
    ] {
        let json = std::fs::read_to_string(format!("{dir}{file}")).unwrap();
        let json: serde_json::Value = serde_json::from_str(&json).unwrap();
        let mut ran = 0;
        for test in json["testGroups"]
            .as_array()
            .unwrap()
            .iter()
            .flat_map(|group| group["tests"].as_array().unwrap())
        {
            let public = test["public"].as_str().unwrap();
            let public: Vec<u8> = (0..public.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&public[i..i + 2], 16).unwrap())
                .collect();
            assert_eq!(
                accepts(&rind, group, &public),
                accepts(&aws, group, &public),
                "{file} tcId {}",
                test["tcId"]
            );
            ran += 1;
        }
        assert_eq!(
            Some(ran),
            json["numberOfTests"].as_u64(),
            "{file}: ran the wrong number of tests"
        );
    }
}

/// A DER element: `tag`, then `body`'s length and `body`.
fn tlv(tag: u8, body: &[u8]) -> Vec<u8> {
    let len = match body.len() {
        len @ 0..=0x7f => vec![len as u8],
        len @ 0x80..=0xff => vec![0x81, len as u8],
        len => [&[0x82][..], &u16::try_from(len).unwrap().to_be_bytes()].concat(),
    };
    [&[tag][..], &len, body].concat()
}

fn unhex(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

/// A `SpecifiedECDomain` (RFC 3279 section 2.3.5), field by field.
#[derive(Clone)]
struct Explicit {
    version: Vec<u8>,
    field_type: Vec<u8>,
    prime: Vec<u8>,
    a: Vec<u8>,
    b: Vec<u8>,
    seed: Option<Vec<u8>>,
    base: Vec<u8>,
    order: Vec<u8>,
    cofactor: Option<Vec<u8>>,
    after: Vec<u8>,
}

impl Explicit {
    /// A curve's SEC 2 parameters, in hex, as OpenSSL writes them.
    fn new([p, a, b, gx, gy, n]: [&str; 6]) -> Self {
        Self {
            version: vec![1],
            field_type: unhex("2a8648ce3d0101"),
            prime: [vec![0], unhex(p)].concat(),
            a: unhex(a),
            b: unhex(b),
            seed: None,
            base: [vec![4], unhex(gx), unhex(gy)].concat(),
            order: [vec![0], unhex(n)].concat(),
            cofactor: None,
            after: vec![],
        }
    }

    /// A `SubjectPublicKeyInfo` for `point` with these parameters.
    fn spki(&self, point: &[u8]) -> Vec<u8> {
        let mut curve = [tlv(0x04, &self.a), tlv(0x04, &self.b)].concat();
        curve.extend(self.seed.iter().flat_map(|seed| tlv(0x03, seed)));
        let mut domain = [
            tlv(0x02, &self.version),
            tlv(
                0x30,
                &[tlv(0x06, &self.field_type), tlv(0x02, &self.prime)].concat(),
            ),
            tlv(0x30, &curve),
            tlv(0x04, &self.base),
            tlv(0x02, &self.order),
        ]
        .concat();
        domain.extend(
            self.cofactor
                .iter()
                .flat_map(|cofactor| tlv(0x02, cofactor)),
        );
        domain.extend_from_slice(&self.after);
        let algorithm = [tlv(0x06, &unhex("2a8648ce3d0201")), tlv(0x30, &domain)].concat();
        let key = tlv(0x03, &[&[0][..], point].concat());
        tlv(0x30, &[tlv(0x30, &algorithm), key].concat())
    }
}

/// A NIST share in a `SubjectPublicKeyInfo` whose curve is written out as
/// domain parameters, which aws-lc takes when they are exactly the named
/// curve's: rind-dimpl agrees on aws-lc-rs's secret with it, and gives each
/// variant around it the verdict dimpl's aws-lc-rs provider gives.
#[test]
fn explicit_parameters_match_aws_lc() {
    use ::aws_lc_rs::agreement::{self, PrivateKey, UnparsedPublicKey};

    let p256 = Explicit::new([
        "ffffffff00000001000000000000000000000000ffffffffffffffffffffffff",
        "ffffffff00000001000000000000000000000000fffffffffffffffffffffffc",
        "5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b",
        "6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296",
        "4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5",
        "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
    ]);
    let p384 = Explicit::new([
        "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff",
        "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000fffffffc",
        "b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef",
        "aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7",
        "3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f",
        "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
    ]);
    let aws = aws_lc_rs::default_provider();
    let rind = rind();
    let curves = [
        (NamedGroup::Secp256r1, &agreement::ECDH_P256, &p256, &p384),
        (NamedGroup::Secp384r1, &agreement::ECDH_P384, &p384, &p256),
    ];
    for (group, algorithm, ours, other) in curves {
        let private = PrivateKey::generate(algorithm).unwrap();
        let point = private.compute_public_key().unwrap().as_ref().to_vec();

        let spki = ours.spki(&point);
        let (public, secret) = agree(group, &spki).expect("rind-dimpl takes the share");
        let theirs = agreement::agree(
            &private,
            UnparsedPublicKey::new(algorithm, &public),
            (),
            |secret| Ok(secret.to_vec()),
        );
        assert_eq!(Ok(secret), theirs, "{group:?}");

        let edit = |change: &dyn Fn(&mut Explicit)| {
            let mut explicit = ours.clone();
            change(&mut explicit);
            explicit
        };
        let field = (point.len() - 1) / 2;
        let variants = [
            (ours.clone(), true),
            (edit(&|e| e.seed = Some(vec![0, 0xc4, 0x9d])), true),
            (edit(&|e| e.cofactor = Some(vec![1])), true),
            (edit(&|e| e.a.insert(0, 0)), true),
            (edit(&|e| e.b = [&[0, 0][..], &e.b].concat()), true),
            (
                edit(&|e| {
                    let (x, y) = e.base[1..].split_at(field);
                    e.base = [&[4, 0][..], x, &[0], y].concat();
                }),
                true,
            ),
            (edit(&|e| e.base.insert(1, 0)), false),
            (
                edit(&|e| e.base[0] = 2 | (point[point.len() - 1] & 1)),
                false,
            ),
            (edit(&|e| e.base.truncate(field + 1)), false),
            (edit(&|e| e.cofactor = Some(vec![2])), false),
            (edit(&|e| e.cofactor = Some(vec![0, 1])), false),
            (edit(&|e| e.seed = Some(vec![])), true),
            (edit(&|e| e.after = tlv(0x05, &[])), false),
            (edit(&|e| e.version = vec![2]), false),
            (edit(&|e| e.version = vec![0, 1]), false),
            (edit(&|e| e.field_type = unhex("2a8648ce3d0102")), false),
            (
                edit(&|e| {
                    e.prime.remove(0);
                }),
                false,
            ),
            (edit(&|e| e.prime.insert(0, 0)), false),
            (
                edit(&|e| {
                    e.order.remove(0);
                }),
                false,
            ),
            (edit(&|e| e.order.insert(0, 0)), false),
            (edit(&|e| *e.b.last_mut().unwrap() ^= 1), false),
            (edit(&|e| *e.base.last_mut().unwrap() ^= 1), false),
            (edit(&|e| e.a = vec![]), false),
            ((*other).clone(), false),
        ];
        for (explicit, accepted) in variants {
            let spki = explicit.spki(&point);
            assert_eq!(
                accepts(&aws, group, &spki),
                accepted,
                "{group:?} {spki:02x?}"
            );
            assert_eq!(
                accepts(&rind, group, &spki),
                accepted,
                "{group:?} {spki:02x?}"
            );
        }
    }
}

#[test]
fn suite_parameters_match_aws_lc() {
    let aws_lc = aws_lc_rs::default_provider();
    let provider = rind();
    for suite in provider.cipher_suites {
        let reference = aws_lc
            .cipher_suites
            .iter()
            .find(|other| other.suite() == suite.suite())
            .unwrap();
        assert_eq!(suite.hash_algorithm(), reference.hash_algorithm());
        assert_eq!(suite.tag_len(), reference.tag_len());
        assert_eq!(suite.key_lengths(), reference.key_lengths());
        assert_eq!(suite.explicit_nonce_len(), reference.explicit_nonce_len());
    }
    for suite in provider.dtls13_cipher_suites {
        let reference = aws_lc
            .dtls13_cipher_suites
            .iter()
            .find(|other| other.suite() == suite.suite())
            .unwrap();
        assert_eq!(suite.hash_algorithm(), reference.hash_algorithm());
        assert_eq!(suite.tag_len(), reference.tag_len());
        assert_eq!(suite.key_len(), reference.key_len());
        assert_eq!(suite.iv_len(), reference.iv_len());
    }
}

#[test]
fn signing_keys_match_aws_lc() {
    let reference = aws_lc_rs::default_provider();
    for algorithm in [
        &rcgen::PKCS_ECDSA_P256_SHA256,
        &rcgen::PKCS_ECDSA_P384_SHA384,
    ] {
        let (_, pkcs8) = certificate(algorithm);
        let key = rind().key_provider.load_private_key(&pkcs8).unwrap();
        let aws_lc = reference.key_provider.load_private_key(&pkcs8).unwrap();
        assert_eq!(key.hash_algorithm(), aws_lc.hash_algorithm());
        assert_eq!(
            key.supported_hash_algorithms(),
            aws_lc.supported_hash_algorithms()
        );
    }
}

#[test]
fn p384_sha256_verification_reaches_the_verifier() {
    // DTLS 1.2 may verify P-384 with SHA-256. A bad signature still takes that
    // arm: deleting it reports the pair as unsupported instead of a bad signature.
    // Eight zero bytes are refused by every verifier, so a valid signature is
    // what shows the arm picked P-384 with SHA-256. aws-lc-rs publishes that
    // pair only as a verifier. Sign its digest with the P-384 key: `sign_digest`
    // uses the digest's hash and keeps the key's ASN.1 encoding.
    let (cert, key) = certificate(&rcgen::PKCS_ECDSA_P384_SHA384);
    let signing =
        rind::ecdsa::KeyPair::from_pkcs8(&rind::ecdsa::sign::P384_SHA384_ASN1, &key).unwrap();
    let digest = rind::digest::digest(&rind::digest::SHA256, b"data");
    let signature = signing.sign_digest(&digest).unwrap();
    rind()
        .signature_verification
        .verify_signature(
            &cert,
            b"data",
            signature.as_ref(),
            HashAlgorithm::SHA256,
            SignatureAlgorithm::ECDSA,
        )
        .expect("a P-384/SHA-256 signature verifies");

    let error = rind()
        .signature_verification
        .verify_signature(
            &cert,
            b"data",
            &[0; 8],
            HashAlgorithm::SHA256,
            SignatureAlgorithm::ECDSA,
        )
        .expect_err("an eight-byte signature does not verify");
    assert!(
        matches!(error, CryptoError::SignatureVerificationFailed { .. }),
        "{error:?}"
    );
}

#[test]
fn random_fill_replaces_the_buffer() {
    // Replacing `Random::fill` with `Ok(())` leaves the caller's bytes.
    // This stays out of the crate's unit tests: `admin/ctgrind adapters` runs
    // those under valgrind, and comparing the filled buffer branches on secret
    // bytes.
    let mut buf = [0x5a; 32];
    rind().secure_random.fill(&mut buf).unwrap();
    assert_ne!(buf, [0x5a; 32]);
}

/// dimpl requires `Debug` of each object, which names it and its parameters
/// but no key.
#[test]
fn debug_names_objects_without_their_keys() {
    let provider = rind();
    let hash = provider.hash_provider.create_hash(HashAlgorithm::SHA256);
    assert_eq!(format!("{hash:?}"), "Running { .. }");

    let kx = provider
        .kx_groups
        .iter()
        .find(|kx| kx.name() == NamedGroup::X25519)
        .unwrap();
    let exchange = kx.start_exchange(Buf::new()).unwrap();
    assert_eq!(format!("{exchange:?}"), "Exchange { group: X25519, .. }");

    let (_, key) = certificate(&rcgen::PKCS_ECDSA_P256_SHA256);
    let key = provider.key_provider.load_private_key(&key).unwrap();
    assert_eq!(
        format!("{key:?}"),
        "Key { group: Secp256r1, hash: SHA256, .. }"
    );

    let suite = provider.dtls13_cipher_suites[0];
    let cipher = suite.create_cipher(&vec![7; suite.key_len()]).unwrap();
    assert_eq!(format!("{cipher:?}"), "Aead");
}

/// Applies the dimpl fuzzer's `Edit` to `share`: XOR, then cut from the end.
fn edit_share(share: &mut Vec<u8>, flips: &[(u16, u8)], cut: u8) {
    if !share.is_empty() {
        for &(index, xor) in flips {
            let index = usize::from(index) % share.len();
            share[index] ^= xor;
        }
    }
    share.truncate(share.len().saturating_sub(usize::from(cut)));
}
/// A fresh aws-lc public key, edited as the fuzzer does, whose hybrid prefix
/// matches `y`. aws-lc accepts that point and refuses the other parity.
fn matching_hybrid(group: NamedGroup, flips: &[(u16, u8)]) -> Vec<u8> {
    for _ in 0..64 {
        let mut share = aws_share(group);
        assert_eq!(share[0], 0x04, "{group:?} publishes an uncompressed point");
        edit_share(&mut share, flips, 0);
        if (share[0] & 1) == (share[share.len() - 1] & 1) {
            return share;
        }
    }
    panic!("{group:?} produced no parity-matching hybrid share");
}
/// The dimpl fuzzer inputs `02ff696910a40079fffff70000ff0000020a` (P-256) and
/// `09a0ff97fbffffff970100000340002b01db0d250c0c06` (P-384) are `KeyShare`
/// edits of a fresh uncompressed point: P-256 XORs index 247 with 0 and index
/// 0 with 2, and P-384 XORs index 0 with 3. Neither cuts. The prefix becomes
/// SEC1 hybrid `0x06` or `0x07`, and the coordinates stay. aws-lc-rs accepts
/// that point when the prefix's low bit matches `y`, and accepts the same
/// point compressed. Both refuse a hybrid prefix whose parity does not match,
/// and the point at infinity.
#[test]
fn nist_hybrid_key_shares_match_aws_lc() {
    let aws = aws_lc_rs::default_provider();
    let rind = rind();
    let cases = [
        (NamedGroup::Secp256r1, &[(247u16, 0u8), (0, 2)][..]),
        (NamedGroup::Secp384r1, &[(0, 3)][..]),
    ];
    for (group, flips) in cases {
        let share = matching_hybrid(group, flips);
        assert_eq!(
            accepts(&rind, group, &share),
            accepts(&aws, group, &share),
            "{group:?} hybrid {:02x}",
            share[0]
        );

        // Flip only the prefix (`0x06` / `0x07`). `y` stays on the curve, and
        // its parity no longer matches the prefix.
        let mut mismatched = share.clone();
        mismatched[0] ^= 1;
        assert_eq!(
            accepts(&rind, group, &mismatched),
            accepts(&aws, group, &mismatched),
            "{group:?} hybrid prefix parity"
        );
        assert!(
            !accepts(&aws, group, &mismatched),
            "{group:?} aws-lc-rs accepted a hybrid point whose prefix parity does not match y"
        );

        let mut uncompressed = share.clone();
        uncompressed[0] = 0x04;
        let compressed = compress(&uncompressed);
        assert_eq!(
            accepts(&rind, group, &compressed),
            accepts(&aws, group, &compressed),
            "{group:?} compressed"
        );
        assert!(
            accepts(&aws, group, &compressed),
            "{group:?} aws-lc-rs refused a compressed point"
        );

        for peer in [&[0u8][..], &compressed[..compressed.len() - 1]] {
            assert_eq!(
                accepts(&rind, group, peer),
                accepts(&aws, group, peer),
                "{group:?} {peer:?}"
            );
            assert!(!accepts(&aws, group, peer), "{group:?} {peer:?}");
        }
    }
}
/// A fresh uncompressed public key from dimpl's aws-lc-rs provider.
fn aws_share(group: NamedGroup) -> Vec<u8> {
    let aws = aws_lc_rs::default_provider();
    let kx = aws.kx_groups.iter().find(|kx| kx.name() == group).unwrap();
    kx.start_exchange(Buf::new()).unwrap().pub_key().to_vec()
}

/// Asserts rind-dimpl and dimpl's aws-lc-rs provider give `share` the same
/// verdict, naming the share if rind-dimpl panics instead.
fn assert_same_verdict(group: NamedGroup, share: &[u8]) {
    let ours = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        accepts(&rind(), group, share)
    }))
    .unwrap_or_else(|_| panic!("{group:?} panicked on {share:02x?}"));
    let theirs = accepts(&aws_lc_rs::default_provider(), group, share);
    assert_eq!(ours, theirs, "{group:?} {share:02x?}");
}

/// `a + b` for big-endian numbers of the same length, which must not overflow.
fn add_be(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut sum = a.to_vec();
    let mut carry = 0u16;
    for (digit, &b) in sum.iter_mut().zip(b).rev() {
        let total = u16::from(*digit) + u16::from(b) + carry;
        *digit = total as u8;
        carry = total >> 8;
    }
    assert_eq!(carry, 0, "the sum overflows");
    sum
}
fn hex(digits: &str) -> Vec<u8> {
    (0..digits.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&digits[i..i + 2], 16).unwrap())
        .collect()
}

/// Every form and length a peer can send a NIST group, valid or hostile, gets
/// the same verdict from rind-dimpl as from dimpl's aws-lc-rs provider: each
/// SEC1 prefix from the point at infinity's `0x00` past hybrid `0x07`, and
/// `0xff`, at every NIST curve's compressed and uncompressed length and one
/// byte either side; the point at infinity; empty and oversized shares; and,
/// in each of the uncompressed, compressed, and hybrid forms, `x` or `y` all
/// ones, `x` equal to the field prime, `x + p` for a valid small `x`, an `x`
/// with a flipped bit, the other `y`, an off-curve `y`, and one byte short or
/// long.
#[test]
fn nist_share_field_edges_match_aws_lc() {
    for (group, algorithm, prime) in [
        (
            NamedGroup::Secp256r1,
            &rind::agreement::ECDH_P256,
            "ffffffff00000001000000000000000000000000ffffffffffffffffffffffff",
        ),
        (
            NamedGroup::Secp384r1,
            &rind::agreement::ECDH_P384,
            "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe\
             ffffffff0000000000000000ffffffff",
        ),
    ] {
        let prime = hex(prime);
        let field = prime.len();
        let point = aws_share(group);
        assert_eq!(point.len(), 1 + 2 * field);

        // The smallest `x` on the curve, found by aws-lc-rs, so that `x + p`
        // fits the field and only a reduction mod `p` would accept it.
        let small = (0u8..=255)
            .map(|x| {
                let mut share = vec![0x02; 1 + field];
                share[1..].fill(0);
                share[field] = x;
                share
            })
            .find(|share| accepts(&aws_lc_rs::default_provider(), group, share))
            .expect("a small x on the curve");
        let small_point = rind::agreement::PublicKey::new(algorithm, &small)
            .unwrap()
            .as_ref()
            .to_vec();

        let mut shares = vec![vec![], vec![0], vec![0; point.len()], vec![0xff; 4096]];
        for prefix in [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0xff] {
            for len in [33, 49, 65, 67, 97, 133] {
                for len in [len - 1, len, len + 1] {
                    let mut share: Vec<u8> = point.iter().copied().cycle().take(len).collect();
                    share[0] = prefix;
                    shares.push(share);
                }
            }
        }

        let mut bases = Vec::new();
        for (uncompressed, small_x) in [(&point, false), (&small_point, true)] {
            bases.push((uncompressed.clone(), small_x));
            bases.push((compress(uncompressed), small_x));
            for prefix in [0x06, 0x07] {
                let mut hybrid = uncompressed.clone();
                hybrid[0] = prefix;
                bases.push((hybrid, small_x));
            }
        }
        for (share, small_x) in &bases {
            let x = 1..=field;
            let mut x_max = share.clone();
            x_max[x.clone()].fill(0xff);
            let mut x_prime = share.clone();
            x_prime[x.clone()].copy_from_slice(&prime);
            let mut x_flip = share.clone();
            x_flip[field] ^= 1;
            let mut other_y = share.clone();
            other_y[0] ^= 1;
            let mut long = share.clone();
            long.push(0);
            shares.extend([
                x_max,
                x_prime,
                x_flip,
                other_y,
                long,
                share[..share.len() - 1].to_vec(),
            ]);
            if *small_x {
                let mut x_plus_p = share.clone();
                x_plus_p[x.clone()].copy_from_slice(&add_be(&share[x], &prime));
                shares.push(x_plus_p);
            }
            if share.len() == point.len() {
                let mut y_max = share.clone();
                y_max[1 + field..].fill(0xff);
                let mut off_curve = share.clone();
                off_curve[share.len() - 2] ^= 1;
                shares.extend([y_max, off_curve]);
            }
        }
        shares.extend(bases.into_iter().map(|(share, _)| share));
        for share in shares {
            assert_same_verdict(group, &share);
        }
    }
}
/// Every truncation of `share`, and each byte with its low or high bit
/// flipped, gets the same verdict from both providers and no panic.
fn assert_mutations_match(group: NamedGroup, share: &[u8]) {
    for len in 0..share.len() {
        assert_same_verdict(group, &share[..len]);
    }
    for i in 0..share.len() {
        for bit in [0x01, 0x80] {
            let mut mutated = share.to_vec();
            mutated[i] ^= bit;
            assert_same_verdict(group, &mutated);
        }
    }
}

/// Every truncation of a valid share, and each byte of it with its low or
/// high bit flipped, gets an error or a secret from rind-dimpl, never a
/// panic, and the same verdict as from dimpl's aws-lc-rs provider: X25519's
/// share, and a NIST group's in the uncompressed, compressed, and both hybrid
/// forms.
#[test]
fn mutated_key_shares_match_aws_lc() {
    for group in [
        NamedGroup::X25519,
        NamedGroup::Secp256r1,
        NamedGroup::Secp384r1,
    ] {
        let point = aws_share(group);
        let mut bases = vec![point.clone()];
        if group != NamedGroup::X25519 {
            bases.push(compress(&point));
            for prefix in [0x06, 0x07] {
                let mut hybrid = point.clone();
                hybrid[0] = prefix;
                bases.push(hybrid);
            }
        }
        for share in bases {
            assert_mutations_match(group, &share);
        }
    }
}
