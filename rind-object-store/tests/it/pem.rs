//! The provider reads PEM keys as rustls-pki-types' `PrivateKeyDer::from_pem_slice`,
//! which object_store's own providers use, does: the same inputs load, to the
//! same key, and the rest are refused.

use aws_lc_rs::{rand, signature};
use object_store::client::SigningAlgorithm;
use rustls_pki_types::PrivateKeyDer;
use rustls_pki_types::pem::PemObject;

const PKCS8: &str = include_str!("../data/rsa2048.pkcs8.pem");
const PKCS1: &str = include_str!("../data/rsa2048.pkcs1.pem");
const SEC1: &str = include_str!("../data/p256.sec1.pem");

const ALPHABET: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/// The key rustls-pki-types reads from `pem`, loaded by aws-lc-rs.
fn reference(pem: &[u8]) -> Option<signature::RsaKeyPair> {
    match PrivateKeyDer::from_pem_slice(pem).ok()? {
        PrivateKeyDer::Pkcs8(key) => signature::RsaKeyPair::from_pkcs8(key.secret_pkcs8_der()).ok(),
        PrivateKeyDer::Pkcs1(key) => signature::RsaKeyPair::from_der(key.secret_pkcs1_der()).ok(),
        _ => None,
    }
}

/// Checks rind loads `pem` exactly when rustls-pki-types and aws-lc-rs do,
/// and to the same key.
fn agrees(pem: &str, what: &str) {
    let rind = rind_object_store::default_provider().sign(SigningAlgorithm::RS256, pem.as_bytes());
    let reference = reference(pem.as_bytes());
    assert_eq!(rind.is_ok(), reference.is_some(), "{what}: {pem:?}");
    if let (Ok(signer), Some(reference)) = (rind, reference) {
        let mut expected = vec![0; reference.public_modulus_len()];
        reference
            .sign(
                &signature::RSA_PKCS1_SHA256,
                &rand::SystemRandom::new(),
                b"message",
                &mut expected,
            )
            .unwrap();
        assert_eq!(signer.sign(b"message").unwrap(), expected, "{what}");
    }
}

/// `pem`'s BEGIN line, its base64 on one line, and its END line.
fn split(pem: &str) -> (&str, String, &str) {
    let lines: Vec<&str> = pem.lines().collect();
    let (begin, end) = (lines[0], lines[lines.len() - 1]);
    (begin, lines[1..lines.len() - 1].concat(), end)
}

/// `base64` wrapped at `width` characters, each line ending in `eol`.
fn wrap(base64: &str, width: usize, eol: &str) -> String {
    base64
        .as_bytes()
        .chunks(width)
        .map(|line| format!("{}{eol}", std::str::from_utf8(line).unwrap()))
        .collect()
}

#[test]
fn matches_rustls_pki_types() {
    const CERTIFICATE: &str =
        "-----BEGIN CERTIFICATE-----\nbm90IGEgY2VydGlmaWNhdGU=\n-----END CERTIFICATE-----\n";
    for pem in [PKCS8, PKCS1] {
        let (begin, base64, end) = split(pem);
        let section = |body: &str| format!("{begin}\n{body}{end}\n");
        let unpadded = base64.trim_end_matches('=');
        // A last character with bits set beyond the last whole byte.
        let mut tail_bits = unpadded.as_bytes().to_vec();
        let last = tail_bits.last_mut().unwrap();
        *last = ALPHABET[ALPHABET.iter().position(|c| c == last).unwrap() + 1];
        let tail_bits = String::from_utf8(tail_bits).unwrap();
        let mut pad_inside = base64.clone();
        pad_inside.insert(8, '=');
        let mut not_base64 = base64.clone();
        not_base64.replace_range(100..101, "!");
        let spaced: String = base64
            .chars()
            .enumerate()
            .flat_map(|(i, c)| [c].into_iter().chain((i % 7 == 0).then_some(' ')))
            .collect();
        let cases = [
            (pem.to_owned(), "as written"),
            (pem.replace('\n', "\r\n"), "CRLF"),
            (pem.replace('\n', "\r"), "CR"),
            (section(&wrap(&base64, 16, "\n")), "16-character lines"),
            (section(&wrap(&base64, 76, "\n")), "76-character lines"),
            (section(&format!("{base64}\n")), "one line"),
            (section(&wrap(unpadded, 64, "\n")), "no padding"),
            (section(&wrap(&tail_bits, 64, "\n")), "nonzero tail bits"),
            (
                section(&wrap(&format!("{unpadded}="), 64, "\n")),
                "short padding",
            ),
            (
                section(&wrap(&format!("{base64}="), 64, "\n")),
                "extra padding",
            ),
            (section(&wrap(&pad_inside, 64, "\n")), "padding inside"),
            (section(&wrap(&not_base64, 64, "\n")), "invalid character"),
            (
                section(&wrap(&base64[..base64.len() - 5], 64, "\n")),
                "truncated",
            ),
            (
                section(&wrap(&spaced, 64, "\n\t\n")),
                "spaces, tabs, and blank lines",
            ),
            (
                format!("preamble\n{pem}trailing text\n"),
                "surrounding text",
            ),
            (pem.trim_end().to_owned(), "no final line ending"),
            (format!("{CERTIFICATE}{pem}"), "leading certificate"),
            (
                format!("{}{pem}", CERTIFICATE.replace("bm90", "b!90")),
                "leading certificate with invalid base64",
            ),
            (
                format!("{}{pem}", CERTIFICATE.replace("CERTIFICATE", "UNKNOWN")),
                "leading unknown section",
            ),
            (
                format!(
                    "{}{pem}",
                    CERTIFICATE
                        .replace("CERTIFICATE", "UNKNOWN")
                        .replace("bm90", "b!90")
                ),
                "leading unknown section with invalid base64",
            ),
            (format!("{SEC1}{pem}"), "leading SEC1 key"),
            (format!("{pem}{SEC1}"), "trailing SEC1 key"),
            (pem.replace(end, ""), "no END line"),
            (
                pem.replace(end, &format!("{end} trailing")),
                "text after END",
            ),
            (
                pem.replacen("-----\n", " - - - - -\n", 1),
                "spaced BEGIN hyphens",
            ),
            (pem.replacen("-----\n", "------\n", 1), "six BEGIN hyphens"),
            (pem.replacen("-----\n", "----\n", 1), "four BEGIN hyphens"),
            (
                pem.replacen("-----\n", " -----\n", 1),
                "space before BEGIN hyphens",
            ),
            (
                format!("-----BEGIN UNKNOWN-----\nAAAA\n{pem}"),
                "unended unknown section first",
            ),
            (String::new(), "empty"),
        ];
        for (input, what) in &cases {
            agrees(input, what);
        }
    }
}

/// rind refuses bytes after a key's DER, which aws-lc-rs ignores, as the
/// README says.
#[test]
fn bytes_after_the_key_are_refused() {
    for pem in [PKCS8, PKCS1] {
        let (begin, base64, end) = split(pem);
        let padding = base64.len() - base64.trim_end_matches('=').len();
        // A zero byte in place of one of padding, or else in a new group.
        let longer = match padding {
            0 => format!("{base64}AA=="),
            1 => base64.replace('=', "A"),
            _ => base64.replacen('=', "A", 1),
        };
        let longer = format!("{begin}\n{longer}\n{end}\n");
        assert!(reference(longer.as_bytes()).is_some());
        assert!(
            rind_object_store::default_provider()
                .sign(SigningAlgorithm::RS256, longer.as_bytes())
                .is_err()
        );
    }
}
