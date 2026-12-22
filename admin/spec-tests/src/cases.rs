//! The tests: each spec on its published vectors, then on random inputs
//! against rind.

mod argon;
mod hpke;

use std::collections::BTreeMap;
use std::num::NonZeroU32;

use serde_json::Value;

use crate::From::{Rind, Vector};
use crate::{Run, hex, trim, unhex};

/// A section's name, the group of specs it runs, and its tests.
pub type Section = (&'static str, &'static str, fn(&mut Run));

/// The sections, each run with its own server, SLH-DSA's first, then the rest,
/// and the slowest of each group first. The unsampled run's slowest sections
/// are split, so that none takes more than about 20 minutes and a runner's
/// four cores stay busy: ML-KEM into parts of each file's cases, ML-DSA the
/// same way, SHA-2 by hash, and PBKDF2 by hash.
pub const SECTIONS: &[Section] = &[
    ("slhdsa-shake-256f", "slhdsa", |run| {
        slhdsa::<rind::slh_dsa::SlhDsaShake256f>(run, "SLH-DSA-SHAKE-256f")
    }),
    ("slhdsa-shake-192s", "slhdsa", |run| {
        slhdsa::<rind::slh_dsa::SlhDsaShake192s>(run, "SLH-DSA-SHAKE-192s")
    }),
    ("slhdsa-shake-256s", "slhdsa", |run| {
        slhdsa::<rind::slh_dsa::SlhDsaShake256s>(run, "SLH-DSA-SHAKE-256s")
    }),
    ("slhdsa-shake-192f", "slhdsa", |run| {
        slhdsa::<rind::slh_dsa::SlhDsaShake192f>(run, "SLH-DSA-SHAKE-192f")
    }),
    ("slhdsa-sha2-256f", "slhdsa", |run| {
        slhdsa::<rind::slh_dsa::SlhDsaSha2_256f>(run, "SLH-DSA-SHA2-256f")
    }),
    ("slhdsa-shake-128f", "slhdsa", |run| {
        slhdsa::<rind::slh_dsa::SlhDsaShake128f>(run, "SLH-DSA-SHAKE-128f")
    }),
    ("slhdsa-shake-128s", "slhdsa", |run| {
        slhdsa::<rind::slh_dsa::SlhDsaShake128s>(run, "SLH-DSA-SHAKE-128s")
    }),
    ("slhdsa-sha2-192s", "slhdsa", |run| {
        slhdsa::<rind::slh_dsa::SlhDsaSha2_192s>(run, "SLH-DSA-SHA2-192s")
    }),
    ("slhdsa-sha2-256s", "slhdsa", |run| {
        slhdsa::<rind::slh_dsa::SlhDsaSha2_256s>(run, "SLH-DSA-SHA2-256s")
    }),
    ("slhdsa-sha2-192f", "slhdsa", |run| {
        slhdsa::<rind::slh_dsa::SlhDsaSha2_192f>(run, "SLH-DSA-SHA2-192f")
    }),
    ("slhdsa-sha2-128s", "slhdsa", |run| {
        slhdsa::<rind::slh_dsa::SlhDsaSha2_128s>(run, "SLH-DSA-SHA2-128s")
    }),
    ("slhdsa-sha2-128f", "slhdsa", |run| {
        slhdsa::<rind::slh_dsa::SlhDsaSha2_128f>(run, "SLH-DSA-SHA2-128f")
    }),
    ("ed25519", "rest", ed25519),
    ("ed448", "rest", ed448),
    ("hpke", "rest", hpke::run),
    ("hpke-pq", "models", hpke::run_pq),
    ("pbkdf2-sha1", "rest", |run| pbkdf2(run, "sha1")),
    ("ecdsa", "rest", ecdsa),
    ("rfc6979", "rest", rfc6979),
    ("nist", "rest", nist),
    ("mldsa87.0", "rest", |run| {
        mldsa::<rind::ml_dsa::MlDsa87>(run, "87", 0, 4)
    }),
    ("mldsa87.1", "rest", |run| {
        mldsa::<rind::ml_dsa::MlDsa87>(run, "87", 1, 4)
    }),
    ("mldsa87.2", "rest", |run| {
        mldsa::<rind::ml_dsa::MlDsa87>(run, "87", 2, 4)
    }),
    ("mldsa87.3", "rest", |run| {
        mldsa::<rind::ml_dsa::MlDsa87>(run, "87", 3, 4)
    }),
    ("aes_modes", "rest", aes_modes),
    ("nohw-cbc", "models", nohw_cbc),
    ("argon-block", "models", argon::run),
    ("mcu", "models", mcu),
    ("mldsa65.0", "rest", |run| {
        mldsa::<rind::ml_dsa::MlDsa65>(run, "65", 0, 3)
    }),
    ("mldsa65.1", "rest", |run| {
        mldsa::<rind::ml_dsa::MlDsa65>(run, "65", 1, 3)
    }),
    ("mldsa65.2", "rest", |run| {
        mldsa::<rind::ml_dsa::MlDsa65>(run, "65", 2, 3)
    }),
    ("mldsa44.0", "rest", |run| {
        mldsa::<rind::ml_dsa::MlDsa44>(run, "44", 0, 2)
    }),
    ("mldsa44.1", "rest", |run| {
        mldsa::<rind::ml_dsa::MlDsa44>(run, "44", 1, 2)
    }),
    ("gcm", "rest", gcm),
    ("gcm-kernels", "models", gcm_stream),
    ("pbkdf2-sha256", "rest", |run| pbkdf2(run, "sha256")),
    ("pbkdf2-sha512", "rest", |run| pbkdf2(run, "sha512")),
    ("pbkdf2-sha384", "rest", |run| pbkdf2(run, "sha384")),
    ("xwing", "models", xwing),
    ("sha3", "rest", sha3),
    ("symcrypt", "models", |run| {
        sha3_vectors(
            run,
            &[("SHA3_256", "sha3_256-symcrypt")],
            &[("SHAKE128", "shake128-symcrypt")],
        );
    }),
    ("mlkem768.0", "models", |run| {
        mlkem::<rind::kem::MlKem768>(run, "768", 0, 4)
    }),
    ("mlkem768.1", "models", |run| {
        mlkem::<rind::kem::MlKem768>(run, "768", 1, 4)
    }),
    ("mlkem768.2", "models", |run| {
        mlkem::<rind::kem::MlKem768>(run, "768", 2, 4)
    }),
    ("mlkem768.3", "models", |run| {
        mlkem::<rind::kem::MlKem768>(run, "768", 3, 4)
    }),
    ("mlkem512.0", "models", |run| {
        mlkem::<rind::kem::MlKem512>(run, "512", 0, 2)
    }),
    ("mlkem512.1", "models", |run| {
        mlkem::<rind::kem::MlKem512>(run, "512", 1, 2)
    }),
    ("mlkem1024.0", "models", |run| {
        mlkem::<rind::kem::MlKem1024>(run, "1024", 0, 8)
    }),
    ("mlkem1024.1", "models", |run| {
        mlkem::<rind::kem::MlKem1024>(run, "1024", 1, 8)
    }),
    ("mlkem1024.2", "models", |run| {
        mlkem::<rind::kem::MlKem1024>(run, "1024", 2, 8)
    }),
    ("mlkem1024.3", "models", |run| {
        mlkem::<rind::kem::MlKem1024>(run, "1024", 3, 8)
    }),
    ("mlkem1024.4", "models", |run| {
        mlkem::<rind::kem::MlKem1024>(run, "1024", 4, 8)
    }),
    ("mlkem1024.5", "models", |run| {
        mlkem::<rind::kem::MlKem1024>(run, "1024", 5, 8)
    }),
    ("mlkem1024.6", "models", |run| {
        mlkem::<rind::kem::MlKem1024>(run, "1024", 6, 8)
    }),
    ("mlkem1024.7", "models", |run| {
        mlkem::<rind::kem::MlKem1024>(run, "1024", 7, 8)
    }),
    ("rsa", "rest", rsa),
    ("rsa-oaep", "rest", rsa_oaep),
    ("sha2-sha256", "rest", |run| sha2(run, "sha256")),
    ("sha2-sha512", "rest", |run| sha2(run, "sha512")),
    ("sha2-sha512_256", "rest", |run| sha2(run, "sha512_256")),
    ("sha2-sha384", "rest", |run| sha2(run, "sha384")),
    ("md5", "rest", md5),
    ("aes", "rest", aes),
    ("chacha", "rest", chacha),
    ("kdfs", "rest", kdfs),
    ("x25519", "rest", x25519),
    ("x448", "rest", x448),
    ("macs", "rest", macs),
    ("layout", "models", layout),
    ("shuffle", "models", shuffle),
    ("clmul", "models", clmul),
    ("core", "models", crate::core_models::run),
];

/// The lowercase hex of a hex or quoted string, as the server reads it.
fn h(s: &str) -> String {
    hex(&unhex(s))
}

/// The words of a request.
fn w(words: &[&String]) -> Vec<String> {
    words.iter().map(|s| s.to_string()).collect()
}

/// `words` as the `&[&str]` `Run::check` takes.
fn r(words: &[String]) -> Vec<&str> {
    words.iter().map(String::as_str).collect()
}

// ## Vector files

/// A FileTest or CAVP record: its fields, and the bracketed section headers
/// above it, `[key = value]` by key and the rest, such as CAVP's curve and
/// its method under it, in order.
struct Record {
    section: BTreeMap<String, String>,
    headers: Vec<String>,
    fields: Vec<(String, String)>,
}

impl Record {
    fn get(&self, key: &str) -> Option<&str> {
        self.fields
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v.as_str())
    }

    fn s(&self, key: &str) -> &str {
        self.get(key)
            .unwrap_or_else(|| panic!("spec-tests: no {key} in {:?}", self.fields))
    }

    fn h(&self, key: &str) -> String {
        h(self.s(key))
    }

    fn bytes(&self, key: &str) -> Vec<u8> {
        unhex(self.s(key))
    }

    fn n(&self, key: &str) -> usize {
        self.s(key)
            .trim()
            .parse()
            .unwrap_or_else(|_| panic!("spec-tests: {key} is not a number"))
    }

    fn sect(&self, key: &str) -> &str {
        self.section.get(key).map(String::as_str).unwrap_or("")
    }

    /// The curve a header names, as `[P-256]` or `[P-256,SHA-256]` do, and
    /// the hash after it, if any.
    fn curve(&self) -> Option<(&'static Curve, Option<&str>)> {
        self.headers.iter().find_map(|h| {
            let (c, hash) = match h.split_once(',') {
                Some((c, hash)) => (c, Some(hash)),
                None => (h.as_str(), None),
            };
            curve(c).map(|c| (c, hash))
        })
    }
}

/// Reads a vector file at `path`, decompressing `<path>.zst` when present.
pub(super) fn read_vector_bytes(path: &std::path::Path) -> Vec<u8> {
    use std::io::Read;

    let mut zst = path.as_os_str().to_os_string();
    zst.push(".zst");
    let zst = std::path::PathBuf::from(zst);
    if zst.exists() {
        let file = std::fs::File::open(&zst)
            .unwrap_or_else(|e| panic!("spec-tests: {}: {e}", zst.display()));
        let mut decoder = ruzstd::decoding::StreamingDecoder::new(std::io::BufReader::new(file))
            .unwrap_or_else(|e| panic!("spec-tests: {}: {e}", zst.display()));
        let mut out = Vec::new();
        decoder
            .read_to_end(&mut out)
            .unwrap_or_else(|e| panic!("spec-tests: {}: {e}", zst.display()));
        out
    } else {
        std::fs::read(path).unwrap_or_else(|e| panic!("spec-tests: {}: {e}", path.display()))
    }
}

/// Reads a UTF-8 vector file at `path`, decompressing `<path>.zst` when present.
pub(super) fn read_vector_string(path: &std::path::Path) -> String {
    String::from_utf8(read_vector_bytes(path))
        .unwrap_or_else(|e| panic!("spec-tests: {}: {e}", path.display()))
}

/// The records of a FileTest (`Key = value` or `KEY: value`) or CAVP
/// response file, sampled.
fn records(run: &mut Run, rel: &str) -> Vec<Record> {
    run.source(rel);
    let path = run.path(rel);
    let text = read_vector_string(&path);
    let mut out = Vec::new();
    let mut section = BTreeMap::new();
    let mut headers: Vec<String> = Vec::new();
    // Whether a record followed the last header, so the next starts a new
    // block of unkeyed headers.
    let mut recorded = false;
    let mut fields: Vec<(String, String)> = Vec::new();
    let mut flush = |fields: &mut Vec<(String, String)>,
                     section: &BTreeMap<String, String>,
                     headers: &[String],
                     recorded: &mut bool| {
        if !fields.is_empty() {
            out.push(Record {
                section: section.clone(),
                headers: headers.to_vec(),
                fields: std::mem::take(fields),
            });
            *recorded = true;
        }
    };
    for line in text.lines() {
        let line = line.trim_end_matches('\r');
        if line.starts_with('#') {
            continue;
        }
        if line.trim().is_empty() {
            flush(&mut fields, &section, &headers, &mut recorded);
            continue;
        }
        if let Some(header) = line
            .trim()
            .strip_prefix('[')
            .and_then(|l| l.strip_suffix(']'))
        {
            flush(&mut fields, &section, &headers, &mut recorded);
            if recorded {
                headers.clear();
                recorded = false;
            }
            match header.split_once('=') {
                Some((k, v)) => {
                    section.insert(k.trim().to_owned(), v.trim().to_owned());
                }
                None => headers.push(header.trim().to_owned()),
            }
            continue;
        }
        let at = match (line.find('='), line.find(':')) {
            (Some(a), Some(b)) => a.min(b),
            (Some(a), None) | (None, Some(a)) => a,
            (None, None) => continue,
        };
        fields.push((
            line[..at].trim().to_owned(),
            line[at + 1..].trim().to_owned(),
        ));
    }
    flush(&mut fields, &section, &headers, &mut recorded);
    run.sample(out)
}

/// The groups and tests of a Wycheproof file, sampled.
fn wycheproof(run: &mut Run, name: &str) -> Vec<(Value, Value)> {
    run.source(&format!("wycheproof/{name}"));
    let path = run.path(&format!("wycheproof/testvectors_v1/{name}.json"));
    let text = read_vector_string(&path);
    let json: Value = serde_json::from_str(&text).unwrap();
    let mut out = Vec::new();
    for group in json["testGroups"].as_array().unwrap() {
        let mut g = group.clone();
        g.as_object_mut().unwrap().remove("tests");
        for test in group["tests"].as_array().unwrap() {
            out.push((g.clone(), test.clone()));
        }
    }
    run.sample(out)
}

fn js<'a>(v: &'a Value, key: &str) -> &'a str {
    v[key]
        .as_str()
        .unwrap_or_else(|| panic!("spec-tests: no {key} in {v}"))
}

fn jh(v: &Value, key: &str) -> String {
    h(js(v, key))
}

fn jn(v: &Value, key: &str) -> u64 {
    v[key]
        .as_u64()
        .unwrap_or_else(|| panic!("spec-tests: no {key} in {v}"))
}

/// Whether an AEAD `-open` reply is a refusal: a message token, then the
/// status `0`, and nothing else.
fn refused(got: &str) -> bool {
    matches!(got.split(' ').collect::<Vec<_>>()[..], [_, "0"])
}

fn valid(t: &Value) -> bool {
    js(t, "result") == "valid"
}

fn label(file: &str, t: &Value) -> String {
    format!("{file} #{}", t["tcId"])
}

/// Checks the server's verdict on a case whose expected result is `want`, a
/// Wycheproof result: `acceptable` takes either.
fn verdict(run: &mut Run, label: &str, words: &[&str], want: &str, refused: &[&str]) {
    let got = run.ask(Vector, words);
    let accepted = got == "1";
    let ok = match want {
        "valid" => accepted,
        "invalid" => !accepted && (got == "0" || refused.contains(&got.as_str())),
        "acceptable" => got == "1" || got == "0" || refused.contains(&got.as_str()),
        _ => panic!("spec-tests: {label}: no Wycheproof result {want:?}"),
    };
    if !ok {
        run.fail(format!(
            "{label}: {}\n  spec: {got}\n  want: {want}",
            trim(words)
        ));
    }
}

// ## Digests

const SHA2: &[(&str, &str, &rind::digest::Algorithm)] = &[
    ("SHA256", "sha256", &rind::digest::SHA256),
    ("SHA384", "sha384", &rind::digest::SHA384),
    ("SHA512", "sha512", &rind::digest::SHA512),
    ("SHA512_256", "sha512_256", &rind::digest::SHA512_256),
];

const SHA3: &[(&str, &str, &rind::digest::Algorithm)] = &[
    ("SHA3_256", "sha3_256", &rind::digest::SHA3_256),
    ("SHA3_384", "sha3_384", &rind::digest::SHA3_384),
    ("SHA3_512", "sha3_512", &rind::digest::SHA3_512),
];

/// Whether s2n-bignum's SHA-2 runs on a vector of `len` bytes. SHA-256's
/// schedule, `sha256_msg_schedule` as HOL Light defines it, recurses without
/// sharing, so a block costs some 25 ms, and `S2nSha256` proves it equal to
/// FIPS 180-4's spec, which runs on every message: this runs it on two
/// blocks, beside the random messages of that length it always runs on.
/// SHA-512's runs through `Rind/Exec/S2nSha512Test.lean`'s twin, which
/// shares its schedule, on every message.
fn s2n_runs(op: &str, len: usize) -> bool {
    op != "sha256" || len < 120
}

/// One SHA-2 hash on its vectors and random inputs, through the spec and its
/// s2n-bignum form, a section each. SHA-256's also runs SHA-1.
fn sha2(run: &mut Run, only: &str) {
    // CAVP's byte-aligned messages, through the spec and its s2n-bignum form.
    for (file, op, _) in SHA2.iter().filter(|(_, op, _)| *op == only) {
        for kind in ["ShortMsg", "LongMsg"] {
            let rel = format!("cavp/sha2/{file}{kind}.rsp");
            for rec in records(run, &rel) {
                let len = rec.n("Len");
                if len % 8 != 0 {
                    continue;
                }
                let m = &rec.bytes("Msg")[..len / 8];
                let md = rec.h("MD");
                run.check(Vector, &rel, &[op, &hex(m)], &md);
                if s2n_runs(op, m.len()) {
                    run.check(Vector, &rel, &[&format!("{op}-s2n"), &hex(m)], &md);
                }
            }
        }
    }
    let mut algs: Vec<(&str, &rind::digest::Algorithm)> = SHA2
        .iter()
        .filter(|(_, op, _)| *op == only)
        .map(|(_, op, alg)| (*op, *alg))
        .collect();
    if only == "sha256" {
        // RFC 3174's, as CAVP has no SHA-1 file here.
        run.source("RFC 3174");
        for (m, md) in [
            ("616263", "a9993e364706816aba3e25717850c26c9cd0d89d"),
            (
                "6162636462636465636465666465666765666768666768696768696a68696a6b696a6b6c6a6b6c6d6b6c6d6e6c6d6e6f6d6e6f706e6f7071",
                "84983e441c3bd26ebaae4aa1f95129e5e54670f1",
            ),
        ] {
            run.check(Vector, "RFC 3174", &["sha1", m], md);
        }
        algs.push(("sha1", &rind::digest::legacy::SHA1));
    }
    random_digests(run, &algs);
}

/// MD5 on RFC 1321's test suite, then random inputs.
fn md5(run: &mut Run) {
    run.source("RFC 1321");
    for (m, md) in [
        ("", "d41d8cd98f00b204e9800998ecf8427e"),
        ("a", "0cc175b9c0f1b6a831c399e269772661"),
        ("abc", "900150983cd24fb0d6963f7d28e17f72"),
        ("message digest", "f96b697d7cb7938d525a2f31aaf161d0"),
        (
            "abcdefghijklmnopqrstuvwxyz",
            "c3fcd3d76192e4007dfb496cca67e13b",
        ),
        (
            "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789",
            "d174ab98d277d9f5a5611c2c9f419d9f",
        ),
        (
            "12345678901234567890123456789012345678901234567890123456789012345678901234567890",
            "57edf4a22be3c955ac49da2e2107b67a",
        ),
    ] {
        run.check(Vector, "RFC 1321", &["md5", &hex(m.as_bytes())], md);
    }
    random_digests(run, &[("md5", &rind::digest::legacy::MD5)]);
}

fn sha3_vectors(run: &mut Run, hashes: &[(&str, &str)], xofs: &[(&str, &str)]) {
    for &(file, op) in hashes {
        for kind in ["ShortMsg", "LongMsg"] {
            let rel = format!("cavp/sha3/{file}{kind}.rsp");
            for rec in records(run, &rel) {
                let len = rec.n("Len");
                if len % 8 != 0 {
                    continue;
                }
                let m = hex(&rec.bytes("Msg")[..len / 8]);
                let md = rec.h("MD");
                run.check(Vector, &rel, &[op, &m], &md);
            }
        }
    }
    for &(file, op) in xofs {
        for kind in ["ShortMsg", "LongMsg", "VariableOut"] {
            let rel = format!("cavp/sha3/{file}{kind}.rsp");
            for rec in records(run, &rel) {
                let (len, out) = match kind {
                    "VariableOut" => (
                        rec.sect("Input Length").parse().unwrap(),
                        rec.n("Outputlen"),
                    ),
                    _ => (rec.n("Len"), rec.sect("Outputlen").parse().unwrap()),
                };
                if len % 8 != 0 || out % 8 != 0 {
                    continue;
                }
                let m = hex(&rec.bytes("Msg")[..len / 8]);
                let n = (out / 8).to_string();
                let want = rec.h("Output");
                run.check(Vector, &rel, &[op, &m, &n], &want);
            }
        }
    }
}

fn sha3(run: &mut Run) {
    let hashes: Vec<_> = SHA3.iter().map(|&(file, op, _)| (file, op)).collect();
    sha3_vectors(
        run,
        &hashes,
        &[("SHAKE128", "shake128"), ("SHAKE256", "shake256")],
    );
    let algs: Vec<(&str, &rind::digest::Algorithm)> =
        SHA3.iter().map(|(_, op, alg)| (*op, *alg)).collect();
    random_digests(run, &algs);
}

fn random_digests(run: &mut Run, algs: &[(&str, &'static rind::digest::Algorithm)]) {
    for &(op, alg) in algs {
        for _ in 0..run.random {
            let m = run.rng.message(1000);
            let want = hex(rind::digest::digest(alg, &m).as_ref());
            let msg = hex(&m);
            run.check(Rind, "random", &[op, &msg], &want);
            if op == "sha256" {
                // A message s2n-bignum's form runs on, as `s2n_runs` bounds.
                let m = &m[..m.len().min(119)];
                let want = hex(rind::digest::digest(alg, m).as_ref());
                run.check(Rind, "random", &["sha256-s2n", &hex(m)], &want);
            } else if SHA2.iter().any(|(_, o, _)| *o == op) {
                run.check(Rind, "random", &[&format!("{op}-s2n"), &msg], &want);
            }
        }
    }
}

// ## MACs

fn hmac_alg(op: &str) -> &'static rind::hmac::Algorithm {
    match op {
        "sha1" => &rind::hmac::legacy::HMAC_SHA1,
        "sha256" => &rind::hmac::HMAC_SHA256,
        "sha384" => &rind::hmac::HMAC_SHA384,
        _ => &rind::hmac::HMAC_SHA512,
    }
}

const HASHES: &[&str] = &["sha1", "sha256", "sha384", "sha512"];

/// A hash's request name from its Wycheproof, CAVP, or FileTest name.
fn hash_name(s: &str) -> Option<&'static str> {
    match s.to_ascii_uppercase().replace('-', "").as_str() {
        "SHA1" => Some("sha1"),
        "SHA256" => Some("sha256"),
        "SHA384" => Some("sha384"),
        "SHA512" => Some("sha512"),
        _ => None,
    }
}

/// A hash's output length in bytes, by its request name.
fn hash_len(op: &str) -> usize {
    match op {
        "sha1" => 20,
        "sha256" => 32,
        "sha384" => 48,
        _ => 64,
    }
}

fn macs(run: &mut Run) {
    // HMAC: CAVP, with tags truncated to Tlen.
    let rel = "cavp/hmac/HMAC.rsp";
    for rec in records(run, rel) {
        let op = match rec.sect("L") {
            "20" => "sha1",
            "32" => "sha256",
            "48" => "sha384",
            "64" => "sha512",
            _ => continue,
        };
        let (k, m) = (rec.h("Key"), rec.h("Msg"));
        let got = run.ask(Vector, &["hmac", op, &k, &m]);
        let tag = rec.h("Mac");
        // The whole tag, of which a vector may give a prefix.
        if got.len() != 2 * hash_len(op) || !got.starts_with(&tag) {
            run.fail(format!(
                "{rel} {}: hmac {op} {k} {m}\n  spec: {got}\n  want: {tag}...",
                rec.s("Count")
            ));
        }
    }
    for op in HASHES {
        let file = format!("hmac_{op}_test");
        for (g, t) in wycheproof(run, &file) {
            let size = jn(&g, "tagSize") as usize / 8;
            let (k, m) = (jh(&t, "key"), jh(&t, "msg"));
            let got = run.ask(Vector, &["hmac", op, &k, &m]);
            let tag = jh(&t, "tag");
            let matches =
                got.len() == 2 * hash_len(op) && got[..2 * size] == tag && tag.len() == 2 * size;
            if matches != valid(&t) {
                run.fail(format!(
                    "{}: hmac {op} {k} {m}\n  spec: {got}\n  want: {tag} {}",
                    label(&file, &t),
                    js(&t, "result")
                ));
            }
        }
    }
    let rel = "aws-lc/crypto/hmac_extra/hmac_tests.txt";
    for rec in records(run, rel) {
        let Some(op) = hash_name(rec.s("HMAC")) else {
            continue;
        };
        run.check(
            Vector,
            rel,
            &["hmac", op, &rec.h("Key"), &rec.h("Input")],
            &rec.h("Output"),
        );
    }
    macs_random(run);

    // Poly1305, alone only in vectors: rind runs it inside ChaCha20-Poly1305.
    let rel = "aws-lc/crypto/poly1305/poly1305_tests.txt";
    for rec in records(run, rel) {
        let (k, m, mac) = (rec.h("Key"), rec.h("Input"), rec.h("MAC"));
        run.check(Vector, rel, &["poly1305", &k, &m], &mac);
        run.check(Vector, rel, &["poly1305-s2n", &k, &m], &mac);
    }
}

fn macs_random(run: &mut Run) {
    for op in HASHES {
        for _ in 0..run.random {
            let k = run.rng.message(200);
            let m = run.rng.message(1000);
            let want = hex(rind::hmac::sign(&rind::hmac::Key::new(hmac_alg(op), &k), &m).as_ref());
            run.check(Rind, "random", &["hmac", op, &hex(&k), &hex(&m)], &want);
        }
    }
}

// ## KDFs

fn kdfs(run: &mut Run) {
    for op in HASHES {
        let file = format!("hkdf_{op}_test");
        for (_, t) in wycheproof(run, &file) {
            // An invalid case asks for more than 255 blocks, which the spec
            // does not bound and the server refuses.
            let size = jn(&t, "size").to_string();
            run.check(
                Vector,
                &label(&file, &t),
                &[
                    "hkdf",
                    op,
                    &jh(&t, "ikm"),
                    &jh(&t, "salt"),
                    &jh(&t, "info"),
                    &size,
                ],
                &if valid(&t) {
                    jh(&t, "okm")
                } else {
                    "none".to_owned()
                },
            );
        }
        hkdf_random(run, op);
    }
}

fn hkdf_random(run: &mut Run, op: &str) {
    let alg = match op {
        "sha1" => &rind::hkdf::legacy::HKDF_SHA1,
        "sha256" => &rind::hkdf::HKDF_SHA256,
        "sha384" => &rind::hkdf::HKDF_SHA384,
        _ => &rind::hkdf::HKDF_SHA512,
    };
    for _ in 0..run.random {
        let ikm = run.rng.message(100);
        let salt = run.rng.message(100);
        let info = run.rng.message(100);
        let mut okm = vec![0; 1 + run.rng.below(300)];
        rind::hkdf::Salt::new(alg, &salt)
            .extract(&ikm)
            .fill(&[&info], &mut okm)
            .unwrap();
        let len = okm.len().to_string();
        run.check(
            Rind,
            "random",
            &["hkdf", op, &hex(&ikm), &hex(&salt), &hex(&info), &len],
            &hex(&okm),
        );
    }
}

/// PBKDF2 with one hash, which takes a section of its own: its vectors
/// iterate HMAC 4096 times, mostly, which the spec takes some seconds over.
fn pbkdf2(run: &mut Run, op: &str) {
    // Without `full`, each file runs four of them, and with it every vector but
    // RFC 6070's 2^24 iterations, which would take hours.
    let file = format!("pbkdf2_hmac{op}_test");
    let cases: Vec<_> = wycheproof(run, &file)
        .into_iter()
        .filter(|(_, t)| valid(t) && jn(t, "iterationCount") <= 100_000)
        .collect();
    for (_, t) in run.sample_n(cases, 4) {
        let c = jn(&t, "iterationCount");
        run.check(
            Vector,
            &label(&file, &t),
            &[
                "pbkdf2",
                op,
                &jh(&t, "password"),
                &jh(&t, "salt"),
                &c.to_string(),
                &jn(&t, "dkLen").to_string(),
            ],
            &jh(&t, "dk"),
        );
    }
    pbkdf2_random(run, op);
}

fn pbkdf2_random(run: &mut Run, op: &str) {
    let alg = match op {
        "sha1" => &rind::pbkdf2::legacy::PBKDF2_HMAC_SHA1,
        "sha256" => &rind::pbkdf2::PBKDF2_HMAC_SHA256,
        "sha384" => &rind::pbkdf2::PBKDF2_HMAC_SHA384,
        _ => &rind::pbkdf2::PBKDF2_HMAC_SHA512,
    };
    for _ in 0..run.random {
        let pw = run.rng.message(100);
        let salt = run.rng.message(100);
        let c = 1 + run.rng.below(20) as u32;
        let mut dk = vec![0; 1 + run.rng.below(150)];
        rind::pbkdf2::Secret::new(alg, &pw)
            .derive(NonZeroU32::new(c).unwrap(), &salt, &mut dk)
            .unwrap();
        let len = dk.len().to_string();
        run.check(
            Rind,
            "random",
            &["pbkdf2", op, &hex(&pw), &hex(&salt), &c.to_string(), &len],
            &hex(&dk),
        );
    }
}

// ## ChaCha20, Poly1305, and their AEADs

/// Checks an AEAD's seal and open on a vector: a valid case seals to its
/// ciphertext and tag and opens to its message, and an invalid one fails to
/// open.
#[allow(clippy::too_many_arguments)]
fn aead_vector(
    run: &mut Run,
    label: &str,
    op: &str,
    k: &str,
    n: &str,
    a: &str,
    m: &str,
    c: &str,
    t: &str,
    ok: bool,
) {
    let seal = format!("{op}-seal");
    let open = format!("{op}-open");
    if ok {
        run.check(Vector, label, &[&seal, k, n, a, m], &format!("{c} {t}"));
        run.check(Vector, label, &[&open, k, n, a, c, t], &format!("{m} 1"));
    } else {
        let got = run.ask(Vector, &[&open, k, n, a, c, t]);
        if !refused(&got) {
            run.fail(format!(
                "{label}: {open} {k} {n} {a} {c} {t}\n  spec: {got}\n  want: refused"
            ));
        }
    }
}

/// Checks an AEAD on rind's sealing: the spec seals the same, opens it, and
/// refuses it with a flipped bit.
#[allow(clippy::too_many_arguments)]
fn aead_random(
    run: &mut Run,
    op: &str,
    k: &[u8],
    n: &[u8],
    a: &[u8],
    m: &[u8],
    c: &[u8],
    t: &[u8],
) {
    let (k, n, a, m, c, t) = (hex(k), hex(n), hex(a), hex(m), hex(c), hex(t));
    run.check(
        Rind,
        "random",
        &[&format!("{op}-seal"), &k, &n, &a, &m],
        &format!("{c} {t}"),
    );
    run.check(
        Rind,
        "random",
        &[&format!("{op}-open"), &k, &n, &a, &c, &t],
        &format!("{m} 1"),
    );
    let mut bad = unhex(&t);
    bad[0] ^= 1;
    let got = run.ask(Rind, &[&format!("{op}-open"), &k, &n, &a, &c, &hex(&bad)]);
    if !refused(&got) {
        run.fail(format!(
            "random: {op}-open {k} {n} {a} {c} {}\n  spec: {got}\n  want: refused",
            hex(&bad)
        ));
    }
}

fn chacha(run: &mut Run) {
    // ChaCha20 alone: Wycheproof's IETF counter boundaries and RFC 8439's.
    // An invalid case runs past the counter's end, outside the theorems'
    // domain, where the server answers `none`.
    let file = "chacha20_counter_test";
    for (g, t) in wycheproof(run, file) {
        if js(&g, "algorithm") != "ChaCha20-IETF" {
            continue;
        }
        let ctr =
            u32::from_le_bytes(unhex(js(&t, "initialCounter")).try_into().unwrap()).to_string();
        let words = [jh(&t, "key"), ctr, jh(&t, "iv"), jh(&t, "msg")];
        for op in ["chacha20", "chacha20-s2n"] {
            run.check(
                Vector,
                &label(file, &t),
                &[op, &words[0], &words[1], &words[2], &words[3]],
                &if valid(&t) {
                    jh(&t, "ct")
                } else {
                    "none".to_owned()
                },
            );
        }
    }
    // RFC 8439 section 2.4.2.
    run.source("RFC 8439 2.4.2");
    let k = "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f";
    let n = "000000000000004a00000000";
    let m = hex(b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.");
    let c = "6e2e359a2568f98041ba0728dd0d6981e97e7aec1d4360c20a27afccfd9fae0bf91b65c5524733ab8f593dabcd62b3571639d624e65152ab8f530c359f0861d807ca0dbf500d6a6156a38e088a22b65e52bc514d16ccf806818ce91ab77937365af90bbf74a35be6b40b8eedf2785e42874d";
    for op in ["chacha20", "chacha20-s2n"] {
        run.check(Vector, "RFC 8439 2.4.2", &[op, k, "1", n, &m], c);
    }
    // draft-irtf-cfrg-xchacha-03 section 2.2.1.
    run.source("draft-irtf-cfrg-xchacha 2.2.1");
    run.check(
        Vector,
        "draft-irtf-cfrg-xchacha 2.2.1",
        &["hchacha20", k, "000000090000004a0000000031415927"],
        "82413b4227b27bfed30e42508a877d73a0f9e4d58a74a853c12ec41326d3ecdc",
    );

    for (file, op, nonce) in [
        ("chacha20_poly1305_test", "chacha20poly1305", 12),
        ("chacha20_poly1305_test", "chacha20poly1305-s2n", 12),
        ("xchacha20_poly1305_test", "xchacha20poly1305", 24),
    ] {
        for (_, t) in wycheproof(run, file) {
            // The specs take only the nonce length the AEAD fixes.
            if unhex(js(&t, "iv")).len() != nonce || unhex(js(&t, "tag")).len() != 16 {
                continue;
            }
            let ok = valid(&t);
            aead_vector(
                run,
                &label(file, &t),
                op,
                &jh(&t, "key"),
                &jh(&t, "iv"),
                &jh(&t, "aad"),
                &jh(&t, "msg"),
                &jh(&t, "ct"),
                &jh(&t, "tag"),
                ok,
            );
        }
    }
    for (rel, ops, nonce) in [
        (
            "aws-lc/crypto/cipher_extra/test/chacha20_poly1305_tests.txt",
            &["chacha20poly1305", "chacha20poly1305-s2n"][..],
            12,
        ),
        (
            "aws-lc/crypto/cipher_extra/test/xchacha20_poly1305_tests.txt",
            &["xchacha20poly1305"][..],
            24,
        ),
    ] {
        for rec in records(run, rel) {
            if rec.bytes("NONCE").len() != nonce || rec.bytes("TAG").len() != 16 {
                continue;
            }
            let ok = rec.get("NO_SEAL").is_none() && rec.get("FAILS").is_none();
            for op in ops {
                aead_vector(
                    run,
                    rel,
                    op,
                    &rec.h("KEY"),
                    &rec.h("NONCE"),
                    &rec.h("AD"),
                    &rec.h("IN"),
                    &rec.h("CT"),
                    &rec.h("TAG"),
                    ok,
                );
            }
        }
    }

    chacha_random(run);

    // QUIC header protection: RFC 9001 A.5, and rind.
    run.source("RFC 9001 A.5");
    run.check(
        Vector,
        "RFC 9001 A.5",
        &[
            "hp-chacha20",
            "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4",
            "5e5cd55c41f69080575d7999c25a5bfb",
        ],
        "aefefe7d03",
    );
    hp_chacha_random(run);
}

fn chacha_random(run: &mut Run) {
    for _ in 0..run.random {
        let k: [u8; 32] = run.rng.bytes(32).try_into().unwrap();
        let n: [u8; 12] = run.rng.bytes(12).try_into().unwrap();
        // Drawn again past the counter's end, which rind refuses and the
        // server answers `none`: RFC 8439's 32-bit counter covers the blocks
        // from `ctr` to 2^32 - 1.
        let (ctr, mut c) = loop {
            let ctr = run.rng.u64() as u32;
            let c = run.rng.message(1000);
            if u64::from(ctr) + c.len().div_ceil(64) as u64 <= 1 << 32 {
                break (ctr, c);
            }
        };
        let m = hex(&c);
        if let Err(e) = rind::cipher::ChaCha20::new(&k).apply_keystream(&n, ctr, &mut c) {
            run.fail(format!(
                "random: rind's chacha20 refuses counter {ctr} for {m}: {e:?}"
            ));
            continue;
        }
        for op in ["chacha20", "chacha20-s2n"] {
            run.check(
                Rind,
                "random",
                &[op, &hex(&k), &ctr.to_string(), &hex(&n), &m],
                &hex(&c),
            );
        }
    }
    for op in ["chacha20poly1305", "chacha20poly1305-s2n"] {
        for _ in 0..run.random {
            let k = run.rng.bytes(32);
            let n: [u8; 12] = run.rng.bytes(12).try_into().unwrap();
            let a = run.rng.message(100);
            let m = run.rng.message(1000);
            let mut c = m.clone();
            let key = rind::aead::Key::new(&rind::aead::CHACHA20_POLY1305, &k).unwrap();
            let t = key
                .seal_in_place_separate_tag(rind::aead::Nonce::assume_unique_for_key(n), &a, &mut c)
                .unwrap();
            aead_random(run, op, &k, &n, &a, &m, &c, t.as_ref());
        }
    }
    for _ in 0..run.random {
        let k: [u8; 32] = run.rng.bytes(32).try_into().unwrap();
        let a = run.rng.message(100);
        let m = run.rng.message(1000);
        let (n, mut c) = xchacha_seal(run, &k, &a, &m);
        let t = c.split_off(c.len() - 16);
        aead_random(run, "xchacha20poly1305", &k, &n, &a, &m, &c, &t);
    }
}

/// An XChaCha20-Poly1305 seal of `msg`: its nonce, and its ciphertext with
/// the tag appended. rind picks the nonce from the system source, so the
/// fuzzer, whose inputs must reproduce from their bytes, takes it from its
/// input, has the spec seal, and checks rind opens the result to `msg`,
/// which only rind's own seal under that nonce does.
fn xchacha_seal(run: &mut Run, k: &[u8; 32], aad: &[u8], msg: &[u8]) -> ([u8; 24], Vec<u8>) {
    use rind::aead::{RandomNonce, RandomizedNonceKey};
    let key = RandomizedNonceKey::new(k);
    if !run.fuzzing() {
        let mut c = msg.to_vec();
        let n = key.seal_in_place_append_tag(aad, &mut c).unwrap();
        return (n.as_ref().try_into().unwrap(), c);
    }
    let n: [u8; 24] = run.rng.bytes(24).try_into().unwrap();
    let field = |w: &str| if w == "-" { Vec::new() } else { unhex(w) };
    let words = [
        "xchacha20poly1305-seal",
        &hex(k),
        &hex(&n),
        &hex(aad),
        &hex(msg),
    ];
    let got = run.ask(Rind, &words);
    let c = got
        .split_once(' ')
        .map(|(c, t)| [field(c), field(t)].concat())
        .unwrap_or_default();
    let mut opened = c.clone();
    let ok = key
        .open_in_place(RandomNonce::from(n), aad, &mut opened)
        .is_ok_and(|m| *m == *msg);
    if !ok || c.len() < 16 {
        run.fail(format!(
            "random: {}
  spec: {got}
  rind does not open it",
            trim(&words)
        ));
    }
    (n, c)
}

fn hp_chacha_random(run: &mut Run) {
    for _ in 0..run.random {
        let k = run.rng.bytes(32);
        let s: [u8; 16] = run.rng.bytes(16).try_into().unwrap();
        let mask = rind::aead::quic::HeaderProtectionKey::new(&rind::aead::quic::CHACHA20, &k)
            .unwrap()
            .mask(&s);
        run.check(
            Rind,
            "random",
            &["hp-chacha20", &hex(&k), &hex(&s)],
            &hex(&mask),
        );
    }
}

// ## AES

fn cipher_alg(len: usize) -> &'static rind::cipher::Algorithm {
    match len {
        16 => &rind::cipher::AES_128,
        24 => &rind::cipher::AES_192,
        _ => &rind::cipher::AES_256,
    }
}

fn aes(run: &mut Run) {
    for kind in ["GFSbox", "KeySbox", "VarKey", "VarTxt"] {
        for bits in [128, 192, 256] {
            let rel = format!("cavp/aes/ECB{kind}{bits}.rsp");
            for rec in records(run, &rel) {
                let (k, p, c) = (rec.h("KEY"), rec.h("PLAINTEXT"), rec.h("CIPHERTEXT"));
                run.check(Vector, &rel, &["aes-encrypt", &k, &p], &c);
                run.check(Vector, &rel, &["aes-decrypt", &k, &c], &p);
            }
        }
    }
    let rel = "aws-lc/crypto/fipsmodule/aes/aes_tests.txt";
    for rec in records(run, rel) {
        if rec.get("Mode") != Some("Raw") {
            continue;
        }
        let (k, p, c) = (rec.h("Key"), rec.h("Plaintext"), rec.h("Ciphertext"));
        run.check(Vector, rel, &["aes-encrypt", &k, &p], &c);
        run.check(Vector, rel, &["aes-decrypt", &k, &c], &p);
    }
    aes_random(run);

    // QUIC header protection: RFC 9001 A.2, and rind.
    run.source("RFC 9001 A.2");
    run.check(
        Vector,
        "RFC 9001 A.2",
        &[
            "hp-aes",
            "9f50449e04a0e810283a1e9933adedd2",
            "d1b1c98dd7689fb8ec11d242b123dc9b",
        ],
        "437b9aec36",
    );
    hp_aes_random(run);
}

fn aes_random(run: &mut Run) {
    for _ in 0..run.random {
        let k = run.rng.aes_key();
        let p: [u8; 16] = run.rng.bytes(16).try_into().unwrap();
        let mut c = p;
        rind::cipher::Aes::new(cipher_alg(k.len()), &k)
            .unwrap()
            .encrypt_block(&mut c);
        run.check(
            Rind,
            "random",
            &["aes-encrypt", &hex(&k), &hex(&p)],
            &hex(&c),
        );
        // Decrypting one block of CBC from a zero IV is the inverse cipher.
        let mut d = c;
        rind::cipher::AesCbcDecryptingKey::new(cipher_alg(k.len()), &k)
            .unwrap()
            .decrypt_blocks(&[0; 16], &mut d)
            .unwrap();
        run.check(
            Rind,
            "random",
            &["aes-decrypt", &hex(&k), &hex(&c)],
            &hex(&d),
        );
    }
}

fn hp_aes_random(run: &mut Run) {
    for _ in 0..run.random {
        let (alg, len) = if run.rng.below(2) == 0 {
            (&rind::aead::quic::AES_128, 16)
        } else {
            (&rind::aead::quic::AES_256, 32)
        };
        let k = run.rng.bytes(len);
        let s: [u8; 16] = run.rng.bytes(16).try_into().unwrap();
        let mask = rind::aead::quic::HeaderProtectionKey::new(alg, &k)
            .unwrap()
            .mask(&s);
        run.check(Rind, "random", &["hp-aes", &hex(&k), &hex(&s)], &hex(&mask));
    }
}

fn gcm(run: &mut Run) {
    for bits in [128, 192, 256] {
        // Every IV length CAVP has, and the tag's prefix for truncated tags.
        let rel = format!("cavp/gcm/gcmEncryptExtIV{bits}.rsp");
        for rec in records(run, &rel) {
            if rec.sect("IVlen").parse::<usize>().unwrap() % 8 != 0
                || rec.sect("PTlen").parse::<usize>().unwrap() % 8 != 0
                || rec.sect("AADlen").parse::<usize>().unwrap() % 8 != 0
            {
                continue;
            }
            let (k, iv, a, p) = (rec.h("Key"), rec.h("IV"), rec.h("AAD"), rec.h("PT"));
            let got = run.ask(Vector, &["aes-gcm-seal", &k, &iv, &a, &p]);
            let (c, t) = (rec.h("CT"), rec.h("Tag"));
            let ok = got.split_once(' ').is_some_and(|(gc, gt)| {
                gc == c
                    && gt.len() == 32
                    && gt.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
                    && gt.starts_with(&t)
            });
            if !ok {
                run.fail(format!(
                    "{rel} {}: aes-gcm-seal {k} {iv} {a} {p}\n  spec: {got}\n  want: {c} {t}...",
                    rec.s("Count")
                ));
            }
        }
        // Full tags only: the spec checks all 16 bytes.
        let rel = format!("cavp/gcm/gcmDecrypt{bits}.rsp");
        for rec in records(run, &rel) {
            if rec.sect("Taglen") != "128"
                || rec.sect("IVlen").parse::<usize>().unwrap() % 8 != 0
                || rec.sect("PTlen").parse::<usize>().unwrap() % 8 != 0
                || rec.sect("AADlen").parse::<usize>().unwrap() % 8 != 0
            {
                continue;
            }
            let words = [
                rec.h("Key"),
                rec.h("IV"),
                rec.h("AAD"),
                rec.h("CT"),
                rec.h("Tag"),
            ];
            let mut request = vec!["aes-gcm-open"];
            request.extend(words.iter().map(String::as_str));
            match rec.get("PT") {
                Some(_) => run.check(Vector, &rel, &request, &format!("{} 1", rec.h("PT"))),
                None => {
                    let got = run.ask(Vector, &request);
                    if !refused(&got) {
                        run.fail(format!(
                            "{rel} {}: {}\n  spec: {got}\n  want: FAIL",
                            rec.s("Count"),
                            trim(&request)
                        ));
                    }
                }
            }
        }
    }
    let file = "aes_gcm_test";
    for (g, t) in wycheproof(run, file) {
        if jn(&g, "tagSize") != 128 || unhex(js(&t, "iv")).is_empty() {
            continue;
        }
        let ok = valid(&t);
        aead_vector(
            run,
            &label(file, &t),
            "aes-gcm",
            &jh(&t, "key"),
            &jh(&t, "iv"),
            &jh(&t, "aad"),
            &jh(&t, "msg"),
            &jh(&t, "ct"),
            &jh(&t, "tag"),
            ok,
        );
    }
    for bits in [128, 192, 256] {
        let rel = format!("aws-lc/crypto/cipher_extra/test/aes_{bits}_gcm_tests.txt");
        for rec in records(run, &rel) {
            if rec.bytes("TAG").len() != 16 || rec.bytes("NONCE").is_empty() {
                continue;
            }
            let ok = rec.get("NO_SEAL").is_none() && rec.get("FAILS").is_none();
            aead_vector(
                run,
                &rel,
                "aes-gcm",
                &rec.h("KEY"),
                &rec.h("NONCE"),
                &rec.h("AD"),
                &rec.h("IN"),
                &rec.h("CT"),
                &rec.h("TAG"),
                ok,
            );
        }
    }

    gcm_random(run);
}

fn gcm_stream(run: &mut Run) {
    for (first, second) in [
        (0, 0),
        (1, 0),
        (1, 14),
        (15, 1),
        (16, 1),
        (17, 31),
        (63, 1),
        (64, 1),
        (127, 1),
        (128, 1),
        (0, 192 * 16 + 17),
    ] {
        gcm_stream_case(
            run,
            Vector,
            StreamInput {
                key: &[0; 16],
                iv: [0; 12],
                aad: &[1; 17],
                a: &vec![2; first],
                b: &vec![3; second],
            },
        );
    }
    for _ in 0..run.random {
        gcm_stream_random(run);
    }
}

fn gcm_stream_random(run: &mut Run) {
    let key = run.rng.aes_key();
    let iv = run.rng.bytes(12).try_into().unwrap();
    let aad = run.rng.message(100);
    let a = run.rng.message(256);
    let b = run.rng.message(256);
    gcm_stream_case(
        run,
        Rind,
        StreamInput {
            key: &key,
            iv,
            aad: &aad,
            a: &a,
            b: &b,
        },
    );
}

struct StreamInput<'a> {
    key: &'a [u8],
    iv: [u8; 12],
    aad: &'a [u8],
    a: &'a [u8],
    b: &'a [u8],
}

fn gcm_stream_case(
    run: &mut Run,
    from: crate::From,
    StreamInput { key, iv, aad, a, b }: StreamInput<'_>,
) {
    use rind::aead;
    let algorithm = match key.len() {
        16 => &aead::AES_128_GCM,
        24 => &aead::AES_192_GCM,
        32 => &aead::AES_256_GCM,
        _ => unreachable!(),
    };
    let expanded = aead::Key::new(algorithm, key).unwrap();
    let mut sealer =
        aead::Sealer::new(&expanded, aead::Nonce::assume_unique_for_key(iv), aad).unwrap();
    let mut ciphertext = [a, b].concat();
    let (first, second) = ciphertext.split_at_mut(a.len());
    sealer.update(first).unwrap();
    sealer.update(second).unwrap();
    let tag = hex(sealer.finish().as_ref());
    let c = hex(&ciphertext);
    let m = hex(&[a, b].concat());
    // The AES-NI and composed paths each seal and open what Rust's sealer
    // made of the two pieces.
    let pair = format!("{c} {tag} {m} {tag}");
    run.check(
        from,
        "gcm-kernels",
        &["gcm-kernels", &hex(key), &hex(&iv), &hex(aad), &m, &c],
        &format!("{pair} {pair}"),
    );
}

fn gcm_random(run: &mut Run) {
    for _ in 0..run.random {
        let k = run.rng.aes_key();
        // A 12-byte IV half the time, which takes the AEAD's fast path.
        let iv = if run.rng.below(2) == 0 {
            run.rng.bytes(12)
        } else {
            {
                let n = 1 + run.rng.below(64);
                run.rng.bytes(n)
            }
        };
        let a = run.rng.message(100);
        let m = run.rng.message(1000);
        let mut c = m.clone();
        let key =
            rind::aead::gcm::Key::new(cipher_alg(k.len()), &k, rind::aead::gcm::TagLength::Full)
                .unwrap();
        let t = key
            .seal_in_place_separate_tag(
                rind::aead::gcm::Iv::assume_unique_for_key(&iv).unwrap(),
                &a,
                &mut c,
            )
            .unwrap();
        aead_random(run, "aes-gcm", &k, &iv, &a, &m, &c, t.as_ref());
    }
}

fn aes_modes(run: &mut Run) {
    // CTR: aws-lc's, with a 128-bit counter, and rind's at every width.
    let rel = "aws-lc/crypto/cipher_extra/test/cipher_tests.txt";
    for rec in records(run, rel) {
        let cipher = rec.get("Cipher").unwrap_or("");
        if cipher.ends_with("-CTR") {
            run.check(
                Vector,
                rel,
                &[
                    "aes-ctr",
                    &rec.h("Key"),
                    "128",
                    &rec.h("IV"),
                    &rec.h("Plaintext"),
                ],
                &rec.h("Ciphertext"),
            );
        }
        if cipher.starts_with("AES-") && cipher.ends_with("-CBC") && rec.get("Operation").is_none()
        {
            // aws-lc's CBC vectors are unpadded whole blocks: the padded
            // encryption's prefix.
            let got = run.ask(
                Vector,
                &[
                    "aes-cbc-encrypt",
                    &rec.h("Key"),
                    &rec.h("IV"),
                    &rec.h("Plaintext"),
                ],
            );
            let want = rec.bytes("Ciphertext");
            let c = unhex(&got);
            if !c.starts_with(&want) || c.len() != want.len() + 16 {
                run.fail(format!(
                    "{rel}: aes-cbc-encrypt {} {} {}\n  spec: {got}\n  want: {}...",
                    rec.h("Key"),
                    rec.h("IV"),
                    rec.h("Plaintext"),
                    hex(&want)
                ));
            }
        }
    }
    ctr_random(run);

    // CBC with PKCS#7 padding.
    let file = "aes_cbc_pkcs5_test";
    for (_, t) in wycheproof(run, file) {
        let (k, iv, m, c) = (jh(&t, "key"), jh(&t, "iv"), jh(&t, "msg"), jh(&t, "ct"));
        let ct = unhex(js(&t, "ct"));
        if unhex(js(&t, "iv")).len() != 16 || !ct.len().is_multiple_of(16) {
            continue;
        }
        if valid(&t) {
            run.check(
                Vector,
                &label(file, &t),
                &["aes-cbc-encrypt", &k, &iv, &m],
                &c,
            );
            run.check(
                Vector,
                &label(file, &t),
                &["aes-cbc-decrypt", &k, &iv, &c],
                &m,
            );
        } else {
            run.check(
                Vector,
                &label(file, &t),
                &["aes-cbc-decrypt", &k, &iv, &c],
                "none",
            );
        }
    }
    cbc_random(run);

    // Key wrap, with and without padding.
    for (file, op, mode) in [
        ("aes_wrap_test", "aes-kw", rind::key_wrap::Mode::Kw),
        ("aes_kwp_test", "aes-kwp", rind::key_wrap::Mode::Kwp),
    ] {
        let (wrap, unwrap) = (format!("{op}-wrap"), format!("{op}-unwrap"));
        // The lengths each spec takes, as `AesKek`'s theorems in
        // `Rind.X86_64.AesKw` refuse the others before it runs, and the
        // server answers `none` outside: KW wraps whole semiblocks, two or
        // more, and unwraps three or more; KWP wraps any length from a byte
        // and unwraps two semiblocks or more.
        let wraps = match mode {
            rind::key_wrap::Mode::Kw => 16,
            _ => 1,
        };
        for (_, t) in wycheproof(run, file) {
            let (k, m, c) = (jh(&t, "key"), jh(&t, "msg"), jh(&t, "ct"));
            let ml = unhex(js(&t, "msg")).len();
            let wrappable =
                ml >= wraps && (mode == rind::key_wrap::Mode::Kwp || ml.is_multiple_of(8));
            if !wrappable {
                run.check(Vector, &label(file, &t), &[&wrap, &k, &m], "none");
            } else if valid(&t) {
                run.check(Vector, &label(file, &t), &[&wrap, &k, &m], &c);
            }
            let want = if valid(&t) { m } else { "none".to_owned() };
            run.check(Vector, &label(file, &t), &[&unwrap, &k, &c], &want);
        }
        wrap_random(run, &wrap, &unwrap, mode);
    }
}

fn ctr_random(run: &mut Run) {
    for _ in 0..run.random {
        // Drawn again past the counter's 2^bits blocks, which rind refuses
        // and the server answers `none`.
        let (bits, mut c) = loop {
            let bits = [32u8, 64, 128, 1 + run.rng.below(128) as u8][run.rng.below(4)];
            let c = run.rng.message(1000);
            if bits >= 64 || c.len().div_ceil(16) as u64 <= 1 << bits {
                break (bits, c);
            }
        };
        let k = run.rng.aes_key();
        let t0: [u8; 16] = run.rng.bytes(16).try_into().unwrap();
        let m = hex(&c);
        let ctr = rind::cipher::AesCtr::new(cipher_alg(k.len()), &k, bits).unwrap();
        if let Err(e) = ctr.apply_keystream(&t0, &mut c) {
            run.fail(format!(
                "random: rind's aes-ctr refuses {bits} bits for {m}: {e:?}"
            ));
            continue;
        }
        run.check(
            Rind,
            "random",
            &["aes-ctr", &hex(&k), &bits.to_string(), &hex(&t0), &m],
            &hex(&c),
        );
    }
    // Counter widths outside 1 to 128, which both refuse.
    for bits in [0u8, 129] {
        let k = run.rng.aes_key();
        let t0 = hex(&run.rng.bytes(16));
        if rind::cipher::AesCtr::new(cipher_alg(k.len()), &k, bits).is_ok() {
            run.fail(format!("random: rind's aes-ctr takes {bits} bits"));
        }
        run.check(
            Rind,
            "edge",
            &["aes-ctr", &hex(&k), &bits.to_string(), &t0, "-"],
            "none",
        );
    }
    // The counter's capacity at its edge: a 1-bit counter covers two
    // blocks, 32 bytes, and refuses 33.
    for len in [32, 33] {
        let k = run.rng.aes_key();
        let t0: [u8; 16] = run.rng.bytes(16).try_into().unwrap();
        let mut c = run.rng.bytes(len);
        let m = hex(&c);
        let want = match rind::cipher::AesCtr::new(cipher_alg(k.len()), &k, 1)
            .unwrap()
            .apply_keystream(&t0, &mut c)
        {
            Ok(()) => hex(&c),
            Err(_) => "none".to_owned(),
        };
        if (want == "none") != (len == 33) {
            run.fail(format!(
                "random: rind's 1-bit aes-ctr on {len} bytes gives {want}"
            ));
        }
        run.check(
            Rind,
            "edge",
            &["aes-ctr", &hex(&k), "1", &hex(&t0), &m],
            &want,
        );
    }
}

fn mcu(run: &mut Run) {
    let ramp = std::array::from_fn(|i| i as u8);
    for len in [0, 1, 3, 4, 5, 63, 64, 255, 256] {
        mcu_case(run, Vector, &ramp, len);
    }
    for _ in 0..run.random {
        mcu_random(run);
    }
}

fn mcu_random(run: &mut Run) {
    let data = run.rng.bytes(256).try_into().unwrap();
    let len = run.rng.below(257);
    mcu_case(run, Rind, &data, len);
}

fn mcu_case(run: &mut Run, from: crate::From, data: &[u8; 256], len: usize) {
    let words: Vec<_> = data[..len]
        .as_chunks::<4>()
        .0
        .iter()
        .flat_map(|&w| u32::from_le_bytes(w).to_be_bytes())
        .collect();
    run.check(
        from,
        "poly-words",
        &["poly-words", &hex(&data[..len])],
        &hex(&words),
    );
}

fn nohw_cbc(run: &mut Run) {
    for blocks in [0, 1, 7, 8, 9, 15, 16, 17] {
        let message: Vec<u8> = (0..16 * blocks).map(|i| i as u8).collect();
        nohw_cbc_case(run, Vector, &[0; 16], [1; 16], &message);
    }
    for _ in 0..run.random {
        nohw_cbc_random(run);
    }
}

fn nohw_cbc_random(run: &mut Run) {
    let key = run.rng.aes_key();
    let iv = run.rng.bytes(16).try_into().unwrap();
    let message = run.rng.message(512);
    nohw_cbc_case(run, Rind, &key, iv, &message[..message.len() / 16 * 16]);
}

fn nohw_cbc_case(run: &mut Run, from: crate::From, key: &[u8], iv: [u8; 16], message: &[u8]) {
    let mut ciphertext = message.to_vec();
    rind::cipher::AesCbcEncryptingKey::new(cipher_alg(key.len()), key)
        .unwrap()
        .encrypt(
            rind::cipher::CbcIv::assume_unpredictable(iv),
            &mut ciphertext,
        )
        .unwrap();
    // The modeled loops take whole blocks before padding. Give decryption
    // Rust's ciphertext so matching errors in the two loops cannot cancel.
    let c = hex(&ciphertext[..message.len()]);
    let m = hex(message);
    run.check(
        from,
        "nohw-cbc",
        &["nohw-cbc", &hex(key), &hex(&iv), &m, &c],
        &format!("{c} {m}"),
    );
}

fn cbc_random(run: &mut Run) {
    for _ in 0..run.random {
        let k = run.rng.aes_key();
        let iv: [u8; 16] = run.rng.bytes(16).try_into().unwrap();
        let m = run.rng.message(1000);
        let mut c = m.clone();
        rind::cipher::AesCbcEncryptingKey::new(cipher_alg(k.len()), &k)
            .unwrap()
            .encrypt(rind::cipher::CbcIv::assume_unpredictable(iv), &mut c)
            .unwrap();
        run.check(
            Rind,
            "random",
            &["aes-cbc-encrypt", &hex(&k), &hex(&iv), &hex(&m)],
            &hex(&c),
        );
        // A changed last block, which rind's unpadding mostly refuses, and a
        // byte added, which leaves a partial block both refuse.
        let mut bad = c.clone();
        let at = bad.len() - 1 - run.rng.below(16);
        bad[at] ^= 1 + run.rng.below(255) as u8;
        let mut long = c.clone();
        long.push(run.rng.u64() as u8);
        for (i, c) in [c, bad, long].into_iter().enumerate() {
            let mut d = c.clone();
            let want = match rind::cipher::AesCbcDecryptingKey::new(cipher_alg(k.len()), &k)
                .unwrap()
                .decrypt(&iv, &mut d)
            {
                Ok(m) => hex(m),
                Err(_) => "none".to_owned(),
            };
            // The untouched ciphertext decrypts to the message, so both
            // refusing it fails.
            if i == 0 && want != hex(&m) {
                run.fail(format!(
                    "random: rind's aes-cbc decrypts its own ciphertext to {want}"
                ));
            }
            run.check(
                Rind,
                "random",
                &["aes-cbc-decrypt", &hex(&k), &hex(&iv), &hex(&c)],
                &want,
            );
        }
    }
}

fn wrap_random(run: &mut Run, wrap: &str, unwrap: &str, mode: rind::key_wrap::Mode) {
    for _ in 0..run.random {
        let k = run.rng.aes_key();
        let m = match mode {
            rind::key_wrap::Mode::Kw => {
                let n = 8 * (2 + run.rng.below(30));
                run.rng.bytes(n)
            }
            _ => {
                let n = 1 + run.rng.below(240);
                run.rng.bytes(n)
            }
        };
        let kek = rind::key_wrap::AesKek::new(cipher_alg(k.len()), &k).unwrap();
        let mut c = vec![0; m.len().div_ceil(8) * 8 + 8];
        kek.wrap_key(mode, &m, &mut c).unwrap();
        run.check(Rind, "random", &[wrap, &hex(&k), &hex(&m)], &hex(&c));
        let mut bad = c.clone();
        let at = run.rng.below(bad.len());
        bad[at] ^= 1;
        // A partial semiblock, and one semiblock too few.
        let mut long = c.clone();
        long.push(run.rng.u64() as u8);
        let short = c[..c.len().min(match mode {
            rind::key_wrap::Mode::Kw => 16,
            _ => 8,
        })]
            .to_vec();
        for (i, c) in [c, bad, long, short].into_iter().enumerate() {
            let mut out = vec![0; c.len().saturating_sub(8)];
            let want = match kek.unwrap_key(mode, &c, &mut out) {
                Ok(m) => hex(m),
                Err(_) => "none".to_owned(),
            };
            // The untouched ciphertext unwraps to the key, so both
            // refusing it fails.
            if i == 0 && want != hex(&m) {
                run.fail(format!(
                    "random: rind's {unwrap} unwraps its own wrap to {want}"
                ));
            }
            run.check(Rind, "random", &[unwrap, &hex(&k), &hex(&c)], &want);
        }
    }
}

// ## The NIST curves

struct Curve {
    name: &'static str,
    cavp: &'static str,
    wycheproof: &'static str,
    len: usize,
    /// The group's order n, big-endian hex of `len` bytes (SEC 2).
    order: &'static str,
    ecdh: &'static rind::agreement::Algorithm,
    sign: &'static rind::ecdsa::SigningAlgorithm,
    verify: &'static rind::ecdsa::VerificationAlgorithm,
    hash: &'static rind::digest::Algorithm,
}

const CURVES: &[Curve] = &[
    Curve {
        name: "p256",
        cavp: "P-256",
        wycheproof: "secp256r1",
        len: 32,
        order: "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
        ecdh: &rind::agreement::ECDH_P256,
        sign: &rind::ecdsa::sign::P256_SHA256_FIXED,
        verify: &rind::ecdsa::verify::P256_SHA256_FIXED,
        hash: &rind::digest::SHA256,
    },
    Curve {
        name: "p384",
        cavp: "P-384",
        wycheproof: "secp384r1",
        len: 48,
        order: "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
        ecdh: &rind::agreement::ECDH_P384,
        sign: &rind::ecdsa::sign::P384_SHA384_FIXED,
        verify: &rind::ecdsa::verify::P384_SHA384_FIXED,
        hash: &rind::digest::SHA384,
    },
    Curve {
        name: "p521",
        cavp: "P-521",
        wycheproof: "secp521r1",
        len: 66,
        order: "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409",
        ecdh: &rind::agreement::ECDH_P521,
        sign: &rind::ecdsa::sign::P521_SHA512_FIXED,
        verify: &rind::ecdsa::verify::P521_SHA512_FIXED,
        hash: &rind::digest::SHA512,
    },
];

fn curve(cavp: &str) -> Option<&'static Curve> {
    CURVES.iter().find(|c| c.cavp == cavp)
}

/// FIPS 186-5's bits2int: a digest's leftmost bits, as many as `c`'s order
/// has, as big-endian bytes.
fn bits2int(c: &Curve, digest: &[u8]) -> Vec<u8> {
    let order = unhex(c.order);
    let bits = 8 * c.len - order[0].leading_zeros() as usize;
    if 8 * digest.len() <= bits {
        return digest.to_vec();
    }
    let e = &digest[..c.len];
    let shift = 8 * c.len - bits;
    if shift == 0 {
        return e.to_vec();
    }
    (0..c.len)
        .map(|i| {
            let hi = if i == 0 { 0 } else { e[i - 1] << (8 - shift) };
            hi | e[i] >> shift
        })
        .collect()
}

/// A number's `len` big-endian bytes, as hex, from hex of any length.
fn fixed(s: &str, len: usize) -> String {
    let b = unhex(s);
    let b = &b[b.iter().position(|&x| x != 0).unwrap_or(b.len())..];
    let mut out = vec![0; len.saturating_sub(b.len())];
    out.extend_from_slice(b);
    hex(&out)
}

/// The two numbers of a reply that should be a finite point or an ECDSA
/// signature on a curve of `len` bytes: exactly two lowercase hex numbers of
/// that length, or `None`.
fn pair(got: &str, len: usize) -> Option<(&str, &str)> {
    let (x, y) = got.split_once(' ')?;
    let ok =
        |s: &str| s.len() == 2 * len && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
    (ok(x) && ok(y)).then_some((x, y))
}

/// An uncompressed point's coordinates as hex, or `None` for another
/// encoding.
fn point(bytes: &[u8], len: usize) -> Option<(String, String)> {
    (bytes.len() == 1 + 2 * len && bytes[0] == 4)
        .then(|| (hex(&bytes[1..1 + len]), hex(&bytes[1 + len..])))
}

/// A random key on `c` from the section's source, so the seed reproduces
/// it: a scalar drawn again until it is from 1 to n - 1, judged against the
/// curve's order rather than by rind, which must then take it.
fn nist_key(run: &mut Run, c: &Curve) -> rind::agreement::PrivateKey {
    let n = unhex(c.order);
    let scalar = loop {
        let s = run.rng.bytes(c.len);
        if s.iter().any(|&b| b != 0) && s < n {
            break s;
        }
    };
    rind::agreement::PrivateKey::from_scalar(c.ecdh, &scalar).unwrap_or_else(|e| {
        panic!(
            "spec-tests: rind refuses the {} scalar {}: {e:?}",
            c.name,
            hex(&scalar)
        )
    })
}

fn nist(run: &mut Run) {
    let rel = "cavp/ecdh/KAS_ECC_CDH_PrimitiveTest.txt";
    for rec in records(run, rel) {
        let Some((c, _)) = rec.curve() else {
            continue;
        };
        let d = rec.h("dIUT");
        run.check(
            Vector,
            rel,
            &["ec-base", c.name, &d],
            &format!(
                "{} {}",
                fixed(rec.s("QIUTx"), c.len),
                fixed(rec.s("QIUTy"), c.len)
            ),
        );
        let got = run.ask(
            Vector,
            &["ec-mul", c.name, &d, &rec.h("QCAVSx"), &rec.h("QCAVSy")],
        );
        let z = fixed(rec.s("ZIUT"), c.len);
        if pair(&got, c.len).map(|(x, _)| x) != Some(&z) {
            run.fail(format!(
                "{rel} {}: ec-mul\n  spec: {got}\n  want: {z}",
                rec.s("COUNT"),
            ));
        }
    }
    let rel = "cavp/ecdsa/KeyPair.rsp";
    for rec in records(run, rel) {
        // Each curve's block opens with a record of its count, `N = 10`.
        let (Some((c, _)), Some(d)) = (rec.curve(), rec.get("d")) else {
            continue;
        };
        run.check(
            Vector,
            rel,
            &["ec-base", c.name, &h(d)],
            &format!(
                "{} {}",
                fixed(rec.s("Qx"), c.len),
                fixed(rec.s("Qy"), c.len)
            ),
        );
    }
    // A key's validity: on the curve, the spec answers its own point.
    let rel = "cavp/ecdsa/PKV.rsp";
    for rec in records(run, rel) {
        let Some((c, _)) = rec.curve() else {
            continue;
        };
        let (x, y) = (rec.h("Qx"), rec.h("Qy"));
        let got = run.ask(Vector, &["ec-mul", c.name, "01", &x, &y]);
        let ok = rec.s("Result").starts_with('P');
        let want = if ok {
            format!("{} {}", fixed(&x, c.len), fixed(&y, c.len))
        } else {
            "offcurve".to_owned()
        };
        if got != want {
            run.fail(format!(
                "{rel}: ec-mul {} 01 {x} {y}\n  spec: {got}\n  want: {want}",
                c.name
            ));
        }
    }
    let rel = "aws-lc/crypto/fipsmodule/ec/ec_scalar_base_mult_tests.txt";
    for rec in records(run, rel) {
        let Some(c) = curve(rec.s("Curve")) else {
            continue;
        };
        // aws-lc writes the point at infinity as (0, 0).
        let (x, y) = (fixed(rec.s("X"), c.len), fixed(rec.s("Y"), c.len));
        let zero = hex(&vec![0; c.len]);
        let want = if x == zero && y == zero {
            "infinity".to_owned()
        } else {
            format!("{x} {y}")
        };
        run.check(Vector, rel, &["ec-base", c.name, &rec.h("N")], &want);
    }
    for c in CURVES {
        let file = format!("ecdh_{}_ecpoint_test", c.wycheproof);
        for (_, t) in wycheproof(run, &file) {
            let Some((x, y)) = point(&unhex(js(&t, "public")), c.len) else {
                continue;
            };
            let got = run.ask(Vector, &["ec-mul", c.name, &jh(&t, "private"), &x, &y]);
            let ok = match js(&t, "result") {
                "valid" => pair(&got, c.len).map(|(x, _)| x) == Some(&jh(&t, "shared")),
                "invalid" => got == "offcurve" || got == "infinity",
                "acceptable" => true,
                r => panic!(
                    "spec-tests: {}: no Wycheproof result {r:?}",
                    label(&file, &t)
                ),
            };
            if !ok {
                run.fail(format!(
                    "{}: ec-mul {} {x} {y}\n  spec: {got}\n  want: {} {}",
                    label(&file, &t),
                    c.name,
                    jh(&t, "shared"),
                    js(&t, "result")
                ));
            }
        }
    }

    nist_random(run);
}

fn nist_random(run: &mut Run) {
    for c in CURVES {
        for _ in 0..run.random {
            let ours = nist_key(run, c);
            let peer = nist_key(run, c);
            let d = hex(ours.to_scalar().as_ref());
            let (qx, qy) = point(ours.public_key().as_ref(), c.len).unwrap();
            run.check(
                Rind,
                "random",
                &["ec-base", c.name, &d],
                &format!("{qx} {qy}"),
            );
            let (px, py) = point(peer.public_key().as_ref(), c.len).unwrap();
            let shared = ours.agree(peer.public_key().as_ref()).unwrap();
            let got = run.ask(Rind, &["ec-mul", c.name, &d, &px, &py]);
            if pair(&got, c.len).map(|(x, _)| x) != Some(&hex(shared.as_ref())) {
                run.fail(format!(
                    "random: ec-mul {} {d} {px} {py}\n  spec: {got}\n  want: {}",
                    c.name,
                    hex(shared.as_ref())
                ));
            }
        }
    }
}

fn ecdsa(run: &mut Run) {
    let rel = "cavp/ecdsa/SigVer.rsp";
    for rec in records(run, rel) {
        let Some((c, Some(hash))) = rec.curve() else {
            continue;
        };
        if hash != format!("SHA-{}", 8 * c.hash.output_len()) {
            continue;
        }
        let words = w(&[
            &"ecdsa-verify".to_owned(),
            &c.name.to_owned(),
            &rec.h("Qx"),
            &rec.h("Qy"),
            &rec.h("Msg"),
            &rec.h("R"),
            &rec.h("S"),
        ]);
        let want = if rec.s("Result").starts_with('P') {
            "valid"
        } else {
            "invalid"
        };
        verdict(run, rel, &r(&words), want, &["offcurve"]);
    }
    for c in CURVES {
        let file = format!(
            "ecdsa_{}_sha{}_p1363_test",
            c.wycheproof,
            8 * c.hash.output_len()
        );
        for (g, t) in wycheproof(run, &file) {
            let sig = unhex(js(&t, "sig"));
            if sig.len() != 2 * c.len {
                continue;
            }
            let key = &g["publicKey"];
            let words = w(&[
                &"ecdsa-verify".to_owned(),
                &c.name.to_owned(),
                &jh(key, "wx"),
                &jh(key, "wy"),
                &jh(&t, "msg"),
                &hex(&sig[..c.len]),
                &hex(&sig[c.len..]),
            ]);
            verdict(
                run,
                &label(&file, &t),
                &r(&words),
                js(&t, "result"),
                &["offcurve"],
            );
        }
    }
    // Signing from a given nonce, with the digest cut to the order's bits.
    let rel = "aws-lc/crypto/fipsmodule/ecdsa/ecdsa_sign_tests.txt";
    for rec in records(run, rel) {
        let Some(c) = curve(rec.s("Curve")) else {
            continue;
        };
        let e = hex(&bits2int(c, &rec.bytes("Digest")));
        run.check(
            Vector,
            rel,
            &["ecdsa-sign", c.name, &rec.h("Private"), &rec.h("K"), &e],
            &format!("{} {}", fixed(rec.s("R"), c.len), fixed(rec.s("S"), c.len)),
        );
    }

    ecdsa_random(run);
}

fn ecdsa_random(run: &mut Run) {
    for c in CURVES {
        for _ in 0..run.random {
            let scalar = nist_key(run, c);
            let key = rind::ecdsa::KeyPair::from_scalar_and_public_key(
                c.sign,
                scalar.to_scalar().as_ref(),
                scalar.public_key().as_ref(),
            )
            .unwrap();
            let d = hex(key.to_scalar().as_ref());
            let (qx, qy) = point(key.public_key().as_ref(), c.len).unwrap();
            run.check(
                Rind,
                "random",
                &["ec-base", c.name, &d],
                &format!("{qx} {qy}"),
            );
            let m = run.rng.message(200);
            // rind's signature verifies under the spec. rind signs with a
            // fresh nonce from the system source, so the fuzzer, whose
            // inputs must reproduce from their bytes, checks the spec's
            // signature below in its place.
            let rind_sig = (!run.fuzzing()).then(|| key.sign(&m).unwrap());
            if let Some(sig) = &rind_sig {
                let sig = sig.as_ref();
                let (r0, s0) = (hex(&sig[..c.len]), hex(&sig[c.len..]));
                run.check(
                    Rind,
                    "random",
                    &["ecdsa-verify", c.name, &qx, &qy, &hex(&m), &r0, &s0],
                    "1",
                );
            }
            // The spec's signature, from a random nonce from 1 to n - 1,
            // verifies under rind. Only an r or s of 0, with negligible odds,
            // would let the spec answer `none`.
            let k = hex(nist_key(run, c).to_scalar().as_ref());
            let e = hex(rind::digest::digest(c.hash, &m).as_ref());
            let got = run.ask(Rind, &["ecdsa-sign", c.name, &d, &k, &e]);
            let public = rind::ecdsa::PublicKey::new(c.verify, key.public_key().as_ref()).unwrap();
            let ok = pair(&got, c.len).is_some_and(|(r1, s1)| {
                public.verify(&m, &[unhex(r1), unhex(s1)].concat()).is_ok()
            });
            if !ok {
                run.fail(format!(
                    "random: ecdsa-sign {} {d} {k} {e}\n  spec: {got}\n  rind refuses it",
                    c.name
                ));
            }
            let sig = match &rind_sig {
                Some(sig) => sig.as_ref().to_vec(),
                None => match pair(&got, c.len) {
                    Some((r1, s1)) => [unhex(r1), unhex(s1)].concat(),
                    None => continue,
                },
            };
            let sig = sig.as_slice();
            let (r0, s0) = (hex(&sig[..c.len]), hex(&sig[c.len..]));
            if rind_sig.is_none() {
                run.check(
                    Rind,
                    "random",
                    &["ecdsa-verify", c.name, &qx, &qy, &hex(&m), &r0, &s0],
                    "1",
                );
            }
            // A changed message verifies under neither.
            let mut bad = m.clone();
            bad.push(run.rng.u64() as u8);
            let want = if public.verify(&bad, sig).is_ok() {
                "1"
            } else {
                "0"
            };
            run.check(
                Rind,
                "random",
                &["ecdsa-verify", c.name, &qx, &qy, &hex(&bad), &r0, &s0],
                want,
            );
        }
    }
}

/// RFC 6979's Appendix A.2.5 to A.2.7 cases, and CCTV's, in the RFC's
/// format: the curve, then the key `x`, then each hash and message's `k`,
/// numbers running on to indented lines of hex, past the RFC's page breaks.
fn rfc6979_cases(text: &str) -> Vec<(&'static Curve, String, String, String, String)> {
    let mut cases = Vec::new();
    let (mut c, mut x, mut hm) = (None, String::new(), None::<(String, String)>);
    // The number being read, and where it goes.
    let mut open: Option<(&str, String)> = None;
    let mut close = |open: &mut Option<(&str, String)>,
                     c: Option<&'static Curve>,
                     x: &mut String,
                     hm: &Option<(String, String)>| {
        match open.take() {
            Some(("x", v)) => *x = v,
            Some(("k", v)) => {
                if let (Some(c), Some((h, m))) = (c, hm) {
                    cases.push((c, x.clone(), h.clone(), m.clone(), v));
                }
            }
            _ => {}
        }
    };
    for line in text.lines() {
        let t = line.trim();
        if t.is_empty() || line.starts_with("Pornin ") || line.starts_with("RFC 6979 ") {
            continue;
        }
        if let Some((_, v)) = &mut open
            && line.starts_with("     ")
            && t.bytes().all(|b| b.is_ascii_hexdigit())
        {
            v.push_str(t);
            continue;
        }
        close(&mut open, c, &mut x, &hm);
        if let Some(name) = t.strip_prefix("curve: NIST ") {
            c = CURVES.iter().find(|c| c.cavp == name);
            hm = None;
        } else if t.starts_with("A.") {
            c = None;
        } else if let Some(rest) = t.strip_prefix("With SHA-") {
            let (bits, m) = rest.split_once(", message = \"").unwrap();
            let m = m.strip_suffix("\":").unwrap();
            hm = Some((format!("sha{bits}"), hex(m.as_bytes())));
        } else if let Some(v) = t.strip_prefix("x = ") {
            open = Some(("x", v.to_owned()));
        } else if let Some(v) = t.strip_prefix("k = ") {
            open = Some(("k", v.to_owned()));
        }
    }
    close(&mut open, c, &mut x, &hm);
    cases
}

/// RFC 6979's `k` on `c` under the hash `h` for the key `x` and message `m`,
/// from RustCrypto's `rfc6979`, which shares no code with rind or the spec.
fn rfc6979_oracle(c: &Curve, h: &str, x: &[u8], m: &[u8]) -> Vec<u8> {
    use rfc6979::bigint::{Encoding, U256, U384, U576, Unsigned};
    use sha2::{Digest, Sha256, Sha384, Sha512};

    fn k<D, U>(order: &str, x: &[u8], m: &[u8]) -> Vec<u8>
    where
        D: Digest + rfc6979::hmac::digest::block_api::BlockSizeUser,
        U: Unsigned + Encoding,
    {
        let order = unhex(order);
        let mut q = vec![0; size_of::<U::Repr>() - order.len()];
        q.extend_from_slice(&order);
        let q = U::from_be_bytes(U::Repr::try_from(&q).unwrap());
        let mut k = vec![0; x.len()];
        rfc6979::KGenerator::<D, U>::new(x, &D::digest(m), &[], &q).fill_next_k(&mut k);
        k
    }
    fn by_hash<U: Unsigned + Encoding>(h: &str, order: &str, x: &[u8], m: &[u8]) -> Vec<u8> {
        match h {
            "sha256" => k::<Sha256, U>(order, x, m),
            "sha384" => k::<Sha384, U>(order, x, m),
            "sha512" => k::<Sha512, U>(order, x, m),
            _ => unreachable!("spec-tests: no RFC 6979 oracle for {h}"),
        }
    }
    match c.name {
        "p256" => by_hash::<U256>(h, c.order, x, m),
        "p384" => by_hash::<U384>(h, c.order, x, m),
        _ => by_hash::<U576>(h, c.order, x, m),
    }
}

fn rfc6979(run: &mut Run) {
    // Every NIST prime curve and hash the spec has, short of SHA-224.
    for (rel, want) in [("rfc6979/rfc6979.txt", 24), ("cctv/RFC6979/README.md", 1)] {
        run.source(rel);
        let path = run.path(rel);
        let text = read_vector_string(&path);
        let cases: Vec<_> = rfc6979_cases(&text)
            .into_iter()
            .filter(|(_, _, h, _, _)| h != "sha224")
            .collect();
        assert_eq!(cases.len(), want, "spec-tests: {rel}'s RFC 6979 cases");
        for (c, x, h, m, k) in cases {
            run.check(
                Vector,
                rel,
                &["rfc6979", c.name, &h, &fixed(&x, c.len), &m],
                &fixed(&k, c.len),
            );
        }
    }

    rfc6979_random(run);
}

fn rfc6979_random(run: &mut Run) {
    // Every curve under every hash rind signs with, so that a candidate
    // takes one to three PRF blocks.
    for c in CURVES {
        for h in ["sha256", "sha384", "sha512"] {
            for _ in 0..run.random {
                let x = nist_key(run, c).to_scalar();
                let x = x.as_ref();
                let m = run.rng.message(200);
                run.check(
                    Rind,
                    "random",
                    &["rfc6979", c.name, h, &hex(x), &hex(&m)],
                    &hex(&rfc6979_oracle(c, h, x, &m)),
                );
            }
        }
    }
}

// ## Curve25519

fn x25519_acvp(run: &mut Run, base: &str) {
    for (file, private, public) in [
        ("XECDH-keyGen-RFC7748", "privateKey", "publicKey"),
        ("XECDH-SSC-RFC7748", "privateIut", "publicIut"),
    ] {
        run.source(&format!("acvp/{file}"));
        let path = run.path(&format!("../acvp/{file}.json"));
        let text = read_vector_string(&path);
        let json: Value = serde_json::from_str(&text).unwrap();
        for group in json["testGroups"].as_array().unwrap() {
            assert_eq!(js(group, "curve"), "Curve25519");
            for t in group["tests"].as_array().unwrap() {
                let label = label(file, t);
                let k = jh(t, private);
                run.check(Vector, &label, &["x25519", &k, base], &jh(t, public));
                if file == "XECDH-SSC-RFC7748" {
                    assert_eq!(t["testPassed"].as_bool(), Some(true));
                    run.check(
                        Vector,
                        &label,
                        &["x25519", &k, &jh(t, "publicServer")],
                        &jh(t, "z"),
                    );
                }
            }
        }
    }
}

fn x25519_edges(run: &mut Run, base: &[u8; 32]) {
    run.source("X25519 encoding edges");
    let key = |k: &[u8; 32]| {
        rind::agreement::PrivateKey::from_scalar(&rind::agreement::X25519, k).unwrap()
    };
    // These scalar pairs differ in all five bits changed by clamping.
    for raw in [[0; 32], [0xff; 32]] {
        let mut clamped = raw;
        clamped[0] &= 248;
        clamped[31] = (clamped[31] & 127) | 64;
        let mut flipped = clamped;
        flipped[0] ^= 7;
        flipped[31] ^= 192;
        let want = hex(key(&raw).public_key().as_ref());
        for k in [clamped, flipped] {
            run.check(
                Rind,
                "scalar clamp",
                &["x25519", &hex(&k), &hex(base)],
                &want,
            );
        }
    }

    // Check all 19 non-canonical representatives in the masked domain,
    // with bit 255 both clear and set. Residues 0 and 1 have small order.
    let k = [0xff; 32];
    let key = key(&k);
    // rind runs on the same non-canonical bytes the spec does, and both must
    // also give rind's answer for the canonical residue.
    let agree = |u: &[u8; 32]| match key.agree(u) {
        Ok(shared) => hex(shared.as_ref()),
        Err(_) => hex(&[0; 32]),
    };
    for residue in 0..19 {
        let mut canonical = [0; 32];
        canonical[0] = residue;
        let reduced = agree(&canonical);
        for high_bit in [0, 128] {
            let mut u = [0xff; 32];
            u[0] = 0xed + residue;
            u[31] = 0x7f | high_bit;
            let label = format!("u = p + {residue}, high bit {}", high_bit != 0);
            let request = ["x25519", &hex(&k), &hex(&u)];
            run.check(Rind, &label, &request, &agree(&u));
            run.check(Rind, &format!("{label}, canonical"), &request, &reduced);
            if residue <= 1 {
                run.check(Vector, &label, &request, &hex(&[0; 32]));
            }
        }
    }
}

fn x25519(run: &mut Run) {
    let mut base = [0; 32];
    base[0] = 9;
    let base_hex = hex(&base);
    run.source("RFC 7748 §5.2");
    for (k, u, want) in [
        (
            "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4",
            "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c",
            "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552",
        ),
        (
            "4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d",
            "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493",
            "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957",
        ),
        (
            &base_hex,
            &base_hex,
            "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079",
        ),
    ] {
        run.check(Vector, "RFC 7748 §5.2", &["x25519", k, u], want);
    }
    x25519_acvp(run, &base_hex);
    x25519_edges(run, &base);
    montgomery_vectors::<32>(run, "x25519");
    x25519_random(run);
}

fn x448(run: &mut Run) {
    montgomery_vectors::<56>(run, "x448");
    montgomery_random::<56>(run, "x448", &rind::agreement::X448, 5);
}

fn montgomery_vectors<const N: usize>(run: &mut Run, name: &str) {
    let file = format!("{name}_test");
    for (_, t) in wycheproof(run, &file) {
        if unhex(js(&t, "public")).len() != N || unhex(js(&t, "private")).len() != N {
            continue;
        }
        run.check(
            Vector,
            &label(&file, &t),
            &[name, &jh(&t, "private"), &jh(&t, "public")],
            &jh(&t, "shared"),
        );
    }
}

fn x25519_random(run: &mut Run) {
    montgomery_random::<32>(run, "x25519", &rind::agreement::X25519, 9);
}

fn montgomery_random<const N: usize>(
    run: &mut Run,
    name: &str,
    algorithm: &'static rind::agreement::Algorithm,
    generator: u8,
) {
    let mut base = [0; N];
    base[0] = generator;
    let base_hex = hex(&base);
    for _ in 0..run.random {
        let k = run.rng.bytes(N);
        let u = run.rng.bytes(N);
        let key = rind::agreement::PrivateKey::from_scalar(algorithm, &k).unwrap();
        run.check(
            Rind,
            "random",
            &[name, &hex(&k), &base_hex],
            &hex(key.public_key().as_ref()),
        );
        // rind refuses exactly a peer of small order, whose shared secret
        // the spec computes as zero, and never returns that secret.
        let want = match key.agree(&u) {
            Ok(shared) if shared.as_ref() == [0; N] => {
                run.fail(format!(
                    "random: rind's {name} returns zero for {}",
                    hex(&u)
                ));
                continue;
            }
            Ok(shared) => hex(shared.as_ref()),
            Err(_) => hex(&[0; N]),
        };
        run.check(Rind, "random", &[name, &hex(&k), &hex(&u)], &want);
    }
}

fn ed25519(run: &mut Run) {
    run.source("small order");
    run.check(Vector, "small order", &["ed25519-small-order"], "1");
    let file = "ed25519_test";
    for (g, t) in wycheproof(run, file) {
        let key = jh(&g["publicKey"], "pk");
        verdict(
            run,
            &label(file, &t),
            &["ed25519-verify", &key, &jh(&t, "msg"), &jh(&t, "sig")],
            js(&t, "result"),
            &["badkey"],
        );
    }
    let rel = "aws-lc/crypto/fipsmodule/curve25519/ed25519_tests.txt";
    for rec in records(run, rel) {
        let seed = hex(&rec.bytes("PRIV")[..32]);
        let (key, m, sig) = (rec.h("PUB"), rec.h("MESSAGE"), rec.h("SIG"));
        run.check(Vector, rel, &["ed25519-public", &seed], &key);
        run.check(Vector, rel, &["ed25519-sign", &seed, &m], &sig);
        run.check(Vector, rel, &["ed25519-verify", &key, &m, &sig], "1");
    }
    // CCTV's edge cases, which carry no verdict: rind's must be the spec's,
    // and its theorems' refusal of a key of small order, before it verifies,
    // which `edSmallOrderY` lists.
    let rel = "cctv/ed25519/ed25519vectors.json";
    run.source(rel);
    let json: Value = serde_json::from_str(&read_vector_string(&run.path(rel))).unwrap();
    let cases = run.sample(json.as_array().unwrap().clone());
    for t in cases {
        let (key, sig) = (unhex(js(&t, "key")), unhex(js(&t, "sig")));
        let m = js(&t, "msg").as_bytes();
        let rind = rind::ed25519::PublicKey::new(&key).and_then(|k| k.verify(m, &sig));
        let small = run.ask(Vector, &["ed25519-small-key", &hex(&key)]);
        let got = run.ask(Vector, &["ed25519-verify", &hex(&key), &hex(m), &hex(&sig)]);
        let known =
            matches!(small.as_str(), "0" | "1") && matches!(got.as_str(), "0" | "1" | "badkey");
        // The spec's small-order list must refuse exactly the keys rind's
        // key constructor refuses as small-order, noncanonical aliases too.
        let rind_small = matches!(
            rind::ed25519::PublicKey::new(&key),
            Err(rind::Error::KeyRejected(ref k)) if k.to_string() == "a small-order point"
        );
        if !known || (small == "1") != rind_small || (small == "0" && got == "1") != rind.is_ok() {
            run.fail(format!(
                "{rel} #{}: ed25519-verify\n  spec: {got}, small order {small}\n  rind: {rind:?}",
                t["number"]
            ));
        }
    }

    ed25519_random(run);
}

fn ed25519_random(run: &mut Run) {
    for _ in 0..run.random {
        let seed = run.rng.bytes(32);
        let m = run.rng.message(500);
        let key = rind::ed25519::KeyPair::from_seed(&seed).unwrap();
        let public = hex(key.public_key().as_ref());
        let sig = key.sign(&m);
        run.check(Rind, "random", &["ed25519-public", &hex(&seed)], &public);
        run.check(
            Rind,
            "random",
            &["ed25519-sign", &hex(&seed), &hex(&m)],
            &hex(sig.as_ref()),
        );
        run.check(
            Rind,
            "random",
            &["ed25519-verify", &public, &hex(&m), &hex(sig.as_ref())],
            "1",
        );
        let mut bad = sig.as_ref().to_vec();
        let at = run.rng.below(64);
        bad[at] ^= 1 << run.rng.below(8);
        let want = match key.public_key().verify(&m, &bad) {
            Ok(()) => "1",
            Err(_) => "0",
        };
        run.check(
            Rind,
            "random",
            &["ed25519-verify", &public, &hex(&m), &hex(&bad)],
            want,
        );
    }
}

fn ed448(run: &mut Run) {
    // All four canonical small-order points (4-torsion subgroup of Edwards448).
    run.source("small order");
    let mut identity = [0u8; 57];
    identity[0] = 1;
    let mut neg_identity = [0xffu8; 57];
    neg_identity[0] = 0xfe;
    neg_identity[28] = 0xfe;
    neg_identity[56] = 0x00;
    let order4_neg = [0u8; 57];
    let mut order4_pos = [0u8; 57];
    order4_pos[56] = 0x80;
    for pt in [identity, neg_identity, order4_neg, order4_pos] {
        run.check(Vector, "small order", &["ed448-small-key", &hex(&pt)], "1");
        assert!(matches!(
            rind::ed448::PublicKey::new(&pt),
            Err(rind::Error::KeyRejected(ref k)) if k.to_string() == "a small-order point"
        ));
    }

    let file = "ed448_test";
    for (g, t) in wycheproof(run, file) {
        let key = jh(&g["publicKey"], "pk");
        verdict(
            run,
            &label(file, &t),
            &["ed448-verify", &key, &jh(&t, "msg"), &jh(&t, "sig")],
            js(&t, "result"),
            &["badkey"],
        );
    }
    // RFC 8032 section 7.4 pure Ed448 (empty context) test vectors.
    run.source("RFC 8032 §7.4");
    const RFC8032: &[(&str, &str, &str, &str)] = &[
        (
            "6c82a562cb808d10d632be89c8513ebf6c929f34ddfa8c9f63c9960ef6e348a3528c8a3fcc2f044e39a3fc5b94492f8f032e7549a20098f95b",
            "5fd7449b59b461fd2ce787ec616ad46a1da1342485a70e1f8a0ea75d80e96778edf124769b46c7061bd6783df1e50f6cd1fa1abeafe8256180",
            "-",
            "533a37f6bbe457251f023c0d88f976ae2dfb504a843e34d2074fd823d41a591f2b233f034f628281f2fd7a22ddd47d7828c59bd0a21bfd3980ff0d2028d4b18a9df63e006c5d1c2d345b925d8dc00b4104852db99ac5c7cdda8530a113a0f4dbb61149f05a7363268c71d95808ff2e652600",
        ),
        (
            "c4eab05d357007c632f3dbb48489924d552b08fe0c353a0d4a1f00acda2c463afbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e",
            "43ba28f430cdff456ae531545f7ecd0ac834a55d9358c0372bfa0c6c6798c0866aea01eb00742802b8438ea4cb82169c235160627b4c3a9480",
            "03",
            "26b8f91727bd62897af15e41eb43c377efb9c610d48f2335cb0bd0087810f4352541b143c4b981b7e18f62de8ccdf633fc1bf037ab7cd779805e0dbcc0aae1cbcee1afb2e027df36bc04dcecbf154336c19f0af7e0a6472905e799f1953d2a0ff3348ab21aa4adafd1d234441cf807c03a00",
        ),
        (
            "2ec5fe3c17045abdb136a5e6a913e32ab75ae68b53d2fc149b77e504132d37569b7e766ba74a19bd6162343a21c8590aa9cebca9014c636df5",
            "79756f014dcfe2079f5dd9e718be4171e2ef2486a08f25186f6bff43a9936b9bfe12402b08ae65798a3d81e22e9ec80e7690862ef3d4ed3a00",
            "15777532b0bdd0d1389f636c5f6b9ba734c90af572877e2d272dd078aa1e567cfa80e12928bb542330e8409f3174504107ecd5efac61ae7504dabe2a602ede89e5cca6257a7c77e27a702b3ae39fc769fc54f2395ae6a1178cab4738e543072fc1c177fe71e92e25bf03e4ecb72f47b64d0465aaea4c7fad372536c8ba516a6039c3c2a39f0e4d832be432dfa9a706a6e5c7e19f397964ca4258002f7c0541b590316dbc5622b6b2a6fe7a4abffd96105eca76ea7b98816af0748c10df048ce012d901015a51f189f3888145c03650aa23ce894c3bd889e030d565071c59f409a9981b51878fd6fc110624dcbcde0bf7a69ccce38fabdf86f3bef6044819de11",
            "c650ddbb0601c19ca11439e1640dd931f43c518ea5bea70d3dcde5f4191fe53f00cf966546b72bcc7d58be2b9badef28743954e3a44a23f880e8d4f1cfce2d7a61452d26da05896f0a50da66a239a8a188b6d825b3305ad77b73fbac0836ecc60987fd08527c1a8e80d5823e65cafe2a3d00",
        ),
    ];
    for &(seed, key, m, sig) in RFC8032 {
        run.check(Vector, "RFC 8032 §7.4", &["ed448-small-key", key], "0");
        run.check(Vector, "RFC 8032 §7.4", &["ed448-public", seed], key);
        run.check(Vector, "RFC 8032 §7.4", &["ed448-sign", seed, m], sig);
        run.check(Vector, "RFC 8032 §7.4", &["ed448-verify", key, m, sig], "1");
    }
    for _ in 0..run.random {
        let seed = run.rng.bytes(57);
        let m = run.rng.message(500);
        let key = rind::ed448::KeyPair::from_seed(&seed).unwrap();
        let public = hex(key.public_key().as_ref());
        let sig = key.sign(&m);
        run.check(Rind, "random", &["ed448-public", &hex(&seed)], &public);
        run.check(
            Rind,
            "random",
            &["ed448-sign", &hex(&seed), &hex(&m)],
            &hex(sig.as_ref()),
        );
        run.check(
            Rind,
            "random",
            &["ed448-verify", &public, &hex(&m), &hex(sig.as_ref())],
            "1",
        );
        let mut bad = sig.as_ref().to_vec();
        let at = run.rng.below(114);
        bad[at] ^= 1 << run.rng.below(8);
        let want = match key.public_key().verify(&m, &bad) {
            Ok(()) => "1",
            Err(_) => "0",
        };
        run.check(
            Rind,
            "random",
            &["ed448-verify", &public, &hex(&m), &hex(&bad)],
            want,
        );
    }
}

// ## RSA

/// A DER length and the rest, from `der` after a tag.
fn der_len(der: &[u8]) -> (usize, &[u8]) {
    match der[0] {
        n if n < 0x80 => (n as usize, &der[1..]),
        n => {
            let k = (n & 0x7f) as usize;
            let len = der[1..1 + k].iter().fold(0, |a, &b| a << 8 | b as usize);
            (len, &der[1 + k..])
        }
    }
}

/// The modulus and exponent of a PKCS#1 `RSAPublicKey`.
fn rsa_components(der: &[u8]) -> (Vec<u8>, Vec<u8>) {
    assert_eq!(der[0], 0x30);
    let (_, body) = der_len(&der[1..]);
    let mut ints = Vec::new();
    let mut rest = body;
    for _ in 0..2 {
        assert_eq!(rest[0], 0x02);
        let (len, tail) = der_len(&rest[1..]);
        ints.push(tail[..len].to_vec());
        rest = &tail[len..];
    }
    (ints.remove(0), ints.remove(0))
}

/// The modulus, private exponent, and primes of PKCS#8 RSA private key DER.
fn rsa_private(pkcs8: &[u8]) -> [Vec<u8>; 4] {
    // OneAsymmetricKey: the version and algorithm, then the RSAPrivateKey in
    // an octet string.
    assert_eq!(pkcs8[0], 0x30);
    let (_, mut rest) = der_len(&pkcs8[1..]);
    for tag in [0x02, 0x30] {
        assert_eq!(rest[0], tag);
        let (len, tail) = der_len(&rest[1..]);
        rest = &tail[len..];
    }
    assert_eq!(rest[0], 0x04);
    let (len, tail) = der_len(&rest[1..]);
    rsa_pkcs1(&tail[..len])
}

fn rsa_pkcs1(key: &[u8]) -> [Vec<u8>; 4] {
    // RSAPrivateKey: version, n, e, d, p, q, and the CRT values.
    assert_eq!(key[0], 0x30);
    let (_, mut rest) = der_len(&key[1..]);
    let mut ints = Vec::new();
    for _ in 0..6 {
        assert_eq!(rest[0], 0x02);
        let (len, tail) = der_len(&rest[1..]);
        ints.push(tail[..len].to_vec());
        rest = &tail[len..];
    }
    let [_, n, _, d, p, q] = <[Vec<u8>; 6]>::try_from(ints).unwrap();
    [n, d, p, q]
}

fn rsa(run: &mut Run) {
    let mut files: Vec<(String, &str)> = Vec::new();
    for bits in [2048, 3072, 4096, 8192] {
        for sha in [256, 384, 512] {
            files.push((format!("rsa_signature_{bits}_sha{sha}_test"), "pkcs1"));
        }
    }
    for bits in [1024, 1536, 2048, 3072, 4096] {
        files.push((format!("rsa_pkcs1_{bits}_sig_gen_test"), "pkcs1"));
    }
    for name in [
        "2048_sha256_mgf1_0",
        "2048_sha256_mgf1_32",
        "2048_sha384_mgf1_48",
        "3072_sha256_mgf1_32",
        "4096_sha256_mgf1_32",
        "4096_sha384_mgf1_48",
        "4096_sha512_mgf1_32",
        "4096_sha512_mgf1_64",
        "misc",
    ] {
        files.push((format!("rsa_pss_{name}_test"), "pss"));
    }
    for (file, scheme) in files {
        for (g, t) in wycheproof(run, &file) {
            let Some(op) = hash_name(js(&g, "sha")) else {
                continue;
            };
            let key = if g["publicKey"].is_object() {
                &g["publicKey"]
            } else {
                &g["privateKey"]
            };
            let (n, e) = (jh(key, "modulus"), jh(key, "publicExponent"));
            let (m, s) = (jh(&t, "msg"), jh(&t, "sig"));
            let label = label(&file, &t);
            if scheme == "pkcs1" {
                verdict(
                    run,
                    &label,
                    &["rsa-pkcs1-verify", op, &n, &e, &m, &s],
                    js(&t, "result"),
                    &[],
                );
                // A signature generation vector's signature is the one
                // RSASSA-PKCS1-V1_5-SIGN makes, from the key's primes.
                if file.contains("_sig_gen_") && js(&t, "result") != "invalid" {
                    let [n, d, p, q] =
                        rsa_private(&unhex(&jh(&g, "privateKeyPkcs8"))).map(|x| hex(&x));
                    run.check(
                        Vector,
                        &label,
                        &["rsa-pkcs1-sign", op, &n, &d, &p, &q, &m],
                        &s,
                    );
                }
            } else {
                // The spec's MGF1 hashes with the message's hash.
                if g["mgf"] != "MGF1" || hash_name(js(&g, "mgfSha")) != Some(op) {
                    continue;
                }
                let slen = jn(&g, "sLen").to_string();
                verdict(
                    run,
                    &label,
                    &["rsa-pss-verify", op, &n, &e, &m, &s, &slen],
                    js(&t, "result"),
                    &[],
                );
            }
        }
    }

    // NIST's SigGenPSS vectors include the salt, so the spec can reproduce
    // salted signatures that rind's randomized signing API cannot.
    let rel = "../../rind-ring/tests/ring/rsa_pss_sign_tests.txt";
    for (i, case) in records(run, rel).iter().enumerate() {
        let [n, d, p, q] = rsa_pkcs1(&case.bytes("Key")).map(|x| hex(&x));
        let op = hash_name(case.s("Digest")).unwrap();
        run.check(
            Vector,
            &format!("{rel} case {i}"),
            &[
                "rsa-pss-sign",
                op,
                &n,
                &d,
                &p,
                &q,
                &case.h("Msg"),
                &case.h("Salt"),
            ],
            &case.h("Sig"),
        );
    }

    if run.random != 0 {
        // Key generation is slow: two keys serve every case.
        let keys = [
            rind::rsa::KeyPair::generate(rind::rsa::KeySize::Rsa2048).unwrap(),
            rind::rsa::KeyPair::generate(rind::rsa::KeySize::Rsa3072).unwrap(),
        ];
        rsa_random(run, &keys);
    }
}

fn rsa_random(run: &mut Run, keys: &[rind::rsa::KeyPair; 2]) {
    use rind::rsa::{PssSaltLength, SigningAlgorithm, VerificationAlgorithm, sign, verify};
    let schemes: [(
        &str,
        &str,
        &rind::rsa::SigningAlgorithm,
        &rind::rsa::VerificationAlgorithm,
        usize,
    ); 6] = [
        (
            "pkcs1",
            "sha256",
            &sign::PKCS1_SHA256,
            &verify::PKCS1_SHA256,
            32,
        ),
        (
            "pkcs1",
            "sha384",
            &sign::PKCS1_SHA384,
            &verify::PKCS1_SHA384,
            48,
        ),
        (
            "pkcs1",
            "sha512",
            &sign::PKCS1_SHA512,
            &verify::PKCS1_SHA512,
            64,
        ),
        ("pss", "sha256", &sign::PSS_SHA256, &verify::PSS_SHA256, 32),
        ("pss", "sha384", &sign::PSS_SHA384, &verify::PSS_SHA384, 48),
        ("pss", "sha512", &sign::PSS_SHA512, &verify::PSS_SHA512, 64),
    ];
    let private = keys
        .each_ref()
        .map(|key| rsa_private(key.to_pkcs8().as_ref()).map(|x| hex(&x)));
    for (scheme, op, sign, verify, hlen) in schemes {
        for i in 0..run.random {
            // The fuzzer, which runs one case, picks its key from its input.
            let i = if run.fuzzing() { run.rng.below(2) } else { i };
            let key = &keys[i % 2];
            let (n, e) = rsa_components(key.public_key().as_ref());
            let (n, e) = (hex(&n), hex(&e));
            let m = run.rng.message(300);
            // The spec signs as rind does: PKCS#1 v1.5 deterministically, and
            // PSS with the salt rind drew, which only an empty one fixes.
            let [_, d, p, q] = &private[i % 2];
            let sig = if scheme == "pkcs1" {
                let sig = key.sign(sign, &m).unwrap();
                run.check(
                    Rind,
                    "random",
                    &["rsa-pkcs1-sign", op, &n, d, p, q, &hex(&m)],
                    &hex(sig.as_ref()),
                );
                sig
            } else {
                let unsalted = match op {
                    "sha256" => SigningAlgorithm::pss_sha256(PssSaltLength::Custom(0)),
                    "sha384" => SigningAlgorithm::pss_sha384(PssSaltLength::Custom(0)),
                    _ => SigningAlgorithm::pss_sha512(PssSaltLength::Custom(0)),
                };
                let unsalted = key.sign(&unsalted, &m).unwrap();
                run.check(
                    Rind,
                    "random",
                    &["rsa-pss-sign", op, &n, d, p, q, &hex(&m), "-"],
                    &hex(unsalted.as_ref()),
                );
                // rind's salt comes from the system source: the fuzzer checks
                // the unsalted signature, which its input alone fixes.
                if run.fuzzing() {
                    unsalted
                } else {
                    key.sign(sign, &m).unwrap()
                }
            };
            // In fuzz mode, the unsalted signature verifies with an empty salt.
            let unsalted_verify;
            let (verify, hlen) = if run.fuzzing() && scheme == "pss" {
                unsalted_verify = match op {
                    "sha256" => VerificationAlgorithm::pss_sha256(PssSaltLength::Custom(0)),
                    "sha384" => VerificationAlgorithm::pss_sha384(PssSaltLength::Custom(0)),
                    _ => VerificationAlgorithm::pss_sha512(PssSaltLength::Custom(0)),
                };
                (&unsalted_verify, 0)
            } else {
                (verify, hlen)
            };
            let mut bad = sig.as_ref().to_vec();
            let at = run.rng.below(bad.len());
            bad[at] ^= 1 << run.rng.below(8);
            if let Err(e) = key.public_key().verify(verify, &m, sig.as_ref()) {
                run.fail(format!(
                    "random: rind refuses its own {op} signature: {e:?}"
                ));
            }
            for s in [sig.as_ref(), &bad] {
                let want = match key.public_key().verify(verify, &m, s) {
                    Ok(()) => "1",
                    Err(_) => "0",
                };
                let (m, s) = (hex(&m), hex(s));
                if scheme == "pkcs1" {
                    run.check(
                        Rind,
                        "random",
                        &["rsa-pkcs1-verify", op, &n, &e, &m, &s],
                        want,
                    );
                } else {
                    run.check(
                        Rind,
                        "random",
                        &["rsa-pss-verify", op, &n, &e, &m, &s, &hlen.to_string()],
                        want,
                    );
                }
            }
        }
    }
}

/// RSA-OAEP: Wycheproof's decryption vectors whose MGF1 hashes with the
/// label's hash, as the spec's does, and a seeded encryption, then
/// rind's ciphertexts decrypted by the spec, the spec's, from a seed of its
/// own, decrypted by rind, and tampered ones refused by both.
fn rsa_oaep(run: &mut Run) {
    let mut files: Vec<String> = [
        "sha1_mgf1sha1",
        "sha256_mgf1sha256",
        "sha384_mgf1sha384",
        "sha512_mgf1sha512",
    ]
    .iter()
    .map(|h| format!("rsa_oaep_2048_{h}_test"))
    .collect();
    for bits in [3072, 4096] {
        for sha in [256, 512] {
            files.push(format!("rsa_oaep_{bits}_sha{sha}_mgf1sha{sha}_test"));
        }
    }
    files.push("rsa_oaep_misc_test".to_owned());
    for file in files {
        for (g, t) in wycheproof(run, &file) {
            let Some(op) = hash_name(js(&g, "sha")) else {
                continue;
            };
            if g["mgf"] != "MGF1" || hash_name(js(&g, "mgfSha")) != Some(op) {
                continue;
            }
            let [n, d, p, q] = rsa_private(&unhex(&jh(&g, "privateKeyPkcs8"))).map(|x| hex(&x));
            let words: [&str; 8] = [
                "rsa-oaep-decrypt",
                op,
                &n,
                &d,
                &p,
                &q,
                &jh(&t, "ct"),
                &jh(&t, "label"),
            ];
            let msg = jh(&t, "msg");
            let label = label(&file, &t);
            // Recover this labeled case's seed once from the published ciphertext
            // by RSADP and RFC 8017 §7.1.2 steps 3b–3d.
            if file == "rsa_oaep_2048_sha256_mgf1sha256_test" && t["tcId"] == 8 {
                run.check(
                    Vector,
                    &label,
                    &[
                        "rsa-oaep-encrypt",
                        op,
                        &n,
                        &jh(&g["privateKey"], "publicExponent"),
                        &msg,
                        &jh(&t, "label"),
                        "4bfcf300b8341a2173d3046372a943e2c4046945f48502d6a6730eab40c8fc82",
                    ],
                    &jh(&t, "ct"),
                );
            }
            match js(&t, "result") {
                "valid" => run.check(Vector, &label, &words, &msg),
                "invalid" => run.check(Vector, &label, &words, "none"),
                // A ciphertext that is a small integer: the message or a
                // refusal.
                "acceptable" => {
                    let got = run.ask(Vector, &words);
                    if got != msg && got != "none" {
                        run.fail(format!(
                            "{label}: {}\n  spec: {got}\n  want: {msg} or none",
                            trim(&words)
                        ));
                    }
                }
                r => panic!("spec-tests: {file}: no OAEP result {r:?}"),
            }
        }
    }

    use rind::rsa::{DecryptingKey, OAEP_SHA256, OAEP_SHA384, OAEP_SHA512, OaepAlgorithm};
    let algorithms: [(&str, &OaepAlgorithm, usize); 3] = [
        ("sha256", &OAEP_SHA256, 32),
        ("sha384", &OAEP_SHA384, 48),
        ("sha512", &OAEP_SHA512, 64),
    ];
    if run.random == 0 {
        return;
    }
    // Key generation is slow: two keys serve every case.
    let keys = [
        rind::rsa::KeyPair::generate(rind::rsa::KeySize::Rsa2048).unwrap(),
        rind::rsa::KeyPair::generate(rind::rsa::KeySize::Rsa3072).unwrap(),
    ];
    let pkcs8 = keys.each_ref().map(|key| key.to_pkcs8());
    for i in 0..run.random {
        let (op, algorithm, hlen) = algorithms[i % 3];
        let der = pkcs8[i % 2].as_ref();
        let key = DecryptingKey::from_pkcs8(algorithm, der).unwrap();
        let public = key.public_key();
        let (n, e) = rsa_components(public.as_ref());
        let (n, e) = (hex(&n), hex(&e));
        let [_, d, p, q] = rsa_private(der).map(|x| hex(&x));
        let len = run.rng.below(public.max_message_len() + 1);
        let m = run.rng.bytes(len);
        let label = run.rng.message(40);
        let (hm, hl) = (hex(&m), hex(&label));

        // rind's ciphertext, which the spec decrypts to the message.
        let c = public.encrypt(&m, &label).unwrap();
        run.check(
            Rind,
            "random",
            &[
                "rsa-oaep-decrypt",
                op,
                &n,
                &d,
                &p,
                &q,
                &hex(c.as_ref()),
                &hl,
            ],
            &hm,
        );

        // The spec's, from its own seed, which rind decrypts to the message.
        let seed = hex(&run.rng.bytes(hlen));
        let got = run.ask(Rind, &["rsa-oaep-encrypt", op, &n, &e, &hm, &hl, &seed]);
        let decrypted = key.decrypt(&unhex(&got), &label).map(|pt| hex(pt.as_ref()));
        if decrypted.as_deref() != Ok(hm.as_str()) {
            run.fail(format!(
                "random: rind decrypts the spec's {op} ciphertext {got} of {hm} to {decrypted:?}"
            ));
        }

        // A tampered ciphertext, which both refuse, unless it decrypts.
        let mut bad = c.as_ref().to_vec();
        let at = run.rng.below(bad.len());
        bad[at] ^= 1 << run.rng.below(8);
        let want = match key.decrypt(&bad, &label) {
            Ok(pt) => hex(pt.as_ref()),
            Err(_) => "none".to_owned(),
        };
        run.check(
            Rind,
            "random",
            &["rsa-oaep-decrypt", op, &n, &d, &p, &q, &hex(&bad), &hl],
            &want,
        );
    }
}

// ## ML-KEM

/// ML-KEM, one parameter set. SymCrypt's spec, even through
/// `Rind/SpecTest/MlKem.lean`'s twins, takes some tenths of a second over a
/// key generation or decapsulation, so without `full` each vector file runs a
/// sample of `MLKEM_SAMPLE`, and the random tests a quarter of the others'
/// cases. With `full`, each of `parts` sections runs the cases of each
/// file, and the random tests, whose index is its `part` modulo `parts`.
fn mlkem<A: rind::kem::MlKem>(run: &mut Run, set: &str, part: usize, parts: usize) {
    let k = set.parse::<usize>().unwrap() / 256;
    let file = format!("mlkem_{set}_keygen_seed_test");
    let cases = wycheproof(run, &file);
    for (_, t) in part_of(run.sample_n(cases, MLKEM_SAMPLE), part, parts) {
        let seed = unhex(js(&t, "seed"));
        run.check(
            Vector,
            &label(&file, &t),
            &["mlkem-keygen", set, &hex(&seed[..32]), &hex(&seed[32..])],
            &format!("{} {}", jh(&t, "ek"), jh(&t, "dk")),
        );
    }
    let file = format!("mlkem_{set}_encaps_test");
    let cases = wycheproof(run, &file);
    for (_, t) in part_of(run.sample_n(cases, MLKEM_SAMPLE), part, parts) {
        // The spec takes keys only of the set's length.
        if unhex(js(&t, "ek")).len() != 384 * k + 32 {
            continue;
        }
        let want = if valid(&t) {
            format!("{} {}", jh(&t, "K"), jh(&t, "c"))
        } else {
            "badkey".to_owned()
        };
        run.check(
            Vector,
            &label(&file, &t),
            &["mlkem-encaps", set, &jh(&t, "ek"), &jh(&t, "m")],
            &want,
        );
    }
    let file = format!("mlkem_{set}_semi_expanded_decaps_test");
    // Nine cases, which the first part runs alone: each part runs a file's
    // cases, or none of them, so that no part's source ran no vectors.
    let semi = if part == 0 {
        wycheproof(run, &file)
    } else {
        Vec::new()
    };
    for (_, t) in semi {
        // Nor decapsulation keys and ciphertexts of other lengths.
        if unhex(js(&t, "dk")).len() != 768 * k + 96 || unhex(js(&t, "c")).len() != expected_c(set)
        {
            continue;
        }
        let want = if valid(&t) {
            jh(&t, "K")
        } else {
            "badkey".to_owned()
        };
        run.check(
            Vector,
            &label(&file, &t),
            &["mlkem-decaps", set, &jh(&t, "dk"), &jh(&t, "c")],
            &want,
        );
    }
    // Key generation from a seed, then decapsulation: CCTV's strcmp,
    // FIPS 203's, and implicit rejection's.
    let file = format!("mlkem_{set}_test");
    let cases: Vec<_> = wycheproof(run, &file)
        .into_iter()
        .filter(|(g, t)| {
            // A seed or ciphertext of another length is an invalid case: the
            // spec takes two seeds of 32 bytes, and the set's ciphertexts.
            js(g, "type") == "MLKEMTest"
                && unhex(js(t, "seed")).len() == 64
                && unhex(js(t, "c")).len() == expected_c(set)
        })
        .collect();
    for (_, t) in part_of(run.sample_n(cases, MLKEM_SAMPLE), part, parts) {
        let seed = unhex(js(&t, "seed"));
        let label = label(&file, &t);
        let got = run.ask(
            Vector,
            &["mlkem-keygen", set, &hex(&seed[..32]), &hex(&seed[32..])],
        );
        let (ek, dk) = got.split_once(' ').unwrap();
        if ek != jh(&t, "ek") {
            run.fail(format!(
                "{label}: mlkem-keygen\n  spec: {ek}\n  want: {}",
                jh(&t, "ek")
            ));
        }
        let dk = dk.to_owned();
        run.check(
            Vector,
            &label,
            &["mlkem-decaps", set, &dk, &jh(&t, "c")],
            &jh(&t, "K"),
        );
    }

    let random = if run.full {
        run.random
    } else {
        run.random.div_ceil(4)
    };
    for _ in 0..random.div_ceil(parts) {
        mlkem_random::<A>(run, set);
    }
}

/// The cases of a section's `part` of `parts`: every one whose index is `part`
/// modulo `parts`, so that the parts together run each case once.
fn part_of<T>(cases: Vec<T>, part: usize, parts: usize) -> Vec<T> {
    cases
        .into_iter()
        .enumerate()
        .filter(|(i, _)| i % parts == part)
        .map(|(_, c)| c)
        .collect()
}

/// The most cases an ML-KEM vector file runs without `full`.
const MLKEM_SAMPLE: usize = 10;

fn expected_c(set: &str) -> usize {
    match set {
        "512" => 768,
        "768" => 1088,
        _ => 1568,
    }
}

/// rind has no seeded key generation or encapsulation, so each direction
/// pairs one side's: the spec encapsulates to rind's key, which decapsulates
/// it, and rind encapsulates to the spec's key, which the spec decapsulates.
fn mlkem_random<A: rind::kem::MlKem>(run: &mut Run, set: &str) {
    use shake::{ExtendableOutput, Update};
    // The fuzzer seeds the key and the encapsulation's message from its
    // input, where rind's own generation draws from the system source, so a
    // crash reproduces from the saved input.
    let dk = if run.fuzzing() {
        rind::kem::DecapsulationKey::<A>::from_seed(&run.rng.bytes(64)).unwrap()
    } else {
        rind::kem::DecapsulationKey::<A>::generate().unwrap()
    };
    let ek = hex(dk.public_key().as_ref());
    let m = hex(&run.rng.bytes(32));
    let got = run.ask(Rind, &["mlkem-encaps", set, &ek, &m]);
    match got.split_once(' ') {
        Some((k, c)) => {
            let ct = rind::kem::Ciphertext::<A>::new(&unhex(c)).unwrap();
            let want = hex(dk.decapsulate(&ct).as_ref());
            if k != want {
                run.fail(format!(
                    "random: mlkem-encaps {set} {ek} {m}\n  spec: {k}\n  rind decapsulates {want}"
                ));
            }
        }
        None => run.fail(format!(
            "random: mlkem-encaps {set} {ek} {m}\n  spec: {got}"
        )),
    }

    let (d, z) = (hex(&run.rng.bytes(32)), hex(&run.rng.bytes(32)));
    let got = run.ask(Rind, &["mlkem-keygen", set, &d, &z]);
    let (ek, dk) = got.split_once(' ').unwrap();
    let encaps_key = rind::kem::EncapsulationKey::<A>::new(&unhex(ek)).unwrap();
    let (c, k) = if run.fuzzing() {
        let mut m: [u8; 32] = run.rng.bytes(32).try_into().unwrap();
        rind::kem::Message::from_random_bytes(&mut m).encapsulate(&encaps_key)
    } else {
        encaps_key.encapsulate().unwrap()
    };
    run.check(
        Rind,
        "random",
        &["mlkem-decaps", set, dk, &hex(c.as_ref())],
        &hex(k.as_ref()),
    );
    // A changed ciphertext: implicit rejection's key, J(z || c) =
    // SHAKE256(z || c, 32) of FIPS 203 Algorithm 18, with the z the spec's
    // key generation took: only a changed ciphertext that re-encrypts to
    // itself would decapsulate otherwise, and its odds are negligible.
    let mut bad = c.as_ref().to_vec();
    let at = run.rng.below(bad.len());
    bad[at] ^= 1;
    let mut j = shake::Shake256::default();
    j.update(&unhex(&z));
    j.update(&bad);
    let mut want = [0u8; 32];
    j.finalize_xof_into(&mut want);
    run.check(
        Rind,
        "random (changed ciphertext)",
        &["mlkem-decaps", set, dk, &hex(&bad)],
        &hex(&want),
    );
}

// ## X-Wing

/// draft-connolly-cfrg-xwing-kem's Appendix C, and draft-ietf-hpke-pq's
/// MLKEM768-X25519 vectors' KEM part: the key from the seed, the
/// encapsulation of the `eseed` to it, and the decapsulation of its
/// ciphertext. Then random seeds, `eseed`s, and ciphertexts against rind.
fn xwing(run: &mut Run) {
    let rel = "xwing/spec/test-vectors.json";
    run.source(rel);
    let text = read_vector_string(&run.path(rel));
    let vectors: Vec<Value> = serde_json::from_str(&text).unwrap();
    for (i, t) in vectors.iter().enumerate() {
        let label = format!("{rel} #{i}");
        xwing_vector(run, &label, t, ["seed", "pk", "eseed", "ct", "ss"]);
    }
    let rel = "hpke-pq/test-vectors.json";
    run.source(rel);
    let text = read_vector_string(&run.path(rel));
    for (i, t) in serde_json::Deserializer::from_str(&text)
        .into_iter::<Value>()
        .enumerate()
    {
        let t = t.unwrap();
        // X-Wing's codepoint; the file holds ML-KEM's vectors too.
        if jn(&t, "kem_id") != 0x647a {
            continue;
        }
        let label = format!("{rel} #{i}");
        xwing_vector(
            run,
            &label,
            &t,
            ["skRm", "pkRm", "ikmE", "enc", "shared_secret"],
        );
    }
    for _ in 0..run.random {
        xwing_random(run);
    }
}

/// One vector: the fields of its seed, encapsulation key, `eseed`,
/// ciphertext, and shared secret.
fn xwing_vector(run: &mut Run, label: &str, t: &Value, [sk, pk, eseed, ct, ss]: [&str; 5]) {
    run.check(Vector, label, &["xwing-keygen", &jh(t, sk)], &jh(t, pk));
    run.check(
        Vector,
        label,
        &["xwing-encaps", &jh(t, pk), &jh(t, eseed)],
        &format!("{} {}", jh(t, ss), jh(t, ct)),
    );
    run.check(
        Vector,
        label,
        &["xwing-decaps", &jh(t, sk), &jh(t, ct)],
        &jh(t, ss),
    );
}

/// rind has no seeded encapsulation, so the spec encapsulates to rind's key
/// from a seed, which rind decapsulates, and decapsulates rind's
/// encapsulation, changed and unchanged: implicit rejection's, and a share of
/// small order, whose X25519 secret is zero, as `high::kem`'s tests take.
/// The libcrux-kem and RustCrypto cross-check there tests rind's seeded
/// encapsulation against both on random seeds.
fn xwing_random(run: &mut Run) {
    use rind::kem::{Ciphertext, DecapsulationKey, EncapsulationKey, XWing};
    let seed = run.rng.bytes(32);
    let key = DecapsulationKey::<XWing>::from_seed(&seed).unwrap();
    let pk = hex(key.public_key().as_ref());
    let sk = hex(&seed);
    run.check(Rind, "random", &["xwing-keygen", &sk], &pk);

    let eseed = hex(&run.rng.bytes(64));
    let got = run.ask(Rind, &["xwing-encaps", &pk, &eseed]);
    match got.split_once(' ') {
        Some((ss, ct)) => {
            let ct = Ciphertext::<XWing>::new(&unhex(ct)).unwrap();
            let want = hex(key.decapsulate(&ct).as_ref());
            if ss != want {
                run.fail(format!(
                    "random: xwing-encaps {pk} {eseed}\n  spec: {ss}\n  rind decapsulates {want}"
                ));
            }
        }
        None => run.fail(format!("random: xwing-encaps {pk} {eseed}\n  spec: {got}")),
    }

    // X-Wing offers no encapsulation from a given seed: the fuzzer takes
    // the spec's ciphertext above, which rind decapsulated, so its inputs
    // reproduce from their bytes.
    let (ct, ss) = if run.fuzzing() {
        let ct = Ciphertext::<XWing>::new(&unhex(got.split_once(' ').unwrap().1)).unwrap();
        let ss = key.decapsulate(&ct);
        (ct, ss)
    } else {
        key.public_key().encapsulate().unwrap()
    };
    run.check(
        Rind,
        "random",
        &["xwing-decaps", &sk, &hex(ct.as_ref())],
        &hex(ss.as_ref()),
    );
    let mut changed = ct.as_ref().to_vec();
    let at = run.rng.below(changed.len());
    changed[at] ^= 1 << run.rng.below(8);
    // u = 0 and u = 1, two points of small order.
    let mut small = ct.as_ref().to_vec();
    small[1088..].fill(0);
    small[1088] = run.rng.below(2) as u8;
    for (label, bytes) in [
        ("random (changed ciphertext)", changed),
        ("random (small-order share)", small),
    ] {
        let want = hex(key
            .decapsulate(&Ciphertext::<XWing>::new(&bytes).unwrap())
            .as_ref());
        run.check(Rind, label, &["xwing-decaps", &sk, &hex(&bytes)], &want);
    }

    // An ML-KEM half failing FIPS 203's modulus check: its first
    // coefficient is 4095.
    let mut bad = unhex(&pk);
    bad[0] = 0xff;
    bad[1] |= 0x0f;
    if EncapsulationKey::<XWing>::new(&bad).is_ok() {
        run.fail(format!("random: rind accepts the X-Wing key {}", hex(&bad)));
    }
    run.check(
        Rind,
        "random (bad key)",
        &["xwing-encaps", &hex(&bad), &eseed],
        "badkey",
    );
}

// ## ML-DSA

/// The most cases an ML-DSA vector file runs without `full`: rind's FIPS 204
/// spec signs and verifies in a fraction of a second, but its sponge
/// permutes in Lean.
const MLDSA_SAMPLE: usize = 40;

/// The groups and tests of one of ACVP's ML-DSA files for parameter set
/// `set`, sampled.
fn mldsa_acvp(run: &mut Run, kind: &str, set: &str) -> Vec<(Value, Value)> {
    let rel = format!("../acvp/ML-DSA-{kind}-FIPS204.json");
    run.source(&format!("acvp/ML-DSA-{kind}-FIPS204"));
    let path = run.path(&rel);
    let text = read_vector_string(&path);
    let json: Value = serde_json::from_str(&text).unwrap();
    let mut out = Vec::new();
    for group in json["testGroups"].as_array().unwrap() {
        // `admin/sync-acvp`'s filters are the only place a group is skipped:
        // a HashML-DSA or unknown interface group fails here.
        if kind != "keyGen" {
            match (js(group, "signatureInterface"), js(group, "preHash")) {
                ("internal", "none") | ("external", "pure") => {}
                other => panic!("spec-tests: ML-DSA-{kind}: unexpected group {other:?}"),
            }
        }
        if js(group, "parameterSet") != format!("ML-DSA-{set}") {
            continue;
        }
        let mut g = group.clone();
        g.as_object_mut().unwrap().remove("tests");
        for test in group["tests"].as_array().unwrap() {
            out.push((g.clone(), test.clone()));
        }
    }
    run.sample_n(out, MLDSA_SAMPLE)
}

/// The words naming the message an ACVP test signs or verifies, as the
/// server reads them after the key and signature: its `mu`, its message
/// under the internal interface, or its message and context under the
/// external one.
fn mldsa_acvp_message(g: &Value, t: &Value) -> Vec<String> {
    if g["externalMu"].as_bool() == Some(true) {
        return vec!["mu".into(), jh(t, "mu")];
    }
    match js(g, "signatureInterface") {
        "internal" => vec!["internal".into(), jh(t, "message")],
        "external" => vec!["external".into(), jh(t, "context"), jh(t, "message")],
        other => panic!("spec-tests: no ML-DSA interface {other}"),
    }
}

/// The words naming the message a Wycheproof test signs: its `mu` alone
/// (flag `Internal`), or its message and context.
fn mldsa_wycheproof_message(t: &Value) -> Vec<String> {
    let flags = t["flags"].as_array().unwrap();
    if flags.iter().any(|f| f == "Internal") {
        return vec!["mu".into(), jh(t, "mu")];
    }
    let ctx = t.get("ctx").map_or("-".into(), |_| jh(t, "ctx"));
    vec!["external".into(), ctx, jh(t, "msg")]
}

/// The lengths of a parameter set's public key, private key, and signature.
fn mldsa_lens(set: &str) -> (usize, usize, usize) {
    match set {
        "44" => (1312, 2560, 2420),
        "65" => (1952, 4032, 3309),
        _ => (2592, 4896, 4627),
    }
}

/// ML-DSA, one parameter set, on rind's FIPS 204 spec: key generation,
/// signing, and verification on ACVP's vectors and Wycheproof's, then key
/// generation from random seeds against rind's, and verification of rind's
/// signatures of random messages and contexts, as signed and with a bit
/// flipped, against rind's verification, on the `part` of `parts` of the
/// cases. rind's signatures are hedged, from randomness no seed reproduces,
/// so the spec verifies them rather than signing again, and signs only
/// vectors. The sampled run spends a quarter of the random budget, as
/// ML-KEM's does.
fn mldsa<P: rind::ml_dsa::ParameterSet>(run: &mut Run, set: &str, part: usize, parts: usize) {
    let (pk_len, sk_len, sig_len) = mldsa_lens(set);
    for (_, t) in part_of(mldsa_acvp(run, "keyGen", set), part, parts) {
        run.check(
            Vector,
            &format!("acvp keyGen #{}", t["tcId"]),
            &["mldsa-keygen", set, &jh(&t, "seed")],
            &format!("{} {}", jh(&t, "pk"), jh(&t, "sk")),
        );
    }
    for (g, t) in part_of(mldsa_acvp(run, "sigGen", set), part, parts) {
        let rnd = match g["deterministic"].as_bool() {
            Some(true) => hex(&[0; 32]),
            _ => jh(&t, "rnd"),
        };
        let sk = jh(&t, "sk");
        let mut words = w(&[&"mldsa-sign".into(), &set.into(), &sk, &rnd]);
        words.extend(mldsa_acvp_message(&g, &t));
        run.check(
            Vector,
            &format!("acvp sigGen #{}", t["tcId"]),
            &r(&words),
            &jh(&t, "signature"),
        );
    }
    for (g, t) in part_of(mldsa_acvp(run, "sigVer", set), part, parts) {
        let (pk, sig) = (jh(&t, "pk"), jh(&t, "signature"));
        // The spec takes keys and signatures only of the set's lengths.
        if pk.len() != 2 * pk_len || sig.len() != 2 * sig_len {
            continue;
        }
        let mut words = w(&[&"mldsa-verify".into(), &set.into(), &pk, &sig]);
        words.extend(mldsa_acvp_message(&g, &t));
        let want = if t["testPassed"].as_bool().unwrap() {
            "1"
        } else {
            "0"
        };
        run.check(
            Vector,
            &format!("acvp sigVer #{}", t["tcId"]),
            &r(&words),
            want,
        );
    }

    // Wycheproof's signing files: a seed's key generation, once for the tests
    // sharing it, then each test's deterministic signature, or hedged with
    // its `rnd`.
    let mut keys = std::collections::HashMap::new();
    for seeded in [true, false] {
        let file = match seeded {
            true => format!("mldsa_{set}_sign_seed_test"),
            false => format!("mldsa_{set}_sign_noseed_test"),
        };
        let cases = wycheproof(run, &file);
        for (g, t) in part_of(run.sample_n(cases, MLDSA_SAMPLE), part, parts) {
            let flags = t["flags"].as_array().unwrap();
            // FIPS 204 signs with any private key of the set's length: the
            // ranges of `s1` and `s2`, which rind checks as it loads a key,
            // are outside it.
            if flags.iter().any(|f| f == "InvalidPrivateKey") {
                continue;
            }
            let label = label(&file, &t);
            // Key generation takes only a 32-byte seed.
            if seeded && jh(&g, "privateSeed").len() != 64 {
                continue;
            }
            let sk = if seeded {
                let seed = jh(&g, "privateSeed");
                if !keys.contains_key(&seed) {
                    let got = run.ask(Vector, &["mldsa-keygen", set, &seed]);
                    let (pk, sk) = got.split_once(' ').unwrap_or((&got, ""));
                    if pk != jh(&g, "publicKey") {
                        run.fail(format!(
                            "{label}: mldsa-keygen\n  spec: {pk}\n  want: {}",
                            jh(&g, "publicKey")
                        ));
                    }
                    keys.insert(seed.clone(), sk.to_owned());
                }
                keys[&seed].clone()
            } else {
                jh(&g, "privateKey")
            };
            if sk.len() != 2 * sk_len {
                continue;
            }
            let rnd = t.get("rnd").map_or(hex(&[0; 32]), |_| jh(&t, "rnd"));
            let mut words = w(&[&"mldsa-sign".into(), &set.into(), &sk, &rnd]);
            words.extend(mldsa_wycheproof_message(&t));
            // An invalid test here has a context too long to sign with.
            let want = if valid(&t) {
                jh(&t, "sig")
            } else {
                "none".into()
            };
            run.check(Vector, &label, &r(&words), &want);
        }
    }
    let file = format!("mldsa_{set}_verify_test");
    let cases = wycheproof(run, &file);
    for (g, t) in part_of(run.sample_n(cases, MLDSA_SAMPLE), part, parts) {
        let (pk, sig) = (jh(&g, "publicKey"), jh(&t, "sig"));
        if pk.len() != 2 * pk_len || sig.len() != 2 * sig_len {
            continue;
        }
        let ctx = t.get("ctx").map_or("-".into(), |_| jh(&t, "ctx"));
        let words = [
            "mldsa-verify",
            set,
            &pk,
            &sig,
            "external",
            &ctx,
            &jh(&t, "msg"),
        ];
        verdict(run, &label(&file, &t), &words, js(&t, "result"), &[]);
    }

    let random = if run.full {
        run.random
    } else {
        run.random.div_ceil(4)
    };
    for _ in 0..random.div_ceil(parts) {
        mldsa_random::<P>(run, set, false);
    }
}

fn mldsa_random<P: rind::ml_dsa::ParameterSet>(run: &mut Run, set: &str, sign: bool) {
    let seed = run.rng.bytes(32);
    let key = rind::ml_dsa::KeyPair::<P>::from_seed(&seed).unwrap();
    let pk = hex(key.public_key().as_ref());
    let got = run.ask(Rind, &["mldsa-keygen", set, &hex(&seed)]);
    let spec_pk = got.split_once(' ').map_or(got.as_str(), |(pk, _)| pk);
    if spec_pk != pk {
        run.fail(format!(
            "random: mldsa-keygen {set} {}\n  spec: {spec_pk}\n  rind: {pk}",
            hex(&seed)
        ));
    }
    let ctx = run.rng.message(256);
    let msg = run.rng.message(1000);
    let mut spec_sig = None;
    if sign {
        let (_, sk) = got.split_once(' ').expect("missing expanded ML-DSA key");
        let randomness = hex(&run.rng.bytes(32));
        let (ctx_hex, msg_hex) = (hex(&ctx), hex(&msg));
        let words = [
            "mldsa-sign",
            set,
            sk,
            &randomness,
            "external",
            &ctx_hex,
            &msg_hex,
        ];
        let signature = run.ask(Rind, &words);
        let hex_reply = !signature.is_empty() && signature.bytes().all(|b| b.is_ascii_hexdigit());
        if hex_reply
            && key
                .public_key()
                .verify(&ctx, &msg, &unhex(&signature))
                .is_ok()
        {
            spec_sig = Some(unhex(&signature));
        } else {
            run.fail(format!(
                "random: {}
  spec: {signature}
  rind refuses the spec's ML-DSA-{set} signature",
                trim(&words)
            ));
        }
    }
    // rind signs hedged, from the system source: the fuzzer checks the
    // spec's signature, which rind verified above, so a crash reproduces
    // from the saved input.
    let (sig, whose): (Vec<u8>, &str) = match spec_sig {
        Some(sig) if run.fuzzing() => (sig, "the spec's"),
        _ => (key.sign(&ctx, &msg).unwrap().as_ref().to_vec(), "its own"),
    };
    let mut bad = sig.as_slice().to_vec();
    let at = run.rng.below(bad.len());
    bad[at] ^= 1 << run.rng.below(8);
    // The spec must accept rind's signature, and match rind's verdict on
    // the copy with a bit flipped.
    if key.public_key().verify(&ctx, &msg, sig.as_slice()).is_err() {
        run.fail(format!(
            "random: rind refused {whose} ML-DSA-{set} signature"
        ));
    }
    let bad_want = match key.public_key().verify(&ctx, &msg, &bad) {
        Ok(()) => "1",
        Err(_) => "0",
    };
    for (s, want) in [(sig.as_slice(), "1"), (&bad[..], bad_want)] {
        run.check(
            Rind,
            "random",
            &[
                "mldsa-verify",
                set,
                &pk,
                &hex(s),
                "external",
                &hex(&ctx),
                &hex(&msg),
            ],
            want,
        );
    }
}

/// The cases of an ACVP SLH-DSA file, `op` its `keyGen`, `sigGen`, or
/// `sigVer`, for the parameter set `set` and, unless `None`, the signature
/// interface `internal` or `external`.
fn slhdsa_acvp(run: &mut Run, op: &str, set: &str, interface: Option<&str>) -> Vec<(Value, Value)> {
    let name = format!("SLH-DSA-{op}-FIPS205");
    run.source(&format!("acvp/{name}"));
    let path = run.path(&format!("../acvp/{name}.json"));
    let text = read_vector_string(&path);
    let json: Value = serde_json::from_str(&text).unwrap();
    let mut out = Vec::new();
    for group in json["testGroups"].as_array().unwrap() {
        // `admin/sync-acvp`'s filters are the only place a group is skipped:
        // a HashSLH-DSA, deterministic, or unknown interface group fails here.
        if op != "keyGen" {
            match (js(group, "signatureInterface"), js(group, "preHash")) {
                ("internal", "none") | ("external", "pure") => {}
                other => panic!("spec-tests: {name}: unexpected group {other:?}"),
            }
        }
        if op == "sigGen" {
            assert_eq!(
                group["deterministic"].as_bool(),
                Some(false),
                "spec-tests: {name}: unexpected deterministic group"
            );
        }
        if js(group, "parameterSet") != set
            || interface.is_some_and(|i| js(group, "signatureInterface") != i)
        {
            continue;
        }
        let mut g = group.clone();
        g.as_object_mut().unwrap().remove("tests");
        for test in group["tests"].as_array().unwrap() {
            out.push((g.clone(), test.clone()));
        }
    }
    assert!(!out.is_empty(), "spec-tests: no {op} cases for {set}");
    out
}

/// A request's context: `-`, which the server reads as none, under the
/// internal interface, which takes none.
fn slhdsa_context(interface: &str, t: &Value) -> String {
    match interface {
        "internal" => "-".to_owned(),
        _ => jh(t, "context"),
    }
}

/// SLH-DSA's parameter set `set`, FIPS 205's name for `P`: key generation,
/// signing, and verification on ACVP's vectors, and against rind on random
/// inputs. The spec hashes 1,000 to 2,000 times a second, so an `f` set's
/// signature, of 100,000 to 330,000 hashes, takes one to six minutes, an `s`
/// set's key, about 300,000, three to six minutes, and its signature, over
/// 2,000,000, more than a run can spend. The twelve sets are one group, a
/// runner's work in the weekly run. Without `full`, an `f` set runs one
/// vector of each of key generation and signing, but for the 256-bit sets,
/// which sign none, and an `s` set none, and every set two of verification
/// under each interface, one passing and one failing; with it, an `f` set runs
/// every key generation vector and one signature, the 128-bit sets one under
/// each interface, and an `s` set one key generation vector, and every set
/// every verification vector. Each set signs at random only where it signed a
/// vector, and makes a key at random only where it ran a key generation
/// vector: one of each, whatever the random count, since one costs as much as
/// a vector. The `s` sets' signing runs the algorithms the `f` sets' runs,
/// with their parameters, which their key generation and verification vectors
/// check.
fn slhdsa<P: rind::slh_dsa::ParameterSet>(run: &mut Run, set: &str) {
    use rind::slh_dsa::{KeyPair, PublicKey};
    if run.fuzzing() {
        return slhdsa_fuzz::<P>(run, set);
    }
    let fast = set.ends_with('f');
    let n = match &set[set.len() - 4..set.len() - 1] {
        "128" => 16,
        "192" => 24,
        _ => 32,
    };
    let random = run.random.min(1);

    let keygen = if fast || run.full {
        let cases = slhdsa_acvp(run, "keyGen", set, None);
        match fast {
            true => run.sample_n(cases, 1),
            false => cases.into_iter().take(1).collect(),
        }
    } else {
        Vec::new()
    };
    let ran_keygen = !keygen.is_empty();
    for (_, t) in keygen {
        run.check(
            Vector,
            &label(&format!("SLH-DSA-keyGen {set}"), &t),
            &[
                "slhdsa-keygen",
                set,
                &jh(&t, "skSeed"),
                &jh(&t, "skPrf"),
                &jh(&t, "pkSeed"),
            ],
            &format!("{} {}", jh(&t, "sk"), jh(&t, "pk")),
        );
    }

    // Without `full`, the 256-bit sets, whose signatures take the longest,
    // sign nothing: the 192-bit sets run the same SHA-512 hashes.
    let sign = fast && (run.full || !set.contains("256"));
    if sign {
        for interface in ["external", "internal"] {
            // The external interface signs through the internal one, which
            // the 128-bit sets alone also sign under with `full`.
            if interface == "internal" && !(run.full && set.contains("128")) {
                continue;
            }
            let cases = slhdsa_acvp(run, "sigGen", set, Some(interface));
            for (_, t) in cases.into_iter().take(1) {
                let context = slhdsa_context(interface, &t);
                run.check(
                    Vector,
                    &label(&format!("SLH-DSA-sigGen {set} {interface}"), &t),
                    &[
                        "slhdsa-sign",
                        set,
                        interface,
                        &jh(&t, "sk"),
                        &jh(&t, "message"),
                        &context,
                        &jh(&t, "additionalRandomness"),
                    ],
                    &jh(&t, "signature"),
                );
            }
        }
    }

    for interface in ["external", "internal"] {
        let cases = slhdsa_acvp(run, "sigVer", set, Some(interface));
        // Without `full`, a passing case and a failing one.
        let cases = if run.full {
            cases
        } else {
            let pass = cases.iter().find(|(_, t)| t["testPassed"] == true).cloned();
            let fail = cases
                .iter()
                .find(|(_, t)| t["testPassed"] == false)
                .cloned();
            pass.into_iter().chain(fail).collect()
        };
        for (_, t) in cases {
            let context = slhdsa_context(interface, &t);
            let want = if t["testPassed"] == true { "1" } else { "0" };
            run.check(
                Vector,
                &format!(
                    "{} ({})",
                    label(&format!("SLH-DSA-sigVer {set} {interface}"), &t),
                    js(&t, "reason")
                ),
                &[
                    "slhdsa-verify",
                    set,
                    interface,
                    &jh(&t, "pk"),
                    &jh(&t, "message"),
                    &context,
                    &jh(&t, "signature"),
                ],
                want,
            );
        }
    }

    for _ in 0..random {
        let key = KeyPair::<P>::generate().unwrap();
        let pkcs8 = key.to_pkcs8();
        // RFC 9909's private key, FIPS 205's encoding, ends the PKCS#8 v1.
        let der = pkcs8.as_ref();
        let sk = &der[der.len() - 4 * n..];
        let pk = key.public_key().as_ref();
        if ran_keygen {
            run.check(
                Rind,
                "random",
                &[
                    "slhdsa-keygen",
                    set,
                    &hex(&sk[..n]),
                    &hex(&sk[n..2 * n]),
                    &hex(&sk[2 * n..3 * n]),
                ],
                &format!("{} {}", hex(sk), hex(pk)),
            );
        }

        // `message` draws below its bound, so 256 reaches the 255-byte maximum.
        let context = run.rng.message(256);
        let message = run.rng.message(256);
        let signature = key.sign(&context, &message).unwrap();
        let words = [
            "slhdsa-verify",
            set,
            "external",
            &hex(pk),
            &hex(&message),
            &hex(&context),
            &hex(signature.as_ref()),
        ];
        run.check(Rind, "random", &words, "1");
        let mut bad = signature.as_ref().to_vec();
        let at = run.rng.below(bad.len());
        bad[at] ^= 1 << run.rng.below(8);
        let words = [
            "slhdsa-verify",
            set,
            "external",
            &hex(pk),
            &hex(&message),
            &hex(&context),
            &hex(&bad),
        ];
        run.check(Rind, "random (changed signature)", &words, "0");
        // A public key with a byte past `PK.seed || PK.root`, which rind refuses.
        let extended = [pk, &[0]].concat();
        assert!(PublicKey::<P>::new(&extended).is_err());
        let words = [
            "slhdsa-verify",
            set,
            "external",
            &hex(&extended),
            &hex(&message),
            &hex(&context),
            &hex(signature.as_ref()),
        ];
        run.check(Rind, "random (extended key)", &words, "0");

        if sign {
            let addrnd = run.rng.bytes(n);
            let words = [
                "slhdsa-sign",
                set,
                "external",
                &hex(sk),
                &hex(&message),
                &hex(&context),
                &hex(&addrnd),
            ];
            let got = run.ask(Rind, &words);
            let public = PublicKey::<P>::new(pk).unwrap();
            if public.verify(&context, &message, &unhex(&got)).is_err() {
                run.fail(format!(
                    "random: {}\n  spec: {got}\n  rind refuses it",
                    trim(&words)
                ));
            }
        }
    }
}

/// Signing one message in Lean can take minutes. Replay a published signature
/// or mutate its inputs so corpus replay only pays for verification.
fn slhdsa_fuzz<P: rind::slh_dsa::ParameterSet>(run: &mut Run, set: &str) {
    static VECTORS: std::sync::OnceLock<Value> = std::sync::OnceLock::new();
    let vectors = VECTORS.get_or_init(|| {
        let path = run.path("../acvp/SLH-DSA-sigVer-FIPS205.json");
        serde_json::from_slice(&read_vector_bytes(&path)).unwrap()
    });
    let group = vectors["testGroups"]
        .as_array()
        .unwrap()
        .iter()
        .find(|g| {
            g["parameterSet"] == set
                && g["signatureInterface"] == "external"
                && g["preHash"] == "pure"
        })
        .unwrap();
    let tests = group["tests"].as_array().unwrap();
    let t = &tests[run.rng.below(tests.len())];
    let mut pk = unhex(js(t, "pk"));
    let mut ctx = unhex(js(t, "context"));
    let mut msg = unhex(js(t, "message"));
    let mut sig = unhex(js(t, "signature"));
    match run.rng.below(5) {
        0 => {}
        1 => ctx = run.rng.message(257),
        2 => msg = run.rng.message(1024),
        choice => {
            let bytes = if choice == 3 { &mut pk } else { &mut sig };
            let at = run.rng.below(bytes.len());
            bytes[at] ^= 1 << run.rng.below(8);
        }
    }
    let valid = rind::slh_dsa::PublicKey::<P>::new(&pk)
        .and_then(|key| key.verify(&ctx, &msg, &sig))
        .is_ok();
    run.check(
        Rind,
        "ACVP verification",
        &[
            "slhdsa-verify",
            set,
            "external",
            &hex(&pk),
            &hex(&msg),
            &hex(&ctx),
            &hex(&sig),
        ],
        if valid { "1" } else { "0" },
    );
}

/// The operations `fuzz_case` selects among, by its first byte modulo this.
pub const FUZZ_OPERATIONS: u8 = 43;

/// Keeps the vector driver's comparisons and the fuzzer on the same paths.
pub(crate) fn fuzz_case(run: &mut Run, selector: u8) {
    use rind::{digest, kem, key_wrap::Mode, ml_dsa};
    let operation = selector % FUZZ_OPERATIONS;
    match operation {
        0..=3 => {
            let (_, op, alg) = SHA2[usize::from(operation)];
            random_digests(run, &[(op, alg)]);
        }
        4 => random_digests(
            run,
            &[
                ("sha1", &digest::legacy::SHA1),
                ("md5", &digest::legacy::MD5),
            ],
        ),
        5 => {
            let algs: Vec<_> = SHA3.iter().map(|&(_, op, alg)| (op, alg)).collect();
            random_digests(run, &algs);
            // The SymCrypt sponge, which the vector driver runs on vectors
            // only (`NO_RANDOM`), on the same message as SHA3-256.
            let (_, _, alg) = SHA3.iter().find(|(_, op, _)| *op == "sha3_256").unwrap();
            let m = run.rng.message(1000);
            let want = hex(digest::digest(alg, &m).as_ref());
            run.check(Rind, "random", &["sha3_256-symcrypt", &hex(&m)], &want);
        }
        6 => shake_random(run),
        7 => macs_random(run),
        8 => {
            for op in HASHES {
                hkdf_random(run, op);
            }
        }
        9 => {
            let op = HASHES[run.rng.below(HASHES.len())];
            pbkdf2_random(run, op);
        }
        10 => chacha_random(run),
        11 => hp_chacha_random(run),
        12 => aes_random(run),
        13 => hp_aes_random(run),
        14 => gcm_random(run),
        15 => ctr_random(run),
        16 => cbc_random(run),
        17 => wrap_random(run, "aes-kw-wrap", "aes-kw-unwrap", Mode::Kw),
        18 => wrap_random(run, "aes-kwp-wrap", "aes-kwp-unwrap", Mode::Kwp),
        19 => nist_random(run),
        20 => ecdsa_random(run),
        21 => rfc6979_random(run),
        22 => x25519_random(run),
        23 => {
            ed25519_random(run);
            ed25519_small_random(run);
        }
        24 => {
            // Published test keys keep a fuzz iteration independent of RSA key generation.
            static KEYS: std::sync::LazyLock<[rind::rsa::KeyPair; 2]> =
                std::sync::LazyLock::new(|| {
                    [
                        include_bytes!("../../../rind/src/high/rsa/rsa2048.pkcs8.der").as_slice(),
                        include_bytes!("../../../rind/src/high/rsa/rsa3072.pkcs8.der").as_slice(),
                    ]
                    .map(|der| rind::rsa::KeyPair::from_pkcs8(der).unwrap())
                });
            rsa_random(run, &KEYS);
        }
        25 => mlkem_random::<kem::MlKem512>(run, "512"),
        26 => mlkem_random::<kem::MlKem768>(run, "768"),
        27 => mlkem_random::<kem::MlKem1024>(run, "1024"),
        28 => xwing_random(run),
        29 => mldsa_random::<ml_dsa::MlDsa44>(run, "44", true),
        30 => mldsa_random::<ml_dsa::MlDsa65>(run, "65", true),
        31 => mldsa_random::<ml_dsa::MlDsa87>(run, "87", true),
        32 => {
            let mut sets = SECTIONS.iter().filter(|(_, group, _)| *group == "slhdsa");
            let index = run.rng.below(sets.clone().count());
            let (_, _, check) = sets.nth(index).unwrap();
            check(run);
        }
        33 => crate::core_models::random(run),
        34 => {
            hpke::random(run, false);
            hpke::random(run, true);
        }
        35 => chacha_parts_random(run),
        36 => clmul_random(run),
        37 => shuffle_random(run),
        38 => layout_random(run),
        39 => gcm_stream_random(run),
        40 => nohw_cbc_random(run),
        41 => argon::random(run),
        _ => mcu_random(run),
    }
}

fn layout(run: &mut Run) {
    for bit in 0..128 {
        let block = 1u128 << bit;
        layout_case(run, Vector, block.to_le_bytes(), (!block).to_le_bytes());
    }
    for _ in 0..run.random {
        layout_random(run);
    }
}

fn layout_random(run: &mut Run) {
    let block = run.rng.bytes(16).try_into().unwrap();
    let mask = run.rng.bytes(16).try_into().unwrap();
    layout_case(run, Rind, block, mask);
}

fn layout_case(run: &mut Run, from: crate::From, block: [u8; 16], mask: [u8; 16]) {
    let block = hex(&block);
    let mask = hex(&mask);
    run.check(
        from,
        "layout",
        &["aes-layout", &block, &mask],
        &format!("{block} {mask} {mask}"),
    );
}

/// Cross every selector with every byte position, including the lane boundaries.
fn shuffle(run: &mut Run) {
    let table = std::array::from_fn(|i| i as u8 + 1);
    for offset in 0..=u8::MAX {
        let indices = std::array::from_fn(|i| offset.wrapping_add(i as u8));
        shuffle_case(run, Vector, table, indices);
    }
    for _ in 0..run.random {
        shuffle_random(run);
    }
}

fn shuffle_random(run: &mut Run) {
    let mut block = || run.rng.bytes(64).try_into().unwrap();
    let table = block();
    let indices = block();
    shuffle_case(run, Rind, table, indices);
}

fn shuffle_case(run: &mut Run, from: crate::From, table: [u8; 64], indices: [u8; 64]) {
    // PSHUFB ignores bits 4–6 and selects within each 128-bit lane.
    let mut shuffled = [0; 64];
    for (i, &index) in indices.iter().enumerate() {
        if index < 128 {
            shuffled[i] = table[(i & !15) + usize::from(index & 15)];
        }
    }
    for (op, n) in [("pshufb", 16), ("vpshufb256", 32), ("vpshufb512", 64)] {
        run.check(
            from,
            "shuffle",
            &[op, &hex(&table[..n]), &hex(&indices[..n])],
            &hex(&shuffled[..n]),
        );
    }
}

/// Exercise the same polynomial product through both intrinsic interfaces.
fn clmul(run: &mut Run) {
    for imm in 0..=u8::MAX {
        clmul_case(run, Vector, imm, [1, 1 << 63], [3, u64::MAX]);
    }
    clmul_case(run, Vector, 0, [0; 2], [u64::MAX; 2]);
    for _ in 0..run.random {
        clmul_random(run);
    }
}

fn clmul_random(run: &mut Run) {
    let imm = run.rng.u64() as u8;
    let a = [run.rng.u64(), run.rng.u64()];
    let b = [run.rng.u64(), run.rng.u64()];
    clmul_case(run, Rind, imm, a, b);
}

fn clmul_case(run: &mut Run, from: crate::From, imm: u8, a: [u64; 2], b: [u64; 2]) {
    let x = a[usize::from(imm & 1)];
    let y = b[usize::from((imm >> 4) & 1)];
    // Sum the monomials of x times y in GF(2)[t].
    let mut bits = x;
    let mut product = 0u128;
    while bits != 0 {
        product ^= u128::from(y) << bits.trailing_zeros();
        bits &= bits - 1;
    }
    let want = hex(&product.to_le_bytes());
    let lanes = |v: [u64; 2]| hex(v.map(u64::to_le_bytes).as_flattened());
    run.check(
        from,
        "clmul",
        &["pclmulqdq", &imm.to_string(), &lanes(a), &lanes(b)],
        &want,
    );
    run.check(
        from,
        "clmul",
        &["pmull", &hex(&x.to_le_bytes()), &hex(&y.to_le_bytes())],
        &want,
    );
}

fn shake_random(run: &mut Run) {
    use shake::{ExtendableOutput, Update};
    let msg = run.rng.message(400);
    let len = run.rng.below(300);
    let mut out = vec![0; len];
    let mut h = shake::Shake128::default();
    h.update(&msg);
    h.finalize_xof_into(&mut out);
    for op in ["shake128", "shake128-symcrypt"] {
        run.check(
            Rind,
            "random",
            &[op, &hex(&msg), &len.to_string()],
            &hex(&out),
        );
    }
    let mut h = shake::Shake256::default();
    h.update(&msg);
    h.finalize_xof_into(&mut out);
    run.check(
        Rind,
        "random",
        &["shake256", &hex(&msg), &len.to_string()],
        &hex(&out),
    );
}

fn ed25519_small_random(run: &mut Run) {
    run.check(Rind, "small order", &["ed25519-small-order"], "1");
    let mut key = run.rng.bytes(32);
    if run.rng.below(2) == 0 {
        // Hit the small-order encoding of the identity with either sign bit.
        key.fill(0);
        key[0] = 1;
        key[31] = (run.rng.u64() as u8) & 0x80;
    }
    let small = matches!(
        rind::ed25519::PublicKey::new(&key),
        Err(rind::Error::KeyRejected(ref e)) if e.to_string() == "a small-order point"
    );
    run.check(
        Rind,
        "random",
        &["ed25519-small-key", &hex(&key)],
        if small { "1" } else { "0" },
    );
}

fn chacha_parts_random(run: &mut Run) {
    use rind::aead::{CHACHA20_POLY1305, Key, Nonce};

    let k: [u8; 32] = run.rng.bytes(32).try_into().unwrap();
    let aad = run.rng.message(400);
    let msg = run.rng.message(400);
    let (nonce, ciphertext) = xchacha_seal(run, &k, &aad, &msg);

    // XChaCha's nonce prefix derives the subkey. Sealing with that subkey
    // and the nonce suffix must reproduce rind's XChaCha ciphertext and tag.
    let nonce = nonce.as_slice();
    let subkey = run.ask(Rind, &["hchacha20", &hex(&k), &hex(&nonce[..16])]);
    let mut short_nonce = [0; 12];
    short_nonce[4..].copy_from_slice(&nonce[16..]);
    let mut body = msg;
    let tag = Key::new(&CHACHA20_POLY1305, &unhex(&subkey))
        .unwrap()
        .seal_in_place_separate_tag(Nonce::assume_unique_for_key(short_nonce), &aad, &mut body)
        .unwrap();
    assert_eq!([body.as_slice(), tag.as_ref()].concat(), ciphertext);

    // RFC 8439 puts the Poly1305 key at counter zero and authenticates
    // the padded AAD followed by the two lengths when the plaintext is empty.
    let mut one_time_key = [0; 32];
    rind::cipher::ChaCha20::new(&k)
        .apply_keystream(&short_nonce, 0, &mut one_time_key)
        .unwrap();
    let tag = Key::new(&CHACHA20_POLY1305, &k)
        .unwrap()
        .seal_in_place_separate_tag(Nonce::assume_unique_for_key(short_nonce), &aad, &mut [])
        .unwrap();
    let mut transcript = aad.clone();
    transcript.resize(aad.len().next_multiple_of(16), 0);
    transcript.extend_from_slice(&(aad.len() as u64).to_le_bytes());
    transcript.extend_from_slice(&0u64.to_le_bytes());
    for op in ["poly1305", "poly1305-s2n"] {
        run.check(
            Rind,
            "random",
            &[op, &hex(&one_time_key), &hex(&transcript)],
            &hex(tag.as_ref()),
        );
    }
}
