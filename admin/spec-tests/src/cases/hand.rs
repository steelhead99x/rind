//! rind's hand-modelled Rust against its Lean models (`proofs/docs/hand-models.md`):
//! each case makes the same calls on both and compares every result, error, and
//! buffer a call may write.
use std::num::NonZeroU32;
use std::panic::AssertUnwindSafe;
use std::sync::LazyLock;

use rind::aead::gcm::{self, TagLength};
use rind::{Error, agreement, digest, ecdsa, ed25519, hkdf, hmac, pbkdf2, rsa};

use super::{HASHES, Rind, Run, Vector, js, unhex, wycheproof, xchacha_seal};
use crate::{hex, low};

/// What a buffer no call has written holds.
const UNWRITTEN: u8 = 0xa5;

/// A request, its fixed inputs and one random one.
pub(super) type Case = (&'static str, fn(&mut Run), fn(&mut Run));

pub(super) const CASES: &[Case] = &[
    ("digest-model", digests, digest_random),
    ("hmac-model", hmacs, hmac_random),
    ("hkdf-model", hkdfs, hkdf_random),
    ("pbkdf2-model", pbkdf2s, pbkdf2_random),
    ("hp-model", masks, mask_random),
    ("ct-compare-bytes", compares, compare_random),
    ("ct-compare-16", compares16, compare16_random),
    ("reuse-cache", caches, cache_random),
    ("argon2-model", argon2s, argon2_random),
    ("aead-model", aeads, aead_random),
    ("gcm-model", gcms, gcm_random),
    ("xchacha-model", xchachas, xchacha_random),
    ("rsa-model", rsas, rsa_random),
    ("der-model", ders, der_random),
];

/// The section that runs `name`.
pub(super) fn run(run: &mut Run, name: &str) {
    let (_, fixed, random) = CASES.iter().find(|(case, ..)| *case == name).unwrap();
    fixed(run);
    for _ in 0..run.random {
        random(run);
    }
}

/// An error as the servers answer it: the names its `Debug` nests, but for the
/// newtype the translation unwraps.
fn error(e: Error) -> String {
    let debug = format!("{e:?}").replace("KeyRejected(KeyRejected(", "KeyRejected(");
    let names: Vec<_> = debug.split(['(', ')']).filter(|s| !s.is_empty()).collect();
    hex(names.join("/").as_bytes())
}

fn outcome<T>(result: Result<T, Error>, show: impl FnOnce(T) -> String) -> String {
    match result {
        Ok(value) => format!("1 {}", show(value)),
        Err(e) => format!("0 {}", error(e)),
    }
}

fn verdict(result: Result<(), Error>) -> String {
    match result {
        Ok(()) => "1".into(),
        Err(e) => format!("0 {}", error(e)),
    }
}

fn check(run: &mut Run, from: crate::From, words: &[&str], answers: &[String]) {
    let label = match from {
        Vector => "fixed",
        Rind => "random",
    };
    run.check(from, label, words, &answers.join(" "));
}

/// `n` bytes no two of which nearby are equal.
fn ramp(n: usize) -> Vec<u8> {
    (0..n).map(|i| (i * 7 + 1) as u8).collect()
}

/// Bytes whose length is often next to a multiple of a hash's block.
fn piece(run: &mut Run) -> Vec<u8> {
    let near = [64, 72, 104, 128, 136][run.rng.below(5)] * run.rng.below(3);
    let n = match run.rng.below(4) {
        0 => run.rng.below(4),
        1 => run.rng.below(400),
        _ => (near + run.rng.below(3)).saturating_sub(1),
    };
    run.rng.bytes(n)
}

fn pieces(run: &mut Run) -> Vec<Vec<u8>> {
    (0..run.rng.below(4)).map(|_| piece(run)).collect()
}

/// `good` as it is, or wrong in one of the ways a caller may send it.
fn mangle(run: &mut Run, mut good: Vec<u8>) -> Vec<u8> {
    match run.rng.below(6) {
        0..=2 => good,
        3 => {
            good.truncate(run.rng.below(good.len() + 1));
            good
        }
        4 => {
            let extra = 1 + run.rng.below(20);
            good.extend(run.rng.bytes(extra));
            good
        }
        _ => {
            // At either end most of the time, where a length one off shows.
            if let Some(last) = good.len().checked_sub(1) {
                let at = [0, last, run.rng.below(good.len())][run.rng.below(3)];
                good[at] ^= 1 << run.rng.below(8);
            }
            good
        }
    }
}

// ## Digests

const DIGESTS: [(&str, &digest::Algorithm, usize); 9] = [
    ("md5", &digest::legacy::MD5, 64),
    ("sha1", &digest::legacy::SHA1, 64),
    ("sha256", &digest::SHA256, 64),
    ("sha384", &digest::SHA384, 128),
    ("sha512", &digest::SHA512, 128),
    ("sha512_256", &digest::SHA512_256, 128),
    ("sha3_256", &digest::SHA3_256, 136),
    ("sha3_384", &digest::SHA3_384, 104),
    ("sha3_512", &digest::SHA3_512, 72),
];

fn digest_case(
    run: &mut Run,
    from: crate::From,
    (name, algorithm, _): (&str, &'static digest::Algorithm, usize),
    head: &[u8],
    tail: &[Vec<u8>],
) {
    let mut context = digest::Context::new(algorithm);
    context.update(head);
    tail.iter().for_each(|piece| context.update(piece));
    let all = context.finish_reset();
    tail.iter().for_each(|piece| context.update(piece));
    let answers = [digest::digest(algorithm, head), all, context.finish()].map(|d| hex(d.as_ref()));
    let mut words = vec!["digest-model".to_owned(), name.to_owned(), hex(head)];
    words.extend(tail.iter().map(|piece| hex(piece)));
    check(run, from, &super::r(&words), &answers);
}

fn digests(run: &mut Run) {
    for alg in DIGESTS {
        let block = alg.2;
        for head in [0, 1, block - 1, block, block + 1, 3 * block] {
            digest_case(run, Vector, alg, &ramp(head), &[]);
        }
        // An update of nothing starts a context, which no later one may undo.
        digest_case(
            run,
            Vector,
            alg,
            &[],
            &[vec![], ramp(5), vec![], ramp(block)],
        );
        digest_case(
            run,
            Vector,
            alg,
            &ramp(block / 2),
            &[ramp(block / 2), ramp(1)],
        );
    }
}

fn digest_random(run: &mut Run) {
    let alg = DIGESTS[run.rng.below(DIGESTS.len())];
    let (head, tail) = (piece(run), pieces(run));
    digest_case(run, Rind, alg, &head, &tail);
}

// ## HMAC

fn hmac_case(
    run: &mut Run,
    from: crate::From,
    op: &str,
    key: &[u8],
    tag: &[u8],
    head: &[u8],
    tail: &[Vec<u8>],
) {
    let signing = hmac::Key::new(super::hmac_alg(op), key);
    let mut context = hmac::Context::with_key(&signing);
    context.update(head);
    tail.iter().for_each(|piece| context.update(piece));
    let mut copy = context.clone();
    let all = context.sign_reset();
    tail.iter().for_each(|piece| context.update(piece));
    tail.iter().for_each(|piece| copy.update(piece));
    let mut answers = vec![verdict(hmac::verify(&signing, head, tag))];
    answers.extend(
        [hmac::sign(&signing, head), all, context.sign(), copy.sign()].map(|t| hex(t.as_ref())),
    );
    let mut words = vec!["hmac-model".to_owned(), op.to_owned()];
    words.extend([key, tag, head].map(hex));
    words.extend(tail.iter().map(|piece| hex(piece)));
    check(run, from, &super::r(&words), &answers);
}

fn hmacs(run: &mut Run) {
    for &op in HASHES {
        let block = if matches!(op, "sha384" | "sha512") {
            128
        } else {
            64
        };
        for len in [0, 1, block - 1, block, block + 1, 3 * block] {
            let key = ramp(len);
            let tag = hmac::sign(&hmac::Key::new(super::hmac_alg(op), &key), &ramp(len));
            let good = tag.as_ref().to_vec();
            let mut last = good.clone();
            *last.last_mut().unwrap() ^= 0x80;
            let longer = [good.as_slice(), &[0]].concat();
            for tag in [&good[..], &last, &longer, &good[..good.len() - 1], &[]] {
                hmac_case(
                    run,
                    Vector,
                    op,
                    &key,
                    tag,
                    &ramp(len),
                    &[vec![], ramp(block)],
                );
            }
        }
    }
}

fn hmac_random(run: &mut Run) {
    let op = HASHES[run.rng.below(HASHES.len())];
    let (key, head, tail) = (piece(run), piece(run), pieces(run));
    let tag = hmac::sign(&hmac::Key::new(super::hmac_alg(op), &key), &head);
    let tag = mangle(run, tag.as_ref().to_vec());
    hmac_case(run, Rind, op, &key, &tag, &head, &tail);
}

// ## HKDF

const HKDFS: [(&str, &hkdf::Algorithm, usize); 4] = [
    ("sha1", &hkdf::legacy::HKDF_SHA1, 20),
    ("sha256", &hkdf::HKDF_SHA256, 32),
    ("sha384", &hkdf::HKDF_SHA384, 48),
    ("sha512", &hkdf::HKDF_SHA512, 64),
];

fn hkdf_case(
    run: &mut Run,
    from: crate::From,
    (op, algorithm, _): (&str, &'static hkdf::Algorithm, usize),
    [salt, ikm]: [&[u8]; 2],
    len: usize,
    sample: [u8; 16],
    info: &[Vec<u8>],
) {
    let prk = hkdf::Salt::new(algorithm, salt).extract(ikm);
    let parts: Vec<&[u8]> = info.iter().map(Vec::as_slice).collect();
    let mut out = vec![UNWRITTEN; len];
    let filled = verdict(prk.fill(&parts, &mut out));
    let mask = prk
        .expand(&parts, &rind::aead::quic::CHACHA20)
        .mask(&sample);
    let mut words = vec!["hkdf-model".to_owned(), op.to_owned()];
    words.extend([hex(salt), hex(ikm), len.to_string(), hex(&sample)]);
    words.extend(info.iter().map(|part| hex(part)));
    check(
        run,
        from,
        &super::r(&words),
        &[filled, hex(&out), hex(&mask)],
    );
}

fn hkdfs(run: &mut Run) {
    let sample = ramp(16).try_into().unwrap();
    for alg in HKDFS {
        let n = alg.2;
        // The counter's last value is 255, past which RFC 5869 has no block. The
        // model's time grows with the cube of the length, so only SHA-1 fills it.
        let lens = [0, 1, n - 1, n, n + 1, 3 * n, 255 * n + 1];
        let longest = [255 * n - 1, 255 * n];
        for len in lens
            .into_iter()
            .chain(longest)
            .filter(|&len| len <= 5100 || len > 255 * n)
        {
            hkdf_case(
                run,
                Vector,
                alg,
                [&ramp(3), &ramp(22)],
                len,
                sample,
                &[ramp(10)],
            );
        }
        for info in [&[][..], &[vec![]], &[ramp(1), vec![], ramp(70)]] {
            hkdf_case(run, Vector, alg, [&[], &[]], 2 * n, sample, info);
        }
    }
}

fn hkdf_random(run: &mut Run) {
    let alg = HKDFS[run.rng.below(HKDFS.len())];
    let (salt, ikm, info) = (piece(run), piece(run), pieces(run));
    let n = alg.2;
    let len = match run.rng.below(16) {
        0 => 255 * n + 1 - if n == 20 { run.rng.below(3) } else { 0 },
        1..=7 => (n * (1 + run.rng.below(4))) - 1 + run.rng.below(3),
        _ => run.rng.below(300),
    };
    let sample = run.rng.bytes(16).try_into().unwrap();
    hkdf_case(run, Rind, alg, [&salt, &ikm], len, sample, &info);
}

// ## PBKDF2

const PBKDF2S: [(&str, &pbkdf2::Algorithm, usize); 4] = [
    ("sha1", &pbkdf2::legacy::PBKDF2_HMAC_SHA1, 20),
    ("sha256", &pbkdf2::PBKDF2_HMAC_SHA256, 32),
    ("sha384", &pbkdf2::PBKDF2_HMAC_SHA384, 48),
    ("sha512", &pbkdf2::PBKDF2_HMAC_SHA512, 64),
];

/// `len` derived bytes, and a check of `tag` or, without one, of those bytes.
fn pbkdf2_case(
    run: &mut Run,
    from: crate::From,
    (op, algorithm, _): (&str, &'static pbkdf2::Algorithm, usize),
    iterations: u32,
    [password, salt]: [&[u8]; 2],
    len: usize,
    tag: impl FnOnce(&mut Run, Vec<u8>) -> Vec<u8>,
) {
    let secret = pbkdf2::Secret::new(algorithm, password);
    let rounds = NonZeroU32::new(iterations).unwrap();
    let mut out = vec![UNWRITTEN; len];
    let derived = verdict(secret.derive(rounds, salt, &mut out));
    let tag = tag(run, out.clone());
    let checked = verdict(secret.verify(rounds, salt, &tag));
    let words = [
        "pbkdf2-model",
        op,
        &iterations.to_string(),
        &hex(password),
        &hex(salt),
        &len.to_string(),
        &hex(&tag),
    ];
    check(run, from, &words, &[derived, hex(&out), checked]);
}

fn pbkdf2s(run: &mut Run) {
    for alg in PBKDF2S {
        let n = alg.2;
        for len in [0, 1, n - 1, n, n + 1, 3 * n] {
            for iterations in [1, 2, 3] {
                let inputs = [&ramp(9)[..], &ramp(16)];
                pbkdf2_case(run, Vector, alg, iterations, inputs, len, |_, out| out);
                pbkdf2_case(run, Vector, alg, iterations, inputs, len, |_, mut out| {
                    out.last_mut().into_iter().for_each(|last| *last ^= 1);
                    out
                });
            }
        }
    }
}

fn pbkdf2_random(run: &mut Run) {
    let alg = PBKDF2S[run.rng.below(PBKDF2S.len())];
    let (password, salt) = (piece(run), piece(run));
    let iterations = 1 + run.rng.below(8) as u32;
    let len = run.rng.below(3 * alg.2 + 2);
    pbkdf2_case(run, Rind, alg, iterations, [&password, &salt], len, mangle);
}

// ## QUIC header protection

/// rind's header-protection statics, in the order `PortableCheck.lean` lists
/// its models, with each key's length.
static MASKS: [(&rind::aead::quic::Algorithm, usize); 3] = [
    (&rind::aead::quic::AES_128, 16),
    (&rind::aead::quic::AES_256, 32),
    (&rind::aead::quic::CHACHA20, 32),
];

fn mask_case(run: &mut Run, from: crate::From, algorithm: usize, key: &[u8], sample: [u8; 16]) {
    let words = ["hp-model", &algorithm.to_string(), &hex(key), &hex(&sample)];
    let key = rind::aead::quic::HeaderProtectionKey::new(MASKS[algorithm].0, key);
    let answer = outcome(key, |key| hex(&key.mask(&sample)));
    check(run, from, &words, &[answer]);
}

fn masks(run: &mut Run) {
    for algorithm in 0..MASKS.len() {
        for len in [0, 15, 16, 17, 24, 31, 32, 33] {
            mask_case(run, Vector, algorithm, &ramp(len), [0xff; 16]);
        }
    }
}

fn mask_random(run: &mut Run) {
    let algorithm = run.rng.below(MASKS.len());
    let len = MASKS[algorithm].1;
    let len = [len, len, len, len, len, len, run.rng.below(40)][run.rng.below(7)];
    let key = run.rng.bytes(len);
    let sample = run.rng.bytes(16).try_into().unwrap();
    mask_case(run, Rind, algorithm, &key, sample);
}

// ## The portable compares

fn compare_case(run: &mut Run, from: crate::From, a: &[u8], b: &[u8]) {
    let answer = low::ct_compare_bytes(a, b).to_string();
    check(
        run,
        from,
        &["ct-compare-bytes", &hex(a), &hex(b)],
        &[answer],
    );
}

fn compares(run: &mut Run) {
    for (a, b) in [(0, 0), (0, 5), (5, 0), (5, 5), (5, 9), (9, 5)] {
        compare_case(run, Vector, &ramp(a), &ramp(b));
    }
    for at in 0..9 {
        let mut b = ramp(9);
        b[at] ^= 1 << (at % 8);
        compare_case(run, Vector, &ramp(9), &b);
    }
}

fn compare_random(run: &mut Run) {
    let a = piece(run);
    let b = mangle(run, a.clone());
    compare_case(run, Rind, &a, &b);
}

fn compare16_case(run: &mut Run, from: crate::From, a: [u8; 16], b: [u8; 16]) {
    let answer = low::ct_compare_16(&a, &b).to_string();
    check(run, from, &["ct-compare-16", &hex(&a), &hex(&b)], &[answer]);
}

fn compares16(run: &mut Run) {
    let a = ramp(16).try_into().unwrap();
    compare16_case(run, Vector, a, a);
    compare16_case(run, Vector, a, a.map(|x| !x));
    for bit in 0..128 {
        let mut b = a;
        b[bit / 8] ^= 1 << (bit % 8);
        compare16_case(run, Vector, a, b);
    }
}

fn compare16_random(run: &mut Run) {
    let a: [u8; 16] = run.rng.bytes(16).try_into().unwrap();
    let mut b = a;
    for _ in 0..run.rng.below(4) {
        b[run.rng.below(16)] ^= run.rng.u64() as u8;
    }
    compare16_case(run, Rind, a, b);
}

// ## `ReuseCache`

/// The operations a cache runs: `get_or_build`, `get_or_build_now`, `clone`,
/// then the first two with a build that panics.
const CACHE_OPS: u8 = 5;

/// Runs `ops`, each with the value its build returns, on one cache, whose every
/// state a later operation tells apart.
fn cache_case(run: &mut Run, from: crate::From, ops: &[(u8, u8)]) {
    let mut cache = low::ReuseCache::<u8>::new();
    let mut answers = Vec::new();
    for &(op, value) in ops {
        let build = || if op < 3 { value } else { panic!("build") };
        let answer = match op {
            0 | 3 => crate::core_models::catch(AssertUnwindSafe(|| {
                let value = cache.get_or_build(build);
                value.map_or("none".to_owned(), u8::to_string)
            })),
            1 | 4 => crate::core_models::catch(AssertUnwindSafe(|| {
                cache.get_or_build_now(build).to_string()
            })),
            _ => {
                cache = cache.clone();
                continue;
            }
        };
        answers.push(answer.unwrap_or_else(|_| "-".to_owned()));
    }
    let ops: Vec<u8> = ops.iter().flat_map(|&(op, value)| [op, value]).collect();
    check(run, from, &["reuse-cache", &hex(&ops)], &answers);
}

fn caches(run: &mut Run) {
    // Every sequence of four operations, then both reads of the state it left.
    for sequence in 0..u32::from(CACHE_OPS).pow(4) {
        let mut ops: Vec<(u8, u8)> = (0..4)
            .map(|i| (sequence / u32::from(CACHE_OPS).pow(i) % u32::from(CACHE_OPS)) as u8)
            .zip(1..)
            .collect();
        ops.extend([(0, 5), (0, 6), (1, 7)]);
        cache_case(run, Vector, &ops);
    }
}

fn cache_random(run: &mut Run) {
    let mut ops: Vec<_> = (0..run.rng.below(12))
        .map(|_| {
            (
                run.rng.below(usize::from(CACHE_OPS)) as u8,
                run.rng.u64() as u8,
            )
        })
        .collect();
    ops.push((1, run.rng.u64() as u8));
    cache_case(run, Rind, &ops);
}

// ## Argon2

/// `len` derived bytes, and a check of `tag` of those bytes.
fn argon2_case(
    run: &mut Run,
    from: crate::From,
    [memory, passes, lanes]: [u32; 3],
    [password, salt]: [&[u8]; 2],
    len: usize,
    tag: impl FnOnce(&mut Run, Vec<u8>) -> Vec<u8>,
) {
    let mut out = vec![UNWRITTEN; len];
    let params = rind::argon2::Params::new(rind::argon2::Config {
        memory_kib: memory,
        passes,
        lanes,
    });
    let secret = rind::argon2::Secret::new(password);
    let derived = params.map(|params| verdict(secret.derive(params, salt, &mut out)));
    let tag = tag(run, out.clone());
    let answers = match (derived, params) {
        (Ok(derived), Ok(params)) => {
            vec![
                derived,
                hex(&out),
                verdict(secret.verify(params, salt, &tag)),
            ]
        }
        (Err(e), _) | (_, Err(e)) => vec![format!("0 {}", error(e))],
    };
    let words = [
        "argon2-model",
        &memory.to_string(),
        &passes.to_string(),
        &lanes.to_string(),
        &hex(password),
        &hex(salt),
        &len.to_string(),
        &hex(&tag),
    ];
    check(run, from, &words, &answers);
}

fn argon2s(run: &mut Run) {
    let inputs = [&ramp(5)[..], &ramp(16)];
    // RFC 9106's floors on each cost, and its ceiling on the lanes.
    for params in [
        [0, 1, 1],
        [7, 1, 1],
        [8, 0, 1],
        [8, 1, 0],
        [15, 1, 2],
        [u32::MAX, 1, 1 << 24],
        [8, 1, 1],
        [11, 1, 1],
        [12, 2, 1],
        [8, 3, 1],
        [16, 1, 2],
        [24, 2, 2],
        [32, 1, 4],
    ] {
        argon2_case(run, Vector, params, inputs, 32, |_, out| out);
    }
    // Around RFC 9106's 4-byte floor for a derived key and rind's 16-byte one
    // for a stored key, and where H' starts another block.
    for len in [0, 3, 4, 5, 15, 16, 63, 64, 65, 96, 97, 128, 129] {
        argon2_case(run, Vector, [8, 1, 1], inputs, len, |_, out| out);
    }
    for salt in [0, 7, 8, 9, 130] {
        argon2_case(
            run,
            Vector,
            [8, 1, 1],
            [&[], &ramp(salt)],
            32,
            |_, mut out| {
                out[31] ^= 1;
                out
            },
        );
    }
}

fn argon2_random(run: &mut Run) {
    // Each block costs the model tens of milliseconds, so most cases are small.
    let lanes = [1, 1, 1, 2][run.rng.below(4)];
    let memory = 8 * lanes - 1 + run.rng.below(7) as u32;
    let passes = [0, 1, 1, 1, 2, 3][run.rng.below(6)];
    let (password, salt) = (piece(run), piece(run));
    let len = [4, 32, 64, 65, run.rng.below(150)][run.rng.below(5)];
    argon2_case(
        run,
        Rind,
        [memory, passes, lanes],
        [&password, &salt],
        len,
        mangle,
    );
}

// ## AEADs

/// The bytes before a tag in `buffer`, all of one too short to hold a tag.
fn body(buffer: &[u8]) -> &[u8] {
    &buffer[..buffer.len().checked_sub(16).unwrap_or(buffer.len())]
}

/// rind's AEAD statics, in the order `McuCheck.lean` lists its models, with
/// each key's length.
static AEADS: [(&rind::aead::Algorithm, usize); 4] = [
    (&rind::aead::AES_128_GCM, 16),
    (&rind::aead::AES_192_GCM, 24),
    (&rind::aead::AES_256_GCM, 32),
    (&rind::aead::CHACHA20_POLY1305, 32),
];

fn aead_case(
    run: &mut Run,
    from: crate::From,
    algorithm: usize,
    key: &[u8],
    nonce: [u8; 12],
    [aad, message, sealed]: [&[u8]; 3],
) {
    use rind::aead::{Key, Nonce, Tag};
    let words = [
        "aead-model",
        &algorithm.to_string(),
        &hex(key),
        &hex(&nonce),
        &hex(aad),
        &hex(message),
        &hex(sealed),
    ];
    let key = match Key::new(AEADS[algorithm].0, key) {
        Ok(key) => key,
        Err(e) => return check(run, from, &words, &[format!("0 {}", error(e))]),
    };
    let nonce = || Nonce::assume_unique_for_key(nonce);
    let mut apart = message.to_vec();
    let tag = key.seal_in_place_separate_tag(nonce(), aad, &mut apart);
    let mut appended = message.to_vec();
    let sealing = key.seal_in_place_append_tag(nonce(), aad, &mut appended);
    let mut in_place = sealed.to_vec();
    let opening = outcome(key.open_in_place(nonce(), aad, &mut in_place), |m| hex(m));
    // The model's tag is padded where `sealed` holds none.
    let (ciphertext, end) = sealed.split_at(sealed.len().saturating_sub(16));
    let mut end = end.to_vec();
    end.resize(16, 0);
    let mut separate = ciphertext.to_vec();
    let end = Tag::try_from(&end[..]).unwrap();
    let opened = outcome(
        key.open_in_place_separate_tag(nonce(), aad, end, &mut separate),
        |m| hex(m),
    );
    let answers = [
        outcome(tag, |tag| hex(tag.as_ref())),
        hex(&apart),
        verdict(sealing),
        hex(&appended),
        opening,
        hex(body(&in_place)),
        opened,
        hex(&separate),
    ];
    check(run, from, &words, &answers);
}

fn seal(algorithm: usize, key: &[u8], nonce: [u8; 12], aad: &[u8], message: &[u8]) -> Vec<u8> {
    use rind::aead::{Key, Nonce};
    let mut sealed = message.to_vec();
    Key::new(AEADS[algorithm].0, key)
        .unwrap()
        .seal_in_place_append_tag(Nonce::assume_unique_for_key(nonce), aad, &mut sealed)
        .unwrap();
    sealed
}

fn aeads(run: &mut Run) {
    let nonce = ramp(12).try_into().unwrap();
    for (algorithm, (_, key_len)) in AEADS.iter().enumerate() {
        let key = ramp(*key_len);
        for len in [0, 1, 15, 16, 17, 63, 64, 65, 256, 257] {
            let (aad, message) = (ramp(len / 2), ramp(len));
            let good = seal(algorithm, &key, nonce, &aad, &message);
            let mut bad = good.clone();
            bad[len] ^= 1;
            for sealed in [&good, &bad] {
                aead_case(
                    run,
                    Vector,
                    algorithm,
                    &key,
                    nonce,
                    [&aad, &message, sealed],
                );
            }
        }
        for short in [0, 1, 15] {
            aead_case(
                run,
                Vector,
                algorithm,
                &key,
                nonce,
                [&[], &[], &ramp(short)],
            );
        }
        for len in [0, 16, 24, 31, 32, 33] {
            aead_case(
                run,
                Vector,
                algorithm,
                &ramp(len),
                nonce,
                [&[], &[], &ramp(16)],
            );
        }
    }
}

fn aead_random(run: &mut Run) {
    let algorithm = run.rng.below(AEADS.len());
    let key = run.rng.bytes(AEADS[algorithm].1);
    let nonce = run.rng.bytes(12).try_into().unwrap();
    let (aad, message) = (piece(run), piece(run));
    let good = seal(algorithm, &key, nonce, &aad, &message);
    let sealed = mangle(run, good);
    let short = usize::from(run.rng.below(8) == 0);
    let key = &key[short..];
    aead_case(run, Rind, algorithm, key, nonce, [&aad, &message, &sealed]);
}

/// rind's AES statics, in the order `McuCheck.lean` lists its models, with
/// each key's length.
static CIPHERS: [(&rind::cipher::Algorithm, usize); 3] = [
    (&rind::cipher::AES_128, 16),
    (&rind::cipher::AES_192, 24),
    (&rind::cipher::AES_256, 32),
];

/// Every tag length, in the same order.
const TAG_LENGTHS: [TagLength; 7] = [
    TagLength::Full,
    TagLength::Truncated120,
    TagLength::Truncated112,
    TagLength::Truncated104,
    TagLength::Truncated96,
    TagLength::Truncated64,
    TagLength::Truncated32,
];

/// The custom-IV key seals `message` and opens `sealed` in place, and opens
/// `message` against the separate `tag`.
fn gcm_case(
    run: &mut Run,
    from: crate::From,
    [algorithm, length]: [usize; 2],
    [key, iv]: [&[u8]; 2],
    [aad, message, sealed, tag]: [&[u8]; 4],
) {
    let words = [
        "gcm-model",
        &algorithm.to_string(),
        &length.to_string(),
        &hex(key),
        &hex(iv),
        &hex(aad),
        &hex(message),
        &hex(sealed),
        &hex(tag),
    ];
    let key = match gcm::Key::new(CIPHERS[algorithm].0, key, TAG_LENGTHS[length]) {
        Ok(key) => key,
        Err(e) => return check(run, from, &words, &[format!("0 {}", error(e))]),
    };
    let iv = || gcm::Iv::assume_unique_for_key(iv).unwrap();
    let mut apart = message.to_vec();
    let sealed_tag = key.seal_in_place_separate_tag(iv(), aad, &mut apart);
    let mut appended = message.to_vec();
    let sealing = key.seal_in_place_append_tag(iv(), aad, &mut appended);
    let mut in_place = sealed.to_vec();
    let opening = outcome(key.open_in_place(iv(), aad, &mut in_place), |m| hex(m));
    // The model returns the bytes before the tag, or all of a buffer too short for one.
    let end = in_place.len();
    let end = end.checked_sub(key.tag_len()).unwrap_or(end);
    let mut separate = message.to_vec();
    let opened = outcome(
        key.open_in_place_separate_tag(iv(), aad, tag, &mut separate),
        |m| hex(m),
    );
    let answers = [
        outcome(sealed_tag, |tag| hex(tag.as_ref())),
        hex(&apart),
        verdict(sealing),
        hex(&appended),
        opening,
        hex(&in_place[..end]),
        opened,
        hex(&separate),
    ];
    check(run, from, &words, &answers);
}

/// `message` sealed, with its tag appended.
fn gcm_seal(which: [usize; 2], [key, iv]: [&[u8]; 2], aad: &[u8], message: &[u8]) -> Vec<u8> {
    let mut sealed = message.to_vec();
    gcm::Key::new(CIPHERS[which[0]].0, key, TAG_LENGTHS[which[1]])
        .unwrap()
        .seal_in_place_append_tag(
            gcm::Iv::assume_unique_for_key(iv).unwrap(),
            aad,
            &mut sealed,
        )
        .unwrap();
    sealed
}

fn gcms(run: &mut Run) {
    for (algorithm, (_, key_len)) in CIPHERS.iter().enumerate() {
        let key = ramp(*key_len);
        for length in 0..TAG_LENGTHS.len() {
            // 12 bytes take `aead::Key`'s path, but for a truncated tag's opening.
            for iv in [1, 12, 16, 60] {
                let (aad, message) = (ramp(20), ramp(33));
                let secrets = [&key[..], &ramp(iv)];
                let good = gcm_seal([algorithm, length], secrets, &aad, &message);
                // Opening the ciphertext against its own tag, then a wrong one.
                let (ciphertext, tag) = good.split_at(message.len());
                let mut wrong = good.clone();
                *wrong.last_mut().unwrap() ^= 1;
                for sealed in [&good, &wrong] {
                    let tag = &sealed[message.len()..];
                    let texts = [&aad[..], ciphertext, sealed, tag];
                    gcm_case(run, Vector, [algorithm, length], secrets, texts);
                }
                let texts = [&aad[..], ciphertext, &good, &tag[1..]];
                gcm_case(run, Vector, [algorithm, length], secrets, texts);
            }
        }
        for len in [0, 16, 24, 32, 33] {
            let secrets = [&ramp(len)[..], &ramp(8)];
            gcm_case(
                run,
                Vector,
                [algorithm, 0],
                secrets,
                [&[], &[], &ramp(3), &[]],
            );
        }
    }
}

fn gcm_random(run: &mut Run) {
    let which = [
        run.rng.below(CIPHERS.len()),
        run.rng.below(TAG_LENGTHS.len()),
    ];
    let key = run.rng.bytes(CIPHERS[which[0]].1);
    let iv = [12, 1 + run.rng.below(70)][run.rng.below(2)];
    let iv = run.rng.bytes(iv);
    let (aad, message) = (piece(run), piece(run));
    let good = gcm_seal(which, [&key, &iv], &aad, &message);
    let (ciphertext, tag) = good.split_at(message.len());
    let tag = mangle(run, tag.to_vec());
    let sealed = mangle(run, good.clone());
    let short = usize::from(run.rng.below(8) == 0);
    let secrets = [&key[short..], &iv];
    let texts = [&aad[..], ciphertext, &sealed, &tag];
    gcm_case(run, Rind, which, secrets, texts);
}

fn xchacha_case(
    run: &mut Run,
    from: crate::From,
    key: &[u8; 32],
    nonce: [u8; 24],
    [aad, sealed]: [&[u8]; 2],
) {
    use rind::aead::{RandomNonce, RandomizedNonceKey};
    let mut buffer = sealed.to_vec();
    let opened = outcome(
        RandomizedNonceKey::new(key).open_in_place(RandomNonce::from(nonce), aad, &mut buffer),
        |m| hex(m),
    );
    let words = [
        "xchacha-model",
        &hex(key),
        &hex(&nonce),
        &hex(aad),
        &hex(sealed),
    ];
    check(run, from, &words, &[opened, hex(body(&buffer))]);
}

fn xchachas(run: &mut Run) {
    let key: [u8; 32] = ramp(32).try_into().unwrap();
    for len in [0, 1, 16, 64, 257] {
        let mut sealed = ramp(len);
        let nonce = rind::aead::RandomizedNonceKey::new(&key)
            .seal_in_place_append_tag(&ramp(len), &mut sealed)
            .unwrap();
        let nonce = nonce.as_ref().try_into().unwrap();
        xchacha_case(run, Vector, &key, nonce, [&ramp(len), &sealed]);
        sealed[len] ^= 1;
        xchacha_case(run, Vector, &key, nonce, [&ramp(len), &sealed]);
    }
    for short in [0, 1, 15] {
        xchacha_case(run, Vector, &key, [3; 24], [&[], &ramp(short)]);
    }
}

fn xchacha_random(run: &mut Run) {
    let key: [u8; 32] = run.rng.bytes(32).try_into().unwrap();
    let (aad, message) = (piece(run), piece(run));
    let (nonce, sealed) = xchacha_seal(run, &key, &aad, &message);
    let sealed = mangle(run, sealed);
    xchacha_case(run, Rind, &key, nonce, [&aad, &sealed]);
}

// ## RSA verification

/// rind's verification statics, in the order `McuCheck.lean` lists its models.
static VERIFY: LazyLock<[&rsa::VerificationAlgorithm; 14]> = LazyLock::new(|| {
    use rsa::verify::{self, legacy};
    [
        &verify::PKCS1_SHA256,
        &verify::PKCS1_SHA384,
        &verify::PKCS1_SHA512,
        &verify::PSS_SHA256,
        &verify::PSS_SHA384,
        &verify::PSS_SHA512,
        &verify::PSS_SHA256_ANY_SALT,
        &verify::PSS_SHA384_ANY_SALT,
        &verify::PSS_SHA512_ANY_SALT,
        &legacy::PKCS1_SHA1,
        &legacy::PKCS1_1024_SHA1,
        &legacy::PKCS1_1024_SHA256,
        &legacy::PKCS1_1024_SHA512,
        &legacy::PKCS1_3072_SHA384,
    ]
});

/// Published test keys, which keep a case apart from RSA key generation.
static KEYS: LazyLock<[rsa::KeyPair; 2]> = LazyLock::new(|| {
    [
        include_bytes!("../../../../rind/src/high/rsa/rsa2048.pkcs8.der").as_slice(),
        include_bytes!("../../../../rind/src/high/rsa/rsa3072.pkcs8.der").as_slice(),
    ]
    .map(|der| rsa::KeyPair::from_pkcs8(der).unwrap())
});

/// A public key in one of the forms rind loads.
enum Public {
    Pkcs1(Vec<u8>),
    Spki(Vec<u8>),
    Components(Vec<u8>, Vec<u8>),
}

fn rsa_case(
    run: &mut Run,
    from: crate::From,
    algorithm: usize,
    key: &Public,
    message: &[u8],
    signature: &[u8],
) {
    let (form, loaded) = match key {
        Public::Pkcs1(der) => (
            vec!["pkcs1".to_owned(), hex(der)],
            rsa::PublicKey::from_pkcs1(der),
        ),
        Public::Spki(der) => (
            vec!["spki".to_owned(), hex(der)],
            rsa::PublicKey::from_spki(der),
        ),
        Public::Components(n, e) => (
            vec!["components".to_owned(), hex(n), hex(e)],
            rsa::PublicKey::from_components(&rsa::PublicKeyComponents { n, e }),
        ),
    };
    let answer = outcome(loaded, |key| {
        let checked = verdict(key.verify(VERIFY[algorithm], message, signature));
        format!("{} {checked}", hex(key.as_ref()))
    });
    let mut words = vec!["rsa-model".to_owned(), algorithm.to_string()];
    words.extend([hex(message), hex(signature)]);
    words.extend(form);
    check(run, from, &super::r(&words), &[answer]);
}

/// Which of `rsa_sign`'s algorithms makes signatures `VERIFY[algorithm]`
/// accepts; rind signs none with SHA-1.
fn signs(algorithm: usize) -> Option<usize> {
    match algorithm {
        0..=5 => Some(algorithm),
        6..=8 => Some(algorithm - 3),
        11 => Some(0),
        12 => Some(2),
        13 => Some(1),
        _ => None,
    }
}

/// A signature by `KEYS[key]` under signing algorithm `sign`, whose PSS has no
/// salt where `salted` is false, so that a fuzz input alone fixes it.
fn rsa_sign(key: usize, sign: usize, salted: bool, message: &[u8]) -> Vec<u8> {
    use rsa::{PssSaltLength::Custom, SigningAlgorithm, sign};
    let salts = if salted { [32, 48, 64] } else { [0; 3] };
    let algorithm = match sign {
        0 => &sign::PKCS1_SHA256,
        1 => &sign::PKCS1_SHA384,
        2 => &sign::PKCS1_SHA512,
        3 => &SigningAlgorithm::pss_sha256(Custom(salts[0])),
        4 => &SigningAlgorithm::pss_sha384(Custom(salts[1])),
        _ => &SigningAlgorithm::pss_sha512(Custom(salts[2])),
    };
    let signature = KEYS[key].sign(algorithm, message).unwrap();
    signature.as_ref().to_vec()
}

fn rsas(run: &mut Run) {
    // The model verifies in half a second at 2048 bits and with the cube of
    // the size, so each algorithm runs once on its own signature and once on
    // another's, and only what the larger key alone reaches runs on it.
    let message = ramp(40);
    let der = KEYS
        .each_ref()
        .map(|key| Public::Pkcs1(key.public_key().as_ref().to_vec()));
    for algorithm in 0..VERIFY.len() {
        let own = signs(algorithm).unwrap_or(0);
        for sign in [own, (own + 1) % 6] {
            let signature = rsa_sign(0, sign, true, &message);
            rsa_case(run, Vector, algorithm, &der[0], &message, &signature);
        }
    }
    // An empty salt, which only the algorithms that take any accept.
    for algorithm in [3, 6, 7, 8] {
        let signature = rsa_sign(0, signs(algorithm).unwrap(), false, &message);
        rsa_case(run, Vector, algorithm, &der[0], &message, &signature);
    }
    let signature = rsa_sign(1, 1, true, &message);
    rsa_case(run, Vector, 13, &der[1], &message, &signature);

    let spki = KEYS[0].public_key().to_spki().as_ref().to_vec();
    let signature = rsa_sign(0, 0, true, &message);
    rsa_case(
        run,
        Vector,
        0,
        &Public::Spki(spki.clone()),
        &message,
        &signature,
    );
    let Public::Pkcs1(pkcs1) = &der[0] else {
        unreachable!()
    };
    for cut in [0, 1, 4, pkcs1.len() - 1] {
        let key = Public::Pkcs1(pkcs1[..cut].to_vec());
        rsa_case(run, Vector, 0, &key, &message, &[]);
        let key = Public::Spki(spki[..cut].to_vec());
        rsa_case(run, Vector, 0, &key, &message, &[]);
    }
    // A modulus on each side of each algorithm's floor and of the key's
    // bounds. Only the floor's check comes before the signature's length.
    for bits in [1016, 1017, 1023, 1024, 2047, 2048, 3071, 3072, 8192, 8193] {
        for algorithm in [0, 10, 11, 13] {
            let n = modulus(vec![0x55; bits_len(bits)], bits);
            let key = Public::Components(n, vec![1, 0, 1]);
            rsa_case(run, Vector, algorithm, &key, &message, &[1]);
        }
    }
    for e in [
        &[][..],
        &[0],
        &[1],
        &[2],
        &[3],
        &[4],
        &[0, 3],
        &[1, 0, 0, 0, 1],
        &[2, 0, 0, 0, 1],
        &[0xff; 9],
    ] {
        let key = Public::Components(modulus(vec![0x55; 256], 2048), e.to_vec());
        rsa_case(run, Vector, 0, &key, &message, &[1; 256]);
    }
    // The only published signatures by 1024-bit keys, SHA-1's among them.
    let mut cases = wycheproof(run, "rsa_pkcs1_1024_sig_gen_test");
    cases = run.sample_n(cases, 40);
    for (group, test) in cases {
        let algorithm = match js(&group, "sha") {
            "SHA-1" => 10,
            "SHA-256" => 11,
            "SHA-512" => 12,
            _ => continue,
        };
        let key = &group["privateKey"];
        let [n, e] = ["modulus", "publicExponent"].map(|field| unhex(js(key, field)));
        let key = Public::Components(unsigned(n), unsigned(e));
        let [message, signature] = ["msg", "sig"].map(|field| unhex(js(&test, field)));
        rsa_case(run, Vector, algorithm, &key, &message, &signature);
    }
}

/// An ASN.1 integer's bytes without the zero that keeps it positive.
fn unsigned(mut n: Vec<u8>) -> Vec<u8> {
    if n[0] == 0 {
        n.remove(0);
    }
    n
}

fn bits_len(bits: usize) -> usize {
    bits.div_ceil(8)
}

/// `n` made an odd number of `bits` bits.
fn modulus(mut n: Vec<u8>, bits: usize) -> Vec<u8> {
    let top = (bits - 1) % 8;
    n[0] = (n[0] & ((1 << top) - 1)) | 1 << top;
    *n.last_mut().unwrap() |= 1;
    n
}

fn rsa_random(run: &mut Run) {
    let message = run.rng.message(100);
    let algorithm = run.rng.below(VERIFY.len());
    let i = run.rng.below(KEYS.len());
    if run.rng.below(4) == 0 {
        // A modulus nobody signed with, to reach the bounds on each size.
        let near = [1017, 1024, 2048, 3072][run.rng.below(4)];
        let bits = near - 2 + run.rng.below(4);
        let mut n = modulus(run.rng.bytes(bits_len(bits)), bits);
        *n.last_mut().unwrap() ^= u8::from(run.rng.below(8) == 0);
        let e =
            [vec![3], vec![1, 0, 1], run.rng.bytes(5), run.rng.bytes(1)][run.rng.below(4)].clone();
        let signature = run.rng.bytes(bits_len(bits));
        rsa_case(
            run,
            Rind,
            algorithm,
            &Public::Components(n, e),
            &message,
            &signature,
        );
        return;
    }
    let salted = !run.fuzzing();
    // Half the time under the scheme that makes what the algorithm accepts.
    let sign = signs(algorithm).filter(|_| run.rng.below(2) == 0);
    let sign = sign.unwrap_or_else(|| run.rng.below(6));
    let signature = mangle(run, rsa_sign(i, sign, salted, &message));
    let public = KEYS[i].public_key();
    let key = match run.rng.below(3) {
        0 => Public::Pkcs1(mangle(run, public.as_ref().to_vec())),
        1 => Public::Spki(mangle(run, public.to_spki().as_ref().to_vec())),
        _ => {
            let (n, e) = super::rsa_components(public.as_ref());
            Public::Components(mangle(run, unsigned(n)), mangle(run, unsigned(e)))
        }
    };
    rsa_case(run, Rind, algorithm, &key, &message, &signature);
}

// ## Key containers

const CONTAINERS: [(&str, &str); 10] = [
    ("spki", "ed25519"),
    ("spki", "x25519"),
    ("pkcs8", "ed25519"),
    ("pkcs8", "x25519"),
    ("pkcs8", "p256"),
    ("pkcs8", "p384"),
    ("pkcs8", "p521"),
    ("sec1", "p256"),
    ("sec1", "p384"),
    ("sec1", "p521"),
];

fn curve(name: &str) -> (&'static agreement::Algorithm, usize) {
    match name {
        "x25519" => (&agreement::X25519, 32),
        "p256" => (&agreement::ECDH_P256, 32),
        "p384" => (&agreement::ECDH_P384, 48),
        _ => (&agreement::ECDH_P521, 66),
    }
}

/// A container of the key `secret` seeds, as rind writes it.
fn container((form, name): (&str, &str), secret: &[u8]) -> Vec<u8> {
    if name == "ed25519" {
        let key = ed25519::KeyPair::from_seed(&secret[..32]).unwrap();
        return match form {
            "spki" => key.public_key().to_spki().as_ref().to_vec(),
            _ => key.to_pkcs8().as_ref().to_vec(),
        };
    }
    let (algorithm, len) = curve(name);
    let mut secret = secret[..len].to_vec();
    // Below each order, and never zero.
    secret[0] = 0;
    secret[len - 1] |= 1;
    let key = agreement::PrivateKey::from_scalar(algorithm, &secret).unwrap();
    let pkcs8 = key.to_pkcs8().as_ref().to_vec();
    match (form, name) {
        ("spki", _) => key.public_key().to_spki().as_ref().to_vec(),
        ("pkcs8", _) => pkcs8,
        (_, "p256") => sec1(&ecdsa::sign::P256_SHA256_ASN1, &pkcs8),
        (_, "p384") => sec1(&ecdsa::sign::P384_SHA384_ASN1, &pkcs8),
        _ => sec1(&ecdsa::sign::P521_SHA512_ASN1, &pkcs8),
    }
}

fn sec1(algorithm: &'static ecdsa::SigningAlgorithm, pkcs8: &[u8]) -> Vec<u8> {
    let key = ecdsa::KeyPair::from_pkcs8(algorithm, pkcs8).unwrap();
    key.to_sec1().as_ref().to_vec()
}

/// The public key of the secret or public key `bytes`.
fn public_key(form: &str, name: &str, bytes: &[u8]) -> Result<Vec<u8>, Error> {
    match (form, name) {
        ("spki", "ed25519") => ed25519::PublicKey::new(bytes).map(|key| key.as_ref().to_vec()),
        ("spki", _) => {
            agreement::PublicKey::new(curve(name).0, bytes).map(|key| key.as_ref().to_vec())
        }
        (_, "ed25519") => {
            ed25519::KeyPair::from_seed(bytes).map(|key| key.public_key().as_ref().to_vec())
        }
        _ => agreement::PrivateKey::from_scalar(curve(name).0, bytes)
            .map(|key| key.public_key().as_ref().to_vec()),
    }
}

/// Whether `given` is the public key `ours` in any encoding a container of
/// `form` may hold.
fn same_key(name: &str, ours: &[u8], given: &[u8]) -> bool {
    let (x, y) = ours[1..].split_at(ours.len() / 2);
    let odd = y[y.len() - 1] & 1;
    ours == given
        || name.starts_with('p')
            && (given == [&[2 | odd], x].concat() || given == [&[6 | odd], x, y].concat())
}

/// rind returns the key it loads, not what it decoded, so this loads what the
/// model decoded and expects the same key or refusal.
fn der_case(run: &mut Run, from: crate::From, (form, name): (&str, &str), der: &[u8]) {
    let loaded = match (form, name) {
        ("spki", "ed25519") => ed25519::PublicKey::from_spki(der).map(|key| key.as_ref().to_vec()),
        ("spki", _) => {
            agreement::PublicKey::from_spki(curve(name).0, der).map(|key| key.as_ref().to_vec())
        }
        ("pkcs8", "ed25519") => {
            ed25519::KeyPair::from_pkcs8(der).map(|key| key.public_key().as_ref().to_vec())
        }
        ("pkcs8", _) => agreement::PrivateKey::from_pkcs8(curve(name).0, der)
            .map(|key| key.public_key().as_ref().to_vec()),
        _ => agreement::PrivateKey::from_sec1(curve(name).0, der)
            .map(|key| key.public_key().as_ref().to_vec()),
    };
    let loaded = outcome(loaded, |key| hex(&key));
    let words = ["der-model", form, name, &hex(der)];
    let decoded = run.ask(from, &words);
    let model = match decoded.split(' ').collect::<Vec<_>>()[..] {
        ["1", key] => outcome(public_key(form, name, &bytes(key)), |key| hex(&key)),
        ["1", secret, held, public] => match public_key(form, name, &bytes(secret)) {
            Ok(key) if held == "1" && !same_key(name, &key, &bytes(public)) => {
                let form = if name.starts_with('p') {
                    "Sec1"
                } else {
                    "Pkcs8"
                };
                format!(
                    "0 {}",
                    hex(format!("KeyRejected/Mismatched{form}PublicKey").as_bytes())
                )
            }
            key => outcome(key, |key| hex(&key)),
        },
        _ => decoded.clone(),
    };
    if loaded != model {
        run.fail(format!(
            "{}\n  model: {decoded}, which loads as {model}\n  rind: {loaded}",
            words.join(" ")
        ));
    }
}

/// The bytes a server answers.
fn bytes(word: &str) -> Vec<u8> {
    match word {
        "-" => Vec::new(),
        _ => unhex(word),
    }
}

fn ders(run: &mut Run) {
    for kind in CONTAINERS {
        let der = container(kind, &ramp(66));
        der_case(run, Vector, kind, &der);
        for n in 0..der.len() {
            der_case(run, Vector, kind, &der[..n]);
            // Another tag or length, one more and one less.
            for flip in [1, 0x20, 0x80] {
                let mut der = der.clone();
                der[n] ^= flip;
                der_case(run, Vector, kind, &der);
            }
        }
        der_case(run, Vector, kind, &[&der[..], &[0]].concat());
        // Another container, whose form or curve is not the one asked for.
        for other in CONTAINERS {
            der_case(run, Vector, kind, &container(other, &ramp(66)));
        }
    }
}

fn der_random(run: &mut Run) {
    let kind = CONTAINERS[run.rng.below(CONTAINERS.len())];
    // Sometimes one whose form or curve may not be the one asked for.
    let held = match run.rng.below(3) {
        0 => CONTAINERS[run.rng.below(CONTAINERS.len())],
        _ => kind,
    };
    let mut der = container(held, &run.rng.bytes(66));
    for _ in 0..run.rng.below(3) {
        der = mangle(run, der);
    }
    der_case(run, Rind, kind, &der);
}
