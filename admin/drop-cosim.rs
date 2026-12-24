//! Run the certified drop glue on real values, for admin/drop-cosim to check
//! against the paths admin/drop-glue lifted from the same object.
//!
//! admin/prove links this with the object admin/drop-glue lifts, so each
//! `drop_*` it calls is the machine code the certificate describes, and runs
//! it on the CPU and under an emulator. For each value it prints the value's
//! bytes and those of every heap block they reach before the drop, then the
//! value's bytes after it, each block the drop frees with its bytes as freed,
//! and the bytes of each reached block it leaves.
//!
//! Output lines, all bytes in hex:
//!   case <entry> <label>
//!   value <address> <bytes>
//!   block <address> <bytes>      (live, reached from the value)
//!   after <bytes>
//!   free <address> <size> <bytes>
//!   live <address> <bytes>       (a reached block the drop did not free)
//!   allocs <count>               (blocks allocated during the drop)
//!   end

use core::cell::UnsafeCell;
use core::mem::{MaybeUninit, size_of};
use std::alloc::{GlobalAlloc, Layout, System};
use std::fmt::Write as _;
use std::io::Write as _;

/// State the allocator keeps. The runner is single-threaded.
struct Heap {
    /// Each live block as (address, size), address 0 when the slot is empty.
    live: [(usize, usize); LIVE],
    /// The slots up to the last used one.
    used: usize,
    /// Whether a drop under test runs.
    dropping: bool,
    /// Whether the runner's own bookkeeping runs, whose blocks no value reaches.
    quiet: bool,
    /// Blocks allocated during the drop.
    allocs: usize,
    /// Each block freed during the drop, as (address, size, start in bytes).
    frees: [(usize, usize, usize); FREES],
    freed: usize,
    bytes: [u8; BYTES],
    filled: usize,
}

const LIVE: usize = 1 << 14;
const FREES: usize = 1 << 10;
const BYTES: usize = 1 << 23;

struct Shared(UnsafeCell<Heap>);

// SAFETY: the runner is single-threaded.
unsafe impl Sync for Shared {}

static HEAP: Shared = Shared(UnsafeCell::new(Heap {
    live: [(0, 0); LIVE],
    used: 0,
    dropping: false,
    quiet: false,
    allocs: 0,
    frees: [(0, 0, 0); FREES],
    freed: 0,
    bytes: [0; BYTES],
    filled: 0,
}));

fn heap() -> &'static mut Heap {
    // SAFETY: single-threaded, and no caller holds the reference across another call.
    unsafe { &mut *HEAP.0.get() }
}

struct Tracker;

// SAFETY: every call goes to `System`; the bookkeeping reads only the block freed.
unsafe impl GlobalAlloc for Tracker {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: as the caller promises.
        let block = unsafe { System.alloc(layout) };
        let h = heap();
        if !block.is_null() && !h.quiet {
            let slot = h.live[..h.used]
                .iter()
                .position(|&(a, _)| a == 0)
                .unwrap_or(h.used);
            if slot == LIVE {
                std::process::abort();
            }
            h.live[slot] = (block as usize, layout.size());
            h.used = h.used.max(slot + 1);
            h.allocs += h.dropping as usize;
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let h = heap();
        if let Some(slot) = h.live[..h.used]
            .iter()
            .position(|&(a, _)| a == block as usize)
        {
            h.live[slot] = (0, 0);
        }
        if h.dropping {
            let n = layout.size();
            if h.freed == FREES || h.filled + n > BYTES {
                std::process::abort();
            }
            // SAFETY: `block` is `n` readable bytes, as the caller promises.
            let bytes = unsafe { core::slice::from_raw_parts(block, n) };
            h.bytes[h.filled..h.filled + n].copy_from_slice(bytes);
            h.frees[h.freed] = (block as usize, n, h.filled);
            h.freed += 1;
            h.filled += n;
        }
        // SAFETY: as the caller promises.
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Tracker = Tracker;

fn hex(out: &mut String, bytes: &[u8]) {
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
}

/// The live block holding `at`, as (start, size).
fn block_of(at: usize) -> Option<(usize, usize)> {
    let h = heap();
    h.live[..h.used]
        .iter()
        .copied()
        .find(|&(a, n)| a != 0 && a <= at && at < a + n)
}

/// # Safety
/// `at` is `n` readable bytes.
unsafe fn read(at: usize, n: usize) -> Vec<u8> {
    // SAFETY: as the caller promises.
    unsafe { core::slice::from_raw_parts(at as *const u8, n) }.to_vec()
}

/// The live blocks the value's aligned words reach, transitively.
fn reached(value: &[u8]) -> Vec<(usize, Vec<u8>)> {
    let mut out: Vec<(usize, Vec<u8>)> = Vec::new();
    let mut work = vec![value.to_vec()];
    while let Some(bytes) = work.pop() {
        for word in bytes.chunks_exact(8) {
            let at = usize::from_le_bytes(word.try_into().unwrap());
            if let Some((start, n)) = block_of(at) {
                if !out.iter().any(|(a, _)| *a == start) {
                    // SAFETY: a live block of `n` bytes.
                    let block = unsafe { read(start, n) };
                    work.push(block.clone());
                    out.push((start, block));
                }
            }
        }
    }
    out.sort();
    out
}

struct Runner {
    out: std::io::BufWriter<std::io::Stdout>,
    cases: usize,
}

impl Runner {
    /// Drop `value` through the glue entry `drop`, printing what it does.
    fn run<T>(&mut self, entry: &str, label: &str, value: T, drop: unsafe fn(*mut T)) {
        let mut slot = MaybeUninit::new(value);
        let at = slot.as_mut_ptr();
        heap().quiet = true;
        // SAFETY: the slot holds a value of `size_of::<T>()` bytes.
        let before = unsafe { read(at as usize, size_of::<T>()) };
        let blocks = reached(&before);
        let mut text = format!("case {entry} {label}\nvalue {:x} ", at as usize);
        hex(&mut text, &before);
        for (start, bytes) in &blocks {
            let _ = write!(text, "\nblock {start:x} ");
            hex(&mut text, bytes);
        }
        let h = heap();
        (h.freed, h.filled, h.allocs) = (0, 0, 0);
        (h.quiet, h.dropping) = (false, true);
        // SAFETY: the slot holds one live value, which the drop consumes.
        unsafe { drop(at) };
        let h = heap();
        (h.quiet, h.dropping) = (true, false);
        // SAFETY: the slot's storage outlives the drop.
        let after = unsafe { read(at as usize, size_of::<T>()) };
        text.push_str("\nafter ");
        hex(&mut text, &after);
        let h = heap();
        let frees: Vec<_> = h.frees[..h.freed]
            .iter()
            .map(|&(a, n, from)| (a, n, h.bytes[from..from + n].to_vec()))
            .collect();
        let allocs = h.allocs;
        for (a, n, bytes) in &frees {
            let _ = write!(text, "\nfree {a:x} {n:x} ");
            hex(&mut text, bytes);
        }
        for (start, bytes) in &blocks {
            if !frees.iter().any(|(a, _, _)| a == start)
                && block_of(*start) == Some((*start, bytes.len()))
            {
                let _ = write!(text, "\nlive {start:x} ");
                // SAFETY: a block still live, of this size.
                hex(&mut text, &unsafe { read(*start, bytes.len()) });
            }
        }
        let _ = writeln!(text, "\nallocs {allocs}\nend");
        self.out.write_all(text.as_bytes()).unwrap();
        self.cases += 1;
        heap().quiet = false;
    }
}

macro_rules! entries {
    ($($entry:ident: $ty:ty;)*) => {
        unsafe extern "Rust" {
            $(fn $entry(value: *mut $ty);)*
        }
        mod entry {
            $(pub fn $entry(r: &mut super::Runner, label: &str, value: $ty) {
                r.run(&stringify!($entry)["drop_".len()..], label, value, super::$entry);
            })*
        }
    };
}

entries! {
    drop_private: rind::agreement::PrivateKey;
    drop_secret: rind::agreement::SharedSecret;
    drop_ed25519: rind::ed25519::KeyPair;
    drop_ed25519_seed: rind::ed25519::Seed;
    drop_hmac: rind::hmac::Key;
    drop_aead_key: rind::aead::Key;
    drop_aead_randomized_nonce_key: rind::aead::RandomizedNonceKey;
    drop_aead_sealer: rind::aead::Sealer<'static>;
    drop_gcm_key: rind::aead::gcm::Key;
    drop_quic_header_protection_key: rind::aead::quic::HeaderProtectionKey;
    drop_agreement_scalar: rind::agreement::Scalar;
    drop_argon2_secret: rind::argon2::Secret;
    drop_aes: rind::cipher::Aes;
    drop_aes_cbc_decrypting_key: rind::cipher::AesCbcDecryptingKey;
    drop_aes_cbc_encrypting_key: rind::cipher::AesCbcEncryptingKey;
    drop_aes_ctr: rind::cipher::AesCtr;
    drop_chacha20: rind::cipher::ChaCha20;
    drop_ecdsa_key_pair: rind::ecdsa::KeyPair;
    drop_ecdsa_scalar: rind::ecdsa::Scalar;
    drop_pkcs8: rind::encoding::Pkcs8;
    drop_sec1: rind::encoding::Sec1;
    drop_hkdf_prk: rind::hkdf::Prk;
    drop_hkdf_salt: rind::hkdf::Salt;
    drop_hmac_context: rind::hmac::Context;
    drop_hpke_exporter: rind::hpke::Exporter;
    drop_hpke_private_key_bytes: rind::hpke::PrivateKeyBytes;
    drop_hpke_recipient: rind::hpke::Recipient;
    drop_hpke_sender: rind::hpke::Sender;
    drop_aes_kek: rind::key_wrap::AesKek;
    drop_pbkdf2_secret: rind::pbkdf2::Secret;
    drop_rsa_decrypting_key: rind::rsa::DecryptingKey;
    drop_rsa_key_pair: rind::rsa::KeyPair;
    drop_kem_message: rind::kem::Message;
    drop_ml_dsa_seed: rind::ml_dsa::Seed;
    drop_boxed_rsa_key_pair: rind::Boxed<rind::rsa::KeyPair>;
    drop_kem_seed_512: rind::kem::Seed<rind::kem::MlKem512>;
    drop_kem_seed_768: rind::kem::Seed<rind::kem::MlKem768>;
    drop_kem_seed_1024: rind::kem::Seed<rind::kem::MlKem1024>;
    drop_kem_seed_xwing: rind::kem::Seed<rind::kem::XWing>;
    drop_kem_decapsulation_key_512: rind::kem::DecapsulationKey<rind::kem::MlKem512>;
    drop_kem_decapsulation_key_768: rind::kem::DecapsulationKey<rind::kem::MlKem768>;
    drop_kem_decapsulation_key_1024: rind::kem::DecapsulationKey<rind::kem::MlKem1024>;
    drop_kem_decapsulation_key_xwing: rind::kem::DecapsulationKey<rind::kem::XWing>;
    drop_kem_encapsulation_key_512: rind::kem::EncapsulationKey<rind::kem::MlKem512>;
    drop_kem_encapsulation_key_768: rind::kem::EncapsulationKey<rind::kem::MlKem768>;
    drop_kem_encapsulation_key_1024: rind::kem::EncapsulationKey<rind::kem::MlKem1024>;
    drop_kem_encapsulation_key_xwing: rind::kem::EncapsulationKey<rind::kem::XWing>;
    drop_kem_shared_secret_512: rind::kem::SharedSecret<rind::kem::MlKem512>;
    drop_kem_shared_secret_768: rind::kem::SharedSecret<rind::kem::MlKem768>;
    drop_kem_shared_secret_1024: rind::kem::SharedSecret<rind::kem::MlKem1024>;
    drop_kem_shared_secret_xwing: rind::kem::SharedSecret<rind::kem::XWing>;
    drop_kem_decapsulation_key_bytes_512: rind::kem::DecapsulationKeyBytes<rind::kem::MlKem512>;
    drop_kem_decapsulation_key_bytes_768: rind::kem::DecapsulationKeyBytes<rind::kem::MlKem768>;
    drop_kem_decapsulation_key_bytes_1024: rind::kem::DecapsulationKeyBytes<rind::kem::MlKem1024>;
    drop_slh_dsa_sha2_128f: rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_128f>;
    drop_slh_dsa_sha2_192f: rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_192f>;
    drop_slh_dsa_sha2_256f: rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_256f>;
    drop_slh_dsa_shake128f: rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake128f>;
    drop_slh_dsa_shake192f: rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake192f>;
    drop_slh_dsa_shake256f: rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake256f>;
    drop_hpke_private_key: rind::hpke::PrivateKey;
    drop_boxed_ml_dsa_44: rind::Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>>;
    drop_boxed_ml_dsa_65: rind::Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>>;
    drop_boxed_ml_dsa_87: rind::Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>>;
    drop_ml_dsa_key_pair_44: rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>;
    drop_ml_dsa_key_pair_65: rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>;
    drop_ml_dsa_key_pair_87: rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>;
    drop_key_pair: rind::KeyPair;
}

const RSA: &[u8] = include_bytes!("../rind/src/high/rsa/rsa8192.der");
const ED25519: &[u8] = include_bytes!("../rind/src/high/asn1/testdata/ed25519-p8v2.bin");

fn ecdsa() -> [(&'static rind::ecdsa::SigningAlgorithm, &'static [u8]); 3] {
    use rind::ecdsa::sign;
    [
        (
            &sign::P256_SHA256_ASN1,
            include_bytes!("../rind/src/high/ecdsa/secp256r1.pkcs8.der"),
        ),
        (
            &sign::P384_SHA384_ASN1,
            include_bytes!("../rind/src/high/ecdsa/secp384r1.pkcs8.der"),
        ),
        (
            &sign::P521_SHA512_ASN1,
            include_bytes!("../rind/src/high/ecdsa/secp521r1.pkcs8.der"),
        ),
    ]
}

fn rsa() -> rind::rsa::KeyPair {
    let key = rind::rsa::KeyPair::from_pkcs1(RSA).unwrap();
    // Encode the public key, which some targets do only on first use.
    key.public_key().as_ref();
    key
}

/// ML-DSA key pairs: fresh, after signing (a secret expansion), and after
/// two verifications (a cached public expansion too).
fn ml_dsa<P: rind::ml_dsa::ParameterSet>() -> [rind::ml_dsa::KeyPair<P>; 3] {
    use rind::ml_dsa::KeyPair;
    let fresh = KeyPair::<P>::generate().unwrap();
    let signed = KeyPair::<P>::generate().unwrap();
    signed.sign(b"", b"message").unwrap();
    let verified = KeyPair::<P>::generate().unwrap();
    let signature = verified.sign(b"", b"message").unwrap();
    for _ in 0..2 {
        verified
            .public_key()
            .verify(b"", b"message", signature.as_ref())
            .unwrap();
    }
    [fresh, signed, verified]
}

fn slh_dsa<P: rind::slh_dsa::ParameterSet>() -> rind::slh_dsa::KeyPair<P> {
    rind::slh_dsa::KeyPair::<P>::generate().unwrap()
}

fn agreement(r: &mut Runner) {
    use rind::agreement::*;
    for algorithm in [&X25519, &ECDH_P256, &ECDH_P384, &ECDH_P521] {
        let key = PrivateKey::generate(algorithm).unwrap();
        let peer = PrivateKey::generate(algorithm)
            .unwrap()
            .public_key()
            .clone();
        entry::drop_secret(r, "agree", key.agree(peer.as_ref()).unwrap());
        entry::drop_agreement_scalar(r, "scalar", key.to_scalar());
        entry::drop_pkcs8(r, "agreement", key.to_pkcs8());
        entry::drop_private(
            r,
            "loaded",
            PrivateKey::from_pkcs8(algorithm, key.to_pkcs8().as_ref()).unwrap(),
        );
        entry::drop_private(r, "generated", key);
    }
}

fn signatures(r: &mut Runner) {
    for (algorithm, pkcs8) in ecdsa() {
        let key = rind::ecdsa::KeyPair::from_pkcs8(algorithm, pkcs8).unwrap();
        entry::drop_pkcs8(r, "ecdsa", key.to_pkcs8());
        entry::drop_ecdsa_scalar(r, "-", key.to_scalar());
        entry::drop_sec1(r, "-", key.to_sec1());
        entry::drop_ecdsa_key_pair(r, "-", key);
    }
    let ed25519 = rind::ed25519::KeyPair::from_pkcs8(ED25519).unwrap();
    entry::drop_pkcs8(r, "ed25519", ed25519.to_pkcs8());
    entry::drop_ed25519_seed(r, "-", ed25519.to_seed());
    entry::drop_ed25519(
        r,
        "seed",
        rind::ed25519::KeyPair::from_seed(ed25519.to_seed().as_ref()).unwrap(),
    );
    entry::drop_ed25519(r, "pkcs8", ed25519);
    entry::drop_rsa_key_pair(r, "-", rsa());
    entry::drop_boxed_rsa_key_pair(r, "-", rind::Boxed::new(rsa()));
    entry::drop_rsa_decrypting_key(
        r,
        "-",
        rind::rsa::DecryptingKey::from_pkcs1(&rind::rsa::OAEP_SHA256, RSA).unwrap(),
    );

    macro_rules! ml_dsa {
        ($set:ident, $key:ident, $boxed:ident, $variant:ident) => {
            let [fresh, signed, verified] = ml_dsa::<rind::ml_dsa::$set>();
            entry::drop_ml_dsa_seed(r, stringify!($set), fresh.to_seed().unwrap());
            entry::drop_pkcs8(r, stringify!($set), fresh.to_pkcs8());
            entry::$key(r, "fresh", fresh);
            entry::$key(r, "signed", signed);
            entry::$key(r, "verified", verified);
            for (label, key) in ["fresh", "signed", "verified"]
                .into_iter()
                .zip(ml_dsa::<rind::ml_dsa::$set>())
            {
                entry::$boxed(r, label, rind::Boxed::new(key));
            }
            for (label, key) in ["fresh", "signed", "verified"]
                .into_iter()
                .zip(ml_dsa::<rind::ml_dsa::$set>())
            {
                entry::drop_key_pair(r, label, rind::KeyPair::$variant(rind::Boxed::new(key)));
            }
        };
    }
    ml_dsa!(
        MlDsa44,
        drop_ml_dsa_key_pair_44,
        drop_boxed_ml_dsa_44,
        MlDsa44
    );
    ml_dsa!(
        MlDsa65,
        drop_ml_dsa_key_pair_65,
        drop_boxed_ml_dsa_65,
        MlDsa65
    );
    ml_dsa!(
        MlDsa87,
        drop_ml_dsa_key_pair_87,
        drop_boxed_ml_dsa_87,
        MlDsa87
    );

    macro_rules! slh_dsa {
        ($($set:ident: $entry:ident,)*) => {$(
            let key = slh_dsa::<rind::slh_dsa::$set>();
            entry::drop_pkcs8(r, stringify!($set), key.to_pkcs8());
            let loaded = rind::slh_dsa::KeyPair::<rind::slh_dsa::$set>::from_pkcs8(key.to_pkcs8().as_ref()).unwrap();
            entry::$entry(r, "loaded", loaded);
            entry::$entry(r, "generated", key);
        )*};
    }
    slh_dsa!(
        SlhDsaSha2_128f: drop_slh_dsa_sha2_128f,
        SlhDsaSha2_192f: drop_slh_dsa_sha2_192f,
        SlhDsaSha2_256f: drop_slh_dsa_sha2_256f,
        SlhDsaShake128f: drop_slh_dsa_shake128f,
        SlhDsaShake192f: drop_slh_dsa_shake192f,
        SlhDsaShake256f: drop_slh_dsa_shake256f,
    );
}

/// Every variant of `rind::KeyPair` (the ML-DSA ones run with the ML-DSA keys).
fn key_pair(r: &mut Runner) {
    use rind::KeyPair;
    let [p256, p384, p521] =
        ecdsa().map(|(a, der)| rind::ecdsa::KeyPair::from_pkcs8(a, der).unwrap());
    entry::drop_key_pair(r, "ecdsa_p256", KeyPair::EcdsaP256(p256));
    entry::drop_key_pair(r, "ecdsa_p384", KeyPair::EcdsaP384(p384));
    entry::drop_key_pair(r, "ecdsa_p521", KeyPair::EcdsaP521(p521));
    entry::drop_key_pair(
        r,
        "ed25519",
        KeyPair::Ed25519(rind::ed25519::KeyPair::from_pkcs8(ED25519).unwrap()),
    );
    entry::drop_key_pair(r, "rsa", KeyPair::Rsa(rind::Boxed::new(rsa())));
    use rind::slh_dsa::*;
    entry::drop_key_pair(
        r,
        "slh_dsa_sha2_128s",
        KeyPair::SlhDsaSha2_128s(slh_dsa::<SlhDsaSha2_128s>()),
    );
    entry::drop_key_pair(
        r,
        "slh_dsa_sha2_128f",
        KeyPair::SlhDsaSha2_128f(slh_dsa::<SlhDsaSha2_128f>()),
    );
    entry::drop_key_pair(
        r,
        "slh_dsa_sha2_192s",
        KeyPair::SlhDsaSha2_192s(slh_dsa::<SlhDsaSha2_192s>()),
    );
    entry::drop_key_pair(
        r,
        "slh_dsa_sha2_192f",
        KeyPair::SlhDsaSha2_192f(slh_dsa::<SlhDsaSha2_192f>()),
    );
    entry::drop_key_pair(
        r,
        "slh_dsa_sha2_256s",
        KeyPair::SlhDsaSha2_256s(slh_dsa::<SlhDsaSha2_256s>()),
    );
    entry::drop_key_pair(
        r,
        "slh_dsa_sha2_256f",
        KeyPair::SlhDsaSha2_256f(slh_dsa::<SlhDsaSha2_256f>()),
    );
    entry::drop_key_pair(
        r,
        "slh_dsa_shake128s",
        KeyPair::SlhDsaShake128s(slh_dsa::<SlhDsaShake128s>()),
    );
    entry::drop_key_pair(
        r,
        "slh_dsa_shake128f",
        KeyPair::SlhDsaShake128f(slh_dsa::<SlhDsaShake128f>()),
    );
    entry::drop_key_pair(
        r,
        "slh_dsa_shake192s",
        KeyPair::SlhDsaShake192s(slh_dsa::<SlhDsaShake192s>()),
    );
    entry::drop_key_pair(
        r,
        "slh_dsa_shake192f",
        KeyPair::SlhDsaShake192f(slh_dsa::<SlhDsaShake192f>()),
    );
    entry::drop_key_pair(
        r,
        "slh_dsa_shake256s",
        KeyPair::SlhDsaShake256s(slh_dsa::<SlhDsaShake256s>()),
    );
    entry::drop_key_pair(
        r,
        "slh_dsa_shake256f",
        KeyPair::SlhDsaShake256f(slh_dsa::<SlhDsaShake256f>()),
    );
}

fn kem(r: &mut Runner) {
    use rind::kem::*;
    macro_rules! kem {
        ($set:ty, $seed:ident, $dk:ident, $ek:ident, $ss:ident) => {
            let key = DecapsulationKey::<$set>::generate().unwrap();
            entry::$ek(r, "-", key.public_key().clone());
            let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
            entry::$ss(r, "encapsulated", secret);
            entry::$ss(
                r,
                "decapsulated",
                DecapsulationKey::<$set>::generate()
                    .unwrap()
                    .decapsulate(&ciphertext),
            );
            let seed = key.to_seed().unwrap();
            entry::$dk(
                r,
                "seed",
                DecapsulationKey::<$set>::from_seed(seed.as_ref()).unwrap(),
            );
            entry::$seed(r, "-", seed);
            entry::$dk(r, "generated", key);
        };
    }
    kem!(
        MlKem512,
        drop_kem_seed_512,
        drop_kem_decapsulation_key_512,
        drop_kem_encapsulation_key_512,
        drop_kem_shared_secret_512
    );
    kem!(
        MlKem768,
        drop_kem_seed_768,
        drop_kem_decapsulation_key_768,
        drop_kem_encapsulation_key_768,
        drop_kem_shared_secret_768
    );
    kem!(
        MlKem1024,
        drop_kem_seed_1024,
        drop_kem_decapsulation_key_1024,
        drop_kem_encapsulation_key_1024,
        drop_kem_shared_secret_1024
    );
    kem!(
        XWing,
        drop_kem_seed_xwing,
        drop_kem_decapsulation_key_xwing,
        drop_kem_encapsulation_key_xwing,
        drop_kem_shared_secret_xwing
    );
    // FIPS 203's expanded form, which only ML-KEM has.
    macro_rules! expanded {
        ($set:ty, $dk:ident, $bytes:ident) => {
            let bytes = DecapsulationKey::<$set>::generate().unwrap().to_bytes();
            entry::$dk(
                r,
                "expanded",
                DecapsulationKey::<$set>::new(bytes.as_ref()).unwrap(),
            );
            entry::$bytes(r, "-", bytes);
        };
    }
    expanded!(
        MlKem512,
        drop_kem_decapsulation_key_512,
        drop_kem_decapsulation_key_bytes_512
    );
    expanded!(
        MlKem768,
        drop_kem_decapsulation_key_768,
        drop_kem_decapsulation_key_bytes_768
    );
    expanded!(
        MlKem1024,
        drop_kem_decapsulation_key_1024,
        drop_kem_decapsulation_key_bytes_1024
    );
    entry::drop_kem_message(r, "-", Message::from_random_bytes(&mut [0x5a; 32]));
}

fn hpke(r: &mut Runner) {
    use rind::hpke::*;
    for kem in [
        &DHKEM_X25519_HKDF_SHA256,
        &DHKEM_P256_HKDF_SHA256,
        &DHKEM_P384_HKDF_SHA384,
        &DHKEM_P521_HKDF_SHA512,
        &ML_KEM_512,
        &ML_KEM_768,
        &ML_KEM_1024,
        &MLKEM768_X25519,
    ] {
        let key = PrivateKey::generate(kem).unwrap();
        for aead in [&AES_128_GCM, &AES_256_GCM, &CHACHA20_POLY1305] {
            let suite = Suite {
                kdf: &HKDF_SHA256,
                aead,
            };
            let (enc, sender) = Sender::new(suite, key.public_key(), b"info").unwrap();
            entry::drop_hpke_sender(r, "fresh", sender);
            entry::drop_hpke_recipient(
                r,
                "fresh",
                Recipient::new(suite, &key, enc.as_ref(), b"info").unwrap(),
            );
            // A long message makes the state some CPUs keep for long messages.
            let (enc, mut sender) = Sender::new(suite, key.public_key(), b"info").unwrap();
            let mut message = vec![0u8; 16384];
            sender.seal_in_place_append_tag(b"", &mut message).unwrap();
            entry::drop_hpke_sender(r, "long", sender);
            let mut recipient = Recipient::new(suite, &key, enc.as_ref(), b"info").unwrap();
            recipient.open_in_place(b"", &mut message).unwrap();
            entry::drop_hpke_recipient(r, "long", recipient);
        }
        for kdf in [&HKDF_SHA256, &HKDF_SHA384, &HKDF_SHA512] {
            let (enc, exporter) = Exporter::sender(kdf, key.public_key(), b"info").unwrap();
            entry::drop_hpke_exporter(r, "sender", exporter);
            entry::drop_hpke_exporter(
                r,
                "recipient",
                Exporter::recipient(kdf, &key, enc.as_ref(), b"info").unwrap(),
            );
        }
        entry::drop_hpke_private_key(r, "derived", PrivateKey::derive(kem, b"ikm").unwrap());
        entry::drop_hpke_private_key_bytes(r, "-", key.to_bytes());
        entry::drop_hpke_private_key(r, "generated", key);
    }
}

fn symmetric(r: &mut Runner) {
    use rind::{aead, cipher, hkdf, hmac, key_wrap, pbkdf2};
    for algorithm in [
        &hkdf::legacy::HKDF_SHA1,
        &hkdf::HKDF_SHA256,
        &hkdf::HKDF_SHA384,
        &hkdf::HKDF_SHA512,
    ] {
        let salt = hkdf::Salt::new(algorithm, b"salt");
        entry::drop_hkdf_prk(r, "extracted", salt.extract(b"ikm"));
        entry::drop_hkdf_prk(r, "new", hkdf::Prk::new(algorithm, &[0xff; 32]));
        entry::drop_hkdf_salt(r, "-", salt);
    }
    for algorithm in [
        &hmac::legacy::HMAC_SHA1,
        &hmac::HMAC_SHA256,
        &hmac::HMAC_SHA384,
        &hmac::HMAC_SHA512,
    ] {
        let key = hmac::Key::new(algorithm, &[0xffu8; 32]);
        // A partial block leaves message bytes buffered beside the keyed states.
        let mut ctx = hmac::Context::with_key(&key);
        ctx.update(&[0xffu8; 3]);
        entry::drop_hmac_context(r, "-", ctx);
        entry::drop_hmac(r, "-", key);
    }
    for algorithm in [
        &pbkdf2::legacy::PBKDF2_HMAC_SHA1,
        &pbkdf2::PBKDF2_HMAC_SHA256,
        &pbkdf2::PBKDF2_HMAC_SHA384,
        &pbkdf2::PBKDF2_HMAC_SHA512,
    ] {
        entry::drop_pbkdf2_secret(r, "-", pbkdf2::Secret::new(algorithm, b"password"));
    }
    entry::drop_argon2_secret(r, "-", rind::argon2::Secret::new(b"password"));
    for algorithm in [
        &aead::AES_128_GCM,
        &aead::AES_192_GCM,
        &aead::AES_256_GCM,
        &aead::CHACHA20_POLY1305,
    ] {
        let key = aead::Key::new(algorithm, &[0xffu8; 32][..algorithm.key_len()]).unwrap();
        entry::drop_aead_key(r, "clone", key.clone());
        entry::drop_aead_key(r, "fresh", key);
        // A long message makes the state some CPUs keep for long messages,
        // which a clone copies into a block of its own.
        let key = aead::Key::new(algorithm, &[0xffu8; 32][..algorithm.key_len()]).unwrap();
        let nonce = aead::Nonce::assume_unique_for_key([0; 12]);
        key.seal_in_place_separate_tag(nonce, b"", &mut [0u8; 16384])
            .unwrap();
        entry::drop_aead_key(r, "long clone", key.clone());
        entry::drop_aead_key(r, "long", key);
    }
    entry::drop_aead_randomized_nonce_key(r, "-", aead::RandomizedNonceKey::new(&[0xffu8; 32]));
    for algorithm in [&aead::AES_128_GCM, &aead::CHACHA20_POLY1305] {
        let key: &'static aead::Key = Box::leak(Box::new(
            aead::Key::new(algorithm, &[0xffu8; 32][..algorithm.key_len()]).unwrap(),
        ));
        let nonce = aead::Nonce::assume_unique_for_key([0xff; 12]);
        let mut sealer = aead::Sealer::new(key, nonce, &[0xff; 3]).unwrap();
        // Unused keystream and a partial block, with SIMD Poly1305 key powers.
        sealer.update(&mut [0xff; 1045]).unwrap();
        entry::drop_aead_sealer(r, "-", sealer);
    }
    use aead::gcm::{self, TagLength};
    for (algorithm, len) in [
        (&cipher::AES_128, 16),
        (&cipher::AES_192, 24),
        (&cipher::AES_256, 32),
    ] {
        let key = &[0xffu8; 32][..len];
        entry::drop_gcm_key(
            r,
            "fresh",
            gcm::Key::new(algorithm, key, TagLength::Truncated32).unwrap(),
        );
        let key = gcm::Key::new(algorithm, key, TagLength::Truncated32).unwrap();
        let iv = gcm::Iv::assume_unique_for_key(&[0; 12]).unwrap();
        key.seal_in_place_separate_tag(iv, b"", &mut [0u8; 16384])
            .unwrap();
        entry::drop_gcm_key(r, "long", key);
        let key = &[0xffu8; 32][..len];
        entry::drop_aes(r, "-", cipher::Aes::new(algorithm, key).unwrap());
        entry::drop_aes_ctr(r, "-", cipher::AesCtr::new(algorithm, key, 128).unwrap());
        entry::drop_aes_cbc_encrypting_key(
            r,
            "-",
            cipher::AesCbcEncryptingKey::new(algorithm, key).unwrap(),
        );
        entry::drop_aes_cbc_decrypting_key(
            r,
            "-",
            cipher::AesCbcDecryptingKey::new(algorithm, key).unwrap(),
        );
    }
    entry::drop_chacha20(r, "-", cipher::ChaCha20::new(&[0xffu8; 32]));
    for algorithm in [
        &aead::quic::AES_128,
        &aead::quic::AES_256,
        &aead::quic::CHACHA20,
    ] {
        let key = &[0xffu8; 32][..algorithm.key_len()];
        entry::drop_quic_header_protection_key(
            r,
            "-",
            aead::quic::HeaderProtectionKey::new(algorithm, key).unwrap(),
        );
    }
    for (algorithm, len) in [
        (&key_wrap::AES_128, 16),
        (&key_wrap::AES_192, 24),
        (&key_wrap::AES_256, 32),
    ] {
        entry::drop_aes_kek(
            r,
            "-",
            key_wrap::AesKek::new(algorithm, &[0xffu8; 32][..len]).unwrap(),
        );
    }
}

fn main() {
    let mut r = Runner {
        out: std::io::BufWriter::new(std::io::stdout()),
        cases: 0,
    };
    agreement(&mut r);
    signatures(&mut r);
    key_pair(&mut r);
    kem(&mut r);
    hpke(&mut r);
    symmetric(&mut r);
    r.out.flush().unwrap();
    eprintln!("drop-cosim: {} drops", r.cases);
}
