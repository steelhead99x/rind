<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/kixel-ai/rind/main/admin/wordmark.svg">
    <img width="280" src="https://raw.githubusercontent.com/kixel-ai/rind/main/admin/wordmark-light.svg" alt="rind: a curled strip of green graviola peel forms the r, followed by ind">
  </picture>
</p>

<p align="center">
  <strong>Cryptography slop. Fast and formally verified.</strong><br>
  A drop-in for ring and aws-lc-rs, and a rustls provider.
</p>

<p align="center">
  <a href="https://rind.kixel.ai"><img alt="Website" src="https://img.shields.io/badge/website-rind.kixel.ai-719500"></a>
  <a href="https://crates.io/crates/rind"><img alt="Latest release" src="https://img.shields.io/crates/v/rind"></a>
  <a href="https://docs.rs/rind/"><img alt="Documentation" src="https://img.shields.io/docsrs/rind"></a>
  <a href="https://github.com/kixel-ai/rind/actions/workflows/build.yml?query=branch%3Amain"><img alt="Build Status" src="https://img.shields.io/github/actions/workflow/status/kixel-ai/rind/build.yml"></a>
</p>

rind's goal is the fastest implementation of every mainline cryptographic
algorithm, with every path formally verified. Speed comes first: a path runs
the fastest code available and keeps whatever proofs it has until the rest
are written.

- 🏎️ **Fast.** rind matches or beats aws-lc-rs, ring, OpenSSL, and
  RustCrypto on [nearly every operation][benchmarks] they share, from the
  TLS handshake to each packet's AEAD.
- 🛡️ **Verified, and more each release.** Machine-checked proofs cover
  AES-GCM, ChaCha20-Poly1305, SHA-2, SHA-3, HMAC, HKDF, X25519, Ed25519,
  P-256, P-384, P-521, ML-KEM, and ML-DSA end to end on some or all x86_64 and
  aarch64 CPUs, including ML-KEM-768's fallback when verified-garbage reaches
  its sampling bound. rind's [Lean proofs][proofs] compose its Rust with
  s2n-bignum's and pyca/verified-garbage's proven assembly, as
  [Verified code][verified] lists.
- 🦀 **No C toolchain.** rind's assembly lives in Rust source: no C
  compiler, cmake, nasm, or perl, for the host or a cross target. A rustls
  client builds [faster][build-cost] over rind than over aws-lc-rs or ring.

## Benchmarks

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/kixel-ai/rind/main/benchmarks/overview-dark.svg">
  <img alt="Time over the fastest library's, by operation, library, and host" src="https://raw.githubusercontent.com/kixel-ai/rind/main/benchmarks/overview.svg">
</picture>

Each row is an operation and each column a library, with one square per
machine, from Zen 3 to Zen 5 and Arrow Lake, and Apple M4 and M5 Pro.
Green is the fastest library on that machine or within 10% of it, red is
over 8× slower, and a shield marks a formal proof: with a check where it
covers all the code (✓), a question mark where it rests on an assumption (?),
and half filled where it covers only part (◐).
[BENCHMARKS.md][benchmarks] has every time, build time, and binary size, and
[Known gaps][gaps] says what closes each place another library leads.

## Compared with the alternatives

<!-- comparison: `admin/bench-report render` writes this table -->
| Library | Build tools beyond rustc | Lacks, of the 26 algorithms benchmarked | Formally verified | Fastest, or within 10% |
|---|---|---|---|---|
| rind | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | none | [all: MD5; aarch64: AES-GCM (some CPUs), ChaCha20-Poly1305 (some CPUs), XChaCha20-Poly1305 (some CPUs), SHA-256 (some CPUs), SHA-512 (some CPUs), SHA-3, HMAC (some CPUs), HKDF (some CPUs), X25519 (some CPUs), Ed25519 (some CPUs), P-256 (some CPUs), P-384, P-521, ML-KEM (some CPUs, some operations), X-Wing (some CPUs), ML-DSA, OPRF (some CPUs), VRF (some CPUs), SLH-DSA (some CPUs); armv7: AES-GCM, ChaCha20-Poly1305, XChaCha20-Poly1305, SHA-256, SHA-1, HMAC (some operations), X25519, Ed25519; portable: SHA-256, SHA-512, SHA-3, HMAC, HKDF, ML-KEM; x86_64: AES-GCM (some CPUs), ChaCha20-Poly1305 (some CPUs, some operations), XChaCha20-Poly1305 (some CPUs, some operations), SHA-256 (some CPUs), SHA-512 (some CPUs), SHA-3, HMAC (some CPUs), HKDF (some CPUs), X25519 (some CPUs), Ed25519 (some CPUs), P-256, P-384, P-521, RSA (some CPUs), ML-KEM (some CPUs, some operations), X-Wing, ML-DSA (some CPUs), OPRF (some CPUs), VRF (some CPUs), SLH-DSA (some CPUs)](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) | [945 of its 977 times](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#speed) |
| [aws-lc-rs](https://github.com/aws/aws-lc-rs) | [cc](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | XChaCha20-Poly1305 (aws-lc has it, through aws-lc-sys), X-Wing, Blind RSA, OPRF, VRF, SPAKE2+, Argon2id, SLH-DSA | [x86_64: SHA-512 (some CPUs)](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) | [151 of its 733 times](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#speed) |
| [ring](https://github.com/briansmith/ring) | [cc](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | XChaCha20-Poly1305, SHA-3, MD5, P-521, ML-KEM, X-Wing, ML-DSA, HPKE, Blind RSA, OPRF, VRF, SPAKE2+, Argon2id, SLH-DSA | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) | [74 of its 464 times](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#speed) |
| [RustCrypto + dalek](https://github.com/RustCrypto) | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | none | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) | [56 of its 783 times](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#speed) |
| [OpenSSL](https://github.com/sfackler/rust-openssl) | [cc, pkg-config](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | XChaCha20-Poly1305, SHA-1, MD5, X-Wing, HPKE (OpenSSL has it, but the openssl crate does not), Blind RSA, OPRF, VRF, SPAKE2+ | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) | [41 of its 674 times](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#speed) |
<!-- end comparison -->

Algorithms count only what [BENCHMARKS.md][benchmarks] times, a proof counts
only when it covers an operation's whole computation, and the last column
counts each library's times against the fastest on the same machine.
OpenSSL's build tools link the system's library.

The table leaves out where the others lead:

- **FIPS 140-3.** aws-lc-rs's `fips` feature builds an AWS-LC-FIPS module:
  older releases build ones that hold [NIST certificates][aws-lc-fips], and
  the newest [AWS-LC-FIPS 4.x][aws-lc-rs-fips], which NIST is still
  reviewing. OpenSSL has a [validated FIPS provider][openssl-fips]. rind has
  no FIPS validation.
- **Audits.** ring was in scope of [Cure53's audit of rustls][rustls-audit],
  and NCC Group audited RustCrypto's [aes-gcm][rustcrypto-aes-gcm] and
  [chacha20poly1305][rustcrypto-chacha]. rind has had no third-party audit.
- **Maturity.** OpenSSL has run in production for decades, ring and
  aws-lc-rs for years; rind is new.

## Install

```toml
[dependencies]
# A rustls CryptoProvider. Turn off rustls's default features, which compile aws-lc-rs.
rind-rustls = "0.23"
rustls = { version = "0.23", default-features = false, features = ["std", "tls12"] }

# Or keep your code and rename the dependency: ring's and aws-lc-rs's APIs, name for name.
ring = { package = "rind-ring", version = "0.17" }
aws-lc-rs = { package = "rind-aws-lc-rs", version = "1" }

# Or use rind's own API.
rind = "0.5"
```

### With rustls

Install [rind-rustls][] at startup, then use rustls as normal:

```rust,ignore
rind_rustls::default_provider().install_default().unwrap();
```

### With an agent

Paste this into your coding agent, in your repository:

```text
Move this repository from ring or aws-lc-rs to rind, following
https://raw.githubusercontent.com/kixel-ai/rind/main/MIGRATE.md
```

It migrates on a local branch, reports the build time, binary size,
benchmarks, and tests before and after, and asks before opening a PR or
filing an issue. To migrate by hand, [MIGRATING.md][migrating] maps each
ring and aws-lc-rs item to rind's.

### Directly

The `rind` crate covers AEADs, key agreement and KEMs (including ML-KEM,
X-Wing, MLKEM768-P256, MLKEM1024-P384, and HPKE), signatures (ECDSA,
Ed25519, RSA, ML-DSA, SLH-DSA, blind RSA, and FROST), hashes, MACs, KDFs,
password hashing and PAKEs, OPRFs, VRFs, and AES key wrap;
[docs.rs][docs] documents every module. Each
algorithm is a constant or a type and each key type has one role, so misuse
fails to compile:

```rust
use rind::ecdsa::{KeyPair, PublicKey, sign, verify};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let key_pair = KeyPair::generate(&sign::P256_SHA256_ASN1)?;
    let signature = key_pair.sign(b"hello")?;

    let encoded = key_pair.public_key().as_ref();
    let public_key = PublicKey::new(&verify::P256_SHA256_ASN1, encoded)?;
    public_key.verify(b"hello", signature.as_ref())?;
    Ok(())
}
```

The linker keeps only the algorithms a program names, except that loading a
key of any kind (`rind::KeyPair::from_pkcs8`) names every signature
algorithm. The default features, `ml-dsa` and `slh-dsa`, keep the
post-quantum ones; with `default-features = false` they are left out and
their keys refused, unless another crate in the build turns them back on, as
rind-rustls and rind-aws-lc-rs do with `ml-dsa`.

## Adapters

Each crate's README shows its setup.

| Crate | For |
|---|---|
| [rind-rustls][] | a rustls `CryptoProvider` |
| [rind-ring][] | ring 0.17's API, name for name |
| [rind-aws-lc-rs][] | aws-lc-rs 1.x's API, name for name, for every item rind backs |
| [rind-dimpl][] | DTLS 1.2 and 1.3 through [dimpl](https://github.com/algesten/dimpl) |
| [rind-str0m][] | WebRTC through [str0m](https://github.com/algesten/str0m) |
| [rind-openmls][] | MLS through [OpenMLS](https://github.com/openmls/openmls) |
| [rind-jsonwebtoken][] | JWTs through [jsonwebtoken](https://github.com/Keats/jsonwebtoken) |
| [rind-object-store][] | S3, Azure, and GCS request signing through [object_store](https://github.com/apache/arrow-rs-object-store) |
| [rind-rcgen][] | certificates through [rcgen](https://github.com/rustls/rcgen) |
| [rind-rand-core][] | rind's random source as a [rand_core](https://github.com/rust-random/rand) RNG |
| [rind-digest][], [rind-aead][], [rind-signature][] | [RustCrypto](https://github.com/RustCrypto)'s `digest`, `aead`, and `signature` traits |
| [rind-kem][] | RustCrypto's `kem` traits for ML-KEM |
| [rind-python][], [pyrind-cryptography][] | Python, with rind's API or pyca/cryptography's `hazmat` API |

## Before you depend on it

rind was written with AI coding agents, and no one outside the project has
audited it. It is not FIPS 140-3 validated. [The comparison][comparison]
lists what the established libraries have that rind lacks, and where another
library is faster, [Known gaps][gaps] says why and what closes it.

## Security

Secret-dependent code runs in constant time, except for the Argon2id
addressing [RFC 9106 allows](SECURITY.md#what-counts), and
[TESTING.md][testing] lists the check each primitive gets.
[SECURITY.md][security] says how to report a vulnerability, and
[AUDIT.md][audit] is where a security review starts.

### Wiping keys

rind wipes keys, keyed state, and heap scratch derived from a private key on
drop, as aws-lc-rs does and ring does not. That shortens how long a key no
longer in use lingers in freed memory, swap, and core dumps; it does not
protect a key in use from an attacker who can read memory. Stack copies,
digest contexts, and messages are not wiped, except that
pyca/verified-garbage's ChaCha20-Poly1305 and ML-KEM-768 routines wipe their
own stack scratch, as their proofs include.

### Data-independent timing

On aarch64 CPUs with DIT, each rind call that handles a secret turns DIT on
at entry and restores it on return, as [Arm recommends][arm-dit]. On Apple
silicon from the M3, DIT also turns off the prefetcher that
[GoFetch](https://gofetch.fail/) leaks keys through. aws-lc-rs and ring
never set DIT. Toggling it costs up to about 60 ns a call on Apple silicon,
so a loop of small calls, such as sealing a batch of QUIC packets, can hold
it once for its thread:

```rust
let _dit = rind::cpu::Dit::hold();
```

The guard covers every rind call its thread makes, including those through
rind-rustls and the other adapters, and does nothing off aarch64.
`rind::cpu::Dit::with(|| ...)` holds one over a closure, and
`rind::cpu::Dit::batch(packets, |packet| ...)` over one batch of datagrams,
releasing it when the closure returns or unwinds. Each rind call already
toggles DIT at most once, however much it computes inside.

After setting DIT, rind runs the speculation barrier Apple asks for on
Apple's platforms: `sb` where the core has it, else `dsb nsh; isb sy`. On
any other aarch64 core it runs none, which is what the Arm architecture
requires (Arm ARM DDI 0487 M.d, sections C5.1.3.3 and B1.5.6): a write to
PSTATE.DIT takes effect in program order, and instructions run
speculatively after it count as running with DIT set. There, the guarantee
rests on that architectural rule alone; we have not tested it on any core
but Apple's, and Apple's cores are a separate case. The FIPS module's code
keeps Apple's barrier on every target, its glibc Linux cores included.
[The sources][dit-barrier] are collected for this split. Key wipes on drop
run without DIT: a wipe stores zeros and loads nothing secret.

## Platforms

rind has assembly for x86_64, aarch64, and 32-bit arm from ARMv7 on, and
portable Rust for every other architecture. It needs only the CPU features
its target enables at compile time. [PLATFORMS.md][platforms] lists the
tested targets and what each architecture runs without its optional
features.

## Supplying randomness

No rind call takes a random source. The default build draws from
[getrandom](https://docs.rs/getrandom/0.4) 0.4's `getrandom::fill`. The
FIPS module uses a DRBG that seeds and reseeds through the same function. An
application that treats its CSPRNG as a port, as a sandbox, a JavaScript
host, or a hexagonal design does, plugs its source into getrandom once for
the whole build, and rind then makes no system call for randomness of its
own.

- To draw from a JavaScript host's Web Crypto (`crypto.getRandomValues`,
  in the browser or Node 19 or later, on `wasm32-unknown-unknown`), turn on
  getrandom's `wasm_js` feature:
  `getrandom = { version = "0.4", features = ["wasm_js"] }`.
- To draw from the application's own source, on any target, use getrandom's
  custom backend, which calls a function the application defines. Set its
  cfg for the whole build, in `.cargo/config.toml` (or as `RUSTFLAGS`):

  ```toml
  [build]
  rustflags = ['--cfg', 'getrandom_backend="custom"']
  ```

  Cargo reads rustflags from one place only: `CARGO_ENCODED_RUSTFLAGS`,
  then `RUSTFLAGS`, then a `[target]` table's, then `[build]`'s, so either
  variable set in CI drops this cfg, and getrandom quietly draws from the
  operating system again.
  Put the cfg wherever the build takes its flags from.

  Then, with `getrandom = "0.4.4"` as a dependency (earlier 0.4 releases
  fail to compile on `wasm32-unknown-unknown` when `wasm_js` is also on, as
  `rind-ring`'s `wasm32_unknown_unknown_js` feature turns it on), define the
  function once, in the binary:

  ```rust
  #[unsafe(no_mangle)]
  unsafe extern "Rust" fn __getrandom_v03_custom(
      dest: *mut u8,
      len: usize,
  ) -> Result<(), getrandom::Error> {
      // SAFETY: getrandom passes `len` writable bytes, which may be
      // uninitialized, so they are zeroed before becoming a slice.
      let buf = unsafe {
          core::ptr::write_bytes(dest, 0, len);
          core::slice::from_raw_parts_mut(dest, len)
      };
      fill_from_port(buf)
  }

  // The application's CSPRNG, which must fill all of `buf` or fail.
  fn fill_from_port(buf: &mut [u8]) -> Result<(), getrandom::Error> {
      unimplemented!("fill {} bytes from the host", buf.len())
  }
  ```

  A build that sets the cfg without defining the function fails to link.

Keys can also come from bytes the application supplies, with no draw at
all, through constructors such as `ed25519::KeyPair::from_seed`,
`ml_dsa::KeyPair::from_seed`, `kem::DecapsulationKey::from_seed` (ML-KEM
and X-Wing), `vrf::KeyPair::from_seed`, `hpke::PrivateKey::derive`,
`agreement::PrivateKey::from_scalar`, and
`ecdsa::KeyPair::from_scalar_and_public_key`. ML-KEM can also
encapsulate from 32 fresh random bytes the caller draws, with
`kem::Message::from_random_bytes(&mut bytes).encapsulate(&key)` in place of
`EncapsulationKey::encapsulate`'s own draw. The other calls that need
fresh randomness, such as signing with ECDSA, ML-DSA, or RSA-PSS,
encapsulating with X-Wing, or sealing with a random nonce, still draw
through getrandom: none has a variant taking the nonce or salt from the
caller, since a reused or biased ECDSA nonce leaks the key.

## Versions

rind is below 1.0, so a minor release (such as 0.4 to 0.5) may break the
API, and a patch release adds API and fixes bugs. The changelog marks each
breaking change, and [MIGRATING.md][migrating] tracks the current API. The
minimum supported Rust version is 1.90; it rises only in a minor release,
and only to a Rust at least about a year old. Each adapter's version follows
the upstream it adapts ([CONTRIBUTING.md][releases]).
[STABILITY.md][stability] says what 1.0 waits on, and
[SECURITY.md][supported-versions] which releases get security fixes.

## Contributing

AI reviews and contributions are welcome. rind plans its work as quests,
Markdown files under [`quest/`][quests], with skills for Claude Code and
Codex. With [quest][quest-setup] installed, have your agent run
`/quest-plan` to propose a change or report a finding, or `/quest-start` to
take a quest from the backlog. [CONTRIBUTING.md][contributing] covers
building, testing, and how a PR lands.

## Learn more

- [ALGORITHMS.md][algorithms]: whose code runs each algorithm on each CPU,
  what of it is verified, and its sources and licenses.
- [ARCHITECTURE.md][architecture]: the API's design and the layers beneath it.
- [BENCHMARKS.md][benchmarks]: every time, build time, and binary size.
- [PLATFORMS.md][platforms]: the CPU features each architecture requires.
- [AUDIT.md][audit]: the threat model and what each check establishes.
- The [launch post][launch-post] on why rind exists, and
  [rind.kixel.ai](https://rind.kixel.ai), with a migration page per library.

## Built on great work

rind began as a fork of [Graviola] by Joe Birr-Pixton, and no longer tracks
it. **Graviola is an outstanding project**: a fast, carefully designed
cryptography library with a refreshingly simple Rust-only build. rind owes
it its starting point, much of its code, and the example it follows. If
Graviola covers your needs, please give it a look and support its authors.

**[aws-lc-rs] is excellent, too.** It is the library we would use if we did
not need to build without C. AWS-LC supplies many of rind's implementations,
and aws-lc-rs is our reference for behavior, differential tests, and
performance.

The credit for the underlying algorithms, implementations, and proofs
belongs to their authors, including [s2n-bignum], [pyca/verified-garbage],
[HACL\*], [libcrux], [fiat-crypto], and the other projects
[ALGORITHMS.md lists][sources]. rind's contribution is to distill and
integrate their work.

The rind logo is a tribute to [Graviola's fruit illustration][graviola-logo],
reimagined as a curled strip of its protective rind.

## License

rind's own code is licensed under Apache-2.0 OR ISC OR MIT-0. Code copied
from other projects keeps its source's license, which [LICENSE] lists.

[Graviola]: https://github.com/ctz/graviola
[graviola-logo]: https://github.com/ctz/graviola/blob/main/admin/picture.png
[aws-lc-rs]: https://github.com/aws/aws-lc-rs
[aws-lc-rs-fips]: https://github.com/aws/aws-lc-rs/blob/main/aws-lc-rs/README.md#fips
[aws-lc-fips]: https://github.com/aws/aws-lc/blob/main/crypto/fipsmodule/FIPS.md#validations
[openssl-fips]: https://openssl-library.org/source/
[arm-dit]: https://developer.arm.com/documentation/ka005181/1-0/
[rustls-audit]: https://github.com/rustls/rustls/blob/main/audit/TLS-01-report.pdf
[rustcrypto-aes-gcm]: https://github.com/RustCrypto/AEADs/tree/master/aes-gcm#security-notes
[rustcrypto-chacha]: https://github.com/RustCrypto/AEADs/tree/master/chacha20poly1305#security-notes
[s2n-bignum]: https://github.com/awslabs/s2n-bignum
[pyca/verified-garbage]: https://github.com/pyca/verified-garbage
[HACL\*]: https://github.com/hacl-star/hacl-star
[libcrux]: https://github.com/cryspen/libcrux
[fiat-crypto]: https://github.com/mit-plv/fiat-crypto
[docs]: https://docs.rs/rind/
[quest-setup]: https://github.com/moq-dev/quest/blob/main/SETUP.md
[LICENSE]: https://github.com/kixel-ai/rind/blob/main/LICENSE
[rind-rustls]: https://github.com/kixel-ai/rind/tree/main/rind-rustls
[rind-ring]: https://github.com/kixel-ai/rind/tree/main/rind-ring
[rind-aws-lc-rs]: https://github.com/kixel-ai/rind/tree/main/rind-aws-lc-rs
[rind-dimpl]: https://github.com/kixel-ai/rind/tree/main/rind-dimpl
[rind-str0m]: https://github.com/kixel-ai/rind/tree/main/rind-str0m
[rind-openmls]: https://github.com/kixel-ai/rind/tree/main/rind-openmls
[rind-jsonwebtoken]: https://github.com/kixel-ai/rind/tree/main/rind-jsonwebtoken
[rind-object-store]: https://github.com/kixel-ai/rind/tree/main/rind-object-store
[rind-rcgen]: https://github.com/kixel-ai/rind/tree/main/rind-rcgen
[rind-rand-core]: https://github.com/kixel-ai/rind/tree/main/rind-rand-core
[rind-digest]: https://github.com/kixel-ai/rind/tree/main/rind-digest
[rind-aead]: https://github.com/kixel-ai/rind/tree/main/rind-aead
[rind-kem]: https://github.com/kixel-ai/rind/tree/main/rind-kem
[rind-signature]: https://github.com/kixel-ai/rind/tree/main/rind-signature
[rind-python]: https://github.com/kixel-ai/rind/tree/main/rind-python
[pyrind-cryptography]: https://github.com/kixel-ai/rind/tree/main/rind-python/cryptography
[quests]: https://github.com/kixel-ai/rind/blob/main/quest/README.md
[launch-post]: https://moq.dev/blog/rind/
[contributing]: https://github.com/kixel-ai/rind/blob/main/CONTRIBUTING.md
[releases]: https://github.com/kixel-ai/rind/blob/main/CONTRIBUTING.md#releases
[supported-versions]: https://github.com/kixel-ai/rind/blob/main/SECURITY.md#supported-versions
[security]: https://github.com/kixel-ai/rind/blob/main/SECURITY.md
[migrating]: https://github.com/kixel-ai/rind/blob/main/MIGRATING.md
[benchmarks]: https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md
[gaps]: https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#known-gaps
[comparison]: https://github.com/kixel-ai/rind/blob/main/README.md#compared-with-the-alternatives
[build-cost]: https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost
[verified]: https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code
[testing]: https://github.com/kixel-ai/rind/blob/main/TESTING.md#primitives
[proofs]: https://github.com/kixel-ai/rind/blob/main/proofs/README.md
[algorithms]: https://github.com/kixel-ai/rind/blob/main/ALGORITHMS.md
[sources]: https://github.com/kixel-ai/rind/blob/main/ALGORITHMS.md#sources
[platforms]: https://github.com/kixel-ai/rind/blob/main/PLATFORMS.md
[architecture]: https://github.com/kixel-ai/rind/blob/main/ARCHITECTURE.md
[audit]: https://github.com/kixel-ai/rind/blob/main/AUDIT.md
[dit-barrier]: https://github.com/kixel-ai/rind/blob/main/benchmarks/apple-dit-barrier.md
[stability]: https://github.com/kixel-ai/rind/blob/main/STABILITY.md
