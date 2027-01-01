<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://rind.kixel.me/wordmark.svg">
    <img width="160" src="https://rind.kixel.me/wordmark-light.svg" alt="rind">
  </picture>
</p>

<p align="center">
  <strong>Optimized crypto. Proven in Lean.</strong><br>
  Rind pairs fast Rust cryptography with machine-checked proofs, from the API down to assembly.
</p>

<p align="center">
  <a href="https://rind.kixel.me">Website</a> ·
  <a href="#benchmarks">Benchmarks</a> ·
  <a href="#use-rind">Use Rind</a> ·
  <a href="https://docs.rs/rind/">API docs</a> ·
  <a href="https://crates.io/crates/rind">crates.io</a>
</p>

## What does Lean prove?

Rind proves its cryptography in [Lean][lean], from the Rust API down to the assembly it ships. A proof holds for every possible input, not just the ones a test tries. [Coverage][coverage] varies by operation and CPU.

[Aeneas][aeneas] translates the Rust API into Lean, and instruction models specify what the assembly does—including [Kraken][kraken] on x86-64, Arm’s ASL via Sail on AArch64, and cosimulated models tested against real CPUs, Intel SDE, and QEMU. Some assembly arrives already proven, such as [s2n-bignum][s2n]’s.

Every ✓ is kernel-replayed in Lean with zero `sorry` and zero open hypotheses. Every reached Lean axiom is allowlisted in `proofs/allowed-axioms.jsonl` and published verbatim on [Foundations & Axioms][foundations], with superscript footnotes (**¹–⁶**) flagging any non-upstream trust-base dependency (plain ✓ uses audited upstream [foundations][trust] only).

Rind’s own ✓ means correct results and no panics. It doesn’t cover constant time or wiping keys: [coverage][coverage] shows what checks each operation’s constant time beside its proof.

- **[Correctness][theorem]** For every valid input, the result matches the specification.
- **[Constant time][ct-proof]** In assembly with a constant-time proof, branches and memory addresses never depend on secret data. Compiled Rust is mostly tested instead.
- **[Memory safety][bounds-proof]** Assembly reads and writes only its own buffers, and restores the registers its caller relies on.
- **[No panics][panic-proof]** Rust entry points with a panic proof never panic on any input within the proof’s stated limits. Lints and tests guard the rest.
- **[Input validation][theorem]** Rind returns an error for invalid parameters, such as a key of the wrong length.
- **[Zeroing][wipe-proof]** Dropping a key wipes all of it. Copies on the stack and in registers generally remain.

[Browse proofs by operation and CPU][coverage] · [Browse axioms & footnotes][foundations] · [Check the foundations][trust] · [Run the proofs][proofs]

## Benchmarks

<!-- comparison: `admin/bench-report render` writes this table -->
Across TLS 1.3 primitives, Rind is **1.35× faster than aws-lc-rs** and **2.10× faster than OpenSSL**.

Each row compares time to Rind on matching inputs. Lower is better.

| Algorithm | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| TLS 1.3 overall | 1.00× ◐ | 1.35× ◐ | 2.10× | 1.50× | 1.52× ◐ | 2.65× | 6.41× ◐ |
| AES-128-GCM | 1.00× ? | 1.63× | 1.92× | 1.62× | 1.90× | 3.09× | 14.38× |
| AES-256-GCM | 1.00× ? | 1.60× | 1.83× | 1.55× | 1.89× | 3.08× | 17.21× |
| ChaCha20-Poly1305 | 1.00× ? | 1.22× | 1.50× | 1.18× | 2.14× | 4.03× | 3.04× ✓ |
| X25519 | 1.00× ? | 1.17× ◐ | 2.19× | 2.00× | 1.13× ◐ | 2.16× | 2.73× ✓ |
| ECDH P-256 | 1.00× ? | 1.17× | 1.96× | 1.27× | 1.25× | 5.83× | 6.83× ✓ |
| ML-KEM-768 | 1.00× ? | 1.85× | 3.95× | - | 1.38× | 8.95× | 2.98× |
| Ed25519 | 1.00× ? | 1.33× ◐ | 3.75× | 2.32× | 1.25× ◐ | 1.93× | 4.59× ✓ |
| ECDSA P-256 | 1.00× ? | 1.42× | 1.99× | 1.50× | 1.39× | 5.79× | 16.71× ✓ |
| RSA-PSS | 1.00× ◐ | 1.29× | 1.66× | 1.58× | 1.90× | 5.11× | 23.81× ✓ |
| ML-DSA keygen & sign | 1.00× ? | 1.59× | 6.78× | - | - | 8.79× | 2.32× |
| SHA-256 | 1.00× ? | 1.24× | 1.78× | 1.16× | 1.10× | 1.08× | 5.69× ✓ |
| HPKE for ECH | 1.00× | - | - | - | - | 2.56× | 6.81× |
| QUIC headers | 1.00× ? | 1.42× | - | 1.54× | - | - | - |
| X25519MLKEM768 | 1.00× | 1.54× | 3.03× | - | 1.30× | - | - |

Functional correctness: ✓ fully proven · ? open hypothesis or caveat · ◐ partly proven · `-` no measurement

aws-lc-rs has no public HPKE API.

Primitive benchmarks call the public C APIs of OpenSSL (`openssl-sys`) and BoringSSL (`boring-sys`) directly. They use the public Rust APIs of aws-lc-rs, ring, RustCrypto, graviola and libcrux. OpenSSL’s rustls handshakes and records use the `rustls-openssl` Rust provider.
<!-- end comparison -->

This is possible because formal proofs let LLMs hyper-optimize for specific architectures, CPU features and input sizes.

For example, AES-GCM on x86-64 matches ring and BoringSSL except when:

- Records are ≤ 64 bytes: ~3× faster seals and ~1.8× faster opens.
- The CPU has AVX-512: ~1.7× faster.

These niche optimizations are only feasible with LLMs to write them and proofs to check them.

**[Full benchmark matrix](https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md)** · [Methodology][method] · [Where other libraries win][gaps]

## Supported algorithms

| Use | Algorithms |
| --- | --- |
| Authenticated encryption | AES-128/192/256-GCM, ChaCha20-Poly1305, XChaCha20-Poly1305 |
| Ciphers and key wrapping | AES block, AES-CTR, AES-CBC, AES-KW, AES-KWP, ChaCha20, QUIC header protection |
| Public-key encryption | HPKE, RSA-OAEP |
| Key agreement | X25519, ECDH on P-256, P-384 and P-521 |
| Signatures | Ed25519, ECDSA on P-256, P-384 and P-521, RSA-PSS, RSA PKCS#1 v1.5 |
| Post-quantum signatures | ML-DSA-44/65/87 |
| Key encapsulation | ML-KEM-512/768/1024, X-Wing |
| Hybrid TLS groups in rustls | X25519MLKEM768, secp256r1MLKEM768, secp384r1MLKEM1024 |
| Hashes and MACs | SHA-256, SHA-384, SHA-512, SHA-512/256, SHA3-256/384/512, HMAC |
| Key derivation and passwords | HKDF, PBKDF2 |
| Legacy compatibility | MD5, SHA-1 |

## Use Rind

Rind needs only Rust. To switch, find your library
below and edit `Cargo.toml`. Or use the [Rust API][docs] directly.

### ring

Replace the dependency and keep your `ring` imports.

```toml
ring = { package = "rind-ring", version = "0.17" }
```

### aws-lc-rs

Replace the dependency and keep your `aws_lc_rs` imports.

```toml
aws-lc-rs = { package = "rind-aws-lc-rs", version = "1" }
```

### rustls

Disable the default provider and install Rind’s provider once at startup.

```toml
rustls = { version = "0.23", default-features = false, features = ["std", "tls12"] }
rind-rustls = "0.23"
```

```rust,ignore
rind_rustls::default_provider().install_default().unwrap();
```

A second install in one process fails, so tests should ignore its error, and a
library should pass the provider to `builder_with_provider` instead.

### rcgen

Use `rind_rcgen::KeyPair` to generate keys. Set certificate serial numbers explicitly.

```toml
rcgen = { version = "0.14", default-features = false }
rind-rcgen = "0.14"
```

[Migration guides and compatibility][switch] · [Build times and binary sizes][build-cost]

### Rust API

```sh
cargo add rind
```

Sign and verify a message with the [Rust API][docs].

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

### With an agent

Paste this into your coding agent in the repository you want to migrate.

```text
Move this repository from ring or aws-lc-rs to rind, following
https://raw.githubusercontent.com/kixel-ai/rind/main/docs/migrating/agent-playbook.md
```

## Before you depend on it

Proof coverage depends on the operation, CPU and operating system.
Rind was built with AI coding agents. It has had no independent security
audit and has no FIPS 140-3 validation.

## Security

[Report a vulnerability privately][security] or start a review with the
[threat model][audit]. [Testing][testing] covers known vectors, comparisons
against independent implementations and checks for secret-dependent branches
and memory accesses.

### Wiping keys

Rind wipes keys, keyed state, private-key-derived heap scratch, and RSA-OAEP
plaintexts on drop.
This limits how long secrets stay in freed memory. Messages, digest contexts
and copies on the stack or in registers generally remain untouched. RSA-OAEP
plaintexts are the exception among message values.

### Data-independent timing

On Arm CPUs with DIT, Rind enables it while handling secrets and restores
it on return. To pay that cost once per batch, hold a guard on the calling
thread.

```rust
let _dit = rind::cpu::Dit::hold();
```

The guard is not `Send`, so in a multi-threaded async runtime hold it between
`.await`s, never across one.

### Debug builds

Some dependencies branch on secrets in debug builds. Before using real keys
in one, add [these profile overrides][debug-builds] to your workspace.

## Supplying randomness

Rind uses `getrandom` 0.4. See [Web Crypto, custom sources and seed inputs](https://github.com/kixel-ai/rind/blob/main/docs/randomness.md).

## Versions

Rust 1.90+. Before 1.0, minor releases can break the API. Patch releases preserve it.
See [stability][stability] and [platforms][platforms].

## Contributing

[Documentation index][docs-index] · [Build and test Rind][contributing] · [Algorithm sources][algorithms] · [Launch post][launch-post]

## Built on great work

Rind began as a fork of Joe Birr-Pixton’s [Graviola]. See [sources and proof coverage][sources] for upstream contributions.

## License

Rind’s own code is available under Apache-2.0 OR ISC OR MIT-0. Third-party
code retains its original licenses, listed in [LICENSE].

[lean]: https://lean-lang.org/
[s2n]: https://github.com/awslabs/s2n-bignum
[kraken]: https://github.com/AeneasVerif/kraken
[aeneas]: https://github.com/AeneasVerif/aeneas
[theorem]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/AesGcmApi.lean
[ct-proof]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/AesGcmAvx2Asm.lean
[bounds-proof]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/AesGcmAvx2Update.lean
[wipe-proof]: https://github.com/kixel-ai/rind/blob/main/proofs/docs/release-rust.md
[panic-proof]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/PanicFree.lean
[coverage]: https://rind.kixel.me/verified
[foundations]: https://rind.kixel.me/foundations
[method]: https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#methodology
[trust]: https://rind.kixel.me/rigor#foundations
[switch]: https://rind.kixel.me/from
[Graviola]: https://github.com/ctz/graviola
[docs]: https://docs.rs/rind/
[LICENSE]: https://github.com/kixel-ai/rind/blob/main/LICENSE
[launch-post]: https://moq.dev/blog/rind/
[contributing]: https://github.com/kixel-ai/rind/blob/main/CONTRIBUTING.md
[docs-index]: https://github.com/kixel-ai/rind/blob/main/docs/README.md
[security]: https://github.com/kixel-ai/rind/blob/main/SECURITY.md
[gaps]: https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#known-gaps
[build-cost]: https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#build-cost
[testing]: https://github.com/kixel-ai/rind/blob/main/docs/audit/overview.md#checks-and-their-limits
[proofs]: https://github.com/kixel-ai/rind/blob/main/proofs/README.md
[algorithms]: https://github.com/kixel-ai/rind/blob/main/ALGORITHMS.md
[sources]: https://github.com/kixel-ai/rind/blob/main/ALGORITHMS.md#sources
[platforms]: https://github.com/kixel-ai/rind/blob/main/docs/platforms.md
[debug-builds]: https://github.com/kixel-ai/rind/blob/main/docs/platforms.md#debug-builds
[audit]: https://github.com/kixel-ai/rind/blob/main/docs/audit/overview.md
[stability]: https://github.com/kixel-ai/rind/blob/main/docs/stability.md
