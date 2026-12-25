# Proofs of rind's Rust

Lean proofs that rind's own Rust computes its specified result, composed with
the published proofs of the routines it imports, so that an operation's whole
computation is proven. [Charon](https://github.com/AeneasVerif/charon) and
[Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust to Lean, and
the theorems are about that translation.

`just prove`, which needs x86_64 Linux with
AVX2 (aarch64 macOS and native x86_64 Windows run `admin/prove lean`, as
[TESTING.md](../TESTING.md) describes), translates the Rust and checks
every proof against the translation, after the HOL Light proofs below and
`admin/prove bytes`, which checks that each imported routine those proofs
build on, from s2n-bignum, Vale, and aws-lc, is in rind's build the object
code its own proof is about. For x86_64's `bignum_mul_p521`, `admin/prove lean`
checks the HOL Light object and the built inline block against the two
programs of [the equivalence proof](Rind/X86_64/MulP521.lean).
The `prove` workflow checks every proof on Sundays at 18:00 UTC, and every night
those that main has not passed on the same inputs. A push to main checks
them only when it lands a release PR. Nights and pushes reuse matching passes. On a miss, the
self-hosted Lean job replays each module that changed, or imports one that did,
through a fresh kernel, and audits every module's axioms. A failure alerts and
blocks publication of the affected release. A PR runs `just prove lean --changed`, which
[TESTING.md](../TESTING.md) describes. While editing a proof, `admin/prove lean
Rind.X86_64.AesGcm` (any Lean modules) builds only those modules and what they
import. It runs the translation and copy checks for the selected architectures.
The special target `RindIsa.Rust` runs [all RindIsa ELF checks](docs/release-rust.md#release-rust).
The weekly `admin/prove external-kernels` checks Rind roots with nanoda,
excluding the VG registration audits and their importers. Vendored modules
and ArmPilot are never roots. Exports include dependencies of the selected roots.
The same job checks each export whose axioms are a subset of `propext`,
`Classical.choice` and `Quot.sound` with [con-leche](https://github.com/leanprover/con-leche)
in verified mode. This includes axiom-free exports. Each must pass both kernels.
The audit and nanoda still check every export containing a reviewed pin or
a `bv_decide` certificate. Eligibility is per batch, including extra roots
and batches split after a resource limit. Proof marks are unchanged.
See the [external kernel evaluation](../admin/kernel-bench/README.md) for the
fixture and root-group results for con-leche and lean4lean.

`lakefile.toml` turns on Lake's artifact cache, which lives in the Lean
toolchain's directory under `~/.elan` and every checkout of a user shares, so
a new worktree hard-links, or across filesystems copies, the Mathlib and
Aeneas builds and the unchanged modules another checkout already fetched or
built rather than unpacking or building its own, `spec-server`'s compiled
objects and binary included. Lake finds that directory through elan, as in
the `prove` dev shell: a toolchain's `lake` run without elan on `PATH` keeps
a second cache in `~/.cache/lake` instead, unless `LAKE_CACHE_DIR` names the
first. The cache outlives the worktrees: uninstalling the old toolchain
after a bump with `elan toolchain uninstall` drops it, and `lake cache clean`
in `proofs/` empties it at any time, since each checkout keeps its own links
and its next build puts them back. `admin/prove` likewise keeps the Git directories
of the repositories Lake checks out in `~/.cache/rind/lake-packages`.

## What is proven

The x86_64 and aarch64 curve proofs use their own NIST or Curve25519
translation. The `*Agreement` and `*AgreementKeyLoad` modules apply them
through `Dispatch` and the shared Curves translation.

Each file covers one topic or algorithm family, so that parallel changes to different proofs edit different files. Paths in backticks are relative to `proofs/`. The files were one page, in about the order below, so "above" and "below" in one may mean another.

| Algorithm | File |
|---|---|
| X25519 and Ed25519 | [curve25519](docs/curve25519.md), and [BAIF's curve25519-dalek proofs](docs/curve25519-dalek.md) |
| P-256, P-384 and P-521 ECDH and ECDSA, with their DER | [nist](docs/nist.md) |
| RSA | [rsa](docs/rsa.md) |
| ML-KEM | [mlkem](docs/mlkem.md) |
| X-Wing | [xwing](docs/xwing.md) |
| ML-DSA | [mldsa](docs/mldsa.md) |
| SLH-DSA | [slhdsa](docs/slhdsa.md) |
| HPKE | [hpke](docs/hpke.md) |
| AES, header protection, CTR, CBC and key wrap | [aes](docs/aes.md) |
| AES-GCM | [aes-gcm](docs/aes-gcm.md) |
| ChaCha20 and ChaCha20-Poly1305 | [chacha20](docs/chacha20.md) |
| SHA-1, SHA-2, MD5, HMAC, HKDF and PBKDF2 | [hashes](docs/hashes.md) |
| SHA-3 and SHAKE | [sha3](docs/sha3.md) |
| Argon2id | [argon2](docs/argon2.md) |
| Panic freedom, of every API | [panic-freedom](docs/panic-freedom.md) |

| Backend or method | File |
|---|---|
| The portable backend | [portable](docs/portable.md) |
| 32-bit microcontrollers | [mcu](docs/mcu.md) |
| Assembly proven in Lean | [assembly](docs/assembly.md), on [x86_64](docs/assembly-x86_64.md) and [AArch64](docs/assembly-aarch64.md) |
| Assembly proven in HOL Light | [hol-light](docs/hol-light.md), on [x86_64](docs/hol-light-x86_64.md) and [armv7](docs/hol-light-armv7.md) |
| The AArch64 Sail model | [aarch64-sail](docs/aarch64-sail.md) |
| verified-garbage's models and specs | [vg](docs/vg.md) |
| Release code and drop glue | [release-rust](docs/release-rust.md) |

## What the proofs trust

- [Trust base](docs/trust-base.md): everything a theorem here rests on.
- [TCB & Axiom Ledger](docs/ledger.md): what checks each trusted item, `bv_decide`'s certificates included.
- [Hand models](docs/hand-models.md) of the Rust Aeneas cannot translate, and why each stays.
- [Generated axioms](docs/generated-axioms.md): how `admin/hol-axioms` restates HOL Light theorems.
- [The spec tests](docs/spec-tests.md): how `admin/spec-tests` tests the specs.

### Axiom ledger

`admin/ledger fix` writes these from the Lean files, and `admin/ledger check` fails when one is stale:

- axioms and hand models for [x86_64](ledger/x86_64.md), [AArch64](ledger/aarch64.md), [armv7](ledger/armv7.md), [the portable backend](ledger/portable.md), [microcontrollers](ledger/mcu.md), and [code they share](ledger/shared.md);
- [specs awaiting external grounding](ledger/specs.md);
- [API policies](ledger/policies.md), with the source of each limit;
- [hand models that compute on data](ledger/computing-hand-models.md), which block a ✓;
- [what the maintainer signed](ledger/reviews.md);
- [overrides of compiled code](ledger/compiled-code.md).

## Files

[Layout](docs/layout.md) says what each file and directory of `proofs/` holds.
