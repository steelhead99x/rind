# Third-party audit scope

What an outside security audit of rind covers, in which order, and what it
need not redo. rind has had no third-party audit. [docs/audit/overview.md](overview.md) is the
guide to what is there to review: the threat model, where the code came from,
and what each automated check establishes. This page turns it into an
engagement: a phased scope, an inventory of what each phase reads, how to
reproduce what the project's own checks say, and where the auditor's time buys
the most.

Nothing here commissions an audit or promises one. The decisions an
engagement needs, such as the firm, the budget, and whether the report is
public, are the maintainer's and are not made here.

## Phases

The scope is two phases, so the first engagement can be small and its findings
shape the second.

- **Phase 1** is what a TLS or QUIC deployment on rind runs on, and what
  everything else stands on: the `low` kernels (assembly, intrinsics, and the
  portable and generic Rust beside them), the `mid` primitives and
  constructions, the `high` keys, signatures, encodings, and hashes that a
  caller's bytes reach first, the `rind-rustls` provider boundary, and the
  formal-verification trusted computing base (what a proof assumes rather than
  proves).
- **Phase 2** is the rest of what rind publishes: ML-DSA, PBKDF2,
  and the other adapters.

The ML-DSA PKCS#8 loader is in Phase 1: `rind-rustls` enables rind's
`ml-dsa` feature and loads every PKCS#8 key through rind, so a hostile key
reaches it. The loader sits inside `high/signature/ml_dsa.rs` and calls the
key expansion in `mid/mldsa.rs`, so those two files count whole, signing and verifying code included, with the `low` ML-DSA
kernels that loading reaches (the transform, reduction, norm check, and
sampling ones). The kernels only signing and verifying run stay in Phase 2.

ML-KEM is in Phase 1, not Phase 2, because `rind-rustls` offers
`X25519MLKEM768` first by default, so a handshake runs it whenever the
peer negotiates it. HPKE is in Phase 1 for the same reason: `rind-rustls`
backs rustls's HPKE trait with rind's `hpke` module, which a client using
Encrypted ClientHello runs.

Phase 1 comes first because a flaw there reaches every user, and because Phase
2's algorithms and adapters call Phase 1's code: an auditor who has read it
reads them faster.

### Inventory

`admin/audit-scope table` prints each phase's files and lines by area. Run it at
the commit the audit names. It counts physical lines of tracked files.
`admin/audit-scope files [1|2]` prints every file in a phase with its area,
lines, and whether it is generated, tab-separated, for an auditor's own
spreadsheet. Review rind's hand-written registrations and helpers in
`VgOwned/` directly. The VG importer generates `VerifiedGarbage/` and the `Rind/VgAudit/` pins.
Review the imported `TCB/`
instruction models and `Spec/` contracts as assumptions even though the
importer checks their provenance. The kernels check the implementations,
registrations and proofs against them.

"Generated" is code an importer or `admin/parse-asm` writes, or
an imported `.s` file; `admin/regenerate` fails if it differs from what the
importer writes at its pin, so a reviewer reads the importer and its pin
([docs/audit/overview.md's Provenance](overview.md#provenance)), not the output. rind's
structured copy of aws-lc's aarch64 ChaCha20-Poly1305
(`rind/src/low/aarch64/chacha20poly1305/`) is hand-written: no importer
writes it. So are its x86_64 structured copies of aws-lc's
`poly_hash_ad_internal` (`poly_hash_ad.s`) and 8x square
(`sqr8x_mont.s`, `sqr8x_internal.s`, `sqrx8x_mont.s`, and
`sqrx8x_internal.s`, in `rind/src/low/x86_64/`). rind's structured copies of aws-lc's x86_64 seal and open, AVX2 and SSE4.1
(`rind/src/low/x86_64/chacha20poly1305/`), are generated, by
`admin/chacha20poly1305-x86/generate`, which a reviewer reads with the Lean
programs it also writes, and which fails if the aws-lc text it copies
changes. So are rind's structured copies of BoringSSL's AVX2 and AVX-512 AES-GCM update
kernels (`rind/src/low/x86_64/aes_gcm_vaes/`), by
`admin/aes-gcm-x86/generate`. Hand-written lines include each file's inline unit tests. Tests under `rind-tests/tests` and
`rind/src/test`, vectors, fuzz targets, and tooling are not counted, since
they are not what ships. The Lean split is by file name, from
[the proofs' directory map](../../proofs/README.md#what-is-proven), and is a reading aid:
the trust base's own list, [`proofs/docs/trust-base.md#trust-base`](../../proofs/docs/trust-base.md#trust-base),
is authoritative.

`admin/audit-scope table` also counts the Lean `axiom` declarations and any `sorry`.
[`proofs/allowed-axioms.jsonl`](../../proofs/allowed-axioms.jsonl) lists the
reviewed ones a proof may use beyond Lean's three standard axioms and the
separately checked `bv_decide` certificates, as
[the ledger](../../proofs/docs/ledger.md#tcb--axiom-ledger) explains.

### Phase 1 in more detail

Where the hand-written lines are, and what the reviewer does with each:

- **`low` assembly glue and hand-written kernels** (`low/x86_64`,
  `low/aarch64`). The hand-written part is Rust
  `asm!` and intrinsics for what rind wrote itself (marked ⚡ or "rind" in
  [ALGORITHMS.md](../../ALGORITHMS.md)), the Rust that calls imported routines, CPU
  dispatch (`cpu.rs`, `entry.rs`), and the `Mcdt`/DIT guards. The generated
  part is read as its importer and pin.
- **`low/generic` and `low/portable`**: pure-Rust arithmetic and the backend
  that runs wherever rind has no assembly. These are the code a non-x86_64,
  non-aarch64 deployment runs, and they are the only code Miri executes.
- **`mid`**: constructions over the kernels: AEADs, SHA-2 and SHA-3, the NIST
  curves, X25519, Ed25519, RSA (with its key-size floors), ML-KEM, and the
  random source. Its generated lines are the NIST curves' precomputed tables
  (`admin/p256-precomp` and its siblings).
- **`high`** (the Phase 1 half): key and signature types, ASN.1, PKCS#1/#8,
  SEC1, and SPKI parsing, ECDSA, RSA, hashing, and constant-time compare. It
  is where hostile bytes first arrive, so it is in the first engagement even
  though it holds no assembly.
- **`rind-rustls`**: the provider boundary: cipher suites, key exchange
  groups, signing and verification, the ticketer, and HPKE. Its API is
  rustls's `aws_lc_rs` provider's item for item, so the review is of what
  differs; its README lists those differences (for example, the ticketer's
  XChaCha20-Poly1305 and the NIST HPKE suites' refusals).
- **Formal-verification TCB**: the Lean files that state axioms, the hand
  models and transliterated specs, and verified-garbage's ISA models, plus
  rind's HOL Light proofs of its own assembly. The proofs themselves are
  machine-checked; the auditor reads what they assume and what they are
  about, not their bodies ([below](#what-is-machine-checked-and-what-needs-a-human)).
  The HOL Light row counts the files of rind's s2n-bignum fork that rind wrote.
  The fork also edits upstream's x86 model files (`instruction.ml`, `decode.ml`,
  `x86.ml`, and `simulator.ml`, for `RORX`, `ANDN`, the SHA-NI instructions, and
  others): those edits are in Phase 1 too, but are not counted, since the files
  are upstream's. Read the diff from the base commit that
  [`thirdparty/s2n-bignum/RIND.md`](../../thirdparty/s2n-bignum/RIND.md) names, in the
  sections it lists.

## Reproducing the project's own checks

Use a clean clone with [Nix](https://nixos.org) and the host Quest CLI.
[CONTRIBUTING.md](../../CONTRIBUTING.md#building-and-testing) explains how to select
the locked Quest revision for the full gate. The [review guide](overview.md#checks-and-their-limits) explains each check's limits. The ones an auditor will want:

| What | Command | Notes |
|---|---|---|
| Unit tests, vectors, differential tests | `nix develop --command cargo nextest run --workspace` | Wycheproof, CAVP, ACVP, CCTV, and RFC vectors, and aws-lc-rs as a differential oracle. `SLOW_TESTS=1` adds the large sets. |
| CI's whole gate | `nix develop --command just ci --all` | CI's gate over every crate, with the lints, structure, license, adapter-API, and constant-time scans among them. `just ci` and `just check` pick checks from the branch's diff, so on a clean checkout of a tag they can skip the ones a source change would trigger. |
| Constant time under valgrind | `sh/subshell.sh ctgrind -- admin/ctgrind` | Nightly in CI on x86_64 and aarch64, weekly elsewhere. Sees only the paths the tests take. |
| Constant time, symbolically | `sh/subshell.sh binsec -- admin/ct-binsec` | Nightly in CI on x86_64 and aarch64, weekly on the portable backend. Checks each `ct_binsec_...` region for every secret. |
| Constant time under SDE and qemu | `sh/subshell.sh sde -- admin/ct-sde`; `sh/subshell.sh ct-qemu-aarch64 -- admin/ct-qemu --target aarch64-unknown-linux-gnu`; `sh/subshell.sh ct-qemu-i686 -- admin/ct-qemu --target i686-unknown-linux-gnu` | The AVX-512, VAES, SHA extension, and aarch64 paths valgrind cannot run, and the portable backend on i686. |
| Variable-time instructions | `sh/subshell.sh ct-vartime -- admin/ct-vartime` | Scans release builds for divisions and floating point (see [scan rules](../../admin/ct-vartime.toml)). |
| Windows' stack | `sh/subshell.sh ct-vartime -- admin/win64-stack` | Disassembles the x86_64 release build for Windows, where nothing may be kept below the stack pointer. |
| HOL Light and Lean proofs | `sh/prove.sh`, on x86_64 Linux with AVX2 (aarch64 macOS runs only `admin/prove lean`, per [the proof guide](../../proofs/README.md)) | Also `admin/prove bytes`, which checks the release build holds the bytes each proof is about. A full run leaves out two checks that need their own: `admin/prove cosim` (rind's x86 model instructions against the CPU, and the Lean x86_64 models' flags against upstream HOL Light's on fixed register cases, on x86_64 with AVX2) and `sh/subshell.sh vg -- admin/prove vg` (pyca/verified-garbage's code against its Lean models, for the host's target). |
| Imported code matches its pin | `sh/subshell.sh regenerate -- admin/regenerate` | Reruns every importer; fails on a difference. |
| Zeroing and heap scratch | `nix develop --command cargo nextest run -p rind-tests --test zeroing --test heap_scratch` | |

The audit should name a commit, ideally a release tag, and the auditor should
report the commit each finding was made at, since the proofs and `regenerate`
pins move.

## Threat model

[docs/audit/overview.md's threat model](overview.md#threat-model) is the audit's: an attacker
who chooses every input and measures how long operations take, remotely and
from the same host. rind's promises are the four in
[SECURITY.md's "What counts"](../../SECURITY.md#what-counts): hostile input is an
error, never a panic or an unbounded cost; secret-dependent code is constant
time; results are correct; and keys, keyed state, RSA-OAEP plaintexts, and heap
scratch derived from a private key are wiped. A finding against any of the four is a finding.

Outside it, as docs/audit/overview.md lists: fault injection, power and electromagnetic
analysis, speculative execution beyond the constant-time rule, a compromised
toolchain or dependency, a compiler other than CI's, a CPU or operating system
that breaks the constant-time assumptions [docs/platforms.md](../platforms.md)
describes, the random source rind trusts through `getrandom` (the operating
system's by default, or the one the application builds getrandom with), and a
caller's misuse the API permits. An auditor who finds the model wrong, or a promise with an
unreasonable exception, should say so; the model is part of what is audited.

## What is machine-checked, and what needs a human

[docs/audit/overview.md's "Checks and their limits"](overview.md#checks-and-their-limits) lists
what each check does and does not establish. For an auditor, the useful cut is
by property.

| Property | Machine-checked | Needs a human |
|---|---|---|
| Functional correctness of imported assembly | The published proofs of s2n-bignum and mlkem-native (HOL Light), HACL\* and Vale (F\*), fiat-crypto (Coq), and aws-lc-verification (SAW); for s2n-bignum's, mlkem-native's, Vale's, and aws-lc's routines `admin/prove bytes` checks that the release build holds the bytes the proof is about | That each proof's specification is the standard's, and that its preconditions hold at every call. Upstream's own CI runs its proofs. `admin/prove hol-light` runs only rind's own and forked ones. |
| Functional correctness of rind's own assembly | rind's HOL Light proofs for the routines [`proofs/docs/hol-light.md`](../../proofs/docs/hol-light.md#hol-light-proofs) lists | Every hand-written routine without a proof (the ⚡ and "rind" cells of [ALGORITHMS.md](../../ALGORITHMS.md)), where vectors, differential tests, and fuzzing are the only checks. This is the largest Phase 1 item. |
| Functional correctness of rind's Rust | Lean proofs over Charon and Aeneas's translation, for the operations [docs/benchmarks.md's verified code](../benchmarks.md#verified-code) lists | That the translation is faithful, that each hand model computes what the Rust it quotes does, that each restated upstream theorem is the upstream statement, and that each transliterated spec is the standard. These are the [trust base](../../proofs/docs/trust-base.md#trust-base). |
| Correspondence of assembly to its call sites | `low::abi` (calling convention), `low::guard_pages` (bounds, on Unix), `admin/prove bytes` (clobbers and bytes) | The `asm!` operand constraints and `unsafe` contracts, which `low::inline_assembly_safety` argues; the `unsafe` blocks themselves ([docs/audit/overview.md's table](overview.md#unsafe)). |
| Constant time | valgrind, SDE, qemu, BINSEC, and `ct-vartime` over the paths each can run. s2n-bignum supplies `_SAFE` theorems for the routines it proves. Lean checks Linux aarch64 traces for VPAES key setup, block operations, CTR and CBC, NEON GHASH setup and update, and scalar SHA-256. BINSEC uses the GHASH update contract. | Whatever no tool reaches: wasm; macOS, iOS, Windows, and Android builds; every secret the tests do not mark; the `Mcdt` and DIT handling around the multiplier and the Apple speculation barrier. |
| Memory safety | CI checks the [`unsafe` inventory](overview.md#unsafe). Miri and sanitizers check portable and Rust code. Guard pages check kernel accesses. | Assembly, which the dynamic tools do not instrument. |
| Hostile input | Wycheproof, fuzzing against aws-lc-rs and adapter fuzzers that edit handshakes in flight | Verify that no parser, loop or allocation scales with attacker-controlled lengths beyond the documented API bounds. |
| Wiping | `rind-tests/tests/zeroing.rs` and `heap_scratch.rs` over the values they drop and the blocks they free | That every key type, and every heap scratch derived from a private key, is covered; that the wipe survives the optimizer in builds CI does not make. |
| API misuse resistance | Types make some misuse a compile error; `admin/adapter-api` checks the adapters' public items against upstream | Whether a caller can still do the unsafe thing by the API's intended route: nonce handling, key reuse, error types that distinguish what they should not (oracles in RSA, ECDSA, and AEAD failures). |
| Randomness | Random bytes have neither vectors nor a differential test | The `getrandom` use and behavior across `fork`. |
| CPU dispatch | The native tiers in [build.yml](../../.github/workflows/build.yml) and the SDE tiers in [x86-cpu.yml](../../.github/workflows/x86-cpu.yml) | That every feature check selects only code the CPU, and the compile-time target, can run, and that no feature is assumed from another's presence. |

### Where Phase 1 should spend its time

In this order, which is [docs/audit/overview.md's "Where the checks are thinnest"](overview.md#where-the-checks-are-thinnest)
restated as a work list:

1. rind's own hand-written arithmetic with no proof, the ⚡ and "rind" cells of
   ALGORITHMS.md, such as parts of P-384 and P-521 and the
   portable RSA multiplication but its Montgomery products on 64-bit limbs
   and, as the MCU translation runs them, on 32-bit limbs.
2. A hand port of aws-lc's integer GHASH, and rind's own bitsliced AES. For bitsliced AES and integer GHASH, focus on constant time.
   Lean covers both's functional correctness on x86_64, and the AES's on the portable backend.
3. Imported assembly, and rind's structured copies of it, on each path without a
   ✓ in [ALGORITHMS.md](../../ALGORITHMS.md). `benchmarks/verified/` says
   what each proof covers and assumes. Read the generated copies through their
   generators, such as `admin/chacha20poly1305-x86/generate`.
4. The Lean trust base: for each restated axiom, that it is the upstream
   theorem at the pinned revision, or for a proof rind's fork changes, as
   [`thirdparty/s2n-bignum/RIND.md`](../../thirdparty/s2n-bignum/RIND.md) lists,
   the fork's theorem, with the preconditions rind's call sites meet; for each hand model, that it is what the Rust it quotes does; for
   each transliterated spec, that it is the standard; and for
   each family under `aapcs64_call` and `sysv_x86_64_call`, that each entry in
   `Generated/<Family>Linked.lean`, `Generated/Vg<Family>Linked.lean` and
   each architecture’s `Abi/<Family>.lean` names the right
   wrapper, code, input layout, permitted changes and output locations.
   `CallDesc` entries take their meaning from `Rind/CallDesc.lean`,
   `Rind/Aarch64/Machine.lean`, `Rind/Aarch64/Aapcs64.lean`,
   `Rind/Aarch64/Aapcs64Result.lean` and
   `Rind/X86_64/SysV.lean`: check that these
   assume only what Rust guarantees and keep all that Rust relies on.
   `admin/aarch64-words` compares the words in `Rind/Aarch64/Release/`, which the
   aarch64 entries name, with the release build.
   For ChaCha20-Poly1305, check
   the AAD and message bounds, the `Data` struct layout and alignment, the
   aliased in-place pointer, and the key, nonce and tag locations.
   For the ChaCha20 stream, check the 768-byte state, the key and counter-nonce
   words read as little-endian bytes, the data bound and the `u32` result.
   For aarch64 VPAES, compare each generated call's key lengths and round
   counts with its adapter's `# Safety` section, and the key's layout with the
   Rust struct, including the units of each length.
   For short AES-GCM, check the two byte counts and the tag in x0 and x1.
   Check that the generated NEON GHASH
   update takes a byte count and the PMULL update takes a block count.
   Compare the four generated `ChaCha20Poly1305Linked` calls with the SysV
   wrappers, including the aliasing pointers, static, available stack and
   tag in rdx:rax. Compare the four generated `VaesUpdateLinked` calls of the
   AES-GCM update kernels with the wrappers in `aes_gcm_vaes.rs`, and
   `AesKeyLayout.lean`'s key records with the Rust structs in `aes.rs`.
5. `high`'s parsers and the `rind-rustls` boundary, as hostile-input code.
6. CPU dispatch, `Mcdt`, and DIT: the code that decides which of the above runs
   and in what mode.
7. The constant-time gaps: builds and primitives no tool reaches, and the
   secrets the tests do not mark.

## Out of scope

For both phases:

- The upstream proofs themselves. The HOL Light, F\*, Coq, and SAW proofs that
  s2n-bignum, HACL\*, Vale, fiat-crypto, and aws-lc-verification publish are
  taken as theorems, as the Lean proofs take them as axioms. The auditor
  checks that rind restates them faithfully and runs the object code they are
  about. The s2n-bignum proofs rind's fork changes, which its `RIND.md` lists,
  are in scope, and `admin/prove hol-light` checks them.
- Third-party crates rind links (`getrandom`, with what it links, and the optional `zeroize`) beyond how rind calls them.
  [docs/audit/overview.md's pins table](overview.md#provenance) lists them, but for `zeroize`, which rind links only with that feature.
- Unpublished crates and tooling: `rind-bench`, `rind-bench-boring`,
  `rind-bench-common`, `rind-cpuid`, `rind-timing`, `rind-tests`,
  `rind-test-support`, the fuzz targets, the site, and `admin/` apart from the
  importers, `admin/parse-asm`, and `admin/regenerate`, which the
  generated-code rule makes the audited unit. FIPS 140-3 validation is a
  separate process.
- The threat model's exclusions, listed above, and a flaw in a crate an
  adapter plugs into, such as rustls.
- Supply chain and release engineering: whether a release's build is
  reproducible, and the CI configuration, which the threat model excludes.
- Performance.

Phase 1 also leaves out Phase 2's code, apart from the PKCS#8 loader above:
the ML-DSA signing and verifying kernels, PBKDF2, and the other adapters.

## What an engagement delivers

Each finding names the commit, the file and lines, the property of the four
above it breaks (or the model assumption it challenges), and a reproduction
or a failing test where one exists. Findings go to the maintainer privately as
[SECURITY.md](../../SECURITY.md#reporting-a-vulnerability) says; a fixed vulnerability gets the advisories
[SECURITY.md](../../SECURITY.md#supported-versions) describes. The auditor should also state what they
read and did not, per row of the inventory above, so the report says which
parts of Phase 1 have been looked at and which have not.
