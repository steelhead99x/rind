rind is a fast, formally verified cryptography library for [MoQ](https://github.com/moq-dev/moq), derived from [graviola](https://github.com/ctz/graviola), which it no longer tracks.
This one Rust workspace holds the `rind` library, its `rind-<consumer>` adapter crates, and unpublished support crates such as `rind-bench`.
[docs/architecture.md](docs/architecture.md) covers the `low`/`mid`/`high` layering, [docs/platforms.md](docs/platforms.md) the CPU requirements, and [CONTRIBUTING.md](CONTRIBUTING.md) how to run the tests.

# Required

- Exactly one backend compiles per target, the portable one where rind has no assembly, and it requires only the CPU features its target enables at compile time.
- Keys, signatures, ciphertexts, and encodings are hostile input: a malformed one is an error, never a panic, and its cost is bounded by design.
  Clippy's panic lints enforce this in `rind` and its adapters except `rind-ring` (tests may panic): rewrite the code so it cannot panic, or state the bound in a targeted `#[expect(lint, reason = "...")]`.
- Secret-dependent code runs in constant time: no branch, memory index, or variable-time instruction depends on a secret, and new secret-handling paths get a ctgrind test (`admin/ctgrind`).
  The one exception is Argon2id's data-dependent addressing (after its first pass's first half), which RFC 9106 specifies; it declassifies each such index so ctgrind checks the rest.
- Formal verification is required going forward regardless of performance, with maintainer-approved exceptions only for ≥20% gaps on the rows `docs/benchmarks.md` publishes:
  - Where a formally verified, permissively licensed source exists (a kernel-checked Lean or audited upstream proof; target `✓` per the foundation rules below), pick the fastest one and do not add an unproven fast path without a maintainer-approved ≥20% exception.
  - Where no verified source exists yet, prove the path in Lean in the same PR or ask the maintainer before shipping unproven code.
  - For already-shipped paths, preserve existing proofs when simplifying; drop unproven fast paths (including for unbenchmarked key sizes, narrow length brackets, or exotic steppings) when a proven path covers the published rows within 20%, and keep unproven paths past 20% until proven, replaced, or dropped by maintainer decision. New arithmetic states where its correctness argument comes from.
- Minimize the proof foundation (TCB): treat every line of trusted specifications, Rust hand-models, ABI bindings, ISA models, and axioms as a liability to shrink (proof scripts, which the kernel checks, are not trusted).
  Prefer audited external foundations, publicly maintained with named human reviewers (Lean, Charon and Aeneas, HOL Light, `Kraken`, Arm ASL via Sail, `s2n-bignum`, `mlkem-native`, `HACL*` and Vale, `fiat-crypto`, `aws-lc-verification`, `SymCrypt`) over custom ones—do not roll a custom Rust-to-Lean translator or custom ISA semantics when an audited foundation exists.
  When Aeneas cannot translate a Rust function, restructure the Rust so Aeneas translates it (requiring a maintainer exception only past the 20% threshold above) or isolate the untranslatable lines into a tiny helper rather than hand-modeling the whole function.
- Never treat `verified-garbage` (VG) as a foundation or source of truth. It is LLM-generated. Check its claims independently against the specification or hardware.
  VG's proofs are checked by Lean's kernel, so they can rest on foundations only once their instruction models are refined against an audited ISA (such as Arm ASL via Sail, `AeneasVerif/kraken`, or `s2n-bignum`'s `x86.ml`) and their specs are proven equivalent to Rind's or audited upstream specs.
  Rind vendors VG's code and owns it as its own. Treat every LLM-generated project Rind uses (such as VG and BAIF's `curve25519-dalek` proofs) as Rind's own source, equally untrusted, and never name one in marketing copy (the website, the README's prose, launch posts); technical references such as `ALGORITHMS.md` and `proofs/` may.
- HOL Light over unmodified upstream audited models and specs (such as `s2n-bignum` and `mlkem-native`) is a foundation; Rind-authored HOL Light ISA extensions (such as AArch32) and specs are unaudited.
- A proof earns a ✓ only when its transitive foundation rests solely on audited sources, publicly maintained with named human reviewers, and on Lean of Rind's own that the maintainer signed (next rule). Unaudited foundations—ungrounded VG or RindIsa models and specs, Rind-authored HOL Light ISA extensions or specs, non-trivial LLM-written Rust hand-models (such as `AesGcmModel`, `Simd`, or `Neon`), Rind-authored specs neither audited upstream nor proven equal to an audited spec (however many vectors they pass; `admin/lean_foundations.py` lists them), and externally unaudited projects such as BAIF's `curve25519-dalek` proofs—make it a ? at best. Quarantine unaudited foundations cleanly for human audit and stack layered validation (hardware, SDE, and QEMU cosimulation, edge-case vectors, and differential fuzzing). `benchmarks/verified.toml` states the rule, `admin/ledger` tracks axiom provenance, and `admin/bench-report` enforces the unaudited-foundation check.
- Every declaration of Rind's own that a ✓ theorem's statement or axioms rest on (generated HOL Light axioms, transliterated specs, `Rind/Core.lean`, dispatch shims, tiny specs, API policies, routine contracts, ABI axioms) needs the maintainer's entry in `HUMAN_REVIEWED_FOUNDATIONS` (`admin/lean_foundations.py`), pinned to a SHA-256 of all it rests on.
  A signed entry is a foundation: do not reject one as Rind-authored. Never add, edit, or re-hash one, or extend `AWAITING_HUMAN_REVIEW`, on your own judgment: only a PR `@kixelated` approves may, and `.github/CODEOWNERS` lists the files that rule covers ([how](CONTRIBUTING.md#signed-foundations)). `Rind.Der` and ISA models cannot be signed, only proven against an audited source.
- Every path must be proven in Lean (functional correctness and the assembly's constant time, grounded in audited foundations), following the verification-first rule above.
- Test every primitive against Wycheproof where vectors exist, differentially against aws-lc-rs (dev-dependency only), and against a Rust implementation sharing no code with rind's path. Where aws-lc-rs lacks the algorithm, use the latter alone and follow the standard and its LAMPS or IETF profile.
- Give the API one way to do each job. Borrow an aws-lc-rs or ring name only when it is as clear; the migration guide maps theirs to rind's.
- When in doubt about behavior (what to accept, refuse, or wipe), follow aws-lc-rs.
- A key type wipes its whole value on drop, public parts included (FIPS 140-3 zeroises public parameters too; `rind-tests/tests/zeroing.rs` checks every byte). An enum of only such key types, such as `rind::KeyPair`, has no `Drop` of its own, so callers can move keys out.
  Wipe keyed state and private-key-derived heap scratch before freeing, through `low::zeroise` or `low::zeroise_value`. Wipe nothing else (digest contexts, plaintexts, stack temporaries, other scratch, copies inside a call): safe Rust cannot read them, so it costs speed for nothing. Keep a wipe an imported proven routine builds in, since editing it would void the proof.
- Benchmark performance-sensitive changes against aws-lc-rs. A dispatched `bench`, `ctgrind`, or `prove` run names only the targets, jobs, and matrix rows the change reaches in its `benches` or `jobs` input (see `sh/select-jobs.sh`); without one it runs everything.
- When designing or reviewing a third-party adapter, follow the [adapter rules](.claude/rules/adapters.md).

# Development

PRs target `main`.
Check a PR's Lean proofs with `just prove lean --changed`: main's nightly run checks the rest. Run the full `admin/prove lean` only to change theorem roots or when `--changed` asks for it. Fix a failed night before other proof work.

- **Org tooling**: `kixel-ai/swole` (benchmarks) and `kixel-ai/quest` (third-party upstreams are tracked in [UPSTREAM.md](UPSTREAM.md)).
- **Downstreams**: `moq-dev/moq`, `moq-dev/web-transport`, `moq-dev/kodecs`, and `kixel-ai/kixel.ai` (private) — and transitively `moq-dev/moq.pro` (private) and `moq-dev/studio`.

Agents may post in the kixel-ai, kixelated, and moq-dev orgs; anywhere else, ask the maintainer first, with no standing approval.

Fork or patch upstreams instead of waiting on them ([CONTRIBUTING.md](CONTRIBUTING.md#upstream)); only adapters wait. Report generic bugs upstream, but never file feature requests or pull requests to unblock rind.

Quests: before any work, run `quest context` and follow it, unless this session already holds its rules.
