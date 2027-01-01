# Documentation

Map of the repository's documentation.

## Using rind

- [README](../README.md) — overview, proof summary, headline benchmarks, supported algorithms, and quickstart.
- [Migration guide](migrating/guide.md) — mapping from `ring` and `aws-lc-rs` to `rind`, 0.5→0.6 upgrade notes, adapters, and ecosystem crate survey.
- [Agent migration playbook](migrating/agent-playbook.md) — step-by-step instructions for coding agents migrating a repository to `rind`.
- [Supplying randomness](randomness.md) — `getrandom` 0.4, Web Crypto on `wasm32`, custom CSPRNG backends, and seed inputs.
- [Stability](stability.md) — semver policy, MSRV, release checks, pre-1.0 criteria, and security backports.

## Architecture and platforms

- [Architecture](architecture.md) — public API design, module map, `low`/`mid`/`high` layering, `no_std`, and backend selection.
- [Platforms](platforms.md) — architecture backends, CPU tiers, WebAssembly, `no_std` targets, constant-time hardware assumptions, and debug-build overrides.
- [x86-64 CPU compatibility](compatibility.md) — Intel and AMD CPU feature matrix and AVX-512 AES-GCM eligibility.
- [Algorithm sources and details](../ALGORITHMS.md) — per-CPU implementation matrix, upstream sources, constant-time theorems, and implementation notes.

## Security and auditing

- [Security policy](../SECURITY.md) — vulnerability reporting, security promises, advisories, supply-chain checks, and supported versions.
- [Security review guide](audit/overview.md) — threat model, provenance pins, automated checks and their limits, weakest areas, and `unsafe` inventory.
- [Third-party audit scope](audit/scope.md) — phased audit scope, line-count inventory, reproduction commands, and prioritized review checklist.
- [Upstream workarounds](../UPSTREAM.md) — forks and workarounds for bugs or gaps in tools and dependencies.

## Formal verification

- [Proofs guide](../proofs/README.md) — running proofs, directory layout, target copies, and the [axiom ledger](../proofs/README.md#axiom-ledger).
- [Trust base](../proofs/docs/trust-base.md) — trusted assumptions and pinned upstream foundations.
- [TCB & Axiom Ledger](../proofs/docs/ledger.md) — kernel replay, `bv_decide` LRAT rechecking, and axiom policies.
- [Hand models](../proofs/docs/hand-models.md) — Rust models Aeneas cannot translate yet and how they are checked.
- [Panic freedom](../proofs/docs/panic-freedom.md) — entry points proven never to panic.
- [Release Rust and drop glue](../proofs/docs/release-rust.md) — machine-code proofs of compiled Rust and key-zeroing drop glue.
- [Spec tests](../proofs/docs/spec-tests.md) — differential and vector testing of executable Lean specifications.
- [HOL Light proofs](../proofs/docs/hol-light.md) — replays of rind's own and forked HOL Light assembly proofs, and the axioms generated from upstream's.
- [verified-garbage models](../proofs/docs/vg.md) — VG imports, bridges, cosimulation, and x86-64 flag cross-checks.
- [AArch64 Sail pilot](../proofs/docs/aarch64-sail.md) — `ArmPilot` instruction refinement and calls over release words.
- [x86-64 ISA audit boundary](../proofs/Foundations/Isa/README.md) — Kraken instruction refinement and linked-routine bindings.

## Benchmarks and technical studies

- [Benchmark report](benchmarks.md) — full cross-library benchmark matrix, methodology, CPU tiers, build cost, and verified-code marks.
- [Verified code inventory policy](../benchmarks/verified/README.md) — rules for `✓`, `?`, and `◐` marks and `benchmarks/verified/` schema.
- [P-384 fixed-base tables](p384-fixed-base.md) — fixed-base table layout measurements on Neoverse V3 and Xeon.
- [HOL Light replay in Lean](hol-light-replay.md) — experiment evaluating whether Lean can replay s2n-bignum HOL Light proofs.
- [Axiom consistency structure spike](axiom-consistency-spike.md) — experiment evaluating whether bundling live `✓` axioms into one Lean structure improves consistency assurance.
- [AArch64 Sail Keccak-f[1600] spike](sail-keccak-spike.md) — experiment evaluating whether to replace locally replayed HOL Light Keccak proofs with Lean proofs over ArmPilot Sail.
- [Benchmark investigation notes](../benchmarks/) — focused studies on [AES-GCM key dispatch](../benchmarks/aead-key-ops.md), [short x86-64 AES-GCM](../benchmarks/x86-aes-gcm-short.md), [Arrow Lake RSA-2048 AVX-IFMA](../benchmarks/arrow-lake-rsa2048-ifma.md), [RSA key generation](../benchmarks/private-key-operations.md), and [December mldsa-native ML-DSA kernels](../benchmarks/mldsa-native-december.md).

## Contributing

- [Contributing guide](../CONTRIBUTING.md) — daily building, testing, local checks, proof workflows, and repository rules.
- [CI and merge queue](ci.md) — scheduled workflows and merge-queue operations.
- [Releases](releases.md) — release checks, versioning, and publishing.
- [Vision](../VISION.md) — long-term direction and explicit non-goals.
- [Review rules](../REVIEW.md) — repository-specific code and Dependabot review checks.
