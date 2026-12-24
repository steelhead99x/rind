# [L] Add proof feature, compile-time export gates, and foundation enforcement

## Goal

Add an export-only `proof` Cargo feature to `rind` (forwarded by `rind-tests` and `rind-low` if [extract-rind-low](/quest/m4/extract-rind-low.md) has landed) that excludes unproven or `?` public algorithms/modes/variants at compile time via `#[cfg(not(feature = "proof"))]` in `rind/src/lib.rs`, enforces structurally in CI that every operation exported under `--features proof` matches a foundation-`✓` entry, and updates `AGENTS.md` and `docs/architecture.md` to document the compile-time exclusion contract.

Non-goals: gating fast paths inside `rind/src/low/` or diverging `ctgrind` until `admin/prove` translates a diverging `proof` build (deferred per 2026-12-17 decision below), adding `proof` to `default` before TLS 1.3 + PQ fallbacks are ready ([proof-default-cutover](/quest/m3/proof-default-cutover.md)), redefining foundation eligibility (settled in [signed foundations](/CONTRIBUTING.md#signed-foundations)), adding an `unproven` escape hatch, or adding dual-mode benchmark reporting ([dual-benchmarks](/quest/m3/proof-feature/dual-benchmarks.md)).

## Plan

- ✅ Decided 2026-12-17 (maintainer, [#2167](https://github.com/kixel-ai/rind/pull/2167#issuecomment-7832043228)): the resume is export-only. It lands the Cargo feature plumbing, the `rind/src/lib.rs` export gates, audits (b) and (c), CI, and docs, and compiles every file unchanged, as closed PR [#2167](https://github.com/kixel-ai/rind/pull/2167) already prototyped. Low-level `rind/src/low/` gating is deferred until `admin/prove` translates a diverging proof build.
- ✅ Decided 2026-12-22 (maintainer, `/quest-plan` `✓` & backlog audits): `feature = "proof"` exposes only operations with a `✓` mark under the 2026-12-22 rules—resting strictly on publicly maintained upstream foundations with named human reviewers (Lean, Charon + Aeneas, HOL Light over unmodified upstream audited models with local proof replays via [replayed upstream proofs](/proofs/docs/hol-light.md#replayed-upstream-proofs), `AeneasVerif/kraken`, Arm ASL via `sail-arm`, `microsoft/SymCrypt`, `HACL*/Vale`, `fiat-crypto`, `aws-lc-verification`), plus transitive-closure hash-pinned CODEOWNERS-reviewed non-upstream Lean declarations in `HUMAN_REVIEWED_FOUNDATIONS` ([signed foundations](/CONTRIBUTING.md#signed-foundations)). Independent external kernels (`kixel-ai/nanoda`, `con-leche`) are independent rechecks, not foundations. Ungrounded VG/`RindIsa`, Rind-authored HOL Light ISA extensions (such as AArch32), computing hand models, and BAIF's unaudited `curve25519-dalek` proofs stay excluded (`?`). `fast-unproven-splits.md` was dropped on 2026-12-22.
- ✅ **Compile-time exclusion (`#[cfg(not(feature = "proof"))]`) as an intentional whole-binary safeguard:** any algorithm, mode, `rind::KeyPair` variant, or target lacking a foundation-`✓` implementation across all reachable runtime CPU tiers of that target is excluded when `proof` is enabled. Cargo unifying `rind/proof` ON and failing to compile a sibling crate that calls an unproven algorithm is the intended safeguard — the fix is a foundation-`✓` fallback rather than an `unproven` escape hatch.
- ✅ **Stage `default = ["proof", ...]`** behind TLS 1.3 + PQ readiness in [proof-default-cutover](/quest/m3/proof-default-cutover.md).

Implementation (export-only resume):
- **Cargo feature plumbing:**
  - Add `proof = []` to `rind/Cargo.toml` (not yet in `default`), forward `proof = ["rind/proof"]` in `rind-tests/Cargo.toml`, and if `rind-low` exists (`extract-rind-low`), add `proof = []` to `rind-low/Cargo.toml` and forward `proof = ["rind-low/proof"]` from `rind`.
  - Add `proof = ["rind/proof"]` (opt-in until cutover) on `rind-rustls` and other adapters where appropriate, without enabling `proof` in `default` or in `--all-features` docs builds that compile unproven upstream APIs.
- **Compile-time exclusion of unproven/`?` public APIs in `rind/src/lib.rs`:**
  - Gate every public module, algorithm constant, `rind::KeyPair` variant, and `from_pkcs8` OID dispatch branch lacking a foundation-`✓` path on all reachable CPU tiers of the target behind `#[cfg(not(feature = "proof"))]`.
  - Ensure `#[cfg(feature = "proof")]` builds cleanly with zero warnings (no dead-code warnings on gated helpers, and `rind::KeyPair::from_pkcs8` rejects excluded OIDs cleanly as `Error::KeyRejected` without panicking).
- **Structural enforcement & CI tooling updates:**
  - Add an `admin/audit` / `admin/structure` check ensuring that under `--features proof`: every exported operation enabled under `proof` matches a foundation-`✓` entry in `benchmarks/verified.toml`, and every `#[cfg(not(feature = "proof"))]` gate links an active foundation or proof quest.
  - Pin `sh/semver.sh` (check `--default-features` plus an explicit `--features proof` check once `proof` stabilizes) and `sh/powerset.sh` (skip impossible combinations such as `proof` + `ml-dsa` while `ml-dsa` is excluded under `proof`, and keep `proof` isolated from `--workspace` runs).
  - Extend `just ci` / `Queue` to compile and test `rind` and `rind-tests` both with default features (`!proof`) and with `-p rind -p rind-tests --features proof` (isolated from `--workspace`).
- **Docs & rules:**
  - Update `AGENTS.md`, `docs/architecture.md`, `ALGORITHMS.md`, and `CONTRIBUTING.md` to document the `proof` feature and compile-time exclusion contract.

## Waiting

- Rind proofs: the [proof-feature epic](/quest/m3/proof-feature/README.md) is parked until a TLS 1.3 cipher suite is ✓ on a tier-1 target and `admin/prove` translates the `proof` build ([maintainer decision](https://github.com/kixel-ai/rind/pull/2167#issuecomment-7832043228)). Check the epic's `## Waiting` item; this clears with it.

## Related

- [Minimize and quarantine Rind's proof foundations](/quest/m1/foundations/README.md) - grounds VG/RindIsa on Kraken, `sail-arm`, and SymCrypt so fast paths promote into `proof` (`✓`)
- [Extract rind/src/low into a workspace crate rind-low](/quest/m4/extract-rind-low.md) - coordinates `rind-low` feature forwarding
