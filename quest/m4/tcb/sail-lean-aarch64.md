# [XL] Ground RindIsa AArch64 instruction semantics against Arm ASL via sail-lean

## Goal

A pinned generator under `admin/` vendors a sliced Lean 4 translation of Arm's official machine-readable ASL (via `sail-arm` and `sail-lean`) into `proofs/` for the AArch64 instructions that `RindIsa/AArch64` and vendored VG AArch64 models execute, checked for regeneration by `admin/regenerate`, and `admin/prove lean` proves bit-exact per-instruction equivalence (`RindIsa.AArch64.step i = SailArm.step i` via `bv_decide`), replacing random-cosimulation trust for every grounded AArch64 instruction while keeping cosimulation for x86_64 and any unmodeled extensions. Non-goal: importing the full Armv9 system/MMU spec or rewriting `RindIsa`'s proof tactics.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ vendor only the sliced `sail-lean` Lean 4 instruction definitions into `proofs/` from a pinned Arm ASL + `sail-lean` revision and verify regeneration in `admin/regenerate`, keeping `prove.yml` hermetic and fast with no OCaml/Sail dependency on proof runners (rejected: running Sail live inside `flake.nix` and `prove.yml` on every proof build; dropping).

- **Pin and slice `sail-arm` via `sail-lean`:** Add an importer script under `admin/` (modeled on `admin/import-vg-models`) pinning the `sail-arm` / Arm ASL and `sail-lean` revisions, slicing only the user-space scalar, NEON, crypto (`aes`/`pmull`/`sha2`/`sha3`), and SVE2 instructions actually executed by `proofs/verified-garbage/RindIsa/AArch64.lean` and vendored VG AArch64 modules, and writing their self-contained Lean 4 definitions under `proofs/` (compatible with `proofs/lean-toolchain` `v4.36.0`, zero `sorry` or `native_decide`). Wire `--check` into `admin/regenerate` and pin the upstream revisions in `AUDIT.md`.
- **State-abstraction relation and per-instruction `bv_decide` theorems:** Define the state projection between `SailArm`'s user-space architectural state (X0..X30, SP, NZCV, V0..V31/Z0..Z31, flat memory) and `RindIsa.AArch64`'s state, then prove per-instruction bit-exact equivalence (`step` on every modeled instruction agrees on all registers, flags, and memory effects) via `bv_decide`. Explicitly list any ungrounded instructions (for example, if `sail-arm` lacks a specific SVE2 or crypto opcode) so cosimulation remains required for them and `admin/ledger` tracks coverage.
- **Kernel replay and TCB update:** Ensure all equivalence theorems build cleanly inside `proofs/`'s Lake workspace, replay through `admin/kernel-replay.lean`, `nanoda_bin`, and `con-ron`, and update `proofs/README.md`'s TCB & Axiom Ledger row for instruction models to record exhaustive Arm ASL grounding on AArch64.

## Related

- [Vendor and check VG proofs](/quest/m4/verified/vg-proofs/vendor-and-check.md) - vendors the VG AArch64 model files whose instructions share this grounding
