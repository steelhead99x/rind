# Deeper TCB hardening and binary-level proofs

## Goal

Shrink rind's proof trusted computing base past hot-tier functional correctness: ground RindIsa's AArch64 semantics against Arm ASL via `sail-lean`, harden `RindIsa/X86_64` via adversarial edge-case cosimulation and HOL Light cross-checking, lift compiled ELF binaries to prove drop zeroization and post-LLVM constant-time / translation validation, complete remaining VG leakage contracts, and machine-check hostile-input panic-freedom across public parsers and translated clippy panic-expects.

## Plan

Split out of [verified](/quest/m2/verified/README.md) on 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ keep deeper TCB hardening in its own sibling epic (originally `m4/tcb`, moved to `m2/tcb` on 2026-12-11) so [correctness-announcement](/quest/m2/correctness-announcement.md) gates on hot-tier proof completeness and vendored VG proofs rather than multi-`[XL]` TCB research (rejected: keeping all TCB epics inside `verified/`).
