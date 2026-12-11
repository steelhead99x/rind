# Deeper TCB hardening and binary-level proofs

## Goal

Shrink rind's proof trusted computing base past hot-tier functional correctness: ground RindIsa's AArch64 semantics against Arm ASL via `sail-lean`, lift compiled ELF binaries to prove drop zeroization and post-LLVM constant-time / translation validation, and machine-check hostile-input panic-freedom across public parsers and translated clippy panic-expects.

## Plan

Split out of [m4/verified](/quest/m4/verified/README.md) on 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ keep deeper TCB hardening in its own sibling m4 epic so [correctness-announcement](/quest/m4/correctness-announcement.md) gates on hot-tier proof completeness and vendored VG proofs rather than multi-`[XL]` TCB research (rejected: keeping all TCB epics inside `m4/verified/`).
