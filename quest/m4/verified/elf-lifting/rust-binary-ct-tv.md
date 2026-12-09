# [L] Post-LLVM binary constant-time and translation validation calibrated on critical Rust

## Goal

`admin/prove` lifts the `rustc`-emitted release ELF bytes of four loop-bounded, security-critical pure-Rust functions actually emitted on both native `x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu` release builds (`low::generic::ct_copy::ct_copy::<32>`, `low::generic::ct_copy::ct_select_i16`, `mid::mlkem::compress_1` or `Coeffs::from_message_bits`, and `mid::p256::FixedPoint::select`, plus `low::portable::ct_compare_bytes` on a `--cfg rind_portable` build) into `RindIsa`, proving both VG-style binary constant-time (`ConstantTime`) and functional refinement directly against independent Lean mathematical contracts (not Charon/Aeneas translations), removing `rustc`, LLVM, Charon, and Aeneas from the TCB on those functions. Non-goal: a Charon source-level taint pass or lifting all of `mid`/`high`.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ calibrate both binary `ConstantTime` and functional translation validation together on 3 to 4 small pure-Rust functions reusing the `drop_in_place` ELF-to-`RindIsa` lifter, respecting the 2026-11-18 decision in `/quest/m4/verified/README.md` rejecting a Charon source-level taint pass (rejected: binary CT only first while deferring functional refinement; a Charon taint pass; dropping).

- **Verified per-backend target list and inlining cost:** Each target function is chosen because it compiles into the shipped release backend on both x86_64 and aarch64 (unlike `low::portable` or `low::generic::mlkem_poly`, which native backends exclude, or `aes_nohw::sub_bytes`, which is `#[inline(always)]` and absent on aarch64):
  1. `low::generic::ct_copy::ct_copy::<32>` (ML-KEM implicit-rejection conditional copy, shipped on all backends).
  2. `low::generic::ct_copy::ct_select_i16` (branchless secret select, shipped on all backends).
  3. `mid::mlkem::compress_1` and/or `Coeffs::from_message_bits` (ML-KEM 1-bit message compression/decompression, pure Rust on all backends; `decompress` itself is only instantiated for widths 4, 5, 10, and 11).
  4. `mid::p256::FixedPoint::select` (SPAKE2+ constant-time comb scan, pure Rust on all backends).
  5. Optional portable-tier check: `low::portable::ct_compare_bytes` extracted from a `--cfg rind_portable` x86_64/aarch64 Linux release build.
  - None of targets 1 to 4 currently carries `#[inline(never)]`. Add `#[inline(never)]` only where `swole` benchmarks confirm zero measurable regression on ML-KEM decapsulation and SPAKE2+; if `#[inline(never)]` on a hot helper costs measurable speed, keep the hot helper inlined and note the trade-off rather than regressing benchmarks.
- **Independent Lean contracts (genuinely removing Charon/Aeneas from the TCB):** Prove each lifted ELF `VG.Prog` directly against an independently written mathematical Lean specification (bytewise conditional select, `i16` select, FIPS 203 `Compress_1`/`Decompress_1` from `Rind/SymCrypt/`, and 15-entry affine table lookup), NOT against the Aeneas-generated Lean model of the Rust source. Agreement with Aeneas's output alone would still trust Charon/Aeneas not to mistranslate; proving directly against the independent contract closes `rustc + LLVM + Charon + Aeneas` together on these functions.
- **Binary constant-time + maintenance calibration:** Prove VG-style `ConstantTime` (branch and memory-address traces depend only on public pointers/lengths, ruling out LLVM `cmov`-to-branch regressions) alongside the functional theorem for each target. Record check wall time, peak RSS, and proof resilience across an optimization or toolchain perturbation so future expansion targets are data-driven. Update `proofs/README.md` and `AUDIT.md`.

## Required

- [Automated ELF drop_in_place zeroization proofs calibrated on four core key types](/quest/m4/verified/elf-lifting/drop-zeroing-calibration.md) - builds and calibrates the shared ELF-to-`RindIsa` lifter
