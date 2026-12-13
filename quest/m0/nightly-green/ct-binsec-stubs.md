# [S] ct-binsec passes on x86_64 AVX2 Edwards and aarch64 ML-DSA-87

## Goal

`.github/workflows/ctgrind.yml`'s `binsec (x86_64)`, `profile (opt-z)`, and `binsec (aarch64)` jobs pass on `main` without skipping secret `edwards25519_mul` or weakening `checkct`.

Non-goals: upgrading BINSEC upstream or relaxing constant-time checks on secret-handling paths.

## Plan

Decided 2026-12-06 (maintainer, `/quest-import` settling [kixel-ai/rind#1605](https://github.com/kixel-ai/rind/issues/1605)): ✅ add branch-free AVX2 DBA stubs in `admin/ct-binsec` (rejected: adding `family19h` to `UNDECODED` to skip AVX2 Edwards and relying on `ctgrind` alone).

- **x86_64 (`frost`, `oprf`, and `opt-z`, [#1605](https://github.com/kixel-ai/rind/issues/1605)):** Culprit PRs: [kixel-ai/rind#1440](https://github.com/kixel-ai/rind/pull/1440) (`edwards25519_msm_avx2` for FROST) and `admin/ct-binsec`'s `avx512f` denial exposing `HaveAvx2::check_edwards25519()` on AMD Zen 3/4 runners. Note that contrary to the issue's initial text, `ct_binsec_oprf` does NOT run public `public_mul_sum`; it calls secret `edwards25519_mul` (`rind/src/low/x86_64/edwards25519_msm_avx2.rs:160`) on a secret scalar and point. Skipping the call is therefore unsafe; add exact, branch-free BINSEC DBA stubs in `admin/ct-binsec` (`STUBS["x86_64"]`) for the undecoded AVX2 instructions (`vperm2i128` and any `opt-z` shuffle such as `vpermd`), document them in `UPSTREAM.md`, and verify both `binsec (x86_64)` and `profile (opt-z)`.
- **aarch64 (`mldsa_87`, [#1606](https://github.com/kixel-ai/rind/issues/1606)):** Culprit PR: [kixel-ai/rind#1521](https://github.com/kixel-ai/rind/pull/1521) (index-loop reshape in `rind/src/mid/mldsa.rs` causing LLVM to emit `umaxp`). Add a branch-free (expression-level `ite`/mask, never statement-level `if ... then ... else ... end`, so `checkct` does not false-flag secret operands) `umaxp` DBA stub to `STUBS["aarch64"]` in `admin/ct-binsec`, document it in `UPSTREAM.md`, and verify `ct_binsec_mldsa_87` on aarch64.
- Add unit tests for the new stubs' generated DBA and confirm `admin/ct-binsec` passes on both x86_64 (default and `opt-z`) and aarch64.

## Hosts

- linux - `admin/ct-binsec` requires Linux with BINSEC and gdb on x86_64 and aarch64

## Closes

- [#1605](https://github.com/kixel-ai/rind/issues/1605)
- [#1606](https://github.com/kixel-ai/rind/issues/1606)
