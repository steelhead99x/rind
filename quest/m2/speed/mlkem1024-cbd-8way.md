# [M] ML-KEM-1024 samples CBD eight PRFs at a time on AVX-512, proven

## Goal

On x86_64 CPUs with ML-KEM's AVX-512 (F, BW, VBMI, VBMI2), ML-KEM-1024's `SamplePolyCBD` with eta 2 hashes up to eight PRF inputs in one eight-way Keccak-f permutation again, and `admin/prove lean` still passes: the Lean proofs of `mid::mlkem::sample_poly_cbd` and its callers cover the eight-way branch, with the eight-way sampler opaque behind a stated contract, as `sample_ntt_8x` is.

## Plan

The Rust path is back (2026-11-28), inside the two-slice `sample_poly_cbd`. On x86_64, when eta is 2, the first slice's length is 4 (ML-KEM-1024's rank), and more than four polynomials remain, it calls `sample_poly_cbd2_8x`. `admin/prove` leaves that function opaque (`--opaque crate::mid::mlkem::sample_poly_cbd2_8x`, declared in `proofs/Rind/X86_64/FunsExternal.lean`). The stated contract: polynomial `t` for each `t < count` is `cbd2 sigma (n + t)`, and the caller passes `n` as `first + done`. The polynomials at and above `count` are zero. ML-KEM-768 never takes the branch (its first slice has length 3). aarch64's function body is unchanged. `low/x86_64/mlkem_shake256_8x.rs`, `ct_sde_mlkem_prf_8x`, and TESTING.md's row are restored. `lake` and Nix are not installed here, so `admin/prove lean` did not run.

What remains, before this quest is done:

- Retranslate x86_64 and extend `cbd_copy_spec` and `sample_poly_cbd_spec` in `Rind/X86_64/MlKemCbd.lean` so the eight-way branch is covered by that contract. `sample_poly_cbd_spec`'s statement stays as it is, so ML-KEM-768's callers do not change. Do not copy the new case onto aarch64 by the rename in `admin/prove`: aarch64's `sample_poly_cbd` has no eight-way branch, and the copied `Rind/Aarch64/MlKemCbd.lean` must keep matching that body. Split the file, or teach the copy to leave aarch64 on the four-at-a-time proof.
- Re-measure ML-KEM-1024's keygen, encaps, and decaps on an AVX-512 host (`fedora`, Zen 5) against main, before and after, and against aws-lc-rs. Drop the path if it no longer pays. The Emerald Rapids numbers in the old note (keygen 0.95, encaps 0.93, decaps 0.92) were for the three-slice batch, which also ran for ML-KEM-768. This return batches only ML-KEM-1024, and encryption's `y` (four polynomials) stays on the four-way path. No gap entry until that measurement exists: this host has AVX-512F but not VBMI or VBMI2, so `HaveAvx512ForMlKem` does not run the kernel here.
