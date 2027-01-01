# [M] Measure remaining unmeasured VG routines under the 20% bar

## Goal

Benchmark every remaining unmeasured `pyca/verified-garbage` routine against `rind`'s own non-VG fallback on the hardware tiers that reach it—AArch64 `VgSha512`, x86_64 AVX-512 FP16 HMAC, and AVX-512 prehashed ML-KEM-768 encapsulation jointly with keygen and decapsulation—and drop every routine whose audited fallback stays within `AGENTS.md`'s 20% threshold on published `docs/benchmarks.md` rows.

Non-goals: re-measuring already-decided `<20%` cuts (AArch64 completed in [PR #3176](https://github.com/kixel-ai/rind/pull/3176), x86_64 in [PR #3183](https://github.com/kixel-ai/rind/pull/3183)), or pruning unused declarations inside kept modules (owned by [trim-unused-vg-declarations](/quest/m0/proof-speed/prune-vg-proofs/trim-unused-vg-declarations.md)).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`, see [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md)): ✅ apply `AGENTS.md`'s 20% bar on published `docs/benchmarks.md` rows against `rind`'s own non-VG fallback and drop any unaudited VG routine that misses 20%.

1. **Paired `swole` measurements against `rind`'s own non-VG fallback:**
   - **AArch64 (`azure-arm` / `mini`):** measure `VgSha512` (SHA-384/512) against `rind`'s own non-VG fallback (Slice 7 compared only against `aws-lc`).
   - **x86_64 (`azure-x64` Xeon, `desktop` Arrow Lake, `fedora` Zen 5):**
     - x86_64 HMAC on AVX-512 FP16 (`azure-x64`),
     - AVX-512 prehashed ML-KEM-768 encapsulation (`vg_mlkem768_encaps_h_avx512`) jointly with keygen and decapsulation (see the Zen 5 table in [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md)),
     - P-256 without AVX-512: done, see Slice 12 in [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md). `vg_ec_p256_public_key_adx` and `vg_ecdsa_p256_verify_adx` stay,
     - lower-feature x86_64 routines: done, see Slice 11 in [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md). `vg_ec_p384_public_key` stays, and `vg_mlkem768_check_ek` and `vg_mlkem768_encaps{,_avx}` are dropped.
   - Confirm via breakpoints or symbol traces that each native run enters the VG routine under test.
2. **Drop every routine missing 20% and record measurements:**
   - For each routine that misses the 20% bar on published rows, remove its `.byte` files, dispatch branches, FFI axioms, and newly unreachable `VerifiedGarbage/` modules, updating `proofs/docs/`, `ALGORITHMS.md`, and `benchmarks/verified/`.
   - Record all measured tables in the PR body (and in [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md) if any routine stays).
3. **Verify:**
   - Run `admin/ledger check`, `admin/vg-bytes`, `admin/prove vg`, `just prove lean --changed`, and `just ci`.

## Hosts

- x86_64 - measures AVX-512 FP16 HMAC and AVX-512 ML-KEM on `azure-x64` and `fedora`
- aarch64 - measures AArch64 `VgSha512` against rind's own fallback on `azure-arm` or `mini`
