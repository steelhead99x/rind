# [M] Speed up ML-DSA pointwise accumulate HOL Light proofs

## Goal

Cut the single-proof runtime of `mldsa_pointwise_acc_l4`, `mldsa_pointwise_acc_l5`, and `mldsa_pointwise_acc_l7` on `x86_64` and `aarch64` in `proofs/hol-light/` so they no longer dominate full strict `hol-light-x86_64` and `hol-light-aarch64` wall time after parallelization, keeping identical theorem statements, checked object bytes, and zero new axioms.

Non-goals: weakening the proven specifications (including keeping the no-disjointness guarantee from `UPSTREAM.md`), changing the underlying assembly routines, or bypassing HOL Light kernel checking.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`):

- ✅ Place in `m0` alongside [hol-light-parallel](/quest/m0/proof-speed/hol-light-parallel.md) so full strict `prove.yml` and release-gate runs are fast even on cache misses (rejected: leaving the 60 to 76 minute single-proof floor untouched and relying only on per-proof caching).

Baseline (hosted `ubuntu-24.04`, [run 47957956966](https://github.com/kixel-ai/rind/actions/runs/47957956966), 2026-12-07 / `2026-12-08T00:54Z`):

- `x86_64/mldsa_pointwise_acc_l7`: 4,564 s (76 min); `l5`: 1,933 s (32 min); `l4`: 1,127 s (19 min). Together they are 64% of all x86_64 HOL Light CPU time, and `l7` alone sets the parallel floor.
- `aarch64/mldsa_pointwise_acc_l7`: 3,629 s (60 min); `l4`: 2,158 s (36 min); `l5`: 1,769 s (29 min). Together they are 83% of all aarch64 HOL Light CPU time.

Approach:

1. **Profile `mldsa_pointwise_acc_l7.ml` on both `x86_64` and `aarch64`:**
   - Instrument the major phases with `Unix.gettimeofday ()` timestamps: (a) symbolic stepping (`X86_STEPS_TAC` / `ARM_STEPS_TAC` + `SIMD_SIMPLIFY_TAC` over 2,181 x86_64 instructions / the aarch64 loop body), (b) `READ_MEMORY_SPLIT_CONV` / `EXPAND_CASES_CONV` / `WORD_SIMPLE_SUBWORD_CONV` post-step rewriting, (c) precomputing the `ival_mul_thms` array (`1792` entries on `l7`), and (d) the 256 `prove_pair` calls (`ASM_CONGBOUND_RULE`, `INT_REM_DOWN_CONV`, `INT_ARITH_TAC`).
2. **Optimize the measured hot phase(s) across `l4`, `l5`, and `l7` (both architectures):**
   - Look first at structural wins matched to the profile: e.g. proving a loop invariant for the repeated 16-coefficient / 32-coefficient SIMD loop iterations instead of unrolling all 2,181 symbolic steps (the assembly loops 16 or 64 times with identical register structure), replacing repeated `DEPTH_CONV NUM_ADD_CONV` / `INT_ARITH_TAC` / `ARITH_RULE` inside `ival_mul_thms` and `prove_pair` with direct linear/modular rules or precomputed congruence lemmas, and avoiding quadratic assumption list scans (`tryfind` over `asl` inside `ival_mul_thms` and `ASM_CONGBOUND_RULE`).
   - Keep `proofs/hol-light/{x86_64,aarch64}/mldsa_pointwise_acc_l{4,5,7}.ml` producing the exact same theorem statements and passing `Hol_lib.check_axioms ()`.
3. **Validation:**
   - Record before/after per-proof wall times on both a local machine and dispatched hosted `ubuntu-24.04` `hol-light-x86_64` and `hol-light-aarch64` runs, and update `.github/workflows/prove.yml`'s timing comments and timeouts.

## Related

- [hol-light-parallel](/quest/m0/proof-speed/hol-light-parallel.md) - parallelizes the proofs across cores so `l7` is the sole long pole
- [hol-light-to-lean](/quest/m5/verified/hol-light-to-lean.md) - longer-term migration of HOL Light proofs to Lean
