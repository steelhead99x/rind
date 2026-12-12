# [M] x86_64 P-521 replaces microcoded shrd via RindIsa peephole proofs

## Goal

All 13 x86_64 P-521 assembly routines in `rind/src/low/x86_64/` (`bignum_inv_p521`, `bignum_mul_p521`, `bignum_sqr_p521`, `p521_jadd`, `p521_jdouble`, `p521_jmixadd`, `p521_jscalarmul`, and their `_alt` forms, covering all 88 `shrd` sites) run one unified `shrd`-free rewrite proven semantically and constant-time equivalent to s2n-bignum's HOL Light bytes by the `RindIsa` peephole prover, closing the `p521-*` `desktop E-cores` gap in `benchmarks/gaps.toml` without regressing P-cores or waiting on `awslabs/s2n-bignum#527`.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ ship one unified `shrd`-free P-521 rewrite across all x86_64 CPUs proven via `RindIsa` Lean `Bisim` over s2n-bignum's HOL Light bytes (rejected: runtime-dispatching `shrd`-free only on Skymont/hybrid Intel cores, which duplicates 13 large P-521 assembly files for a 0-2% P-core difference; waiting on `awslabs/s2n-bignum#527`; dropping).

- **Background:** [kixel-ai/rind#1507](https://github.com/kixel-ai/rind/pull/1507) measured replacing all 88 `shrd r64, r64, imm8` sites in P-521's fold with `shr`, `shl`, and `or` at 0.73x to 0.75x time on `desktop` Skymont E-cores and 1.00x to 1.02x on P-cores, eliminating the 1.21x to 1.41x gap recorded in `benchmarks/gaps.toml`.
- **Apply the prover:** Run the mechanical `shrd` -> `shr`/`shl`/`or` rewriter and `RindIsa` basic-block equivalence prover across all remaining 12 x86_64 P-521 routines (building on `bignum_mul_p521` from `/quest/m2/confidence/rindisa-peephole-prover.md`). Keep `admin/regenerate` checking that the rewritten assembly and Lean `Prog`s match the pinned s2n-bignum sources.
- **Verification and gap closure:** Verify every rewritten routine passes `admin/prove bytes`, `admin/prove lean`, `admin/prove vg` cosimulation, `ctgrind`, `ct-binsec`, `ct-vartime`, and Wycheproof/differential P-521 tests. Compose the rewritten routines' bisimulation theorems into P-521's end-to-end proofs (`proofs/Rind/X86_64/P521.lean`, `P521Keygen.lean`, `P521Signature.lean`, and `EcdsaPublicKey.lean`), so the `p521-*` `✓` rows stay green. Re-benchmark `p521-ecdh`, `p521-ecdsa-sign`, `p521-ecdsa-verify`, and `p521-ecdsa-verify-der` on `desktop` (both E-cores and P-cores) and `nixos`, update `ALGORITHMS.md`, and remove the `p521-*` entry from `benchmarks/gaps.toml` (leaving `awslabs/s2n-bignum#527` as an optional upstream cleanup under `/quest/m5/upstream-reports.md`).

## Required

- [Reusable RindIsa basic-block peephole equivalence prover calibrated on P-521 shrd](/quest/m2/confidence/rindisa-peephole-prover.md) - provides the `bv_decide` peephole equivalence prover and byte-binding plumbing
