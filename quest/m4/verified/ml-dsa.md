# [XL] ML-DSA-44, ML-DSA-65, and ML-DSA-87 are proven

## Goal

ML-DSA-44, ML-DSA-65, and ML-DSA-87 key generation, signing, and verification earn `benchmarks/verified.toml`'s strict `✓` on x86_64 (AVX2) and aarch64 (NEON) against FIPS 204.

## Plan

- Every x86_64 AVX2 and aarch64 NEON polynomial routine rind runs for ML-DSA is already HOL Light proven in `s2n-bignum` (from `mldsa-native`), and Keccak-f (single-state, 4-way, and 8-way) is already proven in Lean. Only the Aeneas-to-Lean proof of rind's FIPS 204 construction in `rind/src/mid/mldsa.rs` (ported from `mldsa-native`) is missing.
- Restate s2n-bignum's ML-DSA HOL Light theorems as one axiom per opaque wrapper in `proofs/Rind/{X86_64,Aarch64}/MlDsaRoutines.lean` under the composition rule, checking each routine's object bytes and zeta/constant tables via `admin/prove bytes`.
- Write or import a clean FIPS 204 Lean specification (parameterized by `(k, l, eta, gamma1, gamma2, tau, beta, omega)` covering ML-DSA-44, ML-DSA-65, and ML-DSA-87) and cross-check it against ACVP vectors via `admin/prove`.
- Translate `mid/mldsa.rs` (and `high/signature` ML-DSA dispatch) through Aeneas to Lean and prove:
  - packing/unpacking (`pk`, `sk`, `sig`, `t1`, `t0`, `s1`, `s2`, `z`, `w1`, hint bit-packing), `Power2Round`, `Decompose`, `UseHint`, `MakeHint`, `ExpandA`, `ExpandS`, `ExpandMask`, and `SampleInBall`;
  - key generation, verification, and signing (proving every returned signature valid against FIPS 204's rejection-sampling loop, without proving loop termination, matching the settled rule for ECDSA signing).
- Pin all top-level theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document ML-DSA-44, ML-DSA-65, and ML-DSA-87 in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing `mldsa65` rows in `admin/bench-report`'s `OPERATIONS` (registering `mldsa44`/`mldsa87` rows first if badging them).
