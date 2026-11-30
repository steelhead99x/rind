# [L] SLH-DSA (FIPS 205) is proven

## Goal

SLH-DSA key generation, signing, and verification (SHA2 and SHAKE parameter sets) earn `benchmarks/verified.toml`'s strict `✓` on x86_64 and aarch64 against FIPS 205.

## Plan

- `rind/src/mid/slhdsa.rs` is pure Rust built directly over rind's already-proven SHA-256, SHA-512, and Keccak-f (1-way, 4-way, and 8-way AVX-512) primitives.
- Write a FIPS 205 Lean specification (ADRS, WOTS+, XMSS, hypertree, FORS, `slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal`) and cross-check it against ACVP vectors.
- Prove the multi-way hash routines that `mid/slhdsa.rs` calls beyond already-proven `Keccak8Avx512.lean` and s2n-bignum's 4-way Keccak-f:
  - `rind/src/low/x86_64/sha256x8.rs` (8-way AVX2 SHA-256) and `rind/src/low/aarch64/sha256x8.rs` (4-way NEON SHA-256) are Rust `core::arch` intrinsics, not assembly; prove both through Aeneas to Lean over the AVX2/NEON intrinsic models (`Rind.X86_64.Simd` / `Rind.Aarch64.Neon`, as `Keccak8Avx512.lean` does), leaving constant time to `ctgrind`/BINSEC;
  - `rind/src/low/x86_64/sha3_keccak4x_avx2.rs`, XKCP's four-way AVX2 Keccak-f ported to intrinsics, and the eight-way one-block SHAKE256 around `Keccak8Avx512.lean`'s permutation in `rind/src/low/x86_64/sha3_keccak8_f1600.rs`, the same way, following the plan in `ALGORITHMS.md`'s SLH-DSA section.
- Translate `mid/slhdsa.rs` through Aeneas to Lean, prove each FIPS 205 building block and the top-level keygen, sign, and verify APIs, pin in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document all parameter sets in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing `admin/bench-report` SLH-DSA `OPERATIONS` rows (`sha2-128s`, `sha2-128f`, and `shake-128f`; register additional parameter-set rows first if badging them).
