# [M] ARMv7 ML-DSA is proven

## Goal

ML-DSA-44, ML-DSA-65, and ML-DSA-87 key generation, signing, and verification earn `benchmarks/verified.toml`'s strict `✓` on `armv7`, composing the proven portable `low::generic::mldsa_poly` polynomial arithmetic with armv7's proven Keccak-f[1600] sponge against FIPS 204 in Lean via Aeneas.

## Plan

Split out of [mldsa-cold-tiers](/quest/m3/verified/mldsa-cold-tiers.md) so non-armv7 cold-tier ML-DSA proofs are not blocked behind armv7's `[XL]` Keccak-f[1600] proof, matching the 2026-12-10 decision in [m3/verified/README.md](/quest/m3/verified/README.md).

- Extend `admin/prove`'s `Armv7` extraction to cover `mid::mldsa` and `high::signature::ml_dsa`, instantiating `MlDsaApi`, `MlDsaKeyPair`, and `MlDsaSignApi` over `mldsa-cold-tiers`'s portable `mldsa_poly` proofs and `verified-armv7/keccak.md`'s armv7 Keccak-f[1600] theorems.
- Pin the top-level theorems in `proofs/Rind/Armv7/Axioms.lean`, add `arch = "armv7"` ML-DSA entries to `benchmarks/verified.toml`, update `ALGORITHMS.md` and `proofs/README.md`, and run `admin/bench-report render`.

## Required

- [armv7's Keccak-f[1600] is proven](/quest/m3/verified-armv7/keccak.md) - proves armv7's Keccak-f[1600] sponge for SHAKE128/SHAKE256
- [ML-DSA is proven on x86_64 without AVX2 and the portable backend](/quest/m3/verified/mldsa-cold-tiers.md) - proves the shared portable `mldsa_poly` Rust arithmetic
