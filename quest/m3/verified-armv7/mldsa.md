# [M] ARMv7 ML-DSA is proven

## Goal

ML-DSA-44, ML-DSA-65, and ML-DSA-87 key generation, signing, and verification are proven on `armv7` in Lean via Aeneas against `Rind.MlDsaSpec`, composing the proven portable `low::generic::mldsa_poly` polynomial arithmetic with armv7's proven Keccak-f[1600] sponge, and registered in `benchmarks/verified.toml` as `assumed`. A `✓` waits on [an audited FIPS 204 spec](/quest/m3/verified/mldsa-cold-tiers.md) and on grounding the AArch32 model under armv7's Keccak-f.

## Plan

Split out of [mldsa-cold-tiers](/quest/m3/verified/mldsa-cold-tiers.md) so non-armv7 cold-tier ML-DSA proofs are not blocked behind armv7's `[XL]` Keccak-f[1600] proof, matching the 2026-12-10 decision in [m3/verified/README.md](/quest/m3/verified/README.md).

- Extend `admin/prove`'s `Armv7` extraction to cover `mid::mldsa` and `high::signature::ml_dsa`, instantiating `MlDsaApi`, `MlDsaKeyPair`, and `MlDsaSignApi` over the portable `mldsa_poly` proofs (`Rind/X86_64/MlDsaPortable.lean`, `MlDsaPortableNtt.lean` and `MlDsaNatural.lean`, which `admin/prove` copies to `Rind/Portable/`) and armv7's Keccak-f[1600] theorems. `Rind/Portable/MlDsaRoutines.lean` is the one to follow for armv7.
- Pin the top-level theorems in `proofs/Rind/Armv7/Axioms.lean`, add `arch = "armv7"` ML-DSA entries to `benchmarks/verified.toml` with notes naming the unaudited foundations, update `ALGORITHMS.md` and `proofs/docs/mldsa.md`, and run `admin/bench-report render`.

## Related

- [ML-DSA's FIPS 204 spec is grounded in an audited one](/quest/m3/verified/mldsa-cold-tiers.md) - what a `✓` waits on
