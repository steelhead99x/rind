# [M] SLH-DSA is proven on portable, x86_64 without AVX2, and aarch64 without crypto

## Goal

All twelve FIPS 205 SLH-DSA parameter sets (SHA-2 and SHAKE variants) earn `benchmarks/verified.toml`'s strict `✓` on the portable backend, x86_64 without AVX2, and aarch64 without the crypto extension, composing `SlhDsaSign` and `SlhDsaVerify` over each cold tier's proven SHA-256, SHA-512, and SHA-3/Keccak backends. (ARMv7 SLH-DSA is split into [verified-armv7/slhdsa](/quest/m3/verified-armv7/slhdsa.md) so these tiers are not blocked behind armv7's Keccak proof.)

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ add an explicit cold-tier SLH-DSA proof quest under `m3/verified/` so all three shipped NIST PQ standards (ML-KEM, ML-DSA, SLH-DSA) have full cold-tier coverage (rejected: leaving cold-tier SLH-DSA unproven).

- Extend `admin/prove`'s `Portable` extraction (and the `X86_64`/`Aarch64` non-AVX2/no-crypto dispatch theorems) to cover `mid::slhdsa` and `high::signature::slh_dsa`, instantiating the existing `SlhDsaSign` and `SlhDsaVerify` FIPS 205 construction proofs over the proven SHA-256, SHA-512, and SHA-3/Keccak dispatch proofs (including aarch64's existing four-lane `sha3_keccak4_f1600_alt` proof) on each tier.
- Pin the new top-level theorems in `proofs/Rind/{Portable,X86_64,Aarch64}/Axioms.lean`, add the cold-tier SLH-DSA rows to `benchmarks/verified.toml`, update `ALGORITHMS.md` and `proofs/README.md`, and run `admin/bench-report render`.

## Required

- [x86_64 SHA-2 without AVX2 is proven](/quest/m3/verified/sha2-x86-no-avx2.md) - supplies the x86_64 `!avx2` SHA-256/SHA-512 proofs for SHA-2 SLH-DSA sets
- [aarch64 without the crypto extension is proven](/quest/m3/verified/aarch64-no-crypto.md) - supplies the aarch64 `!crypto` SHA-256 proof for SHA-2 SLH-DSA sets

## Related

- [ARMv7 SLH-DSA is proven](/quest/m3/verified-armv7/slhdsa.md) - covers armv7 SLH-DSA once armv7 Keccak-f[1600] lands
