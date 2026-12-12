# [M] ARMv7 SLH-DSA is proven

## Goal

All twelve FIPS 205 SLH-DSA parameter sets (SHA-2 and SHAKE variants) earn `benchmarks/verified.toml`'s strict `✓` on `armv7`, composing `SlhDsaSign` and `SlhDsaVerify` over armv7's already-proven SHA-256 and SHA-512 backends and armv7's proven Keccak-f[1600] sponge.

## Plan

Split out of [slhdsa-cold-tiers](/quest/m3/verified/slhdsa-cold-tiers.md) so non-armv7 cold-tier SLH-DSA proofs are not blocked behind armv7's `[XL]` Keccak-f[1600] proof, matching the 2026-12-10 decision in [m3/verified/README.md](/quest/m3/verified/README.md).

- Extend `admin/prove`'s `Armv7` extraction to cover `mid::slhdsa` and `high::signature::slh_dsa`, composing `SlhDsaSign` and `SlhDsaVerify` over armv7's proven SHA-256, SHA-512, and Keccak-f[1600] proofs.
- Pin the top-level theorems in `proofs/Rind/Armv7/Axioms.lean`, add `arch = "armv7"` SLH-DSA entries to `benchmarks/verified.toml`, update `ALGORITHMS.md` and `proofs/README.md`, and run `admin/bench-report render`.

## Required

- [armv7's Keccak-f[1600] is proven](/quest/m3/verified-armv7/keccak.md) - proves armv7's Keccak-f[1600] sponge for SHAKE SLH-DSA parameter sets
