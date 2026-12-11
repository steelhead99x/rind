# [L] aarch64 without the crypto extension is proven

## Goal

Every operation earns the ✓ on aarch64 cores without the crypto extension (the Raspberry Pi 4's Cortex-A72 among them): AES-GCM and the AES modes over vpaes and NEON GHASH, and SHA-256 over aws-lc's scalar routine. (SHA-1 `sha1_block_data_order_nohw` is owned by [sha1](/quest/m5/verified/sha1.md).)

## Plan

- Runs: aws-lc's `vpaes-armv8` (key schedule, encrypt, decrypt, CTR, CBC; NEON `tbl` lookups, no secret-indexed memory) and `ghash-neon-armv8` (`gcm_init_neon`, `gcm_ghash_neon`), composed into AES-GCM over each eight blocks by rind's Rust as aws-lc composes them; aws-lc's `sha256_block_data_order_nohw`. SHA-512's `nohw` is already proven, and `proofs/Rind/Aarch64/GhashNeonCt.lean` already proves constant-time leakage of `gcm_ghash_neon` in Lean on `RindIsa.AArch64.GhashNeon`.
- Route (aligned to the 2026-11-18 Lean ruling): Lean assembly proofs on pyca/verified-garbage's vendored aarch64 instruction model (`RindIsa.AArch64`, cosimulated via `admin/prove vg`) against rind's Lean FIPS 197, GCM, and SHA-256 specs (`Rind/Spec.lean`, `Rind/HashSpec.lean`); Aeneas for rind's composition.
- Upstream: offering this work upstream belongs to [upstream-reports](/quest/m5/upstream-reports.md), parked in m5; this quest offers nothing upstream, and reports a bug it finds as [CONTRIBUTING.md](/CONTRIBUTING.md#upstream) says (maintainer, 2026-12-04, [kixel-ai/rind#1516](https://github.com/kixel-ai/rind/pull/1516)).

## Related

- [SHA-1 is proven on every x86_64 and aarch64 tier and the portable backend](/quest/m5/verified/sha1.md) - owns aarch64 `sha1_block_data_order_nohw`
