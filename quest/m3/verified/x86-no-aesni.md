# [XL] x86_64 AES without AES-NI is proven

## Goal

AES-GCM, AES header protection, and the AES modes earn the ✓ on x86_64 CPUs without AES-NI and PCLMULQDQ (Core 2, Nehalem, and SSE2-only virtual CPUs).

## Plan

- Runs: with SSSE3, aws-lc's `vpaes-x86_64` and `ghash-ssse3-x86_64` (`gcm_ghash_ssse3`) assembly, with rind's Rust port of the C that sets up its GHASH table, composed into AES-GCM as aws-lc composes them, taking turns over 3 KB; without SSSE3, rind's Rust ports of aws-lc's `aes_nohw.c` (`low/generic/aes_nohw.rs`, a bitsliced AES with the S-box as a circuit, about 1000 lines, which the portable backend and armv7 run in 64- and 32-bit words) and `gcm_nohw.c` (`low/generic/ghash_nohw.rs`).
- Already proven: the 32-bit configurations of `low/generic/aes_nohw.rs` and `low/generic/ghash_nohw.rs` are already proven in Lean in `proofs/Rind/Armv7/AesNohw*.lean` and `proofs/Rind/Armv7/GhashNohw.lean`; x86_64 runs the 128-bit SSE2 (`aes_nohw`) and 64-bit (`ghash_nohw`) configurations, which can adapt those proofs. libcrux's portable AES-GCM measured 3-7x slower.
- Route (aligned to the 2026-11-18 Lean ruling): Lean assembly proofs of the vpaes and SSSE3 GHASH routines on pyca/verified-garbage's vendored x86_64 instruction model against rind's Lean FIPS 197 and GCM specs; Aeneas to Lean for the two Rust ports, adapting `Armv7/AesNohw*.lean` and `Armv7/GhashNohw.lean` to x86_64's SSE2 / 64-bit configurations.
- Upstream: offering this work upstream belongs to [upstream-reports](/quest/m5/upstream-reports.md), parked in m5; this quest offers nothing upstream, and reports a bug it finds as [CONTRIBUTING.md](/CONTRIBUTING.md#upstream) says (maintainer, 2026-12-04, [kixel-ai/rind#1516](https://github.com/kixel-ai/rind/pull/1516)).
