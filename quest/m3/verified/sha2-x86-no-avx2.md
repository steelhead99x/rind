# [L] x86_64 SHA-2 without AVX2 is proven

## Goal

SHA-256, SHA-384, and SHA-512, and the MACs and KDFs over them, earn the ✓ on every x86_64 tier without AVX2 (Sandy Bridge, Westmere, Core 2, and AMD before Zen), where today only Intel's AVX SHA-512 is proven.

## Plan

- Runs: aws-lc's `sha256_block_data_order_avx` on Intel with AVX, `_ssse3` elsewhere, and `_nohw` without SSSE3; aws-lc's `sha512_block_data_order_nohw` on AMD and on Intel without AVX (`low/x86_64/aws_lc/`). They are 2.2x faster than the pure Rust routines and 1.3-1.5x faster than HACL*'s SHA-256.
- Already proven: aws-lc's AVX SHA-512, by SAW.
- Route (aligned to the 2026-11-18 Lean ruling): Lean assembly proofs on pyca/verified-garbage's vendored x86_64 instruction model against `Rind/HashSpec.lean`'s FIPS 180-4 specs. If [awslabs/s2n-bignum#420](https://github.com/awslabs/s2n-bignum/pull/420)'s scalar SHA-512 routine measures as fast as aws-lc's `nohw`, taking it with its upstream proof is also valid.
- Upstream: offering this work upstream belongs to [upstream-reports](/quest/m5/upstream-reports.md), parked in m5; this quest offers nothing upstream, and reports a bug it finds as [CONTRIBUTING.md](/CONTRIBUTING.md#upstream) says (maintainer, 2026-12-04, [kixel-ai/rind#1516](https://github.com/kixel-ai/rind/pull/1516)).
