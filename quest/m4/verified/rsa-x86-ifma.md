# [L] x86_64's dual RSAZ IFMA exponentiation is proven

## Goal

On x86_64 CPUs with AVX-512 IFMA (Ice Lake and later, Zen 4 and later), aws-lc's dual RSAZ, which runs both CRT exponentiations at once for the keys pyca/verified-garbage's CRT does not take (a modulus narrower than its two padded primes together, such as the 2945- to 3008-bit and 3969- to 4032-bit keys of balanced primes), is proven, so RSA signing and decryption with those keys are proven there too.

## Plan

- Runs (`low/x86_64/rsaz_avx512.rs`): `rsaz_amm52x30_x2_ifma256` and `rsaz_amm52x40_x2_ifma256`, almost-Montgomery products over 52-bit limbs two moduli at a time, and `extract_multiplier_2x30_win5` and `extract_multiplier_2x40_win5`, gathering by masking all 32 window entries, under rind's Rust port of aws-lc's driving C. No benchmark row has such a key.
- 2048-, 3072-, and 4096-bit keys run pyca/verified-garbage's CRT instead, whose theorem `proofs/Rind/X86_64/VgRsa.lean` imports as `ifma_crt_spec`: since [kixel-ai/rind#814](https://github.com/kixel-ai/rind/pull/814) at 2048 and 4096 bits, and since [kixel-ai/rind#1661](https://github.com/kixel-ai/rind/pull/1661) at 3072 on every IFMA CPU, where at VG `7768cb5e` it took 0.82 to 0.89 of the dual RSAZ's time on Granite Rapids, Zen 4, and Zen 5. Delete this quest once a later VG also takes the narrower-modulus keys and rind switches them.
- Route (aligned to the 2026-11-18 Lean ruling): prove the dual RSAZ IFMA assembly routines in Lean on pyca/verified-garbage's vendored x86_64 instruction model (which already models AVX-512F, AVX-512VL, IFMA `vpmadd52luq`/`vpmadd52huq`, and opmask registers) against an almost-Montgomery specification, and prove the Rust driver with Aeneas.
- Taking the proven Karatsuba path on IFMA hosts instead is not a route unless it measures as fast.
- Upstream: offering this work to awslabs/s2n-bignum belongs to [upstream-reports](/quest/m5/upstream-reports.md), parked in m5; this quest offers nothing upstream, and reports a bug it finds as [CONTRIBUTING.md](/CONTRIBUTING.md#upstream) says (maintainer, 2026-12-04, [kixel-ai/rind#1516](https://github.com/kixel-ai/rind/pull/1516)).

## Required

- [RSA signing, decryption, and key generation are proven](/quest/m4/verified/rsa-sign.md) - the CRT glue this exponentiation slots into
