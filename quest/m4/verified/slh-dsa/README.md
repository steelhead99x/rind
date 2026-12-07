# SLH-DSA (FIPS 205) is proven

## Goal

SLH-DSA key generation, signing, and verification (SHA2 and SHAKE parameter sets) earn `benchmarks/verified.toml`'s strict `✓` on x86_64 and aarch64 against FIPS 205.

## Plan

- `rind/src/mid/slhdsa.rs` is pure Rust built directly over rind's SHA-256, SHA-512, and Keccak-f primitives, with multi-way hash kernels for the SHA-2 and SHAKE sets ([`ALGORITHMS.md`](/ALGORITHMS.md#slh-dsa)). The single-state primitives, `Keccak8Avx512.lean`'s eight-way Keccak-f, s2n-bignum's four-way Keccak-f, and the x86_64 four- and eight-way SHAKE256 kernels (`Shake4xAvx2.lean`, `Shake8Avx512.lean`) are already proven.
- The FIPS 205 Lean specification is `proofs/Rind/SlhDsa.lean` ([kixel-ai/rind#1263](https://github.com/kixel-ai/rind/pull/1263)), all twelve sets over the SHA-2, SHAKE256, HMAC, and MGF1 specs the other proofs use, run by `admin/spec-tests` (groups `slhdsa.a` and `slhdsa.b`) on ACVP's keyGen, sigGen, and sigVer vectors and against rind. It hashes 1,000 to 2,000 times a second, so an `s` set's signature takes too long to test; if a proof needs that, a twin over machine words, proven equal, would run it.
- Split (maintainer, 2026-12-01, on [kixel-ai/rind#1263](https://github.com/kixel-ai/rind/pull/1263)): ✅ land the spec as the first step and make this an epic of three children: the multi-way SHA-256 kernels, the x86_64 multi-way Keccak-f and SHAKE256 kernels, and the construction proof, which requires the other two and adds `verified.toml` (rejected: one quest rewritten to what remains, which is larger than `[L]` and cannot land in one PR; doing all the work in #1263, which holds a tested spec back behind the proofs).
- A new intrinsic model is checked only on hardware: x86_64's by `admin/simd-vectors.rs` on an x86_64 Linux CPU with AVX2 (and `admin/avx512-vectors.rs` for AVX-512), aarch64's by `admin/neon-vectors.rs` on an aarch64 CPU, so the x86_64 kernels need an x86_64 Linux AVX2 host.
