# [S] ML-KEM's portable sampler proof does not assume SampleNTT finishes

## Goal

The portable ML-KEM theorems that [kixel-ai/rind#1575](https://github.com/kixel-ai/rind/pull/1575) added, which x86_64 runs without AVX2, hold without `Halts`, in [the form rind's other samplers take](/quest/m1/tls-pq-proofs/mlkem-halts.md). After this and [the glue quest](/quest/m1/tls-pq-proofs/mlkem-halts-glue.md), no theorem in `proofs/` takes `Halts`, and the `!avx2` ML-KEM entries in `benchmarks/verified.toml` earn the strict ✓.

## Plan

- Restate #1575's portable rejection sampler with `loop_dspec` from `Rind/Core.lean`: no iteration fails or panics, and a return gives `Halts`'s witness. Carry that up through the portable key generation, encapsulation, and decapsulation theorems, as [mlkem-halts](/quest/m1/tls-pq-proofs/mlkem-halts.md) does for the AVX2 and aarch64 samplers.
- Re-pin both targets' `Axioms.lean`, give the `!avx2` entries the full status, update `proofs/README.md`, and run `admin/bench-report render`.
- Split from the m1 [TLS post-quantum epic](/quest/m1/tls-pq-proofs/README.md), which treats x86_64 without AVX2 as a cold tier (2026-12-07, `/quest-plan`).

## Required

- [No ML-KEM proof of rind's own samplers assumes SampleNTT finishes](/quest/m1/tls-pq-proofs/mlkem-halts.md) - supplies the loop lemma in `Rind/Core.lean` and the restated API theorems
