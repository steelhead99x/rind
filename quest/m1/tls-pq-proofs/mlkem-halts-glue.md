# [M] No ML-KEM proof of the verified-garbage glue assumes SampleNTT finishes

## Goal

The ML-KEM-768 theorems that [kixel-ai/rind#1558](https://github.com/kixel-ai/rind/pull/1558) added for verified-garbage's routines hold without `Halts`, in the form rind's own samplers take ([kixel-ai/rind#1740](https://github.com/kixel-ai/rind/pull/1740)). ML-KEM-768's entries on the tiers that run verified-garbage's routines then earn the strict ✓: encapsulation on x86_64 (with and without AVX2) and on aarch64 with the SHA-3 instructions, and key generation and decapsulation with AVX-512. Those include the server side of `X25519MLKEM768`.

Non-goals: changing any Rust.

## Plan

- verified-garbage's routines bound `SampleNTT` themselves and report when they reach the bound, and rind then falls back to its own arithmetic (`mid/mlkem.rs`). Their axioms already state a bounded contract, so only the fallback branch needs restating. Restate it in the `MlKemKem.lean` and `MlKemDecapKey.lean` theorems (`encaps_mitigated_fips`, `parse_mitigated_fips`, `keygen_mitigated_fips`, `decaps_undecoded_fips`) with [kixel-ai/rind#1740](https://github.com/kixel-ai/rind/pull/1740)'s sampler lemmas.
- Re-pin both targets' `Axioms.lean`, and give the affected `benchmarks/verified.toml` entries (including the `!avx2` ML-KEM-768 encapsulation entry, whose VG fallback runs over the unified `Simd` proof) the full status. Update `proofs/README.md` and `ALGORITHMS.md`, then run `admin/bench-report render`.
