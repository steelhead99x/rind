# [S] Profile P-521 arithmetic and API costs on Arrow Lake P-cores and E-cores

## Goal

Paired P-core and E-core profiles on `desktop` (Arrow Lake) attribute rind's E-core P-521 gap (1.22 to 1.35x OpenSSL and verified-garbage) across fixed-base multiplication, variable-base multiplication, and API overhead, and compare those components on P-cores before proposing any implementation or dispatch change.

Non-goal: changing P-521 dispatch or adding a new kernel without first confirming the root cause and verifying no P-core regression.

## Plan

Found by the dual-core-type desktop collection in [kixel-ai/rind#1413](https://github.com/kixel-ai/rind/pull/1413) (at `af913bd0`): on Arrow Lake E-cores, rind takes 1.29x OpenSSL for P-521 ECDH, 1.22x OpenSSL for DER verification, 1.32x verified-garbage for signing, and 1.35x verified-garbage for fixed-format verification, while ranging from 0.77x to 1.01x on P-cores. On Arrow Lake (`BMI2` + `ADX`, no AVX-512), `rind/src/low/x86_64/adx_mux.rs` dispatches all P-521 operations to s2n-bignum's BMI2+ADX routines.

Decided 2026-12-02 (maintainer, [kixel-ai/rind#1413#issuecomment-7354973938](https://github.com/kixel-ai/rind/pull/1413#issuecomment-7354973938)): ✅ profile P-521 on both core types, separating fixed-base multiplication, variable-base multiplication, and API costs (rejected: keeping the recorded gap reason without profiling).

- Run paired profiles on `desktop`'s reserved P-cores and E-cores with identical inputs and operation boundaries for P-521 ECDH, ECDSA signing, and both DER and fixed-format verification.
- Separate fixed-base scalar multiplication, variable-base scalar multiplication, and API work (point decoding, signature format conversion, nonce generation, setup), comparing against OpenSSL and verified-garbage with matching inputs and formats.
- Check that the measured component timings sum to the end-to-end E-core gap across repeated paired runs, and record which costs explain the gap (and how they behave on P-cores) in the PR / `benchmarks/gaps.toml` (filing a follow-up implementation issue only if a concrete, P-core-neutral win is identified).

## Hosts

- linux - `desktop` is the Arrow Lake hybrid host

## Closes

- [#1468](https://github.com/kixel-ai/rind/issues/1468)
