# [M] Run SymCrypt's bit-level Keccak in the spec tests through a lane-level twin

## Goal

The ML-KEM sections and the `-symcrypt` digest rows of the spec tests run SymCrypt's SHA-3 (`Rind.SymCrypt.Sha3`) through a twin over 64-bit lanes, proven equal to `KECCAK_f` and the sponge the server calls, so they check the same vectors and seeded cases against the same definitions in a fraction of the time.

## Plan

Measured in [the twins' PR](https://github.com/kixel-ai/rind/pull/1235), on a loaded M-series Mac:
- One `KECCAK_f` over `Vector Bool 1600` takes about 3.5 ms; `SampleNTT` takes about 11 ms, nearly all of it permutations.
- After that PR, an ML-KEM-1024 key generation takes about 0.3 s, mostly sampling `Â` and the PRF calls. The ML-KEM sections took 86 to 136 s each, unsampled, against 400 to 740 s before.
- Part of the cost is likely `ι.RC`, which re-runs `rc`'s LFSR (up to 254 steps) seven times per round. A table of the 24 round constants, proven equal to `ι.RC` by kernel `decide`, may be a cheap first step. Measure it before writing the lane-level twin.
- Also measure `Incremental.sponge.squeeze1`, which copies the whole squeezed buffer on each 3-byte squeeze.
- The proof needs `stringToState`/`stateToString` over lanes and each step mapping (θ, ρ, π, χ, ι) restated on `BitVec 64`, then the theorem bound to the functions `Rind.SpecTest.MlKem`'s twins call (`G`, `H`, `J`, `PRF`, and the XOF), without `native_decide`.
- The maintainer kept this follow-up on [the twins' PR](https://github.com/kixel-ai/rind/pull/1235#issuecomment-7328075695) (2026-12-01).

## Related

- [Spec-tests regrouping](/quest/m2/confidence/spec-tests-regroup.md) - rebalances the job's rows once the sections are cheaper
