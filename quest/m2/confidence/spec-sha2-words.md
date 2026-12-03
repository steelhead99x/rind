# [M] Run the SHA-2 spec's HMAC and PBKDF2 tests through a word-level twin

## Goal

The spec tests' PBKDF2 and HMAC rows run `Rind.Sha2`'s and `Rind.HashSpec`'s SHA-2 through a twin over machine words and arrays, proven equal to the `sha256.hash`, `sha384`, and `sha512` the server calls, so the `rest` group checks the same vectors against the same definitions in a fraction of the time.

## Plan

Measured in [the twins' PR](https://github.com/kixel-ai/rind/pull/1235):
- One HMAC-SHA512 takes about 3.6 ms (about 0.9 ms per compression) and one HMAC-SHA256 about 1 ms. The spec computes on `BitVec 64` over `Nat`, whose values past 2^63 are bignums, and on lists it appends to and indexes linearly.
- PBKDF2 was 2,539 of the 2026-11-28 nightly's ~13,400 core-seconds. Wycheproof's SHA-512 file alone iterates HMAC about 237,000 times, and the driver already skips RFC 6070's 2^24-iteration vector.
- Unlike the ML-KEM matrix and the s2n schedule that PR fixed, this cost is intrinsic to the spec's representation, not a compiler or recursion accident.
- A twin on `UInt64`/`UInt32` and `Array` mirrors the spec's rounds. `UInt64.toBitVec` lemmas carry each operation across, and the theorem must hold for every message length. Bind the server's `hashOf` to it.
- The maintainer kept this follow-up on [the twins' PR](https://github.com/kixel-ai/rind/pull/1235#issuecomment-7328075695) (2026-12-01).

## Related

- [Spec-tests regrouping](/quest/m2/confidence/spec-tests-regroup.md) - rebalances the job's rows once the sections are cheaper
