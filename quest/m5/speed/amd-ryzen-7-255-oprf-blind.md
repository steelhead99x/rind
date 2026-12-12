# [S] OPRF ristretto255 blind on Ryzen 7 255 closes the 1.15× gap against RustCrypto

## Goal

On the official `amd-ryzen-7-255` host (Zen 4), `oprf-ristretto255-blind` takes no more than 1.1× RustCrypto's time. The 2026-12-06 refresh at steelhead99x/rind `5fb3bdc9` (pull request 440) recorded rind at 37.8 µs against RustCrypto's 32.8 µs, 1.15× in the median and in all three runs.

## Plan

This is not a regression. An interleaved A/B on the same host, pinned to one core, timed rind at 37.1 to 37.5 µs at both `958b6dd9` (the host's previous official data) and `5fb3bdc9`. RustCrypto took 33.1 to 33.5 µs at the old commit and 32.6 to 32.7 µs at the new one, so the ratio went from 1.11–1.13× to 1.13–1.14×. The old official file's 1.094× was the low end of that spread. The raw runs are in steelhead99x/rind-results under `results/amd-ryzen-7-255/5fb3bdc96bea7d17770d0079ea921aefedd637d6-fork`.

Profile (2026-12-06, main `6ce8630f`, the bench target run under `perf record -e cycles:u` and Callgrind, pinned to one core): rind's blind is 37.35 µs in the median of seven rounds (37.16 to 37.54). RustCrypto's is bimodal across rounds, 32.66 to 33.16 µs or 35.57 to 36.62, median 33.16. Of rind's cycles:

- 61% (about 22.7 µs) is the variable-base multiplication `blind * H(input)`, the same one evaluate pays (rind 27.4 against RustCrypto's 26.9 µs there).
- 24% (about 8.9 µs) is the two Elligator maps of `from_uniform_bytes`. Each map's `Fe::sqrt_ratio_m1` runs `pow_p58` as 254 separate `bignum_sqr_p25519` calls, about 4.4 µs a map. curve25519-dalek's exponentiation (`FieldElement51::pow2k`) takes about 3.0 µs.
- 12% (about 4.4 µs) is two encodings, each a `bignum_invsqrt_p25519` call of about 2.2 µs. RustCrypto encodes once. rind's second encoding is `Ristretto255::hash_to_group` serializing `H(input)` only to compare it with zeros, to refuse the identity.
- About 2% is `expand_message_xmd` and SHA-512. The random scalar is under 1%.

The fix, in order:

1. Refuse the identity in `hash_to_group` without encoding: a ristretto255 element is the identity exactly when its extended `X` or `Y` is zero (RFC 9496's equality against `(0, 1, 1, 0)`), a constant-time check of two field elements. That saves about 2.2 µs, which puts blind near 35.1 µs, 1.06× RustCrypto's 33.2. `ServerKey::evaluate`, which hashes the input itself, gains the same; the `evaluate` bench row times `blind_evaluate`, which decodes a blinded element instead, and does not move.
2. Only if step 1 leaves the cell over 1.1×: batch each run of squarings in `pow_p58` into one call that defers the full reduction to its end, as the internal `nsqr` loop of `bignum_invsqrt_p25519` does, instead of a call and a full reduction per square. `bignum_invsqrt_p25519` runs a whole exponentiation in about 2.2 µs against about 4.4 µs for a map now, so that is worth up to about 2 µs a map. New arithmetic needs its correctness argument stated, so prefer reusing s2n-bignum's verified code over writing a new kernel.

rind's multiplication is about 2.5 µs slower than curve25519-dalek's AVX2 four-way one, but evaluate, which pays it too, is within 2% of RustCrypto's, so it is out of this quest's scope. Profiles and timings: steelhead99x/rind-results, `results/diag/amd-ryzen-7-255-oprf-p384-profile-6ce8630f-2026-12-06/` ([rind-results#117](https://github.com/steelhead99x/rind-results/pull/117)).

## Hosts

- linux - the official `amd-ryzen-7-255` host (Zen 4, Oracle Linux) whose data shows the gap
