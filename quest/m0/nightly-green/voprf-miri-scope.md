# [XS] Scope VOPRF's Miri round trips to distinct unsafe and layout paths

## Goal

`high::oprf::voprf::tests::round_trips` runs under Miri in a fraction of its current 2h16m runtime on `miri (s390x)` while still covering every distinct unsafe arithmetic, pointer layout, endianness, and lifetime path in VOPRF construction, finalization, and drop.

## Plan

- `rind/src/high/oprf/voprf/tests.rs:251-279` loops over all four suites (`RISTRETTO255_SHA512`, `P256_SHA256`, `P384_SHA384`, `P521_SHA512`) and runs a three-element batch, direct evaluations, and single-element round trips for each. On `miri (s390x)`, that single test consumed 8,164 s out of a ~4.5h job, risking timeouts.
- Trace which suites and batch/single cases reach distinct unsafe arithmetic, pointer layouts, or key/buffer lifetimes (`voprf.rs` itself has no `unsafe` and delegates to `mid` curves already covered by Miri).
- Under `cfg(miri)`, narrow `round_trips` (matching `sh/miri.sh:18-22`'s policy and `voprf/tests.rs:347`'s existing `cfg(miri)` guard on `largest_batch`) to the minimal representative cases covering distinct paths, while preserving full native suite coverage and big-endian/32-bit Miri checks.

## Related

- [voprf-avx2-debug](/quest/m0/nightly-green/voprf-avx2-debug.md) - separate debug timeout on `largest_batch` under x86_64 AVX-512-denied builds

## Closes

- [#1346](https://github.com/kixel-ai/rind/issues/1346)
