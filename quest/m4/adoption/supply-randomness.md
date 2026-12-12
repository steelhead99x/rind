# [XS] Document how an application supplies rind's randomness

## Goal

rind's docs show an application that treats its CSPRNG as a port (hexagonal architecture, a sandbox, or a JS host) how to supply rind's randomness without rind making syscalls of its own: getrandom 0.4's custom backend, its `wasm_js` backend, and the deterministic constructors (`from_seed`, scalars) for keys built from caller bytes. `ARCHITECTURE.md`'s "No call takes a random source" rule stays.

## Plan

Decided with the maintainer on 2026-12-08 (`/quest-plan`), from user feedback that rind draws randomness as a side effect: ✅ document the existing seam (rejected: explicit-randomness variants of every randomized call, a second way to do each job where caller-chosen ECDSA nonces can leak the key; a `RandomSource` parameter on every call, a breaking reversal of the rule; no change).

- Every draw already goes through `rind/src/mid/rng.rs`'s `SystemRandom`, which calls `getrandom::fill`, or the FIPS DRBG, which seeds from `getrandom::fill`. Confirm that still holds, then say so in the `rand` module's docs.
- Add a "Supplying randomness" section to `rind/README.md`, with the custom backend's `--cfg getrandom_backend="custom"` and its extern function, checked against getrandom 0.4's docs, and point `MIGRATING.md`'s random-source section and `ARCHITECTURE.md`'s rule at it.
- Build a small example with the custom backend once, by hand, to check the documented steps. Record it in the PR's `## Validation`; it needs no CI job.
