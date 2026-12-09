# [M] The portable backend's X25519 is proven

## Goal

X25519 on rind's portable backend earns the ✓, from the agreement API down to curve25519-dalek, as armv7's does on a CPU without NEON.

## Plan

- The portable backend runs the same `low::portable::curve25519` glue over dalek's serial backend, 64-bit on 64-bit targets and 32-bit on 32-bit ones, so armv7's proof applies with the target renamed: extend `admin/prove`'s portable translation to the agreement API as `extract_armv7` does, write `Rind/Portable/{Dispatch,X25519Bytes,X25519}.lean` from x86_64's, and give the portable backend a `Curve25519.lean` like armv7's without the NEON check.
- Consume the checked vendored dalek `mul_clamped` and `mul_base_clamped` theorems from [baif-dalek-proofs](/quest/m5/verified-armv7/baif-dalek-proofs.md), extending that vendored proof closure and `admin/prove dalek` to `64bit-tables` as well as `32bit-tables`, since the portable backend builds both.
- Add the portable `x25519-ecdh` entry to `benchmarks/verified.toml`.

## Required

- [BAIF's curve25519-dalek Lean proofs are vendored and checked](/quest/m5/verified-armv7/baif-dalek-proofs.md) - provides the checked vendored dalek proofs without introducing temporary hand-restated `Rind/Portable/` axioms that `admin/ledger` would reject

## Related

- [armv7's X25519 proof](/proofs/Rind/Armv7/Curve25519.lean) - this reuses its case for a CPU without NEON, where `dalekX25519_eq_rfcx25519` connects dalek's byte spec to the common numeric result `rfcx25519` used by both `cpuX25519` and `cpuX25519Base`
