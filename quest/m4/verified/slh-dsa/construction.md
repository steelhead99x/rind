# [XL] SLH-DSA's construction is proven

## Goal

`rind/src/mid/slhdsa.rs`'s key generation, signing, and verification are proven in Lean against `proofs/Rind/SlhDsa.lean` (FIPS 205) for the SHA2 and SHAKE sets on x86_64 and aarch64, and the SLH-DSA rows earn `benchmarks/verified.toml`'s strict `✓`.

## Plan

- Translate `mid/slhdsa.rs` through Aeneas to Lean, prove each FIPS 205 building block (WOTS+, XMSS, the hypertree, FORS, and the hash instantiations) and the top-level keygen, sign, and verify APIs against `Rind/SlhDsa.lean`, calling the multi-way kernels' theorems and the single-state SHA-2 and Keccak proofs, pin them in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document all parameter sets in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing `admin/bench-report` SLH-DSA `OPERATIONS` rows (`sha2-128s`, `sha2-128f`, and `shake-128f`; register additional parameter-set rows first if badging them).
- Aeneas cannot instantiate `Params` at a concrete set (its auto-trait supertraits, as `UPSTREAM.md` records for ML-KEM), so start the translation from the generic `verify` and `KeyPair` methods, as ML-KEM's does.
- Spike ([kixel-ai/rind#1263](https://github.com/kixel-ai/rind/pull/1263), 2026-11-29, Charon and Aeneas nightly-2026.11.03, from the generic `verify` and `KeyPair` methods, with `low`, `mid::sha2`, `mid::sha3`, `mid::rng`, and `mid::util` opaque): Aeneas translated the address setters, `Hasher::new`, `to_int`, `fors_indices`, and the callers that only call the rest (`verify`, `top_root`, the `KeyPair` methods), but refused the bodies of 14 functions and of the closures in six (`Hasher::f` and `prf_msg` among them, whose own bodies translated), leaving each a `sorry` (or, for `merkle_sign`, nothing). So the proof first needs `mid/slhdsa.rs` reshaped for Aeneas, its speed measured against today's with `bench`, or a hand model of each, quote-checked by `admin/prove`. What it refused:
  - nested borrows, the `&[&[u8]]` the hashing glue passes: `shake256`, `sha2`, and `Hasher::thash_in` (and `shake256_xn` and `Sha256State::finish_x8` below them);
  - closures returning borrows, in `core::array::from_fn` and `each_ref().map` ("Can't end abstraction ... non-endable"): `Hasher::f`, `wots_gen_leaves`, `treehash`, and `thash_in`;
  - loops over borrowed state ("Could not match the contexts"): `sign_internal`, `hash_message`, `wots_gen_leaves`, and `compute_root`, and a shared loan holding borrows in `prf_msg`'s closure;
  - a `continue` to an outer loop: `treehash`;
  - the slice pattern `if let ([input], [addr, ..])` (`&raw const`) and an internal error: `Hasher::thash`;
  - "Unreachable", "Unimplemented", and "There should be no bottoms in the value", from the chunked iteration: `chain_lengths`, `merkle_sign`, `wots_pk_from_sig`, `fors_sign`, and `fors_pk_from_sig`.

## Required

- [Multi-way SHA-256 kernels](/quest/m4/verified/slh-dsa/sha256-multiway.md) - the SHA2 sets' lanes hash through them
- [x86_64 multi-way Keccak kernels](/quest/m4/verified/slh-dsa/keccak-multiway.md) - the SHAKE sets' lanes hash through them on x86_64
