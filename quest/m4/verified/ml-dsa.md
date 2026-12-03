# [XL] ML-DSA-44, ML-DSA-65, and ML-DSA-87 are proven

## Goal

ML-DSA-44, ML-DSA-65, and ML-DSA-87 key generation, signing, and verification earn `benchmarks/verified.toml`'s strict `✓` on x86_64 (AVX2) and aarch64 (NEON) against FIPS 204.

## Plan

- The FIPS 204 spec the theorems state is VG's, `VerifiedGarbage.Spec.MlDsa`, vendored as is (maintainer, [2026-12-01](https://github.com/kixel-ai/rind/pull/1266#issuecomment-7330921217); rejected: rind's own transliteration in `Rind/Spec.lean`), which `admin/import-vg-models` vendors and `admin/spec-tests` runs on every ACVP and Wycheproof vector in its domain and on rind's keys and signatures; `proofs/Rind/VgSha3.lean` proves the SHAKE128 and SHAKE256 it hashes with are `Rind/Sha3.lean`'s sponge, which rind's Keccak proofs already reach.
- VG's spec bounds each rejection loop by a `Bounds` (`minBounds` is FIPS 204 Appendix C's) and returns `Option`. rind's loops are unbounded, so state each theorem for some bounds, such as: when rind returns a key or signature, `keyGenInternal p b` or `signMu p b` returns it for every `b` at least the iterations rind ran, and verification agrees with `verifyMu` under bounds no input can reach.
- Every x86_64 AVX2 and aarch64 NEON polynomial routine rind runs for ML-DSA is HOL Light proven in `s2n-bignum` (from `mldsa-native`), and Keccak-f (single-state, 4-way, and 8-way) is proven in Lean. Restate s2n-bignum's ML-DSA theorems as one axiom per opaque wrapper in `proofs/Rind/{X86_64,Aarch64}/MlDsaRoutines.lean` under the composition rule, only for the routines a proof reaches, checking each routine's object bytes and tables via `admin/prove bytes`.
- The aarch64 wrappers call the s2n-bignum routine only on some inputs, so the proofs cover the generic Rust fallback too: `mldsa_rej_uniform_vartime` only for `offset == 0` and a buffer a multiple of 24 bytes; `mldsa_rej_uniform_eta{2,4}_vartime` only for `offset == 0` and exactly 136 or 272 bytes (with ML-KEM's table); `mldsa_reduce` and `mldsa_nttunpack` are generic Rust.
- Translate `mid/mldsa.rs` (and `high/signature`'s ML-DSA dispatch) through Aeneas to Lean. A spike on aarch64 (`charon --start-from` `keygen`, `public_key_from_secret`, `sign_internal`, and `verify_internal`, `--opaque crate::low` but `low::aarch64::mldsa` and `low::generic::mldsa_poly`) translated the packing and unpacking helpers, `hints_valid`, `unpack_hints`, `decompose`, `use_hint`, `t1_hat`, and `sample_in_ball` as written, and refused these, to reshape first as earlier proofs did:
  - `verify_internal`: an early return inside a loop;
  - `sign_internal`: a break to the outer `'attempts` loop;
  - `pack_hints`: a return inside nested loops;
  - `keygen`, `expand_a`, and `expand_s`: an Aeneas `Unreachable` (its interpreter's `Interp.ml`) at a mutable reborrow, `pk.split_at_mut(SEED_LEN)` and `&mut filled[..polys.len()]`;
  - `public_key_from_secret` and `compute_t`: zips over `chain`ed `iter_mut`s, which Aeneas's `Iterator` model lacks (`chain`, `zip`), "could not match the contexts" and "unimplemented";
  - `expand_mask`, and `mldsa_poly`'s generic `mldsa_rej_uniform_vartime` and `rej_eta` loops: Aeneas internal errors, on `chunks_mut(8).enumerate()`, a `break`, and nested `for`s over arrays;
  - `mldsa_poly::rows`: a raw-pointer cast, which needs a hand model quoting it, or a reshape to safe Rust;
  - `ReuseCache::get_or_build`'s atomics are already opaque in `FunsExternal`.
  `Params` has the five auto traits among its supertraits, as ML-KEM's does, which Aeneas cannot instantiate at a concrete type (`UPSTREAM.md`), so the theorems start, as ML-KEM's do, from functions that take the parameter set as an argument.
  Measure each reshape against aws-lc-rs (`gh workflow run bench -f benches='mldsa'`) and keep its ctgrind rows passing.
- Prove packing and unpacking (`pk`, `sk`, `sig`, `t1`, `t0`, `s1`, `s2`, `z`, `w1`, hints), `Power2Round`, `Decompose`, `UseHint`, `MakeHint`, `ExpandA`, `ExpandS`, `ExpandMask`, and `SampleInBall` against VG's, then key generation, verification, and signing (every returned signature valid against FIPS 204's rejection-sampling loop, without proving termination, as the settled rule for ECDSA signing says).
- Pin all top-level theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document ML-DSA-44, ML-DSA-65, and ML-DSA-87 in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing `mldsa65` rows in `admin/bench-report`'s `OPERATIONS` (registering `mldsa44`/`mldsa87` rows first if badging them).
