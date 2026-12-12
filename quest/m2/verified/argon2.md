# [M] Argon2id is proven

## Goal

Argon2id (RFC 9106) and its streaming BLAKE2b (`rind/src/mid/blake2b.rs`, `rind/src/mid/argon2.rs`, `rind/src/high/argon2.rs`) are formally proven in Lean via Aeneas on x86_64 and aarch64, earning `benchmarks/verified.toml`'s strict `✓` on Argon2id's reported rows.

## Plan

Rescoped 2026-12-11 (maintainer, `/quest-plan`): ✅ drop SPAKE2+ and OPAQUE from this quest because [remove-niche-protocols](/quest/m0/slim-down/remove-niche-protocols.md) removes both from `rind`, keeping Argon2id and BLAKE2b.

- **Argon2id and BLAKE2b (`rind/src/mid/blake2b.rs`, `rind/src/mid/argon2.rs`, `rind/src/high/argon2.rs`)**:
  - Prove streaming BLAKE2b retains even a full final block for its final flag. Derive `H_0` using the requested memory cost in its transcript and the rounded cost in the matrix. Prove `H'` for both the single digest and the chain of 32-byte prefixes followed by a variable-length digest.
  - Prove scalar `G` / BlaMka against RFC 9106, then show that each AVX-512F, AVX2, SSSE3 and NEON kernel implements that compression, including the 32-bit products, wrapping adds, lane permutations and Set/Xor stores. Compose `G`, the independent address generator, and `proofs/Rind/Argon2/Traversal.lean`'s `traversal_spec` with the memory wrapper's first-pass writes and later XORs, replacing the opaque kernel and seed hash in `FunsExternal.lean` with proven ones. Cover final lane XOR, derive/verify, length errors and allocation failure. The data-dependent reference word after pass zero's first two slices retains its existing declassification.
- Pin top-level Argon2id theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document Argon2id in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing Argon2id `admin/bench-report` `OPERATIONS` rows.
