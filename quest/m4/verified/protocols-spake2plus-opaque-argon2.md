# [L] SPAKE2+, OPAQUE, and Argon2id are proven

## Goal

SPAKE2+ (RFC 9383 and Matter PASE), OPAQUE (RFC 9807), and Argon2id (RFC 9106) are formally proven in Lean via Aeneas on x86_64 and aarch64 over rind's proven P-256, `ristretto255`, OPRF, HKDF, HMAC, and BLAKE2b/BlaMka routines, earning `benchmarks/verified.toml`'s strict `✓` on their reported rows (with OPAQUE documented in `proofs/README.md` unless OPAQUE report rows are registered first).

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ group password-based protocols and KDF (`SPAKE2+`, `OPAQUE`, `Argon2id`) into one quest over the `ristretto255 + hash-to-curve` and OPRF proofs (rejected: one quest per protocol; one combined umbrella quest).

- **SPAKE2+ (`rind/src/high/spake2plus.rs`)**:
  - Translate `high/spake2plus.rs` via Aeneas and prove `ProverSecrets`, `VerifierRecord`, transcript hashing (`TT`), `M`/`N` blinding point checks, key schedule (`Ka`/`Ke`/`KcA`/`KcB`), and mutual confirmation against RFC 9383 (P-256) and Matter PASE.
- **Argon2id and BLAKE2b (`rind/src/mid/blake2b.rs`, `rind/src/mid/argon2.rs`, `rind/src/high/argon2.rs`)**:
  - Prove streaming BLAKE2b retains even a full final block for its final flag. Derive `H_0` using the requested memory cost in its transcript and the rounded cost in the matrix. Prove `H'` for both the single digest and the chain of 32-byte prefixes followed by a variable-length digest.
  - Prove scalar `G` / BlaMka against RFC 9106, then show that each AVX-512F, AVX2, SSSE3 and NEON kernel implements that compression, including the 32-bit products, wrapping adds, lane permutations and Set/Xor stores. Compose `G`, the independent address generator, and the indexing theorem with the memory wrapper's first-pass writes and later XORs. Cover final lane XOR, derive/verify, length errors and allocation failure. The data-dependent reference word after pass zero's first two slices retains its existing declassification.
- **OPAQUE (`rind/src/high/opaque.rs` and `high/opaque/`)**:
  - Translate `high/opaque/` via Aeneas and prove client and server registration, envelope creation/recovery, `3DH` AKE (`KE1`, `KE2`, `KE3`), fake-record handling for unregistered accounts, and session-key derivation against RFC 9807 over `/quest/m4/verified/protocols-vrf-oprf-frost.md`'s OPRF proof and the Argon2id/HKDF/HMAC/P-256/`ristretto255` proofs.
- Pin top-level theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document all three in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing SPAKE2+ and Argon2id `admin/bench-report` `OPERATIONS` rows (only adding OPAQUE `verified.toml` entries if OPAQUE benchmarks and `OPERATIONS` rows are registered first).

## Required

- [Argon2id's reference block selection](/quest/m4/verified/argon2id-indexing.md) - supplies the reference-area and initialized-prefix theorems for the memory fill
- [ristretto255 and hash-to-curve are proven](/quest/m4/verified/ristretto255-and-hash-to-curve.md) - proves `ristretto255` and hash-to-curve used by OPAQUE
- [ECVRF, OPRF/VOPRF, and FROST are proven](/quest/m4/verified/protocols-vrf-oprf-frost.md) - proves the OPRF building block OPAQUE composes over
