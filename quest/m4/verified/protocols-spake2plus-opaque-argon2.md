# [L] SPAKE2+, OPAQUE, and Argon2id are proven

## Goal

SPAKE2+ (RFC 9383 and Matter PASE), OPAQUE (RFC 9807), and Argon2id (RFC 9106) are formally proven in Lean via Aeneas on x86_64 and aarch64 over rind's proven P-256, `ristretto255`, OPRF, HKDF, HMAC, and BLAKE2b/BlaMka routines, earning `benchmarks/verified.toml`'s strict `✓` on their reported rows (with OPAQUE documented in `proofs/README.md` unless OPAQUE report rows are registered first).

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ group password-based protocols and KDF (`SPAKE2+`, `OPAQUE`, `Argon2id`) into one quest over the `ristretto255 + hash-to-curve` and OPRF proofs (rejected: one quest per protocol; one combined umbrella quest).

- **SPAKE2+ (`rind/src/high/spake2plus.rs`)**:
  - Translate `high/spake2plus.rs` via Aeneas and prove `ProverSecrets`, `VerifierRecord`, transcript hashing (`TT`), `M`/`N` blinding point checks, key schedule (`Ka`/`Ke`/`KcA`/`KcB`), and mutual confirmation against RFC 9383 (P-256) and Matter PASE.
- **Argon2id and BLAKE2b (`rind/src/mid/blake2b.rs`, `rind/src/mid/argon2.rs`, `rind/src/high/argon2.rs`)**:
  - Translate BLAKE2b and Argon2id via Aeneas to Lean and prove `H_0`, `H'`, `G` / `BlaMka` (including models of the AVX-512F, AVX2, SSSE3, and NEON BlaMka intrinsics `low::x86_64::argon2*` and `low::aarch64::argon2` run), segment indexing (noting Argon2id's RFC-permitted data-dependent addressing after pass 0 slice 1 is declassified for CT checks), and final block extraction against RFC 9106.
- **OPAQUE (`rind/src/high/opaque.rs` and `high/opaque/`)**:
  - Translate `high/opaque/` via Aeneas and prove client and server registration, envelope creation/recovery, `3DH` AKE (`KE1`, `KE2`, `KE3`), fake-record handling for unregistered accounts, and session-key derivation against RFC 9807 over `/quest/m4/verified/protocols-vrf-oprf-frost.md`'s OPRF proof and the Argon2id/HKDF/HMAC/P-256/`ristretto255` proofs.
- Pin top-level theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document all three in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing SPAKE2+ and Argon2id `admin/bench-report` `OPERATIONS` rows (only adding OPAQUE `verified.toml` entries if OPAQUE benchmarks and `OPERATIONS` rows are registered first).

## Required

- [ristretto255 and hash-to-curve are proven](/quest/m4/verified/ristretto255-and-hash-to-curve.md) - proves `ristretto255` and hash-to-curve used by OPAQUE
- [ECVRF, OPRF/VOPRF, and FROST are proven](/quest/m4/verified/protocols-vrf-oprf-frost.md) - proves the OPRF building block OPAQUE composes over
