# [L] ECVRF, OPRF/VOPRF, and FROST are proven

## Goal

ECVRF (RFC 9381), OPRF and VOPRF (RFC 9497), and FROST (RFC 9591) are formally proven in Lean via Aeneas on x86_64 and aarch64 over rind's proven `ristretto255`, `hash-to-curve`, elliptic-curve, and MSM routines, earning `benchmarks/verified.toml`'s strict `✓` on their reported rows (with FROST documented in `proofs/README.md` unless FROST report rows are registered first).

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ group ECVRF, OPRF/VOPRF, and FROST in one quest over the shared ristretto255 and hash-to-curve proofs (rejected: one quest per protocol; one combined umbrella quest).

- **ECVRF (`rind/src/high/vrf.rs`)**:
  - Translate `high/vrf.rs` via Aeneas and prove `prove`, `verify`, `proof_to_hash`, try-and-increment `encode_to_curve` (conditioned on finding a valid point, matching ECDSA's nonce-loop rule), challenge generation, and proof decoding against RFC 9381 for both `ECVRF-EDWARDS25519-SHA512-TAI` and `ECVRF-P256-SHA256-TAI`.
- **OPRF / VOPRF (`rind/src/high/oprf.rs` and `high/oprf/`)**:
  - Translate `high/oprf/` via Aeneas and prove `DeriveKeyPair`, `Blind`, `Evaluate`, `Finalize`, and VOPRF single/batch DLEQ `GenerateProof` and `VerifyProof` against RFC 9497 across all four suites (`ristretto255`, P-256, P-384, P-521).
- **FROST (`rind/src/high/frost.rs` and `high/frost/`)**:
  - Translate `high/frost/` via Aeneas and prove trusted dealer splitting, VSS share verification, binding factor computation, group commitment, round-2 signature share generation, share verification, aggregation, and group signature verification against RFC 9591 for `ED25519-SHA512`, `RISTRETTO255-SHA512`, and `P256-SHA256`.
- Compose public verification with the variable-time sums ([kixel-ai/rind#1440](https://github.com/kixel-ai/rind/pull/1440)). The NIST curves' `public_sum_pass_spec` theorems cover the affine result or infinity from one pass. Model the loop that builds and combines those passes, `mid::sum_passes`, by hand in Lean, quoted against the Rust, since Aeneas's `Iterator` lacks the adapters it keeps, and compose Edwards25519 and ristretto255's size dispatch with the paired and shared-doubling proofs in `Ed25519Msm`.
- Pin top-level theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document all three protocols in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing ECVRF and OPRF/VOPRF `admin/bench-report` `OPERATIONS` rows (only adding FROST `verified.toml` entries if FROST benchmarks and `OPERATIONS` rows are registered first).

## Related

- [P-521 is proven](/quest/m4/verified/p521.md) - extends OPRF/VOPRF `✓` to `P521-SHA512`
