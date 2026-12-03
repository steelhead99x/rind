# [M] Variable-time multi-scalar multiplication for VOPRF, ECVRF, and FROST

## Goal

Public multi-scalar verification in `public_mul_sum` (`mid/p256.rs:399-412`, `mid/p384.rs`, `mid/p521.rs`, used by VOPRF batch DLEQ and FROST multi-term checks) and the Edwards/ristretto255 verification paths (`high/vrf.rs`, `high/oprf/voprf.rs`) runs measurably faster by replacing serial constant-time `Point::mul` calls and per-term field inversions with shared-doubling variable-time multi-scalar multiplication (reusing rind's existing variable-time `public_twin_multiply` and proven `low::edwards25519_msm` where applicable), proven in Lean via Aeneas over s2n-bignum's point routines.

## Plan

- Audit which public multi-scalar paths already run variable-time multi-scalar code vs serial constant-time multiplication:
  - NIST `public_mul_base_add` (`rind/src/mid/p256.rs:386-390`) already calls variable-time `public_twin_multiply` (used by P-256 ECVRF at `high/vrf.rs:425` and FROST at `high/frost.rs:489-495`), and `low::edwards25519_msm` (`proofs/Rind/X86_64/Ed25519Msm.lean`) already provides proven variable-time Edwards MSM. Do not duplicate those.
  - Replace the serial constant-time loops that remain: `public_mul_sum` in `mid/p256.rs:399-412`, `mid/p384.rs`, and `mid/p521.rs` (which currently run constant-time `Point::mul` plus a field inversion per term), and Edwards25519/ristretto255 public verification in `high/vrf.rs` (including the 128-bit public challenge `c`) and `high/oprf/voprf.rs`.
- Reuse `public_twin_multiply` strictly for generator-plus-point sums (`u1 * G + u2 * Q`, since `rind/src/mid/p256.rs:849` uses the precomputed generator table for its first term) and `low::edwards25519_msm` for Edwards/ristretto255. Handle two arbitrary non-generator bases (such as P-256 ECVRF's `s * H - c * Gamma` via `public_mul_sum` at `rind/src/high/vrf.rs:427`) and larger `k`-term `public_mul_sum` batches in the general variable-time Straus/Pippenger path over the existing proven s2n-bignum point addition and doubling routines with a single final inversion, gated strictly to public inputs (`low::ct::public_slice` / public verification paths only; never called on secret scalars).
- Prove any new MSM routines in Lean via Aeneas over s2n-bignum's point-operation axioms, mirroring `proofs/Rind/X86_64/Ed25519Msm.lean`, so `/quest/m4/verified/protocols-vrf-oprf-frost.md` composes directly on top.
- Benchmark ECVRF verify (Edwards25519 and P-256), VOPRF verify (single and batch across all suites), and FROST multi-term verification on x86_64 and aarch64, and check with `ctgrind` that no secret input ever enters the variable-time MSM paths.

## Related

- [ECVRF, OPRF/VOPRF, and FROST are proven](/quest/m4/verified/protocols-vrf-oprf-frost.md) - composes the MSM proofs into end-to-end protocol proofs
