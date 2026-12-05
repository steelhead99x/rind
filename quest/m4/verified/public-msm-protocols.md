# [M] Prove and measure the variable-time public multi-scalar sums

## Goal

The variable-time multi-scalar sums that VOPRF, ECVRF, and FROST verification run are proven in Lean via Aeneas over s2n-bignum's point-operation axioms and measured on x86_64 and aarch64 report hosts, so `/quest/m4/verified/protocols-vrf-oprf-frost.md` composes on top of them.

## Plan

- The code landed: `Point::public_mul_sum` in `rind/src/mid/{p256,p384,p521}.rs` runs `public_straus` over blocks of up to `STRAUS_TERMS` (32) terms (width-5 NAFs over each term's `public_odd_multiples`, one chain of doublings a block, `public_add_affine` for every addition, one table inversion per term), adding the blocks' results, and `edwards25519::Point::public_mul_sum` (`ristretto255::Element::public_mul_sum` over it) pairs terms into calls of the proven `low::edwards25519_msm`, converting each projective result to extended coordinates. armv7 and portable call curve25519-dalek's stack-only `vartime_double_scalar_mul_basepoint` once per term (out of the proofs' scope, as dalek is).
- Prove `public_straus` and the new `public_mul_sum` loops against the curve's group law, mirroring `proofs/Rind/X86_64/P256Ecdsa.lean`'s `public_twin_multiply` proof (which `public_straus` generalizes from two terms to `k`), and the Edwards pairing and projective-to-extended conversion over `proofs/Rind/X86_64/Ed25519Msm.lean`. Point `admin/prove`'s `--start-from` roots at them (the `Point` paths are not reached from today's ECDSA and agreement roots).
- Re-measure ECVRF verify (Edwards25519 and P-256), VOPRF finalize and blind-evaluate (single and batch, every suite), and FROST package and share verification on the report hosts, x86_64 and aarch64, with swole.
- Optional, if measurement shows it pays: normalize every term's odd multiples with one shared inversion instead of one per term (a slice form of `public_batch_as_affine`, which Lean models at eight points, so add it beside rather than change it).

## Related

- [ECVRF, OPRF/VOPRF, and FROST are proven](/quest/m4/verified/protocols-vrf-oprf-frost.md) - composes the MSM proofs into end-to-end protocol proofs
