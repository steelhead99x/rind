# [L] Ed25519 verification's AVX2 backend is proven

## Goal

Rind's port of curve25519-dalek's AVX2 backend is proven to compute the half-size check's four-point multiplication `[b]B + [s0]P0 + [s1]P1`. `ed25519-verify` earns the ✓ where `HaveAvx2::check_ed25519_verify` selects that backend: x86_64 CPUs with AVX2 without ADX, AMD family 19h without AVX-512, and Intel Coffee Lake U0.

## Plan

- Runs: `low/x86_64/edwards25519_msm_avx2.rs`, about 1,850 lines of AVX2 intrinsics: dalek's field arithmetic over four lanes of 25.5-bit limbs, its extended-coordinate point formulas, tables of two runtime points' odd multiples, and 10 KiB static tables of `B`'s and `[2^128]B`'s odd multiples, looped over `low::generic::edwards25519_msm`'s non-adjacent forms. It is variable-time over public inputs only. Since [kixel-ai/rind#768](https://github.com/kixel-ai/rind/pull/768) it replaces the two-point `edwards25519_scalarmuldouble_avx2.rs`, measuring 0.77 to 0.83 of aws-lc-rs's time against that routine's 0.86 to 0.88 with ADX denied on an Arrow Lake core, and that routine itself measured 1.08x curve25519-dalek's time against 1.30x for s2n-bignum's proven `edwards25519_scalarmuldouble_alt`, so switching back fails the speed rule.
- Route: Aeneas to Lean, the AVX2 intrinsics modelled as `Rind/X86_64/Simd.lean` models AES-GCM's, against `Rind/Ed25519.lean`'s spec, with a table proof like `Rind/Aarch64/P256Table.lean`. Reuse any published Lean proof of curve25519-dalek's field and point layers where its lemmas fit.
- The draft [kixel-ai/rind#646](https://github.com/kixel-ai/rind/pull/646) proved the two-point routine's group law, table, and NAF. Its field, point, and base table lemmas carry over; the loop now runs four tables, a second static table, and `low::generic::edwards25519_msm::non_adjacent_forms`, rind's own, in place of dalek's, whose digit bounds and values `Rind/X86_64/Ed25519Msm.lean`'s `non_adjacent_forms_spec` already proves. [kixel-ai/rind#646](https://github.com/kixel-ai/rind/pull/646) is retargeted at this four-point routine (maintainer, [2026-11-15](https://github.com/kixel-ai/rind/pull/768#issuecomment-6889289395): retarget it ✅, rejected: close it).
