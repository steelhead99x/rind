module
public import Rind.Aarch64.S2nBignum
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.aarch64

/-- `BIGNUM_INVSQRT_P25519_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_invsqrt_p25519_alt.ml#L1307 -/
@[step]
axiom bignum_invsqrt_p25519_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_invsqrt_p25519.bignum_invsqrt_p25519 z x ⦃ r =>
      r.1.bv.toInt = jacobiSym (wordsNat x.val) p25519 ∧
      wordsNat r.2.val < p25519 ∧ Even (wordsNat r.2.val) ∧
      (jacobiSym (wordsNat x.val) p25519 = 1 → wordsNat x.val * wordsNat r.2.val ^ 2 % p25519 = 1) ⦄

end rind.aarch64
