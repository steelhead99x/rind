module
public import Rind.Aarch64.S2nBignum
import Rind.Aarch64.Generated.S2nBignum
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.aarch64

/-- `BIGNUM_INVSQRT_P25519_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_invsqrt_p25519_alt.ml#L1307 -/
@[step]
theorem bignum_invsqrt_p25519_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_invsqrt_p25519.bignum_invsqrt_p25519 z x ⦃ r =>
      r.1.bv.toInt = jacobiSym (wordsNat x.val) p25519 ∧
      wordsNat r.2.val < p25519 ∧ Even (wordsNat r.2.val) ∧
      (jacobiSym (wordsNat x.val) p25519 = 1 → wordsNat x.val * wordsNat r.2.val ^ 2 % p25519 = 1) ⦄ :=
  WP.spec_mono (bignum_invsqrt_p25519_spec_generated z x) fun _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, fun hj => Eq.trans (h4 hj) (Nat.mod_eq_of_lt (show 1 < p25519 by decide))⟩

end rind.aarch64
