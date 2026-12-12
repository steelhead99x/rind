module
public import Rind.X86_64.S2nBignum
import Rind.X86_64.Generated.S2nBignum
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.x86_64

/-- `BIGNUM_INVSQRT_P25519_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_invsqrt_p25519.ml#L1727 -/
@[step]
theorem bignum_invsqrt_p25519_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_invsqrt_p25519.bignum_invsqrt_p25519 z x ⦃ r =>
      r.1.bv.toInt = jacobiSym (wordsNat x.val) p25519 ∧
      wordsNat r.2.val < p25519 ∧ Even (wordsNat r.2.val) ∧
      (jacobiSym (wordsNat x.val) p25519 = 1 → wordsNat x.val * wordsNat r.2.val ^ 2 % p25519 = 1) ⦄ :=
  WP.spec_mono (bignum_invsqrt_p25519_spec_generated z x) fun _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, fun hj => Eq.trans (h4 hj) (Nat.mod_eq_of_lt (show 1 < p25519 by decide))⟩

/-- `BIGNUM_INVSQRT_P25519_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_invsqrt_p25519_alt.ml#L1671 -/
@[step]
theorem bignum_invsqrt_p25519_alt_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_invsqrt_p25519_alt.bignum_invsqrt_p25519_alt z x ⦃ r =>
      r.1.bv.toInt = jacobiSym (wordsNat x.val) p25519 ∧
      wordsNat r.2.val < p25519 ∧ Even (wordsNat r.2.val) ∧
      (jacobiSym (wordsNat x.val) p25519 = 1 → wordsNat x.val * wordsNat r.2.val ^ 2 % p25519 = 1) ⦄ :=
  WP.spec_mono (bignum_invsqrt_p25519_alt_spec_generated z x) fun _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, fun hj => Eq.trans (h4 hj) (Nat.mod_eq_of_lt (show 1 < p25519 by decide))⟩

@[step]
theorem bignum_invsqrt_p25519_mux_spec (h : Runs) (z x : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.bignum_invsqrt_p25519 z x ⦃ r =>
      r.1.bv.toInt = jacobiSym (wordsNat x.val) p25519 ∧
      wordsNat r.2.val < p25519 ∧ Even (wordsNat r.2.val) ∧
      (jacobiSym (wordsNat x.val) p25519 = 1 → wordsNat x.val * wordsNat r.2.val ^ 2 % p25519 = 1) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_invsqrt_p25519
  rw [ht]
  cases t <;> step*

end rind.x86_64
