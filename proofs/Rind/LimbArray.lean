module
public import Rind.RsaLemmas
@[expose] public section

open Aeneas Aeneas.Std
namespace rind.spec

def digits64 : Nat → Nat → List U64
  | 0, _ => []
  | k + 1, n => ⟨BitVec.ofNat 64 n⟩ :: digits64 k (n / 2^64)

theorem digits64_length (k n : Nat) : (digits64 k n).length = k := by
  induction k generalizing n <;> simp_all [digits64]

private theorem digits64_value {k n : Nat} (hn : n < 2 ^ (64 * k)) :
    wordsNat (digits64 k n) = n := by
  induction k generalizing n with
  | zero => simp_all [digits64, rsa.wordsNat_nil]
  | succ k ih =>
    have h : n / 2^64 < 2 ^ (64*k) := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rwa [Nat.mul_succ, pow_add] at hn
    rw [digits64, rsa.wordsNat_cons, ih h]
    exact Nat.mod_add_div n (2^64)

/-- An integer in a fixed-width little-endian limb array. -/
def limbArray (k : Usize) (n : Nat) : Std.Array U64 k :=
  Std.Array.from (digits64 k.val n) (digits64_length k.val n)

theorem limbArray_first (n : Nat) :
    Std.Array.index_usize (limbArray 4#usize n) 0#usize = Result.ok (⟨BitVec.ofNat 64 n⟩ : U64) := by
  rfl

/-- The limbs represent exactly n whenever it fits. -/
theorem limbArray_value {k : Usize} {n : Nat} (hn : n < 2 ^ (64 * k.val)) :
    wordsNat (limbArray k n).val = n := by
  simpa [limbArray] using digits64_value hn

/-- Equality of the represented integer determines the entire array. -/
theorem eq_limbArray {k : Usize} (x : Std.Array U64 k) {n : Nat} (hx : wordsNat x.val = n) :
    x = limbArray k n := by
  have hn : n < 2 ^ (64 * k.val) := by simpa [hx] using rsa.wordsNat_lt' x.val
  exact Std.Array.ext _ _ (rsa.wordsNat_inj _ _ (by simp) (hx.trans (limbArray_value hn).symm))

/-- A limb-value postcondition determines both success and the returned array. -/
theorem result_limbArray {k : Usize} {m : Result (Std.Array U64 k)} {n : Nat}
    (h : m ⦃ r => wordsNat r.val = n ⦄) : m = Result.ok (limbArray k n) := by
  cases m with
  | ret r => exact congrArg Result.ok (eq_limbArray r ((WP.spec_ok r).mp h))
  | vis e k | div => exact absurd h (by simp)

end rind.spec
