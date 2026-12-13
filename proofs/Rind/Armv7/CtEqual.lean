module
public import Rind.Armv7.Generated.HolLight
import Mathlib.Data.Nat.Digits.Lemmas
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# The constant-time compares on armv7

The assembly returns zero exactly when two equal-length strings have the
same little-endian value. The byte comparison uses the shorter slice's
length. HOL Light separately proves that the instruction path and memory
accesses depend only on the public addresses and lengths. From `bv_flag`
on, the proofs are x86_64's, with the 32-bit length bound threaded through.
-/

namespace rind.armv7

private theorem leNat_eq {a b : List U8} (hl : a.length = b.length) :
    leNat a = leNat b ↔ a = b := by
  constructor
  · intro h
    have digits_lt (xs : List U8) : ∀ d ∈ xs.map (·.val), d < 256 := by
      intro d hd
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hd
      scalar_tac
    have hm := Nat.ofDigits_inj_of_len_eq (b := 256) (by decide)
      (by simpa using hl) (digits_lt a) (digits_lt b) h
    exact List.map_injective_iff.mpr (fun _ _ hxy => UScalar.eq_of_val_eq hxy) hm
  · exact congrArg leNat

/-- The fixed-size comparison returns zero precisely when the blocks agree. -/
@[step]
theorem ct_compare_16_spec (a b : Std.Array U8 16#usize) :
    low.arm.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄ := by
  apply WP.spec_mono (ct_compare_16_spec_generated a b)
  intro r hr
  rwa [leNat_eq (by simp)] at hr

/-- The prefix comparison returns zero precisely when the slices agree up to
the shorter one's length. That length must fit the AArch32 argument register:
every armv7 slice's does, but Lean's `usize` is 64 bits wide, so callers
discharge the bound. -/
@[step]
theorem ct_compare_bytes_spec (a b : Slice U8) (hn : min a.length b.length < 2 ^ 32) :
    low.arm.cpu.ct_compare_bytes a b ⦃ r =>
      (r.val = 0 ↔ a.val.take (min a.length b.length) = b.val.take (min a.length b.length)) ⦄ := by
  apply WP.spec_mono (ct_compare_bytes_spec_generated a b hn)
  intro r hr
  rwa [leNat_eq (a := a.val.take (min a.length b.length)) (b := b.val.take (min a.length b.length))
    (by simp only [List.length_take, Slice.length]; omega)] at hr

/-- The flag `low::ct::is_zero` folds a word to: its top bit, after an OR
with its negation, is set exactly when the word is nonzero. -/
theorem bv_flag {w : Nat} (hw : w = 32 ∨ w = 64) (x : BitVec w) :
    ((x ||| -x) >>> (w - 1) ^^^ 1#w) &&& 1#w = 1#w ↔ x = 0#w := by
  have hmsb : ((x ||| -x) >>> (w - 1)).getLsbD 0 = (x ||| -x).msb := by
    rw [BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last]; simp
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_xor, hmsb, BitVec.msb_or, BitVec.msb_neg]
  by_cases h0 : x = 0#w
  · subst h0; rcases hw with rfl | rfl <;> decide
  · by_cases hm : x = BitVec.intMin w
    · subst hm; rcases hw with rfl | rfl <;> simp [h0, BitVec.msb_intMin]
    · have h0' : (x != 0#w) = true := bne_iff_ne.mpr h0
      have hm' : (x != BitVec.intMin w) = true := bne_iff_ne.mpr hm
      simp only [h0', hm', Bool.true_and, Bool.true_xor, Bool.or_not_self, iff_false_intro h0]
      rcases hw with rfl | rfl <;> decide

/-- `low::ct::is_zero`'s result, 1 for zero and 0 otherwise. -/
theorem is_zero_bv (x : BitVec 64) :
    ((x ||| -x) >>> 63) ^^^ 1#64 = if x = 0#64 then 1#64 else 0#64 := by
  have hlt : ((x ||| -x) >>> 63).toNat < 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (x ||| -x).isLt; omega
  have hf := bv_flag (w := 64) (Or.inr rfl) x
  have hs : (x ||| -x) >>> 63 = 0#64 ∨ (x ||| -x) >>> 63 = 1#64 := by
    rcases (by omega : ((x ||| -x) >>> 63).toNat = 0 ∨ ((x ||| -x) >>> 63).toNat = 1) with h | h
    · left; exact BitVec.eq_of_toNat_eq (by simp [h])
    · right; exact BitVec.eq_of_toNat_eq (by simp [h])
  rcases hs with h | h <;> rw [h] at hf ⊢ <;> split <;> simp_all

/-- `low::ct::is_zero` returns 1 for zero and 0 otherwise, through barriers
that are the values they pass on. -/
@[step]
theorem is_zero_spec (x : U64) :
    low.ct.is_zero x ⦃ r => r.val = if x.val = 0 then 1 else 0 ⦄ := by
  simp only [low.ct.is_zero, core.num.U64.wrapping_neg, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque,
    low.ct.opaque_u64, lift, bind_ok]
  step as ⟨i3, _, hi3⟩
  have h : (i3 ^^^ 1#u64).bv = if x.bv = 0#64 then 1#64 else 0#64 := by
    simp only [UScalar.bv_xor, hi3]
    simpa using is_zero_bv x.bv
  have hx : x.val = 0 ↔ x.bv = 0#64 := by
    rw [UScalar.val, BitVec.toNat_eq, BitVec.toNat_zero]
  rw [UScalar.val, h]
  by_cases h0 : x.bv = 0#64 <;> simp [h0, hx]

/-- `ct_equal_word`'s fold of its difference word `d` returns 1 exactly when
`d` is zero. -/
theorem ct_equal_diff (d : Usize) (p : Prop) [Decidable p] (hd : d.val = 0 ↔ p) :
    (do
      let i2 ← lift (UScalar.cast .U64 d)
      low.ct.is_zero i2 : Result U64) ⦃ r => r.val = if p then 1 else 0 ⦄ := by
  simp only [lift, bind_ok]
  step as ⟨r, hr⟩
  have hc : (UScalar.cast .U64 d).val = d.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq _ d (by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])
  rw [hr, hc]
  by_cases hp : p <;> simp [hp, hd]

/-- `ct_equal_word` returns 1 if its slices are equal, else 0, for a length
that fits the AArch32 argument register, as `ct_compare_bytes_spec` needs. -/
theorem ct_equal_word_spec (h : low.entry.Entry.assert_held = ok ()) (x y : Slice U8)
    (hn : x.length < 2 ^ 32) :
    low.generic.ct_equal.ct_equal_word x y ⦃ r => r.val = if x.val = y.val then 1 else 0 ⦄ := by
  unfold low.generic.ct_equal.ct_equal_word
  rw [h, bind_ok]
  have hx : (Slice.len x).val = x.length := Slice.len_val x
  have hy : (Slice.len y).val = y.length := Slice.len_val y
  by_cases hl : x.length = y.length
  · have hne : (Slice.len x != Slice.len y) = false := by
      simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [hx, hy, hl])
    simp only [hne, Bool.false_eq_true, ite_false]
    have hbytes : ∀ r : U8, (r.val = 0 ↔ x.val.take (min x.length y.length) =
        y.val.take (min x.length y.length)) → (r.val = 0 ↔ x.val = y.val) := by
      intro r hr
      rw [hr, ← hl, Nat.min_self, List.take_of_length_le (by simp [Slice.length]),
        List.take_of_length_le (by simp [Slice.length, hl])]
    have hmin : min x.length y.length < 2 ^ 32 := by rw [← hl, Nat.min_self]; exact hn
    step as ⟨r⟩
    step as ⟨r1⟩
    split
    · rename_i a1 ha1
      split
      · rename_i b1 hb1
        step as ⟨d, hd⟩
        obtain ⟨ha, -⟩ := ha1
        obtain ⟨hb, -⟩ := hb1
        apply ct_equal_diff
        rw [hd, ha, hb]
      · step with ct_compare_bytes_spec x y hmin as ⟨c, hc⟩
        apply ct_equal_diff
        rw [← hbytes c hc]
        rw [core.convert.num.FromUsizeU8.from_val_eq]
    · step with ct_compare_bytes_spec x y hmin as ⟨c, hc⟩
      apply ct_equal_diff
      rw [← hbytes c hc]
      rw [core.convert.num.FromUsizeU8.from_val_eq]
  · have hne : (Slice.len x != Slice.len y) = true := by
      simp only [bne_iff_ne, ne_eq]; intro he; apply hl; rw [← hx, ← hy, he]
    simp only [hne, ite_true, bind_ok]
    apply ct_equal_diff
    constructor
    · intro h1; simp at h1
    · intro he; exact absurd (by simp [Slice.length, he]) hl

/-- `ct_equal` returns whether its slices are equal, for a length that fits
the AArch32 argument register, as `ct_compare_bytes_spec` needs. -/
theorem ct_equal_spec (h : low.entry.Entry.assert_held = ok ()) (x y : Slice U8)
    (hn : x.length < 2 ^ 32) :
    low.generic.ct_equal.ct_equal x y ⦃ b => b = decide (x.val = y.val) ⦄ := by
  unfold low.generic.ct_equal.ct_equal
  step with ct_equal_word_spec h x y hn as ⟨w, hw⟩
  simp only [low.ct.into_public, bind_ok, WP.spec_ok]
  by_cases he : x.val = y.val
  · simp only [he, ite_true] at hw; simp only [he, decide_true, decide_eq_true_eq]; scalar_tac
  · simp only [he, ite_false] at hw; simp only [he, decide_false, decide_eq_false_iff_not]; scalar_tac

end rind.armv7
