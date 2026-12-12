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
accesses depend only on the public addresses and lengths.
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

theorem ct_equal_diff (d : Usize) (p : Prop) [Decidable p] (hd : d.val = 0 ↔ p) :
    decide (d = 0#usize) = decide p := by
  rw [decide_eq_decide, ← hd]
  constructor
  · intro h; rw [h]; rfl
  · intro h; scalar_tac

/-- `ct_equal` returns whether its slices are equal, for a length that fits
the AArch32 argument register, as `ct_compare_bytes_spec` needs. -/
theorem ct_equal_spec (h : low.entry.Entry.assert_held = ok ()) (x y : Slice U8)
    (hn : x.length < 2 ^ 32) :
    low.generic.ct_equal.ct_equal x y ⦃ b => b = decide (x.val = y.val) ⦄ := by
  unfold low.generic.ct_equal.ct_equal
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
    simp only [hne, ite_true, WP.spec_ok]
    symm; rw [decide_eq_false_iff_not]
    intro he; apply hl; simp [Slice.length, he]

end rind.armv7
