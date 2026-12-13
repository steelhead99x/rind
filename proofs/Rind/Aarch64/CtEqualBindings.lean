module
public import Rind.Aarch64.Funs
import Rind.Aarch64.Ed25519
import Rind.Aarch64.Generated.S2nBignum
@[expose] public section
open Aeneas Aeneas.Std rind.spec

namespace rind.aarch64

/-- The four words that the comparison reads encode the two blocks. -/
@[step]
theorem ct_compare_16_spec (a b : Std.Array U8 16#usize) :
    low.aarch64.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄ := by
  apply WP.spec_mono (ct_compare_16_spec_generated a b)
  intro r hr
  simp only [Nat.zero_mod] at hr
  rw [hr]
  constructor
  · intro ⟨hlo, hhi⟩
    have hlo' := leNat_inj _ _ (by simp) hlo
    have hhi' := leNat_inj _ _ (by simp) hhi
    calc a.val = a.val.take 8 ++ a.val.drop 8 := (List.take_append_drop _ _).symm
      _ = b.val.take 8 ++ b.val.drop 8 := by rw [hlo', hhi']
      _ = b.val := List.take_append_drop _ _
  · intro h
    simp [h]

/-- The accumulator fits in the low byte, and its input spans have equal length. -/
@[step]
theorem ct_compare_bytes_spec (a b : Slice U8) :
    low.aarch64.cpu.ct_compare_bytes a b ⦃ r =>
      (r.val = 0 ↔ a.val.take (min a.length b.length) = b.val.take (min a.length b.length)) ⦄ := by
  apply WP.spec_mono (ct_compare_bytes_spec_generated a b)
  intro r ⟨raw, hval, hbound, hcmp⟩
  have hab : (a.val.take (min a.length b.length)).length =
      (b.val.take (min a.length b.length)).length := by
    rw [List.length_take, List.length_take]
    exact (Nat.min_eq_left (Nat.min_le_left _ _)).trans (Nat.min_eq_left (Nat.min_le_right _ _)).symm
  simp only [Nat.zero_mod] at hcmp
  rw [hval, Nat.mod_eq_of_lt hbound, hcmp]
  exact ⟨leNat_inj _ _ hab, congrArg leNat⟩

end rind.aarch64
