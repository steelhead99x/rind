module
public import Rind.Aarch64.Funs
public import Rind.Slice
import Rind.Ed25519
import Rind.Aarch64.Generated.CompareFixed
import Rind.Aarch64.Generated.CompareBytes
@[expose] public section
open Aeneas Aeneas.Std rind.spec

namespace rind.aarch64

/-- The four words that the comparison reads encode the two blocks. -/
@[step]
theorem ct_compare_16_spec (a b : Std.Array U8 16#usize) :
    low.aarch64.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄ := by
  apply WP.spec_mono (ct_compare_16_spec_generated a b)
  intro r hr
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

/-- Bit-vector equality of the two prefixes is equality of the Rust bytes. -/
@[step]
theorem ct_compare_bytes_spec (a b : Slice U8) :
    low.aarch64.cpu.ct_compare_bytes a b ⦃ r =>
      (r.val = 0 ↔ a.val.take (min a.length b.length) = b.val.take (min a.length b.length)) ⦄ := by
  apply WP.spec_mono (ct_compare_bytes_spec_generated a b)
  intro r hr
  rw [hr]
  exact (show Function.Injective (List.map (fun x : U8 => x.bv)) from
    List.map_injective_iff.mpr fun x y h => (UScalar.eq_equiv_bv_eq x y).mpr h).eq_iff

end rind.aarch64
