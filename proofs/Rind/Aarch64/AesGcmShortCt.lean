module
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.AesGcmShort
@[expose] public section

/-! The branch and address traces of rind's one-pass AES-GCM depend only on
its pointers and lengths, x2 to x7. -/

open VG VG.AArch64 Rind.AArch64.AesGcmShort

namespace rind.aarch64.gcmShort

set_option maxRecDepth 16000

/-- The first counter block (x0 and x1), all memory contents, and every vector
register may differ. -/
theorem constant_time (dec : Bool) (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    ConstantTime Rind.AArch64.isa (fun _ => True) (rind.aarch64.taint.Agree [] ⟨0xfc, false⟩) (prog dec n) := by
  apply rind.aarch64.taint.constantTime_of_check (a' := ⟨0x3efc, false⟩)
  rcases hn with rfl | rfl | rfl <;> cases dec <;> decide +kernel

end rind.aarch64.gcmShort
