module
import all ArmPilot.Scope
public import Rind.Aarch64.AesGcmShortAsm
public import Rind.Aarch64.SailCall
@[expose] public section

/-! # rind's one-pass AES-GCM on Arm's Sail model, from the loaded words through RET -/

open ArmPilot.Routine Rind.AArch64.AesGcmShort
namespace rind.aarch64.gcmShort

/-- The routine's inputs: the round keys, the hash key, and the two lengths. -/
structure Input where
  rk : List (BitVec 128)
  H : BitVec 128
  alen : Nat
  len : Nat

theorem fits128 (dec : Bool) : placed (prog dec 10) := by cases dec <;> decide +kernel
theorem fits192 (dec : Bool) : placed (prog dec 12) := by cases dec <;> decide +kernel
theorem fits256 (dec : Bool) : placed (prog dec 14) := by cases dec <;> decide +kernel

theorem fits (dec : Bool) {n : Nat} (hn : n = 10 ∨ n = 12 ∨ n = 14) : placed (prog dec n) := by
  rcases hn with rfl | rfl | rfl
  exacts [fits128 dec, fits192 dec, fits256 dec]

theorem supported (dec : Bool) {n : Nat} (hn : n = 10 ∨ n = 12 ∨ n = 14) : supportedCode (prog dec n) := by
  rcases hn with rfl | rfl | rfl <;> cases dec <;> decide +kernel

theorem flat (dec : Bool) {n : Nat} (hn : n = 10 ∨ n = 12 ∨ n = 14) : callFree (prog dec n) := by
  rcases hn with rfl | rfl | rfl <;> cases dec <;> decide +kernel

/-- Any first counter block, keys, AAD, and message. The pointers to the keys,
the table, the AAD, and the message, the two lengths, and the stack pointer are
public. -/
theorem sail (dec : Bool) {n : Nat} (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    SailContract (prog dec n) (taint.Agree [] ⟨0xfc, false⟩) (fun (x : Input) => Pre n x.rk x.H x.alen x.len)
      fun x => Post dec n x.rk x.H x.alen x.len :=
  sailContract (fits dec hn) (supported dec hn) (flat dec hn)
    (fun _ _ p => let ⟨t, tr, h⟩ := correct dec p; ⟨tr, t, h⟩)
    (fun _ _ _ post => post.frame.gpr .x30 (by decide)) (constant_time dec n hn)

end rind.aarch64.gcmShort
