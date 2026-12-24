module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
import all ArmPilot.Scope
public import Rind.Aarch64.Argon2Correct
public import Rind.Aarch64.Argon2Ct
public import Rind.Aarch64.SailCall
@[expose] public section

/-!
# The Argon2 compressors on Arm's Sail model

Both programs are call-free, use only forms ArmPilot refines and follow
the generic layout, so their loaded words alone lift the model's result,
frame and leakage to the machine's own runs through RET.
-/

open VG VG.AArch64 Rind.AArch64.Argon2 ArmPilot ArmPilot.Routine rind.aarch64.asm
open rind.argon2.low.generic.argon2
namespace rind.aarch64.argon2

theorem fits (sha : Bool) : placed (prog sha) := by cases sha <;> decide +kernel
theorem supported (sha : Bool) : supportedCode (prog sha) := by cases sha <;> decide +kernel
theorem flat (sha : Bool) : callFree (prog sha) := by cases sha <;> decide +kernel

/-- The frame and the compressed block a call leaves. -/
def Post (sha : Bool) (x y : Argon2Block) (out : Option Argon2Block) (s t : S) : Prop :=
  (invocation sha x y out).frame s t ∧ bytes t.vg.mem (s.vg.gpr .x0) (result x y out)

/-- Every loaded machine related to an entry runs to its entry link with the
compressed block and frame. Entries with equal pointers, output mode and
stack pointer fetch the same PCs and data addresses, whatever their blocks. -/
theorem sail (sha : Bool) : SailContract (prog sha) (taint.Agree [] ⟨0xf, false⟩)
    (fun (b : Argon2Block × Argon2Block × Option Argon2Block) s => Layout sha b.1 b.2.1 b.2.2 s)
    fun b s t => Post sha b.1 b.2.1 b.2.2 s t :=
  sailContract (fits sha) (supported sha) (flat sha) (fun _ _ => correct)
    (fun _ _ _ post => post.1.1.1 .x30 (by decide)) (constant_time sha)

end rind.aarch64.argon2
