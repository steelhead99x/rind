module
import all ArmPilot.Scope
public import Rind.Aarch64.GhashNeon
public import Rind.Aarch64.SailCall
@[expose] public section

/-! # NEON GHASH on Arm's Sail model, from the loaded words through RET -/

open ArmPilot.Routine Rind.AArch64.GhashNeon
namespace rind.aarch64.ghashNeon

/-- Key setup, for any key. The two pointers and the stack pointer are public. -/
theorem init_sail : SailContract init (taint.Agree [] ⟨3, false⟩) (fun _ : Unit => InitPre)
    fun _ => InitPost :=
  sailContract (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ s pre => ⟨_, init_correct s pre⟩) (fun _ _ _ post => post.2.gpr .x30 (by decide)) init_constant_time

/-- GHASH, for any key, hash and nonempty blocks. The three pointers, the byte
count, the stack pointer and the masks' address are public. -/
theorem ghash_sail : SailContract prog Public
    (fun (x : BitVec 128 × List (BitVec 128)) s => Pre s x.1 x.2) fun x s u => Post s u x.1 x.2 :=
  sailContract (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x s => gcm_ghash_neon_correct s x.1 x.2) (fun _ _ _ post => post.2.gpr .x30 (by decide)) constant_time

end rind.aarch64.ghashNeon
