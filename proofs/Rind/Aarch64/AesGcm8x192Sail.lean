module
import all ArmPilot.Scope
public import Rind.Aarch64.AesGcm8x192Kernel
public import Rind.Aarch64.SailCall
@[expose] public section

/-! # The eight-way AES-192-GCM kernels on Arm's Sail model, from the loaded words through RET -/

open ArmPilot.Routine Rind.AArch64
namespace rind.aarch64.gcm8x192

/-- The kernels' inputs: the block count, nonce, first counter, round keys,
hash key and tag. -/
structure Input where
  n : Nat
  nonce : BitVec 96
  c : Nat
  k : Nat → BitVec 128
  H : BitVec 128
  tag : BitVec 128

-- Kernel checks of the whole emitted function, one per direction.
set_option maxHeartbeats 4000000

theorem fitsEnc : placed (kernelProg true) := by decide +kernel
theorem fitsDec : placed (kernelProg false) := by decide +kernel

theorem supported (enc : Bool) : supportedCode (kernelProg enc) := by cases enc <;> decide +kernel

theorem flat (enc : Bool) : callFree (kernelProg enc) := by cases enc <;> decide +kernel

/-- For any blocks, keys, counter and tag. The seven arguments and the stack
pointer are public. -/
theorem sail (enc : Bool) : SailContract (kernelProg enc) (taint.Agree [] start)
    (fun (x : Input) s => KernelPre s x.n x.nonce x.c x.k x.H x.tag)
    fun x s u => KernelPost enc s u x.n x.nonce x.c x.k x.H x.tag :=
  sailContract (by cases enc; exacts [fitsDec, fitsEnc]) (supported enc) (flat enc) (fun _ _ => kernel_ok enc)
    (fun _ _ _ post => post.abi.1 .x30 (by decide))
    (by cases enc; exacts [dec_constant_time, enc_constant_time])

end rind.aarch64.gcm8x192
