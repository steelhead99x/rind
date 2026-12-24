module
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import Rind.VgLeakage
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.Consts
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
import all Rind.VgAudit.Artifacts.MlKem.AArch64
import all Init.Data.Repr
public section

/-!
VG's emitted encapsulations, including cleanup. Besides the stack pointer,
DIT, argument pointers and addresses of constant tables and the Keccak
callees, both contracts expose only ρ, the final 32 bytes of the public
encapsulation key. The cached hash must equal H(ek). Neither contract
exposes the message. Rind.VgAudit binds these programs to vg-print.
-/

namespace rind.aarch64

open VG rind.leakage VG.Impl.Sha3.AArch64

/-- The public tables and single-, two- and three-state Keccak functions used by encapsulation. -/
@[expose] def encapsAbi (c : Callee) : Abi AArch64.isa :=
  (AArch64.abi.withConsts VG.Proof.MlKem.AArch64.Optimized.constants).withFns
    (c.name :: VG.Impl.MlKem.AArch64.Fn.perms true)

theorem vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct :
    ConstantTime AArch64.isa (encapsContract (encapsAbi VG.Impl.Sha3.AArch64.Sha3.Vector.callee) 192).pre
      (encapsContract (encapsAbi VG.Impl.Sha3.AArch64.Sha3.Vector.callee) 192).pub
      (VG.Impl.MlKem.AArch64.Fn.encaps "_x2_sha3_keccak_sha3" true VG.Impl.Sha3.AArch64.Sha3.Vector.callee) :=
  rind.vg.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3.ct

theorem vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct.witness :
    hypotheses_of% vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct :=
  rind.vg.paired rind.vg.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3.artifact
    (fun _ => ⟨⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct :
    ConstantTime AArch64.isa (encapsHContract (encapsAbi VG.Impl.Sha3.AArch64.Sha3.Vector.callee) 192).pre
      (encapsHContract (encapsAbi VG.Impl.Sha3.AArch64.Sha3.Vector.callee) 192).pub
      (VG.Impl.MlKem.AArch64.Fn.encapsH "_x2_sha3_keccak_sha3" true VG.Impl.Sha3.AArch64.Sha3.Vector.callee) := by
  rw [encapsH_eq]
  exact rind.vg.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.ct

theorem vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct.witness :
    hypotheses_of% vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct := by
  rw [encapsH_eq]
  exact rind.vg.paired rind.vg.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.artifact
    (fun _ => ⟨⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_check_ek_ct :
    ConstantTime AArch64.isa (checkEkContract AArch64.abi).pre
      (checkEkContract AArch64.abi).pub
      Impl.MlKem.AArch64.Fn.checkEk :=
  rind.vg.aarch64.vg_mlkem768_check_ek.ct

theorem vg_mlkem768_check_ek_ct.witness : hypotheses_of% vg_mlkem768_check_ek_ct :=
  rind.vg.paired rind.vg.aarch64.vg_mlkem768_check_ek.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
