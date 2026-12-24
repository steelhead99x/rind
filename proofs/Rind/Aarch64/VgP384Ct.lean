module
import Rind.Program
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import Rind.Leakage
public import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Spec.Ecdsa.P384
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.TCB.AArch64.Target
import all Rind.VgAudit.Artifacts.EcP384.AArch64
import all Rind.VgAudit.Artifacts.EcdsaP384.AArch64
import all VgOwned.Artifacts.EcP384.AArch64
import all VgOwned.Artifacts.EcdsaP384.AArch64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
Every input of ECDSA verification is public.
These results cover the assembly alone.
-/

namespace rind.aarch64

open VG rind.leakage

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 521

@[expose] noncomputable def publicKeyP384Program :=
  specialize_program% whnf Impl.EcKey.AArch64.Fn.publicKeyP384

@[expose] noncomputable def publicKeyP384Consts :=
  specialize_program% whnf Impl.Ecdsa.AArch64.p384.combConsts

@[expose] noncomputable def verifyP384Program :=
  specialize_program% whnf Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP384

@[expose] noncomputable def verifyP384Consts :=
  specialize_program% whnf Impl.Ecdsa.Verify.AArch64.P384Joint.consts

theorem vg_ec_p384_public_key_ct :
    ConstantTime AArch64.isa (publicKeyContract 48
        (AArch64.abi.withConsts publicKeyP384Consts) 0).pre
      (publicKeyContract 48
        (AArch64.abi.withConsts publicKeyP384Consts) 0).pub
      publicKeyP384Program :=
  rind.vg.aarch64.vg_ec_p384_public_key.ct

theorem vg_ec_p384_public_key_ct.witness : hypotheses_of% vg_ec_p384_public_key_ct :=
  rind.vg.paired rind.vg.aarch64.vg_ec_p384_public_key.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_ecdsa_p384_verify_ct :
    ConstantTime AArch64.isa (verifyHashContract 48
        (AArch64.abi.withConsts verifyP384Consts) 80).pre
      (verifyHashContract 48
        (AArch64.abi.withConsts verifyP384Consts) 80).pub
      verifyP384Program :=
  rind.vg.aarch64.vg_ecdsa_p384_verify.ct

theorem vg_ecdsa_p384_verify_ct.witness : hypotheses_of% vg_ecdsa_p384_verify_ct :=
  rind.vg.paired rind.vg.aarch64.vg_ecdsa_p384_verify.artifact
    (fun _ => ⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
