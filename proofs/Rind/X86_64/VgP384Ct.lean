module
import Rind.Program
public import Rind.Leakage
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Spec.Ecdsa.P384
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.EcP384.X86_64
import all Rind.VgAudit.Artifacts.EcdsaP384.X86_64
import all VgOwned.Artifacts.EcP384.X86_64
import all VgOwned.Artifacts.EcdsaP384.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
Every input of ECDSA verification is public.
These results cover the assembly alone.
-/

namespace rind.x86_64

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

open VG rind.leakage

@[expose] noncomputable def p384CombConsts :=
  specialize_program% whnf Impl.Ecdsa.X86_64.p384.combConsts

@[expose] noncomputable def publicKeyP384Program :=
  specialize_program% whnf Impl.EcKey.X86_64.Fn.publicKeyP384

theorem vg_ec_p384_public_key_ct :
    ConstantTime X86_64.isa (publicKeyContract 48
        (X86_64.abi.withConsts p384CombConsts) 16).pre
      (publicKeyContract 48
        (X86_64.abi.withConsts p384CombConsts) 16).pub
      publicKeyP384Program :=
  rind.vg.x86_64.vg_ec_p384_public_key.ct

theorem vg_ec_p384_public_key_ct.witness : hypotheses_of% vg_ec_p384_public_key_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ec_p384_public_key.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def p384vCombConsts :=
  specialize_program% whnf Impl.P384.X86_64.p384v.combConsts

@[expose] noncomputable def publicKeyP384Avx2Program :=
  specialize_program% whnf Impl.EcKey.X86_64.Fn.publicKeyP384Avx2

theorem vg_ec_p384_public_key_avx2_ct :
    ConstantTime X86_64.isa (publicKeyContract 48
        (X86_64.abi.withConsts p384CombConsts) 16).pre
      (publicKeyContract 48
        (X86_64.abi.withConsts p384CombConsts) 16).pub
      publicKeyP384Avx2Program :=
  rind.vg.x86_64.vg_ec_p384_public_key_avx2.ct

theorem vg_ec_p384_public_key_avx2_ct.witness : hypotheses_of% vg_ec_p384_public_key_avx2_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ec_p384_public_key_avx2.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def jointVerifyP384Avx2Program :=
  specialize_program% whnf (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx 48 false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Avx2 120)

theorem vg_ecdsa_p384_verify_avx2_ct :
    ConstantTime X86_64.isa (verifyHashContract 48
        (X86_64.abi.withConsts p384vCombConsts) 120).pre
      (verifyHashContract 48
        (X86_64.abi.withConsts p384vCombConsts) 120).pub
      jointVerifyP384Avx2Program :=
  rind.vg.x86_64.vg_ecdsa_p384_verify_avx2.ct

theorem vg_ecdsa_p384_verify_avx2_ct.witness : hypotheses_of% vg_ecdsa_p384_verify_avx2_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ecdsa_p384_verify_avx2.artifact
    (fun _ => ⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
