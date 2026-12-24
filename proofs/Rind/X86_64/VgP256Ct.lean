module
public import Rind.Leakage
import Rind.Program
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import VerifiedGarbage.Spec.Ecdh.P256
public import VerifiedGarbage.Spec.EcKey.P256
public import VerifiedGarbage.Spec.Ecdsa.P256
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.EcdhP256.X86_64
import all Rind.VgAudit.Artifacts.EcP256.X86_64
import all Rind.VgAudit.Artifacts.EcdsaP256.X86_64
import all VgOwned.Artifacts.EcP256.X86_64
import all VgOwned.Artifacts.EcdsaP256.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The ECDH peer key and every input of ECDSA verification are public. BINSEC
checks the Rust wrappers with the IFMA routines stubbed.
These results cover the assembly alone.
-/

namespace rind.x86_64
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open VG rind.leakage

@[expose] noncomputable def ecdhP256IfmaProgram :=
  specialize_program% whnf Cosim.ProgsX86_64.ecdhP256Ifma

theorem vg_ecdh_p256_ifma_ct :
    ConstantTime X86_64.isa (exchangeContract X86_64.abi 16).pre
      (exchangeContract X86_64.abi 16).pub ecdhP256IfmaProgram :=
  rind.vg.x86_64.vg_ecdh_p256_ifma.ct

theorem vg_ecdh_p256_ifma_ct.witness : hypotheses_of% vg_ecdh_p256_ifma_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ecdh_p256_ifma.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def exchangeP256AdxProgram :=
  specialize_program% whnf Impl.Ecdh.X86_64.Fn.exchangeP256Adx

theorem vg_ecdh_p256_adx_ct :
    ConstantTime X86_64.isa (exchangeContract X86_64.abi 8).pre
      (exchangeContract X86_64.abi 8).pub
      exchangeP256AdxProgram :=
  rind.vg.x86_64.vg_ecdh_p256_adx.ct

theorem vg_ecdh_p256_adx_ct.witness : hypotheses_of% vg_ecdh_p256_adx_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ecdh_p256_adx.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def p256CombConsts :=
  specialize_program% whnf Impl.Ecdsa.X86_64.p256.combConsts

@[expose] noncomputable def publicKeyP256AdxProgram :=
  specialize_program% whnf Impl.EcKey.X86_64.Fn.publicKeyP256Adx

theorem vg_ec_p256_public_key_adx_ct :
    ConstantTime X86_64.isa (publicKeyContract 32
        (X86_64.abi.withConsts p256CombConsts) 16).pre
      (publicKeyContract 32
        (X86_64.abi.withConsts p256CombConsts) 16).pub
      publicKeyP256AdxProgram :=
  rind.vg.x86_64.vg_ec_p256_public_key_adx.ct

theorem vg_ec_p256_public_key_adx_ct.witness : hypotheses_of% vg_ec_p256_public_key_adx_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ec_p256_public_key_adx.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def p256vCombConsts :=
  specialize_program% whnf Impl.P256.X86_64.p256v.combConsts

@[expose] noncomputable def jointVerifyP256AdxProgram :=
  specialize_program% whnf (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash 32 false Impl.Ecdsa.Verify.X86_64.jointVerifyP256Adx 112)

theorem vg_ecdsa_p256_verify_adx_ct :
    ConstantTime X86_64.isa (verifyHashContract 32
        (X86_64.abi.withConsts p256vCombConsts) 112).pre
      (verifyHashContract 32
        (X86_64.abi.withConsts p256vCombConsts) 112).pub
      jointVerifyP256AdxProgram :=
  rind.vg.x86_64.vg_ecdsa_p256_verify_adx.ct

theorem vg_ecdsa_p256_verify_adx_ct.witness : hypotheses_of% vg_ecdsa_p256_verify_adx_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ecdsa_p256_verify_adx.artifact
    (fun _ => ⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def jointVerifyP256IfmaProgram :=
  specialize_program% whnf (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex 32 false Impl.Ecdsa.Verify.X86_64.jointVerifyP256Ifma 112)

theorem vg_ecdsa_p256_verify_ifma_ct :
    ConstantTime X86_64.isa (verifyHashContract 32
        (X86_64.abi.withConsts p256vCombConsts) 112).pre
      (verifyHashContract 32
        (X86_64.abi.withConsts p256vCombConsts) 112).pub
      jointVerifyP256IfmaProgram :=
  rind.vg.x86_64.vg_ecdsa_p256_verify_ifma.ct

theorem vg_ecdsa_p256_verify_ifma_ct.witness : hypotheses_of% vg_ecdsa_p256_verify_ifma_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ecdsa_p256_verify_ifma.artifact
    (fun _ => ⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
