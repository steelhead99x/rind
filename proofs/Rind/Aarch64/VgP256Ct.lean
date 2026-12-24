module
import Rind.Program
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import Rind.Leakage
public import VerifiedGarbage.Spec.Ecdh.P256
public import VerifiedGarbage.Spec.EcKey.P256
public import VerifiedGarbage.Spec.Ecdsa.P256
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.TCB.AArch64.Target
import all Rind.VgAudit.Artifacts.EcP256.AArch64
import all Rind.VgAudit.Artifacts.EcdhP256.AArch64
import all Rind.VgAudit.Artifacts.EcdsaP256.AArch64
import all VgOwned.Artifacts.EcP256.AArch64
import all VgOwned.Artifacts.EcdhP256.AArch64
import all VgOwned.Artifacts.EcdsaP256.AArch64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The ECDH peer key and every input of ECDSA verification are public.
These results cover the assembly alone.
-/

namespace rind.aarch64

open VG rind.leakage

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 521

@[expose] noncomputable def publicKeyP256Program :=
  specialize_program% whnf Impl.EcKey.AArch64.Fn.publicKeyP256

@[expose] noncomputable def publicKeyP256Consts :=
  specialize_program% Impl.Ecdsa.AArch64.p256.combConsts

@[expose] noncomputable def verifyP256Program :=
  specialize_program% whnf Impl.Ecdsa.Verify.AArch64.P256Allocated.Fn.verifyHash

@[expose] noncomputable def verifyP256Consts :=
  specialize_program% Impl.Ecdsa.Verify.AArch64.P256Joint.p256v.combConsts

@[expose] noncomputable def exchangeP256Program :=
  specialize_program% Impl.Ecdh.AArch64.Fn.exchangeP256

theorem vg_ec_p256_public_key_ct :
    ConstantTime AArch64.isa (publicKeyContract 32
        (AArch64.abi.withConsts publicKeyP256Consts) 0).pre
      (publicKeyContract 32
        (AArch64.abi.withConsts publicKeyP256Consts) 0).pub
      publicKeyP256Program :=
  rind.vg.aarch64.vg_ec_p256_public_key.ct

theorem vg_ec_p256_public_key_ct.witness : hypotheses_of% vg_ec_p256_public_key_ct :=
  rind.vg.paired rind.vg.aarch64.vg_ec_p256_public_key.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_ecdh_p256_ct :
    ConstantTime AArch64.isa (exchangeContract AArch64.abi 0).pre
      (exchangeContract AArch64.abi 0).pub
      exchangeP256Program :=
  rind.vg.aarch64.vg_ecdh_p256.ct

theorem vg_ecdh_p256_ct.witness : hypotheses_of% vg_ecdh_p256_ct :=
  rind.vg.paired rind.vg.aarch64.vg_ecdh_p256.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_ecdsa_p256_verify_ct :
    ConstantTime AArch64.isa (verifyHashContract 32
        (AArch64.abi.withConsts verifyP256Consts) 80).pre
      (verifyHashContract 32
        (AArch64.abi.withConsts verifyP256Consts) 80).pub
      verifyP256Program :=
  rind.vg.aarch64.vg_ecdsa_p256_verify.ct

theorem vg_ecdsa_p256_verify_ct.witness : hypotheses_of% vg_ecdsa_p256_verify_ct :=
  rind.vg.paired rind.vg.aarch64.vg_ecdsa_p256_verify.artifact
    (fun _ => ⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
