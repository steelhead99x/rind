module
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import Rind.VgLeakage
public import VerifiedGarbage.TCB.AArch64.Target
import all Rind.VgAudit.Artifacts.ChaCha20.AArch64
import all VgOwned.Artifacts.ChaCha20.AArch64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The key and nonce are secret. `apply` may reveal the keystream bytes left,
which the state's block counter and buffer length determine.
These results cover the assembly alone.
-/

namespace rind.aarch64

open VG rind.leakage

theorem vg_chacha20_init_ct :
    ConstantTime AArch64.isa (chacha20InitContract AArch64.abi 0).pre
      (chacha20InitContract AArch64.abi 0).pub
      Impl.ChaCha20.AArch64.Fn.init :=
  rind.vg.aarch64.vg_chacha20_init.ct

theorem vg_chacha20_init_ct.witness : hypotheses_of% vg_chacha20_init_ct :=
  rind.vg.paired rind.vg.aarch64.vg_chacha20_init.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_chacha20_apply_neon_ct :
    ConstantTime AArch64.isa (chacha20ApplyContract AArch64.abi 0).pre
      (chacha20ApplyContract AArch64.abi 0).pub
      (Impl.ChaCha20.AArch64.Fn.apply .neon) :=
  rind.vg.aarch64.vg_chacha20_apply_neon.ct

theorem vg_chacha20_apply_neon_ct.witness : hypotheses_of% vg_chacha20_apply_neon_ct :=
  rind.vg.paired rind.vg.aarch64.vg_chacha20_apply_neon.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_chacha20_apply_sve2_ct :
    ConstantTime AArch64.isa (chacha20ApplyContract AArch64.abi 0).pre
      (chacha20ApplyContract AArch64.abi 0).pub
      (Impl.ChaCha20.AArch64.Fn.apply .sve2) :=
  rind.vg.aarch64.vg_chacha20_apply_sve2.ct

theorem vg_chacha20_apply_sve2_ct.witness : hypotheses_of% vg_chacha20_apply_sve2_ct :=
  rind.vg.paired rind.vg.aarch64.vg_chacha20_apply_sve2.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
