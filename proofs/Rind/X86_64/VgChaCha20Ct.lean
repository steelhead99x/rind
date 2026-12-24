module
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import Rind.VgLeakage
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.ChaCha20.X86_64
import all VgOwned.Artifacts.ChaCha20.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The key and nonce are secret. `apply` may reveal the keystream bytes left,
which the state's block counter and buffer length determine.
These results cover the assembly alone.
-/

namespace rind.x86_64

open VG rind.leakage

theorem vg_chacha20_init_ct :
    ConstantTime X86_64.isa (chacha20InitContract X86_64.abi 0).pre
      (chacha20InitContract X86_64.abi 0).pub
      Impl.ChaCha20.X86_64.Fn.init :=
  rind.vg.x86_64.vg_chacha20_init.ct

theorem vg_chacha20_init_ct.witness : hypotheses_of% vg_chacha20_init_ct :=
  rind.vg.paired rind.vg.x86_64.vg_chacha20_init.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_chacha20_apply_avx2_ct :
    ConstantTime X86_64.isa (chacha20ApplyContract X86_64.abi 24).pre
      (chacha20ApplyContract X86_64.abi 24).pub
      (Impl.ChaCha20.X86_64.Fn.apply .avx .avx2) :=
  rind.vg.x86_64.vg_chacha20_apply_avx2.ct

theorem vg_chacha20_apply_avx2_ct.witness : hypotheses_of% vg_chacha20_apply_avx2_ct :=
  rind.vg.paired rind.vg.x86_64.vg_chacha20_apply_avx2.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_chacha20_apply_avx512vl_ct :
    ConstantTime X86_64.isa (chacha20ApplyContract X86_64.abi 24).pre
      (chacha20ApplyContract X86_64.abi 24).pub
      (Impl.ChaCha20.X86_64.Fn.apply .avx .avx512vl) :=
  rind.vg.x86_64.vg_chacha20_apply_avx512vl.ct

theorem vg_chacha20_apply_avx512vl_ct.witness : hypotheses_of% vg_chacha20_apply_avx512vl_ct :=
  rind.vg.paired rind.vg.x86_64.vg_chacha20_apply_avx512vl.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
