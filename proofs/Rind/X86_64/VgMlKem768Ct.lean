module
import Rind.Program
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import Rind.VgLeakage
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.MlKem.X86_64
import all Init.Data.Repr
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
Key generation, encapsulation and decapsulation may reveal the public
matrix seed `ρ` in the encapsulation key. The programs include their emitted
cleanup. Each registration's `VerifiedScrubbed` proof covers that cleanup,
and the theorems here project its constant-time guarantee.
These results cover the assembly alone.
-/

namespace rind.x86_64
set_option maxHeartbeats 4000000

open VG rind.leakage

-- Project the checked programs through the sampler and Keccak variants.
set_option maxRecDepth 4096

@[expose] noncomputable def keygenAvx512Program :=
  specialize_program% Cosim.ProgsX86_64.keygenAvx512

theorem vg_mlkem768_keygen_avx512_ct :
    ConstantTime X86_64.isa (keyGenContract X86_64.abi 56).pre (keyGenContract X86_64.abi 56).pub
      keygenAvx512Program := by
  rw [keyGen_eq]
  exact rind.vg.x86_64.vg_mlkem768_keygen_avx512.ct

theorem vg_mlkem768_keygen_avx512_ct.witness : hypotheses_of% vg_mlkem768_keygen_avx512_ct := by
  rw [keyGen_eq]
  exact rind.vg.paired rind.vg.x86_64.vg_mlkem768_keygen_avx512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def encapsHAvx512Program :=
  specialize_program% Cosim.ProgsX86_64.encapsHAvx512

theorem vg_mlkem768_encaps_h_avx512_ct :
    ConstantTime X86_64.isa (encapsHContract X86_64.abi 56).pre (encapsHContract X86_64.abi 56).pub
      encapsHAvx512Program := by
  rw [encapsH_eq]
  exact rind.vg.x86_64.vg_mlkem768_encaps_h_avx512.ct

theorem vg_mlkem768_encaps_h_avx512_ct.witness : hypotheses_of% vg_mlkem768_encaps_h_avx512_ct := by
  rw [encapsH_eq]
  exact rind.vg.paired rind.vg.x86_64.vg_mlkem768_encaps_h_avx512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def encapsAvx512Program :=
  specialize_program% Cosim.ProgsX86_64.encapsAvx512

theorem vg_mlkem768_encaps_avx512_ct :
    ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre (encapsContract X86_64.abi 56).pub
      encapsAvx512Program :=
  rind.vg.x86_64.vg_mlkem768_encaps_avx512.ct

theorem vg_mlkem768_encaps_avx512_ct.witness : hypotheses_of% vg_mlkem768_encaps_avx512_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_encaps_avx512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def decapsAvx512Program :=
  specialize_program% Cosim.ProgsX86_64.decapsAvx512

theorem vg_mlkem768_decaps_avx512_ct :
    ConstantTime X86_64.isa (decapsContract X86_64.abi 56).pre (decapsContract X86_64.abi 56).pub
      decapsAvx512Program :=
  rind.vg.x86_64.vg_mlkem768_decaps_avx512.ct

theorem vg_mlkem768_decaps_avx512_ct.witness : hypotheses_of% vg_mlkem768_decaps_avx512_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_decaps_avx512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def encapsAvx2Program :=
  specialize_program% Cosim.ProgsX86_64.encapsAvx2

theorem vg_mlkem768_encaps_avx2_ct :
    ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre (encapsContract X86_64.abi 56).pub
      encapsAvx2Program :=
  rind.vg.x86_64.vg_mlkem768_encaps_avx2.ct

theorem vg_mlkem768_encaps_avx2_ct.witness : hypotheses_of% vg_mlkem768_encaps_avx2_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_encaps_avx2.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_check_ek_avx2_ct :
    ConstantTime X86_64.isa (checkEkContract X86_64.abi).pre
      (checkEkContract X86_64.abi).pub
      Impl.MlKem.X86_64.Fn.checkEkAvx2 :=
  rind.vg.x86_64.vg_mlkem768_check_ek_avx2.ct

theorem vg_mlkem768_check_ek_avx2_ct.witness : hypotheses_of% vg_mlkem768_check_ek_avx2_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_check_ek_avx2.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
