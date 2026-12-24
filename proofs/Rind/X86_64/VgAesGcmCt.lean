module
import Rind.Program
public import Rind.VgGcmLeakage
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import VerifiedGarbage.Spec.Gcm.Contiguous
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.AesGcm.X86_64
import all VgOwned.Artifacts.AesGcm.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
Seal and open may reveal how many powers of the hash key the context holds.
The open contract also includes the authentication outcome in the public data.
These results cover the assembly alone.
-/

namespace rind.x86_64

open VG rind.leakage.gcm
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Wide GCM context with room for 48 powers and a count word. -/
@[expose] def gcmPrepareInputs : rind.leakage.Inputs X86_64.isa :=
  rind.leakage.inputs X86_64.abi 0 { params := [("ctx", .array true .u64 (33 + 2 * 48))] }

@[expose] noncomputable def gcmPrepareProgram :=
  specialize_program% whnf Impl.Gcm.X86_64.Fn.prepareZ

theorem vg_aes_gcm_prepare_vpclmul_avx512_ct :
    ConstantTime X86_64.isa gcmPrepareInputs.pre
      gcmPrepareInputs.pub
      gcmPrepareProgram :=
  rind.vg.x86_64.vg_aes_gcm_prepare_vpclmul_avx512.ct

theorem vg_aes_gcm_prepare_vpclmul_avx512_ct.witness : hypotheses_of% vg_aes_gcm_prepare_vpclmul_avx512_ct :=
  rind.vg.paired rind.vg.x86_64.vg_aes_gcm_prepare_vpclmul_avx512.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def gcmSealProgram :=
  specialize_program% Cosim.ProgsX86_64.GcmCalls.sealPrepared

theorem vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ct :
    ConstantTime X86_64.isa (sealContiguousPreparedContract X86_64.abi 2640 .wide).pre
      (sealContiguousPreparedContract X86_64.abi 2640 .wide).pub
      gcmSealProgram := by
  rw [wideSeal_eq]
  exact rind.vg.x86_64.vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512.ct

theorem vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ct.witness : hypotheses_of% vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ct := by
  rw [wideSeal_eq]
  exact rind.vg.paired rind.vg.x86_64.vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def gcmOpenProgram :=
  specialize_program% (Impl.AesGcm.X86_64.Fn.openP .evex 48 true Cosim.ProgsX86_64.GcmCalls.prepared
        Cosim.ProgsX86_64.GcmCalls.base)

theorem vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ct :
    ConstantTime X86_64.isa (openPreparedContract X86_64.abi 2632 .wide).pre
      (openPreparedContract X86_64.abi 2632 .wide).pub
      gcmOpenProgram := by
  rw [wideOpen_eq]
  exact rind.vg.x86_64.vg_aes_gcm_open_prepared_vaes_vpclmul_avx512.ct

theorem vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ct.witness : hypotheses_of% vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ct := by
  rw [wideOpen_eq]
  exact rind.vg.paired rind.vg.x86_64.vg_aes_gcm_open_prepared_vaes_vpclmul_avx512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
