module
public import Rind.X86_64.VgMlKem768Ct
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.MlKem.X86_64
public section

/-!
VG's checked scrubbing of ML-KEM-768's assembly. `Rind.VgAudit` binds each
program to vg-print, and each theorem here projects the `VerifiedScrubbed`
proof of its registration, for the 32-bit status the routine returns.

- `verified` gives the contract, under which each byte of `scratch` is zero
  or unchanged on return.
- `noResidue` covers what the caller cannot reach: two runs that agree on
  public data and on everything outside the buffers end agreeing on every
  register but the result, the flags, MXCSR and the stack below the stack
  pointer. No secret is left there (`VG.X86_64.NoResidue`, whose
  documentation names the state VG's model lacks, such as the opmask `k1`).

The public data may include the matrix seed `ρ` in the encapsulation key.
These results cover the assembly alone.
-/

namespace rind.x86_64

open VG rind.leakage
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- The scratch argument points to 4096 words. Each byte is unchanged or zero
on return. The entry conditions and public observations match the leakage proof. -/
@[expose] def mlKemScrub (inputs : Inputs X86_64.isa) (scratch : X86_64.Reg) :
    Contract X86_64.isa where
  pre := inputs.pre
  pub := inputs.pub
  retExt := X86_64.abi.retExt .u32
  post s s' := ∀ a, Region.Contains ⟨s.gpr scratch, 32768⟩ a 1 → s'.mem a = s.mem a ∨ s'.mem a = 0

-- Project the scratch conjunct of the registered functional postcondition.
-- Constant time, non-vacuity, register cleanup and the return ABI carry over.
private theorem projectScrub {c : Prog X86_64.isa} {k : Contract X86_64.isa}
    (h : VerifiedScrubbed X86_64.target c k 32) (scratch : X86_64.Reg)
    (ret : k.retExt = X86_64.abi.retExt .u32)
    (post : ∀ s s', k.post s s' → (mlKemScrub (project k) scratch).post s s') :
    VerifiedScrubbed X86_64.target c (mlKemScrub (project k) scratch) 32 := by
  refine ⟨⟨?_, h.verified.2⟩, h.noResidue, ?_⟩
  · intro s hs
    obtain ⟨t, s', run, abi, result⟩ := h.verified.1 s hs
    exact ⟨t, s', run, abi, post s s' result⟩
  · intro ty f ht hf
    exact h.retAbi ty f ht (ret.trans hf)

theorem vg_mlkem768_keygen_avx512_scrubbed :
    VerifiedScrubbed X86_64.target keygenAvx512Program
      (mlKemScrub (keyGenContract X86_64.abi 56) .rcx) 32 := by
  rw [keyGen_eq]
  exact projectScrub rind.vg.x86_64.vg_mlkem768_keygen_avx512.artifact.verified .rcx rfl (fun _ _ h => h.2)

theorem vg_mlkem768_encaps_h_avx512_scrubbed :
    VerifiedScrubbed X86_64.target encapsHAvx512Program
      (mlKemScrub (encapsHContract X86_64.abi 56) .r9) 32 := by
  rw [encapsH_eq]
  exact projectScrub rind.vg.x86_64.vg_mlkem768_encaps_h_avx512.artifact.verified .r9 rfl (fun _ _ h => h.2)

theorem vg_mlkem768_encaps_avx512_scrubbed :
    VerifiedScrubbed X86_64.target encapsAvx512Program
      (mlKemScrub (encapsContract X86_64.abi 56) .r8) 32 := by
  exact projectScrub rind.vg.x86_64.vg_mlkem768_encaps_avx512.artifact.verified .r8 rfl (fun _ _ h => h.2)

theorem vg_mlkem768_decaps_avx512_scrubbed :
    VerifiedScrubbed X86_64.target decapsAvx512Program
      (mlKemScrub (decapsContract X86_64.abi 56) .rcx) 32 := by
  exact projectScrub rind.vg.x86_64.vg_mlkem768_decaps_avx512.artifact.verified .rcx rfl (fun _ _ h => h.2)

theorem vg_mlkem768_encaps_avx2_scrubbed :
    VerifiedScrubbed X86_64.target encapsAvx2Program
      (mlKemScrub (encapsContract X86_64.abi 56) .r8) 32 := by
  exact projectScrub rind.vg.x86_64.vg_mlkem768_encaps_avx2.artifact.verified .r8 rfl (fun _ _ h => h.2)

end rind.x86_64
