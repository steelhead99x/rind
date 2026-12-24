module
public import Rind.Aarch64.RindPlacement
public import Rind.Aarch64.RindSail
public import Rind.Aarch64.SailRun
public import RindIsa.Proven
public import Rind.Aarch64.PointSelectAsm
import all ArmPilot.Scope
meta import RindIsa.Proven
meta import Rind.Aarch64.RindPlacement
meta import Rind.Aarch64.RindSail

/-!
# Proven AArch64 routines in Sail

Every inline block and every call-free function in rind's AArch64 registry
uses only instructions refined against Sail. A placement certificate
(`Layout`) for its image then
lifts each model run to Sail (`proven_returned`, `provenBlocks_lifted`). The
emitted words of most call-free functions follow the generic layout that
`placed` checks, so their loaded words alone supply it (`proven_loaded`), and
`.constant` lifts any model constant-time theorem about it to identical Sail
fetches and data addresses. Functions continue through the RET they end in.
`pointSelect` takes a placement certificate.
`VpaesCallsSail` lifts VPAES's callers.
-/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- Every call-free function uses only instructions refined against Sail. -/
theorem proven_supported : proven.all fun x => !callFree x.prog || supportedCode x.prog := by
  decide +kernel

/-- Only VPAES's callers use calls. -/
example : (proven.filter (!callFree ·.prog)).map (·.path) =
    ["rind::low::aarch64::vpaes_armv8::vpaes_set_encrypt_key",
     "rind::low::aarch64::vpaes_armv8::vpaes_set_decrypt_key",
     "rind::low::aarch64::vpaes_armv8::vpaes_schedule_core",
     "rind::low::aarch64::vpaes_armv8::vpaes_ctr32_encrypt_blocks",
     "rind::low::aarch64::vpaes_armv8::vpaes_cbc_encrypt",
     "rind::low::aarch64::vpaes_armv8::vpaes_encrypt",
     "rind::low::aarch64::vpaes_armv8::vpaes_decrypt"] := by
  decide +kernel

/-- Every registered block is call-free. -/
theorem provenBlocks_callFree : provenBlocks.all (callFree ·.2) := by decide +kernel

/-- Every registered block uses only instructions refined against Sail. -/
theorem provenBlocks_supported : provenBlocks.all (supportedCode ·.2) := by
  decide +kernel

variable {im : Image} {p r : Addr}

/-- The RET a lifted function ends in. -/
abbrev Ret (im : Image) (r : Addr) : Prop := im.fetch r = some (.ofNat 32 AArch64.retWord)

theorem proven_returned {Pre : State → Prop} {x : Proven} (hx : x ∈ proven) (flat : callFree x.prog)
    (layout : Layout im x.prog p r) (preserve : PreservesX30 x.prog Pre)
    (ret : Ret im r) :
    Returned im x.prog p Pre := by
  have ok : supportedCode x.prog := by
    simpa [flat] using List.all_eq_true.mp proven_supported x hx
  exact (layout.lifted ok flat).returned preserve ret

-- Every call-free function follows the generic layout. Compiled evaluation
-- checks them all here; each use of `placed` is a kernel check.
#guard proven.all fun x => !callFree x.prog || placed x.prog

/-- A placed call-free function lifts through RET from its loaded words alone. -/
theorem proven_loaded {Pre : State → Prop} {x : Proven} (hx : x ∈ proven) (flat : callFree x.prog)
    (fits : placed x.prog) (load : LoadedCode im x.prog p)
    (preserve : PreservesX30 x.prog Pre) : Returned im x.prog p Pre := by
  obtain ⟨_, layout, ret⟩ := load.function fits
  exact proven_returned hx flat layout preserve ret

theorem provenBlocks_lifted {x : String × Prog isa} (hx : x ∈ provenBlocks)
    (layout : Layout im x.2 p r) : Lifted im x.2 p r :=
  layout.lifted (List.all_eq_true.mp provenBlocks_supported x hx)
    (List.all_eq_true.mp provenBlocks_callFree x hx)

theorem pointSelect_preservesX30 :
    PreservesX30 PointSelect.prog rind.aarch64.pointSelect.Pre := by
  intro s t u pre run
  obtain ⟨_, v, correct, post⟩ := rind.aarch64.pointSelect.correct s pre
  rw [(run.det correct).2]
  exact post.frame.gpr .x30 (by decide)

theorem pointSelect_returned (layout : Layout im PointSelect.prog p r) (ret : Ret im r) :
    Returned im PointSelect.prog p rind.aarch64.pointSelect.Pre :=
  (layout.lifted (by decide +kernel) (by decide +kernel)).returned pointSelect_preservesX30 ret

theorem pointSelect (layout : Layout im PointSelect.prog p r) (ret : Ret im r) :
    ReturnedConstant im PointSelect.prog p rind.aarch64.pointSelect.Pre rind.aarch64.pointSelect.Pub :=
  (pointSelect_returned layout ret).constant fun s₁ s₂ _ _ _ _ _ _ pub e₁ e₂ =>
    rind.aarch64.pointSelect.constant_time s₁ s₂ _ _ _ _ trivial trivial pub e₁ e₂

end ArmPilot.Routine

/-! This model proof uses only Lean's logical axioms. The linked Sail
proofs also use ArmPilot's bit-vector certificates. -/
/-- info: 'ArmPilot.Routine.pointSelect_preservesX30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.pointSelect_preservesX30
