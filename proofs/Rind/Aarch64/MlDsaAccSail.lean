module
import all ArmPilot.Scope
public import Rind.Aarch64.MlDsaAccAsm
public import Rind.Aarch64.SailCall
@[expose] public section

/-! # The three inline ML-DSA inner products on Arm's Sail model, from the loaded words to the block's exit

The rows' addresses are public. Their coefficients are secret, so no fetched
PC or data address depends on them. -/

open ArmPilot.Routine Rind.AArch64.MlDsa
namespace rind.aarch64.acc

theorem l4_sail :
    (∀ s, Pre 4 s → ∃ t u, SailBlock (pointwiseAcc 4) s t u ∧ Post 4 s u) ∧
      SailBlockCT (pointwiseAcc 4) (Pre 4) Pub ∧ ∃ s, Pre 4 s :=
  sailBlock (inlinePlaced (by decide +kernel)) (by decide +kernel) (by decide +kernel) l4_correct

theorem l5_sail :
    (∀ s, Pre 5 s → ∃ t u, SailBlock (pointwiseAcc 5) s t u ∧ Post 5 s u) ∧
      SailBlockCT (pointwiseAcc 5) (Pre 5) Pub ∧ ∃ s, Pre 5 s :=
  sailBlock (inlinePlaced (by decide +kernel)) (by decide +kernel) (by decide +kernel) l5_correct

theorem l7_sail :
    (∀ s, Pre 7 s → ∃ t u, SailBlock (pointwiseAcc 7) s t u ∧ Post 7 s u) ∧
      SailBlockCT (pointwiseAcc 7) (Pre 7) Pub ∧ ∃ s, Pre 7 s :=
  sailBlock (inlinePlaced (by decide +kernel)) (by decide +kernel) (by decide +kernel) l7_correct

end rind.aarch64.acc
