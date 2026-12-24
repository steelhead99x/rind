module
import all ArmPilot.Scope
public import Rind.Aarch64.MixAsm
public import Rind.Aarch64.SailCall
@[expose] public section

/-! # The two inline mixed additions on Arm's Sail model, from the loaded words to the block's exit

The operands' addresses and the stack pointer are public. The coordinates are
secret, so no fetched PC or data address depends on them. -/

open ArmPilot.Routine Rind.AArch64.MixAdd
namespace rind.aarch64.mix

theorem p256_sail :
    (∀ s, Pre .p256 s → ∃ t s', SailBlock (program .p256) s t s' ∧ Post .p256 s s') ∧
      SailBlockCT (program .p256) (Pre .p256) Pub ∧ ∃ s, Pre .p256 s :=
  sailBlock (plain_placed (by decide +kernel)) (by decide +kernel) (by decide +kernel) p256_correct

theorem p384_sail :
    (∀ s, Pre .p384 s → ∃ t s', SailBlock (program .p384) s t s' ∧ Post .p384 s s') ∧
      SailBlockCT (program .p384) (Pre .p384) Pub ∧ ∃ s, Pre .p384 s :=
  sailBlock (plain_placed (by decide +kernel)) (by decide +kernel) (by decide +kernel) p384_correct

end rind.aarch64.mix
