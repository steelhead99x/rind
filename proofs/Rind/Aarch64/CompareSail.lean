module
import all ArmPilot.Scope
public import Rind.Aarch64.CompareAsm
public import Rind.Aarch64.SailCall
@[expose] public section

/-! # The two inline comparisons on Arm's Sail model, from the loaded words to the block's exit

The lengths and addresses are public. The compared bytes are secret, so no
fetched PC or data address depends on them. -/

open ArmPilot.Routine Rind.AArch64 Rind.AArch64.Compare
namespace rind.aarch64.compare

theorem ct_compare_16_sail :
    (∀ s, FixedPre s → ∃ t s', SailBlock fixed s t s' ∧ FixedPost s s') ∧
      SailBlockCT fixed FixedPre (fun _ _ => True) ∧ ∃ s, FixedPre s :=
  sailBlock (inlinePlaced (by decide +kernel)) (by decide +kernel) (by decide +kernel) ct_compare_16_correct

/-- CMP and B.EQ at words 0 and 1 serve as the loop's entry and tail. The
body at word 2 ends in a jump back to them. -/
theorem bytes_placed : InlinePlaced bytes := by
  intro im p h
  refine ⟨_, rfl, ?_⟩
  change Layout im bytes (wordPc p 0) (wordPc p 10)
  exact .seq (h.place (by decide +kernel)) (.exitEq (h.test _ 1 10 (by decide) (by decide +kernel))
    (.seq (h.place (i := 2) (j := 9) (by decide +kernel))
      (.jump (h.edge 9 0 (by decide) (by decide +kernel)) (h.place (by decide +kernel)))))

theorem ct_compare_bytes_sail :
    (∀ s, Pre s → ∃ t s', SailBlock bytes s t s' ∧ Post s s') ∧
      SailBlockCT bytes Pre Pub ∧ ∃ s, Pre s :=
  sailBlock bytes_placed (by decide +kernel) (by decide +kernel) ct_compare_bytes_correct

end rind.aarch64.compare
