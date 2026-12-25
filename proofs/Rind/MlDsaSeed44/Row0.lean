module
public import Rind.MlDsaSeed44.Expanded
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem row44_0 : ∀ j < 4, enoughA minBounds mlDsa44 seed 0 j := by
  intro j hj
  unfold enoughA G
  rw [expanded44]
  interval_cases j <;> decide +kernel

end rind.witness.mlDsa
