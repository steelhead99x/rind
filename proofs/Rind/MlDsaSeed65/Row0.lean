module
public import Rind.MlDsaSeed65.Expanded
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem row65_0 : ∀ j < 5, enoughA minBounds mlDsa65 seed 0 j := by
  intro j hj
  unfold enoughA G
  rw [expanded65]
  interval_cases j <;> decide +kernel

end rind.witness.mlDsa
