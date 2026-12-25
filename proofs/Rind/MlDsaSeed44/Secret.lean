module
public import Rind.MlDsaSeed44.Expanded
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem secret44 : ∀ i < 8, enoughS minBounds mlDsa44 seed i := by
  intro i hi
  unfold enoughS H
  rw [expanded44]
  interval_cases i <;> decide +kernel

end rind.witness.mlDsa
