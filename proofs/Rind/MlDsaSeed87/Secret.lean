module
public import Rind.MlDsaSeed87.Expanded
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem secret87 : ∀ i < 15, enoughS minBounds mlDsa87 seed i := by
  intro i hi
  unfold enoughS H
  rw [expanded87]
  interval_cases i <;> decide +kernel

end rind.witness.mlDsa
