module
public import Rind.MlDsaSeed65.Expanded
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem secret65 : ∀ i < 11, enoughS minBounds mlDsa65 seed i := by
  intro i hi
  unfold enoughS H
  rw [expanded65]
  interval_cases i <;> decide +kernel

end rind.witness.mlDsa
