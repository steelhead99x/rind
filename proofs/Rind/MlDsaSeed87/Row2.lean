module
public import Rind.MlDsaSeed87.Expanded
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem row87_2 : ∀ j < 7, enoughA minBounds mlDsa87 seed 2 j := by
  intro j hj
  unfold enoughA G
  rw [expanded87]
  interval_cases j <;> decide +kernel

end rind.witness.mlDsa
