module
public import Rind.MlDsaSeedWitnesses
import Rind.MlDsaSeed44.Row0
import Rind.MlDsaSeed44.Row1
import Rind.MlDsaSeed44.Row2
import Rind.MlDsaSeed44.Row3
import Rind.MlDsaSeed44.Secret
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

theorem key44 : ∃ pk sk, keyGenInternal mlDsa44 minBounds seed = some (pk, sk) := by
  apply keygen
  · intro i hi
    change i < 4 at hi
    interval_cases i
    · exact row44_0
    · exact row44_1
    · exact row44_2
    · exact row44_3
  · exact secret44

end rind.witness.mlDsa
