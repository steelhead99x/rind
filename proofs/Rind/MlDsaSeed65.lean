module
public import Rind.MlDsaSeedWitnesses
import Rind.MlDsaSeed65.Row0
import Rind.MlDsaSeed65.Row1
import Rind.MlDsaSeed65.Row2
import Rind.MlDsaSeed65.Row3
import Rind.MlDsaSeed65.Row4
import Rind.MlDsaSeed65.Row5
import Rind.MlDsaSeed65.Secret
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

theorem key65 : ∃ pk sk, keyGenInternal mlDsa65 minBounds seed = some (pk, sk) := by
  apply keygen
  · intro i hi
    change i < 6 at hi
    interval_cases i
    · exact row65_0
    · exact row65_1
    · exact row65_2
    · exact row65_3
    · exact row65_4
    · exact row65_5
  · exact secret65

end rind.witness.mlDsa
