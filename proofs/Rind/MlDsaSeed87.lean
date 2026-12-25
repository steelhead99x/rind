module
public import Rind.MlDsaSeedWitnesses
import Rind.MlDsaSeed87.Row0
import Rind.MlDsaSeed87.Row1
import Rind.MlDsaSeed87.Row2
import Rind.MlDsaSeed87.Row3
import Rind.MlDsaSeed87.Row4
import Rind.MlDsaSeed87.Row5
import Rind.MlDsaSeed87.Row6
import Rind.MlDsaSeed87.Row7
import Rind.MlDsaSeed87.Secret
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

theorem key87 : ∃ pk sk, keyGenInternal mlDsa87 minBounds seed = some (pk, sk) := by
  apply keygen
  · intro i hi
    change i < 8 at hi
    interval_cases i
    · exact row87_0
    · exact row87_1
    · exact row87_2
    · exact row87_3
    · exact row87_4
    · exact row87_5
    · exact row87_6
    · exact row87_7
  · exact secret87

end rind.witness.mlDsa
