module
public import Rind.Core.Basic
public import Rind.Der.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The function the DER translation, `Rind.Der.Funs`, leaves opaque:
`low::ct`'s value barrier, which its secret INTEGER reader calls. -/

namespace rind.der

/-- `low::ct::opaque_u64`, the value barrier `low::ct::opaque` runs: an empty
inline assembly block that hands the compiler back its operand unseen, so the
value itself. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

end rind.der
