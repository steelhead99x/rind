module
public import Rind.Armv7.Curve25519.Types
public import Rind.Armv7.Nist.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.armv7.curves

/-- A curve's key agreement functions, as `Rind.Armv7.Dispatch` models them:
nothing, since `Keyed::private_key` builds each `Ops<K::Key>` from the curve
marker `K`'s own `Agree` functions, which the model calls directly. -/
@[reducible] def high.agreement.Ops (_Key : Type) : Type := Unit

end rind.armv7.curves
