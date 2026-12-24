module
public import Aeneas
public import Rind.Core
-- Load DER's discriminant instances first so Lean numbers the generated
-- instances for identically named armv7 types instead of colliding at import.
public import Rind.Der.Types
public import Rind.Armv7.DigestAlgorithm
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.armv7

/-- The entry guard every operation holds, which changes no value. -/
opaque low.entry.Entry : Type

/-- The data-independent timing guard, which ML-DSA enters and which does
nothing on armv7. The API theorems assume entry returns. -/
opaque low.mcdt.Mcdt : Type

/-- A hash context's own functions, called directly by `DigestDispatch`. -/
@[reducible] def high.digest.Ops (_C : Type) : Type := Unit

/-- The token that the CPU has the crypto extension. -/
opaque low.arm.cpu.HaveCryptoExt : Type

/-- The token that the CPU has NEON. -/
opaque low.arm.cpu.HaveNeon : Type

/-- A `&'static T` that a wiped value may hold, as `Rind.Armv7.Dispatch` models it:
the `T`, since only the drop that wipes it leaves it `None`. -/
@[reducible] def low.generic.zeroise.ZeroableRef (T : Type) : Type := T

/-- `&'static high::agreement::Algorithm`, as `Rind.Armv7.Dispatch` models it:
which of the four statics, since `high::agreement` builds no other. -/
inductive high.agreement.Algorithm where
  | X25519
  | ECDH_P256
  | ECDH_P384
  | ECDH_P521
deriving DecidableEq

end rind.armv7
