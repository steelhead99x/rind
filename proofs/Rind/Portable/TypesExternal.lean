module
public import Aeneas
public import Rind.Core
-- `FunsExternal` defines RSA's DER key decoding as `Rind.Der`'s. Imported
-- here, before this translation's types, since `@[discriminant]` names its
-- instances outside any namespace, by the type's last component, and Lean
-- numbers a name an import already holds, but not one two imports both define.
public import Rind.Der.Funs
public import Rind.Portable.DigestAlgorithm
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the portable translation leaves opaque.
`Rind.Portable.DigestDispatch` models `Ops`, and
`Rind.Portable.DigestAlgorithm` `Algorithm` and `Digest`. -/

namespace rind.portable

/-- The entry guard every operation holds, which changes no value and which no
model reads. -/
structure low.entry.Entry where

/-- The guard is opaque. The API theorems assume entry returns. -/
opaque low.mcdt.Mcdt : Type

/-- A hash's context functions, as `Rind.Portable.DigestDispatch` models them:
nothing, since `Hashing::start` builds the only one, of `C`'s own
`HashContext` functions, which the model calls directly. -/
@[reducible] def high.digest.Ops (_C : Type) : Type := Unit

/-- A `&'static T` that a wiped value may hold: the `T`, since only the drop
that wipes it leaves it `None`. -/
@[reducible] def low.generic.zeroise.ZeroableRef (T : Type) : Type := T

/-- `&'static high::agreement::Algorithm`, as `Rind.Portable.Dispatch` models it:
which of the four statics, since `high::agreement` builds no other. -/
inductive high.agreement.Algorithm where
  | X25519
  | ECDH_P256
  | ECDH_P384
  | ECDH_P521
deriving DecidableEq

/-- A curve's key agreement functions, as `Rind.Portable.Dispatch` models them:
nothing, since `Keyed::private_key` builds each `Ops<K::Key>` from the curve
marker `K`'s own `Agree` functions, which the model calls directly. -/
@[reducible] def high.agreement.Ops (_Key : Type) : Type := Unit

opaque mid.p256.PrivateKey : Type
opaque mid.p384.PrivateKey : Type
opaque mid.p521.PrivateKey : Type

end rind.portable
