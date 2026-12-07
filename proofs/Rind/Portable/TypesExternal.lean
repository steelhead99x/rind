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
`Rind.Portable.QuicDispatch` and `Rind.Portable.DigestDispatch` model the last
two, and `Rind.Portable.DigestAlgorithm` `Algorithm` and `Digest`. -/

namespace rind.portable

/-- The entry guard every operation holds, which changes no value. -/
opaque low.entry.Entry : Type

/-- An AES key, whose header protection no proof covers. -/
opaque mid.aes.Aes : Type

/-- MD5's chaining state, which no proof covers. -/
opaque mid.md5.Md5State : Type

/-- An MD5 context, which no proof covers. -/
opaque mid.md5.Md5Context : Type

/-- A header-protection key with its cipher's mask, as
`Rind.Portable.QuicDispatch` models it: the key, since `Masker::new` builds
every one with `C`'s own `mask`, which the model calls directly. -/
@[reducible] def aead.quic.Masker (C : Type) : Type := C

/-- A hash's context functions, as `Rind.Portable.DigestDispatch` models them:
nothing, since `Hashing::start` builds the only one, of `C`'s own
`HashContext` functions, which the model calls directly. -/
@[reducible] def high.digest.Ops (_C : Type) : Type := Unit

/-- A `&'static T` that a wiped value may hold: the `T`, since only the drop
that wipes it leaves it `None`. -/
@[reducible] def low.generic.zeroise.ZeroableRef (T : Type) : Type := T

end rind.portable
