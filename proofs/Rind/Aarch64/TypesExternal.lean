module
public import Aeneas
public import Rind.Core
public import Rind.ReuseCache
-- `DerLink` defines `der_to_fixed` as `Rind.Der`'s. Imported here, before
-- this translation's types, since `@[discriminant]` names its instances
-- outside any namespace, by the type's last component, and Lean numbers a
-- name an import already holds, but not one two imports both define.
public import Rind.Der.Funs
public import Rind.Aarch64.DigestAlgorithm
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the aarch64 translation leaves opaque. `Rind.Aarch64.Dispatch`,
`Rind.Aarch64.DigestDispatch`, and `Rind.Aarch64.AeadDispatch` model the last
six, and `Rind.Aarch64.DigestAlgorithm` `Algorithm` and `Digest`. -/

namespace rind.aarch64

/-- The entry guard every operation holds, which changes no value. -/
opaque low.entry.Entry : Type

/-- The guard that keeps the CPU's data-independent timing mode on, which
changes no value. -/
opaque low.mcdt.Mcdt : Type

/-- The token proving the CPU runs pyca/verified-garbage's P-256, which no
proof here covers. -/
opaque low.aarch64.p256_vg.P256 : Type

/-- x86_64's AVX-512 IFMA X25519 and Ed25519 token, which no aarch64 CPU
builds. -/
opaque low.aarch64.curve25519_ifma.Curve25519Ifma : Type
/-- The token proving the CPU runs pyca/verified-garbage's P-384 `d·G`, which
no proof here covers. -/
opaque low.aarch64.p384_vg.MulBase : Type

/-- The token proving the CPU runs pyca/verified-garbage's P-384 ECDSA
verification, which no proof here covers. -/
opaque low.aarch64.p384_vg.Verify : Type

/-- x86_64's AVX-IFMA X25519 and Ed25519 token, which no aarch64 CPU builds. -/
opaque low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma : Type

/-- The token proving the CPU has the SHA-512 instructions. -/
opaque low.aarch64.cpu.HaveSha3 : Type

/-- The token proving the CPU has the crypto extension's instructions, SHA-256's
among them. -/
opaque low.aarch64.cpu.HaveCryptoExt : Type

/-- A value its owner builds once and keeps, whose atomics Aeneas cannot
translate: `Rind.ReuseCache`'s quoted model. -/
abbrev low.generic.reuse_cache.ReuseCache := rind.reuseCache.ReuseCache

/-- A `&'static T` that a wiped value may hold, as `Rind.Aarch64.Dispatch` models it:
the `T`, since only the drop that wipes it leaves it `None`. -/
@[reducible] def low.generic.zeroise.ZeroableRef (T : Type) : Type := T

/-- `&'static high::agreement::Algorithm`, as `Rind.Aarch64.Dispatch` models it:
which of the four statics, since `high::agreement` builds no other. -/
inductive high.agreement.Algorithm where
  | X25519
  | ECDH_P256
  | ECDH_P384
  | ECDH_P521
deriving DecidableEq

/-- A curve's key agreement functions, as `Rind.Aarch64.Dispatch` models them:
nothing, since `Keyed::private_key` builds each `Ops<K::Key>` from the curve
marker `K`'s own `Agree` functions, which the model calls directly. -/
@[reducible] def high.agreement.Ops (_Key : Type) : Type := Unit

/-- A hash's context functions, as `Rind.Aarch64.DigestDispatch` models them:
nothing, since `Hashing::start` builds the only one, of `C`'s own
`HashContext` functions, which the model calls directly. -/
@[reducible] def high.digest.Ops (_C : Type) : Type := Unit

end rind.aarch64
