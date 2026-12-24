module
public import Aeneas
public import Rind.Core
public import Rind.ReuseCache
-- `DerLink` defines `der_to_fixed` as `Rind.Der`'s. Imported here, before
-- this translation's types, since `@[discriminant]` names its instances
-- outside any namespace, by the type's last component, and Lean numbers a
-- name an import already holds, but not one two imports both define.
public import Rind.Der.Funs
public import Rind.X86_64.DigestAlgorithm
public import Rind.X86_64.Simd
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the x86_64 translation leaves opaque. `Rind.X86_64.Dispatch`,
`Rind.X86_64.QuicDispatch`, `Rind.X86_64.DigestDispatch`, and
`Rind.X86_64.AeadDispatch` model the last six,
`Rind.X86_64.DigestAlgorithm` `Algorithm` and `Digest`, and `Rind.X86_64.Simd`
`__m128i`. -/

namespace rind.x86_64

/-- The entry guard every operation holds, which changes no value. -/
opaque low.entry.Entry : Type

/-- The guard that keeps the CPU's data-independent timing mode on, which
changes no value. -/
opaque low.mcdt.Mcdt : Type

/-- The token proving the CPU runs pyca/verified-garbage's P-256, which no
proof here covers. -/
opaque low.x86_64.p256_vg.P256 : Type

/-- The token proving the CPU runs pyca/verified-garbage's AVX-512 IFMA X25519
and Ed25519, which no proof here covers. -/
opaque low.x86_64.curve25519_ifma.Curve25519Ifma : Type
/-- The token proving the CPU runs pyca/verified-garbage's P-384 `d·G`, which
no proof here covers. -/
opaque low.x86_64.p384_vg.MulBase : Type

/-- The token proving the CPU runs pyca/verified-garbage's P-384 ECDSA
verification, which no proof here covers. -/
opaque low.x86_64.p384_vg.Verify : Type

/-- The token proving the CPU runs the AVX-IFMA re-encoding of
pyca/verified-garbage's X25519 and Ed25519 verification. -/
opaque low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma : Type

/-- The token proving the CPU has BMI2 and ADX. -/
opaque low.x86_64.cpu.HaveBmi2Adx : Type

/-- The tokens proving the CPU has what each SHA-1, SHA-256, and SHA-512
routine needs: the SHA extensions, AVX, AVX2, and SSSE3. -/
opaque low.x86_64.cpu.HaveSha1 : Type
opaque low.x86_64.cpu.HaveSha256 : Type
opaque low.x86_64.cpu.HaveAvx : Type
opaque low.x86_64.cpu.HaveAvx2 : Type
opaque low.x86_64.cpu.HaveSsse3 : Type

/-- A value its owner builds once and keeps, whose atomics Aeneas cannot
translate: `Rind.ReuseCache`'s quoted model. -/
abbrev low.generic.reuse_cache.ReuseCache := rind.reuseCache.ReuseCache

/-- A `&'static T` that a wiped value may hold, as `Rind.X86_64.Dispatch` models it:
the `T`, since only the drop that wipes it leaves it `None`. -/
@[reducible] def low.generic.zeroise.ZeroableRef (T : Type) : Type := T

/-- `&'static high::agreement::Algorithm`, as `Rind.X86_64.Dispatch` models it:
which of the four statics, since `high::agreement` builds no other. -/
inductive high.agreement.Algorithm where
  | X25519
  | ECDH_P256
  | ECDH_P384
  | ECDH_P521
deriving DecidableEq

/-- A curve's key agreement functions, as `Rind.X86_64.Dispatch` models them:
nothing, since `Keyed::private_key` builds each `Ops<K::Key>` from the curve
marker `K`'s own `Agree` functions, which the model calls directly. -/
@[reducible] def high.agreement.Ops (_Key : Type) : Type := Unit

/-- A hash's context functions, as `Rind.X86_64.DigestDispatch` models them:
nothing, since `Hashing::start` builds the only one, of `C`'s own
`HashContext` functions, which the model calls directly. -/
@[reducible] def high.digest.Ops (_C : Type) : Type := Unit

/-- The token proving the CPU has AVX-512 F and VL, with what `HaveAvx2`
proves. -/
opaque low.x86_64.cpu.HaveAvx512Vl : Type

/-- The token proving the CPU runs pyca/verified-garbage's HMAC-SHA-384 and
HMAC-SHA-512 key setup. -/
opaque low.x86_64.cpu.HaveFp16ForVgHmac : Type

end rind.x86_64
