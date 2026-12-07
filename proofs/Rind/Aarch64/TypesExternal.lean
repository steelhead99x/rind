module
public import Aeneas
public import Rind.Core
-- `FunsExternal` defines `der_to_fixed` as `Rind.Der`'s. Imported here, before
-- this translation's types, since `@[discriminant]` names its instances
-- outside any namespace, by the type's last component, and Lean numbers a
-- name an import already holds, but not one two imports both define.
public import Rind.Der.Funs
public import Rind.Aarch64.DigestAlgorithm
public import Rind.Aarch64.Neon
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the aarch64 translation leaves opaque. `Rind.Aarch64.Dispatch`,
`Rind.Aarch64.DigestDispatch`, and `Rind.Aarch64.AeadDispatch` model the last
six, and `Rind.Aarch64.DigestAlgorithm` `Algorithm` and `Digest`, and
`Rind.Aarch64.Neon` the vector types. -/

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
translate. -/
opaque low.generic.reuse_cache.ReuseCache (T : Type) : Type

/-- The HMAC-DRBG an ECDSA signature draws its nonces from, whose output the
functional spec leaves out. -/
opaque high.hmac_drbg.HmacDrbg (H : Type _) (Clause0_Context : Type _) (Clause0_State : Type _) : Type

/-- The NEON AES keys aarch64 CPUs without the crypto extension run. -/
opaque low.aarch64.vpaes_armv8.VpaesKey : Type

/-- pyca/verified-garbage's AES-192-GCM key context, which a key makes on its
first long message on a core without SHA-3, and the cell that holds it. -/
opaque low.aarch64.aes_gcm_vg.LazyVgKey : Type
opaque low.aarch64.aes_gcm_vg.VgKey : Type

/-- aws-lc's NEON GHASH table, which aarch64 CPUs without the crypto extension run. -/
opaque low.aarch64.ghash_neon_armv8.NeonTable : Type
opaque low.aarch64.vpaes_armv8.VpaesDecKey : Type

/-- The token proving pyca/verified-garbage's ML-KEM-768 encapsulation runs
here: the CPU has the SHA-3 instructions. -/
opaque low.aarch64.mlkem768_vg.Encaps : Type

/-- The token proving pyca/verified-garbage's ML-KEM-768 key generation and
decapsulation run here, which they never do on aarch64: an empty enum. -/
@[reducible] def low.generic.mlkem768_vg.KeyPair : Type := Empty

/-- The token proving the CPU has SVE2, on which ChaCha20-Poly1305's one pass
and `cipher::ChaCha20` run pyca/verified-garbage's routines. -/
opaque low.aarch64.cpu.HaveSve2 : Type

/-- pyca/verified-garbage's ChaCha20 streaming state, as its routines see it:
the 768 bytes of memory they keep it in, all that VG's spec reads of it, as
`Rind.VgChaCha20` proves. Rust leaves it uninitialised: `init` writes the bytes
`apply` reads on entry, and `apply` writes its scratch before reading it, so
the model gives the rest any bytes.
`admin/prove` fails unless this quote is still the type:

```rust
struct VgState(MaybeUninit<[u64; 96]>);

```
-/
@[reducible] def low.aarch64.chacha20.VgState : Type := Std.Array Std.U8 768#usize

/-- MD5's chaining state, which no proof covers. -/
opaque mid.md5.Md5State : Type

/-- An MD5 context, which no proof covers. -/
opaque mid.md5.Md5Context : Type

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

/-- A header-protection key with its cipher's mask, as `Rind.Aarch64.QuicDispatch` models it:
the key, since `Masker::new` builds every one with `C`'s own `mask`, which the
model calls directly. -/
@[reducible] def aead.quic.Masker (C : Type) : Type := C

/-- A hash's context functions, as `Rind.Aarch64.DigestDispatch` models them:
nothing, since `Hashing::start` builds the only one, of `C`'s own
`HashContext` functions, which the model calls directly. -/
@[reducible] def high.digest.Ops (_C : Type) : Type := Unit

/-- An expanded AEAD key with its cipher's functions, as `Rind.Aarch64.AeadDispatch`
models it: the key, since `Sealer::expand` builds every one with `C`'s own
`seal` and `open`, which the model calls directly. -/
@[reducible] def aead.Sealer (C : Type) : Type := C

end rind.aarch64
