module
public import Aeneas
public import Rind.Core
public import Rind.ReuseCache
-- `FunsExternal` defines `der_to_fixed` as `Rind.Der`'s. Imported here, before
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

/-- The SSE2 Poly1305's cache of a key's powers, which `low::generic::poly1305`
holds for runs of eight or more blocks. -/
opaque low.x86_64.poly1305_sse2.PowerCache : Type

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

/-- The token proving the CPU has the AVX-512 IFMA, BMI2, and ADX that
pyca/verified-garbage's RSA routines need. -/
opaque low.x86_64.cpu.HaveAvx512ForRsa : Type

/-- The tokens proving the CPU has what each SHA-1, SHA-256, SHA-512, and
ChaCha20-Poly1305 routine needs: the SHA extensions, AVX and SSSE3, AVX2,
SSSE3, and SSE4.1. -/
opaque low.x86_64.cpu.HaveSha1 : Type
opaque low.x86_64.cpu.HaveSha256 : Type
opaque low.x86_64.cpu.HaveAvx : Type
opaque low.x86_64.cpu.HaveAvx2 : Type
opaque low.x86_64.cpu.HaveSsse3 : Type
opaque low.x86_64.cpu.HaveSse41 : Type

/-- The token proving one of pyca/verified-garbage's one-pass
ChaCha20-Poly1305 pairs, AVX-512 IFMA or AVX2, runs here. -/
opaque low.x86_64.cpu.HaveVgChaCha20Poly1305 : Type

/-- The tokens proving pyca/verified-garbage's ML-KEM-768 encapsulation, and
its key generation and decapsulation, run here. -/
opaque low.x86_64.mlkem768_vg.Encaps : Type
opaque low.x86_64.mlkem768_vg.KeyPair : Type

/-- MD5's chaining state, which no proof covers. -/
opaque mid.md5.Md5State : Type

/-- A value its owner builds once and keeps, whose atomics Aeneas cannot
translate: `Rind.ReuseCache`'s quoted model. -/
abbrev low.generic.reuse_cache.ReuseCache := rind.reuseCache.ReuseCache

/-- The RFC 6979 generator an ECDSA signature draws its nonces from, whose output the
functional spec leaves out. -/
opaque high.hmac_drbg.Rfc6979 (H : Type _) (Clause0_Context : Type _) (Clause0_State : Type _) : Type

/-- An MD5 context, which no proof covers. -/
opaque mid.md5.Md5Context : Type

/-- The token proving the CPU has AES-NI, PCLMULQDQ, SSSE3, and SSE4.1. -/
opaque low.x86_64.cpu.HaveAesHardware : Type

/-- The token proving the CPU has AVX and MOVBE besides `HaveAesHardware`'s,
which Vale's AES-GCM needs. -/
opaque low.x86_64.cpu.HaveAvxMovbeForAesGcm : Type

/-- The token proving the CPU has VAES and VPCLMULQDQ for AES-GCM. -/
opaque low.x86_64.cpu.HaveVaesAvx2ForAesGcm : Type

/-- The token proving the CPU has AVX-512 for AES-GCM. -/
opaque low.x86_64.cpu.HaveAvx512ForAesGcm : Type

/-- The AVX-512 feature token for pyca/verified-garbage's AES-GCM. -/
opaque low.x86_64.cpu.HaveAvx512ForVgAesGcm : Type

/-- The token proving the CPU has VAES and AVX2 for pyca/verified-garbage's
AES-CTR. -/
opaque low.x86_64.cpu.HaveVaesForVgAesCtr : Type

/-- The token proving the CPU has VAES and AVX2 for rind's AES-CBC decryption. -/
opaque low.x86_64.cpu.HaveVaesForAesCbc : Type

/-- The AES keys and GHASH tables of the tiers no proof covers. -/
opaque low.x86_64.vpaes_x86_64.VpaesKey : Type
opaque low.x86_64.vpaes_x86_64.VpaesDecKey : Type
opaque low.x86_64.aes_nohw.NohwKey : Type
opaque low.x86_64.ghash_ssse3_x86_64.Ssse3Table : Type
opaque low.x86_64.ghash_nohw.NohwTable : Type
inductive low.x86_64.aes_gcm_vaes.Width where
  | Avx2 (token : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
  | Avx512 (token : low.x86_64.cpu.HaveAvx512ForAesGcm)

/-- The 16 consecutive blocks of the assembly table and its CPU token. -/
structure low.x86_64.aes_gcm_vaes.VaesKernel where
  htable : Fin 16 → BitVec 128
  width : low.x86_64.aes_gcm_vaes.Width

/-- pyca/verified-garbage's AES-GCM key context, which a key on Zen 5 makes on
its first long message, and the cell that holds it. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey : Type
structure low.x86_64.aes_gcm_vg.VgKey where
  ctx : BitVec 64 → BitVec 8
  rounds : Nat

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

/-- A header-protection key with its cipher's mask, as `Rind.X86_64.QuicDispatch` models it:
the key, since `Masker::new` builds every one with `C`'s own `mask`, which the
model calls directly. -/
@[reducible] def aead.quic.Masker (C : Type) : Type := C

/-- A hash's context functions, as `Rind.X86_64.DigestDispatch` models them:
nothing, since `Hashing::start` builds the only one, of `C`'s own
`HashContext` functions, which the model calls directly. -/
@[reducible] def high.digest.Ops (_C : Type) : Type := Unit

/-- An expanded AEAD key with its cipher's functions, as `Rind.X86_64.AeadDispatch`
models it: the key, since `Sealer::expand` builds every one with `C`'s own
`seal` and `open`, which the model calls directly. -/
@[reducible] def aead.Sealer (C : Type) : Type := C

/-- The token proving the CPU has AVX-512 F and VL, with what `HaveAvx2`
proves: what pyca/verified-garbage's AVX-512 VL ChaCha20 needs. -/
opaque low.x86_64.cpu.HaveAvx512Vl : Type

/-- The token proving the CPU has AVX-512 F, BW, VL, VBMI, and VBMI2, with
what `HaveAvx2` proves: what the eight-way ML-KEM sampler needs. -/
opaque low.x86_64.cpu.HaveAvx512ForMlKem : Type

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
@[reducible] def low.x86_64.chacha20.VgState : Type := Std.Array Std.U8 768#usize

end rind.x86_64
