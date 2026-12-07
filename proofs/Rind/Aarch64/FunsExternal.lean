module
public import Rind.RistrettoSelect
public import Aeneas
public import Rind.Xmd.Model
public import Rind.SumPasses
public import Rind.FrostSort
public import Rind.Aarch64.Types
public import Rind.Aarch64.Neon
public import Rind.Aarch64.PointSelectModel
public import Rind.Aarch64.AesGcmModel
public import Rind.Aarch64.ChaCha20NeonModel
public import Rind.Aarch64.Sha256x4Model
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The rind functions the aarch64 translation leaves opaque, beside those
`Rind.Aarch64.PointSelectModel`, `Rind.Aarch64.AesGcmModel`,
`Rind.Aarch64.ChaCha20NeonModel`, and `Rind.Aarch64.Sha256x4Model` model.
No proof assumes anything about them beyond the axioms
`Rind.Aarch64.Axioms` lists for each theorem and what each theorem takes
as a hypothesis. `Rind.Aarch64.RsaMont` states the Linux contract for
`bn_mul_mont`.
-/

namespace rind.aarch64

-- Aeneas supplies the conversion functions but omits these two trait records.
def core.convert.FromU64Bool : Aeneas.Std.core.convert.From U64 Bool :=
  ⟨fun b => ok (Aeneas.Std.core.convert.num.FromU64Bool.from b)⟩

def core.convert.FromU8Bool : Aeneas.Std.core.convert.From U8 Bool :=
  ⟨fun b => ok (Aeneas.Std.core.convert.num.FromU8Bool.from b)⟩

abbrev mid.edwards25519.merge_row := rind.ristretto.mergeRow

/-- Adapt the translation's XMD trait to the shared, quote-checked loop. The
three digest implementations write into a 64-byte buffer and return its prefix. -/
def xmdTraitOps {C : Type} (inst : mid.hash_to_curve.Xmd C) (B L : Usize) : rind.xmd.Ops C where
  blockSize := B.val
  digestSize := L.val
  new := inst.new
  update := fun c b =>
    let bytes := b.map (@UScalar.mk UScalarTy.U8)
    if h : bytes.length ≤ Usize.max then inst.update c (Slice.from bytes h) else fail .panic
  finish := fun c => do
    let buf ← inst.finish_into c (Array.repeat 64#usize 0#u8)
    ok ((buf.val.take L.val).map (·.bv))

def mid.hash_to_curve.expand_message_xmd {C : Type} (inst : mid.hash_to_curve.Xmd C)
    (msg : Slice (Slice U8)) (dst out : Slice U8) :
    Result ((core.result.Result Unit error.Error) × Slice U8) := do
  let b ← inst.BLOCK
  let l ← inst.OUTPUT
  let result ← rind.xmd.expandMessageXmd (xmdTraitOps inst b l)
    (msg.val.map (fun part => part.val.map (·.bv))) (dst.val.map (·.bv)) (out.val.map (·.bv))
  match result with
  | .wrongLength _ => ok (.Err .WrongLength, out)
  | .written bytes =>
    let dst := bytes.map (@UScalar.mk UScalarTy.U8)
    if h : dst.length ≤ Usize.max then ok (.Ok (), Slice.from dst h) else fail .panic


/-- `sum_passes`, through `Rind.SumPasses`'s quoted model of its loop, over the
caller's iterator and the translated `SumPass` instance. -/
def mid.sum_passes {S T2 P Sc T Sm : Type _} (SumPassInst : mid.SumPass S P Sc T Sm)
    (iterInst : core.iter.traits.iterator.Iterator T2 (P × Sc)) (terms : T2) : Result Sm :=
  rind.publicSum.Ops.sumPasses
    { next := iterInst.next, term := SumPassInst.term, carry := SumPassInst.carry,
      few := SumPassInst.few, pass := SumPassInst.pass } terms

/-- Whether a commitment's bytes hold an identifier: `Bytes::as_ref` panics
past the array, and `Commitments::split` short of the identifier's 32 bytes. -/
def high.frost.Commitments.holdsIdentifier (c : high.frost.Commitments) : Bool :=
  32 ≤ c.bytes.len.val ∧ c.bytes.len.val ≤ 98

/-- A commitment's identifier's place in `Identifier`'s order: its suite, then
the integer it encodes, little-endian on the edwards25519 suites. -/
def high.frost.Commitments.identifierKey (c : high.frost.Commitments) : Nat :=
  let bytes := (c.bytes.bytes.val.take 32).map (·.val)
  match c.suite with
  | .Ed25519Sha512 => rind.frostSort.littleEndian bytes
  | .Ristretto255Sha512 => 2 ^ 256 + rind.frostSort.littleEndian bytes
  | .P256Sha256 => 2 * 2 ^ 256 + rind.frostSort.littleEndian bytes.reverse

/-- `frost::sorted`, through `Rind.FrostSort`'s quoted model. -/
def high.frost.sorted (commitments : Slice high.frost.Commitments) :
    Result (core.result.Result (alloc.vec.Vec high.frost.Commitments) error.Error) := do
  let sorted ← rind.frostSort.sorted high.frost.Commitments.holdsIdentifier
    high.frost.Commitments.identifierKey commitments.val
  match sorted with
  | some l =>
    if h : l.length ≤ Usize.max then ok (.Ok (alloc.vec.Vec.from l h)) else fail .panic
  | none => ok (.Err (error.Error.KeyRejected error.KeyFormatError.DuplicateIdentifier))

/-! s2n-bignum's routines, transliterated to inline assembly. -/

opaque low.aarch64.mldsa_decompose_32.mldsa_decompose_32 :
  Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize × Array I32 256#usize)

opaque low.aarch64.mldsa_decompose_88.mldsa_decompose_88 :
  Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize × Array I32 256#usize)

opaque low.aarch64.mldsa_poly_use_hint_32.mldsa_poly_use_hint_32 :
  Array I32 256#usize → Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_poly_use_hint_88.mldsa_poly_use_hint_88 :
  Array I32 256#usize → Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4 :
  Array I32 256#usize → Array low.generic.mldsa_poly.MldsaPoly 4#usize →
    Array low.generic.mldsa_poly.MldsaPoly 4#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5 :
  Array I32 256#usize → Array low.generic.mldsa_poly.MldsaPoly 5#usize →
    Array low.generic.mldsa_poly.MldsaPoly 5#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7 :
  Array I32 256#usize → Array low.generic.mldsa_poly.MldsaPoly 7#usize →
    Array low.generic.mldsa_poly.MldsaPoly 7#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_ntt.mldsa_ntt :
  Array I32 256#usize → Array I32 144#usize → Array I32 384#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_intt.mldsa_intt :
  Array I32 256#usize → Array I32 384#usize → Array I32 160#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_pointwise.mldsa_pointwise :
  Array I32 256#usize → Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_caddq.mldsa_caddq : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_chknorm.mldsa_chknorm : Array I32 256#usize → U64 → Result U64

opaque low.aarch64.mldsa_polyz_unpack_17.mldsa_polyz_unpack_17 :
  Array I32 256#usize → Array U8 576#usize → Array U8 64#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_polyz_unpack_19.mldsa_polyz_unpack_19 :
  Array I32 256#usize → Array U8 640#usize → Array U8 64#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_rej_uniform_vartime.mldsa_rej_uniform_vartime :
  Array I32 256#usize → Slice U8 → Array U8 256#usize → Result (U64 × Array I32 256#usize)

opaque low.aarch64.mldsa_rej_uniform_eta2_vartime.mldsa_rej_uniform_eta2_vartime :
  Array I32 256#usize → Array U8 136#usize → Array I8 4096#usize → Result (U64 × Array I32 256#usize)

opaque low.aarch64.mldsa_rej_uniform_eta4_vartime.mldsa_rej_uniform_eta4_vartime :
  Array I32 256#usize → Array U8 272#usize → Array I8 4096#usize → Result (U64 × Array I32 256#usize)

/-! The portable multiply-accumulate, which ML-DSA's dispatch reaches for no
parameter set: their rows number 4, 5, or 7. -/

opaque low.generic.mldsa_poly.mldsa_pointwise_acc :
  Array I32 256#usize → Slice low.generic.mldsa_poly.MldsaPoly →
    Slice low.generic.mldsa_poly.MldsaPoly → Result (Array I32 256#usize)

/-- `u8::try_from(usize)`, which ML-DSA's context length takes, modelled as
Aeneas's library models `u32::try_from(usize)`. -/
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Usize) :
    Result (core.result.Result U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

/-- Which of ML-DSA's `Params` bounds on its three arrays is the one on `T`. -/
class mid.mldsa.Params.ByteArrayOf (Self PK SK Sig T : Type _) where
  /-- The bound on `T`. -/
  get : mid.mldsa.Params Self PK SK Sig → mid.util.ByteArray T

/-- The public key's bound. -/
instance mid.mldsa.Params.ByteArrayOf.publicKey {Self PK SK Sig : Type _} :
    mid.mldsa.Params.ByteArrayOf Self PK SK Sig PK := ⟨(·.utilByteArrayPublicKeyInst)⟩

/-- The private key's bound. -/
instance mid.mldsa.Params.ByteArrayOf.secretKey {Self PK SK Sig : Type _} :
    mid.mldsa.Params.ByteArrayOf Self PK SK Sig SK := ⟨(·.utilByteArraySecretKeyInst)⟩

/-- The signature's bound. -/
instance mid.mldsa.Params.ByteArrayOf.signature {Self PK SK Sig : Type _} :
    mid.mldsa.Params.ByteArrayOf Self PK SK Sig Sig := ⟨(·.utilByteArraySignatureInst)⟩

/-- ML-DSA's `Params` bound on the array of type `T`, by the name Aeneas gives
all three of its `ByteArray` bounds, which `admin/prove` renames apart in
`Types.lean`. Rust picks the bound by the array's type, and so does this:
the translation's functions take the three types as distinct variables, so
exactly one instance of `ByteArrayOf` applies to each use. See UPSTREAM.md,
"Aeneas emits duplicate trait-clause fields". -/
abbrev mid.mldsa.Params.utilByteArrayInst {Self PK SK Sig T : Type _}
    [b : mid.mldsa.Params.ByteArrayOf Self PK SK Sig T]
    (self : mid.mldsa.Params Self PK SK Sig) : mid.util.ByteArray T :=
  b.get self

/-- Which of SLH-DSA's `Params` bounds on its two arrays is the one on `T`. -/
class mid.slhdsa.Params.ByteArrayOf (Self PK SK T : Type _) where
  /-- The bound on `T`. -/
  get : mid.slhdsa.Params Self PK SK → mid.util.ByteArray T

/-- The public key's bound. -/
instance mid.slhdsa.Params.ByteArrayOf.publicKey {Self PK SK : Type _} :
    mid.slhdsa.Params.ByteArrayOf Self PK SK PK := ⟨(·.utilByteArrayPublicKeyInst)⟩

/-- The private key's bound. -/
instance mid.slhdsa.Params.ByteArrayOf.secretKey {Self PK SK : Type _} :
    mid.slhdsa.Params.ByteArrayOf Self PK SK SK := ⟨(·.utilByteArraySecretKeyInst)⟩

/-- SLH-DSA's `Params` bound on the array of type `T`, resolved by type as
ML-DSA's `mid.mldsa.Params.utilByteArrayInst` is. -/
abbrev mid.slhdsa.Params.utilByteArrayInst {Self PK SK T : Type _}
    [b : mid.slhdsa.Params.ByteArrayOf Self PK SK T]
    (self : mid.slhdsa.Params Self PK SK) : mid.util.ByteArray T :=
  b.get self

/-- ML-KEM's sampler's table, too long a literal for Lean to elaborate, which
ML-DSA's bounded samplers also take: `admin/prove` checks its text is
s2n-bignum's. -/
opaque low.aarch64.mlkem.MLKEM_REJ_UNIFORM_TABLE : Result (Array I8 4096#usize)

opaque low.aarch64.curve25519_x25519base.curve25519_x25519base
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.aarch64.curve25519_x25519.curve25519_x25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600
  : Array Std.U64 25#usize → Array Std.U64 24#usize → Result (Array Std.U64 25#usize)

opaque low.aarch64.sha3_keccak_f1600_alt.sha3_keccak_f1600
  : Array Std.U64 25#usize → Array Std.U64 24#usize → Result (Array Std.U64 25#usize)

opaque low.aarch64.sha3_keccak_f1600_alt2.sha3_keccak_f1600
  : Array Std.U64 25#usize → Array Std.U64 24#usize → Result (Array Std.U64 25#usize)

opaque low.aarch64.sha3_keccak2_f1600.sha3_keccak2_f1600
  : Array (Array Std.U64 25#usize) 2#usize → Array Std.U64 24#usize →
    Result (Array (Array Std.U64 25#usize) 2#usize)

opaque low.aarch64.sha3_keccak4_f1600.sha3_keccak4_f1600
  : Array (Array Std.U64 25#usize) 4#usize → Array Std.U64 24#usize →
    Result (Array (Array Std.U64 25#usize) 4#usize)

opaque low.aarch64.sha3_keccak4_f1600_alt.sha3_keccak4_f1600
  : Array (Array Std.U64 25#usize) 4#usize → Array Std.U64 24#usize →
    Result (Array (Array Std.U64 25#usize) 4#usize)

opaque low.aarch64.bignum_modsub.bignum_modsub :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_add_p521.bignum_add_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_inv_p521.bignum_inv_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_neg_p521.bignum_neg_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_mod_n521.bignum_mod_n521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_mul_p521.bignum_mul_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_sqr_p521.bignum_sqr_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.p521_jadd.p521_jadd :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.aarch64.p521_jdouble.p521_jdouble :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.aarch64.bignum_eq.bignum_eq
  : Slice Std.U64 → Slice Std.U64 → Result Bool

opaque low.aarch64.bignum_tomont_p256.bignum_tomont_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_demont_p256.bignum_demont_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_add_p256.bignum_add_p256
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_montmul_p256.bignum_montmul_p256
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_montsqr_p256.bignum_montsqr_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_mod_n256.bignum_mod_n256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.p256_scalarmul.p256_scalarmul
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Array Std.U64 8#usize →
    Result (Array Std.U64 8#usize)

opaque low.aarch64.p256_scalarmulbase.p256_scalarmulbase
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Array (Array Std.U64
    256#usize) 43#usize → Result (Array Std.U64 8#usize)

opaque low.aarch64.bignum_inv_p256.bignum_inv_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_neg_p256.bignum_neg_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.p256_montjadd.p256_montjadd
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 12#usize →
    Result (Array Std.U64 12#usize)

opaque low.aarch64.p256_montjdouble.p256_montjdouble
  : Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64 12#usize)

opaque low.aarch64.p256_montjmixadd.p256_montjmixadd
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 8#usize →
    Result (Array Std.U64 12#usize)

opaque low.aarch64.bignum_modadd.bignum_modadd
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.aarch64.bignum_montmul.bignum_montmul
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.aarch64.bignum_montsqr.bignum_montsqr
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_demont.bignum_demont
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_modinv.bignum_modinv
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result ((Slice Std.U64) × (Slice Std.U64))

/-! P-256's key generation, which draws through a `dyn RandomSource`:
`Rind.Aarch64.P256Dispatch` models it. -/

opaque mid.p256.PrivateKey.new_random
  : Result (core.result.Result mid.p256.PrivateKey error.Error)

/-! aws-lc's SHA-512 routines, behind their Rust wrappers. -/

opaque low.aarch64.sha512.compress_hw
  :
  low.aarch64.cpu.HaveSha3 → Array Std.U64 8#usize → Slice Std.U8 → Result
    (Array Std.U64 8#usize)

opaque low.aarch64.sha512.compress_nohw
  : Array Std.U64 8#usize → Slice Std.U8 → Result (Array Std.U64 8#usize)

/-! s2n-bignum's Ed25519 routines, transliterated to inline assembly. -/

opaque low.aarch64.edwards25519_decode.edwards25519_decode
  :
  Array Std.U64 8#usize → Array Std.U8 32#usize → Result (Bool × (Array
    Std.U64 8#usize))

opaque low.aarch64.edwards25519_scalarmulbase.edwards25519_scalarmulbase
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Result (Array Std.U64
    8#usize)

opaque low.aarch64.bignum_madd_n25519.bignum_madd_n25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_add_p25519.bignum_add_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_sub_p25519.bignum_sub_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_sqr_p25519.bignum_sqr_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_invsqrt_p25519.bignum_invsqrt_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Std.U64 × Array Std.U64 4#usize)

opaque low.aarch64.bignum_mod_n25519.bignum_mod_n25519
  : Array Std.U64 4#usize → Slice Std.U64 → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_neg_p25519.bignum_neg_p25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.aarch64.bignum_cmp_lt.bignum_cmp_lt
  : Slice Std.U64 → Slice Std.U64 → Result Std.U64

/-! The point routines and field product Ed25519 verification's half-size
check runs. Wide cores run these `_alt` routines, which the aarch64
verification proof composes; `low::aarch64::wide_mux` names them below. -/

opaque low.aarch64.bignum_mul_p25519.bignum_mul_p25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.aarch64.edwards25519_epadd.edwards25519_epadd
  :
  Array Std.U64 16#usize → Array Std.U64 16#usize → Array Std.U64 16#usize
    → Result (Array Std.U64 16#usize)

opaque low.aarch64.edwards25519_epdouble.edwards25519_epdouble
  :
  Array Std.U64 16#usize → Array Std.U64 12#usize → Result (Array Std.U64
    16#usize)

opaque low.aarch64.edwards25519_pdouble.edwards25519_pdouble
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64
    12#usize)

/-! P-256's ECDSA key generation, which the signing theorems model, and its
PKCS#8 OID, which none states. -/

opaque high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p256.StaticPrivateKey error.Error) × T0)

/-! The HMAC-DRBG an ECDSA signature draws its nonces from. -/

opaque high.hmac_drbg.HmacDrbg.new
  {H : Type _} {Clause0_Context : Type _} {Clause0_State : Type _}
  (hashHashInst : high.hash.Hash H Clause0_Context Clause0_State) :
  Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
    Result (high.hmac_drbg.HmacDrbg H Clause0_Context Clause0_State)

opaque high.hmac_drbg.HmacDrbg.Insts.RindMidRngRandomSource.fill
  {H : Type _} {Clause0_Context : Type _} {Clause0_State : Type _}
  (hashHashInst : high.hash.Hash H Clause0_Context Clause0_State) :
  high.hmac_drbg.HmacDrbg H Clause0_Context Clause0_State → Slice Std.U8 →
    Result ((core.result.Result Unit error.Error) × (high.hmac_drbg.HmacDrbg H
    Clause0_Context Clause0_State) × (Slice Std.U8))

/-! The verifying key's caches of P, ..., 15P and 17P, ..., 31P, which ECDSA
verification's theorems take what they need of as a hypothesis. -/

opaque low.generic.reuse_cache.ReuseCache.new
  {T : Type _} (coredefaultDefaultInst : core.default.Default T) :
  Result (low.generic.reuse_cache.ReuseCache T)

opaque low.generic.reuse_cache.ReuseCache.get_or_build_now
  {T : Type _} {T1 : Type _} (coremarkerCopyInst : core.marker.Copy T)
  (coredefaultDefaultInst : core.default.Default T)
  (coreopsfunctionFnOnceT1TupleTInst : core.ops.function.FnOnce T1 Unit T) :
  low.generic.reuse_cache.ReuseCache T → T1 → Result T

opaque low.generic.reuse_cache.ReuseCache.get_or_build
  {T : Type _} {T1 : Type _} (coredefaultDefaultInst : core.default.Default T)
  (coreopsfunctionFnOnceT1TupleTInst : core.ops.function.FnOnce T1 Unit T) :
  low.generic.reuse_cache.ReuseCache T → T1 → Result (Option T)

opaque low.generic.reuse_cache.ReuseCache.Insts.CoreCloneClone.clone
  {T : Type _} (coremarkerCopyInst : core.marker.Copy T)
  (coredefaultDefaultInst : core.default.Default T) :
  low.generic.reuse_cache.ReuseCache T → Result
    (low.generic.reuse_cache.ReuseCache T)

/-! The wipe a drop runs, which no theorem calls. -/

opaque low.generic.zeroise.zeroise
  {T : Type _} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  Slice T → Result (Slice T)

/-- Wiping a value, which no proof observes: the translation ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T

/-- `ZeroableRef::new`, as `Rind.Aarch64.Dispatch` models a `ZeroableRef`: its
value. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

/-- `ZeroableRef::get`, which panics only on a wiped value, and only a drop
wipes one: its value. -/
def low.generic.zeroise.ZeroableRef.get {T : Type} (r : low.generic.zeroise.ZeroableRef T) :
    Result T :=
  ok r

/-! The entry guard, the data-independent timing guard, and CPU dispatch,
which read no input. -/

opaque low.mcdt.Mcdt.enter : Result low.mcdt.Mcdt

opaque low.entry.Entry.new_secret : Result low.entry.Entry

opaque low.entry.Entry.new_public : Result low.entry.Entry

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit

/-- Whether a secret entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_secret_held : Result Unit

opaque low.aarch64.cpu.HaveSha3.check : Result (Option low.aarch64.cpu.HaveSha3)

opaque low.aarch64.cpu.HaveSha3.check_fast : Result (Option low.aarch64.cpu.HaveSha3)

opaque low.aarch64.cpu.HaveSha3.Insts.CoreCloneClone.clone
  : low.aarch64.cpu.HaveSha3 → Result low.aarch64.cpu.HaveSha3

/-- Whether single-state Keccak-f runs `_alt2`, from `MIDR_EL1`. -/
opaque low.aarch64.cpu.keccak_alt2 : Result Bool

opaque low.aarch64.cpu.HaveCryptoExt.check : Result (Option low.aarch64.cpu.HaveCryptoExt)

/-! SHA-1's block function, whose contract `Rind.Aarch64.ShaBlocks` states as a
hypothesis. It picks between aws-lc's routines by the CPU through raw
pointers, which Aeneas cannot translate. -/

opaque low.aarch64.sha1.sha1_compress_blocks
  : Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

/-! aws-lc's SHA-256 routines, behind their Rust wrappers. `Rind.Aarch64.Sha256Hw`
states the first's contract, rind's HOL Light proof's theorem. -/

opaque low.aarch64.sha256.compress_hw
  :
  low.aarch64.cpu.HaveCryptoExt → Array Std.U32 8#usize → Slice Std.U8 → Result
    (Array Std.U32 8#usize)

opaque low.aarch64.sha256.compress_nohw
  : Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

/-! aws-lc's `bn_mul_mont`, behind its Rust wrapper, whose contract
`Rind.Aarch64.RsaMont` states as rind's HOL Light proof's theorem. -/

opaque low.aarch64.mont.mul_mont
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Std.U64 → Result (Slice Std.U64)

/-! Whether the core multiplies wide, which `low::aarch64::cpu` reads once
from `MIDR_EL1`, and the Karatsuba products and 8n reduction that
`mont_mul` and `mont_sqr` run instead of `bn_mul_mont` at 16 and 32 words
on a narrow multiplier (Cortex-A72, Cortex-A76, and Neoverse N1). No proof
assumes anything about the Karatsuba paths yet: `Rind.Aarch64.RsaMont`'s
theorems take a wide multiplier. -/

opaque low.aarch64.cpu.wide_multiplier : Result Bool

opaque low.aarch64.mont.karatsuba_mul
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.mont.karatsuba_mul_32
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.mont.karatsuba_sqr
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.mont.karatsuba_sqr_32
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Std.U64 → Result (Slice Std.U64)

/-! P-384's s2n-bignum routines, its table select, and `bignum_mux`. -/

opaque low.aarch64.bignum_add_p384.bignum_add_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.aarch64.bignum_demont_p384.bignum_demont_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.bignum_inv_p384.bignum_inv_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.bignum_montmul_p384.bignum_montmul_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.aarch64.bignum_montsqr_p384.bignum_montsqr_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.bignum_mux.bignum_mux
  :
  Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result
    (Slice Std.U64)

opaque low.aarch64.bignum_neg_p384.bignum_neg_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.bignum_tomont_p384.bignum_tomont_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.p384_montjdouble.p384_montjdouble
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Result (Array Std.U64
    18#usize)

opaque low.aarch64.p384_montjmixadd.p384_montjmixadd
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 18#usize)

/-! Whether the CPU runs pyca/verified-garbage's P-384 `d·G`, for key
generation and ECDSA's nonces, and its ECDSA verification, which read no
input, and its routines behind their Rust wrappers, whose contracts
`Rind.Aarch64.VgP384` states. -/

opaque low.aarch64.p384_vg.MulBase.check
  : Result (Option low.aarch64.p384_vg.MulBase)

opaque low.aarch64.p384_vg.MulBase.public_key
  : low.aarch64.p384_vg.MulBase → Array Std.U8 48#usize →
    Result (Option (Array Std.U8 97#usize))

opaque low.aarch64.p384_vg.Verify.check
  : Result (Option low.aarch64.p384_vg.Verify)

opaque low.aarch64.p384_vg.Verify.ecdsa_verify
  :
  low.aarch64.p384_vg.Verify → Array Std.U8 97#usize → Array Std.U8 48#usize →
    Array Std.U8 96#usize → Result Bool

opaque low.aarch64.p384_montjscalarmul.p384_montjscalarmul
  :
  Array Std.U64 18#usize → Array Std.U64 6#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

opaque low.aarch64.bignum_mod_n384.bignum_mod_n384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.p384_montjadd.p384_montjadd
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

/-- P-384's ECDSA key generation, which the signing theorems model. -/
opaque high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p384.StaticPrivateKey error.Error) × T0)

/-! Whether the CPU runs pyca/verified-garbage's P-256, which reads no input,
and its routines behind their Rust wrappers, whose contracts
`Rind.Aarch64.VgP256` states. -/

opaque low.aarch64.p256_vg.P256.check : Result (Option low.aarch64.p256_vg.P256)

opaque low.aarch64.p256_vg.P256.check_public_key : Result (Option low.aarch64.p256_vg.P256)

opaque low.aarch64.p256_vg.P256.public_key
  : low.aarch64.p256_vg.P256 → Array Std.U8 32#usize → Result (Option (Array Std.U8 65#usize))

opaque low.aarch64.p256_vg.P256.ecdh
  :
  low.aarch64.p256_vg.P256 → Array Std.U8 32#usize → Array Std.U8 65#usize → Result (Option
    (Array Std.U8 32#usize))

opaque low.aarch64.p256_vg.P256.verify
  :
  low.aarch64.p256_vg.P256 → Array Std.U8 65#usize → Array Std.U8 32#usize → Array Std.U8
    64#usize → Result Bool

/-! The other curves, which X25519's and P-256's results never depend on. -/

opaque mid.p521.PrivateKey.new_random
  : Result (core.result.Result mid.p521.PrivateKey error.Error)

opaque mid.p384.PrivateKey.new_random
  : Result (core.result.Result mid.p384.PrivateKey error.Error)

/-! P-521's scalar drawn from the system's random source through a
`dyn RandomSource`, which its protocols' theorems take as an input. -/

opaque mid.p521.Scalar.random : Result (core.result.Result mid.p521.Scalar error.Error)

/-! P-521's scalar multiplications, which stay opaque until the P-521 proofs
cover them: by the generator through its comb table, by a point through
s2n-bignum's `p521_jscalarmul`, and the public twin multiplication. -/

opaque mid.p521.JacobianPoint.base_multiply : mid.p521.Scalar → Result mid.p521.JacobianPoint

opaque mid.p521.JacobianPoint.multiply
  : mid.p521.Scalar → mid.p521.AffinePoint → Result mid.p521.JacobianPoint

opaque mid.p521.JacobianPoint.public_twin_multiply
  : mid.p521.Scalar → mid.p521.Scalar → Slice (Array mid.p521.AffinePoint 8#usize) →
    Result mid.p521.JacobianPoint

opaque mid.p521.PrivateKey.public_key_uncompressed
  : mid.p521.PrivateKey → Result (Array Std.U8 133#usize)

opaque mid.p521.PrivateKey.diffie_hellman
  :
  mid.p521.PrivateKey → mid.p521.PublicKey → Result (core.result.Result
    mid.p521.SharedSecret error.Error)

opaque mid.p521.PublicKey.from_x962_uncompressed
  : Slice Std.U8 → Result (core.result.Result mid.p521.PublicKey error.Error)

/-! NEON's AES, which CPUs without the crypto extension run, and which no proof covers. -/

opaque low.aarch64.vpaes_armv8.VpaesKey.new
  : Slice Std.U8 → Result low.aarch64.vpaes_armv8.VpaesKey

opaque low.aarch64.vpaes_armv8.VpaesKey.Insts.CoreCloneClone.clone
  : low.aarch64.vpaes_armv8.VpaesKey → Result low.aarch64.vpaes_armv8.VpaesKey

opaque low.aarch64.vpaes_armv8.VpaesKey.encrypt_block
  : low.aarch64.vpaes_armv8.VpaesKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.aarch64.vpaes_armv8.VpaesDecKey.new
  : Slice Std.U8 → Result low.aarch64.vpaes_armv8.VpaesDecKey

opaque low.aarch64.vpaes_armv8.VpaesDecKey.decrypt_block
  : low.aarch64.vpaes_armv8.VpaesDecKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.aarch64.vpaes_armv8.VpaesKey.ctr32
  : low.aarch64.vpaes_armv8.VpaesKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.aarch64.vpaes_armv8.VpaesKey.cbc_encrypt
  : low.aarch64.vpaes_armv8.VpaesKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.aarch64.vpaes_armv8.VpaesDecKey.cbc_decrypt
  : low.aarch64.vpaes_armv8.VpaesDecKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

/-! AES-CBC's chained `AESE`, in inline assembly so that its destination is
the chaining register: modelled by hand as `vaeseq_u8` of its operands, the
`AESE` it runs, which `Rind.Aarch64.Neon` models and `admin/neon-vectors.rs`
tests. -/

def low.aarch64.aes_cbc.aese_chained (y b : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  core.core_arch.arm_shared.neon.generated.vaeseq_u8 y b

/-! s2n-bignum's ML-KEM polynomial routines, whose contracts
`Rind.Aarch64.MlKemRoutines` states: the NTTs, mulcache, and sampler take the
tables the translated wrappers in `low::aarch64::mlkem` pass, and the rest
are called directly. mlkem-native's NEON ciphertext compression follows,
behind wrappers that take only the destination and polynomial, except
`mlkem_compress_d5`'s, which also passes its table itself. -/

opaque low.aarch64.mlkem_ntt.mlkem_ntt
  : low.generic.mlkem.MlkemPoly → Array Std.I16 80#usize → Array Std.I16 384#usize →
    Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem_intt.mlkem_intt
  : low.generic.mlkem.MlkemPoly → Array Std.I16 80#usize → Array Std.I16 384#usize →
    Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem_mulcache_compute.mlkem_mulcache_compute
  : low.generic.mlkem.MlkemMulCache → low.generic.mlkem.MlkemPoly → Array Std.I16 128#usize →
    Array Std.I16 128#usize → Result low.generic.mlkem.MlkemMulCache

/-- The sampler behind its wrapper, which passes rind's table, too long a
literal for Lean to elaborate: `admin/prove` checks the table's text is
s2n-bignum's, and that the wrapper is this one, which passes it:

```rust
pub(crate) fn mlkem_rej_uniform_vartime(r: &mut MlkemPoly, input: &[u8]) -> u64 {
    super::mlkem_rej_uniform_vartime::mlkem_rej_uniform_vartime(r, input, &MLKEM_REJ_UNIFORM_TABLE)
}

```
-/
opaque low.aarch64.mlkem.mlkem_rej_uniform_vartime
  : low.generic.mlkem.MlkemPoly → Slice Std.U8 → Result (Std.U64 × low.generic.mlkem.MlkemPoly)

opaque low.aarch64.mlkem_basemul_k2.mlkem_basemul_k2
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 2#usize →
    Array low.generic.mlkem.MlkemPoly 2#usize → Array low.generic.mlkem.MlkemMulCache 2#usize → Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem_basemul_k3.mlkem_basemul_k3
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 3#usize →
    Array low.generic.mlkem.MlkemPoly 3#usize → Array low.generic.mlkem.MlkemMulCache 3#usize → Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem_basemul_k4.mlkem_basemul_k4
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 4#usize →
    Array low.generic.mlkem.MlkemPoly 4#usize → Array low.generic.mlkem.MlkemMulCache 4#usize → Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem_reduce.mlkem_reduce
  : low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem_tobytes.mlkem_tobytes
  : Array Std.U8 384#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 384#usize)

opaque low.aarch64.mlkem_tomont.mlkem_tomont
  : low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemPoly

opaque low.aarch64.mlkem.mlkem_compress_d4
  : Array Std.U8 128#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 128#usize)

opaque low.aarch64.mlkem.mlkem_compress_d5
  : Array Std.U8 160#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 160#usize)

opaque low.aarch64.mlkem.mlkem_compress_d10
  : Array Std.U8 320#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 320#usize)

opaque low.aarch64.mlkem.mlkem_compress_d11
  : Array Std.U8 352#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 352#usize)

/-! pyca/verified-garbage's ML-KEM-768 routines, behind their Rust wrappers,
whose contracts `Rind.Aarch64.VgMlKem` states, and the check for the SHA-3
instructions encapsulation needs. -/

opaque low.aarch64.mlkem768_vg.Encaps.check : Result (Option low.aarch64.mlkem768_vg.Encaps)

/-- VG's key generation and decapsulation, which never run on aarch64: the
token proving they do is an empty enum, which `check` never returns. -/
def low.generic.mlkem768_vg.KeyPair.check : Result (Option low.generic.mlkem768_vg.KeyPair) :=
  Std.Result.ok none

def low.generic.mlkem768_vg.KeyPair.keygen (k : low.generic.mlkem768_vg.KeyPair)
    (_ : Array Std.U8 64#usize) : Result (Option (Array Std.U8 2400#usize)) :=
  nomatch k

def low.generic.mlkem768_vg.KeyPair.decaps (k : low.generic.mlkem768_vg.KeyPair)
    (_ : Array Std.U8 2400#usize) (_ : Array Std.U8 1088#usize) :
    Result (Option (Array Std.U8 32#usize)) :=
  nomatch k

opaque low.aarch64.mlkem768_vg.Encaps.check_ek
  : low.aarch64.mlkem768_vg.Encaps → Array Std.U8 1184#usize → Result Bool

opaque low.aarch64.mlkem768_vg.Encaps.encaps
  :
  low.aarch64.mlkem768_vg.Encaps → Array Std.U8 1184#usize → Option (Array
    Std.U8 32#usize) → Array Std.U8 32#usize → Result (Option ((Array
    Std.U8 32#usize) × (Array Std.U8 1088#usize)))

/-- pyca/verified-garbage's PBKDF2 routines, behind their Rust wrapper,
`Pbkdf2::derive`, whose contracts `Rind.Aarch64.VgPbkdf2` states. The
iteration count is the `u32` its `NonZeroU32` holds. -/
opaque low.aarch64.pbkdf2_vg.Pbkdf2.derive
  : low.aarch64.pbkdf2_vg.Pbkdf2 → Slice Std.U8 → Slice Std.U8 → Std.U32 → Slice Std.U8 →
    Result (Slice Std.U8)
/-! ChaCha20-Poly1305's one pass: pyca/verified-garbage's SVE2 and NEON
routines, behind one wrapper each, whose contracts
`Rind.Aarch64.VgChaCha20Poly1305` restates, and rind's copy of aws-lc's NEON
routines, whose Lean proofs `Rind.Aarch64.ChaCha20Poly1305` restates. -/

opaque low.aarch64.cpu.HaveSve2.check : Result (Option low.aarch64.cpu.HaveSve2)

opaque low.aarch64.chacha20poly1305.seal_sve2
  : low.aarch64.cpu.HaveSve2 → Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize →
    Slice Std.U8 → Slice Std.U8 → Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.open_sve2
  : low.aarch64.cpu.HaveSve2 → Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize →
    Slice Std.U8 → Slice Std.U8 → Std.Array Std.U8 16#usize → Result (Bool × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.seal_neon
  : Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.open_neon
  : Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Std.Array Std.U8 16#usize → Result (Bool × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.seal_aws_lc
  : Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.open_aws_lc
  : Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

/-! `cipher::ChaCha20`'s pyca/verified-garbage routines, behind one wrapper
each, whose contracts `Rind.Aarch64.VgChaCha20` restates. -/

opaque low.aarch64.chacha20.VgState.uninit : Result low.aarch64.chacha20.VgState

opaque low.aarch64.chacha20.VgState.init
  : low.aarch64.chacha20.VgState → Std.Array Std.U32 8#usize → Std.Array Std.U32 4#usize →
    Result low.aarch64.chacha20.VgState

opaque low.aarch64.chacha20.VgState.apply_neon
  : low.aarch64.chacha20.VgState → Slice Std.U8 →
    Result (Std.U32 × low.aarch64.chacha20.VgState × (Slice Std.U8))

opaque low.aarch64.chacha20.VgState.apply_sve2
  : low.aarch64.chacha20.VgState → low.aarch64.cpu.HaveSve2 → Slice Std.U8 →
    Result (Std.U32 × low.aarch64.chacha20.VgState × (Slice Std.U8))

/-! MD5, which no proof covers. -/

opaque mid.md5.Md5State.new : Result mid.md5.Md5State

opaque mid.md5.Md5State.finish_with
  : mid.md5.Md5State → Slice Std.U8 → Result (Array Std.U8 16#usize)

opaque mid.md5.Md5Context.new : Result mid.md5.Md5Context

opaque mid.md5.Md5Context.update : mid.md5.Md5Context → Slice Std.U8 → Result mid.md5.Md5Context

opaque mid.md5.Md5Context.finish : mid.md5.Md5Context → Result (Array Std.U8 16#usize)

opaque mid.md5.Md5Context.Insts.CoreCloneClone.clone : mid.md5.Md5Context → Result mid.md5.Md5Context

/-! Agreement key encodings, and loading on the curves no theorem loads a key
on, whose DER no proof covers. -/

opaque high.agreement.x25519_from_pkcs8
  : high.agreement.Algorithm → Slice Std.U8 →
    Result (core.result.Result (mid.x25519.PrivateKey × high.agreement.PublicKey) error.Error)

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.x25519.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.x25519.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p256.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.p256.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p384.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.p384.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p521.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.p521.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.load
  : high.agreement.Algorithm → high.agreement.Source →
    Result (core.result.Result (mid.p521.PrivateKey × high.agreement.PublicKey) error.Error)

/-! The constant-time compares behind `low::generic::ct_equal`, whose inline
assembly `Rind.Aarch64.CtEqual` states HOL Light's theorems about. -/

opaque low.aarch64.cpu.ct_compare_16
  : Array Std.U8 16#usize → Array Std.U8 16#usize → Result Std.Usize

opaque low.aarch64.cpu.ct_compare_bytes : Slice Std.U8 → Slice Std.U8 → Result Std.U8


/-! Curve routines `low::aarch64::wide_mux` also exports that nothing above
names. The translation leaves `crate::low` opaque, so each is named here for
the abbrev below; the others are declared above. The type is the one Aeneas
gives the Rust signature: a `&mut` buffer is an argument and the result, and a
returned word is the result's first component. -/

opaque low.aarch64.p521_jmixadd.p521_jmixadd :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 18#usize → Result (Array Std.U64 27#usize)

opaque low.aarch64.p521_jscalarmul.p521_jscalarmul
  :
  Array Std.U64 27#usize → Array Std.U64 9#usize → Array Std.U64 27#usize →
    Result (Array Std.U64 27#usize)

/-! `low::aarch64::wide_mux` picks each routine's `_alt` or narrow schedule by
the core's multiplier, which the translation cannot see. This model is the
wide schedule: each mux name is the `_alt` function. The narrow schedules are
outside this claim. -/

abbrev low.aarch64.wide_mux.bignum_invsqrt_p25519 := @low.aarch64.bignum_invsqrt_p25519.bignum_invsqrt_p25519
abbrev low.aarch64.wide_mux.bignum_madd_n25519 := @low.aarch64.bignum_madd_n25519.bignum_madd_n25519
abbrev low.aarch64.wide_mux.bignum_mul_p25519 := @low.aarch64.bignum_mul_p25519.bignum_mul_p25519
abbrev low.aarch64.wide_mux.bignum_sqr_p25519 := @low.aarch64.bignum_sqr_p25519.bignum_sqr_p25519
abbrev low.aarch64.wide_mux.curve25519_x25519 := @low.aarch64.curve25519_x25519.curve25519_x25519
abbrev low.aarch64.wide_mux.curve25519_x25519base := @low.aarch64.curve25519_x25519base.curve25519_x25519base
abbrev low.aarch64.wide_mux.edwards25519_decode := @low.aarch64.edwards25519_decode.edwards25519_decode
abbrev low.aarch64.wide_mux.edwards25519_epadd := @low.aarch64.edwards25519_epadd.edwards25519_epadd
abbrev low.aarch64.wide_mux.edwards25519_epdouble := @low.aarch64.edwards25519_epdouble.edwards25519_epdouble
abbrev low.aarch64.wide_mux.edwards25519_pdouble := @low.aarch64.edwards25519_pdouble.edwards25519_pdouble
abbrev low.aarch64.wide_mux.edwards25519_scalarmulbase := @low.aarch64.edwards25519_scalarmulbase.edwards25519_scalarmulbase
abbrev low.aarch64.wide_mux.p256_montjmixadd := @low.aarch64.p256_montjmixadd.p256_montjmixadd
abbrev low.aarch64.wide_mux.p256_scalarmul := @low.aarch64.p256_scalarmul.p256_scalarmul
abbrev low.aarch64.wide_mux.p256_scalarmulbase := @low.aarch64.p256_scalarmulbase.p256_scalarmulbase
abbrev low.aarch64.wide_mux.p384_montjmixadd := @low.aarch64.p384_montjmixadd.p384_montjmixadd
abbrev low.aarch64.wide_mux.p384_montjscalarmul := @low.aarch64.p384_montjscalarmul.p384_montjscalarmul
abbrev low.aarch64.wide_mux.p521_jadd := @low.aarch64.p521_jadd.p521_jadd
abbrev low.aarch64.wide_mux.p521_jdouble := @low.aarch64.p521_jdouble.p521_jdouble
abbrev low.aarch64.wide_mux.p521_jmixadd := @low.aarch64.p521_jmixadd.p521_jmixadd
abbrev low.aarch64.wide_mux.p521_jscalarmul := @low.aarch64.p521_jscalarmul.p521_jscalarmul

/-! aws-lc's NEON GHASH table. -/

opaque low.aarch64.ghash_neon_armv8.NeonTable.new
  : Array Std.U8 16#usize → Result low.aarch64.ghash_neon_armv8.NeonTable

opaque low.aarch64.ghash_neon_armv8.NeonTable.Insts.CoreCloneClone.clone
  : low.aarch64.ghash_neon_armv8.NeonTable → Result low.aarch64.ghash_neon_armv8.NeonTable

/-! pyca/verified-garbage's AES-192-GCM on cores without SHA-3, whose cell
`Rind.Aarch64.VgAesGcm`'s axioms give their results. -/

/-- The empty cell for VG's key context. -/
opaque low.aarch64.aes_gcm_vg.LazyVgKey.new
  : low.aarch64.cpu.HaveCryptoExt → Result low.aarch64.aes_gcm_vg.LazyVgKey

/-- A copy of the cell, holding its own copy of VG's context if one was made. -/
opaque low.aarch64.aes_gcm_vg.LazyVgKey.Insts.CoreCloneClone.clone
  : low.aarch64.aes_gcm_vg.LazyVgKey → Result low.aarch64.aes_gcm_vg.LazyVgKey

/-- Wiping and freeing VG's context, which no proof observes. -/
opaque low.aarch64.aes_gcm_vg.LazyVgKey.wipe
  : low.aarch64.aes_gcm_vg.LazyVgKey → Result low.aarch64.aes_gcm_vg.LazyVgKey

opaque low.aarch64.aes_gcm_vg.LazyVgKey.get
  : low.aarch64.aes_gcm_vg.LazyVgKey → low.aarch64.aes.AesKey192 →
    Result low.aarch64.aes_gcm_vg.VgKey

opaque low.aarch64.aes_gcm_vg.VgKey.seal
  : low.aarch64.aes_gcm_vg.VgKey → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.aarch64.aes_gcm_vg.VgKey.open
  : low.aarch64.aes_gcm_vg.VgKey → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Std.Array Std.U8 16#usize → Result (Bool × (Slice Std.U8))

/-- x86_64's AVX-512 IFMA X25519 and Ed25519, which no aarch64 CPU runs, and
which the proofs here take as not running. -/
opaque low.aarch64.curve25519_ifma.Curve25519Ifma.check : Result (Option low.aarch64.curve25519_ifma.Curve25519Ifma)

opaque low.aarch64.curve25519_ifma.Curve25519Ifma.ed25519_key_pair
  : low.aarch64.curve25519_ifma.Curve25519Ifma → Array Std.U8 32#usize → Result (Array Std.U8 64#usize × Array Std.U8 32#usize)

opaque low.aarch64.curve25519_ifma.Curve25519Ifma.ed25519_sign
  : low.aarch64.curve25519_ifma.Curve25519Ifma → Array Std.U8 64#usize → Array Std.U8 32#usize → Slice Std.U8 →
    Result (Array Std.U8 64#usize)

opaque low.aarch64.curve25519_ifma.Curve25519Ifma.ed25519_verify
  : low.aarch64.curve25519_ifma.Curve25519Ifma → Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Result Bool

opaque low.aarch64.curve25519_ifma.Curve25519Ifma.Insts.CoreCloneClone.clone : low.aarch64.curve25519_ifma.Curve25519Ifma → Result low.aarch64.curve25519_ifma.Curve25519Ifma

/-- x86_64's AVX-IFMA X25519 and Ed25519 verification, which no aarch64 CPU
runs, and which the proofs here take as not running. -/
opaque low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check : Result (Option low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma)

opaque low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.ed25519_verify
  : low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma → Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Result Bool

opaque low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.Insts.CoreCloneClone.clone : low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma → Result low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma

/-- `high::ecdsa::der_to_fixed`, DER ECDSA signatures' decoding, which every
target runs as the same Rust and so translates once, in `Rind.Der`, where
`Rind.Der.EcdsaSig` proves it. -/
def high.ecdsa.der_to_fixed : Slice Std.U8 → Slice Std.U8 → Result (Bool × Slice Std.U8) :=
  rind.der.high.ecdsa.der_to_fixed

/-! DER key containers' decoding, which every target runs as the same Rust
and so translates once, in `Rind.Der`, where `Rind.Der.Keys` proves it, as
`der_to_fixed` is. Its types are that translation's of the same Rust:
an `ObjectId` and a `Decoded` hold the same fields, and its errors are the
same enums, mapped variant to variant. `C::oid()` clones the curve's OID,
which `Rind.Der.Oid` evaluates, as x86_64's `FunsExternal.lean` quotes. -/

/-- A `high::asn1::Error` of `Rind.Der`'s, as this translation's. -/
def asn1ErrOfDer : rind.der.high.asn1.Error → high.asn1.Error
  | .UnexpectedTag => .UnexpectedTag
  | .UnexpectedEof => .UnexpectedEof
  | .UnexpectedTrailingData => .UnexpectedTrailingData
  | .NonCanonicalEncoding => .NonCanonicalEncoding
  | .UnhandledEnumValue => .UnhandledEnumValue
  | .IntegerOutOfRange => .IntegerOutOfRange
  | .IllegalNull => .IllegalNull
  | .UnsupportedLargeObjectId => .UnsupportedLargeObjectId
  | .UnsupportedLargeObjectLength => .UnsupportedLargeObjectLength
  | .UnhandledBitString => .UnhandledBitString

/-- A `KeyFormatError` of `Rind.Der`'s, as this translation's. -/
def keyErrOfDer : rind.der.error.KeyFormatError → error.KeyFormatError
  | .Asn1 e => .Asn1 (asn1ErrOfDer e)
  | .WrongLength => .WrongLength
  | .LeadingZero => .LeadingZero
  | .Compressed => .Compressed
  | .PointEncoding => .PointEncoding
  | .NotOnCurve => .NotOnCurve
  | .SmallOrder => .SmallOrder
  | .ScalarOutOfRange => .ScalarOutOfRange
  | .RsaModulus => .RsaModulus
  | .RsaExponent => .RsaExponent
  | .RsaPrimes => .RsaPrimes
  | .MultiPrimeRsa => .MultiPrimeRsa
  | .MlKemModulus => .MlKemModulus
  | .MlDsaSecretKey => .MlDsaSecretKey
  | .MismatchedMlDsaSeed => .MismatchedMlDsaSeed
  | .UnsupportedPkcs8Version => .UnsupportedPkcs8Version
  | .MismatchedPkcs8Algorithm => .MismatchedPkcs8Algorithm
  | .MismatchedPkcs8Parameters => .MismatchedPkcs8Parameters
  | .MismatchedPkcs8PublicKey => .MismatchedPkcs8PublicKey
  | .MismatchedPublicKey => .MismatchedPublicKey
  | .MismatchedRsaComponents => .MismatchedRsaComponents
  | .MismatchedSec1Curve => .MismatchedSec1Curve
  | .MismatchedSec1PublicKey => .MismatchedSec1PublicKey
  | .MismatchedSpkiAlgorithm => .MismatchedSpkiAlgorithm
  | .DuplicateIdentifier => .DuplicateIdentifier
  | .UnknownIdentifier => .UnknownIdentifier
  | .MismatchedCommitments => .MismatchedCommitments
  | .UnknownPkcs8Algorithm => .UnknownPkcs8Algorithm
  | .UnsupportedCurve => .UnsupportedCurve
  | .X25519CannotSign => .X25519CannotSign

/-- An `Error` of `Rind.Der`'s, as this translation's. -/
def errOfDer : rind.der.error.Error → error.Error
  | .WrongLength => .WrongLength
  | .KeyRejected e => .KeyRejected (keyErrOfDer e)
  | .BadSignature => .BadSignature
  | .DecryptFailed => .DecryptFailed
  | .RngFailed => .RngFailed
  | .NotEqual => .NotEqual
  | .Fault => .Fault
  | .MessageLimitReached => .MessageLimitReached
  | .Unsupported => .Unsupported
  | .OutOfMemory => .OutOfMemory

/-- An `ObjectId` of `Rind.Der`'s, as this translation's. -/
def oidOfDer (o : rind.der.high.asn1.ObjectId) : high.asn1.ObjectId := ⟨o.buf, o.used⟩

/-- An `ObjectId`, as `Rind.Der`'s. -/
def oidToDer (o : high.asn1.ObjectId) : rind.der.high.asn1.ObjectId := ⟨o.buf, o.used⟩

/-- A `sec1::decode` or `decode_pkcs8` result of `Rind.Der`'s, as this
translation's. -/
def decodedOfDer : core.result.Result rind.der.high.sec1.Decoded rind.der.error.Error →
    core.result.Result high.sec1.Decoded error.Error
  | .Ok d => .Ok ⟨d.private_key, d.public_key⟩
  | .Err e => .Err (errOfDer e)

/-- `sec1::decode`, `Rind.Der`'s. -/
def high.sec1.decode (der : Slice Std.U8) (curve : high.asn1.ObjectId) :
    Result (core.result.Result high.sec1.Decoded error.Error) := do
  let r ← rind.der.high.sec1.decode der (oidToDer curve)
  ok (decodedOfDer r)

/-- `sec1::decode_pkcs8`, `Rind.Der`'s. -/
def high.sec1.decode_pkcs8 (der : Slice Std.U8) (curve : high.asn1.ObjectId) :
    Result (core.result.Result high.sec1.Decoded error.Error) := do
  let r ← rind.der.high.sec1.decode_pkcs8 der (oidToDer curve)
  ok (decodedOfDer r)

/-- `P256::oid`, `Rind.Der`'s `id_prime256v1`; its clone is the identity. -/
def high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid :
    Result high.asn1.ObjectId := do
  let o ← rind.der.high.asn1.oid.id_prime256v1
  ok (oidOfDer o)

/-- `P384::oid`, `Rind.Der`'s `secp384r1`; its clone is the identity. -/
def high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid :
    Result high.asn1.ObjectId := do
  let o ← rind.der.high.asn1.oid.secp384r1
  ok (oidOfDer o)

/-! SLH-DSA's multi-lane hashing: which kernel runs, the eight-way SHA-256
entry point, and the multi-way SHAKE256 glue, whose function-pointer
dispatch Aeneas cannot translate. No proof assumes anything about them yet. -/

opaque low.generic.keccak4x.sha3_keccak8x_available : Result Bool

opaque low.aarch64.sha256x8.sha256_finish_x8 :
  Array Std.U32 8#usize → Slice (Slice Std.U8) → Array Std.U8 8#usize →
    Result (Array (Array Std.U8 32#usize) 8#usize)

opaque mid.sha3.shake256_xn {OUT : Std.Usize} {P : Std.Usize} :
  Slice (Array (Slice Std.U8) P) → Slice (Array Std.U8 OUT) →
    Result (Slice (Array Std.U8 OUT))

end rind.aarch64
