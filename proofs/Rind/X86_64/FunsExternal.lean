module
public import Rind.RistrettoSelect
public import Aeneas
public import Rind.Xmd.Model
public import Rind.SumPasses
public import Rind.FrostSort
public import Rind.X86_64.Types
public import Rind.X86_64.AesGcmModel
public import Rind.X86_64.PointSelectModel
public import Rind.X86_64.GatherModel
public import Rind.X86_64.Sha256x8Model
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The rind functions the x86_64 translation leaves opaque, beside those
`Rind.X86_64.AesGcmModel`, `Rind.X86_64.PointSelectModel`, and
`Rind.X86_64.GatherModel` and `Rind.X86_64.Sha256x8Model` model, and the
eight-way Keccak-f's `set_row`, SLH-DSA's four-way SHAKE256's pointer
operations, and the eight-way ML-KEM sampler's `load`, `store`, and
`store_low`, which this file models by hand, quoting their Rust. No proof
assumes anything about them beyond what
`Rind.X86_64.S2nBignum`, `Rind.X86_64.AwsLc`, `Rind.X86_64.ValeAesGcm`,
`Rind.X86_64.VgRsa`, `Rind.X86_64.VgChaCha20`, and `Rind.X86_64.RsaMont`'s
`nohw_spec` state for s2n-bignum's, aws-lc's, Vale's, and
pyca/verified-garbage's routines, what
`Rind.X86_64.CtEqual` states for the constant-time compares, and what each theorem
takes as a hypothesis.
-/

namespace rind.x86_64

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

opaque low.x86_64.curve25519_x25519base_alt.curve25519_x25519base_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.x86_64.curve25519_x25519base.curve25519_x25519base
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.x86_64.sha3_keccak_f1600.sha3_keccak_f1600
  : Array Std.U64 25#usize → Array Std.U64 24#usize → Result (Array Std.U64 25#usize)

opaque low.x86_64.sha3_keccak4_f1600_alt.sha3_keccak4_f1600
  : Array (Array Std.U64 25#usize) 4#usize → Array Std.U64 24#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array (Array Std.U64 25#usize) 4#usize)

opaque low.x86_64.bignum_add_p521.bignum_add_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_inv_p521.bignum_inv_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_neg_p521.bignum_neg_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_mod_n521.bignum_mod_n521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_mod_n521_alt.bignum_mod_n521_alt :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_mul_p521.bignum_mul_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_mul_p521_alt.bignum_mul_p521_alt :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_sqr_p521.bignum_sqr_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_sqr_p521_alt.bignum_sqr_p521_alt :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.p521_jadd.p521_jadd :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jadd_alt.p521_jadd_alt :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jdouble.p521_jdouble :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jdouble_alt.p521_jdouble_alt :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.bignum_eq.bignum_eq
  : Slice Std.U64 → Slice Std.U64 → Result Bool

opaque low.x86_64.curve25519_x25519_alt.curve25519_x25519_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.curve25519_x25519.curve25519_x25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

/-! OpenSSL's and aws-lc's SHA-512 routines, behind their Rust wrappers. -/

opaque low.x86_64.sha512.compress_avx2
  :
  low.x86_64.cpu.HaveAvx2 → Array Std.U64 8#usize → Slice Std.U8 → Result
    (Array Std.U64 8#usize)

opaque low.x86_64.sha512.compress_avx
  :
  low.x86_64.cpu.HaveAvx → Array Std.U64 8#usize → Slice Std.U8 → Result
    (Array Std.U64 8#usize)

opaque low.x86_64.sha512.compress_nohw
  : Array Std.U64 8#usize → Slice Std.U8 → Result (Array Std.U64 8#usize)

opaque low.x86_64.hmac_vg.sha384
  : Slice Std.U8 → Result (Option (Array Std.U64 8#usize × Array Std.U64 8#usize))

opaque low.x86_64.hmac_vg.sha512
  : Slice Std.U8 → Result (Option (Array Std.U64 8#usize × Array Std.U64 8#usize))

/-! Vale's AES-GCM routines, behind their Rust wrappers. -/

opaque low.x86_64.aes_gcm_avx.counter_block
  :
  Std.Array Std.U8 12#usize → Std.Array Std.U8 16#usize →
    Std.Array core.core_arch.x86.__m128i 8#usize → low.x86_64.cpu.HaveAvxMovbeForAesGcm →
    Result (Std.Array Std.U8 16#usize)

opaque low.x86_64.aes_gcm_avx.aead
  (ENC : Bool) :
  low.x86_64.aes.HwKey → Std.Array core.core_arch.x86.__m128i 8#usize →
    low.x86_64.aes_gcm_avx.Buffers → low.x86_64.cpu.HaveAvxMovbeForAesGcm →
    Result (Std.U64 × low.x86_64.aes_gcm_avx.Buffers)

/-! The constant-time compares behind `low::generic::ct_equal`, whose inline
assembly `Rind.X86_64.CtEqual` states HOL Light's theorems about. -/

opaque low.x86_64.cpu.ct_compare_16
  : Array Std.U8 16#usize → Array Std.U8 16#usize → Result Std.Usize

opaque low.x86_64.cpu.ct_compare_bytes : Slice Std.U8 → Slice Std.U8 → Result Std.U8

opaque low.x86_64.vpaes_x86_64.VpaesKey.new
  : Slice Std.U8 → low.x86_64.cpu.HaveSsse3 → Result low.x86_64.vpaes_x86_64.VpaesKey

opaque low.x86_64.vpaes_x86_64.VpaesKey.Insts.CoreCloneClone.clone
  : low.x86_64.vpaes_x86_64.VpaesKey → Result low.x86_64.vpaes_x86_64.VpaesKey

opaque low.x86_64.vpaes_x86_64.VpaesKey.encrypt_block
  : low.x86_64.vpaes_x86_64.VpaesKey → Std.Array Std.U8 16#usize → Result (Std.Array Std.U8 16#usize)

opaque low.x86_64.vpaes_x86_64.VpaesDecKey.new
  : Slice Std.U8 → low.x86_64.cpu.HaveSsse3 → Result low.x86_64.vpaes_x86_64.VpaesDecKey

opaque low.x86_64.vpaes_x86_64.VpaesDecKey.decrypt_block
  : low.x86_64.vpaes_x86_64.VpaesDecKey → Std.Array Std.U8 16#usize → Result (Std.Array Std.U8 16#usize)

opaque low.x86_64.aes_nohw.NohwKey.new : Slice Std.U8 → Result low.x86_64.aes_nohw.NohwKey

opaque low.x86_64.aes_nohw.NohwKey.Insts.CoreCloneClone.clone
  : low.x86_64.aes_nohw.NohwKey → Result low.x86_64.aes_nohw.NohwKey

opaque low.x86_64.aes_nohw.NohwKey.decrypt_block
  : low.x86_64.aes_nohw.NohwKey → Std.Array Std.U8 16#usize → Result (Std.Array Std.U8 16#usize)

opaque low.x86_64.aes_nohw.NohwKey.encrypt_block
  : low.x86_64.aes_nohw.NohwKey → Std.Array Std.U8 16#usize → Result (Std.Array Std.U8 16#usize)

opaque low.x86_64.aes_nohw.NohwKey.ctr32
  : low.x86_64.aes_nohw.NohwKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

opaque low.x86_64.aes_nohw.NohwKey.cbc_encrypt
  : low.x86_64.aes_nohw.NohwKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

opaque low.x86_64.aes_nohw.NohwKey.cbc_decrypt
  : low.x86_64.aes_nohw.NohwKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

opaque low.x86_64.vpaes_x86_64.VpaesKey.ctr32
  : low.x86_64.vpaes_x86_64.VpaesKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

opaque low.x86_64.vpaes_x86_64.VpaesKey.cbc_encrypt
  : low.x86_64.vpaes_x86_64.VpaesKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

opaque low.x86_64.vpaes_x86_64.VpaesDecKey.cbc_decrypt
  : low.x86_64.vpaes_x86_64.VpaesDecKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

/-- aws-lc's AES-NI CTR32 routine on whole blocks; `Rind.X86_64.AesModesLow`
restates its HOL Light theorem. -/
opaque low.x86_64.aes_ctr.hw_ctr32
  : low.x86_64.aes.HwKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

/-- pyca/verified-garbage's VAES CTR routine on whole blocks, run between the
32-bit counter's wraps, which no proof covers yet: `Rind.X86_64.AesModesLow`
proves CTR where the CPU check below finds no VAES. -/
opaque low.x86_64.aes_ctr.vg_ctr32
  : low.x86_64.aes.HwKey → low.x86_64.cpu.HaveVaesForVgAesCtr → Std.Array Std.U8 16#usize →
    Slice (Std.Array Std.U8 16#usize) → Result (Slice (Std.Array Std.U8 16#usize))

/-- rind's VAES CBC decryption, which `Rind.X86_64.AesCbcVaesAsm` proves runs in
constant time and no proof yet shows computes CBC: `Rind.X86_64.AesModesLow`
proves CBC decryption where the CPU check below finds no VAES. -/
opaque low.x86_64.aes_cbc.vaes_decrypt
  : low.x86_64.aes.HwDecKey → low.x86_64.cpu.HaveVaesForAesCbc → Std.Array Std.U8 16#usize →
    Slice (Std.Array Std.U8 16#usize) → Result (Slice (Std.Array Std.U8 16#usize))

/-- aws-lc's AES-NI CBC routine, encrypting; `Rind.X86_64.AesModesLow` restates
its HOL Light theorem. -/
opaque low.x86_64.aes_cbc.hw_encrypt
  : low.x86_64.aes.HwKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

/-- aws-lc's AES-NI CBC routine, decrypting; `Rind.X86_64.AesModesLow` restates
its HOL Light theorem. -/
opaque low.x86_64.aes_cbc.hw_decrypt
  : low.x86_64.aes.HwDecKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

opaque low.x86_64.ghash_ssse3_x86_64.Ssse3Table.new
  : Std.Array Std.U8 16#usize → low.x86_64.cpu.HaveSsse3 → Result low.x86_64.ghash_ssse3_x86_64.Ssse3Table

opaque low.x86_64.ghash_ssse3_x86_64.Ssse3Table.Insts.CoreCloneClone.clone
  : low.x86_64.ghash_ssse3_x86_64.Ssse3Table → Result low.x86_64.ghash_ssse3_x86_64.Ssse3Table

opaque low.x86_64.ghash_nohw.NohwTable.new
  : Std.Array Std.U8 16#usize → Result low.x86_64.ghash_nohw.NohwTable

opaque low.x86_64.ghash_nohw.NohwTable.Insts.CoreCloneClone.clone
  : low.x86_64.ghash_nohw.NohwTable → Result low.x86_64.ghash_nohw.NohwTable

opaque low.x86_64.ghash.ClmulTable.from_powers
  : Slice core.core_arch.x86.__m128i → low.x86_64.cpu.HaveAesHardware → Result low.x86_64.ghash.ClmulTable

opaque low.x86_64.aes_gcm_vaes.VaesKernel.avx512
  : Std.U128 → low.x86_64.cpu.HaveAvx512ForAesGcm → Result low.x86_64.aes_gcm_vaes.VaesKernel

opaque low.x86_64.aes_gcm_vaes.VaesKernel.avx2
  : Std.U128 → low.x86_64.cpu.HaveVaesAvx2ForAesGcm → Result low.x86_64.aes_gcm_vaes.VaesKernel

opaque low.x86_64.aes_gcm_vaes.VaesKernel.Insts.CoreCloneClone.clone
  : low.x86_64.aes_gcm_vaes.VaesKernel → Result low.x86_64.aes_gcm_vaes.VaesKernel

/-- The empty cell for VG's AES-GCM context. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.with
  : low.x86_64.cpu.HaveAvx512ForVgAesGcm → Result low.x86_64.aes_gcm_vg.LazyVgKey

/-- A copy of the cell, holding its own copy of VG's context if one was made. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.Insts.CoreCloneClone.clone
  : low.x86_64.aes_gcm_vg.LazyVgKey → Result low.x86_64.aes_gcm_vg.LazyVgKey

/-- Wiping and freeing VG's AES-GCM context, which no proof observes. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.wipe
  : low.x86_64.aes_gcm_vg.LazyVgKey → Result low.x86_64.aes_gcm_vg.LazyVgKey

opaque low.x86_64.aes_gcm_vg.LazyVgKey.get
  : low.x86_64.aes_gcm_vg.LazyVgKey → low.x86_64.aes.HwKey →
    Result (Option low.x86_64.aes_gcm_vg.VgKey)

opaque low.x86_64.aes_gcm_vg.VgKey.seal
  : low.x86_64.aes_gcm_vg.VgKey → Std.Array U8 12#usize → Slice U8 → Slice U8 →
    Result ((Std.Array U8 16#usize) × (Slice U8))

opaque low.x86_64.aes_gcm_vg.VgKey.open
  : low.x86_64.aes_gcm_vg.VgKey → Std.Array U8 12#usize → Slice U8 → Slice U8 →
    Std.Array U8 16#usize → Result (Bool × (Slice U8))

/-- Wiping a value, which no proof observes: the translation ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T

/-! `Rind.X86_64.VgChaCha20Poly1305` restates the contracts of
pyca/verified-garbage's AVX-512 IFMA and AVX2 seal and open, behind one
wrapper each. `Rind.X86_64.ChaCha20Poly1305` assumes `OnePass` for the
wrapper around rind's copies of aws-lc's SSE4.1 and AVX2 routines.
When dispatch selects neither VG nor SSE4.1, the separate passes use the
translated glue and `low::generic::poly1305`: Graviola's scalar Poly1305,
with runs of eight or more blocks in `poly1305_sse2`'s SSE2 lanes, opaque
below.
`Rind.X86_64.ChaCha20Poly1305Separate` proves the glue from
`cipher_all_spec` and `cipher_short_spec`, assuming `Poly1305Mac`. -/

/-- `poly1305_sse2::PowerCache::new`: the empty cache. -/
opaque low.x86_64.poly1305_sse2.PowerCache.new : Result low.x86_64.poly1305_sse2.PowerCache

/-- `poly1305_sse2::blocks`: hashes runs of eight or more blocks two at a time
in SSE2 lanes, returning the blocks it leaves, `h`, and the cache. Only
`Poly1305Mac` in `Rind.X86_64.ChaCha20Poly1305Separate`, a hypothesis, says
what the hash computes. -/
opaque low.x86_64.poly1305_sse2.blocks
  : Array Std.U64 3#usize → Array Std.U64 2#usize → low.x86_64.poly1305_sse2.PowerCache →
    Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize) × Array Std.U64 3#usize × low.x86_64.poly1305_sse2.PowerCache)

opaque low.x86_64.cpu.HaveVgChaCha20Poly1305.check_seal
  : Std.Usize → Result (Option low.x86_64.cpu.HaveVgChaCha20Poly1305)

opaque low.x86_64.cpu.HaveVgChaCha20Poly1305.check_open
  : Std.Usize → Result (Option low.x86_64.cpu.HaveVgChaCha20Poly1305)

opaque low.x86_64.chacha20poly1305.seal_vg
  : low.x86_64.cpu.HaveVgChaCha20Poly1305 → Std.Array Std.U8 32#usize →
    Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.x86_64.chacha20poly1305.open_vg
  : low.x86_64.cpu.HaveVgChaCha20Poly1305 → Std.Array Std.U8 32#usize →
    Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 → Std.Array Std.U8 16#usize →
    Result (Bool × (Slice Std.U8))

opaque low.x86_64.chacha20poly1305.one_pass
  : low.x86_64.cpu.HaveSse41 → Option low.x86_64.cpu.HaveAvx2 → Std.Array Std.U8 32#usize →
    Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 → Bool →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

/-! `cipher::ChaCha20`'s routines: pyca/verified-garbage's, behind one
wrapper each, whose contracts `Rind.X86_64.VgChaCha20` restates, and aws-lc's
SSSE3 routine, whose HOL Light theorem `Rind.X86_64.ChaCha20Cipher`
restates. -/

opaque low.x86_64.cpu.HaveAvx512Vl.check : Result (Option low.x86_64.cpu.HaveAvx512Vl)

opaque low.x86_64.chacha20.VgState.uninit : Result low.x86_64.chacha20.VgState

opaque low.x86_64.chacha20.VgState.init
  : low.x86_64.chacha20.VgState → Std.Array Std.U32 8#usize → Std.Array Std.U32 4#usize →
    Result low.x86_64.chacha20.VgState

opaque low.x86_64.chacha20.VgState.apply_avx2
  : low.x86_64.chacha20.VgState → low.x86_64.cpu.HaveAvx2 → Slice Std.U8 →
    Result (Std.U32 × low.x86_64.chacha20.VgState × (Slice Std.U8))

opaque low.x86_64.chacha20.VgState.apply_avx512vl
  : low.x86_64.chacha20.VgState → low.x86_64.cpu.HaveAvx512Vl → Slice Std.U8 →
    Result (Std.U32 × low.x86_64.chacha20.VgState × (Slice Std.U8))

opaque low.x86_64.chacha20.cipher_ssse3_4x
  : low.x86_64.cpu.HaveSsse3 → Std.Array Std.U32 8#usize → Std.Array Std.U32 4#usize →
    Slice Std.U8 → Result (Slice Std.U8)

/-! The eight-way AVX-512 Keccak-f's store of one vector to a state's lanes,
which goes through a raw pointer, modelled by hand. `admin/prove` fails unless
this quote is still that Rust:

```rust
fn set_row(s: &mut [u64; 25], i: usize, v: __m512i) {
    // SAFETY: the eight lanes are 64 bytes, exactly the width of one `__m512i`.
    unsafe { _mm512_storeu_si512(s[i..i + 8].as_mut_ptr().cast(), v) }
}

```

The slice `s[i..i + 8]` panics unless `i + 8 ≤ 25`, and an unaligned store
writes `v`'s 64-bit elements to it in order, element 0 first. -/

/-- `set_row`: lanes `i` to `i + 7` of `s` replaced by `v`'s elements. -/
def low.x86_64.sha3_keccak8_f1600.set_row (s : Array Std.U64 25#usize) (i : Std.Usize)
    (v : core.core_arch.x86.__m512i) : Result (Array Std.U64 25#usize) :=
  if h : i.val + 8 ≤ 25 then
    ok (Array.make 25#usize (s.val.take i.val ++ (List.range 8).map (fun k => ⟨rind.simd.lane64x8 v k⟩) ++
      s.val.drop (i.val + 8)) (by simp; omega))
  else fail .panic

/-! SLH-DSA's four-way SHAKE256's pointer operations, modelled by hand: its
check that the four lanes' words are one slice, its load of four words, and
its store of a digest, which the eight-way SHAKE256 shares. `admin/prove`
fails unless this quote is still that Rust:

```rust
fn shared(l0: &[[u8; 8]], l1: &[[u8; 8]], l2: &[[u8; 8]], l3: &[[u8; 8]]) -> bool {
    core::ptr::eq(l1, l0) && core::ptr::eq(l2, l0) && core::ptr::eq(l3, l0)
}

fn row(words: &[[u8; 8]], k: usize) -> __m256i {
    // SAFETY: the four words are 32 bytes, the width of one `__m256i`.
    unsafe { _mm256_loadu_si256(words[k..k + 4].as_ptr().cast()) }
}

pub(super) fn store(out: &mut [u8; 32], v: __m256i) {
    // SAFETY: `out` is 32 bytes, the width of one `__m256i`.
    unsafe { _mm256_storeu_si256(out.as_mut_ptr().cast(), v) }
}

```

`ptr::eq` of two slices compares their addresses and lengths, so two slices
it finds equal hold the same words; where the words are equal it may answer
either way, by addresses the translation does not see, which `sameAddress`
stands for, so no proof can rely on its answer there. The slice
`words[k..k + 4]` panics unless `k + 4` is at most the words' count, and an
unaligned load reads its four words as 64-bit elements in order,
little-endian, word `k` in element 0; an unaligned store writes the vector's
32 bytes in order, least significant first. -/

/-- Whether two slices share an address: what `ptr::eq` decides of two equal
slices, which the translation does not model. -/
opaque low.x86_64.sha3_keccak4x_avx2.sameAddress :
  Slice (Array Std.U8 8#usize) → Slice (Array Std.U8 8#usize) → Bool

/-- `shared`: true only where the four slices are equal. -/
def low.x86_64.sha3_keccak4x_avx2.shared (l0 l1 l2 l3 : Slice (Array Std.U8 8#usize)) :
    Result Bool :=
  ok (decide (l1 = l0) && low.x86_64.sha3_keccak4x_avx2.sameAddress l1 l0 &&
    (decide (l2 = l0) && low.x86_64.sha3_keccak4x_avx2.sameAddress l2 l0) &&
    (decide (l3 = l0) && low.x86_64.sha3_keccak4x_avx2.sameAddress l3 l0))

/-- `row`: words `k` to `k + 3`, little-endian, word `k` in element 0. -/
def low.x86_64.sha3_keccak4x_avx2.row (words : Slice (Array Std.U8 8#usize)) (k : Std.Usize) :
    Result core.core_arch.x86.__m256i :=
  if k.val + 4 ≤ words.length then
    ok (rind.simd.ofLanes64x4 fun i => (core.num.I64.from_le_bytes words.val[k.val + i]!).bv)
  else fail .panic

/-- `store`: the vector's 32 bytes, least significant first. -/
def low.x86_64.sha3_keccak4x_avx2.store (out : Array Std.U8 32#usize) (v : core.core_arch.x86.__m256i) :
    Result (Array Std.U8 32#usize) :=
  ok (Array.make 32#usize ((List.range 32).map fun i => (⟨v.extractLsb' (8 * i) 8⟩ : Std.U8))
    (by simp))

/-- The check for what the eight-way ML-KEM sampler needs. -/
opaque low.x86_64.cpu.HaveAvx512ForMlKem.check : Result (Option low.x86_64.cpu.HaveAvx512ForMlKem)

/-! The eight-way ML-KEM sampler's load and stores, which go through raw
pointers, modelled by hand. `admin/prove` fails unless this quote is still
that Rust:

```rust
fn load(bytes: &[u8; 64]) -> __m512i {
    // SAFETY: `bytes` is 64 bytes, exactly the width of one `__m512i`.
    unsafe { _mm512_loadu_si512(bytes.as_ptr().cast()) }
}

fn store(v: __m512i) -> [u64; 8] {
    let mut r = [0u64; 8];
    // SAFETY: `r` is 8 * 8 = 64 bytes, exactly the width of one `__m512i`.
    unsafe { _mm512_storeu_si512(r.as_mut_ptr().cast(), v) };
    r
}

fn store_low(out: &mut [i16], v: __m512i) {
    let mask = if out.len() < 32 {
        (1u32 << out.len()) - 1
    } else {
        u32::MAX
    };
    // SAFETY: the mask writes only the first `out.len()` elements, up to 32.
    unsafe { _mm512_mask_storeu_epi16(out.as_mut_ptr(), mask, v) }
}

```

An unaligned load reads 64 bytes into a vector, byte 0 lowest, and an
unaligned store writes a vector's elements in order, element 0 first; the
masked one writes the elements whose bits of its mask are set: the first
`out.len()`, up to 32. -/

/-- `load`: the vector of `bytes`, byte 0 lowest. -/
def low.x86_64.mlkem_sample_poly_ntt_8x.load (bytes : Array Std.U8 64#usize) :
    Result core.core_arch.x86.__m512i :=
  ok (rind.simd.ofBytes64 fun i => (bytes.val[i]!).bv)

/-- `store`: `v`'s eight 64-bit elements. -/
def low.x86_64.mlkem_sample_poly_ntt_8x.store (v : core.core_arch.x86.__m512i) :
    Result (Array Std.U64 8#usize) :=
  ok (Array.make 8#usize ((List.range 8).map fun k => ⟨rind.simd.lane64x8 v k⟩) (by simp))

/-- `store_low`: `out`'s first 32 elements replaced by `v`'s 16-bit elements. -/
def low.x86_64.mlkem_sample_poly_ntt_8x.store_low (out : Slice Std.I16)
    (v : core.core_arch.x86.__m512i) : Result (Slice Std.I16) :=
  ok (Slice.from (out.val.mapIdx fun k x => if k < 32 then ⟨rind.simd.lane16x32 v k⟩ else x) (by
    rw [List.length_mapIdx]; exact out.property))

/-! s2n-bignum's Ed25519 routines, transliterated to inline assembly. -/

opaque low.x86_64.edwards25519_decode.edwards25519_decode
  :
  Array Std.U64 8#usize → Array Std.U8 32#usize → Result (Bool × (Array
    Std.U64 8#usize))

opaque low.x86_64.edwards25519_scalarmulbase.edwards25519_scalarmulbase
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Result (Array Std.U64
    8#usize)

opaque low.x86_64.bignum_madd_n25519.bignum_madd_n25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.edwards25519_decode_alt.edwards25519_decode_alt
  :
  Array Std.U64 8#usize → Array Std.U8 32#usize → Result (Bool × (Array
    Std.U64 8#usize))

opaque low.x86_64.edwards25519_scalarmulbase_alt.edwards25519_scalarmulbase_alt
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Result (Array Std.U64
    8#usize)

opaque low.x86_64.bignum_madd_n25519_alt.bignum_madd_n25519_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_add_p25519.bignum_add_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_sub_p25519.bignum_sub_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_sqr_p25519.bignum_sqr_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_sqr_p25519_alt.bignum_sqr_p25519_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_invsqrt_p25519.bignum_invsqrt_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Std.U64 × Array Std.U64 4#usize)

opaque low.x86_64.bignum_invsqrt_p25519_alt.bignum_invsqrt_p25519_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Std.U64 × Array Std.U64 4#usize)

opaque low.x86_64.bignum_mod_n25519.bignum_mod_n25519
  : Array Std.U64 4#usize → Slice Std.U64 → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_neg_p25519.bignum_neg_p25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.x86_64.bignum_cmp_lt.bignum_cmp_lt
  : Slice Std.U64 → Slice Std.U64 → Result Std.U64

opaque low.x86_64.bignum_mul_p25519.bignum_mul_p25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_mul_p25519_alt.bignum_mul_p25519_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

/-! s2n-bignum's Edwards point routines, which Ed25519 verification's
multi-scalar multiplication runs, and that multiplication's AVX2 port, which
no proof covers yet (`quest/m4/verified/ed25519-avx2-verify.md`). -/

opaque low.x86_64.edwards25519_epadd.edwards25519_epadd
  :
  Array Std.U64 16#usize → Array Std.U64 16#usize → Array Std.U64 16#usize
    → Result (Array Std.U64 16#usize)

opaque low.x86_64.edwards25519_epadd_alt.edwards25519_epadd_alt
  :
  Array Std.U64 16#usize → Array Std.U64 16#usize → Array Std.U64 16#usize
    → Result (Array Std.U64 16#usize)

opaque low.x86_64.edwards25519_epdouble.edwards25519_epdouble
  :
  Array Std.U64 16#usize → Array Std.U64 12#usize → Result (Array Std.U64
    16#usize)

opaque low.x86_64.edwards25519_epdouble_alt.edwards25519_epdouble_alt
  :
  Array Std.U64 16#usize → Array Std.U64 12#usize → Result (Array Std.U64
    16#usize)

opaque low.x86_64.edwards25519_pdouble.edwards25519_pdouble
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64
    12#usize)

opaque low.x86_64.edwards25519_pdouble_alt.edwards25519_pdouble_alt
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64
    12#usize)

/-- The AVX2 variable-base multiplication used by the separately tracked AVX2 proof. -/
opaque low.x86_64.edwards25519_msm_avx2.edwards25519_mul :
  Array Std.U64 16#usize → Array Std.I8 64#usize → Array Std.U64 16#usize →
    low.x86_64.cpu.HaveAvx2 → Result (Array Std.U64 16#usize)

opaque low.x86_64.edwards25519_msm_avx2.edwards25519_msm
  :
  Array Std.U64 12#usize → Array Std.U64 4#usize → Array (Array Std.U64
    4#usize) 2#usize → Array (Array Std.U64 16#usize) 2#usize →
    low.x86_64.cpu.HaveAvx2 → Result (Array Std.U64 12#usize)

/-! The wipe, which writes zeros over a slice through raw pointers, which Aeneas
cannot translate, so this models it: it returns, leaving the zeros `wiped`
stands for. `admin/prove` fails unless this quote is still that Rust:

```rust
pub(crate) fn zeroise<T: Zeroable>(v: &mut [T]) {
    // SAFETY: `v` is `size_of_val(v)` writable bytes, and `T: Zeroable`
    // makes all-zero bytes a valid `T`.
    unsafe { zero_bytes(v.as_mut_ptr().cast(), size_of_val(v)) };
}

```
-/

/-- What `zeroise` leaves in `v`: all-bits-zero, which `Zeroable` makes a
valid `T` but cannot name, so it is opaque, its value `v` only witnessing
that it has one. No proof reads a slice after its wipe. -/
opaque low.generic.zeroise.wiped {T : Type _} (v : Slice T) : Slice T := v

/-- `zeroise`, which returns. -/
def low.generic.zeroise.zeroise {T : Type _} (_ZeroableInst : low.generic.zeroise.Zeroable T)
    (v : Slice T) : Result (Slice T) :=
  ok (low.generic.zeroise.wiped v)

/-- `ZeroableRef::new`, as `Rind.X86_64.Dispatch` models a `ZeroableRef`: its
value. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

/-! The entry guard, the data-independent timing guard, and CPU dispatch,
which read no input. -/

opaque low.mcdt.Mcdt.enter : Result low.mcdt.Mcdt

opaque low.entry.Entry.new_secret : Result low.entry.Entry

opaque low.entry.Entry.new_public : Result low.entry.Entry

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit

/-- Whether a secret entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_secret_held : Result Unit

opaque low.x86_64.sha512.path : Result low.x86_64.sha512.Path

opaque low.x86_64.cpu.HaveBmi2Adx.check
  : Result (Option low.x86_64.cpu.HaveBmi2Adx)

opaque low.x86_64.cpu.HaveAvx512ForRsa.check
  : Result (Option low.x86_64.cpu.HaveAvx512ForRsa)

opaque low.x86_64.cpu.HaveAvx512ForRsa.fp16
  : low.x86_64.cpu.HaveAvx512ForRsa → Result Bool

/-- Wiping VG's CRT values, which no proof observes: the translation ignores
drops. -/
opaque low.x86_64.rsa_ifma.IfmaCrt.Insts.CoreOpsDropDrop.drop
  : low.x86_64.rsa_ifma.IfmaCrt → Result low.x86_64.rsa_ifma.IfmaCrt

/-- pyca/verified-garbage's AVX-512 IFMA public operation and CRT, behind
the Rust that sizes their scratch and calls them, which `Rind.X86_64.VgRsa`
states. -/
opaque low.x86_64.rsa_ifma.RsaIfma.public
  : low.x86_64.rsa_ifma.RsaIfma → Slice Std.U8 → Slice Std.U64 → Slice Std.U8 → Slice Std.U8 →
    Result (Bool × Slice Std.U8)

/-- pyca/verified-garbage's RSA `R² mod n`, behind the Rust that sizes its
scratch and calls it, which `Rind.X86_64.VgRsa` states. -/
opaque low.x86_64.rsa_vg.Precompute.precompute
  : low.x86_64.rsa_vg.Precompute → Slice Std.U64 → Slice Std.U8 → Result (Bool × Slice Std.U64)

opaque low.x86_64.rsa_ifma.IfmaCrt.crt
  : low.x86_64.rsa_ifma.IfmaCrt → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
    Slice Std.U8 → Result (Bool × Slice Std.U8)

opaque low.x86_64.cpu.HaveAvx2.check : Result (Option low.x86_64.cpu.HaveAvx2)

opaque low.x86_64.cpu.HaveAvx2.check_edwards25519 : Result (Option low.x86_64.cpu.HaveAvx2)

opaque low.x86_64.cpu.HaveAvx2.check_ed25519_verify : Result (Option low.x86_64.cpu.HaveAvx2)

/-! The table selects, over `Rind.X86_64.PointSelectModel`'s model of
`select_avx2` and `select_sse2`, which quotes them. -/

/-- `bignum_aff_point_select_p256`. -/
def low.x86_64.bignum_point_select.bignum_aff_point_select_p256 (z : Array Std.U64 8#usize)
    (table : Slice Std.U64) (index : Std.U8) : Result (Array Std.U64 8#usize) := do
  let o ← low.x86_64.cpu.HaveAvx2.check
  match o with
  | some token => low.x86_64.bignum_point_select.select_avx2 8#usize 2 z table index token
  | none => low.x86_64.bignum_point_select.select_sse2 8#usize 4 z table index

/-- `bignum_aff_point_select_p384`. -/
def low.x86_64.bignum_point_select.bignum_aff_point_select_p384 (z : Array Std.U64 12#usize)
    (table : Slice Std.U64) (index : Std.U8) : Result (Array Std.U64 12#usize) := do
  let o ← low.x86_64.cpu.HaveAvx2.check
  match o with
  | some token => low.x86_64.bignum_point_select.select_avx2 12#usize 3 z table index token
  | none => low.x86_64.bignum_point_select.select_sse2 12#usize 6 z table index

/-- `bignum_aff_point_select_p521`. -/
def low.x86_64.bignum_point_select.bignum_aff_point_select_p521 (z : Array Std.U64 18#usize)
    (table : Slice Std.U64) (index : Std.U8) : Result (Array Std.U64 18#usize) := do
  let o ← low.x86_64.cpu.HaveAvx2.check
  match o with
  | some token => low.x86_64.bignum_point_select.select_avx2 18#usize 4 z table index token
  | none => low.x86_64.bignum_point_select.select_sse2 18#usize 9 z table index

opaque low.x86_64.cpu.HaveAesHardware.check : Result (Option low.x86_64.cpu.HaveAesHardware)

opaque low.x86_64.cpu.HaveAvxMovbeForAesGcm.check
  : Result (Option low.x86_64.cpu.HaveAvxMovbeForAesGcm)

opaque low.x86_64.cpu.HaveAvxMovbeForAesGcm.Insts.CoreCloneClone.clone
  : low.x86_64.cpu.HaveAvxMovbeForAesGcm → Result low.x86_64.cpu.HaveAvxMovbeForAesGcm

opaque low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check
  : Result (Option low.x86_64.cpu.HaveVaesAvx2ForAesGcm)

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.check
  : Result (Option low.x86_64.cpu.HaveAvx512ForAesGcm)

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.is_zen5
  : low.x86_64.cpu.HaveAvx512ForAesGcm → Result Bool

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.vg_anywhere
  : low.x86_64.cpu.HaveAvx512ForAesGcm → Result low.x86_64.cpu.HaveAvx512ForVgAesGcm

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.Insts.CoreCloneClone.clone
  : low.x86_64.cpu.HaveAvx512ForAesGcm → Result low.x86_64.cpu.HaveAvx512ForAesGcm

opaque low.x86_64.cpu.HaveVaesAvx2ForAesGcm.avx_movbe
  : low.x86_64.cpu.HaveVaesAvx2ForAesGcm → Result low.x86_64.cpu.HaveAvxMovbeForAesGcm

opaque low.x86_64.cpu.HaveVaesForVgAesCtr.check
  : Result (Option low.x86_64.cpu.HaveVaesForVgAesCtr)

opaque low.x86_64.cpu.HaveVaesForAesCbc.check
  : Result (Option low.x86_64.cpu.HaveVaesForAesCbc)

opaque low.x86_64.cpu.HaveSsse3.check : Result (Option low.x86_64.cpu.HaveSsse3)

opaque low.x86_64.cpu.HaveSse41.check : Result (Option low.x86_64.cpu.HaveSse41)

/-- The SHA-1 and SHA-256 routines the CPU runs, each picked once. -/
opaque low.x86_64.sha1_mux.path : Result low.x86_64.sha1_mux.Path

opaque low.x86_64.sha256_mux.path : Result low.x86_64.sha256_mux.Path

/-! SHA-1 and SHA-256's block and finishing functions. `Rind.X86_64.ShaBlocks` states SHA-1's
contracts as hypotheses, and `Rind.X86_64.Sha256Shaext` SHA-256's as axioms restating their
HOL Light proofs. SHA-1's block function is its whole dispatch, which `Sha1Blocks` states as
one. `finish_padded` is `sha256_finish_shaext`'s `asm!` block, below its padding. -/

opaque low.x86_64.sha1_mux.sha1_compress_blocks
  : Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

opaque low.x86_64.sha1.sha1_compress_padded_shaext
  : Array Std.U32 5#usize → Slice Std.U8 → Array Std.U8 8#usize → low.x86_64.cpu.HaveSha1 →
    Result (Array Std.U32 5#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_shaext
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveSha256 →
    Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.finish_padded
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.sha256.Padded → low.x86_64.cpu.HaveSha256 →
    Result (Array Std.U8 32#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_avx
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveAvx → Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_avx2
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveAvx2 → Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_ssse3
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveSsse3 →
    Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_nohw
  : Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

/-! P-384's s2n-bignum routines and `bignum_mux`. -/

opaque low.x86_64.bignum_add_p384.bignum_add_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.x86_64.bignum_demont_p384.bignum_demont_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_demont_p384_alt.bignum_demont_p384_alt
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_inv_p384.bignum_inv_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_montmul_p384.bignum_montmul_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.x86_64.bignum_montmul_p384_alt.bignum_montmul_p384_alt
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.x86_64.bignum_montsqr_p384.bignum_montsqr_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_montsqr_p384_alt.bignum_montsqr_p384_alt
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_mux.bignum_mux
  :
  Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result
    (Slice Std.U64)

opaque low.x86_64.bignum_neg_p384.bignum_neg_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_tomont_p384.bignum_tomont_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_tomont_p384_alt.bignum_tomont_p384_alt
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.p384_montjdouble.p384_montjdouble
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Result (Array Std.U64
    18#usize)

opaque low.x86_64.p384_montjdouble_alt.p384_montjdouble_alt
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Result (Array Std.U64
    18#usize)

opaque low.x86_64.p384_montjmixadd.p384_montjmixadd
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 18#usize)

opaque low.x86_64.p384_montjmixadd_alt.p384_montjmixadd_alt
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 18#usize)

/-! Whether the CPU runs pyca/verified-garbage's P-384 `d·G`, for key
generation and ECDSA's nonces, and its ECDSA verification, which read no
input, and its routines behind their Rust wrappers, whose contracts
`Rind.X86_64.VgP384` states. -/

opaque low.x86_64.p384_vg.MulBase.check
  : Result (Option low.x86_64.p384_vg.MulBase)

opaque low.x86_64.p384_vg.MulBase.public_key
  : low.x86_64.p384_vg.MulBase → Array Std.U8 48#usize →
    Result (Option (Array Std.U8 97#usize))

opaque low.x86_64.p384_vg.Verify.check
  : Result (Option low.x86_64.p384_vg.Verify)

opaque low.x86_64.p384_vg.Verify.ecdsa_verify
  :
  low.x86_64.p384_vg.Verify → Array Std.U8 97#usize → Array Std.U8 48#usize →
    Array Std.U8 96#usize → Result Bool

opaque low.x86_64.p384_montjscalarmul.p384_montjscalarmul
  :
  Array Std.U64 18#usize → Array Std.U64 6#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

opaque low.x86_64.p384_montjscalarmul_alt.p384_montjscalarmul_alt
  :
  Array Std.U64 18#usize → Array Std.U64 6#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

opaque low.x86_64.bignum_mod_n384.bignum_mod_n384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.p384_montjadd.p384_montjadd
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

opaque low.x86_64.p384_montjadd_alt.p384_montjadd_alt
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

/-- P-256's ECDSA key generation, which the signing theorems model. -/
opaque high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p256.StaticPrivateKey error.Error) × T0)

/-- P-384's ECDSA key generation, which the signing theorems model. -/
opaque high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p384.StaticPrivateKey error.Error) × T0)

/-! P-256's s2n-bignum routines. -/

opaque low.x86_64.bignum_tomont_p256.bignum_tomont_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_tomont_p256_alt.bignum_tomont_p256_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_demont_p256.bignum_demont_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_demont_p256_alt.bignum_demont_p256_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_add_p256.bignum_add_p256
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_montmul_p256.bignum_montmul_p256
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_montmul_p256_alt.bignum_montmul_p256_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_montsqr_p256.bignum_montsqr_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_montsqr_p256_alt.bignum_montsqr_p256_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_mod_n256.bignum_mod_n256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.p256_scalarmul.p256_scalarmul
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Array Std.U64 8#usize →
    Result (Array Std.U64 8#usize)

opaque low.x86_64.p256_scalarmul_alt.p256_scalarmul_alt
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Array Std.U64 8#usize →
    Result (Array Std.U64 8#usize)

opaque low.x86_64.bignum_inv_p256.bignum_inv_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_neg_p256.bignum_neg_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.p256_montjadd.p256_montjadd
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjadd_alt.p256_montjadd_alt
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjdouble.p256_montjdouble
  : Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjdouble_alt.p256_montjdouble_alt
  : Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjmixadd.p256_montjmixadd
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 8#usize
    → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjmixadd_alt.p256_montjmixadd_alt
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 8#usize
    → Result (Array Std.U64 12#usize)

/-! ECDSA's scalar arithmetic mod n, s2n-bignum's generic routines. -/

opaque low.x86_64.bignum_modadd.bignum_modadd
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.x86_64.bignum_demont.bignum_demont
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.bignum_modinv.bignum_modinv
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result ((Slice Std.U64) × (Slice Std.U64))

/-! P-256's generator multiplication's mixed addition, aws-lc's. -/

opaque low.x86_64.ecp_nistz256.p256_point_add_affine
  : Array Std.U64 12#usize → Array Std.U64 8#usize → Result (Array Std.U64 12#usize)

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

/-! The verifying key's caches of P, ..., 15P and 17P, ..., 31P, and the
signing key's of its encoded public key, which the ECDSA theorems take what
they need of as a hypothesis. -/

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

/-! P-256's key generation, which draws through a `dyn RandomSource`:
`Rind.X86_64.P256Dispatch` models it. -/

opaque mid.p256.PrivateKey.new_random
  : Result (core.result.Result mid.p256.PrivateKey error.Error)

/-! Whether the CPU runs pyca/verified-garbage's P-256, which reads no input,
and its routines behind their Rust wrappers, whose contracts
`Rind.X86_64.VgP256` states. -/

opaque low.x86_64.p256_vg.P256.check : Result (Option low.x86_64.p256_vg.P256)

opaque low.x86_64.p256_vg.P256.check_public_key : Result (Option low.x86_64.p256_vg.P256)

opaque low.x86_64.p256_vg.P256.check_ecdh : Result (Option low.x86_64.p256_vg.P256)

opaque low.x86_64.p256_vg.P256.public_key
  : low.x86_64.p256_vg.P256 → Array Std.U8 32#usize → Result (Option (Array Std.U8 65#usize))

opaque low.x86_64.p256_vg.P256.ecdh
  :
  low.x86_64.p256_vg.P256 → Array Std.U8 32#usize → Array Std.U8 65#usize → Result (Option
    (Array Std.U8 32#usize))

opaque low.x86_64.p256_vg.P256.verify
  :
  low.x86_64.p256_vg.P256 → Array Std.U8 65#usize → Array Std.U8 32#usize → Array Std.U8
    64#usize → Result Bool

/-! The other curves, which X25519's results never depend on. -/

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

/-! s2n-bignum's routines for RSA, transliterated to inline assembly. -/

opaque low.x86_64.bignum_negmodinv.bignum_negmodinv
  : Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.word_recip.word_recip : Std.U64 → Result Std.U64

opaque low.x86_64.bignum_montifier.bignum_montifier
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result ((Slice Std.U64) × (Slice Std.U64))

opaque low.x86_64.bignum_bitsize.bignum_bitsize
  : Slice Std.U64 → Result Std.Usize

opaque low.x86_64.bignum_optsub.bignum_optsub
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Std.U64 → Result
    (Slice Std.U64)

opaque low.x86_64.bignum_emontredc_8n.bignum_emontredc_8n
  :
  Slice Std.U64 → Slice Std.U64 → Std.U64 → Result (Std.U64 × (Slice
    Std.U64))

opaque low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Array Std.U64 32#usize
    → Result ((Slice Std.U64) × (Array Std.U64 32#usize))

opaque low.x86_64.bignum_kmul_32_64.bignum_kmul_32_64
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Array Std.U64 96#usize
    → Result ((Slice Std.U64) × (Array Std.U64 96#usize))

opaque low.x86_64.bignum_ksqr_16_32.bignum_ksqr_16_32
  :
  Slice Std.U64 → Slice Std.U64 → Array Std.U64 24#usize → Result ((Slice
    Std.U64) × (Array Std.U64 24#usize))

opaque low.x86_64.bignum_ksqr_32_64.bignum_ksqr_32_64
  :
  Slice Std.U64 → Slice Std.U64 → Array Std.U64 72#usize → Result ((Slice
    Std.U64) × (Array Std.U64 72#usize))

opaque low.x86_64.bignum_montmul.bignum_montmul
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.x86_64.bignum_montredc.bignum_montredc
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.bignum_modsub.bignum_modsub
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.bignum_mul.bignum_mul
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.bignum_add.bignum_add
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Std.U64 × (Slice Std.U64))

opaque low.x86_64.bignum_digitsize.bignum_digitsize
  : Slice Std.U64 → Result Std.Usize

opaque low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table
  : Slice Std.U64 → Slice Std.U64 → Std.U64 → Std.U64 → Std.U64 → Result (Slice Std.U64)

/-! aws-lc's Montgomery products, behind their Rust wrappers, which
`Rind.X86_64.RsaMont` states: `nohw_spec` restates rind's HOL Light proof of
`bn_mul_mont_nohw`, `mul4x_spec` and `mulx4x_spec` its Lean proofs of
`bn_mul4x_mont` and `bn_mulx4x_mont`, and `sqrx8x_spec` and `sqr8x_spec`
its Lean proofs of `bn_sqrx8x_mont` and `bn_sqr8x_mont`. -/

opaque low.x86_64.mont.nohw
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.mont.mul4x
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Std.U64 → Option low.x86_64.cpu.HaveBmi2Adx → Result (Slice Std.U64)

opaque low.x86_64.mont.sqr8x
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Std.U64 → Option
    low.x86_64.cpu.HaveBmi2Adx → Result (Slice Std.U64)

/-! aws-lc's `bn_power5` and `bn_powerx5`, which `mont_exp`'s Rust runs at each
width that is a multiple of eight words, but for 16 and 32 with BMI2 and ADX,
and the RSAZ exponentiations, which `PosInt` runs in place of `mont_exp` only
without ADX or at the widths its AVX-512 IFMA path takes. No proof covers
them, and none reaches them: each theorem's hypotheses rule out the paths
that call them. -/

opaque low.x86_64.mont_exp.power5
  : Slice Std.U64 → Slice low.x86_64.mont_exp.Row → Slice Std.U64 → Std.U64 → Std.U64 →
    Option low.x86_64.cpu.HaveBmi2Adx → Result (Slice Std.U64)

opaque low.x86_64.mont_exp.power5_table
  : Slice Std.U64 → Std.Usize → Std.Usize → Result (alloc.vec.Vec low.x86_64.mont_exp.Row)

opaque low.posint.PosInt.mod_exp_rsaz {N : Std.Usize}
  : low.posint.PosInt N → low.x86_64.rsaz.Rsaz → low.posint.PosInt N → low.posint.PosInt N →
    low.posint.PosInt N → Std.U64 → Result (Option (low.posint.PosInt N))

opaque low.posint.PosInt.mod_exp_pair_rsaz {N : Std.Usize}
  : low.x86_64.rsaz_avx512.RsazAvx512 → low.posint.ModExp N → low.posint.ModExp N →
    Result ((low.posint.PosInt N) × (low.posint.PosInt N))

/-! ML-KEM's polynomial routines, which the translated wrappers in
`low::x86_64::mlkem` call after checking the CPU: with AVX2, s2n-bignum's
routines, whose contracts `Rind.X86_64.MlKemRoutines` states, the NTTs and
mulcache taking the wrappers' `Q_DATA`, and mlkem-native's AVX2 compression,
behind wrappers that pass their tables themselves; without it,
`low::generic::mlkem_poly`, a port of mlkem-native's portable C, and for
12-bit unpacking and compression `low::generic::mlkem`'s Rust, whose
unpacking `Rind/Aarch64/MlKemGeneric.lean` proves on aarch64; its
reordering is a no-op in natural order. `Rind.X86_64.MlKemPortable` proves
the x86_64 fallback's reduction and Montgomery conversion wrappers. -/

opaque low.x86_64.mlkem_ntt.mlkem_ntt
  : low.generic.mlkem.MlkemPoly → low.x86_64.mlkem.QData → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_intt.mlkem_intt
  : low.generic.mlkem.MlkemPoly → low.x86_64.mlkem.QData → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_mulcache_compute.mlkem_mulcache_compute
  : low.generic.mlkem.MlkemMulCache → low.generic.mlkem.MlkemPoly → low.x86_64.mlkem.QData →
    Result low.generic.mlkem.MlkemMulCache

opaque low.x86_64.mlkem_basemul_k2.mlkem_basemul_k2
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 2#usize →
    Array low.generic.mlkem.MlkemPoly 2#usize → Array low.generic.mlkem.MlkemMulCache 2#usize → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_basemul_k3.mlkem_basemul_k3
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 3#usize →
    Array low.generic.mlkem.MlkemPoly 3#usize → Array low.generic.mlkem.MlkemMulCache 3#usize → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_basemul_k4.mlkem_basemul_k4
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 4#usize →
    Array low.generic.mlkem.MlkemPoly 4#usize → Array low.generic.mlkem.MlkemMulCache 4#usize → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_reduce.mlkem_reduce
  : low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_tomont.mlkem_tomont
  : low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_frombytes.mlkem_frombytes
  : low.generic.mlkem.MlkemPoly → Array Std.U8 384#usize → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_tobytes.mlkem_tobytes
  : Array Std.U8 384#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 384#usize)

opaque low.x86_64.mlkem_unpack.mlkem_unpack
  : low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemPoly

opaque low.x86_64.mlkem_compress.mlkem_compress_d4
  : Array Std.U8 128#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 128#usize)

opaque low.x86_64.mlkem_compress.mlkem_compress_d5
  : Array Std.U8 160#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 160#usize)

opaque low.x86_64.mlkem_compress.mlkem_compress_d10
  : Array Std.U8 320#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 320#usize)

opaque low.x86_64.mlkem_compress.mlkem_compress_d11
  : Array Std.U8 352#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 352#usize)

opaque low.generic.mlkem_poly.mlkem_ntt
  : low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemPoly

opaque low.generic.mlkem_poly.mlkem_intt
  : low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemPoly

opaque low.generic.mlkem_poly.mlkem_mulcache_compute
  : low.generic.mlkem.MlkemMulCache → low.generic.mlkem.MlkemPoly → Result low.generic.mlkem.MlkemMulCache

opaque low.generic.mlkem_poly.mlkem_basemul_k2
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 2#usize →
    Array low.generic.mlkem.MlkemPoly 2#usize → Array low.generic.mlkem.MlkemMulCache 2#usize → Result low.generic.mlkem.MlkemPoly

opaque low.generic.mlkem_poly.mlkem_basemul_k3
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 3#usize →
    Array low.generic.mlkem.MlkemPoly 3#usize → Array low.generic.mlkem.MlkemMulCache 3#usize → Result low.generic.mlkem.MlkemPoly

opaque low.generic.mlkem_poly.mlkem_basemul_k4
  : low.generic.mlkem.MlkemPoly → Array low.generic.mlkem.MlkemPoly 4#usize →
    Array low.generic.mlkem.MlkemPoly 4#usize → Array low.generic.mlkem.MlkemMulCache 4#usize → Result low.generic.mlkem.MlkemPoly

opaque low.generic.mlkem_poly.mlkem_tobytes
  : Array Std.U8 384#usize → low.generic.mlkem.MlkemPoly → Result (Array Std.U8 384#usize)

/-- The rejection sampler's wrapper, whose 4096-byte table is too long a
literal for Lean to elaborate, so the translation leaves it opaque.
`admin/prove` checks the table is s2n-bignum's, and that the wrapper is this
one, which passes it with AVX2:

```rust
pub(crate) fn mlkem_rej_uniform_vartime(r: &mut MlkemPoly, input: &[u8]) -> u64 {
    match HaveAvx2::check() {
        Some(_) => super::mlkem_rej_uniform_vartime::mlkem_rej_uniform_vartime(
            r,
            input,
            &MLKEM_REJ_UNIFORM_TABLE,
        ),
        None => portable::mlkem_rej_uniform_vartime(r, input),
    }
}

```
-/
opaque low.x86_64.mlkem.mlkem_rej_uniform_vartime
  : low.generic.mlkem.MlkemPoly → Slice Std.U8 → Result (Std.U64 × low.generic.mlkem.MlkemPoly)

/-- Whether ML-KEM-768's key generation interleaves its matrix sampling with
its noise and public-key hash, a check of the CPU that reads no input,
modelled by hand, since the translation leaves `crate::low` opaque.
`admin/prove` fails unless this quote is still that Rust:

```rust
pub(crate) fn mlkem_keygen_interleaves() -> bool {
    use x86_64::cpu::{HaveAvx2, HaveAvx512Vl};

    HaveAvx2::check().is_some() && HaveAvx512Vl::check().is_none()
}

```
-/
def low.mlkem_keygen_interleaves : Result Bool := do
  let a ← low.x86_64.cpu.HaveAvx2.check
  if a.isSome then
    let b ← low.x86_64.cpu.HaveAvx512Vl.check
    ok b.isNone
  else ok false

/-! s2n-bignum's ML-DSA routines, transliterated to inline assembly, which
`Rind.X86_64.MlDsaRoutines` states. -/

opaque low.x86_64.mldsa_ntt.mldsa_ntt : Array I32 256#usize → Array I32 624#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_intt.mldsa_intt : Array I32 256#usize → Array I32 624#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_nttunpack.mldsa_nttunpack : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_pointwise.mldsa_pointwise :
  Array I32 256#usize → Array I32 256#usize → Array I32 256#usize → Array I32 16#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4 :
  Array I32 256#usize → Array low.generic.mldsa_poly.MldsaPoly 4#usize →
    Array low.generic.mldsa_poly.MldsaPoly 4#usize → Array I32 624#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5 :
  Array I32 256#usize → Array low.generic.mldsa_poly.MldsaPoly 5#usize →
    Array low.generic.mldsa_poly.MldsaPoly 5#usize → Array I32 624#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7 :
  Array I32 256#usize → Array low.generic.mldsa_poly.MldsaPoly 7#usize →
    Array low.generic.mldsa_poly.MldsaPoly 7#usize → Array I32 624#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_reduce.mldsa_reduce : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_caddq.mldsa_caddq : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_chknorm.mldsa_chknorm : Array I32 256#usize → U64 → Result U64

opaque low.x86_64.mldsa_decompose_32.mldsa_decompose_32 :
  Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize × Array I32 256#usize)

opaque low.x86_64.mldsa_decompose_88.mldsa_decompose_88 :
  Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize × Array I32 256#usize)

opaque low.x86_64.mldsa_poly_use_hint_32.mldsa_poly_use_hint_32 :
  Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_poly_use_hint_88.mldsa_poly_use_hint_88 :
  Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_polyz_unpack_17.mldsa_polyz_unpack_17 :
  Array I32 256#usize → Array U8 576#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_polyz_unpack_19.mldsa_polyz_unpack_19 :
  Array I32 256#usize → Array U8 640#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_rej_uniform_vartime.mldsa_rej_uniform_vartime :
  Array I32 256#usize → Array U8 840#usize → Array U8 2048#usize → Result (U64 × Array I32 256#usize)

opaque low.x86_64.mldsa_rej_uniform_eta2_vartime.mldsa_rej_uniform_eta2_vartime :
  Array I32 256#usize → Array U8 136#usize → Array U8 2048#usize → Result (U64 × Array I32 256#usize)

opaque low.x86_64.mldsa_rej_uniform_eta4_vartime.mldsa_rej_uniform_eta4_vartime :
  Array I32 256#usize → Array U8 272#usize → Array U8 2048#usize → Result (U64 × Array I32 256#usize)

/-! ML-DSA's portable routines, which only a CPU without AVX2 runs, and which no
theorem covers: each takes AVX2 as a hypothesis. -/

opaque low.generic.mldsa_poly.mldsa_ntt : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.generic.mldsa_poly.mldsa_intt : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.generic.mldsa_poly.mldsa_nttunpack : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.generic.mldsa_poly.mldsa_reduce : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.generic.mldsa_poly.mldsa_caddq : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.generic.mldsa_poly.mldsa_pointwise : Array I32 256#usize → Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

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

opaque low.generic.mldsa_poly.mldsa_chknorm : Array I32 256#usize → U64 → Result U64

opaque low.generic.mldsa_poly.mldsa_decompose_32 : Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize × Array I32 256#usize)

opaque low.generic.mldsa_poly.mldsa_decompose_88 : Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize × Array I32 256#usize)

opaque low.generic.mldsa_poly.mldsa_poly_use_hint_32 : Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

opaque low.generic.mldsa_poly.mldsa_poly_use_hint_88 : Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

opaque low.generic.mldsa_poly.mldsa_polyz_unpack_17 : Array I32 256#usize → Array U8 576#usize → Result (Array I32 256#usize)

opaque low.generic.mldsa_poly.mldsa_polyz_unpack_19 : Array I32 256#usize → Array U8 640#usize → Result (Array I32 256#usize)

/-! pyca/verified-garbage's ML-KEM-768 routines, behind their Rust wrappers,
whose contracts `Rind.X86_64.VgMlKem` states, and the checks for the CPU
features they need. -/

opaque low.x86_64.mlkem768_vg.Encaps.check : Result (Option low.x86_64.mlkem768_vg.Encaps)

opaque low.x86_64.mlkem768_vg.KeyPair.check : Result (Option low.x86_64.mlkem768_vg.KeyPair)

opaque low.x86_64.mlkem768_vg.Encaps.check_ek
  : low.x86_64.mlkem768_vg.Encaps → Array Std.U8 1184#usize → Result Bool

opaque low.x86_64.mlkem768_vg.Encaps.encaps
  :
  low.x86_64.mlkem768_vg.Encaps → Array Std.U8 1184#usize → Option (Array
    Std.U8 32#usize) → Array Std.U8 32#usize → Result (Option ((Array
    Std.U8 32#usize) × (Array Std.U8 1088#usize)))

opaque low.x86_64.mlkem768_vg.KeyPair.keygen
  :
  low.x86_64.mlkem768_vg.KeyPair → Array Std.U8 64#usize → Result (Option
    (Array Std.U8 2400#usize))

opaque low.x86_64.mlkem768_vg.KeyPair.decaps
  :
  low.x86_64.mlkem768_vg.KeyPair → Array Std.U8 2400#usize → Array Std.U8
    1088#usize → Result (Option (Array Std.U8 32#usize))

/-! RSA's PKCS#1 encoding, which a key keeps and no theorem reads. -/

opaque high.rsa.VerifyingKey.to_pkcs1_der
  :
  high.rsa.VerifyingKey → Slice Std.U8 → Result ((core.result.Result (Slice
    Std.U8) error.Error) × (Slice Std.U8))

/-- Whether the CPU runs pyca/verified-garbage's AVX-512 IFMA X25519 and
Ed25519, and the wrappers of those routines, whose contracts
`Rind.X86_64.VgCurve25519` restates. -/
opaque low.x86_64.curve25519_ifma.Curve25519Ifma.check : Result (Option low.x86_64.curve25519_ifma.Curve25519Ifma)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.x25519
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.x25519_base
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.ed25519_key_pair
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U8 32#usize → Result (Array Std.U8 64#usize × Array Std.U8 32#usize)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.ed25519_sign
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U8 64#usize → Array Std.U8 32#usize → Slice Std.U8 →
    Result (Array Std.U8 64#usize)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.ed25519_verify
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Result Bool

/-- Whether the CPU runs the AVX-IFMA re-encoding of pyca/verified-garbage's
X25519 and Ed25519 verification, and those routines, whose contracts
`Rind.X86_64.AvxIfmaCurve25519` restates. -/
opaque low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check : Result (Option low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma)

opaque low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.x25519
  : low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma → Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.ed25519_verify
  : low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma → Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Result Bool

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
which `Rind.Der.Oid` evaluates:

```rust
    fn oid() -> asn1::ObjectId {
        asn1::oid::id_prime256v1.clone()
    }

    fn oid() -> asn1::ObjectId {
        asn1::oid::secp384r1.clone()
    }

```
-/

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

/-- An RSA modulus and exponent `Rind.Der` decoded, as this translation's
result: the same slices. -/
def componentsOfDer :
    core.result.Result (Slice Std.U8 × Slice Std.U8) rind.der.error.Error →
    core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error
  | .Ok p => .Ok p
  | .Err e => .Err (errOfDer e)

/-- `rsa::pkcs1_components`, `Rind.Der`'s. -/
def high.rsa.pkcs1_components (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.pkcs1_components der
  ok (componentsOfDer r)

/-- `rsa::spki_components`, `Rind.Der`'s. -/
def high.rsa.spki_components (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.spki_components der
  ok (componentsOfDer r)

/-- An RSA private key's components `Rind.Der` decoded, as this translation's
result: the same slices. -/
def privateComponentsOfDer :
    core.result.Result rind.der.high.rsa.Components rind.der.error.Error →
    core.result.Result high.rsa.Components error.Error
  | .Ok c => .Ok ⟨c.n, c.e, c.d, c.p, c.q, c.dp, c.dq, c.qi⟩
  | .Err e => .Err (errOfDer e)

/-- `rsa::pkcs8_private_components`, `Rind.Der`'s. -/
def high.rsa.pkcs8_private_components (der : Slice Std.U8) :
    Result (core.result.Result high.rsa.Components error.Error) := do
  let r ← rind.der.high.rsa.pkcs8_private_components der
  ok (privateComponentsOfDer r)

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

opaque low.x86_64.p521_jmixadd.p521_jmixadd :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 18#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jmixadd_alt.p521_jmixadd_alt :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 18#usize → Result (Array Std.U64 27#usize)

/-! SLH-DSA's multi-lane hashing: which kernel runs, the eight-way SHA-256
entry point, and the multi-way SHAKE256 glue, whose function-pointer
dispatch Aeneas cannot translate. No proof assumes anything about them yet. -/

opaque low.generic.keccak4x.sha3_keccak8x_available : Result Bool

opaque low.x86_64.sha256x8.sha256_finish_x8 :
  Array Std.U32 8#usize → Slice (Slice Std.U8) → Array Std.U8 8#usize →
    Result (Array (Array Std.U8 32#usize) 8#usize)

opaque mid.sha3.shake256_xn {OUT : Std.Usize} {P : Std.Usize} :
  Slice (Array (Slice Std.U8) P) → Slice (Array Std.U8 OUT) →
    Result (Slice (Array Std.U8 OUT))

end rind.x86_64
