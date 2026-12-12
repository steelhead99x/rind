module
public import Rind.X86_64.VaesCipher
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# BoringSSL's VAES update kernels at the Rust boundary

`VaesKernel::cipher` (`low/x86_64/aes_gcm_vaes.rs`) passes its whole blocks
(AVX2) or its whole buffer (AVX-512) to one of rind's copies of BoringSSL's
`aes_gcm_{enc,dec}_update_vaes_*` kernels, which `AesGcmModel.lean` leaves
opaque as `VaesKernel.update`. `avx2_update_spec` and `avx512_update_spec`
restate rind's Lean theorems of each pair about that call, and `avx2_bulk`
and `avx512_bulk` prove the wrapper's contract, `VaesBulkSpec`, from them, so
the VAES tiers' seal and open need no hypothesis about the kernels.
-/

namespace rind.x86_64

open low.x86_64.aes_gcm_vaes

/-- The `k`th 16 bytes of `bytes`, as a vector load reads them. -/
def blockAt (bytes : List U8) (k : Nat) : BitVec 128 := loadBytes ((bytes.drop (16 * k)).take 16)

/-- `update`, rind's Lean theorem in `Rind/X86_64/AesGcmAvx2Update.lean`,
which the same build checks: rind's copies of BoringSSL's
`aes_gcm_enc_update_vaes_avx2` (`ENC`) and `aes_gcm_dec_update_vaes_avx2`,
as rind's Linux release build emits them, run in rind's extension of
pyca/verified-garbage's x86_64 model, write over each 16 bytes of `bulk` its
AES-CTR output from the counter block in memory, each later block's counter
incremented modulo `2^32`, and leave in the accumulator 16 bytes past it the
GHASH, under the key whose powers the table holds, of the ciphertext blocks
from the accumulator's value; the counter block stays in place. Both blocks
are as memory holds them, so their byte-reversed forms are GHASH's and the
counter's arithmetic order.

Its hypotheses hold for every call `VaesKernel::cipher` makes on the AVX2
tier: `bulk` is a `&mut` slice, so disjoint from the round keys, the table,
the counter and accumulator, and the stack, and a whole number of blocks
(`len & !15`); `key.key_len()` is the key's length in bytes, from which the
kernels find the last round key; the round keys are `HwKey`'s, at the start
of BoringSSL's `AES_KEY` layout `as_aes_key` passes; the table is the
`Htable` `VaesKernel.new` models, its blocks in order, each read as two
little-endian words, of which the kernels read the first twelve; the
counter and accumulator are `State`'s two blocks, `repr(C)` and in order;
and the kernels' one push of `r12` lands in the caller's frame below the
stack pointer, as Aeneas's model takes every call's frame to. As no Rust
object wraps the address space, each of the others lies past the buffer's
end, modulo `2^64`, as the theorem's offset hypotheses require, which bound
`bulk`'s length more tightly than `hbig`, the range of a `usize`.
`admin/prove lean` checks that the theorem's programs are the Linux build's
objects. The restatement, and that the wrapper passes the pointers and length
the theorem names, are trusted. -/
axiom avx2_update_spec (ENC : Bool) (h : U128) (t : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (counter xi : BitVec 128) (bulk : List U8) (h16 : bulk.length % 16 = 0) (hbig : bulk.length < 2 ^ 64) :
    ∃ xi' out, VaesKernel.update ENC (VaesKernel.new h (.Avx2 t)) hk counter xi bulk = ok (counter, xi', out) ∧
      out.length = bulk.length ∧
      (∀ k < bulk.length / 16, blockAt out k =
        aesEncrypt alg kw (reverseBytesQuad32 (inc32 (reverseBytesQuad32 counter) k)) ^^^ blockAt bulk k) ∧
      toPoly (reverseBytesQuad32 xi') = ghashPoly (toPoly h.bv) (toPoly (reverseBytesQuad32 xi))
        ((List.range (bulk.length / 16)).map fun k =>
          toPoly (reverseBytesQuad32 (blockAt (if ENC then out else bulk) k)))

theorem byte_blockAt (l : List U8) (k : Nat) {i : Nat} (hi : i < 16) :
    byte (blockAt l k) i = (bvs l)[16 * k + i]! := by
  rw [blockAt, loadBytes, List.map_take, List.map_drop, byte_leBytesToQuad32 _ hi,
    getElem!_take_drop _ _ _ _ hi]

/-- Zeros past a short block's bytes change nothing a load reads. -/
theorem loadBytes_pad (b : List U8) : loadBytes (b ++ List.replicate (16 - b.length) 0#u8) = loadBytes b := by
  apply eq_of_byte_eq
  intro i hi
  rw [loadBytes, loadBytes, byte_leBytesToQuad32 _ hi, byte_leBytesToQuad32 _ hi, List.map_append,
    List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
  by_cases hb : i < b.length
  · rw [List.getElem?_append_left (by simpa using hb)]
  · have hb' : (b.map (·.bv)).length ≤ i := by simpa using hb
    rw [List.getElem?_append_right hb', List.getElem?_eq_none hb']
    simp only [List.length_map, List.map_replicate, List.getElem?_replicate]
    split <;> rfl

/-- GHASH's blocks of any bytes are the byte-reversed loads of each 16,
the last zero-padded. -/
theorem padBlocks_blockAt (l : List U8) :
    (padBlocks l).map toPoly =
      (List.range ((l.length + 15) / 16)).map fun k => toPoly (reverseBytesQuad32 (blockAt l k)) := by
  have hr := chunksRest_length 16 l
  have hw : ((chunksOf 16 l).map blockBE).map toPoly =
      (List.range (l.length / 16)).map fun k => toPoly (reverseBytesQuad32 (blockAt l k)) := by
    simp only [chunksOf, List.map_map]; rfl
  rw [padBlocks, List.map_append, hw]
  split
  · rename_i he
    rw [he] at hr
    rw [show (l.length + 15) / 16 = l.length / 16 by simp at hr; omega, List.map_nil, List.append_nil]
  · rename_i he
    have hne : l.length % 16 ≠ 0 := fun h0 => he (List.eq_nil_of_length_eq_zero (by rw [hr, h0]))
    have ht : tailBlock (chunksRest 16 l) = reverseBytesQuad32 (blockAt l (l.length / 16)) := by
      rw [tailBlock, blockBE, loadBytes_pad, blockAt, ← chunksRest,
        List.take_of_length_le (by rw [hr]; omega)]
    rw [show (l.length + 15) / 16 = l.length / 16 + 1 by omega, List.range_succ, List.map_append,
      List.map_singleton, List.map_singleton, ht]

theorem length_lt_two_pow (n : Nat) (h : n ≤ Usize.max) : n < 2 ^ 64 := by
  have hs := Usize.max_succ_eq_pow
  rcases System.Platform.numBits_eq with e | e <;> rw [e] at hs <;> omega

/-- The AVX2 kernels meet the naked call's contract for a table made from
the hash key. -/
theorem avx2_bulk (ENC : Bool) (h : U128) (t : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (hh : toPoly h.bv = polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (j0 : Quad32) (inout : Slice U8) :
    VaesBulkSpec ENC (VaesKernel.new h (.Avx2 t)) hk alg kw j0 inout := by
  intro c _
  have hn : (inout.val.take ((VaesKernel.new h (.Avx2 t)).bulkLen inout.length)).length =
      16 * (inout.length / 16) := by
    have hle : 16 * (inout.length / 16) ≤ inout.val.length := by
      change 16 * (inout.length / 16) ≤ inout.length; omega
    simp only [VaesKernel.bulkLen, VaesKernel.new, List.length_take]
    exact Nat.min_eq_left hle
  have hbig : (inout.val.take ((VaesKernel.new h (.Avx2 t)).bulkLen inout.length)).length < 2 ^ 64 :=
    length_lt_two_pow _ (le_trans (List.length_take_le' _ _) inout.property)
  generalize inout.val.take ((VaesKernel.new h (.Avx2 t)).bulkLen inout.length) = bulk at hn hbig ⊢
  have h16 : bulk.length % 16 = 0 := by rw [hn]; omega
  obtain ⟨xi', out, hu, hl, hblocks, hacc⟩ := avx2_update_spec ENC h t hk alg kw hkey
    (reverseBytesQuad32 (inc32 j0 1)) (reverseBytesQuad32 c) bulk h16 hbig
  refine ⟨reverseBytesQuad32 xi', out, ?_, ?_, ?_⟩
  · rw [reverseBytesQuad32_involutive]; exact hu
  · apply eq_gctr
    · simp only [bvs, List.length_map, hl]
    · intro j hj
      have hj' : j < bulk.length := by simpa [bvs] using hj
      have hk : j / 16 < bulk.length / 16 := by omega
      have he := congrArg (byte · (j % 16)) (hblocks (j / 16) hk)
      simp only [byte_xor, byte_blockAt _ _ (Nat.mod_lt j (by omega)), Nat.div_add_mod,
        reverseBytesQuad32_involutive] at he
      rw [he, ksByte, BitVec.xor_comm]
  · have hX : (if ENC then out else bulk).length = bulk.length := by split <;> simp [hl]
    rw [← hh, hacc, reverseBytesQuad32_involutive, padBlocks_blockAt, hX,
      show (bulk.length + 15) / 16 = bulk.length / 16 by omega]

/-- Separate-tag sealing on the AVX2 tier, whose VAES kernel's table is made
from the hash key `h`. -/
theorem aes_gcm_seal_avx2 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (h : U128) (token : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
    (vale : low.x86_64.aes_gcm_avx.AvxKernel)
    (hh : toPoly h.bv = polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0)))
    (ht : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0)))
      (VaesKernel.new h (.Avx2 token)).lowPowers)
    (nonce : aead.Nonce) (aad inout : Slice U8) :
    AesGcmSealSpec ⟨.Hw hk, .VaesAvx2 (VaesKernel.new h (.Avx2 token)) vale⟩ alg raw nonce aad inout :=
  aes_gcm_seal_avx2_of_bulk he hk alg raw hw hlen _ vale ht nonce aad inout
    fun j0 _ => avx2_bulk true h token hk alg _ hw hh j0 inout

/-- Separate-tag opening on the AVX2 tier, whose VAES kernel's table is made
from the hash key `h`, with Vale's prepared key for short opens. -/
theorem aes_gcm_open_separate_tag_avx2 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (h : U128) (token : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
    (vale : low.x86_64.aes_gcm_avx.AvxKernel)
    (hv : alg ≠ .AES_192 → KernelKeys alg hk (seqNat8ToSeqNat32LE raw) vale)
    (hh : toPoly h.bv = polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0)))
    (ht : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0)))
      (VaesKernel.new h (.Avx2 token)).lowPowers)
    (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (inout : Slice U8) :
    AesGcmOpenSpec ⟨.Hw hk, .VaesAvx2 (VaesKernel.new h (.Avx2 token)) vale⟩ alg raw nonce aad tag inout :=
  aes_gcm_open_separate_tag_avx2_of_bulk he hheld hk alg raw hw hlen _ vale hv ht nonce aad tag inout
    fun j0 _ => avx2_bulk false h token hk alg _ hw hh j0 inout

/-- `update`, rind's Lean theorem in `Rind/X86_64/AesGcmAvx512Update.lean`,
which the same build checks: rind's copies of BoringSSL's
`aes_gcm_enc_update_vaes_avx512` (`ENC`) and `aes_gcm_dec_update_vaes_avx512`,
as rind's Linux release build emits them, run in rind's extension of
pyca/verified-garbage's x86_64 model, XOR each byte of `bulk`, of any length,
with GCTR's keystream from the counter block in memory, each later block's
counter incremented modulo `2^32`, and leave in the accumulator 16 bytes past
it the GHASH, under the key whose powers the table holds, of the ciphertext's
blocks from the accumulator's value, the last zero-padded; the counter block
stays in place. Both blocks are as memory holds them, as for
`avx2_update_spec`.

Its hypotheses hold for every call `VaesKernel::cipher` makes on the AVX-512
tier, as `avx2_update_spec`'s do on the AVX2 tier, but that `bulk` is the
whole buffer, of any length, and the kernels read all sixteen of the table's
blocks, the key's powers from the sixteenth down. `admin/prove lean` checks
that the theorem's programs are the Linux build's objects. The restatement,
and that the wrapper passes the pointers and length the theorem names, are
trusted. -/
axiom avx512_update_spec (ENC : Bool) (h : U128) (t : low.x86_64.cpu.HaveAvx512ForAesGcm)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (counter xi : BitVec 128) (bulk : List U8) (hbig : bulk.length < 2 ^ 64) :
    ∃ xi' out, VaesKernel.update ENC (VaesKernel.new h (.Avx512 t)) hk counter xi bulk = ok (counter, xi', out) ∧
      out.length = bulk.length ∧
      (∀ k < bulk.length, (bvs out)[k]! = (bvs bulk)[k]! ^^^
        byte (aesEncrypt alg kw (reverseBytesQuad32 (inc32 (reverseBytesQuad32 counter) (k / 16)))) (k % 16)) ∧
      toPoly (reverseBytesQuad32 xi') = ghashPoly (toPoly h.bv) (toPoly (reverseBytesQuad32 xi))
        ((List.range ((bulk.length + 15) / 16)).map fun k =>
          toPoly (reverseBytesQuad32 (blockAt (if ENC then out else bulk) k)))

/-- The AVX-512 kernels meet the naked call's contract for a table made from
the hash key. -/
theorem avx512_bulk (ENC : Bool) (h : U128) (t : low.x86_64.cpu.HaveAvx512ForAesGcm)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (hh : toPoly h.bv = polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (j0 : Quad32) (inout : Slice U8) :
    VaesBulkSpec ENC (VaesKernel.new h (.Avx512 t)) hk alg kw j0 inout := by
  intro c _
  have hbig : (inout.val.take ((VaesKernel.new h (.Avx512 t)).bulkLen inout.length)).length < 2 ^ 64 :=
    length_lt_two_pow _ (le_trans (List.length_take_le' _ _) inout.property)
  generalize inout.val.take ((VaesKernel.new h (.Avx512 t)).bulkLen inout.length) = bulk at hbig ⊢
  obtain ⟨xi', out, hu, hl, hbytes, hacc⟩ := avx512_update_spec ENC h t hk alg kw hkey
    (reverseBytesQuad32 (inc32 j0 1)) (reverseBytesQuad32 c) bulk hbig
  refine ⟨reverseBytesQuad32 xi', out, ?_, ?_, ?_⟩
  · rw [reverseBytesQuad32_involutive]; exact hu
  · apply eq_gctr
    · simp only [bvs, List.length_map, hl]
    · intro j hj
      rw [hbytes j (by simpa [bvs] using hj), reverseBytesQuad32_involutive, ksByte]
  · have hX : (if ENC then out else bulk).length = bulk.length := by split <;> simp [hl]
    rw [← hh, hacc, reverseBytesQuad32_involutive, padBlocks_blockAt, hX]

/-- A kernel made from the hash key `h` holds its sixteen powers. -/
theorem avx512Powers_of (t : low.x86_64.ghash.GhashTableAvx512) (h : U128)
    (token : low.x86_64.cpu.HaveAvx512ForAesGcm) (hv : t.vaes = VaesKernel.new h (.Avx512 token)) :
    Avx512Powers (toPoly h.bv) t := by
  obtain ⟨s, hp, hs⟩ := avx512_powers h token
  exact ⟨s, hv ▸ hp, hs⟩

/-- Separate-tag sealing on the AVX-512 tier, whose VAES kernel's table is
made from the hash key `h`. -/
theorem aes_gcm_seal_avx512 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (t : low.x86_64.ghash.GhashTableAvx512) (h : U128) (token : low.x86_64.cpu.HaveAvx512ForAesGcm)
    (hv : t.vaes = VaesKernel.new h (.Avx512 token))
    (hh : toPoly h.bv = polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0)))
    (htc : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) t.vaes.lowPowers)
    (hvgc : ∀ c, t.vg = some c → VgCellFor c hk) (nonce : aead.Nonce) (aad inout : Slice U8) :
    AesGcmSealSpec ⟨.Hw hk, .Avx512 t⟩ alg raw nonce aad inout :=
  aes_gcm_seal_avx512_of_bulk he hk alg raw hw hlen t (hh ▸ avx512Powers_of t h token hv) htc hvgc nonce aad inout
    fun j0 _ => hv ▸ avx512_bulk true h token hk alg _ hw hh j0 inout

/-- Separate-tag opening on the AVX-512 tier, whose VAES kernel's table is
made from the hash key `h`. -/
theorem aes_gcm_open_separate_tag_avx512 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (t : low.x86_64.ghash.GhashTableAvx512) (h : U128) (token : low.x86_64.cpu.HaveAvx512ForAesGcm)
    (hv : t.vaes = VaesKernel.new h (.Avx512 token))
    (hh : toPoly h.bv = polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0)))
    (htc : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) t.vaes.lowPowers)
    (hvgc : ∀ c, t.vg = some c → VgCellFor c hk) (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (inout : Slice U8) :
    AesGcmOpenSpec ⟨.Hw hk, .Avx512 t⟩ alg raw nonce aad tag inout :=
  aes_gcm_open_separate_tag_avx512_of_bulk he hheld hk alg raw hw hlen t (hh ▸ avx512Powers_of t h token hv) htc
    hvgc nonce aad tag inout fun j0 _ => hv ▸ avx512_bulk false h token hk alg _ hw hh j0 inout

/-- info: 'rind.x86_64.aes_gcm_seal_avx2' depends on axioms: [propext, Classical.choice, Quot.sound, avx2_update_spec] -/
#guard_msgs in
#print axioms aes_gcm_seal_avx2

/--
info: 'rind.x86_64.aes_gcm_seal_avx512' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx512_update_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec,
 vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec]
-/
#guard_msgs in
#print axioms aes_gcm_seal_avx512

/--
info: 'rind.x86_64.aes_gcm_open_separate_tag_avx512' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 avx512_update_spec,
 rind.x86_64.ct_compare_16_generated,
 rind.x86_64.ct_compare_bytes_generated,
 vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec,
 vg_aes_gcm_prepare_vpclmul_avx512_spec]
-/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag_avx512

end rind.x86_64
