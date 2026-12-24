module
public import Rind.Aarch64.GhashPmull
public import Rind.Aarch64.AesGcmShortSail
public import Rind.Aarch64.AesKey
public import Rind.GcmSpec
public import VgOwned.Proof.Mont.PairMem
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial

/-!
# rind's one-pass AES-GCM for short messages on aarch64

The assembly of `Rind.Aarch64.AesGcmShortAsm` returns the tag and message that
Vale's `gctr_encrypt_LE` and `gcm_hash` give (`adapter_spec`), and `short`,
Aeneas's translation, picks the routine of the key's size (`short_spec`).
-/

local notation "P" => Polynomial (ZMod 2)

set_option maxRecDepth 20000

namespace rind.aarch64.short
open rind.aarch64.aes hiding Keys

open rind.aarch64.pmull

/-! ## Bytes -/

theorem getLsbD_loadBytes (l : List U8) {k : Nat} (hk : k < 128) :
    (loadBytes l).getLsbD k = (decide (k / 8 < l.length) && (l[k / 8]!).bv.getLsbD (k % 8)) := by
  rw [loadBytes, getLsbD_leBytesToQuad32 _ hk]
  by_cases h : k / 8 < l.length
  · simp [h]
  · simp only [h, decide_false, Bool.false_and, List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (show l.length ≤ k / 8 by omega), Option.map_none, Option.getD_none]
    change (0#8).getLsbD (k % 8) = false; simp

/-- Zeros after the bytes load nothing. -/
theorem loadBytes_append_zeros (l : List U8) (n : Nat) : loadBytes (l ++ List.replicate n 0#u8) = loadBytes l := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_loadBytes _ hk, getLsbD_loadBytes _ hk]
  by_cases h : k / 8 < l.length
  · simp [h, show k / 8 < l.length + n by omega]
  · simp only [h, decide_false, Bool.false_and, List.length_append, List.length_replicate]
    by_cases h2 : k / 8 < l.length + n
    · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega : l.length ≤ k / 8),
        show k / 8 - l.length < n by omega]
    · simp [h2]

theorem storeBytes_val (v : BitVec 128) : (storeBytes v).val = (leQuad32ToBytes v).map fun b => (⟨b⟩ : U8) := by
  simp [storeBytes, Std.Array.from_val]

theorem length_storeBytes (v : BitVec 128) : (storeBytes v).val.length = 16 := by simp

theorem storeBytes_getElem! (v : BitVec 128) {i : Nat} (hi : i < 16) : ((storeBytes v).val[i]!).bv = byte v i := by
  have h1 : i < (leQuad32ToBytes v).length := by simp [leQuad32ToBytes]; omega
  rw [storeBytes_val, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1]
  show (leQuad32ToBytes v)[i] = byte v i
  rw [← leQuad32ToBytes_getElem! v hi, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl

/-! ## The counter -/

/-- The 32-bit counter `from_be_bytes` reads from a counter block's last four
bytes is the low word of the block they load to, reversed. -/
theorem y0_ctr_eq (j0 : Quad32) (y0 : Std.Array U8 16#usize) (hy : loadBytes y0.val = reverseBytesQuad32 j0) :
    y0.val[12]!.bv ++ y0.val[13]!.bv ++ y0.val[14]!.bv ++ y0.val[15]!.bv = lane32 j0 0 := by
  have hl : y0.val.length = 16 := by simp
  have hj : j0 = reverseBytesQuad32 (loadBytes y0.val) := by rw [hy, reverseBytesQuad32_involutive]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_lane32, hj, getLsbD_reverseBytesQuad32 _ (by omega), getLsbD_loadBytes _ (by omega), hl]
  simp only [BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
  interval_cases k <;> simp

/-- The counter block for message block `i`: the counter block `j0` with its
low word stepped `i`, in memory order. -/
theorem counter_eq (j0 : Quad32) (y0 : Std.Array U8 16#usize) (hy : loadBytes y0.val = reverseBytesQuad32 j0)
    (i : Nat) :
    let ctr : BitVec 32 := (y0.val[12]!.bv ++ y0.val[13]!.bv ++ y0.val[14]!.bv ++ y0.val[15]!.bv) +
      BitVec.ofNat 32 i
    ofLanes32 (fun l => if l = 3 then
        ctr.extractLsb' 0 8 ++ ctr.extractLsb' 8 8 ++ ctr.extractLsb' 16 8 ++ ctr.extractLsb' 24 8
      else lane32 (loadBytes y0.val) l) = reverseBytesQuad32 (inc32 j0 i) := by
  intro ctr
  have hc : ctr = lane32 j0 0 + BitVec.ofNat 32 i := by simp only [ctr, y0_ctr_eq j0 y0 hy]
  rw [hy, inc32_eq, ← hc]
  generalize ctr = c
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_ofLanes32, getLsbD_reverseBytesQuad32 _ hk]
  simp only [hk, decide_true, Bool.true_and]
  by_cases h3 : k / 32 = 3
  · rw [ite_eq_left h3]
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    have : 96 ≤ k := by omega
    interval_cases k <;> simp
  · rw [ite_eq_right h3, getLsbD_lane32, getLsbD_reverseBytesQuad32 _ (by omega)]
    simp only [show k % 32 < 32 by omega, decide_true, Bool.true_and, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', show 32 * (k / 32) + k % 32 = k by omega]
    simp only [show 8 * (15 - k / 8) + k % 8 - 32 < 96 by omega, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega)]
    congr 1; omega

/-! ## The length block -/

theorem leQuad32ToBytes_leBytesToQuad32 (M : List (BitVec 8)) (h : M.length = 16) :
    leQuad32ToBytes (leBytesToQuad32 M) = M := by
  apply List.ext_getElem (by simp [leQuad32ToBytes, h])
  intro i h1 h2
  have hi : i < 16 := by simpa [leQuad32ToBytes] using h1
  simp only [leQuad32ToBytes, List.getElem_map, List.getElem_range]
  have := byte_leBytesToQuad32 M hi
  rw [byte] at this
  rw [this, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- A `u128`'s big-endian bytes, loaded and reversed, are the `u128`. -/
theorem rev_load_be (u : Std.U128) : reverseBytesQuad32 (loadBytes (core.num.U128.to_be_bytes u).val) = u.bv := by
  have hb : (core.num.U128.to_be_bytes u).val.map (·.bv) = u.bv.toBEBytes := by
    simp only [core.num.U128.to_be_bytes, Std.Array.from_val, List.map_map]
    exact List.map_id _
  have hl : u.bv.toLEBytes.length = 16 := by simp
  rw [loadBytes, hb, BitVec.toBEBytes, reverseBytesQuad32,
    leQuad32ToBytes_leBytesToQuad32 _ (by simp [hl]), List.reverse_reverse, leBytesToQuad32, rind.exec.packLE_eq,
    BitVec.fromLEBytes_toLEBytes (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk]

/-- `lengths(aad, msg)`'s bytes: the bit lengths, big-endian, the AAD's
first. -/
def lengthsBytes (aad msg : Nat) : List U8 :=
  (core.num.U128.to_be_bytes
    ⟨(BitVec.ofNat 128 (aad * 8) <<< 64) ||| BitVec.ofNat 128 (msg * 8)⟩).val

/-- `lengthsBytes` loads as the length block. -/
theorem lengthsBytes_load (a m : Nat) (hm : m < 2 ^ 61) :
    reverseBytesQuad32 (loadBytes (lengthsBytes a m)) =
      insertNat64 (insertNat64 (mkfour 0 0 0 0) (8 * a) 1) (8 * m) 0 := by
  rw [lengthsBytes, rev_load_be]
  show (BitVec.ofNat 128 (a * 8) <<< 64) ||| BitVec.ofNat 128 (m * 8) = _
  rw [lengths_eq _ _ (by omega), Nat.mul_comm 8 a, Nat.mul_comm 8 m]

/-! ## Chunks -/

theorem length_flatten16 {α : Type} : ∀ (L : List (List α)), (∀ c ∈ L, c.length = 16) →
    L.flatten.length = 16 * L.length
  | [], _ => rfl
  | c :: L, h => by
    rw [List.flatten_cons, List.length_append, h c (by simp),
      length_flatten16 L (fun c' h' => h c' (by simp [h'])), List.length_cons]
    ring

theorem chunksOf_flatten16 {α : Type} : ∀ (L : List (List α)), (∀ c ∈ L, c.length = 16) →
    chunksOf 16 L.flatten = L
  | [], _ => by simp [chunksOf]
  | c :: L, h => by
    have hc := h c (by simp)
    rw [List.flatten_cons, chunksOf_append (by omega) 1 _ _ (by rw [hc]), chunksOf_self _ (by omega) hc,
      chunksOf_flatten16 L (fun c' h' => h c' (by simp [h'])), List.singleton_append]

/-- Whole chunks, then fewer than 16 more, chunk back to themselves. -/
theorem chunksUpTo_flatten {α : Type} (L : List (List α)) (R : List α) (hL : ∀ c ∈ L, c.length = 16)
    (hR : R.length < 16) : chunksUpTo 16 (L.flatten ++ R) = L ++ if R = [] then [] else [R] := by
  rw [chunksUpTo, chunksOf_append (by omega) _ _ _ (length_flatten16 L hL),
    chunksRest_append (by omega) _ _ _ (length_flatten16 L hL), chunksOf_flatten16 L hL, chunksOf_of_lt hR,
    chunksRest_of_lt hR, List.append_nil]

/-- GHASH's blocks of some bytes are their chunks of up to 16, each loaded
and reversed. -/
theorem padBlocks_chunks (l : List U8) : (chunksUpTo 16 l).map blockBE = padBlocks l := by
  rw [chunksUpTo, padBlocks, List.map_append]
  congr 1
  split
  · rfl
  · simp [tailBlock, blockBE, loadBytes_append_zeros]

theorem bv_storeBytes (v : BitVec 128) : (storeBytes v).val.map (·.bv) = leQuad32ToBytes v := by
  rw [storeBytes_val, List.map_map]; exact List.map_id _

/-- Fewer than 16 bytes, padded as Vale pads them, load as they are. -/
theorem loadBytes_pad (R : List U8) (h : R.length < 16) :
    leBytesToQuad32 (padTo128Bits (R.map (·.bv))) = loadBytes R := by
  rw [padTo128Bits, List.length_map, Nat.mod_eq_of_lt h]
  split
  · rfl
  · rw [← loadBytes_append_zeros R (16 - R.length), loadBytes, List.map_append, List.map_replicate]; rfl

/-! ## The message loop -/

section loop
variable (alg : Algorithm) (kw : List (BitVec 32)) (j0 : Quad32)

/-- The chunk `c` of up to 16 bytes XORed with the keystream of counter
`inc32 j0 i`. -/
def chunkOut (c : List U8) (i : Nat) : List U8 :=
  (storeBytes (loadBytes c ^^^ aesEncrypt alg kw (reverseBytesQuad32 (inc32 j0 i)))).val.take c.length

/-- The chunks `chunkOut` makes from counter `i`. -/
def loopOuts : List (List U8) → Nat → List (List U8)
  | [], _ => []
  | c :: cs, i => chunkOut alg kw j0 c i :: loopOuts cs (i + 1)

theorem length_chunkOut (c : List U8) (i : Nat) (h : c.length ≤ 16) :
    (chunkOut alg kw j0 c i).length = c.length := by
  rw [chunkOut, List.length_take, length_storeBytes]; omega

theorem loopOuts_append : ∀ (A B : List (List U8)) (i : Nat),
    loopOuts alg kw j0 (A ++ B) i = loopOuts alg kw j0 A i ++ loopOuts alg kw j0 B (i + A.length)
  | [], B, i => rfl
  | c :: A, B, i => by
    rw [List.cons_append, loopOuts, loopOuts, loopOuts_append A B (i + 1), List.length_cons, List.cons_append,
      Nat.add_assoc, Nat.add_comm 1]

theorem loopOuts_whole : ∀ (C : List (List U8)) (k : Nat), (∀ c ∈ C, c.length = 16) →
    (loopOuts alg kw j0 C (k + 1)).flatten.map (·.bv) =
      leSeqQuad32ToBytes (gctrEncryptRecursive (inc32 j0 1) alg kw (C.map loadBytes) k)
  | [], _, _ => rfl
  | c :: C, k, h => by
    have hc := h c (by simp)
    rw [loopOuts, List.flatten_cons, List.map_append, loopOuts_whole C (k + 1) (fun c' h' => h c' (by simp [h'])),
      List.map_cons, gctrEncryptRecursive]
    simp only [leSeqQuad32ToBytes, List.flatMap_cons]
    rw [chunkOut, hc, List.take_of_length_le (by rw [length_storeBytes]), bv_storeBytes, gctrEncryptBlock,
      inc32_inc32, Nat.add_comm 1 k]

/-- The loop's output over a message's chunks from counter 1 is Vale's GCTR
from the block after `j0`. -/
theorem loop_gctr (b : List U8) :
    (loopOuts alg kw j0 (chunksUpTo 16 b) 1).flatten.map (·.bv) = gctrEncrypt (inc32 j0 1) (b.map (·.bv)) alg kw := by
  have hch : ∀ c ∈ chunksOf 16 b, c.length = 16 := fun c h => chunksOf_length_mem h
  have hr := chunksRest_length 16 b
  have hq := chunksOf_length 16 b
  rw [chunksUpTo, loopOuts_append, List.flatten_append, List.map_append, loopOuts_whole alg kw j0 _ 0 hch]
  simp only [gctrEncrypt, List.length_map]
  by_cases h0 : b.length % 16 = 0
  · have ht : chunksRest 16 b = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [ht, ite_true, h0, loopOuts, List.flatten_nil, List.map_nil, List.append_nil, leBytesToSeqQuad32_load]
  · have ht : chunksRest 16 b ≠ [] := by intro h; rw [h] at hr; simp at hr; omega
    have hd : b.drop (b.length - b.length % 16) = chunksRest 16 b := by
      rw [chunksRest]; congr 1; omega
    rw [ite_eq_right ht, ite_eq_right h0, loopOuts, loopOuts, List.flatten_cons, List.flatten_nil, List.append_nil,
      ← List.map_take, leBytesToSeqQuad32_load, chunksOf_take16, ← List.map_drop, hd,
      loadBytes_pad _ (by omega), chunkOut, List.map_take, bv_storeBytes, gctrEncryptBlock, inc32_inc32, hq, hr,
      show (b.length - b.length % 16) / 16 = b.length / 16 by omega]

end loop

/-! ## The assembly's terms -/

open VG rind.aarch64.asm rind.s2n rind.aarch64.gcmShort
open rind.aarch64.ghashNeon (pair)

theorem rev32_rev32 (x : BitVec 32) : VG.AArch64.rev32 (VG.AArch64.rev32 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [VG.AArch64.rev32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases k <;> simp

theorem getLsbD_rev32 (x : BitVec 32) {k : Nat} (hk : k < 32) :
    (VG.AArch64.rev32 x).getLsbD k = x.getLsbD (8 * (3 - k / 8) + k % 8) := by
  simp only [VG.AArch64.rev32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases k <;> simp

theorem getLsbD_counterBlock (y : BitVec 128) (c : BitVec 32) {k : Nat} (hk : k < 128) :
    (counterBlock y c).getLsbD k = if k < 96 then y.getLsbD k else (VG.AArch64.rev32 c).getLsbD (k - 96) := by
  simp only [counterBlock, VG.AArch64.setLane, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hk, decide_true, Bool.true_and]
  by_cases h : k < 96
  · simp [h]
  · simp [h, show k - 96 < 32 by omega, show k - 96 < 128 by omega]

/-- The assembly's counter block `i` is `j0`'s, its low word stepped `i`. -/
theorem counterBlock_eq (s : S) (j0 : Quad32) (h : first s = reverseBytesQuad32 j0) (i : Nat) :
    counterBlock (first s) (start s + BitVec.ofNat 32 i) = reverseBytesQuad32 (inc32 j0 i) := by
  have hs : start s = lane32 j0 0 := by
    have e : (s.vg.gpr .x1 >>> 32).setWidth 32 = (first s).extractLsb' 96 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [first, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
        BitVec.getLsbD_ushiftRight, ite_eq_right (by omega), show 96 + k - 64 = 32 + k by omega]
    rw [start, e, h]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [getLsbD_lane32, getLsbD_rev32 _ hk, BitVec.getLsbD_extractLsb', getLsbD_reverseBytesQuad32 _ (by omega)]
    simp only [hk, show 8 * (3 - k / 8) + k % 8 < 32 by omega, decide_true, Bool.true_and]
    congr 1; omega
  rw [hs, h, inc32_eq]
  generalize lane32 j0 0 + BitVec.ofNat 32 i = c
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_counterBlock _ _ hk, getLsbD_reverseBytesQuad32 _ hk, getLsbD_reverseBytesQuad32 _ hk]
  by_cases h' : k < 96
  · rw [ite_eq_left h', BitVec.getLsbD_append, ite_eq_right (by omega), BitVec.getLsbD_extractLsb',
      decide_eq_true (by omega), Bool.true_and]; congr 1; omega
  · rw [ite_eq_right h', getLsbD_rev32 _ (by omega)]; rw [BitVec.getLsbD_append, ite_eq_left (by omega)]; congr 1; omega

/-- FIPS 197's rounds, as the assembly computes them. -/
theorem result_eq (alg : Algorithm) (kw : List (BitVec 32)) (rk : List (BitVec 128))
    (hrk : rk = keyToRoundKeys alg kw) (x : BitVec 128) :
    aesBlock.result false (nr alg) x rk = aesEncrypt alg kw x := by
  rw [hrk, aesEncrypt, evalCipher_fold _ _ (by simp [keyToRoundKeys_eq])]; rfl

theorem byteOf_eq (x : BitVec 128) (i : Nat) : byteOf x i = byte x i := rfl

/-- The `k` bytes from byte `j` of `l`, as the assembly reads them. -/
theorem read_loadBytes {m : Mem} {p : Addr} {l : List U8} (h : Bytes m p l) (j k : Nat) (hk : j + k ≤ l.length)
    (h16 : k ≤ 16) :
    (m.read (p + BitVec.ofNat 64 j) k).setWidth 128 = loadBytes ((l.drop j).take k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, getLsbD_loadBytes _ hi]
  have hl : ((l.drop j).take k).length = k := by simp; omega
  simp only [hi, decide_true, Bool.true_and, hl]
  by_cases hik : i / 8 < k
  · rw [VG.Proof.Mont.Word32.getLsbD_read _ _ _ _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, h _ (by omega)]
    simp only [hik, decide_true, Bool.true_and]
    congr 2
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop, hik]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [hik]

theorem chunksUpTo_range (l : List U8) :
    chunksUpTo 16 l = (List.range (count l.length)).map fun i => (l.drop (16 * i)).take 16 := by
  have hr := chunksRest_length 16 l
  rw [chunksUpTo, chunksOf]
  by_cases h : l.length % 16 = 0
  · rw [ite_eq_left (List.eq_nil_of_length_eq_zero (by omega)), List.append_nil,
      show count l.length = l.length / 16 by unfold count; omega]
  · have e : count l.length = l.length / 16 + 1 := by unfold count; omega
    rw [ite_eq_right (fun e => by rw [e] at hr; simp at hr; omega), e, List.range_succ, List.map_append,
      List.map_singleton, chunksRest, List.take_of_length_le (by simp; omega)]

/-- The assembly hashes the padded blocks. -/
theorem blocks_eq {m : Mem} {p : Addr} {l : List U8} (h : Bytes m p l) :
    blocks m p l.length (count l.length) = padBlocks l := by
  rw [← padBlocks_chunks, chunksUpTo_range, List.map_map, blocks]
  refine List.map_congr_left fun i hi => ?_
  have hi : 16 * i < l.length := by have := List.mem_range.1 hi; unfold count at this; omega
  simp only [Function.comp_apply, block, blockBE]
  rw [read_loadBytes h _ _ (by omega) (by omega)]
  congr 2
  by_cases h' : l.length - 16 * i ≤ 16
  · rw [Nat.min_eq_right h', List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]
  · rw [Nat.min_eq_left (by omega)]

/-- Bytes apart from a region are none of its own. -/
theorem apart {a b : Addr} {n len : Nat} (d : Region.Disjoint ⟨a, n⟩ ⟨b, len⟩) {i : Nat} (hi : i < n)
    (hn : n < 2 ^ 64) : len ≤ (a + BitVec.ofNat 64 i - b).toNat := by
  have := d (a + BitVec.ofNat 64 i) (by simp only [Region.Contains]; rw [Mem.sub_ofNat_toNat _ (by omega)]; omega)
  simp only [Region.Contains] at this
  omega

/-! ## `short` -/

/-- What Vale's GCTR from the block after `j0` and `gcm_hash` make of the AAD
and the message, sealing if `ENC`. -/
def ShortPost (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (j0 : Quad32) (aad inout out : Slice U8)
    (tag : List (BitVec 8)) : Prop :=
  out.length = inout.length ∧
  bvs out.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
  tag = gctrEncrypt j0 (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0)) (bvs aad.val)
    (bvs (if ENC then out.val else inout.val)))) alg kw

/-- Each adapter returns GCTR of the message, and the tag's bytes the first
least significant. -/
theorem adapter_spec {N : Usize} {f : low.aarch64.aes_gcm_short.Adapter N} {ENC : Bool} (hf : Linked f (!ENC))
    (alg : Algorithm) (kw : List (BitVec 32)) (keys : Keys N)
    (hrk : keys.val.map (fun k => loadBytes k.val) = keyToRoundKeys alg kw) (hN : N.val = nr alg + 1)
    (t : low.aarch64.ghash.PmullTable) (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (j0 : Quad32) (lo hi : U64) (hy : hi.bv ++ lo.bv = reverseBytesQuad32 j0) (aad inout : Slice U8)
    (ha : aad.length < 2 ^ 61) (hn : inout.length < 2 ^ 61) :
    f lo hi keys t.htable aad inout ⦃ r =>
      ShortPost ENC alg kw j0 aad inout r.2 (leQuad32ToBytes r.1.bv) ⦄ := by
  obtain ⟨H, hH, ht⟩ := ht
  have hr : nr alg = 10 ∨ nr alg = 12 ∨ nr alg = 14 := by cases alg <;> simp [nr]
  have e : N.val - 1 = nr alg := by omega
  refine aapcs64_call.aesgcmshort (.short hf lo hi keys t.htable aad inout ha hn) _ ?_
  intro s args
  change ∃ tr u, ArmPilot.Routine.SailRun (Rind.AArch64.AesGcmShort.prog (!ENC) (N.val - 1)) s tr u ∧ _
  rw [e]
  have hks : ∀ i ≤ nr alg, (keys.val.map fun k => loadBytes k.val)[i]! = loadBytes keys.val[i]!.val := fun i hi => by
    have hi : i < keys.val.length := by rw [keys.property]; omega
    rw [getElem!_pos _ i (by simpa using hi), List.getElem_map, getElem!_pos keys.val i hi]
  have pre : Pre (nr alg) (keys.val.map fun k => loadBytes k.val) H aad.length inout.length s :=
    { rounds := hr
      length := by rw [List.length_map, keys.property, hN]
      keys := fun i hi => by
        rw [hks i hi, ← args.keysAt i (by omega)]
        exact ite_eq_left (InRegions.sub args.keysIn _ _ (by omega))
      table := fun i hi => ⟨InRegions.sub args.tableIn _ _ (by omega), by
        rw [args.tableAt i hi, getElem!_pos t.htable.val i (by simpa using hi)]
        simp only [← ht, List.getElem!_eq_getElem?_getD, List.getElem?_map]
        rw [List.getElem?_eq_getElem (by simpa using hi)]; rfl⟩
      aad := args.aadIn
      data := args.inoutIn
      x5 := args.aadLen
      x7 := args.inoutLen
      alen_lt := by omega
      len_lt := by omega
      key_apart := fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact apart args.keysApart (by omega) (by omega)
      table_apart := fun i hi => apart args.tableApart hi (by omega) }
  obtain ⟨tr, u, run, post⟩ := (sail (!ENC) hr).1 ⟨_, H, _, _⟩ s pre
  have hfirst : first s = reverseBytesQuad32 j0 := by rw [first, args.x0, args.x1, hy]
  refine ⟨tr, u, run, ⟨vpaes.frame_abi post.frame (by decide) (by decide), post.frame.x29, fun x hx => ?_⟩, ?_⟩
  · have : inout.length ≤ (x - s.vg.gpr .x6).toNat := Nat.not_lt.1 (hx ⟨s.vg.gpr .x6, inout.length⟩ (by simp))
    rw [post.mem, after, xorInto, ite_eq_right (Nat.not_lt.2 this)]
  rintro r ⟨rtag, rlen, rout⟩
  have hbyte (i : Nat) (hi : i < inout.length) : u.vg.mem (s.vg.gpr .x6 + BitVec.ofNat 64 i) =
      inout.val[i]!.bv ^^^ ksByte alg kw (inc32 j0 1) i := by
    have h64 : i < 2 ^ 64 := by omega
    rw [post.mem, after, xorInto, Mem.sub_ofNat_toNat _ h64, ite_eq_left hi, args.inoutAt i hi, stream,
      counterBlock_eq s j0 hfirst, result_eq alg kw _ hrk, byteOf_eq, ksByte, inc32_inc32, Nat.add_comm 1]
  have hout : bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw := by
    have g (l : List U8) (i : Nat) (hi : i < l.length) : (bvs l)[i]! = l[i]!.bv := by
      rw [bvs, getElem!_pos _ i (by simpa using hi), List.getElem_map, getElem!_pos l i hi]
    have l1 : (bvs r.2.val).length = inout.length := by simpa [bvs] using rlen
    have l2 : (bvs inout.val).length = inout.length := by simp [bvs]
    refine eq_gctr _ _ _ _ _ (l1.trans l2.symm) fun i hi => ?_
    rw [l2] at hi
    rw [g _ _ (by change i < r.2.length; omega), g _ _ hi, ← rout i (by change i < r.2.length; omega), hbyte i hi]
  refine ⟨rlen, hout, ?_⟩
  have hhash : hashed (!ENC) (nr alg) (keys.val.map fun k => loadBytes k.val) aad.length inout.length s =
      padBlocks aad.val ++ padBlocks (if ENC then r.2.val else inout.val) := by
    refine congrArg₂ (· ++ ·) (blocks_eq args.aadAt) ?_
    cases ENC
    · exact blocks_eq args.inoutAt
    · have := blocks_eq rout
      rw [show r.2.val.length = inout.length from rlen] at this
      rw [cipher, ← post.mem]; exact this
  have hz : aesBlock.result false (nr alg) (first s) (keys.val.map fun k => loadBytes k.val) =
      aesEncrypt alg kw (reverseBytesQuad32 j0) := by rw [hfirst]; exact result_eq alg kw _ hrk _
  have hl : (if ENC then r.2.val else inout.val).length = inout.length := by cases ENC <;> [rfl; exact rlen]
  rw [gctr_block, ← gcmHash_eq _ aad.val _ (nistGhash H 0 (hashed (!ENC) (nr alg)
    (keys.val.map fun k => loadBytes k.val) aad.length inout.length s ++ [lengths aad.length inout.length])) ?_]
  · exact congrArg leQuad32ToBytes (rtag.trans (post.tag.trans (by rw [hz])))
  · rw [toPoly_nistGhash, hhash, List.map_append, ghashPoly_append, List.map_singleton, ghashPoly_cons, ghashPoly_nil, hH,
      hl]
    refine congrArg₂ gf128MulRev (congrArg₂ (· + ·) (by rw [show toPoly (0 : BitVec 128) = 0 from toPoly_zero]) ?_) rfl
    rw [← lengths_eq _ _ (by omega)]
    refine congrArg toPoly ?_
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hb : (8 * inout.length).testBit k = false ∨ k < 64 := by
      by_cases h : k < 64
      · exact .inr h
      · exact .inl (Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 8 * inout.length < 2 ^ 64)
          (Nat.pow_le_pow_right (by omega) (by omega))))
    simp only [lengths, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hk,
      decide_true, Bool.true_and]
    change (if k < 64 then _ else _) = _
    by_cases h : k < 64
    · simp [h]
    · rw [hb.resolve_right h]
      simp [h, show k - 64 < 64 by omega, show k - 64 < 128 by omega]

private theorem exists_ok {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ r => p r ⦄) : ∃ r, m = ok r ∧ p r := by
  revert h; cases m <;> simp

/-- `short`: Vale's GCTR from the block after `j0`, and the tag GCTR from
`j0` on `gcm_hash` of the AAD and the ciphertext. -/
theorem short_spec (ENC : Bool) (hk : low.aarch64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.aarch64.ghash.PmullTable)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (j0 : Quad32) (y0 : Std.Array U8 16#usize) (hy : loadBytes y0.val = reverseBytesQuad32 j0)
    (aad inout : Slice U8) (ha : aad.length < 2 ^ 61) (hn : inout.length < 2 ^ 61) :
    low.aarch64.aes_gcm.short ENC hk t.htable y0 aad inout ⦃ r =>
      ShortPost ENC alg kw j0 aad inout r.2 (bvs r.1.val) ⦄ := by
  have hrk (N : Usize) (k : Keys N) (h : k.val = (keyToRoundKeys alg kw).map bytesOf) :
      k.val.map (fun k => loadBytes k.val) = keyToRoundKeys alg kw := by
    rw [h, List.map_map]; simp [Function.comp_def, loadBytes_bytesOf]
  unfold low.aarch64.aes_gcm.short
  simp only [lift, bind_ok, low.aarch64.aes.AesKey128.impl.round_keys, low.aarch64.aes.AesKey192.impl.round_keys,
    low.aarch64.aes.AesKey256.impl.round_keys]
  step as ⟨hi, _, hhi⟩
  have hy0 : (UScalar.cast .U64 hi).bv ++ (UScalar.cast .U64 (core.num.U128.from_le_bytes y0)).bv =
      reverseBytesQuad32 j0 := by
    have hb : (core.num.U128.from_le_bytes y0).bv = loadBytes y0.val := by
      simp only [core.num.U128.from_le_bytes, loadBytes, leBytesToQuad32]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [show k < 128 from hk]
    rw [← hy, ← hb]
    generalize core.num.U128.from_le_bytes y0 = y at hhi
    have h1 : (UScalar.cast .U64 hi).bv = (y.bv >>> 64).setWidth 64 := by rw [← hhi]; rfl
    have h2 : (UScalar.cast .U64 y).bv = y.bv.setWidth 64 := rfl
    rw [h1, h2]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    replace hk : k < 128 := hk
    rw [BitVec.getLsbD_append]
    by_cases h : k < 64
    · simp [h]
    · simp [h, show k - 64 < 64 by omega, show 64 + (k - 64) = k by omega]
  have done (r : U128 × Slice U8) (h : ShortPost ENC alg kw j0 aad inout r.2 (leQuad32ToBytes r.1.bv)) :
      ShortPost ENC alg kw j0 aad inout r.2 (bvs (core.num.U128.to_le_bytes r.1).val) := by
    have e : bvs (core.num.U128.to_le_bytes r.1).val = leQuad32ToBytes r.1.bv := by
      simp [bvs, core.num.U128.to_le_bytes, toLEBytes_eq]
    rw [e]; exact h
  cases hk with
  | Aes128 k =>
    obtain ⟨rfl, hkey⟩ := hkey
    cases ENC
    · obtain ⟨⟨_, _⟩, e, h⟩ := exists_ok (adapter_spec (ENC := false) .open128 .AES_128 kw _ (hrk _ _ hkey) rfl t ht j0 _ _ hy0 aad inout ha hn)
      simpa [e] using done _ h
    · obtain ⟨⟨_, _⟩, e, h⟩ := exists_ok (adapter_spec (ENC := true) .seal128 .AES_128 kw _ (hrk _ _ hkey) rfl t ht j0 _ _ hy0 aad inout ha hn)
      simpa [e] using done _ h
  | Aes192 k =>
    obtain ⟨rfl, hkey⟩ := hkey
    cases ENC
    · obtain ⟨⟨_, _⟩, e, h⟩ := exists_ok (adapter_spec (ENC := false) .open192 .AES_192 kw _ (hrk _ _ hkey) rfl t ht j0 _ _ hy0 aad inout ha hn)
      simpa [e] using done _ h
    · obtain ⟨⟨_, _⟩, e, h⟩ := exists_ok (adapter_spec (ENC := true) .seal192 .AES_192 kw _ (hrk _ _ hkey) rfl t ht j0 _ _ hy0 aad inout ha hn)
      simpa [e] using done _ h
  | Aes256 k =>
    obtain ⟨rfl, hkey⟩ := hkey
    cases ENC
    · obtain ⟨⟨_, _⟩, e, h⟩ := exists_ok (adapter_spec (ENC := false) .open256 .AES_256 kw _ (hrk _ _ hkey) rfl t ht j0 _ _ hy0 aad inout ha hn)
      simpa [e] using done _ h
    · obtain ⟨⟨_, _⟩, e, h⟩ := exists_ok (adapter_spec (ENC := true) .seal256 .AES_256 kw _ (hrk _ _ hkey) rfl t ht j0 _ _ hy0 aad inout ha hn)
      simpa [e] using done _ h

end rind.aarch64.short
