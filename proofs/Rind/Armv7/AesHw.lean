module
public import Rind.Armv7.AesInverseTables
public import Rind.Armv7.FunsExternal
public import Rind.Aes
public import Rind.S2nGcmAe
public import Rind.Bytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.s2n

/-!
# AES on armv7's crypto extension

`low::arm::aesv8_armx`'s `AesHwKey` runs aws-lc's `aes_hw_set_encrypt_key`,
`aes_hw_encrypt`, and `aes_hw_ctr32_encrypt_blocks`, which
`proofs/hol-light/armv7/aes_hw_set_key.ml`, `aes_hw_encrypt.ml`, and
`aes_hw_ctr32_encrypt_blocks.ml` prove, on s2n-bignum's AArch32 model of the
bytes rind's build emits, write FIPS 197's round keys and run its cipher on
them, stated in `proofs/hol-light/armv7/aesv8_spec.ml` and
`aes_ctr32_spec.ml`. This file transliterates those specs, as
`Rind.S2nGcm` does s2n-bignum's: `aesv8_encrypt` over s2n-bignum's `aese` and
`aesmc` (`arm/proofs/utils/aes.ml`, over `common/aes.ml`'s tables), the key
schedule `aesv8_key_schedule`, and `aes_ctr32_block`. It proves them Vale's:
`aesv8_encrypt` on `nr alg + 1` round keys is `eval_cipher`
(`aesv8Encrypt_eq`), and `aesv8_key_schedule` of the key's bytes, read as a
little-endian number, is `key_to_round_keys_LE` of their words
(`aesv8KeySchedule_eq`). Each axiom restates one of the HOL Light theorems,
at rind's commit, about the opaque Rust wrapper around the routine, and
`aes_hw_key_new_vale`, `aes_hw_encrypt_block_vale`, and `aes_hw_ctr32_vale`
compose them: the key `AesHwKey::new` expands encrypts as Vale's AES does,
and `ctr32` XORs in the cipher of the counter blocks Vale's `inc32` counts.

Trusted: each restatement, the transliterations, and that each call meets its
theorem's premises, which every call safe Rust makes does: the key is
`AES_KEY`'s 244 bytes, 16-byte aligned (`repr(align(16))`), no Rust object
wraps the address space or overlaps the code, `new` passes `8 * key.len()`
bits, a slice on armv7 spans fewer than 2^31 bytes, so `16 * n < 2 ^ 32`, the
return address is an A32 or T32 `bx` target, the AAPCS keeps sp 4-aligned,
and the 96 bytes below sp that CTR saves registers to neither wrap the
address space nor overlap the code, the call's buffers, or its stack argument
at sp; the encryption key schedule and the block ciphers save nothing there.

The inverse cipher uses the same little-endian state with AESD and AESIMC.
The decryption-key expansion saves 8 bytes below sp, and CBC saves 88 bytes
and reads two stack arguments; those bytes too neither wrap the address space
nor overlap the code, the call's buffers, or its stack arguments. CBC passes
one buffer as both input and output and a separate writable copy of the IV.
The assembly writes back the last ciphertext block, or preserves the IV for
zero blocks. Rust discards that copy on return.

For each routine HOL Light also proves that the code, key and buffer
addresses, key length or round count, block count, CBC's direction, incoming
stack pointer and caller's return address determine its trace through return
(`AES_HW_SET_ENCRYPT_KEY_SAFE`, `AES_HW_SET_DECRYPT_KEY_SAFE`,
`AES_HW_ENCRYPT_SAFE`, `AES_HW_DECRYPT_SAFE`,
`AES_HW_CTR32_ENCRYPT_BLOCKS_SAFE`, `AES_HW_CBC_ENCRYPT_SAFE`).
-/

namespace rind.armv7

open low.arm.aesv8_armx (AesHwKey AesHwDecKey)

/-- Bytes as the specs take them. -/
abbrev bvs (l : List U8) : List (BitVec 8) := l.map (·.bv)

/-! ## The instructions, from s2n-bignum's `common/aes.ml` and
`arm/proofs/utils/aes.ml` at rind's pin (ff331f43) -/

/-- `aes_shift_rows`. -/
def aesShiftRows (op : BitVec 128) : BitVec 128 :=
  wordJoinList16x8 ([88, 48, 8, 96, 56, 16, 104, 64, 24, 112, 72, 32, 120, 80, 40, 0].map fun p => op.extractLsb' p 8)

/-- `aes_mix_columns`. -/
def aesMixColumns (op : BitVec 128) : BitVec 128 :=
  wordJoinList16x8
    [aesMixWord op 120 96 104 112, aesMixWord op 112 120 96 104, aesMixWord op 104 112 120 96,
     aesMixWord op 96 104 112 120, aesMixWord op 88 64 72 80, aesMixWord op 80 88 64 72,
     aesMixWord op 72 80 88 64, aesMixWord op 64 72 80 88, aesMixWord op 56 32 40 48,
     aesMixWord op 48 56 32 40, aesMixWord op 40 48 56 32, aesMixWord op 32 40 48 56,
     aesMixWord op 24 0 8 16, aesMixWord op 16 24 0 8, aesMixWord op 8 16 24 0, aesMixWord op 0 8 16 24]

/-- `aese`: `AESE`, the key XORed in, then `ShiftRows` and `SubBytes`. -/
def aese (d n : BitVec 128) : BitVec 128 := aesSubBytes joinedGf2 (aesShiftRows (d ^^^ n))

/-- `aesmc`: `AESMC`, `MixColumns`. -/
def aesmc (n : BitVec 128) : BitVec 128 := aesMixColumns n

/-! ## `aesv8_spec.ml` and `aes_ctr32_spec.ml` -/

/-- `aesv8_rounds`: `AESE` and `AESMC` with each key in turn. -/
def aesv8Rounds : List (BitVec 128) → BitVec 128 → BitVec 128
  | [], s => s
  | k :: ks, s => aesv8Rounds ks (aesmc (aese s k))

/-- `aesv8_encrypt`: the rounds with all keys but the last two, `AESE` with
the second to last, then the last XORed in. -/
def aesv8Encrypt (ks : List (BitVec 128)) (b : BitVec 128) : BitVec 128 :=
  aese (aesv8Rounds ks.dropLast.dropLast b) ks.dropLast.getLast! ^^^ ks.getLast!

/-- `aesv8_dec_rounds`: `AESD` and `AESIMC` with each key in turn. -/
def aesv8DecRounds : List Quad32 → Quad32 → Quad32
  | [], s => s
  | k :: ks, s => aesv8DecRounds ks (aesimc (aesd s k))

/-- `aesv8_decrypt`: the inverse rounds, with `AESD` and XOR in the last round. -/
def aesv8Decrypt (ks : List Quad32) (b : Quad32) : Quad32 :=
  aesd (aesv8DecRounds ks.dropLast.dropLast b) ks.dropLast.getLast! ^^^ ks.getLast!

/-- `aesv8_rcon`. -/
def aesv8Rcon (i : Nat) : BitVec 32 :=
  [0x01#32, 0x02#32, 0x04#32, 0x08#32, 0x10#32, 0x20#32, 0x40#32, 0x80#32, 0x1b#32, 0x36#32][i]!

/-- `aesv8_next_key`. -/
def aesv8NextKey (t : BitVec 128) (c : BitVec 32) : BitVec 128 :=
  let w0 := t.extractLsb' 0 32 ^^^ c
  let w1 := t.extractLsb' 32 32 ^^^ w0
  let w2 := t.extractLsb' 64 32 ^^^ w1
  let w3 := t.extractLsb' 96 32 ^^^ w2
  (w3 ++ w2) ++ (w1 ++ w0)

/-- `aesv8_rot_sub`. -/
def aesv8RotSub (w : BitVec 32) (i : Nat) : BitVec 32 := gcm.aesSubword (w.rotateRight 8) ^^^ aesv8Rcon i

/-- `aesv8_key128`. -/
def aesv8Key128 (k : BitVec 128) : Nat → BitVec 128
  | 0 => k
  | r + 1 => aesv8NextKey (aesv8Key128 k r) (aesv8RotSub ((aesv8Key128 k r).extractLsb' 96 32) r)

/-- `aesv8_key192`. -/
def aesv8Key192 (q : BitVec 128) (d : BitVec 64) : Nat → BitVec 128 × BitVec 64
  | 0 => (q, d)
  | j + 1 =>
    let x' := aesv8NextKey (aesv8Key192 q d j).1 (aesv8RotSub ((aesv8Key192 q d j).2.extractLsb' 32 32) j)
    let w0 := (aesv8Key192 q d j).2.extractLsb' 0 32 ^^^ x'.extractLsb' 96 32
    (x', ((aesv8Key192 q d j).2.extractLsb' 32 32 ^^^ w0) ++ w0)

/-- `aesv8_key256`. -/
def aesv8Key256 (a b : BitVec 128) : Nat → BitVec 128 × BitVec 128
  | 0 => (a, b)
  | s + 1 =>
    let x' := aesv8NextKey (aesv8Key256 a b s).1 (aesv8RotSub ((aesv8Key256 a b s).2.extractLsb' 96 32) s)
    (x', aesv8NextKey (aesv8Key256 a b s).2 (gcm.aesSubword (x'.extractLsb' 96 32)))

/-- `aesv8_key_schedule`: the `nk + 7` round keys of the key of `nk` words
that memory holds as the number `k`. -/
def aesv8KeySchedule (nk k : Nat) : List (BitVec 128) :=
  if nk = 4 then listOfSeq (aesv8Key128 (BitVec.ofNat 128 k)) 11
  else if nk = 6 then
    listOfSeq (fun i =>
      let p := aesv8Key192 (BitVec.ofNat 128 k) (BitVec.ofNat 64 (k / 2 ^ 128))
      if i % 3 = 0 then (p (2 * (i / 3))).1
      else if i % 3 = 1 then (p (2 * (i / 3) + 1)).1.extractLsb' 0 64 ++ (p (2 * (i / 3))).2
      else (p (2 * (i / 3) + 1)).2 ++ (p (2 * (i / 3) + 1)).1.extractLsb' 64 64) 13
  else
    listOfSeq (fun i =>
      let p := aesv8Key256 (BitVec.ofNat 128 k) (BitVec.ofNat 128 (k / 2 ^ 128))
      if i % 2 = 0 then (p (i / 2)).1 else (p (i / 2)).2) 15

/-- `aesv8_dec_key_schedule`: reverse the encryption keys, applying
`AESIMC` to the middle keys. -/
def aesv8DecKeySchedule (nk k : Nat) : List Quad32 :=
  listOfSeq (fun i =>
    let rk := (aesv8KeySchedule nk k)[nk + 6 - i]!
    if i = 0 ∨ i = nk + 6 then rk else aesimc rk) (nk + 7)

/-- `aes_ctr32_block`: the counter block `i` after `iv`, whose top 32 bits,
bytes 12 to 15 read big-endian, add `i` modulo `2^32`. `word_bytereverse` on
a word is `Rind.S2nGcmAe`'s `bswap`. -/
def aesCtr32Block (iv : BitVec 128) (i : Nat) : BitVec 128 :=
  gcm.bswap (gcm.bswap (iv.extractLsb' 96 32) + BitVec.ofNat 32 i) ++ iv.extractLsb' 0 96

/-! ## The cipher is Vale's -/

theorem aesSubBytes_eq (s : BitVec 128) : aesSubBytes joinedGf2 s = subBytes s := by
  apply eq_of_byte_eq; intro i hi
  rw [aesSubBytes, byte_wordJoinList16x8 _ hi, byte_subBytes _ hi, getElem!_range_map _ (by omega),
    show 15 - (15 - i) = i by omega, aesSubBytesSelect, aesSubByte_eq, byte, Nat.mul_comm]

theorem aesShiftRows_eq (s : BitVec 128) : aesShiftRows s = shiftRows s := by
  apply eq_of_byte_eq; intro i hi
  rw [aesShiftRows, byte_wordJoinList16x8 _ hi, byte_shiftRows _ hi]
  interval_cases i <;> rfl

theorem aesMixColumns_eq (s : BitVec 128) : aesMixColumns s = mixColumns s := by
  rw [mixColumns_eq]
  apply eq_of_byte_eq; intro i hi
  rw [aesMixColumns, byte_wordJoinList16x8 _ hi, rind.vale.fips197MixColumns, byte_ofBytes _ hi]
  interval_cases i <;>
    simp (disch := omega) only [byte, aesMixWord, ffmul02_eq, ffmul03_eq, Nat.reduceMul, Nat.reduceSub,
      Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, List.getElem!_cons_succ, List.getElem!_cons_zero] <;>
    ac_rfl

theorem aese_eq (d n : BitVec 128) : aese d n = shiftRows (subBytes (d ^^^ n)) := by
  rw [aese, aesShiftRows_eq, aesSubBytes_eq, subBytes_shiftRows]

/-- `AESE` then `AESMC`: a round with its key XORed first. -/
def aeseMc (s k : BitVec 128) : BitVec 128 := mixColumns (shiftRows (subBytes (s ^^^ k)))

theorem aesv8Rounds_foldl : ∀ (ks : List (BitVec 128)) (s : BitVec 128), aesv8Rounds ks s = ks.foldl aeseMc s
  | [], _ => rfl
  | k :: ks, s => by rw [aesv8Rounds, aesv8Rounds_foldl ks, List.foldl_cons, aesmc, aesMixColumns_eq, aese_eq]; rfl

/-- Rounds that XOR each key first, then the next key, are Vale's rounds from
the first key XORed: each state is Vale's with its next key not yet added. -/
private theorem foldl_xor_before (round : Quad32 → Quad32) (rk : List Quad32) (s : Quad32)
    {n : Nat} (h : n + 1 ≤ rk.length) :
    (rk.take n).foldl (fun s k => round (s ^^^ k)) s ^^^ rk[n]! =
      ((rk.drop 1).take n).foldl (fun s k => round s ^^^ k) (s ^^^ rk[0]!) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one, List.take_add_one, List.foldl_append, List.foldl_append, ← ih (by omega),
      List.getElem?_drop, List.getElem?_eq_getElem (show n < rk.length by omega),
      List.getElem?_eq_getElem (show 1 + n < rk.length by omega)]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show n + 1 < rk.length by omega),
      List.getElem?_eq_getElem (show n < rk.length by omega), Nat.add_comm 1 n]

theorem foldl_aeseMc (rk : List Quad32) (s : Quad32) {n : Nat} (h : n + 1 ≤ rk.length) :
    (rk.take n).foldl aeseMc s ^^^ rk[n]! = ((rk.drop 1).take n).foldl evalRound (s ^^^ rk[0]!) :=
  foldl_xor_before (fun s => mixColumns (shiftRows (subBytes s))) rk s h

theorem getLast!_eq {α : Type} [Inhabited α] (l : List α) {n : Nat} (h : l.length = n + 1) :
    l.getLast! = l[n]! := by
  rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, List.getElem!_eq_getElem?_getD, h]
  rfl

/-- `aesv8_encrypt` on `nr alg + 1` round keys is Vale's `eval_cipher`. -/
theorem aesv8Encrypt_eq (alg : Algorithm) (ks : List Quad32) (hl : ks.length = nr alg + 1) (b : Quad32) :
    aesv8Encrypt ks b = evalCipher alg b ks := by
  have hnr : 1 ≤ nr alg := by cases alg <;> decide
  have hn : nr alg - 1 + 1 ≤ ks.length := by omega
  have h1 : ks.dropLast = ks.take (nr alg) := by rw [List.dropLast_eq_take, hl]; rfl
  have h2 : (ks.take (nr alg)).dropLast = ks.take (nr alg - 1) := by
    rw [List.dropLast_eq_take, List.length_take, List.take_take, hl]; congr 1; omega
  have h3 : (ks.take (nr alg)).getLast! = ks[nr alg - 1]! := by
    rw [getLast!_eq _ (n := nr alg - 1) (by simp [hl]; omega)]
    simp [List.getElem!_eq_getElem?_getD, show nr alg - 1 < nr alg by omega]
  rw [aesv8Encrypt, h1, h2, h3, getLast!_eq ks hl, aesv8Rounds_foldl, aese_eq, foldl_aeseMc _ _ hn, evalCipher,
    evalRounds_foldl _ _ hn]

/-! ## The inverse cipher is FIPS 197's equivalent inverse cipher -/

private def invRoundBody (s : Quad32) : Quad32 :=
  invMixColumns (invShiftRows (invSubBytes s))

private theorem aesv8DecRounds_foldl (ks : List Quad32) (s : Quad32) :
    aesv8DecRounds ks s = ks.foldl (fun s k => invRoundBody (s ^^^ k)) s := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => rw [aesv8DecRounds, ih, List.foldl_cons, aesimc_eq, aesd_eq, invRoundBody]

/-- With the decryption keys in reverse order, `aesv8_decrypt` is FIPS 197's
`EqInvCipher`. -/
theorem aesv8Decrypt_eq (alg : Algorithm) (ks : List Quad32) (hl : ks.length = nr alg + 1) (b : Quad32) :
    aesv8Decrypt ks b = eqInvCipher alg b ks.reverse := by
  have hnr : 1 ≤ nr alg := by cases alg <;> decide
  have hn : nr alg - 1 + 1 ≤ ks.length := by omega
  have hr : ks.reverse.length = nr alg + 1 := by simp [hl]
  have h1 : ks.dropLast = ks.take (nr alg) := by rw [List.dropLast_eq_take, hl]; rfl
  have h2 : (ks.take (nr alg)).dropLast = ks.take (nr alg - 1) := by
    rw [List.dropLast_eq_take, List.length_take, List.take_take, hl]; congr 1; omega
  have h3 : (ks.take (nr alg)).getLast! = ks[nr alg - 1]! := by
    rw [getLast!_eq _ (n := nr alg - 1) (by simp [hl]; omega)]
    simp [List.getElem!_eq_getElem?_getD, show nr alg - 1 < nr alg by omega]
  rw [aesv8Decrypt, h1, h2, h3, getLast!_eq ks hl, aesv8DecRounds_foldl, aesd_eq,
    foldl_xor_before invRoundBody _ _ hn, eqInvCipher,
    eqInvRounds_foldl _ _ _ (by omega), show nr alg - 1 + 1 = nr alg by omega,
    ← reverse_slice ks.reverse hr, List.reverse_reverse]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_reverse (show nr alg < ks.length by omega),
    List.getElem?_reverse (show 0 < ks.length by omega), hl]
  simp [invRoundBody]
  rfl

/-! ## The key schedule is Vale's -/

theorem aesv8Rcon_eq {i : Nat} (hi : i < 10) : aesv8Rcon i = aesRcon i := by
  interval_cases i <;> rfl

theorem aesv8RotSub_eq (w : BitVec 32) {i : Nat} (hi : i < 10) :
    aesv8RotSub w i = subWord (rotWord w) ^^^ aesRcon i := by
  rw [aesv8RotSub, gcm.aesSubword_eq, aesv8Rcon_eq hi, rotWord]

theorem aesv8NextKey_eq (t : BitVec 128) (c : BitVec 32) : aesv8NextKey t c = nextKey t c := by
  simp only [aesv8NextKey, nextKey, lane32, mkfour]
  bv_decide

/-- A round key's top word. -/
theorem top_mkfour (w0 w1 w2 w3 : BitVec 32) : (mkfour w0 w1 w2 w3).extractLsb' 96 32 = w3 :=
  (lane32_mkfour w0 w1 w2 w3).2.2.2

theorem aesv8Key128_eq (kw : List (BitVec 32)) (k : BitVec 128) (hk : k = roundKey .AES_128 kw 0) :
    ∀ r, r ≤ 10 → aesv8Key128 k r = roundKey .AES_128 kw r
  | 0, _ => hk
  | r + 1, hr => by
    rw [aesv8Key128, aesv8Key128_eq kw k hk r (by omega), roundKey128_succ, aesv8NextKey_eq,
      aesv8RotSub_eq _ (by omega), roundKey, top_mkfour]

theorem hi32_append (a b : BitVec 32) : (a ++ b).extractLsb' 32 32 = a := by bv_decide

theorem lo32_append (a b : BitVec 32) : (a ++ b).extractLsb' 0 32 = b := by bv_decide

theorem aesv8Key192_eq (kw : List (BitVec 32)) (q : BitVec 128) (d : BitVec 64) (hq : q = key192 kw 0)
    (hd : d = keyWord .AES_192 kw 5 ++ keyWord .AES_192 kw 4) :
    ∀ j, j ≤ 10 → aesv8Key192 q d j =
      (key192 kw j, keyWord .AES_192 kw (6 * j + 5) ++ keyWord .AES_192 kw (6 * j + 4))
  | 0, _ => by rw [aesv8Key192, hq, hd]
  | j + 1, hj => by
    have e3 : (key192 kw (j + 1)).extractLsb' 96 32 = keyWord .AES_192 kw (6 * j + 9) := by
      rw [key192, top_mkfour, show 6 * (j + 1) + 3 = 6 * j + 9 by omega]
    rw [aesv8Key192, aesv8Key192_eq kw q d hq hd j (by omega)]
    simp only [hi32_append, lo32_append, aesv8NextKey_eq, aesv8RotSub_eq _ (show j < 10 by omega), ← key192_succ,
      e3]
    rw [show 6 * (j + 1) + 5 = 6 * j + 11 by omega, show 6 * (j + 1) + 4 = 6 * j + 10 by omega, keyWord192_5,
      keyWord192_4]

theorem aesv8Key256_eq (kw : List (BitVec 32)) (a b : BitVec 128) (ha : a = roundKey .AES_256 kw 0)
    (hb : b = roundKey .AES_256 kw 1) :
    ∀ s, s ≤ 10 → aesv8Key256 a b s = (roundKey .AES_256 kw (2 * s), roundKey .AES_256 kw (2 * s + 1))
  | 0, _ => by rw [aesv8Key256, ha, hb]
  | s + 1, hs => by
    have h0 := roundKey256_even kw s
    have h1 := roundKey256_odd kw s
    simp only [lane32, Nat.reduceMul] at h0 h1
    rw [aesv8Key256, aesv8Key256_eq kw a b ha hb s (by omega)]
    simp only [aesv8NextKey_eq, aesv8RotSub_eq _ (show s < 10 by omega), ← h0, gcm.aesSubword_eq, ← h1]
    rw [show 2 * (s + 1) = 2 * s + 2 by omega]

/-- A vector is the `mkfour` of its lanes. -/
theorem mkfour_lanes (x : BitVec 128) : x = mkfour (lane32 x 0) (lane32 x 1) (lane32 x 2) (lane32 x 3) := by
  simp only [mkfour, lane32]
  bv_decide

/-- Lane `j` of the 16 bytes from `16 q` on is word `4 q + j` of the bytes. -/
theorem lane32_load (l : List (BitVec 8)) (q j : Nat) (hj : j < 4) (hl : 4 * (4 * q + j) + 4 ≤ l.length) :
    lane32 (leBytesToQuad32 (l.drop (16 * q))) j = (seqNat8ToSeqNat32LE l)[4 * q + j]! := by
  apply eq_of_wbyte_eq; intro b hb
  rw [wbyte_lane32 _ _ hb, byte_leBytesToQuad32 _ (by omega), wbyte_seqNat8ToSeqNat32LE _ (by omega) hb]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  congr 2; omega

/-- The 16 bytes from `16 q` on, as Vale's words. -/
theorem load_drop (l : List (BitVec 8)) (q : Nat) (hl : 16 * q + 16 ≤ l.length) :
    leBytesToQuad32 (l.drop (16 * q)) = mkfour (seqNat8ToSeqNat32LE l)[4 * q]! (seqNat8ToSeqNat32LE l)[4 * q + 1]!
      (seqNat8ToSeqNat32LE l)[4 * q + 2]! (seqNat8ToSeqNat32LE l)[4 * q + 3]! := by
  conv_lhs => rw [mkfour_lanes (leBytesToQuad32 _)]
  rw [lane32_load l q 0 (by omega) (by omega), lane32_load l q 1 (by omega) (by omega),
    lane32_load l q 2 (by omega) (by omega), lane32_load l q 3 (by omega) (by omega), Nat.add_zero]

/-- The key bytes read as a little-endian number, `bytes` in HOL Light. -/
theorem ofNat_digits (n : Nat) (l : List (BitVec 8)) :
    BitVec.ofNat 128 (Nat.ofDigits 256 ((l.drop n).map BitVec.toNat)) = leBytesToQuad32 (l.drop n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, leBytesToQuad32, BitVec.toNat_setWidth, rind.spec.toNat_fromLEBytes]

theorem digits_div (l : List (BitVec 8)) (hl : 16 ≤ l.length) :
    Nat.ofDigits 256 (l.map BitVec.toNat) / 2 ^ 128 = Nat.ofDigits 256 ((l.drop 16).map BitVec.toNat) := by
  have hlt : Nat.ofDigits 256 ((l.take 16).map BitVec.toNat) < 2 ^ 128 := by
    have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := (l.take 16).map BitVec.toNat) (by norm_num)
      (by simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact x.isLt)
    simpa [List.length_take, Nat.min_eq_left hl] using this
  conv_lhs => rw [← List.take_append_drop 16 l, List.map_append, Nat.ofDigits_append]
  rw [List.length_map, List.length_take, Nat.min_eq_left hl, show (256 : Nat) ^ 16 = 2 ^ 128 by norm_num,
    Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem roundKey_zero (alg : Algorithm) (kw : List (BitVec 32)) :
    roundKey alg kw 0 = mkfour kw[0]! kw[1]! kw[2]! kw[3]! := by
  have h : 4 ≤ nk alg := by cases alg <;> decide
  rw [roundKey, keyWord_key alg kw (i := 4 * 0) (by omega), keyWord_key alg kw (i := 4 * 0 + 1) (by omega),
    keyWord_key alg kw (i := 4 * 0 + 2) (by omega), keyWord_key alg kw (i := 4 * 0 + 3) (by omega)]

theorem roundKey256_one (kw : List (BitVec 32)) :
    roundKey .AES_256 kw 1 = mkfour kw[4]! kw[5]! kw[6]! kw[7]! := by
  rw [roundKey, keyWord_key .AES_256 kw (i := 4 * 1) (by decide), keyWord_key .AES_256 kw (i := 4 * 1 + 1) (by decide),
    keyWord_key .AES_256 kw (i := 4 * 1 + 2) (by decide), keyWord_key .AES_256 kw (i := 4 * 1 + 3) (by decide)]

theorem join_lo (x : BitVec 128) (a b : BitVec 32) :
    x.extractLsb' 0 64 ++ (b ++ a) = mkfour a b (lane32 x 0) (lane32 x 1) := by
  simp only [mkfour, lane32]
  bv_decide

theorem join_hi (x : BitVec 128) (a b : BitVec 32) :
    (b ++ a) ++ x.extractLsb' 64 64 = mkfour (lane32 x 2) (lane32 x 3) a b := by
  simp only [mkfour, lane32]
  bv_decide

/-- `aesv8_key_schedule` of a key whose bytes memory holds is Vale's
`key_to_round_keys_LE` of their words. -/
theorem aesv8KeySchedule_eq (alg : Algorithm) (l : List (BitVec 8)) (hl : l.length = 4 * nk alg) :
    aesv8KeySchedule (nk alg) (Nat.ofDigits 256 (l.map BitVec.toNat)) = keyToRoundKeys alg (seqNat8ToSeqNat32LE l) := by
  have hq : BitVec.ofNat 128 (Nat.ofDigits 256 (l.map BitVec.toNat)) = roundKey alg (seqNat8ToSeqNat32LE l) 0 := by
    have h := ofNat_digits 0 l
    have hl0 := load_drop l 0 (by cases alg <;> simp_all [nk])
    simp only [List.drop_zero, Nat.mul_zero, Nat.zero_add] at h hl0
    rw [h, hl0, roundKey_zero]
  rw [keyToRoundKeys_eq, aesv8KeySchedule, listOfSeq]
  cases alg with
  | AES_128 =>
    simp only [nk, ite_true]
    apply List.map_congr_left
    intro r hr
    exact aesv8Key128_eq _ _ hq r (by simp at hr; omega)
  | AES_192 =>
    simp only [nk, show (6 : Nat) ≠ 4 by decide, ite_false, ite_true]
    have hd : BitVec.ofNat 64 (Nat.ofDigits 256 (l.map BitVec.toNat) / 2 ^ 128) =
        keyWord .AES_192 (seqNat8ToSeqNat32LE l) 5 ++ keyWord .AES_192 (seqNat8ToSeqNat32LE l) 4 := by
      have h := ofNat_digits 16 l
      rw [digits_div l (by simp [nk] at hl; omega)]
      have e : ∀ x : Nat,
          BitVec.ofNat 64 x = (BitVec.ofNat 128 x).extractLsb' 32 32 ++ (BitVec.ofNat 128 x).extractLsb' 0 32 := by
        intro x
        have e1 : BitVec.ofNat 64 x = (BitVec.ofNat 128 x).setWidth 64 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)]
        rw [e1]
        generalize BitVec.ofNat 128 x = y
        bv_decide
      have l0 := lane32_load l 1 0 (by omega) (by simp [nk] at hl; omega)
      have l1 := lane32_load l 1 1 (by omega) (by simp [nk] at hl; omega)
      simp only [lane32, Nat.mul_one, Nat.mul_zero] at l0 l1
      rw [e, h, l0, l1, keyWord_key .AES_192 _ (i := 5) (by decide), keyWord_key .AES_192 _ (i := 4) (by decide)]
    have hq' : BitVec.ofNat 128 (Nat.ofDigits 256 (l.map BitVec.toNat)) = key192 (seqNat8ToSeqNat32LE l) 0 := hq
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    have hp := aesv8Key192_eq _ _ _ hq' hd
    obtain ⟨m, hm⟩ : ∃ m, i / 3 = m := ⟨_, rfl⟩
    have hm4 : m ≤ 4 := by omega
    simp only [hm]
    by_cases h0 : i % 3 = 0
    · rw [ite_eq_left h0, hp _ (by omega), show i = 3 * m by omega]
      rw [roundKey, key192, show 4 * (3 * m) = 6 * (2 * m) by omega]
    by_cases h1 : i % 3 = 1
    · rw [ite_eq_right h0, ite_eq_left h1, hp _ (by omega), hp _ (by omega), show i = 3 * m + 1 by omega,
        roundKey192_odd1, join_lo]
    · rw [ite_eq_right h0, ite_eq_right h1, hp _ (by omega), show i = 3 * m + 2 by omega, roundKey192_odd2,
        join_hi]
  | AES_256 =>
    simp only [nk, show (8 : Nat) ≠ 4 by decide, show (8 : Nat) ≠ 6 by decide, ite_false]
    have hb : BitVec.ofNat 128 (Nat.ofDigits 256 (l.map BitVec.toNat) / 2 ^ 128) =
        roundKey .AES_256 (seqNat8ToSeqNat32LE l) 1 := by
      rw [digits_div l (by simp [nk] at hl; omega), ofNat_digits, load_drop l 1 (by simp [nk] at hl; omega),
        roundKey256_one]
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    have hp := aesv8Key256_eq _ _ _ hq hb (i / 2) (by omega)
    by_cases h0 : i % 2 = 0
    · rw [ite_eq_left h0, hp, show 2 * (i / 2) = i by omega]
    · rw [ite_eq_right h0, hp, show 2 * (i / 2) + 1 = i by omega]

/-- The decryption schedule holds FIPS 197's equivalent inverse round keys
in the order the assembly reads them. -/
theorem aesv8DecKeySchedule_eq (alg : Algorithm) (l : List (BitVec 8)) (hl : l.length = 4 * nk alg) :
    (aesv8DecKeySchedule (nk alg) (Nat.ofDigits 256 (l.map BitVec.toNat))).reverse =
      eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE l)) := by
  have hnr : nr alg = nk alg + 6 := by cases alg <;> decide
  apply invKeys_reverse
  · simp [aesv8DecKeySchedule, listOfSeq, hnr]
  · intro r hr
    rw [aesv8DecKeySchedule, listOfSeq, getElem!_range_map _ (by omega), aesv8KeySchedule_eq alg l hl,
      ← hnr]
    simp only [aesimc_eq, invKey]
    by_cases h0 : r = 0
    · simp [h0]
    · by_cases hn : r = nr alg
      · simp [hn, show nr alg ≠ 0 by omega]
      · simp [h0, hn]

/-- With a FIPS 197 key, the ARM decryption schedule and cipher compose to
FIPS 197's equivalent inverse cipher. -/
theorem aesv8Decrypt_schedule_eq (alg : Algorithm) (l : List (BitVec 8)) (hl : l.length = 4 * nk alg)
    (b : Quad32) :
    aesv8Decrypt (aesv8DecKeySchedule (nk alg) (Nat.ofDigits 256 (l.map BitVec.toNat))) b =
      aesDecrypt alg (seqNat8ToSeqNat32LE l) b := by
  have hnr : nr alg = nk alg + 6 := by cases alg <;> decide
  rw [aesv8Decrypt_eq alg _ (by simp [aesv8DecKeySchedule, listOfSeq, hnr]), aesv8DecKeySchedule_eq alg l hl, aesDecrypt]

/-! ## Counter blocks -/

/-- A closed form of `reverseBytesQuad32`, for `bv_decide`. -/
theorem rev_closed (q : BitVec 128) : reverseBytesQuad32 q =
    q.extractLsb' 0 8 ++ q.extractLsb' 8 8 ++ q.extractLsb' 16 8 ++ q.extractLsb' 24 8 ++ q.extractLsb' 32 8 ++
      q.extractLsb' 40 8 ++ q.extractLsb' 48 8 ++ q.extractLsb' 56 8 ++ q.extractLsb' 64 8 ++ q.extractLsb' 72 8 ++
      q.extractLsb' 80 8 ++ q.extractLsb' 88 8 ++ q.extractLsb' 96 8 ++ q.extractLsb' 104 8 ++
      q.extractLsb' 112 8 ++ q.extractLsb' 120 8 := by
  apply eq_of_byte_eq; intro i hi
  rw [byte_reverseBytes _ hi]
  interval_cases i <;> simp only [byte] <;> bv_decide

/-- `aes_ctr32_block` counts as Vale's `inc32`, on the counter block reversed. -/
theorem aesCtr32Block_rev (J : Quad32) (i : Nat) :
    aesCtr32Block (reverseBytesQuad32 J) i = reverseBytesQuad32 (inc32 J i) := by
  rw [aesCtr32Block, inc32, rev_closed, rev_closed]
  generalize BitVec.ofNat 32 i = c
  simp only [gcm.bswap]
  bv_decide

/-! ## The routines, restated -/

/-- The round keys an `AesHwKey` holds, as aws-lc's routines read them: its
`AES_KEY`'s round count `r`, the 32-bit word at byte 240, and its first
`r + 1` round keys, each the little-endian value of 16 bytes (`bytes128`),
16 bytes apart. -/
opaque hwRoundKeys : AesHwKey → List (BitVec 128)

/-- The round keys an `AesHwDecKey` holds, read from the same layout as
`hwRoundKeys`. -/
opaque hwDecRoundKeys : AesHwDecKey → List Quad32

/-- `AES_HW_SET_ENCRYPT_KEY_SUBROUTINE_CORRECT`: for a key of `nk` = 4, 6, or
8 words, whose bytes memory holds as the number `k`, the routine stores the
round count `nk + 6` and the `nk + 7` round keys of
`aesv8_key_schedule nk k`, and returns 0, so `new`'s assertion holds. -/
@[step]
axiom aes_hw_key_new_spec (key : Slice U8) (token : low.arm.cpu.HaveCryptoExt)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    AesHwKey.new key token ⦃ k =>
      hwRoundKeys k = aesv8KeySchedule (key.length / 4) (Nat.ofDigits 256 (key.val.map fun b => b.bv.toNat)) ⦄

/-- `AES_HW_ENCRYPT_SUBROUTINE_CORRECT`: for 11, 13, or 15 round keys `ks`
and a round count one less, the routine writes `aesv8_encrypt ks` of the
block, each block read little-endian. -/
@[step]
axiom aes_hw_encrypt_block_spec (k : AesHwKey) (b : Std.Array U8 16#usize)
    (hk : (hwRoundKeys k).length = 11 ∨ (hwRoundKeys k).length = 13 ∨ (hwRoundKeys k).length = 15) :
    AesHwKey.encrypt_block k b ⦃ r => loadBytes r.val = aesv8Encrypt (hwRoundKeys k) (loadBytes b.val) ⦄

/-- `AES_HW_CTR32_ENCRYPT_BLOCKS_SUBROUTINE_CORRECT`, in place as `ctr32`
calls it: block `i`, read little-endian, becomes itself XORed with
`aesv8_encrypt ks (aes_ctr32_block iv i)`, for `iv` the counter block read
little-endian. -/
axiom aes_hw_ctr32_spec (k : AesHwKey) (ivec : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (hk : (hwRoundKeys k).length = 11 ∨ (hwRoundKeys k).length = 13 ∨ (hwRoundKeys k).length = 15) :
    AesHwKey.ctr32 k ivec blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        aesv8Encrypt (hwRoundKeys k) (aesCtr32Block (loadBytes ivec.val) i) ⦄

/-- `AES_HW_SET_DECRYPT_KEY_SUBROUTINE_CORRECT`: the routine stores the
round count and decryption schedule and returns 0. -/
@[step]
axiom aes_hw_dec_key_new_spec (key : Slice U8) (token : low.arm.cpu.HaveCryptoExt)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    AesHwDecKey.new key token ⦃ k =>
      hwDecRoundKeys k = aesv8DecKeySchedule (key.length / 4) (Nat.ofDigits 256 (key.val.map fun b => b.bv.toNat)) ⦄

/-- `AES_HW_DECRYPT_SUBROUTINE_CORRECT`: the routine writes the inverse
cipher of the input to the same block, with both blocks read little-endian. -/
@[step]
axiom aes_hw_decrypt_block_spec (k : AesHwDecKey) (b : Std.Array U8 16#usize)
    (hk : (hwDecRoundKeys k).length = 11 ∨ (hwDecRoundKeys k).length = 13 ∨ (hwDecRoundKeys k).length = 15) :
    AesHwDecKey.decrypt_block k b ⦃ r => loadBytes r.val = aesv8Decrypt (hwDecRoundKeys k) (loadBytes b.val) ⦄

/-- `AES_HW_CBC_ENCRYPT_SUBROUTINE_CORRECT`, projected onto the in-place
buffer. The assembly's next IV is the last output block for a nonempty
buffer, written to the wrapper's local IV copy. -/
@[step]
axiom aes_hw_cbc_encrypt_spec (k : AesHwKey) (iv : Std.Array U8 16#usize)
    (blocks : Slice (Std.Array U8 16#usize)) (hn : 16 * blocks.length < 2 ^ 32)
    (hk : (hwRoundKeys k).length = 11 ∨ (hwRoundKeys k).length = 13 ∨ (hwRoundKeys k).length = 15) :
    AesHwKey.cbc_encrypt k iv blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesv8Encrypt (hwRoundKeys k) (loadBytes blocks.val[i]!.val ^^^
          if i = 0 then loadBytes iv.val else loadBytes r.val[i - 1]!.val) ⦄

/-- `AES_HW_CBC_DECRYPT_SUBROUTINE_CORRECT`, projected onto the in-place
buffer. The assembly's next IV is the last original ciphertext block for a
nonempty buffer, written to the wrapper's local IV copy. -/
@[step]
axiom aes_hw_cbc_decrypt_spec (k : AesHwDecKey) (iv : Std.Array U8 16#usize)
    (blocks : Slice (Std.Array U8 16#usize)) (hn : 16 * blocks.length < 2 ^ 32)
    (hk : (hwDecRoundKeys k).length = 11 ∨ (hwDecRoundKeys k).length = 13 ∨ (hwDecRoundKeys k).length = 15) :
    AesHwDecKey.cbc_decrypt k iv blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesv8Decrypt (hwDecRoundKeys k) (loadBytes blocks.val[i]!.val) ^^^
          if i = 0 then loadBytes iv.val else loadBytes blocks.val[i - 1]!.val ⦄

/-! ## As Vale's AES -/

theorem length_keyToRoundKeys (alg : Algorithm) (kw : List (BitVec 32)) :
    (keyToRoundKeys alg kw).length = nr alg + 1 := by
  rw [keyToRoundKeys_eq]; simp

theorem hw_length (alg : Algorithm) (kw : List (BitVec 32)) (k : AesHwKey) (hk : hwRoundKeys k = keyToRoundKeys alg kw) :
    (hwRoundKeys k).length = 11 ∨ (hwRoundKeys k).length = 13 ∨ (hwRoundKeys k).length = 15 := by
  rw [hk, length_keyToRoundKeys]; cases alg <;> simp [nr]

/-- `AesHwKey::new` holds Vale's round keys for a key of the length `alg` takes. -/
theorem aes_hw_key_new_vale (alg : Algorithm) (key : Slice U8) (hk : KeyLen alg key.length)
    (token : low.arm.cpu.HaveCryptoExt) :
    AesHwKey.new key token ⦃ k => hwRoundKeys k = keyToRoundKeys alg (seqNat8ToSeqNat32LE (key.val.map (·.bv))) ⦄ := by
  have hl : key.length = 4 * nk alg := by rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [nk, h]
  have hk' : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := by
    rcases hk with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  apply WP.spec_mono (aes_hw_key_new_spec key token hk')
  intro k h
  rw [h, show key.length / 4 = nk alg by omega, ← aesv8KeySchedule_eq alg _ (by simp [Slice.length] at hl ⊢; omega),
    List.map_map]
  rfl

/-- `AesHwKey::encrypt_block` under Vale's round keys of `kw` is Vale's AES. -/
theorem aes_hw_encrypt_block_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : AesHwKey)
    (hk : hwRoundKeys k = keyToRoundKeys alg kw) (b : Std.Array U8 16#usize) :
    AesHwKey.encrypt_block k b ⦃ r => loadBytes r.val = aesEncrypt alg kw (loadBytes b.val) ⦄ := by
  apply WP.spec_mono (aes_hw_encrypt_block_spec k b (hw_length alg kw k hk))
  intro r hr
  rw [hr, aesv8Encrypt_eq alg _ (by rw [hk, length_keyToRoundKeys]), hk, aesEncrypt]

/-- `AesHwKey::ctr32` under Vale's round keys of `kw`, from `ivec` holding
counter block `J` reversed, XORs block `i` with Vale's AES of counter block
`inc32 J i` reversed. -/
theorem aes_hw_ctr32_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : AesHwKey)
    (hk : hwRoundKeys k = keyToRoundKeys alg kw) (J : Quad32) (ivec : Std.Array U8 16#usize)
    (hiv : loadBytes ivec.val = reverseBytesQuad32 J) (blocks : Slice (Std.Array U8 16#usize)) :
    AesHwKey.ctr32 k ivec blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        loadBytes blocks.val[i]!.val ^^^ aesEncrypt alg kw (reverseBytesQuad32 (inc32 J i)) ⦄ := by
  apply WP.spec_mono (aes_hw_ctr32_spec k ivec blocks (hw_length alg kw k hk))
  rintro r ⟨hl, hr⟩
  refine ⟨hl, fun i hi => ?_⟩
  rw [hr i hi, hiv, aesCtr32Block_rev, aesv8Encrypt_eq alg _ (by rw [hk, length_keyToRoundKeys]), hk, aesEncrypt]

/-- `AesHwDecKey::new` holds FIPS 197's equivalent inverse round keys
in reverse order. -/
theorem aes_hw_dec_key_new_vale (alg : Algorithm) (key : Slice U8) (hk : KeyLen alg key.length)
    (token : low.arm.cpu.HaveCryptoExt) :
    AesHwDecKey.new key token ⦃ k => (hwDecRoundKeys k).reverse =
      eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE (key.val.map (·.bv)))) ⦄ := by
  have hl : key.length = 4 * nk alg := by rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [nk, h]
  have hk' : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := by
    rcases hk with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  apply WP.spec_mono (aes_hw_dec_key_new_spec key token hk')
  intro k h
  rw [h, show key.length / 4 = nk alg by omega, ← aesv8DecKeySchedule_eq alg _ (by simp [Slice.length] at hl ⊢; omega),
    List.map_map]
  rfl

theorem hw_dec_length (alg : Algorithm) (kw : List (BitVec 32)) (k : AesHwDecKey)
    (hk : (hwDecRoundKeys k).reverse = eqInvRoundKeys alg (keyToRoundKeys alg kw)) :
    (hwDecRoundKeys k).length = nr alg + 1 := by
  rw [← List.length_reverse, hk]
  simp [eqInvRoundKeys]

theorem hw_dec_rounds (alg : Algorithm) (kw : List (BitVec 32)) (k : AesHwDecKey)
    (hk : (hwDecRoundKeys k).reverse = eqInvRoundKeys alg (keyToRoundKeys alg kw)) :
    (hwDecRoundKeys k).length = 11 ∨ (hwDecRoundKeys k).length = 13 ∨ (hwDecRoundKeys k).length = 15 := by
  rw [hw_dec_length alg kw k hk]
  cases alg <;> decide

/-- `AesHwDecKey::decrypt_block` runs FIPS 197's equivalent inverse cipher. -/
theorem aes_hw_decrypt_block_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : AesHwDecKey)
    (hk : (hwDecRoundKeys k).reverse = eqInvRoundKeys alg (keyToRoundKeys alg kw)) (b : Std.Array U8 16#usize) :
    AesHwDecKey.decrypt_block k b ⦃ r => loadBytes r.val = aesDecrypt alg kw (loadBytes b.val) ⦄ := by
  apply WP.spec_mono (aes_hw_decrypt_block_spec k b (hw_dec_rounds alg kw k hk))
  intro r hr
  rw [hr, aesv8Decrypt_eq alg _ (hw_dec_length alg kw k hk), hk, aesDecrypt]

end rind.armv7
