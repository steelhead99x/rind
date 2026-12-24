module
public import Rind.Armv7.AesHw
@[expose] public section
open rind.armv7.aes
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.s2n rind.s2n.gcm

/-!
# AES on armv7's NEON

`low::arm::vpaes_armv7`'s `NeonKey` runs aws-lc's `vpaes_set_encrypt_key`,
`vpaes_encrypt_key_to_bsaes`, `vpaes_encrypt`, `vpaes_ctr32_encrypt_blocks`,
and `bsaes_ctr32_encrypt_blocks`, which `proofs/hol-light/armv7/`'s
`vpaes_set_encrypt_key.ml`, `vpaes_encrypt_key_to_bsaes.ml`,
`vpaes_encrypt.ml`, `vpaes_ctr32.ml`, and `bsaes_ctr32.ml` prove, on
s2n-bignum's AArch32 model of the bytes rind's build emits, run FIPS 197's
cipher, `aes_cipher_spec.ml`'s `aes_fips_cipher`, under the FIPS 197 key
schedule, s2n-bignum's `aes128_key_expansion` and `aes256_key_expansion` and
`common/fips197_192.ml`'s `aes192_key_expansion`, which
`Rind.Armv7.AesSpec` transliterates. `admin/hol-axioms-armv7` generates an
axiom from each theorem about the Rust wrapper around the routine
(`Rind.Armv7.Generated.Aes`): `Schedule::vpaes` and `Schedule::to_bsaes`,
which the translated `NeonKey::new` runs in turn, and `NeonKey`'s ciphers.
Each theorem under "The routines" restates one over the round count and
round keys each `AES_KEY` holds (`vpaesKeys`, `bsaesKeys`). This file proves
the specs Vale's: `aes_fips_cipher` with `nr alg - 1` middle rounds is
`eval_cipher`, each block's bytes reversed (`aesFipsCipher_eq`), and the
schedule of a key's bytes is `key_to_round_keys_LE` of their words
(`fipsKeyExpansion_eq`). `NeonKey::ctr32` is translated:
`Rind.Armv7.AesGcm`'s `neon_ctr32_vale` proves that its split, bsaes for the
run `bsaes_blocks` picks and vpaes from the counter `add32` steps past it,
XORs in GCTR's keystream.

For decryption the same generator reads the proofs of
`vpaes_set_decrypt_key`, `vpaes_decrypt_key_to_bsaes`, `vpaes_decrypt` and
`bsaes_cbc_encrypt`. The translated `NeonDecKey::new` runs
`Schedule::vpaes_dec` and `Schedule::to_bsaes_dec`. Both schedules hold
the equivalent inverse round keys in decryption order. The byte transforms
`vpaesKey` and `vpaesDecKey` stay opaque since they only link the key
setups to their conversions and ciphers. `AesModes` proves how the translated
CBC decryption loop uses the last input block that the bitsliced routine
writes back as the new IV.

For each routine HOL Light also proves that the code, key and buffer
addresses, round count, block count, incoming stack pointer, and caller's
return address determine its trace through return
(`VPAES_SET_ENCRYPT_KEY_SAFE`, `VPAES_ENCRYPT_KEY_TO_BSAES_SAFE`,
`VPAES_ENCRYPT_SAFE`, `VPAES_CTR32_ENCRYPT_BLOCKS_SAFE`,
`BSAES_CTR32_ENCRYPT_BLOCKS_SAFE`, `VPAES_SET_DECRYPT_KEY_SAFE`,
`VPAES_DECRYPT_KEY_TO_BSAES_SAFE`, `VPAES_DECRYPT_SAFE`, and
`BSAES_CBC_ENCRYPT_SAFE`).
-/

namespace rind.armv7

open low.arm.vpaes_armv7 (NeonKey NeonDecKey)

/-! ## The key as the routines read it -/

/-- The 24 bytes of an AES-192 key as the number the key schedule takes: the
16-byte block of its first 16 bytes, then the top half of the block of its
last 8, each read big-endian, as `vpaes_set_encrypt_key.ml`'s
`VPAES_SET_ENCRYPT_KEY_SAFE` joins them. -/
def key192 (l : List (BitVec 8)) : BitVec 192 :=
  beBlock (l.take 16) ++ (beBlock (l.drop 16 ++ List.replicate 8 0)).extractLsb' 64 64

/-- FIPS 197's round keys of a 16-, 24-, or 32-byte key, as the key setup
theorems for each length state them. -/
def fipsKeyExpansion (l : List (BitVec 8)) : List (BitVec 128) :=
  if l.length = 16 then aes128KeyExpansion (beBlock l)
  else if l.length = 24 then aes192KeyExpansion (key192 l)
  else aes256KeyExpansion (beBlock (l.take 16)) (beBlock (l.drop 16))

/-! ## The cipher is Vale's -/

theorem aesFipsRounds_rev (s : BitVec 128) (ks : List (BitVec 128)) : ∀ n,
    reverseBytesQuad32 (aesFipsRounds n s ks) = evalRounds (reverseBytesQuad32 s) (ks.map reverseBytesQuad32) n
  | 0 => rfl
  | n + 1 => by rw [aesFipsRounds, rev_round, aesFipsRounds_rev s ks n, evalRounds, getElem!_map_rev]

/-- `aes_fips_cipher` with `nr alg - 1` middle rounds, bytes reversed, is
Vale's `eval_cipher` on the reversed round keys. -/
theorem aesFipsCipher_eq (alg : Algorithm) (x : BitVec 128) (ks : List (BitVec 128)) :
    reverseBytesQuad32 (aesFipsCipher (nr alg - 1) x ks) =
      evalCipher alg (reverseBytesQuad32 x) (ks.map reverseBytesQuad32) := by
  have h : nr alg - 1 + 1 = nr alg := by cases alg <;> rfl
  rw [aesFipsCipher, rev_finalRound, aesFipsRounds_rev, rev_xor, evalCipher, getElem!_map_rev, getElem!_map_rev, h]

/-! ## The key schedule is Vale's -/

/-- Words `4 r` to `4 r + 3`, joined, are Vale's round key `r`, bytes
reversed. -/
theorem rev_wordJoin4_bswap (a b c d : BitVec 32) :
    reverseBytesQuad32 (wordJoin4 (bswap a, bswap b, bswap c, bswap d)) = mkfour a b c d := by
  rw [← rev_mkfour, reverseBytesQuad32_involutive]

/-- Each word of the AES-192 schedule is Vale's, bytes swapped. -/
theorem aes192KeyWord_eq (key : BitVec 192) (kw : List (BitVec 32))
    (hk : ∀ i < 6, key.extractLsb' (32 * (5 - i)) 32 = bswap kw[i]!) :
    ∀ i, i < 52 → aes192KeyWord key i = bswap (scheduleWord .AES_192 kw i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rw [aes192KeyWord, scheduleWord]
    by_cases h6 : i < 6
    · rw [ite_eq_left h6, dite_eq_left (by simp [nk]; omega), hk i h6]
    rw [ite_eq_right h6, dite_eq_right (by simp [nk]; omega)]
    simp only [nk, show ¬ (6 > 6 ∧ i % 6 = 4) by omega, ite_false]
    rw [ih (i - 1) (by omega) (by omega), ih (i - 6) (by omega) (by omega)]
    by_cases hm : i % 6 = 0
    · rw [ite_eq_left hm, ite_eq_left hm, aesKexpCore_bswap (r := i / 6 - 1) (by omega)]
    · rw [ite_eq_right hm, ite_eq_right hm, bswap_xor]

theorem keyWord_scheduleWord (alg : Algorithm) (kw : List (BitVec 32)) (i : Nat) :
    keyWord alg kw i = scheduleWord alg kw i := by
  rw [keyWord, (expandKey_spec alg kw (i + 1)).2 i (by omega)]

/-- The words of `key192`'s number are the key's words, bytes swapped. -/
theorem key192_words (l : List (BitVec 8)) (hl : l.length = 24) :
    ∀ i < 6, (key192 l).extractLsb' (32 * (5 - i)) 32 = bswap (seqNat8ToSeqNat32LE l)[i]! := by
  have ha := wordSplit4_beBlock (l.take 16) (by simp [hl])
  have hb := wordSplit4_beBlock (l.drop 16 ++ List.replicate 8 0) (by simp [hl])
  have hw : seqNat8ToSeqNat32LE l =
      seqNat8ToSeqNat32LE (l.take 16) ++ seqNat8ToSeqNat32LE (l.drop 16) := by
    rw [← seqNat8ToSeqNat32LE_append _ _ (by simp [hl]), List.take_append_drop]
  have hw2 : seqNat8ToSeqNat32LE (l.drop 16 ++ List.replicate 8 0) =
      seqNat8ToSeqNat32LE (l.drop 16) ++ seqNat8ToSeqNat32LE (List.replicate 8 0) :=
    seqNat8ToSeqNat32LE_append _ _ (by simp [hl])
  have hla : (seqNat8ToSeqNat32LE (l.take 16)).length = 4 := by simp [seqNat8ToSeqNat32LE, hl]
  have hlb : (seqNat8ToSeqNat32LE (l.drop 16)).length = 2 := by simp [seqNat8ToSeqNat32LE, hl]
  simp only [wordSplit4, Prod.mk.injEq] at ha hb
  obtain ⟨a0, a1, a2, a3⟩ := ha
  obtain ⟨b0, b1, -, -⟩ := hb
  rw [hw2, getElem!_append_lt (by omega)] at b0
  rw [hw2, getElem!_append_lt (by omega)] at b1
  intro i hi
  rw [hw]
  interval_cases i
  · rw [key192, extractLsb'_append_hi _ _ (by omega), a0, getElem!_append_lt (by omega)]
  · rw [key192, extractLsb'_append_hi _ _ (by omega), a1, getElem!_append_lt (by omega)]
  · rw [key192, extractLsb'_append_hi _ _ (by omega), a2, getElem!_append_lt (by omega)]
  · rw [key192, extractLsb'_append_hi _ _ (by omega), a3, getElem!_append_lt (by omega)]
  · rw [key192, extractLsb'_append_lo _ _ (by omega), extractLsb'_extractLsb' _ (by omega), b0,
      getElem!_append_ge (by omega), hla]
  · rw [key192, extractLsb'_append_lo _ _ (by omega), extractLsb'_extractLsb' _ (by omega), b1,
      getElem!_append_ge (by omega), hla]

/-- s2n-bignum's AES-192 key schedule, its blocks' bytes reversed, is
Vale's. -/
theorem aes192KeyExpansion_eq (l : List (BitVec 8)) (hl : l.length = 24) :
    (aes192KeyExpansion (key192 l)).map reverseBytesQuad32 = keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE l) := by
  have hw := aes192KeyWord_eq (key192 l) _ (key192_words l hl)
  rw [keyToRoundKeys_eq, aes192KeyExpansion, listOfSeq, List.map_map]
  apply List.map_congr_left
  intro r hr
  simp only [List.mem_range] at hr
  simp only [Function.comp_apply, roundKey, keyWord_scheduleWord]
  rw [hw _ (by omega), hw _ (by omega), hw _ (by omega), hw _ (by omega), rev_wordJoin4_bswap]

/-- FIPS 197's schedule of a key's bytes, its blocks' bytes reversed, is
Vale's of its words. -/
theorem fipsKeyExpansion_eq (alg : Algorithm) (l : List (BitVec 8)) (hl : l.length = 4 * nk alg) :
    (fipsKeyExpansion l).map reverseBytesQuad32 = keyToRoundKeys alg (seqNat8ToSeqNat32LE l) := by
  cases alg with
  | AES_128 =>
    simp only [nk] at hl
    rw [fipsKeyExpansion, ite_eq_left hl, aes128KeyExpansion_eq l hl]
  | AES_192 =>
    simp only [nk] at hl
    rw [fipsKeyExpansion, ite_eq_right (by omega), ite_eq_left hl, aes192KeyExpansion_eq l hl]
  | AES_256 =>
    simp only [nk] at hl
    rw [fipsKeyExpansion, ite_eq_right (by omega), ite_eq_right (by omega),
      aes256KeyExpansion_eq _ _ (by simp [hl]) (by simp [hl]), List.take_append_drop]

/-! ## The routines, restated -/

/-- A key's vpaes `AES_KEY` as the routines read it: its round count `n`, the
32-bit word at byte 240, and its first `n + 2` round keys, each the
little-endian value of 16 bytes (`bytes128`), 16 bytes apart. -/
def vpaesKeys (k : NeonKey) : Nat × List (BitVec 128) :=
  (k.vpaes.rounds.val, aesKeyQuads k.vpaes.rd_key (k.vpaes.rounds.val + 2))

/-- A key's bsaes `AES_KEY` as the routines read it: its round count `n + 1`,
the 32-bit word at byte 240, and the `n + 2` round keys from byte 0, each
`bytes128` 16 bytes apart; `n` here is the count of middle rounds. -/
def bsaesKeys (k : NeonKey) : Nat × List (BitVec 128) :=
  (k.bsaes.rounds.val, aesKeyQuads k.bsaes.rd_key (k.bsaes.rounds.val + 1))

/-- Each of `count` round keys a key holds is the list's. -/
theorem quads_premises (rd : Std.Array U32 60#usize) {count : Nat} {l : List (BitVec 128)}
    (h : aesKeyQuads rd count = l) :
    ∀ j < count, BitVec.ofNat 128 (rind.spec.words32Nat ((rd.val.drop (4 * j)).take 4)) = l[j]! := by
  intro j hj
  rw [← h, getElem!_aesKeyQuads rd hj]

/-- A schedule the routines store `n` rounds and the `n + 2` keys of `l` in. -/
theorem schedule_stored (s : low.arm.vpaes_armv7.Schedule) (n c : Nat) (l : List (BitVec 128)) (hn : n < 2 ^ 32)
    (hl : l.length = n + c) (hr : s.rounds.bv = BitVec.ofNat 32 n)
    (h : ∀ j < n + c, BitVec.ofNat 128 (rind.spec.words32Nat ((s.rd_key.val.drop (4 * j)).take 4)) = l[j]!) :
    s.rounds.val = n ∧ aesKeyQuads s.rd_key (s.rounds.val + c) = l := by
  have hv := val_of_bv_eq hr hn
  exact ⟨hv, by rw [hv]; exact aesKeyQuads_eq _ _ l hl h⟩

theorem length_vpaesSchedule (n : Nat) (ks : List (BitVec 128)) : (vpaesSchedule n ks).length = n + 2 := by
  simp [vpaesSchedule, listOfSeq]

theorem length_bsaesSchedule (n : Nat) (ks : List (BitVec 128)) : (bsaesSchedule n ks).length = n + 2 := by
  simp [bsaesSchedule, listOfSeq]

theorem map_bv_take (key : List U8) (n : Nat) : (key.take n).map (·.bv) = (key.map (·.bv)).take n :=
  List.map_take ..

/-- Bytes read little-endian are their big-endian block, bytes reversed. -/
theorem loadBytes_eq_rev (key : List U8) : loadBytes key = reverseBytesQuad32 (beBlock (key.map (·.bv))) := by
  rw [beBlock, reverseBytesQuad32_involutive, loadBytes]

theorem aes192KeyWord_lt (key : BitVec 192) {i : Nat} (hi : i < 6) :
    aes192KeyWord key i = key.extractLsb' (32 * (5 - i)) 32 := by
  rw [aes192KeyWord, ite_eq_left hi]

/-- The first four words of `key192`'s schedule are the block of the key's
first 16 bytes. -/
theorem vpaes192Quad_key192 (l : List (BitVec 8)) : vpaes192Quad (key192 l) 0 = beBlock (l.take 16) := by
  rw [vpaes192Quad, aes192KeyWord_lt _ (by decide), aes192KeyWord_lt _ (by decide), aes192KeyWord_lt _ (by decide),
    aes192KeyWord_lt _ (by decide), key192]
  generalize beBlock (l.take 16) = a
  generalize (beBlock (l.drop 16 ++ List.replicate 8 0)).extractLsb' 64 64 = b
  simp only [wordJoin4]
  bv_decide

/-- A 64-bit word's value is that of its little-endian bytes. -/
theorem ofNat_leNat (w : Nat) (d : List U8) : BitVec.ofNat w (rind.spec.leNat d) = (BitVec.fromLEBytes (d.map (·.bv))).setWidth w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, rind.spec.toNat_fromLEBytes, List.map_map]
  rfl

theorem getLsbD_fromLEBytes (m : List (BitVec 8)) (k : Nat) :
    (BitVec.fromLEBytes m).getLsbD k = (m[k / 8]!).getLsbD (k % 8) := by
  have := BitVec.fromLEBytes_getElem! m k
  rw [BitVec.getElem!_eq_testBit_toNat] at this
  rw [← BitVec.testBit_toNat, this]
  rfl

/-- Eight bytes read little-endian, the last most significant. -/
theorem fromLEBytes_eight (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (BitVec.fromLEBytes [b0, b1, b2, b3, b4, b5, b6, b7]).setWidth 64 = b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, getLsbD_fromLEBytes]
  interval_cases i <;>
    simp (config := { decide := true }) only [BitVec.getLsbD_append, List.getElem!_cons_zero,
      List.getElem!_cons_succ, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, ↓reduceIte, Bool.true_and, decide_true]

/-- Eight bytes and eight zeros read little-endian. -/
theorem fromLEBytes_eight_zero (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (BitVec.fromLEBytes ([b0, b1, b2, b3, b4, b5, b6, b7] ++ List.replicate 8 0)).setWidth 128 =
      0#64 ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, getLsbD_fromLEBytes]
  by_cases hlo : i < 64
  · interval_cases i <;>
    simp (config := { decide := true }) only [BitVec.getLsbD_append, List.getElem!_cons_zero,
      List.getElem!_cons_succ, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, ↓reduceIte, Bool.true_and,
      List.cons_append, List.nil_append, decide_true]
  · have h8 : 8 ≤ i / 8 := by omega
    have hz : ([b0, b1, b2, b3, b4, b5, b6, b7] ++ List.replicate 8 (0 : BitVec 8))[i / 8]! = 0 := by
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by simp; omega), List.getElem_replicate]
    rw [hz, BitVec.getLsbD_append]
    simp [show ¬ i < 64 from hlo]

/-- The low half of `key192`'s number, bytes reversed, is its last 8 bytes
read little-endian. -/
theorem bytereverse64_key192 (d : List (BitVec 8)) (hd : d.length = 8) :
    bytereverse64 ((beBlock (d ++ List.replicate 8 0)).extractLsb' 64 64) = (BitVec.fromLEBytes d).setWidth 64 := by
  match d, hd with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    rw [beBlock, leBytesToQuad32, rind.exec.packLE_eq, fromLEBytes_eight_zero, fromLEBytes_eight, rev_closed]
    simp only [bytereverse64]
    bv_decide

private theorem key192_tail (key : Slice U8) (h : key.length = 24) :
    BitVec.ofNat 64 (rind.spec.leNat ((key.val.drop 16).take 8)) =
      bytereverse64 ((key192 (key.val.map (·.bv))).extractLsb' 0 64) := by
  have hl : (key.val.map (·.bv)).length = key.length := by simp [Slice.length]
  rw [ofNat_leNat, key192, extractLsb'_append_lo _ _ (by omega), extractLsb'_self _ rfl,
    bytereverse64_key192 _ (by simp [hl, h]), List.map_take, List.map_drop,
    List.take_of_length_le (by simp [hl, h])]

/-- vpaes's key setup of a 16-, 24-, or 32-byte key stores `nk + 5` middle
rounds and `vpaes_schedule` of FIPS 197's schedule of the key, each theorem
taking the key's bytes big-endian. -/
theorem vpaes_schedule_spec (key : Slice U8) (token : low.arm.cpu.HaveNeon)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    low.arm.vpaes_armv7.Schedule.vpaes key token ⦃ r => r.rounds.bv = BitVec.ofNat 32 (key.length / 4 + 5) ∧
      ∀ j < key.length / 4 + 5 + 2, BitVec.ofNat 128 (rind.spec.words32Nat ((r.rd_key.val.drop (4 * j)).take 4)) =
        (vpaesSchedule (key.length / 4 + 5) (fipsKeyExpansion (key.val.map (·.bv))))[j]! ⦄ := by
  have hl : (key.val.map (·.bv)).length = key.length := by simp [Slice.length]
  rcases hk with h | h | h
  · apply WP.spec_mono (vpaes_set_encrypt_key_128_generated key token (beBlock (key.val.map (·.bv))) h
      (by rw [loadBytes_eq_rev, map_bv_take, List.take_of_length_le (by omega)]))
    rintro r ⟨hr, hq⟩
    simp (config := { decide := true }) only [fipsKeyExpansion, hl, h, Nat.reduceDiv, Nat.reduceAdd, ↓reduceIte]
    exact ⟨hr, hq⟩
  · apply WP.spec_mono (vpaes_set_encrypt_key_192_generated key token (key192 (key.val.map (·.bv))) h
      (by rw [vpaes192Quad_key192, loadBytes_eq_rev, map_bv_take])
      (by exact key192_tail key h))
    rintro r ⟨hr, hq⟩
    simp (config := { decide := true }) only [fipsKeyExpansion, hl, h, Nat.reduceDiv, Nat.reduceAdd, ↓reduceIte]
    exact ⟨hr, hq⟩
  · apply WP.spec_mono (vpaes_set_encrypt_key_256_generated key token (beBlock ((key.val.map (·.bv)).take 16))
      (beBlock ((key.val.map (·.bv)).drop 16)) h
      (by rw [loadBytes_eq_rev, map_bv_take])
      (by rw [loadBytes_eq_rev, map_bv_take, List.map_drop, List.take_of_length_le (by simp [hl, h])]))
    rintro r ⟨hr, hq⟩
    simp (config := { decide := true }) only [fipsKeyExpansion, hl, h, Nat.reduceDiv, Nat.reduceAdd, ↓reduceIte]
    exact ⟨hr, hq⟩

/-- `VPAES_SET_ENCRYPT_KEY_128_SUBROUTINE_CORRECT`, `_192_`, and `_256_`,
then `VPAES_ENCRYPT_KEY_TO_BSAES_FIPS197_SUBROUTINE_CORRECT`: for a key of
`nk` = 4, 6, or 8 words, the first routine stores `nk + 5` middle rounds and
`vpaes_schedule` of FIPS 197's schedule of the key, read big-endian as each
theorem takes it, and returns 0, so `new`'s assertion holds, and the second
stores `bsaes_schedule` of the same round keys, beside its round count plus
one. -/
@[step]
theorem neon_key_new_spec (key : Slice U8) (token : low.arm.cpu.HaveNeon)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    NeonKey.new key token ⦃ k =>
      vpaesKeys k = (key.length / 4 + 5, vpaesSchedule (key.length / 4 + 5) (fipsKeyExpansion (key.val.map (·.bv)))) ∧
      bsaesKeys k = (key.length / 4 + 5 + 1, bsaesSchedule (key.length / 4 + 5) (fipsKeyExpansion (key.val.map (·.bv)))) ⦄ := by
  have hn : key.length / 4 + 5 = 9 ∨ key.length / 4 + 5 = 11 ∨ key.length / 4 + 5 = 13 := by omega
  unfold low.arm.vpaes_armv7.NeonKey.new
  apply WP.spec_bind (vpaes_schedule_spec key token hk)
  rintro v ⟨hr, hq⟩
  apply WP.spec_bind (vpaes_encrypt_key_to_bsaes_generated v token _ _ hn hr hq)
  rintro b ⟨hbr, hbq⟩
  rw [WP.spec_ok]
  obtain ⟨hv, hvl⟩ := schedule_stored v _ 2 _ (by omega) (length_vpaesSchedule _ _) hr hq
  obtain ⟨hb, hbl⟩ := schedule_stored b _ 1 _ (by omega) (by rw [length_bsaesSchedule]) hbr (fun j hj => hbq j (by omega))
  refine ⟨?_, ?_⟩
  · rw [vpaesKeys]; dsimp only; rw [hvl, hv]
  · rw [bsaesKeys]; dsimp only; rw [hbl, hb]

/-- A key whose `AES_KEY` holds `n` rounds and `l`'s keys meets the
generated axioms' premises. -/
theorem keys_premises (s : low.arm.vpaes_armv7.Schedule) (n c : Nat) (l : List (BitVec 128))
    (h : (s.rounds.val, aesKeyQuads s.rd_key (s.rounds.val + c)) = (n, l)) :
    s.rounds.bv = BitVec.ofNat 32 n ∧
      ∀ j < n + c, BitVec.ofNat 128 (rind.spec.words32Nat ((s.rd_key.val.drop (4 * j)).take 4)) = l[j]! := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨hr, hl⟩ := h
  rw [hr] at hl
  exact ⟨by rw [bv_eq_ofNat_val, hr], quads_premises _ hl⟩

/-- `VPAES_ENCRYPT_FIPS197_SUBROUTINE_CORRECT`: with 9, 11, or 13 middle
rounds and the vpaes schedule of `ks`, the routine writes FIPS 197's cipher
of the block under `ks`, each block's bytes reversed. -/
@[step]
theorem neon_encrypt_block_spec (k : NeonKey) (b : Std.Array U8 16#usize) (n : Nat) (ks : List (BitVec 128))
    (hn : n = 9 ∨ n = 11 ∨ n = 13) (hk : vpaesKeys k = (n, vpaesSchedule n ks)) :
    NeonKey.encrypt_block k b ⦃ r =>
      loadBytes r.val = reverseBytesQuad32 (aesFipsCipher n (reverseBytesQuad32 (loadBytes b.val)) ks) ⦄ :=
  neon_encrypt_block_spec_generated k b n ks hn (keys_premises _ _ 2 _ hk).1 (keys_premises _ _ 2 _ hk).2

/-- `BSAES_CTR32_SUBROUTINE_CORRECT`, in place as `ctr32_bsaes` calls it on
eight blocks or more: block `i`, read little-endian, becomes itself XORed
with `bsaes_ctr32_stream n ks iv i`, FIPS 197's cipher of
`aes_ctr32_block iv i` under `ks`, bytes reversed on the way in and out, for
`iv` the counter block read little-endian. -/
@[step]
theorem neon_ctr32_bsaes_spec (k : NeonKey) (ivec : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (n : Nat) (ks : List (BitVec 128)) (hn : n = 9 ∨ n = 11 ∨ n = 13) (hk : bsaesKeys k = (n + 1, bsaesSchedule n ks))
    (h8 : 8 ≤ blocks.length) (hlen : 16 * blocks.length < 2 ^ 32) :
    NeonKey.ctr32_bsaes k ivec blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        reverseBytesQuad32 (aesFipsCipher n (reverseBytesQuad32 (aesCtr32Block (loadBytes ivec.val) i)) ks) ⦄ :=
  neon_ctr32_bsaes_spec_generated k ivec blocks n ks hlen hn h8 (keys_premises _ _ 1 _ hk).1
    (fun j hj => (keys_premises _ _ 1 _ hk).2 j (by omega))

/-- `VPAES_CTR32_FIPS197_SUBROUTINE_CORRECT`, in place as `ctr32_vpaes` calls
it: block `i` becomes itself XORed with FIPS 197's cipher of
`aes_ctr32_block iv i` under `ks`, each in a block's byte order. -/
@[step]
theorem neon_ctr32_vpaes_spec (k : NeonKey) (ivec : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (n : Nat) (ks : List (BitVec 128)) (hn : n = 9 ∨ n = 11 ∨ n = 13) (hk : vpaesKeys k = (n, vpaesSchedule n ks))
    (hlen : 16 * blocks.length < 2 ^ 32) :
    NeonKey.ctr32_vpaes k ivec blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        reverseBytesQuad32 (aesFipsCipher n (reverseBytesQuad32 (aesCtr32Block (loadBytes ivec.val) i)) ks) ⦄ :=
  neon_ctr32_vpaes_spec_generated k ivec blocks n ks hlen hn (keys_premises _ _ 2 _ hk).1 (keys_premises _ _ 2 _ hk).2

/-! ## As Vale's AES -/

/-- A `NeonKey` keyed with `kw`: both its schedules hold FIPS 197 round keys
that are Vale's of `kw`, bytes reversed. -/
def NeonKeyed (alg : Algorithm) (kw : List (BitVec 32)) (k : NeonKey) : Prop :=
  ∃ ks, ks.map reverseBytesQuad32 = keyToRoundKeys alg kw ∧
    vpaesKeys k = (nr alg - 1, vpaesSchedule (nr alg - 1) ks) ∧ bsaesKeys k = (nr alg, bsaesSchedule (nr alg - 1) ks)

theorem nr_sub_one (alg : Algorithm) : nr alg - 1 = 9 ∨ nr alg - 1 = 11 ∨ nr alg - 1 = 13 := by
  cases alg <;> simp [nr]

theorem nr_sub_one_add_one (alg : Algorithm) : nr alg - 1 + 1 = nr alg := by
  cases alg <;> rfl

/-- `NeonKey::new` of a key of a length `alg` takes is keyed with the key's
words. -/
theorem neon_key_new_vale (alg : Algorithm) (key : Slice U8) (hk : KeyLen alg key.length)
    (token : low.arm.cpu.HaveNeon) :
    NeonKey.new key token ⦃ k => NeonKeyed alg (seqNat8ToSeqNat32LE (key.val.map (·.bv))) k ⦄ := by
  have hl : key.length = 4 * nk alg := by rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [nk, h]
  have hk' : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := by
    rcases hk with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hn : key.length / 4 + 5 = nr alg - 1 := by
    rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [nr, h]
  apply WP.spec_mono (neon_key_new_spec key token hk')
  rintro k ⟨hv, hb⟩
  rw [hn] at hv
  rw [hn, nr_sub_one_add_one] at hb
  exact ⟨_, fipsKeyExpansion_eq alg _ (by simp [Slice.length] at hl ⊢; omega), hv, hb⟩

/-- `NeonKey::encrypt_block` under a key keyed with `kw` is Vale's AES. -/
theorem neon_encrypt_block_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : NeonKey) (hk : NeonKeyed alg kw k)
    (b : Std.Array U8 16#usize) :
    NeonKey.encrypt_block k b ⦃ r => loadBytes r.val = aesEncrypt alg kw (loadBytes b.val) ⦄ := by
  obtain ⟨ks, hks, hv, -⟩ := hk
  apply WP.spec_mono (neon_encrypt_block_spec k b _ ks (nr_sub_one alg) hv)
  intro r hr
  rw [hr, aesFipsCipher_eq, hks, reverseBytesQuad32_involutive, aesEncrypt]

/-- `NeonKey::ctr32_bsaes` under a key keyed with `kw` XORs in Vale's AES of
the counter blocks `inc32` counts from `J`. -/
theorem neon_ctr32_bsaes_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : NeonKey) (hk : NeonKeyed alg kw k)
    (J : Quad32) (ivec : Std.Array U8 16#usize) (hiv : loadBytes ivec.val = reverseBytesQuad32 J)
    (blocks : Slice (Std.Array U8 16#usize)) (h8 : 8 ≤ blocks.length)
    (hlen : 16 * blocks.length < 2 ^ 32) :
    NeonKey.ctr32_bsaes k ivec blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        loadBytes blocks.val[i]!.val ^^^ aesEncrypt alg kw (reverseBytesQuad32 (inc32 J i)) ⦄ := by
  obtain ⟨ks, hks, -, hb⟩ := hk
  apply WP.spec_mono (neon_ctr32_bsaes_spec k ivec blocks _ ks (nr_sub_one alg) (by rw [hb, nr_sub_one_add_one]) h8 hlen)
  rintro r ⟨hl, hr⟩
  refine ⟨hl, fun i hi => ?_⟩
  rw [hr i hi, hiv, aesCtr32Block_rev, reverseBytesQuad32_involutive, aesFipsCipher_eq, hks, aesEncrypt]

/-- `NeonKey::ctr32_vpaes` under a key keyed with `kw` XORs in Vale's AES of
the counter blocks `inc32` counts from `J`. -/
theorem neon_ctr32_vpaes_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : NeonKey) (hk : NeonKeyed alg kw k)
    (J : Quad32) (ivec : Std.Array U8 16#usize) (hiv : loadBytes ivec.val = reverseBytesQuad32 J)
    (blocks : Slice (Std.Array U8 16#usize)) (hlen : 16 * blocks.length < 2 ^ 32) :
    NeonKey.ctr32_vpaes k ivec blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        loadBytes blocks.val[i]!.val ^^^ aesEncrypt alg kw (reverseBytesQuad32 (inc32 J i)) ⦄ := by
  obtain ⟨ks, hks, hv, -⟩ := hk
  apply WP.spec_mono (neon_ctr32_vpaes_spec k ivec blocks _ ks (nr_sub_one alg) hv hlen)
  rintro r ⟨hl, hr⟩
  refine ⟨hl, fun i hi => ?_⟩
  rw [hr i hi, hiv, aesCtr32Block_rev, reverseBytesQuad32_involutive, aesFipsCipher_eq, hks, aesEncrypt]

/-! ## NEON decryption -/

/-- The chaining value before block `i`, read from the original ciphertext. -/
def cbcPrev (iv : Quad32) (bs : List (Std.Array U8 16#usize)) (i : Nat) : Quad32 :=
  if i = 0 then iv else loadBytes bs[i - 1]!.val

/-- Reversing the byte order and key order gives Vale's equivalent inverse schedule. -/
theorem aesFipsDecKeys_eq (alg : Algorithm) (ks : List Quad32) :
    ((aesFipsDecKeys (nr alg - 1) ks).map reverseBytesQuad32).reverse =
      eqInvRoundKeys alg (ks.map reverseBytesQuad32) := by
  have hn := nr_sub_one_add_one alg
  apply invKeys_reverse
  · simp only [aesFipsDecKeys, listOfSeq, List.length_map, List.length_range]
    omega
  · intro r hr
    rw [getElem!_map_rev, aesFipsDecKeys, listOfSeq, getElem!_range_map _ (by omega), hn]
    simp only [invKey, getElem!_map_rev, aesimc_eq]
    by_cases h0 : r = 0
    · simp [h0]
    · by_cases hn' : r = nr alg
      · simp [hn', show nr alg ≠ 0 by omega]
      · simp [h0, hn', reverseBytesQuad32_involutive]

/-- The two schedules in a `NeonDecKey`, interpreted as for `NeonKey`. -/
def vpaesDecKeys (k : NeonDecKey) : Nat × List Quad32 :=
  (k.vpaes.rounds.val, aesKeyQuads k.vpaes.rd_key (k.vpaes.rounds.val + 2))

def bsaesDecKeys (k : NeonDecKey) : Nat × List Quad32 :=
  (k.bsaes.rounds.val, aesKeyQuads k.bsaes.rd_key (k.bsaes.rounds.val + 1))

private theorem vpaes_dec_schedule_spec (key : Slice U8) (token : low.arm.cpu.HaveNeon)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    low.arm.vpaes_armv7.Schedule.vpaes_dec key token ⦃ r => r.rounds.bv = BitVec.ofNat 32 (key.length / 4 + 5) ∧
      ∀ j < key.length / 4 + 5 + 2, BitVec.ofNat 128 (rind.spec.words32Nat ((r.rd_key.val.drop (4 * j)).take 4)) =
        (vpaesDecSchedule (key.length / 4 + 5)
          (aesFipsDecKeys (key.length / 4 + 5) (fipsKeyExpansion (key.val.map (·.bv)))))[j]! ⦄ := by
  have hl : (key.val.map (·.bv)).length = key.length := by simp [Slice.length]
  rcases hk with h | h | h
  · apply WP.spec_mono (vpaes_set_decrypt_key_128_generated key token (beBlock (key.val.map (·.bv))) h
      (by rw [loadBytes_eq_rev, map_bv_take, List.take_of_length_le (by omega)]))
    rintro r ⟨hr, hq⟩
    simp (config := { decide := true }) only [fipsKeyExpansion, hl, h, Nat.reduceDiv, Nat.reduceAdd, ↓reduceIte]
    exact ⟨hr, hq⟩
  · apply WP.spec_mono (vpaes_set_decrypt_key_192_generated key token (key192 (key.val.map (·.bv))) h
      (by rw [vpaes192Quad_key192, loadBytes_eq_rev, map_bv_take])
      (by exact key192_tail key h))
    rintro r ⟨hr, hq⟩
    simp (config := { decide := true }) only [fipsKeyExpansion, hl, h, Nat.reduceDiv, Nat.reduceAdd, ↓reduceIte]
    exact ⟨hr, hq⟩
  · apply WP.spec_mono (vpaes_set_decrypt_key_256_generated key token (beBlock ((key.val.map (·.bv)).take 16))
      (beBlock ((key.val.map (·.bv)).drop 16)) h
      (by rw [loadBytes_eq_rev, map_bv_take])
      (by rw [loadBytes_eq_rev, map_bv_take, List.map_drop, List.take_of_length_le (by simp [hl, h])]))
    rintro r ⟨hr, hq⟩
    simp (config := { decide := true }) only [fipsKeyExpansion, hl, h, Nat.reduceDiv, Nat.reduceAdd, ↓reduceIte]
    exact ⟨hr, hq⟩

/-- The three `VPAES_SET_DECRYPT_KEY_*_SUBROUTINE_CORRECT` theorems followed
by `VPAES_DECRYPT_KEY_TO_BSAES_FIPS197_SUBROUTINE_CORRECT`. The expansion
returns zero and both schedules contain the same equivalent inverse keys. -/
@[step]
theorem neon_dec_key_new_spec (key : Slice U8) (t : low.arm.cpu.HaveNeon)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    NeonDecKey.new key t ⦃ k =>
      let n := key.length / 4 + 5
      let ks := aesFipsDecKeys n (fipsKeyExpansion (bvs key.val))
      vpaesDecKeys k = (n, vpaesDecSchedule n ks) ∧ bsaesDecKeys k = (n + 1, bsaesSchedule n ks) ⦄ := by
  have hn : key.length / 4 + 5 = 9 ∨ key.length / 4 + 5 = 11 ∨ key.length / 4 + 5 = 13 := by omega
  unfold low.arm.vpaes_armv7.NeonDecKey.new
  apply WP.spec_bind (vpaes_dec_schedule_spec key t hk)
  rintro v ⟨hr, hq⟩
  apply WP.spec_bind (vpaes_decrypt_key_to_bsaes_generated v t _ _ hn hr hq)
  rintro b ⟨hbr, hbq⟩
  rw [WP.spec_ok]
  obtain ⟨hv, hvl⟩ := schedule_stored v _ 2 _ (by omega) (by simp [vpaesDecSchedule, listOfSeq]) hr hq
  obtain ⟨hb, hbl⟩ := schedule_stored b _ 1 _ (by omega) (by rw [length_bsaesSchedule]) hbr (fun j hj => hbq j (by omega))
  refine ⟨?_, ?_⟩
  · rw [vpaesDecKeys]; dsimp only; rw [hvl, hv]
  · rw [bsaesDecKeys]; dsimp only; rw [hbl, hb]

/-- `VPAES_DECRYPT_FIPS197_SUBROUTINE_CORRECT` with equal input and output pointers. -/
@[step]
theorem neon_decrypt_block_spec (k : NeonDecKey) (b : Std.Array U8 16#usize) (n : Nat) (ks : List Quad32)
    (hn : n = 9 ∨ n = 11 ∨ n = 13) (hl : ks.length = n + 2)
    (hk : vpaesDecKeys k = (n, vpaesDecSchedule n ks)) :
    k.decrypt_block b ⦃ r => loadBytes r.val = aesv8Decrypt (ks.map reverseBytesQuad32) (loadBytes b.val) ⦄ :=
  neon_decrypt_block_spec_generated k b n ks hn hl (keys_premises _ _ 2 _ hk).1 (keys_premises _ _ 2 _ hk).2

/-- `BSAES_CBC_ENCRYPT_SUBROUTINE_CORRECT` decrypts in place. Only full
batches and tails of six or seven blocks reach this call. -/
@[step]
theorem neon_cbc_decrypt_bsaes_spec (k : NeonDecKey) (iv : Std.Array U8 16#usize)
    (blocks : Slice (Std.Array U8 16#usize)) (n : Nat) (ks : List Quad32)
    (hn : n = 9 ∨ n = 11 ∨ n = 13) (hl : ks.length = n + 2)
    (hk : bsaesDecKeys k = (n + 1, bsaesSchedule n ks))
    (hmin : 8 ≤ blocks.length)
    (ht : blocks.length % 8 = 0 ∨ blocks.length % 8 = 6 ∨ blocks.length % 8 = 7)
    (hlen : 16 * blocks.length < 2 ^ 32) :
    k.cbc_decrypt_bsaes iv blocks ⦃ r => r.2.length = blocks.length ∧
      loadBytes r.1.val = loadBytes blocks.val[blocks.length - 1]!.val ∧
      ∀ i < blocks.length, loadBytes r.2.val[i]!.val =
        aesv8Decrypt (ks.map reverseBytesQuad32) (loadBytes blocks.val[i]!.val) ^^^
          cbcPrev (loadBytes iv.val) blocks.val i ⦄ := by
  obtain ⟨hr, hq⟩ := keys_premises _ _ 1 _ hk
  apply WP.spec_mono (neon_cbc_decrypt_bsaes_spec_generated k iv blocks n ks hlen hn hl hmin ht hr
    (fun j hj => hq j (by omega)))
  rintro r ⟨h, hp, hc⟩
  exact ⟨h, hc, hp⟩

/-- Both stored representations encode the equivalent inverse schedule for `kw`. -/
def NeonDecKeyed (alg : Algorithm) (kw : List (BitVec 32)) (k : NeonDecKey) : Prop :=
  let n := nr alg - 1
  ∃ ks : List Quad32, ks.length = n + 2 ∧ (ks.map reverseBytesQuad32).reverse =
    eqInvRoundKeys alg (keyToRoundKeys alg kw) ∧
    vpaesDecKeys k = (n, vpaesDecSchedule n ks) ∧ bsaesDecKeys k = (n + 1, bsaesSchedule n ks)

/-- The two assembly schedules stored by the constructor decrypt under
the original key. -/
theorem neon_dec_key_new_vale (alg : Algorithm) (key : Slice U8)
    (hk : KeyLen alg key.length) (t : low.arm.cpu.HaveNeon) :
    NeonDecKey.new key t ⦃ k => NeonDecKeyed alg (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  have hl : key.length = 4 * nk alg := by rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [nk, h]
  have hk' : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := by
    rcases hk with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hn : key.length / 4 + 5 = nr alg - 1 := by
    rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [nr, h]
  apply WP.spec_mono (neon_dec_key_new_spec key t hk')
  rintro k ⟨hv, hb⟩
  rw [hn] at hv hb
  let ks := aesFipsDecKeys (nr alg - 1) (fipsKeyExpansion (bvs key.val))
  refine ⟨ks, by simp [ks, aesFipsDecKeys, listOfSeq], ?_, hv, hb⟩
  unfold ks
  rw [aesFipsDecKeys_eq, fipsKeyExpansion_eq alg _ (by simpa [bvs, Slice.length] using hl)]

private theorem neon_dec_cipher_eq (alg : Algorithm) (kw : List (BitVec 32)) (ks : List Quad32)
    (hl : ks.length = nr alg - 1 + 2)
    (hk : (ks.map reverseBytesQuad32).reverse = eqInvRoundKeys alg (keyToRoundKeys alg kw)) :
    aesv8Decrypt (ks.map reverseBytesQuad32) = aesDecrypt alg kw := by
  funext x
  have hn := nr_sub_one_add_one alg
  rw [aesv8Decrypt_eq alg _ (by rw [List.length_map]; omega), hk, aesDecrypt]

/-- Single-block in-place decryption agrees with Vale's inverse cipher. -/
theorem neon_decrypt_block_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : NeonDecKey)
    (hk : NeonDecKeyed alg kw k) (b : Std.Array U8 16#usize) :
    k.decrypt_block b ⦃ r => loadBytes r.val = aesDecrypt alg kw (loadBytes b.val) ⦄ := by
  obtain ⟨ks, hl, hs, hv, -⟩ := hk
  rw [← neon_dec_cipher_eq alg kw ks hl hs]
  exact neon_decrypt_block_spec k b _ ks (nr_sub_one alg) hl hv

/-- The bitsliced prefix produces CBC plaintext and the next chaining value. -/
theorem neon_cbc_decrypt_bsaes_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : NeonDecKey)
    (hk : NeonDecKeyed alg kw k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (hmin : 8 ≤ blocks.length)
    (ht : blocks.length % 8 = 0 ∨ blocks.length % 8 = 6 ∨ blocks.length % 8 = 7)
    (hlen : 16 * blocks.length < 2 ^ 32) :
    k.cbc_decrypt_bsaes iv blocks ⦃ r => r.2.length = blocks.length ∧
      loadBytes r.1.val = loadBytes blocks.val[blocks.length - 1]!.val ∧
      ∀ i < blocks.length, loadBytes r.2.val[i]!.val =
        aesDecrypt alg kw (loadBytes blocks.val[i]!.val) ^^^ cbcPrev (loadBytes iv.val) blocks.val i ⦄ := by
  obtain ⟨ks, hl, hs, -, hb⟩ := hk
  rw [← neon_dec_cipher_eq alg kw ks hl hs]
  exact neon_cbc_decrypt_bsaes_spec k iv blocks _ ks (nr_sub_one alg) hl hb hmin ht hlen

end rind.armv7
