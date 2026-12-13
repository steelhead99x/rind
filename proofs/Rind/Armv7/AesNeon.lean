module
public import Rind.Armv7.AesHw
@[expose] public section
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
`common/fips197_192.ml`'s `aes192_key_expansion`. This file transliterates
those specs, as `Rind.S2nGcmAe` does s2n-bignum's, and proves them Vale's:
`aes_fips_cipher` with `nr alg - 1` middle rounds is `eval_cipher`, each
block's bytes reversed (`aesFipsCipher_eq`), and the schedule of a key's
bytes is `key_to_round_keys_LE` of their words (`fipsKeyExpansion_eq`).
Each axiom restates one of the HOL Light theorems, at rind's commit, about
the opaque Rust wrapper around the routine. `NeonKey::ctr32` is translated:
`Rind.Armv7.AesGcm`'s `neon_ctr32_vale` proves that its split, bsaes for the
run `bsaes_blocks` picks and vpaes from the counter `add32` steps past it,
XORs in GCTR's keystream.

The key setup stores the round keys in the forms the ciphers read,
`vpaes_schedule` and `bsaes_schedule` of the FIPS 197 round keys. The first
is a composition of vpaes's byte transforms that only links the key setup's
conclusion to the ciphers' premises, so this file leaves it opaque
(`vpaesSchedule`): no theorem here depends on its value.

Trusted: each restatement, the transliterations, and that each call meets its
theorem's premises, which every call safe Rust makes does: each `AES_KEY` is
244 bytes, 16-byte aligned (`repr(align(16))`), no Rust object wraps the
address space or overlaps the code, `new` passes `8 * key.len()` bits, a
slice on armv7 spans fewer than 2^31 bytes, so `16 * n < 2 ^ 32`,
`ctr32_bsaes` gets at least eight blocks, the return address is an A32 or T32
`bx` target, the AAPCS keeps sp 4-aligned, and the frames below sp the
routines save registers and spill to (96 bytes for key setup, 8 for the
conversion, 56 for a block, 88 for vpaes's CTR, and `144 + 128 n` for
bsaes's) neither wrap the address space nor overlap the code, the call's
buffers, or the stack argument at sp. The vpaes theorems take the code
128-byte aligned, which the source's `.align 7` before `_vpaes_consts`
gives. No axiom restates `vpaes_set_decrypt_key`,
`vpaes_decrypt`, or `bsaes_cbc_encrypt`, which AES-GCM does not call.
For each routine HOL Light also proves that the code, key and buffer
addresses, round count, block count, incoming stack pointer, and caller's
return address determine its trace through return
(`VPAES_SET_ENCRYPT_KEY_SAFE`, `VPAES_ENCRYPT_KEY_TO_BSAES_SAFE`,
`VPAES_ENCRYPT_SAFE`, `VPAES_CTR32_ENCRYPT_BLOCKS_SAFE`,
`BSAES_CTR32_ENCRYPT_BLOCKS_SAFE`).
-/

namespace rind.armv7

open low.arm.vpaes_armv7 (NeonKey)

/-! ## `aes_cipher_spec.ml` -/

/-- `aes_fips_rounds`: `n` FIPS 197 rounds, round `i` with key `i`. -/
def aesFipsRounds : Nat → BitVec 128 → List (BitVec 128) → BitVec 128
  | 0, s, _ => s
  | i + 1, s, ks => fips197Round (aesFipsRounds i s ks) ks[i + 1]!

/-- `aes_fips_cipher`: FIPS 197's cipher with `n` middle rounds. -/
def aesFipsCipher (n : Nat) (x : BitVec 128) (ks : List (BitVec 128)) : BitVec 128 :=
  fips197FinalRound (aesFipsRounds n (x ^^^ ks[0]!) ks) ks[n + 1]!

/-! ## `common/fips197_192.ml` -/

/-- `aes192_key_word`: word `i` of FIPS 197's AES-192 schedule, the first
the key's most significant. -/
def aes192KeyWord (key : BitVec 192) (i : Nat) : BitVec 32 :=
  if i < 6 then key.extractLsb' (32 * (5 - i)) 32
  else if i % 6 = 0 then aesKexpCore gcm.aesRcon[i / 6 - 1]! (aes192KeyWord key (i - 1)) (aes192KeyWord key (i - 6))
  else aes192KeyWord key (i - 6) ^^^ aes192KeyWord key (i - 1)
termination_by i
decreasing_by all_goals omega

/-- `aes192_key_expansion`: the 13 round keys. -/
def aes192KeyExpansion (key : BitVec 192) : List (BitVec 128) :=
  listOfSeq (fun r => wordJoin4 (aes192KeyWord key (4 * r), aes192KeyWord key (4 * r + 1),
    aes192KeyWord key (4 * r + 2), aes192KeyWord key (4 * r + 3))) 13

/-! ## `bsaes_schedule.ml` -/

/-- `bsaes_schedule`: round keys `0` to `n + 1`, each with its 32-bit words
reversed. -/
def bsaesSchedule (n : Nat) (ks : List (BitVec 128)) : List (BitVec 128) :=
  listOfSeq (fun j => wordReversefields 32 ks[j]!) (n + 2)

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

/-- HOL Light's `vpaes_schedule n ks`, the `n + 2` round keys `ks` in the
form vpaes reads them, left opaque, as the module doc says. -/
opaque vpaesSchedule : Nat → List (BitVec 128) → List (BitVec 128)

/-- A key's vpaes `AES_KEY` as the routines read it: its round count `n`, the
32-bit word at byte 240, and its first `n + 2` round keys, each the
little-endian value of 16 bytes (`bytes128`), 16 bytes apart. -/
opaque vpaesKeys : NeonKey → Nat × List (BitVec 128)

/-- A key's bsaes `AES_KEY` as the routines read it: its round count `n + 1`,
the 32-bit word at byte 240, and the `n + 2` round keys from byte 0, each
`bytes128` 16 bytes apart; `n` here is the count of middle rounds. -/
opaque bsaesKeys : NeonKey → Nat × List (BitVec 128)

/-- `VPAES_SET_ENCRYPT_KEY_128_SUBROUTINE_CORRECT`, `_192_`, and `_256_`,
then `VPAES_ENCRYPT_KEY_TO_BSAES_FIPS197_SUBROUTINE_CORRECT`: for a key of
`nk` = 4, 6, or 8 words, the first routine stores `nk + 5` middle rounds and
`vpaes_schedule` of FIPS 197's schedule of the key, read big-endian as each
theorem takes it, and returns 0, so `new`'s assertion holds, and the second
stores `bsaes_schedule` of the same round keys, beside its round count plus
one. -/
@[step]
axiom neon_key_new_spec (key : Slice U8) (token : low.arm.cpu.HaveNeon)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    NeonKey.new key token ⦃ k =>
      vpaesKeys k = (key.length / 4 + 5, vpaesSchedule (key.length / 4 + 5) (fipsKeyExpansion (key.val.map (·.bv)))) ∧
      bsaesKeys k = (key.length / 4 + 5 + 1, bsaesSchedule (key.length / 4 + 5) (fipsKeyExpansion (key.val.map (·.bv)))) ⦄

/-- `VPAES_ENCRYPT_FIPS197_SUBROUTINE_CORRECT`: with 9, 11, or 13 middle
rounds and the vpaes schedule of `ks`, the routine writes FIPS 197's cipher
of the block under `ks`, each block's bytes reversed. -/
@[step]
axiom neon_encrypt_block_spec (k : NeonKey) (b : Std.Array U8 16#usize) (n : Nat) (ks : List (BitVec 128))
    (hn : n = 9 ∨ n = 11 ∨ n = 13) (hk : vpaesKeys k = (n, vpaesSchedule n ks)) :
    NeonKey.encrypt_block k b ⦃ r =>
      loadBytes r.val = reverseBytesQuad32 (aesFipsCipher n (reverseBytesQuad32 (loadBytes b.val)) ks) ⦄

/-- `BSAES_CTR32_SUBROUTINE_CORRECT`, in place as `ctr32_bsaes` calls it on
eight blocks or more: block `i`, read little-endian, becomes itself XORed
with `bsaes_ctr32_stream n ks iv i`, FIPS 197's cipher of
`aes_ctr32_block iv i` under `ks`, bytes reversed on the way in and out, for
`iv` the counter block read little-endian. -/
@[step]
axiom neon_ctr32_bsaes_spec (k : NeonKey) (ivec : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (n : Nat) (ks : List (BitVec 128)) (hn : n = 9 ∨ n = 11 ∨ n = 13) (hk : bsaesKeys k = (n + 1, bsaesSchedule n ks))
    (h8 : 8 ≤ blocks.length) :
    NeonKey.ctr32_bsaes k ivec blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        reverseBytesQuad32 (aesFipsCipher n (reverseBytesQuad32 (aesCtr32Block (loadBytes ivec.val) i)) ks) ⦄

/-- `VPAES_CTR32_FIPS197_SUBROUTINE_CORRECT`, in place as `ctr32_vpaes` calls
it: block `i` becomes itself XORed with FIPS 197's cipher of
`aes_ctr32_block iv i` under `ks`, each in a block's byte order. -/
@[step]
axiom neon_ctr32_vpaes_spec (k : NeonKey) (ivec : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (n : Nat) (ks : List (BitVec 128)) (hn : n = 9 ∨ n = 11 ∨ n = 13) (hk : vpaesKeys k = (n, vpaesSchedule n ks)) :
    NeonKey.ctr32_vpaes k ivec blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        reverseBytesQuad32 (aesFipsCipher n (reverseBytesQuad32 (aesCtr32Block (loadBytes ivec.val) i)) ks) ⦄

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
    (blocks : Slice (Std.Array U8 16#usize)) (h8 : 8 ≤ blocks.length) :
    NeonKey.ctr32_bsaes k ivec blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        loadBytes blocks.val[i]!.val ^^^ aesEncrypt alg kw (reverseBytesQuad32 (inc32 J i)) ⦄ := by
  obtain ⟨ks, hks, -, hb⟩ := hk
  apply WP.spec_mono (neon_ctr32_bsaes_spec k ivec blocks _ ks (nr_sub_one alg) (by rw [hb, nr_sub_one_add_one]) h8)
  rintro r ⟨hl, hr⟩
  refine ⟨hl, fun i hi => ?_⟩
  rw [hr i hi, hiv, aesCtr32Block_rev, reverseBytesQuad32_involutive, aesFipsCipher_eq, hks, aesEncrypt]

/-- `NeonKey::ctr32_vpaes` under a key keyed with `kw` XORs in Vale's AES of
the counter blocks `inc32` counts from `J`. -/
theorem neon_ctr32_vpaes_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : NeonKey) (hk : NeonKeyed alg kw k)
    (J : Quad32) (ivec : Std.Array U8 16#usize) (hiv : loadBytes ivec.val = reverseBytesQuad32 J)
    (blocks : Slice (Std.Array U8 16#usize)) :
    NeonKey.ctr32_vpaes k ivec blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        loadBytes blocks.val[i]!.val ^^^ aesEncrypt alg kw (reverseBytesQuad32 (inc32 J i)) ⦄ := by
  obtain ⟨ks, hks, hv, -⟩ := hk
  apply WP.spec_mono (neon_ctr32_vpaes_spec k ivec blocks _ ks (nr_sub_one alg) hv)
  rintro r ⟨hl, hr⟩
  refine ⟨hl, fun i hi => ?_⟩
  rw [hr i hi, hiv, aesCtr32Block_rev, reverseBytesQuad32_involutive, aesFipsCipher_eq, hks, aesEncrypt]

end rind.armv7
