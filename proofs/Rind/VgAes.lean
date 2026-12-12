module
public import Rind.AesModesBytes
public import VerifiedGarbage.Spec.Cbc
public import RindIsa.Spec.Cbc
import Rind.AesSbox
import Rind.GcmSpec
import Rind.VgAesInverse
@[expose] public section

/-!
# VG and Vale's AES

Both specifications implement FIPS 197. This relates their byte lists and
128-bit words through the key expansion and the forward cipher.
-/

namespace rind.vale.vg

open rind.modes

set_option maxRecDepth 10000 in
private theorem sboxes_agree :
    (List.range 256).all (fun n => VG.Spec.Aes.sbox (BitVec.ofNat 8 n) == sboxTree (BitVec.ofNat 8 n)) = true := by
  decide +kernel

private theorem sbox_eq (b : BitVec 8) : VG.Spec.Aes.sbox b = sbox b := by
  have he := List.all_eq_true.mp sboxes_agree b.toNat (List.mem_range.mpr b.isLt)
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, beq_iff_eq, sbox_eq_tree] using he

private def state (x : Quad32) : VG.Spec.Aes.State := Vector.ofFn fun i => byte x i

private theorem state_get (x : Quad32) {i : Nat} (hi : i < 16) : (state x).getD i 0 = byte x i := by
  simp [state, Vector.getD, hi]

private theorem state_at (x : Quad32) {i : Nat} (hi : i < 16) : (state x)[i] = byte x i := by
  simp [state]

private theorem state_toList (x : Quad32) : (state x).toList = leQuad32ToBytes x := by
  apply List.ext_getElem (by simp [leQuad32ToBytes])
  intro i _ hi
  have hi' : i < 16 := by simpa [leQuad32ToBytes] using hi
  rw [← getElem!_pos (leQuad32ToBytes x) i hi, leQuad32ToBytes_getElem! _ hi']
  simp [state]

private theorem state_addRoundKey (x k : Quad32) :
    VG.Spec.Aes.addRoundKey (state x) (leQuad32ToBytes k) = state (x ^^^ k) := by
  apply Vector.ext
  intro i hi
  simp only [VG.Spec.Aes.addRoundKey, Vector.getElem_ofFn, state_at, state_get _ hi, byte_xor,
    ← leQuad32ToBytes_getElem! k hi]
  have hk : i < (leQuad32ToBytes k).length := by simpa [leQuad32ToBytes] using hi
  simp [List.getD, hk]

private theorem state_subBytes (x : Quad32) : VG.Spec.Aes.subBytes (state x) = state (subBytes x) := by
  apply Vector.ext
  intro i hi
  simp only [VG.Spec.Aes.subBytes, Vector.getElem_map, state, Vector.getElem_ofFn, sbox_eq,
    byte_subBytes _ hi]

private theorem state_shiftRows (x : Quad32) : VG.Spec.Aes.shiftRows (state x) = state (shiftRows x) := by
  apply Vector.ext
  intro i hi
  simp (disch := omega) only [VG.Spec.Aes.shiftRows, Vector.getElem_ofFn, state_get, state_at, byte_shiftRows]

private theorem state_mixColumns (x : Quad32) : VG.Spec.Aes.mixColumns (state x) = state (mixColumns x) := by
  have two (b : BitVec 8) : VG.Spec.Aes.mul 2 b = xtime b := by
    change 0#8 ^^^ xtime b = xtime b
    exact BitVec.zero_xor
  have three (b : BitVec 8) : VG.Spec.Aes.mul 3 b = xtime b ^^^ b := by
    change (0#8 ^^^ b) ^^^ xtime b = _
    rw [BitVec.zero_xor, BitVec.xor_comm]
  apply Vector.ext
  intro i hi
  simp (disch := omega) only [VG.Spec.Aes.mixColumns, Vector.getElem_ofFn, state_at, mixColumns_eq,
    state_get, fips197MixColumns, byte_ofBytes _ hi, two, three, Nat.mul_comm 4 (i / 4),
    Nat.add_comm (i / 4 * 4), Nat.add_zero, BitVec.xor_assoc]

private theorem roundKey_eq (ks : List Quad32) (j : Nat) (hj : j < ks.length) :
    VG.Spec.Aes.roundKey (leSeqQuad32ToBytes ks) j = leQuad32ToBytes ks[j]! := by
  have hlen := length_leSeqQuad32ToBytes ks
  apply List.ext_getElem
  · simp [VG.Spec.Aes.roundKey, hlen, leQuad32ToBytes]
    omega
  · intro i hi hi'
    have hn : i < 16 := by simpa [leQuad32ToBytes] using hi'
    have hij : 16 * j + i < (leSeqQuad32ToBytes ks).length := by rw [hlen]; omega
    simp only [VG.Spec.Aes.roundKey, List.getElem_take, List.getElem_drop]
    rw [← getElem!_pos (leSeqQuad32ToBytes ks) _ hij, getElem!_leSeq _ (by omega),
      ← getElem!_pos (leQuad32ToBytes ks[j]!) i hi', leQuad32ToBytes_getElem! _ hn,
      show (16 * j + i) / 16 = j by omega, show (16 * j + i) % 16 = i by omega]

/-- VG's AES cipher with an expanded key is Vale's cipher on the same round keys. -/
theorem aesWith_eq (alg : Algorithm) (ks : List Quad32) (x : Quad32) (hk : ks.length = nr alg + 1) :
    VG.Spec.Cbc.aesWith (nr alg) (leSeqQuad32ToBytes ks) (leQuad32ToBytes x) =
      leQuad32ToBytes (evalCipher alg x ks) := by
  let init := x ^^^ ks[0]!
  have rounds (n : Nat) (hn : n ≤ nr alg - 1) :
      (List.range n).foldl (fun s j => VG.Spec.Aes.addRoundKey
        (VG.Spec.Aes.mixColumns (VG.Spec.Aes.shiftRows (VG.Spec.Aes.subBytes s)))
        (VG.Spec.Aes.roundKey (leSeqQuad32ToBytes ks) (j + 1))) (state init) =
        state (evalRounds init ks n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
        state_subBytes, state_shiftRows, state_mixColumns, roundKey_eq _ _ (by omega), state_addRoundKey]
      rfl
  have hin : (Vector.ofFn fun i : Fin 16 => (leQuad32ToBytes x).getD i 0) = state x := by
    apply Vector.ext
    intro i hi
    have hl : i < (leQuad32ToBytes x).length := by simpa [leQuad32ToBytes] using hi
    simp only [Vector.getElem_ofFn, state]
    rw [← leQuad32ToBytes_getElem! _ hi]
    simp [List.getD, hl]
  rw [VG.Spec.Cbc.aesWith, hin, VG.Spec.Aes.cipher, roundKey_eq _ _ (by omega), state_addRoundKey,
    rounds (nr alg - 1) (by omega), state_subBytes, state_shiftRows, roundKey_eq _ _ (by omega), state_addRoundKey]
  exact state_toList _

/-! ## FIPS 197 key expansion -/

private def wordBytes (w : BitVec 32) : List (BitVec 8) :=
  [wbyte w 0, wbyte w 1, wbyte w 2, wbyte w 3]

private theorem wordBytes_xor (a b : BitVec 32) :
    wordBytes (a ^^^ b) = VG.Spec.Aes.xorWord (wordBytes a) (wordBytes b) := by
  simp only [wordBytes, VG.Spec.Aes.xorWord, List.zipWith_cons_cons, List.zipWith_nil_left, wbyte_xor]

private theorem wordBytes_sub (w : BitVec 32) : wordBytes (subWord w) = VG.Spec.Aes.subWord (wordBytes w) := by
  simp (disch := decide) only [wordBytes, VG.Spec.Aes.subWord, List.map_cons, List.map_nil, sbox_eq, wbyte_subWord]

private theorem wordBytes_rot (w : BitVec 32) : wordBytes (rotWord w) = VG.Spec.Aes.rotWord (wordBytes w) := by
  simp (disch := decide) only [wordBytes, VG.Spec.Aes.rotWord, wbyte_rotWord]
  rfl

private theorem wordBytes_rcon (j : Nat) (hj : 0 < j) (hmax : j ≤ 10) :
    wordBytes (aesRcon (j - 1)) = VG.Spec.Aes.rcon j := by
  interval_cases j <;> decide +kernel

private theorem wordBytes_initial (raw : List (BitVec 8)) {j : Nat} (hj : j < raw.length / 4) :
    wordBytes (seqNat8ToSeqNat32LE raw)[j]! = (raw.drop (4 * j)).take 4 := by
  rw [seqNat8ToSeqNat32LE, getElem!_range_map _ hj]
  apply List.ext_getElem
  · simp [wordBytes]; omega
  · intro i hi hi'
    have h : i < 4 := by simpa [wordBytes] using hi
    rw [← getElem!_pos ((raw.drop (4 * j)).take 4) i hi']
    interval_cases i <;> exact byte_word _ (by decide)

private theorem expandWords_eq (alg : Algorithm) (raw : List (BitVec 8))
    (hlen : raw.length = 4 * nk alg) (n : Nat) (hn : n ≤ 4 * (nr alg + 1)) :
    VG.Spec.Aes.expandWords raw (nk alg) n = (expandKey alg (seqNat8ToSeqNat32LE raw) n).map wordBytes := by
  have hnz : 0 < nk alg := by cases alg <;> decide
  have hnk : raw.length / 4 = nk alg := by omega
  induction n with
  | zero => rfl
  | succ n ih =>
    let words := expandKey alg (seqNat8ToSeqNat32LE raw) n
    have hw : words.length = n := expandKey_length _ _ _
    have elem (j : Nat) (hj : j < n) : (words.map wordBytes).getD j [] = wordBytes words[j]! := by
      have hj' : j < words.length := by omega
      simp [List.getD, hj']
    rw [VG.Spec.Aes.expandWords, ih (by omega), expandKey]
    by_cases h : n < nk alg
    · rw [ite_eq_left h, ite_eq_left h, List.map_append, List.map_singleton,
        wordBytes_initial raw (j := n) (by omega)]
    · have hprev : n - 1 < n := by omega
      have hback : n - nk alg < n := by omega
      simp only [h, ite_false, List.map_append, List.map_singleton]
      dsimp only [words] at elem
      rw [elem _ hprev, elem _ hback]
      congr 2
      by_cases hm : n % nk alg = 0
      · have hr0 : 0 < n / nk alg := Nat.div_pos (by omega) hnz
        have hrmax : n / nk alg ≤ 10 := by cases alg <;> simp [nr, nk] at * <;> omega
        simp only [hm, ite_true, wordBytes_xor, wordBytes_sub, wordBytes_rot, wordBytes_rcon _ hr0 hrmax]
      · simp only [ite_eq_right hm, wordBytes_xor]
        by_cases hs : nk alg > 6 ∧ n % nk alg = 4
        · simp only [ite_eq_left hs, wordBytes_sub]
        · simp only [ite_eq_right hs]

private theorem mkfour_bytes (a b c d : BitVec 32) :
    leQuad32ToBytes (mkfour a b c d) = wordBytes a ++ wordBytes b ++ wordBytes c ++ wordBytes d := by
  apply List.ext_getElem (by simp [leQuad32ToBytes, wordBytes])
  intro i hi _
  have h : i < 16 := by simpa [leQuad32ToBytes] using hi
  rw [← getElem!_pos (leQuad32ToBytes (mkfour a b c d)) i hi, leQuad32ToBytes_getElem! _ h, byte_mkfour _ _ _ _ h]
  interval_cases i <;> rfl

private theorem schedule_bytes (words : List (BitVec 32)) (n : Nat) (h : 4 * n ≤ words.length) :
    leSeqQuad32ToBytes (keyScheduleToRoundKeys n words) = ((words.take (4 * n)).map wordBytes).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have htake : words.take (4 * (n + 1)) = words.take (4 * n) ++
        [words[4 * n]!, words[4 * n + 1]!, words[4 * n + 2]!, words[4 * n + 3]!] := by
      simp only [getElem!_pos words (4 * n) (by omega), getElem!_pos words (4 * n + 1) (by omega),
        getElem!_pos words (4 * n + 2) (by omega), getElem!_pos words (4 * n + 3) (by omega)]
      rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
      rw [← List.take_append_getElem (l := words) (i := 4 * n + 1 + 1 + 1) (by omega),
        ← List.take_append_getElem (l := words) (i := 4 * n + 1 + 1) (by omega),
        ← List.take_append_getElem (l := words) (i := 4 * n + 1) (by omega),
        ← List.take_append_getElem (l := words) (i := 4 * n) (by omega)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [keyScheduleToRoundKeys, leSeqQuad32ToBytes, List.flatMap_append, ← leSeqQuad32ToBytes,
      ih (by omega), htake, List.map_append, List.flatten_append]
    simp [mkfour_bytes, List.append_assoc]

/-- VG and Vale expand each supported AES key to the same schedule bytes. -/
theorem expandKey_eq (alg : Algorithm) (raw : List (BitVec 8)) (hlen : raw.length = 4 * nk alg) :
    VG.Spec.Aes.expandKey raw = leSeqQuad32ToBytes (keyToRoundKeys alg (seqNat8ToSeqNat32LE raw)) := by
  have hnk : raw.length / 4 = nk alg := by omega
  have hr : VG.Spec.Aes.rounds (nk alg) = nr alg := by cases alg <;> rfl
  rw [VG.Spec.Aes.expandKey, hnk, hr, expandWords_eq alg raw hlen _ (by rfl), keyToRoundKeys, nb,
    schedule_bytes _ _ (by rw [expandKey_length]), List.take_of_length_le (by rw [expandKey_length])]

/-- The byte ciphers agree for a supported key and a whole block. -/
theorem aes_eq (alg : Algorithm) (raw x : List (BitVec 8)) (hlen : raw.length = 4 * nk alg)
    (hx : x.length = 16) : VG.Spec.Cbc.aes raw x = aesBlock alg raw x := by
  have hr : VG.Spec.Aes.rounds (raw.length / 4) = nr alg := by rw [hlen]; cases alg <;> rfl
  conv_lhs => rw [VG.Spec.Cbc.aes, hr, expandKey_eq alg raw hlen,
    ← rind.modes.leQuad32ToBytes_leBytesToQuad32 x hx,
    aesWith_eq _ _ _ (by simp [keyToRoundKeys_eq])]
  rfl

private theorem state_of_bytes (x : Quad32) :
    (Vector.ofFn fun i : Fin 16 => (leQuad32ToBytes x).getD i 0) = state x := by
  apply Vector.ext
  intro i hi
  have hl : i < (leQuad32ToBytes x).length := by simpa [leQuad32ToBytes] using hi
  simp only [Vector.getElem_ofFn, state]
  rw [← leQuad32ToBytes_getElem! _ hi]
  simp [List.getD, hl]

private def inverseProductsAgree (b : BitVec 8) : Bool :=
  [0x0e, 0x0b, 0x0d, 0x09].all fun c => VG.Spec.Aes.mul c b == gfMul b c

set_option maxRecDepth 10000 in
private theorem inverseProductsAgree_all :
    (List.range 256).all (fun n => inverseProductsAgree (BitVec.ofNat 8 n)) = true := by
  decide +kernel

private theorem inverseProduct_eq (b c : BitVec 8) (hc : c ∈ ([0x0e, 0x0b, 0x0d, 0x09] : List (BitVec 8))) :
    VG.Spec.Aes.mul c b = gfMul b c := by
  have h := List.all_eq_true.mp inverseProductsAgree_all b.toNat (List.mem_range.mpr b.isLt)
  have hb : inverseProductsAgree b = true := by simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h
  exact beq_iff_eq.mp (List.all_eq_true.mp hb c hc)

private theorem state_invMixColumns (x : Quad32) :
    VG.Spec.Aes.invMixColumns (state x) = state (invMixColumns x) := by
  apply Vector.ext
  intro i hi
  simp (disch := first | decide | omega) only [VG.Spec.Aes.invMixColumns, Vector.getElem_ofFn,
    state_at, state_get, invMixColumns, fips197InvMixColumns, byte_ofBytes _ hi, inverseProduct_eq,
    Nat.mul_comm 4 (i / 4), Nat.add_comm (i / 4 * 4), Nat.add_zero]

/-- VG's transformed schedule has the bytes of Vale's inverse round keys,
in the order rind's hardware decryption key stores them. -/
theorem invExpandKey_eq (alg : Algorithm) (raw : List (BitVec 8)) (hlen : raw.length = 4 * nk alg) :
    Rind.Spec.Cbc.invExpandKey (VG.Spec.Aes.rounds (raw.length / 4)) (VG.Spec.Aes.expandKey raw) =
      leSeqQuad32ToBytes (eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE raw))).reverse := by
  let ks := keyToRoundKeys alg (seqNat8ToSeqNat32LE raw)
  have hk : ks.length = nr alg + 1 := by simp [ks, keyToRoundKeys_eq]
  have hr : VG.Spec.Aes.rounds (raw.length / 4) = nr alg := by rw [hlen]; cases alg <;> rfl
  rw [hr, expandKey_eq alg raw hlen]
  change Rind.Spec.Cbc.invExpandKey (nr alg) (leSeqQuad32ToBytes ks) = _
  simp only [Rind.Spec.Cbc.invExpandKey, leSeqQuad32ToBytes, eqInvRoundKeys, List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro j hj _
  have hj' : j < nr alg + 1 := by simpa using hj
  simp only [List.getElem_map, List.getElem_reverse, List.length_map, List.length_range, List.getElem_range,
    show nr alg + 1 - 1 - j = nr alg - j by omega]
  have hkey := roundKey_eq ks (nr alg - j) (by omega)
  simp only [leSeqQuad32ToBytes, List.flatMap_def] at hkey
  rw [hkey]
  have he : (j = 0 ∨ j = nr alg) ↔ (nr alg - j = 0 ∨ nr alg - j = nr alg) := by omega
  by_cases h : j = 0 ∨ j = nr alg
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt he.mpr h), state_of_bytes, state_invMixColumns, state_toList]

private def invSboxesAgree (lo : Nat) : Bool :=
  (List.range' lo 16).all fun n =>
    VG.Spec.Aes.invSbox (BitVec.ofNat 8 n) == fips197InvSbox (BitVec.ofNat 8 n)

-- Each closed comparison checks only sixteen inputs to bound the kernel's reduction memory.
section
set_option maxRecDepth 10000
private theorem invSboxesAgree_0 : invSboxesAgree 0 = true := by decide +kernel
private theorem invSboxesAgree_1 : invSboxesAgree 16 = true := by decide +kernel
private theorem invSboxesAgree_2 : invSboxesAgree 32 = true := by decide +kernel
private theorem invSboxesAgree_3 : invSboxesAgree 48 = true := by decide +kernel
private theorem invSboxesAgree_4 : invSboxesAgree 64 = true := by decide +kernel
private theorem invSboxesAgree_5 : invSboxesAgree 80 = true := by decide +kernel
private theorem invSboxesAgree_6 : invSboxesAgree 96 = true := by decide +kernel
private theorem invSboxesAgree_7 : invSboxesAgree 112 = true := by decide +kernel
private theorem invSboxesAgree_8 : invSboxesAgree 128 = true := by decide +kernel
private theorem invSboxesAgree_9 : invSboxesAgree 144 = true := by decide +kernel
private theorem invSboxesAgree_10 : invSboxesAgree 160 = true := by decide +kernel
private theorem invSboxesAgree_11 : invSboxesAgree 176 = true := by decide +kernel
private theorem invSboxesAgree_12 : invSboxesAgree 192 = true := by decide +kernel
private theorem invSboxesAgree_13 : invSboxesAgree 208 = true := by decide +kernel
private theorem invSboxesAgree_14 : invSboxesAgree 224 = true := by decide +kernel
private theorem invSboxesAgree_15 : invSboxesAgree 240 = true := by decide +kernel
end

private theorem invSboxesAgree_all : ∀ i < 16, invSboxesAgree (16 * i) = true
  | 0, _ => invSboxesAgree_0 | 1, _ => invSboxesAgree_1
  | 2, _ => invSboxesAgree_2 | 3, _ => invSboxesAgree_3
  | 4, _ => invSboxesAgree_4 | 5, _ => invSboxesAgree_5
  | 6, _ => invSboxesAgree_6 | 7, _ => invSboxesAgree_7
  | 8, _ => invSboxesAgree_8 | 9, _ => invSboxesAgree_9
  | 10, _ => invSboxesAgree_10 | 11, _ => invSboxesAgree_11
  | 12, _ => invSboxesAgree_12 | 13, _ => invSboxesAgree_13
  | 14, _ => invSboxesAgree_14 | 15, _ => invSboxesAgree_15
  | _ + 16, h => absurd h (by omega)

private theorem invSbox_eq_vg (b : BitVec 8) : VG.Spec.Aes.invSbox b = invSbox b := by
  have hb := b.isLt
  have h := List.all_eq_true.mp (invSboxesAgree_all (b.toNat / 16) (by omega)) b.toNat
    (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, beq_iff_eq, invSbox_eq] using h

private theorem state_invSubBytes (x : Quad32) : VG.Spec.Aes.invSubBytes (state x) = state (invSubBytes x) := by
  apply Vector.ext
  intro i hi
  simp only [VG.Spec.Aes.invSubBytes, Vector.getElem_map, state_at, invSbox_eq_vg, byte_invSubBytes _ hi]

private theorem state_invShiftRows (x : Quad32) : VG.Spec.Aes.invShiftRows (state x) = state (invShiftRows x) := by
  apply Vector.ext
  intro i hi
  simp (disch := omega) only [VG.Spec.Aes.invShiftRows, Vector.getElem_ofFn, state_at, state_get, byte_invShiftRows]

private theorem state_eqInvCipher (alg : Algorithm) (dw : List Quad32) (x : Quad32)
    (hkeys : dw.length = nr alg + 1) :
    Rind.Spec.Cbc.eqInvCipher (nr alg) (leSeqQuad32ToBytes dw.reverse) (state x) =
      state (eqInvCipher alg x dw) := by
  let rev := dw.reverse
  have hl : rev.length = nr alg + 1 := by simp [rev, hkeys]
  have hkeysAt (j : Nat) (hj : j < nr alg + 1) : rev[j]! = dw[nr alg - j]! := by
    rw [getElem!_pos rev _ (by omega), getElem!_pos dw _ (by omega)]
    simp [rev, List.getElem_reverse, hkeys]
  let init := x ^^^ dw[nr alg]!
  have hr (n : Nat) (hn : n ≤ nr alg - 1) :
      (List.range n).foldl (fun s j => Rind.Spec.Cbc.eqInvRound s
        (VG.Spec.Aes.roundKey (leSeqQuad32ToBytes rev) (j + 1))) (state init) =
        state (((rev.drop 1).take n).foldl eqInvRound init) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
        Rind.Spec.Cbc.eqInvRound, state_invShiftRows, state_invSubBytes, invSubBytes_invShiftRows,
        state_invMixColumns, roundKey_eq _ _ (by omega), state_addRoundKey,
        List.take_add_one (i := n), List.foldl_append]
      simp only [List.getElem?_drop, Nat.add_comm 1 n,
        List.getElem?_eq_getElem (show n + 1 < rev.length by omega), Option.toList_some,
        List.foldl_cons, List.foldl_nil, eqInvRound]
      rw [getElem!_pos rev (n + 1) (by omega)]
  have hnr : nr alg = nr alg - 1 + 1 := by cases alg <;> rfl
  rw [Rind.Spec.Cbc.eqInvCipher, roundKey_eq rev _ (by omega), state_addRoundKey, hkeysAt _ (by omega),
    Nat.sub_zero, hr _ (by omega), reverse_slice _ hkeys]
  conv_lhs => rw [show dw.take (nr alg) = dw.take (nr alg - 1 + 1) from congrArg (dw.take ·) hnr]
  rw [← eqInvRounds_foldl _ _ _ (by omega),
    state_invShiftRows, state_invSubBytes, invSubBytes_invShiftRows, roundKey_eq rev _ (by omega),
    state_addRoundKey, hkeysAt _ (by omega), Nat.sub_self]
  rfl

/-- VG's inverse cipher and Vale's equivalent inverse cipher agree on a whole block. -/
theorem aesInv_eq (alg : Algorithm) (raw x : List (BitVec 8)) (hlen : raw.length = 4 * nk alg)
    (hx : x.length = 16) : VG.Spec.Cbc.aesInv raw x = aesBlockDecrypt alg raw x := by
  let dw := eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE raw))
  have hr : VG.Spec.Aes.rounds (raw.length / 4) = nr alg := by rw [hlen]; cases alg <;> rfl
  have hk : raw.length = 16 ∨ raw.length = 24 ∨ raw.length = 32 := by rw [hlen]; cases alg <;> decide
  have he := Rind.Spec.Cbc.eqInvCipher_aesInv raw x hk
  dsimp only at he
  rw [← he, invExpandKey_eq alg raw hlen, hr, ← leQuad32ToBytes_leBytesToQuad32 x hx, state_of_bytes,
    state_eqInvCipher alg dw _ (by simp [dw, eqInvRoundKeys]), state_toList]
  simp only [aesBlockDecrypt, aesDecrypt, leBytesToQuad32_leQuad32ToBytes', dw]

end rind.vale.vg
