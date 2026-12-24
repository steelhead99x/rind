module
public import Rind.CryptolAesKw
public import Rind.AesModes
import Rind.AesSbox
import Rind.AesModesBytes
@[expose] public section

/-!
# cryptol-specs' AES-256 is Vale's AES and FIPS 197's inverse cipher

`aesEncrypt_eq` and `aesDecrypt_eq` prove `Rind.CryptolAesKw`'s
transliteration of cryptol-specs' `AES.cry` equal to `Rind.Aes`'s `aesBlock`
and `aesBlockDecrypt` for AES-256. Its S-box, a table, is `Rind.AesSbox`'s, its
products in GF(2^8) are `xtime` and `gfMul`, checked on all 256 bytes, each
`NextWord` is a word of Vale's schedule, and its inverse cipher, whose rounds
add the round key before `InvMixColumns`, is the equivalent inverse cipher by
`eqInvCipher_forward_keys`.
-/

namespace rind.cryptol

open rind.vale

/-! ## `split` and `join` -/

private theorem foldl_append {w : Nat} (xs : List (BitVec w)) (x : BitVec w) :
    (xs ++ [x]).foldl (fun a x => 2 ^ w * a + x.toNat) 0 =
      2 ^ w * xs.foldl (fun a x => 2 ^ w * a + x.toNat) 0 + x.toNat := by simp

/-- Bit `i` of joined words, from the last word's least significant. -/
theorem getLsbD_join {w n : Nat} (xs : List (BitVec w)) {i : Nat} (hn : i < n) (hi : i < w * xs.length) :
    (join n xs).getLsbD i = (xs[xs.length - 1 - i / w]!).getLsbD (i % w) := by
  have hw : 0 < w := by rcases Nat.eq_zero_or_pos w with rfl | h <;> simp_all
  rw [join, BitVec.getLsbD_ofNat, decide_eq_true hn, Bool.true_and]
  clear hn
  induction xs using List.reverseRecOn generalizing i with
  | nil => simp at hi
  | append_singleton xs x ih =>
    rw [foldl_append, Nat.testBit_two_pow_mul_add _ x.isLt]
    split
    · rename_i h
      rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, getElem!_append_last _ _ (by simp)]
      rfl
    · rename_i h
      have hl : i < w * xs.length + w := by simpa [Nat.mul_add] using hi
      have h1 : i / w = (i - w) / w + 1 := by
        rw [← Nat.add_div_right _ hw, Nat.sub_add_cancel (Nat.le_of_not_lt h)]
      have h2 : i % w = (i - w) % w := Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)
      have h3 : (i - w) / w < xs.length := Nat.div_lt_of_lt_mul (by omega)
      rw [ih (by omega), h2, h1]
      generalize (i - w) / w = q at h3
      rw [getElem!_append_left' _ _ (by rw [List.length_append, List.length_singleton]; omega)]
      congr 2; simp; omega

theorem length_split {n : Nat} (parts each : Nat) (x : BitVec n) : (split parts each x).length = parts := by
  simp [split]

theorem split_getElem! {n : Nat} (parts each : Nat) (x : BitVec n) {i : Nat} (h : i < parts) :
    (split parts each x)[i]! = x.extractLsb' (each * (parts - 1 - i)) each := getElem!_range_map _ h

/-- Bytes joined and split again. -/
theorem split_join (bs : List (BitVec 8)) {parts n : Nat} (hp : bs.length = parts) (hn : 8 * parts ≤ n) :
    split parts 8 (join n bs) = bs := by
  subst hp
  apply List.ext_getElem (length_split _ _ _)
  intro i h1 h2
  rw [← getElem!_pos, split_getElem! _ _ _ h2]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, getLsbD_join _ (by omega) (by omega),
    ← getElem!_pos bs i h2]
  congr 2 <;> omega

/-! ## The field and the S-box, on all 256 bytes -/

private theorem all_bytes {P : BitVec 8 → Prop} (h : ∀ i : Fin 256, P (BitVec.ofNat 8 i.val)) (b : BitVec 8) :
    P b := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h ⟨b.toNat, b.isLt⟩

private theorem mult1 : ∀ b, gf28Mult 1 b = b := all_bytes (by decide +kernel)
private theorem mult2 : ∀ b, gf28Mult 2 b = xtime b := all_bytes (by decide +kernel)
private theorem mult3 : ∀ b, gf28Mult 3 b = xtime b ^^^ b := all_bytes (by decide +kernel)
private theorem mult9 : ∀ b, gf28Mult 0x09 b = gfMul b 0x09 := all_bytes (by decide +kernel)
private theorem multb : ∀ b, gf28Mult 0x0b b = gfMul b 0x0b := all_bytes (by decide +kernel)
private theorem multd : ∀ b, gf28Mult 0x0d b = gfMul b 0x0d := all_bytes (by decide +kernel)
private theorem multe : ∀ b, gf28Mult 0x0e b = gfMul b 0x0e := all_bytes (by decide +kernel)

private theorem subByte_eq (b : BitVec 8) : SubByte' b = rind.vale.sbox b := by
  rw [sbox_eq_tree]
  exact all_bytes (P := fun b => SubByte' b = sboxTree b) (by decide +kernel) b

private theorem pow_zero' (n : GF28) : gf28Pow n 0 = 1 := by rw [gf28Pow]; rfl

private theorem pow_odd (n : GF28) (i : BitVec 8) (h : i ≠ 0) (ho : i.getLsbD 0 = true) :
    gf28Pow n i = gf28Mult n (gf28Mult (gf28Pow n (i >>> 1)) (gf28Pow n (i >>> 1))) := by
  rw [gf28Pow]; simp only [h, dite_false, ho, ite_true]

private theorem pow_even (n : GF28) (i : BitVec 8) (h : i ≠ 0) (ho : i.getLsbD 0 = false) :
    gf28Pow n i = gf28Mult (gf28Pow n (i >>> 1)) (gf28Pow n (i >>> 1)) := by
  rw [gf28Pow]; simp only [h, dite_false, ho, Bool.false_eq_true, ite_false]

/-- `gf28Pow x 254`, unrolled from its recursion on `[8]`, which the kernel
would otherwise reduce through well-founded recursion. -/
private def inverseChain (x : GF28) : GF28 :=
  let step (e : GF28) := gf28Mult x (gf28Mult e e)
  let e := step (step (step (step (step (step (step 1))))))
  gf28Mult e e

private theorem inverse_eq (x : GF28) : gf28Inverse x = inverseChain x := by
  rw [gf28Inverse, pow_even x 254 (by decide) (by decide), show (254 : BitVec 8) >>> 1 = 127 by decide,
    pow_odd x 127 (by decide) (by decide), show (127 : BitVec 8) >>> 1 = 63 by decide,
    pow_odd x 63 (by decide) (by decide), show (63 : BitVec 8) >>> 1 = 31 by decide,
    pow_odd x 31 (by decide) (by decide), show (31 : BitVec 8) >>> 1 = 15 by decide,
    pow_odd x 15 (by decide) (by decide), show (15 : BitVec 8) >>> 1 = 7 by decide,
    pow_odd x 7 (by decide) (by decide), show (7 : BitVec 8) >>> 1 = 3 by decide,
    pow_odd x 3 (by decide) (by decide), show (3 : BitVec 8) >>> 1 = 1 by decide,
    pow_odd x 1 (by decide) (by decide), show (1 : BitVec 8) >>> 1 = 0 by decide, pow_zero']
  rfl

private theorem invSubByte_eq (b : BitVec 8) : InvSubByte b = invSbox b := by
  rw [invSbox_eq_invAffine, sbox_eq_tree, InvSubByte, inverse_eq]
  exact all_bytes (P := fun b => inverseChain (xformByte' b) = invAffine (sboxTree (invAffine b)))
    (by decide +kernel) b

/-! ## The state: four rows, where Vale's block is four columns -/

/-- `State`'s rows from a block's bytes. -/
def toState (q : Quad32) : State :=
  [[byte q 0, byte q 4, byte q 8, byte q 12], [byte q 1, byte q 5, byte q 9, byte q 13],
    [byte q 2, byte q 6, byte q 10, byte q 14], [byte q 3, byte q 7, byte q 11, byte q 15]]

private theorem range4 : List.range 4 = [0, 1, 2, 3] := by decide

private theorem msgToState_eq (msg : BitVec 128) :
    msgToState msg = toState (leBytesToQuad32 (split 16 8 msg)) := by
  simp (disch := decide) only [toState, byte_leBytesToQuad32]
  generalize hl : split 16 8 msg = l
  have h16 : l.length = 16 := by rw [← hl]; exact length_split _ _ _
  rw [msgToState, hl]
  match l, h16 with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => simp [transpose, splitSeq, range4]

private theorem split_stateToMsg (q : Quad32) : split 16 8 (stateToMsg (toState q)) = leQuad32ToBytes q := by
  rw [stateToMsg, show (transpose 4 (toState q)).flatten = leQuad32ToBytes q from rfl,
    split_join _ (by simp [leQuad32ToBytes]) (le_refl _)]

private theorem subBytes_eq (q : Quad32) : SubBytes (toState q) = toState (rind.vale.subBytes q) := by
  simp (disch := decide) only [toState, SubBytes, byte_subBytes, List.map_cons, List.map_nil, subByte_eq]

private theorem invSubBytes_eq (q : Quad32) : InvSubBytes (toState q) = toState (rind.vale.invSubBytes q) := by
  simp (disch := decide) only [toState, InvSubBytes, byte_invSubBytes, List.map_cons, List.map_nil, invSubByte_eq]

private theorem shiftRows_eq (q : Quad32) : ShiftRows (toState q) = toState (rind.vale.shiftRows q) := by
  simp (disch := decide) only [toState, byte_shiftRows]; rfl

private theorem invShiftRows_eq (q : Quad32) : InvShiftRows (toState q) = toState (rind.vale.invShiftRows q) := by
  simp (disch := decide) only [toState, byte_invShiftRows]; rfl

private theorem addRoundKey_eq (k s : Quad32) : AddRoundKey (toState k) (toState s) = toState (s ^^^ k) := by
  simp only [toState, AddRoundKey, byte_xor, List.zipWith_cons_cons, List.zipWith_nil_right, BitVec.xor_comm]

private theorem mixColumns_eq' (q : Quad32) : MixColumns (toState q) = toState (rind.vale.mixColumns q) := by
  simp (disch := decide) only [toState, mixColumns_eq, fips197MixColumns, byte_ofBytes]
  simp only [MixColumns, gf28MatrixMult, transpose, range4, gf28VectorMult, gf28DotProduct, gf28Add, List.map_cons,
    List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right, List.foldl_cons, List.foldl_nil, mult1, mult2, mult3]
  simp only [List.cons.injEq, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp <;> ac_rfl

private theorem invMixColumns_eq' (q : Quad32) : InvMixColumns (toState q) = toState (rind.vale.invMixColumns q) := by
  simp (disch := decide) only [toState, invMixColumns_eq, fips197InvMixColumns, byte_ofBytes]
  simp only [InvMixColumns, gf28MatrixMult, transpose, range4, gf28VectorMult, gf28DotProduct, gf28Add,
    List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right, List.foldl_cons, List.foldl_nil,
    mult9, multb, multd, multe]
  simp only [List.cons.injEq, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp <;> ac_rfl

/-! ## The key schedule -/

/-- A schedule word's bytes, the first the least significant of Vale's word. -/
private def bytes4 (w : BitVec 32) : List (BitVec 8) := [wbyte w 0, wbyte w 1, wbyte w 2, wbyte w 3]

private theorem xor_bytes4 (x y : BitVec 32) :
    List.zipWith (· ^^^ ·) (bytes4 x) (bytes4 y) = bytes4 (x ^^^ y) := by simp [bytes4, wbyte_xor]

private theorem subWord_eq (w : BitVec 32) : SubWord (bytes4 w) = bytes4 (rind.vale.subWord w) := by
  simp (disch := decide) only [bytes4, SubWord, List.map_cons, List.map_nil, wbyte_subWord, subByte_eq]

private theorem rotWord_eq (w : BitVec 32) : RotWord (bytes4 w) = bytes4 (rind.vale.rotWord w) := by
  simp (disch := decide) only [bytes4, wbyte_rotWord]; rfl

private theorem rcon_eq {r : Nat} (h : r < 7) : Rcon (BitVec.ofNat 8 (r + 1)) = bytes4 (aesRcon r) := by
  have p1 : gf28Pow 0b10 1 = 2 := by
    rw [pow_odd _ 1 (by decide) (by decide), show (1 : BitVec 8) >>> 1 = 0 by decide, pow_zero']; decide +kernel
  have p2 : gf28Pow 0b10 2 = 4 := by
    rw [pow_even _ 2 (by decide) (by decide), show (2 : BitVec 8) >>> 1 = 1 by decide, p1]; decide +kernel
  have p3 : gf28Pow 0b10 3 = 8 := by
    rw [pow_odd _ 3 (by decide) (by decide), show (3 : BitVec 8) >>> 1 = 1 by decide, p1]; decide +kernel
  have p4 : gf28Pow 0b10 4 = 16 := by
    rw [pow_even _ 4 (by decide) (by decide), show (4 : BitVec 8) >>> 1 = 2 by decide, p2]; decide +kernel
  have p5 : gf28Pow 0b10 5 = 32 := by
    rw [pow_odd _ 5 (by decide) (by decide), show (5 : BitVec 8) >>> 1 = 2 by decide, p2]; decide +kernel
  have p6 : gf28Pow 0b10 6 = 64 := by
    rw [pow_even _ 6 (by decide) (by decide), show (6 : BitVec 8) >>> 1 = 3 by decide, p3]; decide +kernel
  rw [Rcon, show BitVec.ofNat 8 (r + 1) - 1 = BitVec.ofNat 8 r by apply BitVec.eq_of_toNat_eq; simp; omega]
  interval_cases r
  · rw [show gf28Pow 0b10 (BitVec.ofNat 8 0) = 1 from pow_zero' _]; decide +kernel
  · rw [show gf28Pow 0b10 (BitVec.ofNat 8 1) = 2 from p1]; decide +kernel
  · rw [show gf28Pow 0b10 (BitVec.ofNat 8 2) = 4 from p2]; decide +kernel
  · rw [show gf28Pow 0b10 (BitVec.ofNat 8 3) = 8 from p3]; decide +kernel
  · rw [show gf28Pow 0b10 (BitVec.ofNat 8 4) = 16 from p4]; decide +kernel
  · rw [show gf28Pow 0b10 (BitVec.ofNat 8 5) = 32 from p5]; decide +kernel
  · rw [show gf28Pow 0b10 (BitVec.ofNat 8 6) = 64 from p6]; decide +kernel

private theorem nextWord_eq (key : List (BitVec 32)) {j : Nat} (h : j < 52) :
    NextWord (BitVec.ofNat 8 (Nk + j)) (bytes4 (keyWord .AES_256 key (j + 7))) (bytes4 (keyWord .AES_256 key j)) =
      bytes4 (keyWord .AES_256 key (j + 8)) := by
  have hm : ∀ c < 8, (BitVec.ofNat 8 (Nk + j) % BitVec.ofNat 8 Nk = BitVec.ofNat 8 c) = ((j + 8) % 8 = c) := by
    intro c hc
    rw [eq_iff_iff, ← BitVec.toNat_inj]
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nk,
      show 8 % 2 ^ 8 = 8 from rfl]
    omega
  have hd : BitVec.ofNat 8 (Nk + j) / BitVec.ofNat 8 Nk = BitVec.ofNat 8 (j / 8 + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nk,
      show 8 % 2 ^ 8 = 8 from rfl]
    omega
  have hw := keyWord_rec .AES_256 key (i := j + 8) (by show 8 ≤ _; omega)
  rw [show nk .AES_256 = 8 from rfl, show j + 8 - 8 = j by omega, show j + 8 - 1 = j + 7 by omega,
    show (j + 8) / 8 - 1 = j / 8 by omega] at hw
  rw [hw, NextWord]
  have h0 := hm 0 (by omega)
  have h4 := hm 4 (by omega)
  simp only [show (BitVec.ofNat 8 0 : BitVec 8) = 0 from rfl, show (BitVec.ofNat 8 4 : BitVec 8) = 4 from rfl] at h0 h4
  simp only [h0, h4, show (Nk > 6) = True by simp [Nk], show ((8 : Nat) > 6) = True by simp, true_and]
  split_ifs
  · rw [rotWord_eq, subWord_eq, hd, rcon_eq (by omega), xor_bytes4, xor_bytes4]
  · rw [subWord_eq, xor_bytes4]
  · rw [xor_bytes4]

private theorem keyWS_eq (key : List (BitVec 32)) {len : Nat} (h : len ≤ 52) :
    keyWS ((List.range 8).map fun i => bytes4 (keyWord .AES_256 key i)) len =
      (List.range (8 + len)).map fun i => bytes4 (keyWord .AES_256 key i) := by
  induction len with
  | zero => rfl
  | succ j ih =>
    rw [keyWS, List.range_succ (n := j), List.foldl_append, ← keyWS, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    have hp : ((List.range (8 + j)).map fun i => bytes4 (keyWord .AES_256 key i)).drop (Nk - 1) =
        (List.range (j + 1)).map fun i => bytes4 (keyWord .AES_256 key (i + 7)) := by
      apply List.ext_getElem (by simp [Nk]; omega)
      intro i h1 h2; simp [Nk, Nat.add_comm]
    rw [hp, getElem!_range_map _ (by omega), getElem!_range_map _ (by omega), nextWord_eq _ (by omega),
      show 8 + (j + 1) = 8 + j + 1 by omega, List.range_succ, List.map_append, List.map_singleton,
      show 8 + j = j + 8 by omega]

private theorem seed_eq (key : List (BitVec 8)) (hk : key.length = 32) :
    splitSeq Nk 4 (split 32 8 (join 256 key)) =
      (List.range 8).map fun i => bytes4 (keyWord .AES_256 (seqNat8ToSeqNat32LE key) i) := by
  rw [split_join _ hk (le_refl _), splitSeq, Nk]
  apply List.map_congr_left
  intro i hi
  have hi : i < 8 := List.mem_range.1 hi
  rw [keyWord_key .AES_256 _ (show i < nk .AES_256 from hi), bytes4, wbyte_seqNat8ToSeqNat32LE _ (by omega) (by omega),
    wbyte_seqNat8ToSeqNat32LE _ (by omega) (by omega), wbyte_seqNat8ToSeqNat32LE _ (by omega) (by omega),
    wbyte_seqNat8ToSeqNat32LE _ (by omega) (by omega)]
  apply List.ext_getElem (by simp; omega)
  intro b h1 h2
  have hb : b < 4 := by simpa using h2
  interval_cases b <;> simp [show 4 * i < key.length by omega, show 4 * i + 1 < key.length by omega,
    show 4 * i + 2 < key.length by omega, show 4 * i + 3 < key.length by omega]

private theorem roundKey_eq (key : List (BitVec 32)) (r : Nat) :
    transpose 4 [bytes4 (keyWord .AES_256 key (4 * r)), bytes4 (keyWord .AES_256 key (4 * r + 1)),
      bytes4 (keyWord .AES_256 key (4 * r + 2)), bytes4 (keyWord .AES_256 key (4 * r + 3))] =
      toState (roundKey .AES_256 key r) := by
  simp (disch := decide) only [toState, roundKey, byte_mkfour]
  rfl

private theorem expandKeyForever_eq (key : List (BitVec 8)) (hk : key.length = 32) :
    ExpandKeyForever (splitSeq Nk 4 (split 32 8 (join 256 key))) =
      (List.range 15).map fun r => toState (roundKey .AES_256 (seqNat8ToSeqNat32LE key) r) := by
  rw [seed_eq key hk, ExpandKeyForever, show 4 * (Nr + 1) - Nk = 52 from rfl, keyWS_eq _ (le_refl _), splitSeq,
    List.map_map, show Nr + 1 = 15 from rfl]
  apply List.map_congr_left
  intro r hr
  have hr : r < 15 := List.mem_range.1 hr
  rw [← roundKey_eq, Function.comp_apply]
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro b h1 h2
  have hb : b < 4 := by simpa using h2
  interval_cases b <;> simp

private theorem expandKey_eq (key : List (BitVec 8)) (hk : key.length = 32) :
    ExpandKey (join 256 key) =
      (toState (keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE key))[0]!,
        (((keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE key)).drop 1).take 13).map toState,
        toState (keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE key))[14]!) := by
  rw [ExpandKey, expandKeyForever_eq key hk, keyToRoundKeys_eq, show nr .AES_256 + 1 = 15 from rfl,
    show Nr = 14 from rfl]
  generalize roundKey .AES_256 (seqNat8ToSeqNat32LE key) = f
  rfl

/-! ## The cipher and its inverse -/

/-- cryptol-specs' AES-256 encryption is Vale's. -/
theorem aesEncrypt_eq (key : List (BitVec 8)) (hk : key.length = 32) (pt : BitVec 128) :
    split 16 8 (aesEncrypt pt (join 256 key)) = aesBlock .AES_256 key (split 16 8 pt) := by
  have rounds : ∀ (ks : List Quad32) (s : Quad32),
      (ks.map toState).foldl (fun s rk => AESRound rk s) (toState s) = toState (ks.foldl evalRound s) := by
    intro ks; induction ks with
    | nil => intro s; rfl
    | cons k ks ih =>
      intro s
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, AESRound, subBytes_eq, shiftRows_eq, mixColumns_eq',
        addRoundKey_eq, ih]; rfl
  have hl : (keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE key)).length = 15 := by simp [keyToRoundKeys_eq, nr]
  rw [aesEncrypt, expandKey_eq key hk]
  simp only
  rw [msgToState_eq, addRoundKey_eq, rounds, AESFinalRound, subBytes_eq, shiftRows_eq, addRoundKey_eq,
    split_stateToMsg, aesBlock, rind.vale.aesEncrypt, evalCipher, evalRounds_foldl _ _ (by rw [hl]; decide)]
  rfl

/-- cryptol-specs' AES-256 decryption is FIPS 197's equivalent inverse cipher. -/
theorem aesDecrypt_eq (key : List (BitVec 8)) (hk : key.length = 32) (ct : BitVec 128) :
    split 16 8 (aesDecrypt ct (join 256 key)) = aesBlockDecrypt .AES_256 key (split 16 8 ct) := by
  have rounds : ∀ (ks : List Quad32) (s : Quad32),
      InvSubBytes (InvShiftRows ((ks.map toState).foldl (fun s rk => AESInvRound rk s) (toState s))) =
        toState (ks.foldl invRound (rind.vale.invSubBytes (rind.vale.invShiftRows s))) := by
    intro ks; induction ks with
    | nil => intro s; rw [List.map_nil, List.foldl_nil, List.foldl_nil, invShiftRows_eq, invSubBytes_eq]
    | cons k ks ih =>
      intro s
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, AESInvRound, invShiftRows_eq, invSubBytes_eq,
        addRoundKey_eq, invMixColumns_eq', ih]; rfl
  have hl : (keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE key)).length = nr .AES_256 + 1 := by
    simp [keyToRoundKeys_eq]
  rw [aesDecrypt, expandKey_eq key hk]
  simp only
  rw [msgToState_eq, addRoundKey_eq, ← List.map_reverse, AESFinalInvRound, rounds, addRoundKey_eq,
    split_stateToMsg, aesBlockDecrypt, rind.vale.aesDecrypt, eqInvCipher_forward_keys _ _ _ hl, List.drop_take]
  rfl

end rind.cryptol
