module
public import Rind.Aarch64.VpaesRound
@[expose] public section

/-! The inverse cipher uses a second linear basis. The input includes
the forward S-box's affine constant, supplied by each decryption key.
The four pairs of tables implement the coefficients of InvMixColumns. -/

open VG.AArch64 Rind.AArch64.Vpaes rind.vale
open rind.aarch64.gcm8x192 (byte_ofVBytes)

namespace rind.aarch64.vpaes

set_option maxRecDepth 16000

theorem dBasis_xor (x y : BitVec 8) : dBasis (x ^^^ y) = dBasis x ^^^ dBasis y := by
  have h (a b : Bool) (c : BitVec 8) :
      (bif a ^^ b then c else 0) = (bif a then c else 0) ^^^ (bif b then c else 0) := by
    cases a <;> cases b <;> simp
  simp only [dBasis, BitVec.getLsbD_xor, h]
  ac_rfl

def dsByte (j : Nat) (x : BitVec 8) :=
  let (u, t) := byteIndices x
  lookupByte rows[j]! u ^^^ lookupByte rows[j+1]! t

private def testInverse (i : Nat) : Bool :=
  let x := BitVec.ofNat 8 i
  let y := dBasis (x ^^^ 0x63)
  let z := invAffine (sboxTree (invAffine x))
  change rows[22]! rows[23]! x == dBasis x &&
    dsByte 24 y == z &&
    dsByte 26 y == dBasis (gfMul z 9) && dsByte 28 y == dBasis (gfMul z 13) &&
    dsByte 30 y == dBasis (gfMul z 11) && dsByte 32 y == dBasis (gfMul z 14)

set_option maxHeartbeats 6000000 in
private theorem inverse_all : (List.range 256).all testInverse = true := by decide +kernel

theorem inverse_byte (x : BitVec 8) :
    let y := dBasis (x ^^^ 0x63)
    let z := invSbox x
    change rows[22]! rows[23]! x = dBasis x ∧ dsByte 24 y = z ∧
    dsByte 26 y = dBasis (gfMul z 9) ∧ dsByte 28 y = dBasis (gfMul z 13) ∧
    dsByte 30 y = dBasis (gfMul z 11) ∧ dsByte 32 y = dBasis (gfMul z 14) := by
  have h := List.all_eq_true.1 inverse_all x.toNat (List.mem_range.2 x.isLt)
  simpa only [testInverse, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, beq_iff_eq,
    invSbox_eq_invAffine, sbox_eq_tree, and_assoc] using h

private def testKeys (i : Nat) : Bool :=
  let x := BitVec.ofNat 8 i
  let y := basis x
  change rows[34]! rows[35]! y == dBasis (gfMul x 13) &&
    change rows[36]! rows[37]! y == dBasis (gfMul x 11) &&
    change rows[38]! rows[39]! y == dBasis (gfMul x 14 ^^^ 0x63) &&
    change rows[40]! rows[41]! y == dBasis (gfMul x 9) &&
    change rows[45]! rows[46]! (y ^^^ 0x5b) == dBasis (x ^^^ 0x63)

set_option maxHeartbeats 6000000 in
private theorem keys_all : (List.range 256).all testKeys = true := by decide +kernel

theorem key_byte (x : BitVec 8) :
    let y := basis x
    change rows[34]! rows[35]! y = dBasis (gfMul x 13) ∧
    change rows[36]! rows[37]! y = dBasis (gfMul x 11) ∧
    change rows[38]! rows[39]! y = dBasis (gfMul x 14 ^^^ 0x63) ∧
    change rows[40]! rows[41]! y = dBasis (gfMul x 9) ∧
    change rows[45]! rows[46]! (y ^^^ 0x5b) = dBasis (x ^^^ 0x63) := by
  have h := List.all_eq_true.1 keys_all x.toNat (List.mem_range.2 x.isLt)
  simpa only [testKeys, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, beq_iff_eq,
    and_assoc] using h

def product (b : BitVec 8) (x : Quad32) := ofVBytes fun i => gfMul (byte x i) b

theorem dEncode_xor (x y : Quad32) : dEncode (x ^^^ y) = dEncode x ^^^ dEncode y := by
  apply eq_of_byte_eq
  intro i hi
  simp only [dEncode, byte_ofVBytes _ hi, byte_xor, dBasis_xor]

theorem perm_dEncode {j : Nat} (hj : j < 12) (x : Quad32) :
    perm j (dEncode x) = dEncode (perm j x) := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_perm _ hj hi, dEncode, byte_ofVBytes _ (ix_lt hj hi), dEncode, byte_ofVBytes _ hi, byte_perm _ hj hi]

def ds (j : Nat) (x : Quad32) :=
  let (u, t) := indices x
  tbl rows[j]! u ^^^ tbl rows[j+1]! t

theorem ds_correct (x : Quad32) :
    let z := invSubBytes x
    ds 24 (dMap x) = z ∧ ds 26 (dMap x) = dEncode (product 9 z) ∧
    ds 28 (dMap x) = dEncode (product 13 z) ∧ ds 30 (dMap x) = dEncode (product 11 z) ∧
    ds 32 (dMap x) = dEncode (product 14 z) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply eq_of_byte_eq <;> intro i hi <;>
    simp only [ds, indices, dMap, dEncode, product, tbl, splat, upper, byte_xor, byte_and,
      byte_ofVBytes _ hi, byte_invSubBytes _ hi]
  · exact (inverse_byte (byte x i)).2.1
  · exact (inverse_byte (byte x i)).2.2.1
  · exact (inverse_byte (byte x i)).2.2.2.1
  · exact (inverse_byte (byte x i)).2.2.2.2.1
  · exact (inverse_byte (byte x i)).2.2.2.2.2

def transformRows (j : Nat) (x : Quad32) :=
  tbl rows[j+1]! (upper x) ^^^ tbl rows[j]! (x &&& splat 15)

theorem keyRows_correct (x : Quad32) :
    transformRows 34 (encode x) = dEncode (product 13 x) ∧
    transformRows 36 (encode x) = dEncode (product 11 x) ∧
    transformRows 38 (encode x) = dMap (product 14 x) ∧
    transformRows 40 (encode x) = dEncode (product 9 x) ∧
    transformRows 45 (encode x ^^^ splat 0x5b) = dMap x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply eq_of_byte_eq <;> intro i hi <;>
    simp only [transformRows, encode, dMap, dEncode, product, tbl, splat, upper, byte_xor, byte_and,
      byte_ofVBytes _ hi]
  · exact (key_byte (byte x i)).1
  · exact (key_byte (byte x i)).2.1
  · exact (key_byte (byte x i)).2.2.1
  · exact (key_byte (byte x i)).2.2.2.1
  · exact (key_byte (byte x i)).2.2.2.2

theorem inv_mix (x : Quad32) :
    rot (rot (rot (product 9 x) ^^^ product 13 x) ^^^ product 11 x) ^^^ product 14 x =
      invMixColumns x := by
  apply eq_of_byte_eq
  intro i hi
  obtain ⟨h0, h2, h3⟩ := column_indices ⟨i, hi⟩
  simp (disch := repeat' first | apply ix_lt | assumption | decide) only [rot, byte_xor,
    byte_perm, product, byte_ofVBytes, invMixColumns_eq, fips197InvMixColumns, byte_ofBytes]
  rw [← h0, h3, h2, rot_index ⟨i, hi⟩]
  ac_rfl

theorem rot_dEncode (x : Quad32) : rot (dEncode x) = dEncode (rot x) :=
  perm_dEncode (by decide : 0 < 12) _

theorem rot_splat (b : BitVec 8) : rot (splat b) = splat b := perm_splat (by decide : 0 < 12) _

def mangleDec (x : Quad32) :=
  let d := transformRows 34 x
  let b := transformRows 36 x ^^^ rot d
  let e := transformRows 38 x ^^^ rot b
  transformRows 40 x ^^^ rot e

theorem mangleDec_correct (x : Quad32) :
    mangleDec (encode x) = dMap (rot (invMixColumns x)) := by
  obtain ⟨d,b,e,n,_⟩ := keyRows_correct x
  simp only [mangleDec, d, b, e, n, dMap, ← inv_mix, rot_xor, rot_dEncode, rot4, rot_splat, dEncode_xor]
  ac_rfl

theorem dPhase_eq (n : Nat) : dPhase n = perm (8 + n%4) := by
  have h : order (revOrder n) = 8 + n%4 := by unfold order revOrder; omega
  rw [dPhase, phase, h]

theorem dPhase_next (n : Nat) (x : Quad32) : dPhase n x = dPhase (n+1) (invShiftRows x) := by
  have h : ∀ r : Fin 4, ∀ i : Fin 16,
      let j := ix (8 + (r.val+1)%4) i
      ix (8 + r.val) i = j % 4 + 4 * ((j / 4 + 4 - j % 4) % 4) := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  have e := h ⟨n%4, by omega⟩ ⟨i, hi⟩
  have hmod : (n % 4 + 1) % 4 = (n + 1) % 4 := by omega
  simp only [hmod] at e
  rw [dPhase_eq, dPhase_eq, byte_perm _ (by omega) hi, byte_perm _ (by omega) hi,
    byte_invShiftRows _ (ix_lt (by omega) hi)]
  exact congrArg (byte x) e

theorem dPhase_map (n : Nat) (x : Quad32) : dPhase n (dMap x) = dMap (dPhase n x) := by
  rw [dPhase_eq, dMap, perm_dEncode (by omega), perm_xor, perm_splat (by omega)]
  rfl

theorem dPhase_sub (n : Nat) (x : Quad32) : invSubBytes (dPhase n x) = dPhase n (invSubBytes x) := by
  apply eq_of_byte_eq
  intro i hi
  rw [dPhase_eq, byte_invSubBytes _ hi, byte_perm _ (by omega) hi, byte_perm _ (by omega) hi,
    byte_invSubBytes _ (ix_lt (by omega) hi)]

theorem dPhase_product (n : Nat) (b : BitVec 8) (x : Quad32) :
    dEncode (product b (dPhase n x)) = dPhase n (dEncode (product b x)) := by
  rw [dPhase_eq, perm_dEncode (by omega)]
  congr 1
  apply eq_of_byte_eq
  intro i hi
  rw [product, byte_ofVBytes _ hi, byte_perm _ (by omega) hi, byte_perm _ (by omega) hi,
    product, byte_ofVBytes _ (ix_lt (by omega) hi)]

def decRound (n : Nat) (x k : Quad32) :=
  let f := perm (revOrder n % 4)
  let a := ds 26 x ^^^ k
  let b := f a ^^^ ds 28 x
  let c := f b ^^^ ds 30 x
  f c ^^^ ds 32 x

private theorem dec_linear (x k : Quad32) :
    rot (rot (rot (dEncode (product 9 x) ^^^ dMap (rot k)) ^^^ dEncode (product 13 x)) ^^^
      dEncode (product 11 x)) ^^^ dEncode (product 14 x) = dMap (invMixColumns x ^^^ k) := by
  simp only [dMap, ← inv_mix, rot_xor, rot_dEncode, rot4, rot_splat, dEncode_xor]
  ac_rfl

theorem decRound_correct (n : Nat) (x k : Quad32) :
    decRound (n+1) (dState n x) (dState (n+1) (rot k)) = dState (n+1) (eqInvRound x k) := by
  obtain ⟨_, h9, hd, hb, he⟩ := ds_correct (dPhase n x)
  rw [decRound, dState, dPhase_map]
  simp only [h9, hd, hb, he, dPhase_sub, dPhase_next n (invSubBytes x), dPhase_product]
  simp only [dState, dPhase, ← phase_xor, forward, dec_linear, eqInvRound]

def decLast (n : Nat) (x k : Quad32) := perm (8 + n%4) (ds 24 x ^^^ k)

theorem decLast_correct (n : Nat) (x k : Quad32) (hn : n % 2 = 1) :
    decLast (n+1) (dState n x) (dPhase (n+1) k) = invShiftRows (invSubBytes x) ^^^ k := by
  rw [decLast, dState, dPhase_map, (ds_correct _).1, dPhase_sub, dPhase_next n, dPhase_eq, perm_xor]
  rw [last_perm n hn, last_perm n hn]

def decFirst (x k : Quad32) := transformRows 22 x ^^^ k

theorem decFirst_correct (x k : Quad32) : decFirst x (dMap k) = dState 0 (x ^^^ k) := by
  have h : transformRows 22 x = dEncode x := by
    apply eq_of_byte_eq
    intro i hi
    simp only [transformRows, dEncode, upper, tbl, byte_ofVBytes _ hi, byte_xor, byte_and, splat]
    exact (inverse_byte _).1
  rw [decFirst, h, dState, dPhase, show revOrder 0 = 0 by decide, phase_zero, dMap, dMap,
    BitVec.xor_assoc, dEncode_xor x]

def decRounds (keys : Nat → Quad32) (x : Quad32) : Nat → Quad32
  | 0 => decFirst x (keys 0)
  | j+1 => decRound (j+1) (decRounds keys x j) (keys (j+1))

theorem decRounds_correct (n : Nat) (dw : List Quad32) (x : Quad32) (j : Nat) (hj : j ≤ n) :
    ∃ y, decRounds (decKey n dw) x j = dState j y ∧
      eqInvRounds dw y (n-j) = eqInvRounds dw (x ^^^ dw[n+1]!) n := by
  induction j with
  | zero => exact ⟨_, decFirst_correct _ dw[n+1]!, rfl⟩
  | succ j ih =>
    obtain ⟨y, a, b⟩ := ih (by omega)
    refine ⟨eqInvRound y dw[n-j]!, ?_, ?_⟩
    · rw [decRounds, a]
      simp only [decKey, Nat.succ_ne_zero, hj, ↓reduceIte, Nat.add_sub_add_right, decRound_correct]
    · rw [show n-j = (n-(j+1))+1 by omega, eqInvRounds] at b
      rw [show n-j = (n-(j+1))+1 by omega]
      exact b

def decCipher (n : Nat) (keys : Nat → Quad32) (x : Quad32) :=
  decLast (n+1) (decRounds keys x n) (keys (n+1))

theorem decCipher_correct (alg : Algorithm) (dw : List Quad32) (x : Quad32) :
    decCipher (nr alg - 1) (decKey (nr alg - 1) dw) x = eqInvCipher alg x dw := by
  have pos : 0 < nr alg := by cases alg <;> decide
  have odd : (nr alg - 1) % 2 = 1 := by cases alg <;> decide
  obtain ⟨y, a, b⟩ := decRounds_correct (nr alg - 1) dw x (nr alg - 1) le_rfl
  rw [Nat.sub_self, eqInvRounds, Nat.sub_add_cancel pos] at b
  rw [decCipher, a, b]
  simp only [decKey, Nat.succ_ne_zero, Nat.not_succ_le_self, ↓reduceIte, decLast_correct _ _ _ odd, eqInvCipher]

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.decCipher_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.decCipher_correct

/-- info: 'rind.aarch64.vpaes.decRound_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.decRound_correct

/-- info: 'rind.aarch64.vpaes.decLast_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.decLast_correct

/-- info: 'rind.aarch64.vpaes.mangleDec_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.mangleDec_correct
