module
public import Rind.Aarch64.Vpaes
@[expose] public section

/-! VPAES keeps the state in a changing byte order. Each of the four
pairs of column permutations acts on that order as a rotation of the
four AES rows. The same permutations serve both blocks in the pair. -/

open VG.AArch64 Rind.AArch64.Vpaes rind.vale
open rind.aarch64.gcm8x192 (byte_ofVBytes)

namespace rind.aarch64.vpaes

set_option maxRecDepth 12000

def ix (j i : Nat) := (byte rows[j]! i).toNat

private theorem bounds : ∀ j : Fin 12, ∀ i : Fin 16, ix j i < 16 := by decide +kernel

theorem ix_lt {j i : Nat} (hj : j < 12) (hi : i < 16) : ix j i < 16 :=
  bounds ⟨j, hj⟩ ⟨i, hi⟩

theorem byte_perm (x : Quad32) {j i : Nat} (hj : j < 12) (hi : i < 16) :
    byte (perm j x) i = byte x (ix j i) := by
  simp only [perm, tbl, byte_ofVBytes _ hi, lookupByte, ite_eq_left (show (byte rows[j]! i).toNat < 16 from ix_lt hj hi)]
  rfl

theorem perm_xor (j : Nat) (x y : Quad32) : perm j (x ^^^ y) = perm j x ^^^ perm j y := by
  apply eq_of_byte_eq
  intro i hi
  simp only [perm, tbl, byte_ofVBytes _ hi, byte_xor, lookupByte]
  split <;> simp

theorem perm_splat {j : Nat} (hj : j < 12) (b : BitVec 8) : perm j (splat b) = splat b := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_perm _ hj hi, splat, byte_ofVBytes _ hi, byte_ofVBytes _ (ix_lt hj hi)]

theorem perm_encode {j : Nat} (hj : j < 12) (x : Quad32) : perm j (encode x) = encode (perm j x) := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_perm _ hj hi, encode, byte_ofVBytes _ (ix_lt hj hi), encode, byte_ofVBytes _ hi, byte_perm _ hj hi]

theorem order_lt (n : Nat) : order n < 12 := by unfold order; omega

theorem rot_index : ∀ i : Fin 16, ix 0 i = i.val / 4 * 4 + (i.val % 4 + 1) % 4 := by decide +kernel

theorem column_indices : ∀ i : Fin 16,
      i.val = i.val / 4 * 4 + (i.val % 4 + 0) % 4 ∧
      ix 0 (ix 0 i) = i.val / 4 * 4 + (i.val % 4 + 2) % 4 ∧
      ix 0 (ix 0 (ix 0 i)) = i.val / 4 * 4 + (i.val % 4 + 3) % 4 := by decide +kernel

theorem rot4 (x : Quad32) : rot (rot (rot (rot x))) = x := by
  have h : ∀ i : Fin 16, ix 0 (ix 0 (ix 0 (ix 0 i))) = i.val := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  simp (disch := repeat' first | apply ix_lt | assumption | decide) only [rot, byte_perm]
  rw [h ⟨i, hi⟩]

theorem phase_zero (x : Quad32) : phase 0 x = x := by
  have h : ∀ i : Fin 16, ix (order 0) i = i.val := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  rw [phase, byte_perm _ (order_lt _) hi, h ⟨i, hi⟩]

theorem forward (n : Nat) (x : Quad32) :
    perm (n % 4) (phase n x) = phase n (rot x) := by
  have h : ∀ r : Fin 4, ∀ i : Fin 16, ix (order r) (ix r i) = ix 0 (ix (order r) i) := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  have r := Nat.mod_lt n (by decide : 0 < 4)
  have e := h ⟨n%4,r⟩ ⟨i, hi⟩
  simp only [order, Nat.mod_mod] at e
  rw [phase, rot, byte_perm _ (by omega) hi, byte_perm _ (order_lt _) hi,
    byte_perm _ (order_lt _) (ix_lt (by omega) hi), byte_perm _ (by decide) (ix_lt (order_lt _) hi)]
  exact congrArg (byte x) e

theorem backward (n : Nat) (x : Quad32) :
    perm (4 + n % 4) (phase n x) = phase n (rot (rot (rot x))) := by
  have h : ∀ r : Fin 4, ∀ i : Fin 16,
      ix (order r) (ix (4 + r.val) i) = ix 0 (ix 0 (ix 0 (ix (order r) i))) := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  have e := h ⟨n%4, by omega⟩ ⟨i, hi⟩
  simp only [order, Nat.mod_mod] at e
  simp (disch := repeat' first | apply ix_lt | apply order_lt | assumption | omega) only [phase, rot, byte_perm]
  exact congrArg (byte x) e

theorem phase_next (n : Nat) (x : Quad32) : phase n x = phase (n+1) (shiftRows x) := by
  have h : ∀ r : Fin 4, ∀ i : Fin 16, let j := ix (order (r.val+1)) i
                                      ix (order r) i = j % 4 + 4 * ((j / 4 + j % 4) % 4) := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  have e := h ⟨n%4, by omega⟩ ⟨i, hi⟩
  have hmod : (n % 4 + 1) % 4 = (n + 1) % 4 := by omega
  simp only [order, Nat.mod_mod, hmod] at e
  rw [phase, phase, byte_perm _ (order_lt _) hi, byte_perm _ (order_lt _) hi, byte_shiftRows _ (ix_lt (order_lt _) hi)]
  exact congrArg (byte x) e

theorem rot_xor (x y : Quad32) : rot (x ^^^ y) = rot x ^^^ rot y := perm_xor _ _ _
theorem phase_xor (n : Nat) (x y : Quad32) : phase n (x ^^^ y) = phase n x ^^^ phase n y :=
  perm_xor _ _ _

theorem mix3_xor (x y : Quad32) : mix3 (x ^^^ y) = mix3 x ^^^ mix3 y := by
  simp only [mix3, rot_xor]
  ac_rfl

theorem mix3_mix3 (x : Quad32) : mix3 (mix3 x) = x := by
  simp only [mix3, rot_xor, rot4]
  generalize rot (rot (rot x)) = c
  generalize rot (rot x) = b
  generalize rot x = a
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

theorem rot_encode (x : Quad32) : rot (encode x) = encode (rot x) := perm_encode (by decide : 0 < 12) x

theorem mix3_encode (x : Quad32) : mix3 (encode x) = encode (mix3 x) := by
  simp only [mix3, rot_encode, encode_xor]

def double (x : Quad32) := ofVBytes fun i => xtime (byte x i)

/-- The three rotations provide the terms with coefficient one.
Two copies of the doubled bytes supply the remaining terms. -/
theorem mix_columns (x : Quad32) :
    mix3 x ^^^ (double x ^^^ rot (double x)) = mixColumns x := by
  apply eq_of_byte_eq
  intro i hi
  obtain ⟨h0, h2, h3⟩ := column_indices ⟨i, hi⟩
  simp (disch := repeat' first | apply ix_lt | assumption | decide) only [mix3, rot, byte_xor,
    byte_perm, double, byte_ofVBytes, mixColumns_eq, fips197MixColumns, byte_ofBytes]
  rw [← h0, h3, h2, rot_index ⟨i, hi⟩]
  ac_rfl

def state (n : Nat) (x : Quad32) := phase n (encode x)

private def checkOutputs (i : Nat) : Bool :=
  let x := BitVec.ofNat 8 i
  let (u, t) := byteIndices (basis x)
  let sub := sboxTree x
  (lookupByte rows[20]! t ^^^ lookupByte rows[21]! u == basis (xtime sub) ^^^ 0x4e) &&
    (lookupByte rows[17]! t ^^^ lookupByte rows[16]! u == sub ^^^ 0x63)

set_option maxHeartbeats 4000000 in
private theorem outputs_all : (List.range 256).all checkOutputs = true := by decide +kernel

private theorem outputs (x : BitVec 8) :
    let (u, t) := byteIndices (basis x)
    (lookupByte rows[20]! t ^^^ lookupByte rows[21]! u = basis (xtime (sbox x)) ^^^ 0x4e) ∧
    (lookupByte rows[17]! t ^^^ lookupByte rows[16]! u = sbox x ^^^ 0x63) := by
  have h := List.all_eq_true.1 outputs_all x.toNat (List.mem_range.2 x.isLt)
  simpa only [checkOutputs, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, beq_iff_eq,
    sbox_eq_tree] using h

def sb2 (x : Quad32) :=
  let (u, t) := indices x
  tbl rows[20]! t ^^^ tbl rows[21]! u

def sbo (x : Quad32) :=
  let (u, t) := indices x
  tbl rows[17]! t ^^^ tbl rows[16]! u

theorem sb2_correct (x : Quad32) :
    sb2 (encode x) = encode (double (subBytes x)) ^^^ splat 0x4e := by
  apply eq_of_byte_eq
  intro i hi
  simp only [sb2, indices, encode, tbl, splat, upper, byte_xor, byte_and, byte_ofVBytes _ hi,
    double, byte_subBytes _ hi]
  exact (outputs (byte x i)).1

theorem sbo_correct (x : Quad32) : sbo (encode x) = subBytes x ^^^ splat 0x63 := by
  apply eq_of_byte_eq
  intro i hi
  simp only [sbo, indices, encode, tbl, splat, upper, byte_xor, byte_and, byte_ofVBytes _ hi,
    byte_subBytes _ hi]
  exact (outputs (byte x i)).2

theorem phase_encode (n : Nat) (x : Quad32) : phase n (encode x) = encode (phase n x) :=
  perm_encode (order_lt n) _

theorem phase_splat (n : Nat) (b : BitVec 8) : phase n (splat b) = splat b :=
  perm_splat (order_lt n) _

theorem phase_sub (n : Nat) (x : Quad32) : subBytes (phase n x) = phase n (subBytes x) := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_subBytes _ hi, phase, byte_perm _ (order_lt _) hi, byte_perm _ (order_lt _) hi,
    byte_subBytes _ (ix_lt (order_lt _) hi)]

theorem phase_double (n : Nat) (x : Quad32) : double (phase n x) = phase n (double x) := by
  apply eq_of_byte_eq
  intro i hi
  rw [double, byte_ofVBytes _ hi, phase, byte_perm _ (order_lt _) hi, byte_perm _ (order_lt _) hi,
    double, byte_ofVBytes _ (ix_lt (order_lt _) hi)]

private theorem double_shift (x : Quad32) : shiftRows (double x) = double (shiftRows x) := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_shiftRows _ hi, double, byte_ofVBytes _ (by omega), double, byte_ofVBytes _ hi, byte_shiftRows _ hi]

private theorem cancel (x y z : Quad32) : x ^^^ z ^^^ (y ^^^ z) = x ^^^ y := by
  rw [BitVec.xor_comm y, ← BitVec.xor_assoc, BitVec.xor_assoc x z, BitVec.xor_self, BitVec.xor_zero]

def combine (n : Nat) (a b : Quad32) :=
  let v := perm (n%4) a ^^^ b
  perm (4 + n%4) a ^^^ v ^^^ perm (n%4) v

private theorem combine_phase (n : Nat) (a b : Quad32) :
    combine n (phase n a) (phase n b) = phase n (mix3 a ^^^ (b ^^^ rot b)) := by
  simp only [combine, forward, backward, ← phase_xor, rot_xor]
  congr 1
  unfold mix3
  ac_rfl

private theorem doubled (x : Quad32) :
    (encode (double x) ^^^ splat 0x4e) ^^^ rot (encode (double x) ^^^ splat 0x4e) =
      encode (double x ^^^ rot (double x)) := by
  have r : rot (splat 0x4e) = splat 0x4e := perm_splat (by decide : 0 < 12) _
  rw [rot_xor, r, cancel, rot_encode, encode_xor]

/-- The two products of the S-box tables, followed by the forward
and backward rotations of the current round. -/
def encRound (n : Nat) (x k : Quad32) := combine n (inner x ^^^ k) (sb2 x)

theorem encRound_correct (n : Nat) (x k : Quad32) :
    encRound (n+1) (state n x) (middleKey (n+1) k) = state (n+1) (evalRound x k) := by
  let z := shiftRows (subBytes x)
  have a : inner (state n x) ^^^ middleKey (n+1) k =
      phase (n+1) (encode (z ^^^ mix3 k)) := by
    rw [middleKey, phase_xor, phase_splat, BitVec.xor_comm (phase _ _), ← BitVec.xor_assoc,
      state, phase_encode, inner_correct, phase_sub, phase_next n, encode_xor, phase_xor, phase_encode, phase_encode]
  have b : sb2 (state n x) = phase (n+1) (encode (double z) ^^^ splat 0x4e) := by
    rw [state, phase_encode, sb2_correct, phase_sub, phase_double, phase_next n, double_shift, phase_xor,
      phase_splat, phase_encode]
  rw [encRound, a, b, combine_phase, doubled, mix3_encode, mix3_xor, mix3_mix3,
    ← encode_xor, BitVec.xor_assoc, BitVec.xor_comm k, ← BitVec.xor_assoc, mix_columns]
  rfl

def encLast (n : Nat) (x k : Quad32) := perm (8 + n%4) (sbo x ^^^ k)

theorem last_perm (n : Nat) (hn : n % 2 = 1) (y : Quad32) : perm (8 + (n+1)%4) (perm (8 + (n+1)%4) y) = y := by
  have h : ∀ i : Fin 16, ix 8 (ix 8 i) = i.val ∧ ix 10 (ix 10 i) = i.val := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  simp (disch := repeat' first | apply ix_lt | assumption | omega) only [byte_perm]
  have hr : 8 + (n+1)%4 = 8 ∨ 8 + (n+1)%4 = 10 := by omega
  rcases hr with hr | hr
  · rw [hr, (h ⟨i, hi⟩).1]
  · rw [hr, (h ⟨i, hi⟩).2]

theorem encLast_correct (n : Nat) (x k : Quad32) (hn : n % 2 = 1) :
    encLast (n+1) (state n x) (finalKey (n+1) k) = shiftRows (subBytes x) ^^^ k := by
  have eq : 8 + (n+1)%4 = order (n+1) := by unfold order; omega
  have inv (y : Quad32) : phase (n+1) (phase (n+1) y) = y := by
    rw [phase, ← eq, last_perm n hn]
  rw [encLast, finalKey, state, phase_encode, sbo_correct, phase_sub, phase_next n, eq]
  change phase (n+1) (_ ^^^ phase (n+1) _) = _
  rw [phase_xor (n+1) k, phase_splat, cancel, ← phase_xor, inv]

def encFirst (x k : Quad32) :=
  tbl rows[14]! (x &&& splat 15) ^^^ k ^^^ tbl rows[15]! (upper x)

theorem encFirst_correct (x k : Quad32) : encFirst x (encode k) = state 0 (x ^^^ k) := by
  rw [state, phase_zero, encode_xor, encFirst, BitVec.xor_comm _ (tbl _ _), ← BitVec.xor_assoc]
  congr 1
  apply eq_of_byte_eq
  intro i hi
  simp only [tbl, upper, splat, encode, byte_xor, byte_and, byte_ofVBytes _ hi]
  exact (byte_correct _).1

def encRounds (keys : Nat → Quad32) (x : Quad32) : Nat → Quad32
  | 0 => encFirst x (keys 0)
  | j + 1 => encRound (j+1) (encRounds keys x j) (keys (j+1))

theorem encRounds_correct (n : Nat) (ks : List Quad32) (x : Quad32) (j : Nat) (hj : j ≤ n) :
    encRounds (encKey n ks) x j = state j (evalRounds (x ^^^ ks[0]!) ks j) := by
  induction j with
  | zero => exact encFirst_correct _ _
  | succ j ih =>
    rw [encRounds, ih (by omega), evalRounds]
    simp only [encKey, Nat.succ_ne_zero, hj, ↓reduceIte, encRound_correct]

def encCipher (n : Nat) (keys : Nat → Quad32) (x : Quad32) :=
  encLast (n+1) (encRounds keys x n) (keys (n+1))

theorem encCipher_correct (alg : Algorithm) (ks : List Quad32) (x : Quad32) :
    encCipher (nr alg - 1) (encKey (nr alg - 1) ks) x = evalCipher alg x ks := by
  have pos : 0 < nr alg := by cases alg <;> decide
  have odd : (nr alg - 1) % 2 = 1 := by cases alg <;> decide
  rw [encCipher, encRounds_correct _ _ _ _ (by omega)]
  simp only [encKey, Nat.succ_ne_zero, Nat.not_succ_le_self, ↓reduceIte, encLast_correct _ _ _ odd]
  rw [Nat.sub_add_cancel pos]
  rfl

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.encCipher_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.encCipher_correct

/-- info: 'rind.aarch64.vpaes.encRound_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.encRound_correct

/-- info: 'rind.aarch64.vpaes.encLast_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.encLast_correct
