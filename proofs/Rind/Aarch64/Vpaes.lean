module
public import Rind.Aarch64.AesGcm8x192Ops
public import Rind.Aes
public import Rind.Aarch64.Asm
public import Rind.Aarch64.Taint
public import Rind.Aarch64.VpaesLayout
public import RindIsa.AArch64.Vpaes
@[expose] public section

/-! The register-only VPAES key-schedule helpers. The inner substitution
works in a different basis from FIPS 197. Check the basis and the nonlinear
part on every byte, then lift to the sixteen independent lanes of TBL. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale
open rind.aarch64.gcm8x192 (byte_ofVBytes vbyte_eq)

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000

theorem basis_xor (x y : BitVec 8) : basis (x ^^^ y) = basis x ^^^ basis y := by
  have h (a b : Bool) (c : BitVec 8) :
      (bif a ^^ b then c else 0) = (bif a then c else 0) ^^^ (bif b then c else 0) := by
    cases a <;> cases b <;> simp
  simp only [basis, BitVec.getLsbD_xor, h]
  ac_rfl

/-- One byte of the schedule transform, with either pair of tables. -/
def change (lo hi : BitVec 128) (x : BitVec 8) : BitVec 8 :=
  lookupByte hi (x >>> 4) ^^^ lookupByte lo (x &&& 15)

/-- The two indices used by every substitution, before applying the output tables. -/
def byteIndices (x : BitVec 8) : BitVec 8 × BitVec 8 :=
  let k := x &&& 15
  let i := x >>> 4
  let j := k ^^^ i
  let inv := lookupByte rows[12]!
  let a := lookupByte rows[13]! k
  let u := inv (inv i ^^^ a) ^^^ j
  let t := inv (inv j ^^^ a) ^^^ i
  (u, t)

def substitute (x : BitVec 8) : BitVec 8 :=
  let (u, t) := byteIndices x
  lookupByte rows[18]! t ^^^ lookupByte rows[19]! u ^^^ 0x5b

private def agrees (n : Nat) : Bool :=
  let x := BitVec.ofNat 8 n
  change rows[14]! rows[15]! x == basis x &&
    substitute (basis x) == basis (sboxTree x) &&
    change rows[43]! rows[44]! (basis x) == x

set_option maxHeartbeats 4000000 in
private theorem agrees_all : (List.range 256).all agrees = true := by decide +kernel

/-- The input and output tables are inverses. The schedule uses the
FIPS 197 S-box conjugated by the input transform. -/
theorem byte_correct (x : BitVec 8) :
    change rows[14]! rows[15]! x = basis x ∧
    substitute (basis x) = basis (sbox x) ∧
    change rows[43]! rows[44]! (basis x) = x := by
  have h := List.all_eq_true.1 agrees_all x.toNat (List.mem_range.2 x.isLt)
  simpa only [agrees, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, beq_iff_eq, and_assoc,
    sbox_eq_tree] using h

theorem encode_xor (x y : BitVec 128) : encode (x ^^^ y) = encode x ^^^ encode y := by
  apply eq_of_byte_eq
  intro i hi
  simp only [encode, byte_xor, byte_ofVBytes _ hi, basis_xor]

theorem byte_and (x y : BitVec 128) (i : Nat) :
    byte (x &&& y) i = byte x i &&& byte y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [byte, hj]

-- Keep each TBL folded during symbolic execution. Unfolding the sixteen
-- byte indices at every lookup duplicates the entire inversion circuit.
theorem fold_tbl (t x : BitVec 128) :
    (ofVBytes fun i => if (vbyte x i).toNat < 16 then vbyte t (vbyte x i).toNat else 0) =
      tbl t x := rfl

def upper (x : BitVec 128) := ofVBytes fun i => byte x i >>> 4

/-- The schedule transform works for the input, output and decryption
tables, which its caller selects in v20 and v21. -/
theorem transform_correct (s : S) (mask : s.vg.v .v17 = splat 15) :
    ∃ s', execBlock I transform s = some (s', []) ∧
      s'.vg.v .v0 = ofVBytes (fun i => change (s.vg.v .v20) (s.vg.v .v21) (byte (s.vg.v .v0) i)) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.v0, .v1, .v2] [] := by
  apply ex_of_eq
  · rw [execBlock_acc, transform]
    a64_run [vop, fold_tbl, VArr.esize, VShiftOp.ok, VShiftOp.eval, Nat.reduceLeDiff, Bool.and_self,
      decide_true, eq_self_iff_true, ite_true, mask]
    rfl
  · rfl
  · refine ⟨?_, ?_⟩
    · change tbl (s.vg.v .v21) (upper (s.vg.v .v0)) ^^^
        tbl (s.vg.v .v20) (s.vg.v .v0 &&& splat 15) = _
      apply eq_of_byte_eq
      intro i hi
      simp only [tbl, upper, splat, byte_xor, byte_and, byte_ofVBytes _ hi, change]
    · a64_out

open rind.aarch64.taint in
/-- All four helpers have secret-independent traces even when every
register holding key material differs. -/
theorem constant_time :
    ∀ code ∈ [transform, smear, lowRound, scheduleRound],
      ConstantTime I (fun _ => True) (Agree [] ⟨0, false⟩) (.block code) := by
  intro code hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    apply constantTime_of_check (a' := ⟨0, false⟩) <;> decide +kernel

def indices (x : BitVec 128) : BitVec 128 × BitVec 128 :=
  let k := x &&& splat 15
  let i := upper x
  let j := k ^^^ i
  let inv := tbl rows[12]!
  let a := tbl rows[13]! k
  let u := inv (inv i ^^^ a) ^^^ j
  let t := inv (inv j ^^^ a) ^^^ i
  (u, t)

def inner (x : BitVec 128) : BitVec 128 :=
  let (u, t) := indices x
  tbl rows[18]! t ^^^ tbl rows[19]! u

theorem inner_correct (x : BitVec 128) :
    inner (encode x) ^^^ splat 0x5b = encode (subBytes x) := by
  apply eq_of_byte_eq
  intro i hi
  simp only [inner, indices, encode, tbl, splat, upper, byte_xor, byte_and, byte_ofVBytes _ hi, byte_subBytes _ hi]
  exact (byte_correct (byte x i)).2.1

private theorem ext_zero (x : BitVec 128) :
    ((x ++ (0 : BitVec 128)) >>> 96).extractLsb' 0 128 = x <<< 32 ∧
    ((x ++ (0 : BitVec 128)) >>> 64).extractLsb' 0 128 = x <<< 64 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.zero_add] <;>
    interval_cases i <;> simp

/-- The preheated rows held across key schedule rounds. -/
structure Tables (s : S) : Prop where
  offset : s.vg.v .v16 = splat 0x5b
  mask : s.vg.v .v17 = splat 15
  inv : s.vg.v .v18 = rows[12]!
  scale : s.vg.v .v19 = rows[13]!
  sb1t : s.vg.v .v22 = rows[18]!
  sb1u : s.vg.v .v23 = rows[19]!

set_option maxHeartbeats 1800000 in
/-- With a word replicated in x, the AES-256 half-round adds SubWord to
each cumulative XOR. Both v0 and v7 receive the new key. -/
theorem lowRound_correct (s : S) (x : BitVec 128) (h : Tables s)
    (hx : s.vg.v .v0 = encode x) (hz : s.vg.v .v4 = 0) :
    ∃ s', execBlock I lowRound s = some (s', []) ∧
      s'.vg.v .v0 = encode (subBytes x) ^^^ xorPrefix (s.vg.v .v7) ∧
      s'.vg.v .v7 = s'.vg.v .v0 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v1, .v2, .v3, .v4, .v7] [] := by
  apply ex_of_eq
  · rw [execBlock_acc, lowRound]
    a64_run [vop, fold_tbl, VArr.esize, VShiftOp.ok, VShiftOp.eval, Nat.reduceLeDiff, Bool.and_self,
      decide_true, eq_self_iff_true, ite_true, hx, hz, h.offset, h.mask, h.inv, h.scale, h.sb1t,
      h.sb1u, ext_zero]
    rfl
  · rfl
  · refine ⟨?_, ?_⟩
    · simp only [v_setV, ↓reduceIte, reduceCtorEq]
      change inner (encode x) ^^^ (xorPrefix (s.vg.v .v7) ^^^ splat 0x5b) = _
      rw [← inner_correct, BitVec.xor_comm (xorPrefix _), BitVec.xor_assoc]
    · a64_out

set_option maxHeartbeats 1000000 in
/-- AES-192 carries two words in the high half of v6. Its next two words
continue the XOR recurrence from the final word in v7. -/
theorem smear_correct (s : S) (a b c d : BitVec 32)
    (ha : vword (s.vg.v .v7) 2 = a) (hb : vword (s.vg.v .v7) 3 = b)
    (hc : s.vg.v .v6 = mkfour 0 0 c d) :
    ∃ s', execBlock I smear s = some (s', []) ∧
      s'.vg.v .v0 = mkfour a b (c ^^^ b) (d ^^^ (c ^^^ b)) ∧
      s'.vg.v .v6 = mkfour 0 0 (c ^^^ b) (d ^^^ (c ^^^ b)) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.v0, .v1, .v6] [] := by
  apply ex_of_eq
  · rw [execBlock_acc, smear]
    a64_run [vop, VArr.esize, VArr.map2, hc]
    rfl
  · rfl
  · refine ⟨?_, ?_, ?_⟩
    · simp only [v_setV, ↓reduceIte, reduceCtorEq, ← ha, ← hb, mkfour, vword, setLane, ofVWords, ofVBytes]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      interval_cases j <;> simp
    · simp only [v_setV, ↓reduceIte, ← hb, mkfour, vword, setLane, ofVWords, ofVBytes]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      interval_cases j <;> simp
    · a64_out

/-- The schedule consumes the most significant byte of v8 first. -/
def rcon (i : Nat) := rows[42]!.rotateLeft (8 * i)

/-- A key schedule invocation needs at most ten round constants (AES-128). -/
private theorem rcon_ok (i : Nat) (hi : i < 10) :
    ((0#128 ++ rcon i) >>> 120).extractLsb' 0 128 = encode ((aesRcon i).setWidth 128) ∧
    ((rcon i ++ rcon i) >>> 120).extractLsb' 0 128 = rcon (i + 1) := by
  interval_cases i <;> decide +kernel

/-- Four copies of one AES word. -/
def broadcast (w : BitVec 32) := mkfour w w w w

private theorem rotate_last (x : BitVec 128) :
    let w := vword (encode x) 3
    ((broadcast w ++ broadcast w) >>> 8).extractLsb' 0 128 =
      encode (broadcast (rotWord (vword x 3))) := by
  have rot (w : BitVec 32) :
      ((broadcast w ++ broadcast w) >>> 8).extractLsb' 0 128 = broadcast (rotWord w) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [broadcast, mkfour, rotWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_rotateRight]
    interval_cases j <;> simp
  simp only [rot]
  apply eq_of_byte_eq
  intro i hi
  change byte (broadcast (rotWord (rind.simd.lane32 (encode x) 3))) i =
    byte (encode (broadcast (rotWord (rind.simd.lane32 x 3)))) i
  simp (disch := omega) only [encode, broadcast, byte_ofVBytes, byte_mkfour, ite_self,
    wbyte_rotWord, wbyte_lane32]

private theorem sub_broadcast (w : BitVec 32) : subBytes (broadcast w) = broadcast (subWord w) := by
  apply eq_of_byte_eq
  intro i hi
  simp only [broadcast, byte_subBytes _ hi, byte_mkfour _ _ _ _ hi, ite_self,
    wbyte_subWord _ (show i % 4 < 4 by omega)]

private theorem xorPrefix_encode (x : BitVec 128) : xorPrefix (encode x) = encode (xorPrefix x) := by
  have shift (y : BitVec 128) (n : Nat) (hn : n = 32 ∨ n = 64) :
      encode (y <<< n) = encode y <<< n := by
    apply eq_of_byte_eq
    intro i hi
    have hm : n % 8 = 0 := by omega
    rw [encode, byte_ofVBytes _ hi, byte_shl _ _ hm hi, byte_shl _ _ hm hi]
    split
    · rfl
    · rw [encode, byte_ofVBytes _ (by omega)]
  simp only [xorPrefix, encode_xor, shift _ 32 (.inl rfl), shift _ 64 (.inr rfl)]

private theorem nextKey_rcon (key : BitVec 128) (w rc : BitVec 32) :
    broadcast w ^^^ xorPrefix (key ^^^ rc.setWidth 128) = nextKey key (w ^^^ rc) := by
  have extend (i : Nat) : byte (rc.setWidth 128) i = if i < 4 then wbyte rc i else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    split
    · simp [byte, wbyte, hj, show 8 * i + j < 32 by omega, show 8 * i + j < 128 by omega]
    · simp [byte, hj, BitVec.getLsbD_of_ge rc _ (by omega : 32 ≤ 8 * i + j)]
  rw [← nextKey_eq]
  apply eq_of_byte_eq
  intro i hi
  interval_cases i <;>
    simp (config := { decide := true }) [broadcast, xorPrefix, byte_xor, byte_shl, byte_ofLanes32,
      byte_mkfour, wbyte_xor, extend] <;> ac_rfl

private theorem start_ok (s : S) (x : BitVec 128) (i : Nat) (hi : i < 10)
    (hx : s.vg.v .v0 = encode x) (hr : s.vg.v .v8 = rcon i) :
    ∃ u, execBlock I startRound s = some (u, []) ∧
      u.vg.v .v0 = encode (broadcast (rotWord (vword x 3))) ∧ u.vg.v .v4 = 0 ∧
      u.vg.v .v7 = s.vg.v .v7 ^^^ encode ((aesRcon i).setWidth 128) ∧
      u.vg.v .v8 = rcon (i + 1) ∧ u.vg.mem = s.vg.mem ∧
      Frame s u [.v0, .v1, .v4, .v7, .v8] [] := by
  apply ex_of_eq
  · rw [execBlock_acc, startRound]
    a64_run [vop, VArr.esize, VArr.map2, hx, hr, show (ofVBytes fun _ => 0) = 0 by decide]
    rfl
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact rotate_last x
    · rfl
    · exact congrArg (s.vg.v .v7 ^^^ ·) (rcon_ok i hi).1
    · exact (rcon_ok i hi).2
    · a64_out

/-- A full round of the AES-128, AES-192 or AES-256 schedule, up to the
output permutation performed by the separate mangle helper. -/
theorem scheduleRound_correct (s : S) (x key : BitVec 128) (i : Nat) (hi : i < 10) (h : Tables s)
    (hx : s.vg.v .v0 = encode x) (hk : s.vg.v .v7 = encode key) (hr : s.vg.v .v8 = rcon i) :
    ∃ s', execBlock I scheduleRound s = some (s', []) ∧
      s'.vg.v .v0 = encode (nextKey key (subWord (rotWord (vword x 3)) ^^^ aesRcon i)) ∧ s'.vg.v .v7 = s'.vg.v .v0 ∧
      s'.vg.v .v8 = rcon (i + 1) ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v1, .v2, .v3, .v4, .v7, .v8] [] := by
  obtain ⟨u, hu, hv, hz, hk', hr', hm, hf⟩ := start_ok s x i hi hx hr
  have ht : Tables u := by
    constructor <;> rw [hf.v _ (by decide)]
    exacts [h.offset, h.mask, h.inv, h.scale, h.sb1t, h.sb1u]
  obtain ⟨v, he, hout, h7, hm', hf'⟩ := lowRound_correct u _ ht hv hz
  refine ⟨v, execBlock_append_of hu he, ?_, h7, (hf'.v .v8 (by decide)).trans hr',
    hm'.trans hm, (hf.mono (by simp) (by decide)).trans (hf'.mono (by simp) (by decide))⟩
  rw [hout, sub_broadcast, hk', hk, ← encode_xor, xorPrefix_encode, ← encode_xor, nextKey_rcon]

/-- In the second half of an AES-256 schedule step the caller duplicates
the final encoded word, with no rotation or round constant. -/
theorem schedule256_low_correct (s : S) (x key : BitVec 128) (h : Tables s)
    (hx : s.vg.v .v0 = broadcast (vword (encode x) 3)) (hz : s.vg.v .v4 = 0)
    (hk : s.vg.v .v7 = encode key) :
    ∃ s', execBlock I lowRound s = some (s', []) ∧
      s'.vg.v .v0 = encode (nextKey key (subWord (vword x 3))) ∧ s'.vg.v .v7 = s'.vg.v .v0 ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.v0, .v1, .v2, .v3, .v4, .v7] [] := by
  have dup : s.vg.v .v0 = encode (broadcast (vword x 3)) := by
    rw [hx]
    apply eq_of_byte_eq
    intro i hi
    change byte (broadcast (rind.simd.lane32 (encode x) 3)) i =
      byte (encode (broadcast (rind.simd.lane32 x 3))) i
    simp (disch := omega) only [encode, broadcast, byte_ofVBytes, byte_mkfour, ite_self, wbyte_lane32]
  obtain ⟨u, he, hout, h7, hm, hf⟩ := lowRound_correct s _ h dup hz
  refine ⟨u, he, ?_, h7, hm, hf⟩
  rw [hout, sub_broadcast, hk, xorPrefix_encode, ← encode_xor]
  exact congrArg encode (by simpa using nextKey_rcon key (subWord (vword x 3)) 0)

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.transform_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.transform_correct

/-- info: 'rind.aarch64.vpaes.smear_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.smear_correct

/-- info: 'rind.aarch64.vpaes.lowRound_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.lowRound_correct

/-- info: 'rind.aarch64.vpaes.scheduleRound_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.scheduleRound_correct

/-- info: 'rind.aarch64.vpaes.schedule256_low_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.schedule256_low_correct

/-- info: 'rind.aarch64.vpaes.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.constant_time
