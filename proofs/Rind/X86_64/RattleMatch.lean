-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module
public import Rind.X86_64.Rattle
public import Rind.X86_64.VaesRound
public import VerifiedGarbage.TCB.X86_64.Isa
@[expose] public section

/-!
# Rind's IFMA and VAES models match Rattle's

For every unmasked VEX and EVEX form of `vpmadd52luq`, `vpmadd52huq`,
`vaesenc` and `vaesenclast` in Rind's x86_64 model, the destination register
after the instruction holds what Rattle computes from the old destination and
the sources, for all their values. A memory form takes the value Rind's model
loads.

Rind treats Rattle as LLM-generated and unaudited, so this is a second reading of the
manual, not a grounding: no proof mark may rest on it. Left out are masking and
broadcast, the legacy SSE `aesenc` and `aesenclast`, how memory is read,
the cleared bits above the operand, encoding, faults and timing.

The docstrings of `vpmadd52` and `aes` quote Rattle under the licence above.
-/

namespace rind.x86_64.rattle

open Rattle.X86 (Bits)
open Rattle.X86.Insn (Half AesRound zipLanes zipLanes3 product52)
open VG.X86_64 (State XReg HReg VReg MemOp exec lane256 madd52)

/-! ## Rattle's instructions, without its machine -/

/-- Rattle's `vpmadd52` on whole registers: its arm's lane function, over the
`zipLanes3` that `runTernary` applies at `.b64`, whose lanes are 64 bits.

```lean
  | .vpmadd52 half v =>
    runTernary .b64 v fun old a b => old + Bits.zext 64 ((product52 a b).lane 52 half.index)
```

```lean
/-- `f` takes a lane of the old destination and of each source. -/
def runTernary (lane : Size) (v : Packed VecSource)
    (f : (old left right : Bits lane.bits) → Bits lane.bits) : Sem Unit :=
  (v.operands id lane).run Shape.faultSuppression fun _ => zipLanes3 lane.bits f
```
-/
def vpmadd52 {n : Nat} (half : Half) (old left right : Bits n) : Bits n :=
  zipLanes3 64 (fun old a b => old + Bits.zext 64 ((product52 a b).lane 52 half.index)) old left right

/-- Rattle's AES rounds on whole registers: its arm's block function, over the
`zipLanes` that `runBlocks` applies.

```lean
  | .aes round v => v.runBlocks fun state key => round.apply state ^^^ key
```

```lean
/-- Each 128-bit block is computed on its own. -/
def Unmasked.runBlocks (v : Unmasked) (f : (left right : Bits 128) → Bits 128) : Sem Unit :=
  v.operands.run Shape.faultSuppression fun _ _ left right => zipLanes 128 f left right
```
-/
def aes {n : Nat} (round : AesRound) (left right : Bits n) : Bits n :=
  zipLanes 128 (fun state key => round.apply state ^^^ key) left right

/-! ## Lanes -/

private theorem testBit_lanes {w : Nat} (hw : 0 < w) (xs : List (Bits w)) (i : Nat) :
    (xs.foldr (fun x v => Bits.toNat x + 2 ^ w * v) 0).testBit i = (xs.getD (i / w) 0#w).getLsbD (i % w) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ x.isLt]
    split
    next h => rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
    next h =>
      have h : w ≤ i := Nat.le_of_not_lt h
      rw [ih, Nat.div_eq_sub_div hw h, Nat.mod_eq_sub_mod h, List.getD_cons_succ]

private theorem getLsbD_ofLanes {n w : Nat} (hw : 0 < w) (hn : w ∣ n) (f : Nat → Bits w) {i : Nat} (hi : i < n) :
    (Bits.ofLanes n w f).getLsbD i = (f (i / w)).getLsbD (i % w) := by
  have : i / w < n / w := Nat.div_lt_div_of_lt_of_dvd hn hi
  rw [Bits.ofLanes, Bits.ofList, BitVec.getLsbD_ofNat, testBit_lanes hw]
  simp [hi, this]

private theorem lane_eq {n : Nat} (x : Bits n) (w i : Nat) : x.lane w i = x.extractLsb' (w * i) w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [Bits.lane, Bits.slice, Bits.zext, hj]

/-- Lanes of 64 bits in blocks of 128. -/
private theorem zipLanes3_blocks {n : Nat} (hn : 128 ∣ n) (f : Bits 64 → Bits 64 → Bits 64 → Bits 64)
    (x y z : Bits n) :
    zipLanes3 64 f x y z =
      Bits.ofLanes n 128 fun i => zipLanes3 64 f (x.lane 128 i) (y.lane 128 i) (z.lane 128 i) := by
  have quad (v : Bits n) (i : Nat) :
      (v.lane 128 (i / 128)).lane 64 (i % 128 / 64) = v.lane 64 (i / 64) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [lane_eq, BitVec.getLsbD_extractLsb', hj, show 64 * (i % 128 / 64) + j < 128 by omega,
      decide_true, Bool.true_and]
    congr 1
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_ofLanes (by decide) hn _ hi]
  simp only [zipLanes3]
  rw [getLsbD_ofLanes (by decide) (Nat.dvd_trans (by decide) hn) _ hi,
    getLsbD_ofLanes (by decide) (by decide) _ (Nat.mod_lt _ (by decide))]
  simp only [quad, show i % 128 % 64 = i % 64 by omega]

private theorem ofLanes_128 (f : Nat → Bits 128) : Bits.ofLanes 128 128 f = f 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_ofLanes (by decide) (by decide) _ hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]

private theorem ofLanes_pair {w : Nat} (hw : 0 < w) (f : Nat → Bits w) :
    Bits.ofLanes (w + w) w f = f 1 ++ f 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_ofLanes hw ⟨2, by omega⟩ _ hi, BitVec.getLsbD_append]
  split
  next h => rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  next h =>
    have h : w ≤ i := Nat.le_of_not_lt h
    have hs : i - w < w := by omega
    rw [Nat.div_eq_sub_div hw h, Nat.mod_eq_sub_mod h, Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs]

private theorem ofLanes_512 (f : Nat → Bits 128) :
    Bits.ofLanes 512 128 f = (f 3 ++ f 2) ++ (f 1 ++ f 0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_ofLanes (by decide) (by decide) _ hi]
  simp only [BitVec.getLsbD_append]
  split
  · split
    · rw [show i / 128 = 0 by omega, show i % 128 = i by omega]
    · rw [show i / 128 = 1 by omega, show i % 128 = i - 128 by omega]
  · split
    · rw [show i / 128 = 2 by omega, show i % 128 = i - 256 by omega]
    · rw [show i / 128 = 3 by omega, show i % 128 = i - 256 - 128 by omega]

/-! ## One 128-bit block -/

/-- Which half of the product Rind's `hi` selects. -/
def half (hi : Bool) : Half := if hi then .high else .low

private theorem quad_eq (hi : Bool) (d a b : BitVec 64) :
    d + (if hi then ((a.extractLsb' 0 52).setWidth 128 * (b.extractLsb' 0 52).setWidth 128).extractLsb' 52 52
      else ((a.extractLsb' 0 52).setWidth 128 * (b.extractLsb' 0 52).setWidth 128).extractLsb' 0 52).setWidth 64 =
    d + Bits.zext 64 ((product52 a b).lane 52 (half hi).index) := by
  have product : product52 a b =
      ((a.extractLsb' 0 52).setWidth 128 * (b.extractLsb' 0 52).setWidth 128).setWidth 104 := by
    have low (x : BitVec 64) :
        ((x.extractLsb' 0 52).setWidth 128).setWidth 104 = (x.setWidth 52).setWidth 104 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp [hj]
    rw [BitVec.setWidth_mul _ _ (by decide), low, low]
    rfl
  rw [product]
  congr 1
  simp only [lane_eq, Bits.zext]
  generalize (a.extractLsb' 0 52).setWidth 128 * (b.extractLsb' 0 52).setWidth 128 = p
  congr 1
  cases hi <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [half, Half.index, hj]
    omega

private theorem madd52_block (hi : Bool) (d a b : BitVec 128) :
    madd52 hi d a b = vpmadd52 (n := 128) (half hi) d a b := by
  have lane (x : BitVec 128) (i : Nat) : Bits.lane (n := 128) x 64 i = VG.X86_64.qword x i := lane_eq x 64 i
  have quad (i : Nat) := quad_eq hi (VG.X86_64.qword d i) (VG.X86_64.qword a i) (VG.X86_64.qword b i)
  rw [vpmadd52, zipLanes3, ofLanes_pair (w := 64) (by decide)]
  simp only [lane]
  exact congrArg₂ (· ++ ·) (quad 1) (quad 0)

private theorem byte_lane (x : BitVec 128) (i : Nat) : Bits.lane (n := 128) x 8 i = vale.byte x i := lane_eq x 8 i

private theorem byte_ofLanes (f : Nat → Bits 8) {i : Nat} (hi : i < 16) :
    vale.byte (Bits.ofLanes 128 8 f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [vale.getLsbD_byte _ _ hj, getLsbD_ofLanes (by decide) (by decide) _ (by omega)]
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

/-- Rattle's S-box, as its `subBytes` applies it to a byte. -/
private def sbox (b : BitVec 8) : BitVec 8 :=
  Rattle.X86.Insn.xorLeftRotations [0, 1, 2, 3, 4] (Rattle.X86.Insn.Aes.inverse b) ^^^ 0x63#8

private def all (p : BitVec 8 → Bool) : Bool := (List.range 256).all fun i => p (BitVec.ofNat 8 i)

private theorem of_all {p : BitVec 8 → Bool} (h : all p = true) (b : BitVec 8) : p b = true := by
  have := List.all_eq_true.mp h b.toNat (List.mem_range.mpr b.isLt)
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using this

set_option maxRecDepth 10000 in
private theorem sbox_table : all (fun b => sbox b == vale.sboxTree b) = true := by decide +kernel

private theorem sbox_agrees (b : BitVec 8) : sbox b = vale.sbox b := by
  rw [vale.sbox_eq_tree]
  exact eq_of_beq (of_all sbox_table b)

set_option maxRecDepth 10000 in
private theorem mul_table : all (fun b => Rattle.X86.Insn.Aes.mul 1#8 b == b &&
    Rattle.X86.Insn.Aes.mul 2#8 b == vale.xtime b &&
    Rattle.X86.Insn.Aes.mul 3#8 b == vale.xtime b ^^^ b) = true := by decide +kernel

private theorem mul_agrees (b : BitVec 8) : Rattle.X86.Insn.Aes.mul 1#8 b = b ∧
    Rattle.X86.Insn.Aes.mul 2#8 b = vale.xtime b ∧ Rattle.X86.Insn.Aes.mul 3#8 b = vale.xtime b ^^^ b := by
  have := of_all mul_table b
  simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using this

/-- Rattle shifts rows after substituting bytes, and Vale before. -/
private theorem shift_sub (x : BitVec 128) :
    Rattle.X86.Insn.Aes.shiftRows (Rattle.X86.Insn.Aes.subBytes (n := 128) x) =
      vale.subBytes (vale.shiftRows x) := by
  apply vale.eq_of_byte_eq
  intro i hi
  rw [Rattle.X86.Insn.Aes.shiftRows, Rattle.X86.Insn.Aes.turnRows, byte_ofLanes _ hi, byte_lane,
    Rattle.X86.Insn.Aes.subBytes, Rattle.X86.Insn.mapLanes, byte_ofLanes _ (Nat.mod_lt _ (by decide)),
    byte_lane, vale.byte_subBytes _ hi, vale.byte_shiftRows _ hi]
  refine (sbox_agrees _).trans ?_
  congr 2
  omega

/-- Byte `j` of a column rotated right by `k` bytes. -/
private theorem rotate_byte (x : BitVec 128) (q : Nat) {j k : Nat} (hj : j < 4) (hk : k < 4) :
    Bits.lane (Rattle.X86.Insn.rotateRight (8 * k) (Bits.lane (n := 128) x 32 q)) 8 j =
      vale.byte x (q * 4 + (j + k) % 4) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [lane_eq, Rattle.X86.Insn.rotateRight, Rattle.X86.Insn.ShiftOp.apply, vale.getLsbD_byte _ _ hb,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hb,
    decide_true, Bool.true_and]
  by_cases h : j + k < 4
  · simp only [show 8 * k % 32 + (8 * j + b) < 32 by omega, show 8 * j + b < 32 - 8 * k % 32 by omega,
      decide_true, Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
    congr 1
    omega
  · simp only [show ¬ 8 * k % 32 + (8 * j + b) < 32 by omega, show ¬ 8 * j + b < 32 - 8 * k % 32 by omega,
      show 8 * j + b < 32 by omega, show 8 * j + b - (32 - 8 * k % 32) < 32 by omega,
      decide_true, decide_false, Bool.true_and, Bool.not_false, Bool.false_and, Bool.false_or]
    congr 1
    omega

private theorem mix_agrees (x : BitVec 128) : Rattle.X86.Insn.Aes.mixColumns x = vale.mixColumns x := by
  have byte_mapLanes (f : Bits 8 → Bits 8) (c : Bits 32) {j : Nat} (hj : j < 4) :
      Bits.lane (Rattle.X86.Insn.mapLanes 8 f c) 8 j = f (c.lane 8 j) := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [lane_eq, BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and, Rattle.X86.Insn.mapLanes,
      getLsbD_ofLanes (by decide) (by decide) _ (by omega), show (8 * j + b) / 8 = j by omega,
      show (8 * j + b) % 8 = b by omega]
  have byte_xor (y z : Bits 32) (j : Nat) : Bits.lane (y ^^^ z) 8 j = y.lane 8 j ^^^ z.lane 8 j := by
    simp only [lane_eq, BitVec.extractLsb'_xor]
  apply vale.eq_of_byte_eq
  intro i hi
  have column : vale.byte (Rattle.X86.Insn.Aes.mixColumns x) i =
      Bits.lane (Rattle.X86.Insn.Aes.circulant [2#8, 3#8, 1#8, 1#8] (Bits.lane (n := 128) x 32 (i / 4))) 8 (i % 4) := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [vale.getLsbD_byte _ _ hb, Rattle.X86.Insn.Aes.mixColumns, Rattle.X86.Insn.mapLanes,
      getLsbD_ofLanes (by decide) (by decide) _ (by omega), lane_eq (w := 8), BitVec.getLsbD_extractLsb',
      decide_eq_true hb, Bool.true_and, show (8 * i + b) / 32 = i / 4 by omega,
      show (8 * i + b) % 32 = 8 * (i % 4) + b by omega]
  have hj : i % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [column, vale.mixColumns_eq, vale.fips197MixColumns, vale.byte_ofBytes _ hi]
  simp only [Rattle.X86.Insn.Aes.circulant, Rattle.X86.Insn.xorAll, List.zipIdx_cons, List.zipIdx_nil,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, BitVec.zero_xor, byte_xor,
    byte_mapLanes _ _ hj, Nat.zero_add, Nat.reduceAdd]
  rw [rotate_byte x _ hj (by decide), rotate_byte x _ hj (by decide), rotate_byte x _ hj (by decide),
    rotate_byte x _ hj (by decide)]
  simp only [mul_agrees, BitVec.xor_assoc]

/-- Which of Rattle's rounds a final round, or a middle one, is. -/
def round (last : Bool) : AesRound := if last then .aesenclast else .aesenc

/-- Rind's 128-bit model of the same round. -/
def sseRound (last : Bool) : VG.X86_64.XBinOp := if last then .aesenclast else .aesenc

private theorem aes_block (last : Bool) (x k : BitVec 128) :
    (sseRound last).eval x k = AesRound.apply x (round last) ^^^ k := by
  cases last
  · change VG.X86_64.XBinOp.eval .aesenc x k = Rattle.X86.Insn.Aes.mixColumns _ ^^^ k
    rw [vaes.aesenc_eq, shift_sub, mix_agrees]
  · change VG.X86_64.XBinOp.eval .aesenclast x k = Rattle.X86.Insn.Aes.shiftRows _ ^^^ k
    rw [vaes.aesenclast_eq, shift_sub]

/-! ## Whole registers -/

private theorem vpmadd52_lanes {n : Nat} (hn : 128 ∣ n) (hi : Bool) (d a b : Bits n) :
    vpmadd52 (half hi) d a b =
      Bits.ofLanes n 128 fun i => madd52 hi (d.lane 128 i) (a.lane 128 i) (b.lane 128 i) := by
  rw [vpmadd52, zipLanes3_blocks hn]
  simp only [madd52_block]
  rfl

private theorem aes_lanes {n : Nat} (last : Bool) (a b : Bits n) :
    aes (round last) a b =
      Bits.ofLanes n 128 fun i => (sseRound last).eval (a.lane 128 i) (b.lane 128 i) := by
  simp only [aes_block]
  rfl

/-- The 512 bits of any of the thirty-two `zmm` registers. -/
def vzmm (s : State) : VReg → BitVec 512
  | .lo r => s.zmm r
  | .hi r => s.zmmHiH r ++ s.ymmH r

private theorem lane_xmm (x : BitVec 128) : Bits.lane (n := 128) x 128 0 = x := by
  rw [lane_eq]; exact BitVec.extractLsb'_eq_self

private theorem lane_append (hi lo : BitVec 128) :
    Bits.lane (n := 256) (hi ++ lo) 128 0 = lo ∧ Bits.lane (n := 256) (hi ++ lo) 128 1 = hi := by
  simp only [lane_eq]
  exact ⟨BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left⟩

private theorem lane_ymm (s : State) (r : XReg) :
    Bits.lane (n := 256) (s.ymm r) 128 0 = s.lane r 0 ∧ Bits.lane (n := 256) (s.ymm r) 128 1 = s.lane r 1 :=
  lane_append _ _

private theorem lane_512 (hi lo : BitVec 256) (i : Nat) (h : i < 4) :
    Bits.lane (n := 512) (hi ++ lo) 128 i =
      if i < 2 then lo.extractLsb' (128 * i) 128 else hi.extractLsb' (128 * (i - 2)) 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [lane_eq, BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, BitVec.getLsbD_append]
  split
  · rw [ite_eq_left (by omega), BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]
  · rw [ite_eq_right (by omega), BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and,
      show 128 * i + j - 256 = 128 * (i - 2) + j by omega]

private theorem lane_zmm (s : State) (r : XReg) (i : Nat) (h : i < 4) :
    Bits.lane (n := 512) (s.zmm r) 128 i = s.zlane r i := by
  rw [State.zmm, lane_512 _ _ _ h, State.zlane]
  split
  next h =>
    rw [← lane_eq (n := 256)]
    interval_cases i
    · exact (lane_ymm s r).1
    · exact (lane_ymm s r).2
  next => rfl

private theorem lane_vzmm (s : State) (r : VReg) (i : Nat) (h : i < 4) :
    Bits.lane (n := 512) (vzmm s r) 128 i = s.vz r i := by
  cases r with
  | lo r => exact lane_zmm s r i h
  | hi r => exact lane_512 _ _ _ h

private theorem lane_load (v : BitVec 256) (i : Nat) :
    Bits.lane (n := 256) v 128 i = v.extractLsb' (128 * i) 128 := lane_eq _ _ _

private theorem vy_setVy (s : State) (r : VReg) (v : BitVec 256) : (s.setVy r v).vy r = v := by
  cases r with
  | lo r =>
    simp only [State.setVy, State.vy, State.ymm, State.setV, ite_true]
    exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide) |>.trans BitVec.extractLsb'_eq_self
  | hi r => simp [State.setVy, State.vy]

private theorem vzmm_setVz (s : State) (r : VReg) (l0 l1 l2 l3 : BitVec 128) :
    vzmm (s.setVz r l0 l1 l2 l3) r = (l3 ++ l2) ++ (l1 ++ l0) := by
  cases r <;> simp [State.setVz, State.setZ, State.setZH, vzmm, State.zmm, State.ymm]

/-! ## `vpmadd52luq` and `vpmadd52huq` -/

/-- Rind's register form on `xmm0`-`xmm15` or `ymm0`-`ymm15`. -/
def vpmadd52Op (hi : Bool) : VG.X86_64.VLen → XReg → XReg → XReg → VG.X86_64.VOp :=
  if hi then .vpmadd52huq else .vpmadd52luq

theorem vpmadd52_xmm (hi : Bool) (d a b : XReg) (s : State) :
    (exec (.vop (vpmadd52Op hi .l128 d a b)) s).map (·.xmm d) =
      some (vpmadd52 (n := 128) (half hi) (s.xmm d) (s.xmm a) (s.xmm b)) := by
  rw [← madd52_block]
  cases hi <;> simp [vpmadd52Op, exec, VG.X86_64.VOp.exec, State.setV, State.lane]

theorem vpmadd52_ymm (hi : Bool) (d a b : XReg) (s : State) :
    (exec (.vop (vpmadd52Op hi .l256 d a b)) s).map (·.ymm d) =
      some (vpmadd52 (n := 256) (half hi) (s.ymm d) (s.ymm a) (s.ymm b)) := by
  rw [vpmadd52_lanes (by decide), ofLanes_pair (w := 128) (by decide)]
  simp only [lane_ymm]
  cases hi <;> simp [vpmadd52Op, exec, VG.X86_64.VOp.exec, State.setV, State.ymm]

theorem vpmadd52_ymm_load (hi : Bool) (d a : XReg) (m : MemOp) (s : State) (v : BitVec 256)
    (load : s.load256 (s.ea m) = some v) :
    (exec (.vpmadd52Load hi d a m) s).map (·.ymm d) =
      some (vpmadd52 (n := 256) (half hi) (s.ymm d) (s.ymm a) v) := by
  rw [vpmadd52_lanes (by decide), ofLanes_pair (w := 128) (by decide)]
  simp only [lane_ymm, lane_load v]
  simp [exec, load, State.setV, State.ymm]

theorem vpmadd52_vy (hi : Bool) (d a b : VReg) (s : State) :
    (exec (.eop (.vpmadd52 hi d a b)) s).map (·.vy d) =
      some (vpmadd52 (n := 256) (half hi) (s.vy d) (s.vy a) (s.vy b)) := by
  rw [vpmadd52_lanes (by decide), ofLanes_pair (w := 128) (by decide)]
  simp only [lane_load, exec, VG.X86_64.EOp.exec, Option.map_some, vy_setVy, lane256]

theorem vpmadd52_vy_load (hi : Bool) (d a : VReg) (m : MemOp) (s : State) (v : BitVec 256)
    (load : s.load256 (s.ea m) = some v) :
    (exec (.evMadd52Load hi d a m) s).map (·.vy d) =
      some (vpmadd52 (n := 256) (half hi) (s.vy d) (s.vy a) v) := by
  rw [vpmadd52_lanes (by decide), ofLanes_pair (w := 128) (by decide)]
  simp only [lane_load, exec, load, Option.map_some, vy_setVy, lane256]

theorem vpmadd52_zmm (hi : Bool) (d a b : XReg) (s : State) :
    (exec (.zop (.vpmadd52 hi d a b)) s).map (·.zmm d) =
      some (vpmadd52 (n := 512) (half hi) (s.zmm d) (s.zmm a) (s.zmm b)) := by
  rw [vpmadd52_lanes (by decide), ofLanes_512]
  simp (disch := decide) only [lane_zmm]
  simp [exec, VG.X86_64.ZOp.exec, State.setZ, State.zmm, State.ymm]

theorem vpmadd52_vz (hi : Bool) (d a b : VReg) (s : State) :
    (exec (.e5op (.vpmadd52 hi d a b)) s).map (vzmm · d) =
      some (vpmadd52 (n := 512) (half hi) (vzmm s d) (vzmm s a) (vzmm s b)) := by
  rw [vpmadd52_lanes (by decide), ofLanes_512]
  simp (disch := decide) only [lane_vzmm]
  simp only [exec, VG.X86_64.E5Op.exec, Option.map_some, vzmm_setVz]

/-! ## `vaesenc` and `vaesenclast` -/

/-- Rind's `xmm` and `ymm` operation. -/
def vexRound (last : Bool) : VG.X86_64.VBinOp := if last then .vaesenclast else .vaesenc

/-- Rind's `zmm` operation with its key in `zmm0`-`zmm15`. -/
def zmmRound (last : Bool) : VG.X86_64.ZBinOp := if last then .vaesenclast else .vaesenc

/-- Rind's `zmm` operation with its key in `zmm16`-`zmm31`. -/
def zmmKeyRound (last : Bool) : VG.X86_64.ZKeyOp := if last then .vaesenclast else .vaesenc

private theorem vex_sse (last : Bool) : (vexRound last).sse = sseRound last := by cases last <;> rfl
private theorem zmm_sse (last : Bool) : (zmmRound last).sse = sseRound last := by cases last <;> rfl
private theorem zmmKey_sse (last : Bool) : (zmmKeyRound last).sse = sseRound last := by cases last <;> rfl

theorem vaes_xmm (last : Bool) (d a k : XReg) (s : State) :
    (exec (.vop (.vbin (vexRound last) .l128 d a k)) s).map (·.xmm d) =
      some (aes (n := 128) (round last) (s.xmm a) (s.xmm k)) := by
  rw [aes_lanes, ofLanes_128, lane_xmm, lane_xmm]
  simp [exec, VG.X86_64.VOp.exec, vex_sse, State.setV, State.lane]

theorem vaes_xmm_load (last : Bool) (d a : XReg) (m : MemOp) (s : State) (k : BitVec 128)
    (load : s.load128 (s.ea m) = some k) :
    (exec (.vbinLoad (vexRound last) .l128 d a m) s).map (·.xmm d) =
      some (aes (n := 128) (round last) (s.xmm a) k) := by
  rw [aes_lanes, ofLanes_128, lane_xmm, lane_xmm]
  simp [exec, load, vex_sse, State.setV, State.lane]

theorem vaes_ymm (last : Bool) (d a k : XReg) (s : State) :
    (exec (.vop (.vbin (vexRound last) .l256 d a k)) s).map (·.ymm d) =
      some (aes (n := 256) (round last) (s.ymm a) (s.ymm k)) := by
  rw [aes_lanes, ofLanes_pair (w := 128) (by decide)]
  simp only [lane_ymm]
  simp [exec, VG.X86_64.VOp.exec, vex_sse, State.setV, State.ymm]

theorem vaes_ymm_load (last : Bool) (d a : XReg) (m : MemOp) (s : State) (k : BitVec 256)
    (load : s.load256 (s.ea m) = some k) :
    (exec (.vbinLoad (vexRound last) .l256 d a m) s).map (·.ymm d) =
      some (aes (n := 256) (round last) (s.ymm a) k) := by
  rw [aes_lanes, ofLanes_pair (w := 128) (by decide)]
  simp only [lane_ymm, lane_load k]
  simp [exec, load, vex_sse, State.setV, State.ymm]

theorem vaes_zmm (last : Bool) (d a k : XReg) (s : State) :
    (exec (.zop (.zbin (zmmRound last) d a k)) s).map (·.zmm d) =
      some (aes (n := 512) (round last) (s.zmm a) (s.zmm k)) := by
  rw [aes_lanes, ofLanes_512]
  simp (disch := decide) only [lane_zmm]
  simp [exec, VG.X86_64.ZOp.exec, zmm_sse, State.setZ, State.zmm, State.ymm]

theorem vaes_zmm_high_key (last : Bool) (d a : XReg) (k : HReg) (s : State) :
    (exec (.zop (.zbinH (zmmKeyRound last) d a k)) s).map (·.zmm d) =
      some (aes (n := 512) (round last) (s.zmm a) (vzmm s (.hi k))) := by
  rw [aes_lanes, ofLanes_512]
  simp (disch := decide) only [lane_zmm, lane_vzmm]
  simp [exec, VG.X86_64.ZOp.exec, zmmKey_sse, State.setZ, State.zmm, State.ymm, State.vz]

end rind.x86_64.rattle

/-- info: 'rind.x86_64.rattle.vpmadd52_vz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rattle.vpmadd52_vz

/-- info: 'rind.x86_64.rattle.vaes_zmm_high_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rattle.vaes_zmm_high_key
