module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.MixingSpec
public import Rind.X86_64.Simd
public import Rind.X86_64.Argon2Avx2Binding
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd VG.X86_64
namespace Rind.Argon2.Avx2

local notation "V" => BitVec 256

/-- A 256-bit vector's 128-bit half `j`. -/
def half (x : V) (j : Nat) : BitVec 128 := x.extractLsb' (128 * j) 128

/-- A 256-bit vector's 64-bit lane `i`. -/
def lane64x4 (x : V) (i : Nat) : BitVec 64 := x.extractLsb' (64 * i) 64

/-- The 256-bit vector of four 64-bit lanes, lane 0 lowest. -/
def ofLanes64x4 (f : Nat → BitVec 64) : V := f 3 ++ f 2 ++ f 1 ++ f 0

/-- A 256-bit vector's 32-bit lane `i`. -/
def lane32x8 (x : V) (i : Nat) : BitVec 32 := x.extractLsb' (32 * i) 32

theorem toNat_append' {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem lane64x4_ofLanes64x4 (f : Nat → BitVec 64) {k : Nat} (hk : k < 4) :
    lane64x4 (ofLanes64x4 f) k = f k := by
  have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt; have := (f 3).isLt
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp only [lane64x4, ofLanes64x4, BitVec.extractLsb'_toNat, toNat_append',
      Nat.shiftRight_eq_div_pow] <;> omega

/-- A 64-bit lane's value is its two 32-bit lanes'. -/
theorem toNat_lane64x4 (x : BitVec 256) {k : Nat} (hk : k < 4) :
    (lane64x4 x k).toNat = (lane32x8 x (2 * k)).toNat + (lane32x8 x (2 * k + 1)).toNat * 2 ^ 32 := by
  have := x.isLt
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp only [lane64x4, lane32x8, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;> omega

theorem lane32_half (x : BitVec 256) {j i : Nat} (hj : j < 2) (hi : i < 4) :
    lane32 (half x j) i = lane32x8 x (4 * j + i) := by
  have := x.isLt
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp only [lane32, half, lane32x8, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;> omega

/-- Each 64-bit lane's sum, wrapping. -/
def add64 (a b : BitVec 256) : BitVec 256 := ofLanes64x4 fun i => lane64x4 a i + lane64x4 b i

/-- The product of each 64-bit lane's low 32 bits, unsigned. -/
def mulu (a b : BitVec 256) : BitVec 256 :=
  ofLanes64x4 fun i => (lane32x8 a (2 * i)).setWidth 64 * (lane32x8 b (2 * i)).setWidth 64

def plus (x y : V) := ofLanes64x4 fun i => blaMka (lane64x4 x i) (lane64x4 y i)
def rot (x : V) (n : Nat) := ofLanes64x4 fun i => (lane64x4 x i).rotateRight n

/-- Four independent applications of the RFC's mixing function. -/
def mix4 (a b c d : V) :=
  let a := plus a b
  let d := rot (d ^^^ a) 32
  let c := plus c d
  let b := rot (b ^^^ c) 24
  let a := plus a b
  let d := rot (d ^^^ a) 16
  let c := plus c d
  (a, rot (b ^^^ c) 63, c, d)

def bin (op : VBinOp) (x y : V) : V :=
  op.sse.eval (half x 1) (half y 1) ++ op.sse.eval (half x 0) (half y 0)

def shuf (x : V) : V := shufDwords (half x 1) 177 ++ shufDwords (half x 0) 177
def shr (x : V) : V := XShiftOp.psrlq.eval (half x 1) 63 ++ XShiftOp.psrlq.eval (half x 0) 63

theorem xor_eq (x y : V) : bin .vpxor x y = x ^^^ y := by
  simp only [bin, VBinOp.sse, XBinOp.eval, half]
  bv_decide

theorem shuf_eq (x : V) : shuf x = rot x 32 := by
  simp only [shuf, shufDwords, dword, ofDwords, half, rot, ofLanes64x4, lane64x4]
  bv_decide

private theorem shift63 (x : BitVec 128) :
    XShiftOp.psrlq.eval x 63 = (qword x 1 >>> 63) ++ (qword x 0 >>> 63) := rfl

theorem shr_eq (x : V) : shr x ^^^ bin .vpaddq x x = rot x 63 := by
  simp only [shr, bin, VBinOp.sse, XBinOp.eval, shift63, half, qword, rot,
    ofLanes64x4, lane64x4]
  bv_decide

theorem shuf24 (x : V) : bin .vpshufb x mask24 = rot x 24 := by
  change bin .vpshufb x 0x0a09080f0e0d0c0b02010007060504030a09080f0e0d0c0b0201000706050403 = _
  simp only [bin, VBinOp.sse, XBinOp.eval, VG.X86_64.ofBytes, VG.X86_64.byte, half, rot,
    ofLanes64x4, lane64x4]
  bv_decide

theorem shuf16 (x : V) : bin .vpshufb x mask16 = rot x 16 := by
  change bin .vpshufb x 0x09080f0e0d0c0b0a010007060504030209080f0e0d0c0b0a0100070605040302 = _
  simp only [bin, VBinOp.sse, XBinOp.eval, VG.X86_64.ofBytes, VG.X86_64.byte, half, rot,
    ofLanes64x4, lane64x4]
  bv_decide

theorem add_eq (x y : V) : bin .vpaddq x y = add64 x y := by
  simp only [bin, VBinOp.sse, XBinOp.eval, half, qword, add64, ofLanes64x4, lane64x4]
  bv_decide

theorem mul_eq (x y : V) : bin .vpmuludq x y = mulu x y := by
  have words (a b c d : BitVec 64) : (a ++ b) ++ (c ++ d) = a ++ b ++ c ++ d := by
    bv_decide
  have dw (x : V) (j i : Nat) (hj : j < 2) (hi : i < 4) :
      dword (half x j) i = lane32x8 x (4 * j + i) := lane32_half x hj hi
  simp (disch := decide) only [bin, VBinOp.sse, XBinOp.eval, dw, words, mulu, ofLanes64x4]

private theorem low32 (x : BitVec 256) (i : Nat) (hi : i < 4) :
    lane32x8 x (2 * i) = (lane64x4 x i).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat_lane64x4 _ hi]
  have := (lane32x8 x (2 * i)).isLt
  omega

private theorem lanes_eq (f g : Nat → BitVec 64) (h : ∀ i, i < 4 → f i = g i) :
    ofLanes64x4 f = ofLanes64x4 g := by
  simp only [ofLanes64x4, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem blamka (x y : V) :
    bin .vpaddq (bin .vpaddq (bin .vpmuludq x y) (bin .vpmuludq x y)) (bin .vpaddq x y) =
      plus x y := by
  simp only [add_eq, mul_eq, add64, mulu, plus]
  apply lanes_eq
  intro i hi
  simp only [lane64x4_ofLanes64x4 _ hi, low32 _ i hi, blaMka]
  rw [← BitVec.mul_two, BitVec.add_comm]
  rfl

end Rind.Argon2.Avx2
