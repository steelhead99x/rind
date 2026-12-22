module
public import Rind.Aarch64.AesGcm8x192Ops
public import Rind.Aarch64.GhashNeonLayout
@[expose] public section

open VG VG.AArch64 rind.simd rind.vale Polynomial

namespace rind.aarch64.ghashNeon

/-! A NEON PMULL on bytes produces eight 16-bit products. The eight
rotations cover all 64 pairs of input bytes. Prove the convolution once
in (ℤ/2)[X], then compare the shuffles byte by byte, leaving each
`polyMul8` intact. -/

private theorem poly_shift {n m : Nat} (x : BitVec n) (k : Nat) (hk : n + k ≤ m) :
    toPoly (x.setWidth m <<< k) = X ^ k * toPoly x := by
  ext j
  simp only [coeff_toPoly, coeff_X_pow_mul', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h : k ≤ j
  · by_cases hj : j < m
    · simp [h, hj, show ¬ j < k by omega, show j - k < m by omega]
    · rw [BitVec.getLsbD_of_ge x (j - k) (by omega)]; simp [h, hj]
  · simp [h, show j < k by omega]

private theorem poly_byte (a b : BitVec 8) :
    toPoly (polyMul8 a b) = toPoly a * toPoly b := by
  have aux (n : Nat) (hn : n ≤ 8) :
      toPoly ((List.range n).foldl
        (fun acc i => if a.getLsbD i then acc ^^^ (b.setWidth 16 <<< i) else acc) 0#16) =
        (∑ i ∈ Finset.range n, if a.getLsbD i then X ^ i else 0) * toPoly b := by
    induction n with
    | zero => simp [toPoly_zero']
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, add_mul]
      by_cases ha : a.getLsbD n <;> simp [ha, toPoly_xor, ih (by omega),
        poly_shift (m := 16) b n (by omega)]
  exact aux 8 le_rfl

private def xor8 {n : Nat} (f : Nat → BitVec n) :=
  f 0 ^^^ f 1 ^^^ f 2 ^^^ f 3 ^^^ f 4 ^^^ f 5 ^^^ f 6 ^^^ f 7

private theorem poly_xor8 {n : Nat} (f : Nat → BitVec n) :
    toPoly (xor8 f) = ∑ i ∈ Finset.range 8, toPoly (f i) := by
  simp [xor8, toPoly_xor, Finset.sum_range_succ]

private theorem poly_lo (x : BitVec 128) :
    toPoly (lo x) = ∑ i ∈ Finset.range 8, X ^ (8 * i) * toPoly (byte x i) := by
  have decomp : lo x = xor8 fun i => (byte x i).setWidth 64 <<< (8 * i) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [lo, byte, xor8, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    interval_cases k <;> simp
  rw [decomp, poly_xor8]
  refine Finset.sum_congr rfl fun i hi => poly_shift _ _ ?_
  simp at hi; omega

/-- Each product of bytes i and j contributes at byte i + j. -/
private def convolution (h x : BitVec 128) :=
  xor8 fun i => xor8 fun j =>
    (polyMul8 (byte h i) (byte x j)).setWidth 128 <<< (8 * (i + j))

private theorem convolution_eq (h x : BitVec 128) :
    convolution h x = clmul (lo h) (lo x) := by
  apply toPoly_inj
  rw [toPoly_clmul, poly_lo, poly_lo, Finset.sum_mul, convolution, poly_xor8]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [poly_xor8, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  rw [poly_shift _ _ (by omega), poly_byte, Nat.mul_add, pow_add]
  ac_rfl

/-- Byte rotation of the low doubleword, clearing the upper one. -/
def rot (x : BitVec 128) (n : Nat) : BitVec 128 :=
  (((x.setWidth 64 ++ x.setWidth 64).extractLsb' (8 * n) 64).setWidth 128)

/-- PMULL of the low eight bytes. -/
def pmull (x y : BitVec 128) :=
  ofVHalves fun e => polyMul8 (vbyte x e) (vbyte y e)

/-- Moving the products from wrapped indices down eight bytes corrects
their offset. The final EXT moves every product up by the rotation. -/
def fold (x : BitVec 128) (mask : BitVec 64) (n : Nat) :=
  let u := hi x &&& mask
  let y := u ++ (lo x ^^^ hi x ^^^ u)
  ((y ++ y) >>> (8 * n)).extractLsb' 0 128

/-- The straight-line product, grouped by byte rotation. -/
def foldedProduct (h x : BitVec 128) :=
  let p := fun i => pmull (rot h i) x ^^^ pmull h (rot x i)
  let p1 := fold (p 1) (lo mask12) 15
  let p2 := fold (p 2) (hi mask12) 14
  let p3 := fold (p 3) (lo mask34) 13
  let p4 := fold (pmull h (rot x 4)) (hi mask34) 12
  pmull h x ^^^ (p1 ^^^ p2) ^^^ (p3 ^^^ p4)

private def part (x : BitVec 16) (i : Nat) : BitVec 8 := x.extractLsb' (8 * i) 8

private theorem byte_pmull (x y : BitVec 128) {i : Nat} (hi : i < 16) :
    byte (pmull x y) i = part (polyMul8 (byte x (i / 2)) (byte y (i / 2))) (i % 2) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_byte _ _ hk, pmull, ofVHalves, BitVec.getLsbD_append, part,
    BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, gcm8x192.vbyte_eq]
  interval_cases i <;> interval_cases k <;> simp

private theorem byte_rot (x : BitVec 128) {n i : Nat} (hn : n < 8) (hi : i < 8) :
    byte (rot x n) i = byte x ((i + n) % 8) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_byte _ _ hk, rot, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, show 8 * i + k < 128 by omega, show 8 * i + k < 64 by omega,
    decide_true, Bool.true_and]
  split
  · simp only [show 8 * n + (8 * i + k) < 64 by omega, decide_true, Bool.true_and]
    congr 1; omega
  · simp only [show 8 * n + (8 * i + k) - 64 < 64 by omega, decide_true, Bool.true_and]
    congr 1; omega

private theorem byte_term (x : BitVec 16) (n : Nat) {i : Nat} (hi : i < 16) :
    byte (x.setWidth 128 <<< (8 * n)) i =
      if i < n ∨ n + 2 ≤ i then 0 else part x (i - n) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_byte _ _ hk, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    show 8 * i + k < 128 by omega, decide_true, Bool.true_and]
  split_ifs with h
  · by_cases hlt : i < n
    · simp [show 8 * i + k < 8 * n by omega]
    · simp [show ¬ 8 * i + k < 8 * n by omega, BitVec.getLsbD_of_ge x _ (by omega :
        16 ≤ 8 * i + k - 8 * n)]
  · simp only [show ¬ 8 * i + k < 8 * n by omega, decide_false, Bool.not_false, Bool.true_and,
      show 8 * i + k - 8 * n < 128 by omega, decide_true, part, BitVec.getLsbD_extractLsb', hk]
    congr 1; omega

private theorem byte_ext (x : BitVec 128) {n i : Nat} (hn : n < 16) (hi : i < 16) :
    byte (((x ++ x) >>> (8 * n)).extractLsb' 0 128) i = byte x ((n + i) % 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_byte _ _ hk, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, show 8 * i + k < 128 by omega, decide_true, Bool.true_and, Nat.zero_add]
  split <;> congr 1 <;> omega

private theorem byte_fold (x : BitVec 128) (m : BitVec 64) {n i : Nat} (hn : n < 16) (hi : i < 16) :
    byte (fold x m n) i =
      let j := (n + i) % 16
      let u := byte x (8 + j % 8) &&& m.extractLsb' (8 * (j % 8)) 8
      if j < 8 then byte x j ^^^ (byte x (8 + j) ^^^ u) else u := by
  unfold fold
  rw [byte_ext _ hn hi]
  generalize hj : (n + i) % 16 = j
  have hj' : j < 16 := by omega
  by_cases h : j < 8
  · simp only [h, ite_true, Nat.mod_eq_of_lt h]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_byte _ _ hk, BitVec.getLsbD_append,
      show 8 * j + k < 64 by omega, ite_true, lo, rind.vale.hi, BitVec.getLsbD_extractLsb', hk,
      decide_true, Bool.true_and, Nat.zero_add, show 8 * (8 + j) + k = 64 + (8 * j + k) by omega,
      Bool.xor_assoc]
  · simp only [h, ite_false]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, getLsbD_byte _ _ hk, BitVec.getLsbD_append,
      show ¬ 8 * j + k < 64 by omega, ite_false, rind.vale.hi, BitVec.getLsbD_extractLsb', hk,
      show 8 * j + k - 64 = 8 * (j % 8) + k by omega, show 8 * (j % 8) + k < 64 by omega,
      show 64 + (8 * (j % 8) + k) = 8 * (8 + j % 8) + k by omega, decide_true, Bool.true_and]

private theorem byte_shift (x : BitVec 16) (m : Nat) (hm : m % 8 = 0) {i : Nat} (hi : i < 16) :
    byte (x.setWidth 128 <<< m) i =
      if i < m / 8 ∨ m / 8 + 2 ≤ i then 0 else part x (i - m / 8) := by
  rw [← byte_term x (m / 8) hi, show 8 * (m / 8) = m by omega]

private theorem and_ff (x : BitVec 8) : x &&& 0xff#8 = x := BitVec.and_allOnes

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
/-- The masks and byte rotations place each of the 64 products at exactly
the offset it has in the polynomial convolution. -/
theorem foldedProduct_eq (h x : BitVec 128) :
    foldedProduct h x = clmul (lo h) (lo x) := by
  rw [← convolution_eq]
  apply eq_of_byte_eq; intro i hi
  simp only [convolution, xor8, foldedProduct]
  interval_cases i <;>
    simp (disch := decide) only [byte_fold, byte_xor,
      byte_pmull, byte_rot, byte_shift, mask12, mask34, lo, rind.vale.hi,
      Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
      Nat.reduceLeDiff, Nat.le_refl, Nat.lt_irrefl, ↓reduceIte, or_true, or_false,
      BitVec.reduceExtractLsb', BitVec.and_zero, and_ff,
      BitVec.xor_zero, BitVec.zero_xor, BitVec.xor_self] <;> ac_rfl

end rind.aarch64.ghashNeon
