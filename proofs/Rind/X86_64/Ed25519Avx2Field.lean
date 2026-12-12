module
public import Rind.X86_64.Ed25519Avx2Vec
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.spec rind.spec.Avx2

/-!
# The AVX2 multiplication's field operations, limb by limb

`low::x86_64::edwards25519_msm_avx2`'s `Fe4` holds four field elements,
lanes A, B, C, and D, in five vectors (`Rind/Ed25519Limbs.lean`). These model
each of its operations as the vectors it computes, through
`Rind.X86_64.Ed25519Avx2Vec`'s intrinsics, and prove what each does to each
lane's ten limbs: the shuffles move lanes, the additions and negations add
and subtract limbs, `reduce` and `reduce64` carry them, and `mul` and
`square_and_negate_d` form the product sums of `Rind.Ed25519Avx2Arith`.
`Rind.X86_64.Ed25519Avx2Lanes` proves each translated operation computes
its model.
-/

namespace rind.x86_64

namespace Avx2Field

open Avx2Vec

/-- An `Fe4`'s five vectors, or `unpack`'s ten. -/
abbrev Vecs := Nat → BitVec 256

/-- Limb `i` of lane `k`'s field element. -/
def limb (x : Vecs) (k i : Nat) : Nat := L32 (x (i / 2)) (limbLane k i)

theorem limbLane_lt {k : Nat} (hk : k < 4) (i : Nat) : limbLane k i < 8 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [limbLane] <;> omega

theorem limb_lt (x : Vecs) (k i : Nat) : limb x k i < 2 ^ 32 := L32_lt _ _

/-- p's limbs. -/
def pLimb (i : Nat) : Nat := if i = 0 then 2 ^ 26 - 19 else 2 ^ limbWidth i - 1

theorem val10_pLimb (c : Nat) : val10 (fun i => c * pLimb i) = c * p25519 := by
  simp only [val10, pLimb, limbWidth, p25519]
  norm_num
  ring

/-! ## Lane-wise operations -/

/-- `Fe4::add`. -/
def addF (x y : Vecs) : Vecs := fun j => add32 (x j) (y j)

theorem limb_addF (x y : Vecs) {k : Nat} (hk : k < 4) (i : Nat) :
    limb (addF x y) k i = (limb x k i + limb y k i) % 2 ^ 32 :=
  L32_add32 _ _ (limbLane_lt hk i)

/-- `Fe4::blend::<LANES>`. -/
def blendF (LANES : Std.I32) (x y : Vecs) : Vecs := fun j => blend32 LANES (x j) (y j)

theorem limb_blendF (LANES : Std.I32) (x y : Vecs) {k : Nat} (hk : k < 4) (i : Nat) :
    limb (blendF LANES x y) k i =
      if (LANES.bv.toNat % 256).testBit (limbLane k i) then limb y k i else limb x k i :=
  L32_blend32 _ _ _ (limbLane_lt hk i)

/-- `Fe4::shuffle` by the vector `c` of its control. -/
def shuffleF (c : BitVec 256) (x : Vecs) : Vecs := fun j => perm32 (x j) c

/-- A control moves lane `π k` to lane `k`. -/
def Moves (c : BitVec 256) (π : Nat → Nat) : Prop :=
  ∀ k < 4, ∀ par < 2, L32 c (limbLane k par) % 8 = limbLane (π k) par

theorem limbLane_mod (k i : Nat) : limbLane k (i % 2) = limbLane k i := by
  simp [limbLane]

theorem limb_shuffleF (c : BitVec 256) (π : Nat → Nat) (hc : Moves c π) (x : Vecs) {k : Nat} (hk : k < 4)
    (i : Nat) : limb (shuffleF c x) k i = limb x (π k) i := by
  simp only [limb, shuffleF]
  rw [L32_perm32 _ _ (limbLane_lt hk i), ← limbLane_mod k i, hc k hk (i % 2) (Nat.mod_lt _ (by omega)),
    limbLane_mod]

theorem pLimb_le (i : Nat) : pLimb i ≤ 2 ^ 26 := by
  simp only [pLimb, limbWidth]
  split_ifs
  · omega
  · have := Nat.pow_le_pow_right (by norm_num : 2 > 0) (by omega : 26 - i % 2 ≤ 26)
    omega

theorem pLimb_lt (i : Nat) : pLimb i < 2 ^ 26 := by
  simp only [pLimb, limbWidth]
  split_ifs
  · omega
  · have := Nat.pow_le_pow_right (by norm_num : 2 > 0) (by omega : 26 - i % 2 ≤ 26)
    have := Nat.one_le_two_pow (n := 26 - i % 2)
    omega

/-- `2p`'s limbs in the lanes of `P_TIMES_2_LO`, for limbs 0 and 1, and of
`P_TIMES_2_HI`, for the others; `16p`'s likewise. -/
def pTimes (c : Nat) (j : Nat) : BitVec 256 :=
  ofLanes32x8 fun ln => BitVec.ofNat 32 (c * pLimb (2 * j + ln / 2 % 2))

theorem L32_pTimes {c j ln : Nat} (hln : ln < 8) (hc : c * 2 ^ 26 < 2 ^ 32) :
    L32 (pTimes c j) ln = c * pLimb (2 * j + ln / 2 % 2) := by
  simp only [L32, pTimes, lane32x8_ofLanes32x8 _ hln, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : pLimb (2 * j + ln / 2 % 2) ≤ 2 ^ 26 := pLimb_le _
  calc c * pLimb _ ≤ c * 2 ^ 26 := Nat.mul_le_mul_left _ this
    _ < 2 ^ 32 := hc

theorem limbLane_div {k : Nat} (hk : k < 4) (i : Nat) : limbLane k i / 2 % 2 = i % 2 := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [limbLane, h]

/-- `Fe4::negate_lazy`: `2p` less each limb, in 32 bits. -/
def negLazyF (x : Vecs) : Vecs := fun j => sub32 (pTimes 2 j) (x j)

theorem limb_negLazyF (x : Vecs) {k : Nat} (hk : k < 4) (i : Nat) :
    limb (negLazyF x) k i = (2 * pLimb i + (2 ^ 32 - limb x k i)) % 2 ^ 32 := by
  simp only [limb, negLazyF]
  rw [L32_sub32 _ _ (limbLane_lt hk i), L32_pTimes (limbLane_lt hk i) (by norm_num), limbLane_div hk,
    show 2 * (i / 2) + i % 2 = i by omega]

/-! ## `reduce` -/

/-- The shifts and masks of `reduce`: each lane's limb width. -/
def widths : BitVec 256 := ofLanes32x8 fun ln => BitVec.ofNat 32 (26 - ln / 2 % 2)
def masks : BitVec 256 := ofLanes32x8 fun ln => BitVec.ofNat 32 (2 ^ (26 - ln / 2 % 2) - 1)

/-- `Fe4::reduce`: each limb's carry moved to the next limb's lane, the top
one's times 19 to limb 0's. -/
def reduceF (x : Vecs) : Vecs :=
  let rc := fun v => pshufd 78#i32 (srlv32 v widths)
  let combine := fun lo hi => blend32 204#i32 lo hi
  let c10 := rc (x 0)
  let c32 := rc (x 1)
  let c54 := rc (x 2)
  let c76 := rc (x 3)
  let c98 := rc (x 4)
  let c9_19 := pshufd 216#i32 (mulu (pshufd 216#i32 c98) (set1x64 19#i64))
  fun j =>
    if j = 0 then add32 (add32 (x 0 &&& masks) (combine 0 c10)) c9_19
    else if j = 1 then add32 (x 1 &&& masks) (combine c10 c32)
    else if j = 2 then add32 (x 2 &&& masks) (combine c32 c54)
    else if j = 3 then add32 (x 3 &&& masks) (combine c54 c76)
    else add32 (x 4 &&& masks) (combine c76 c98)

theorem L32_widths {ln : Nat} (h : ln < 8) : L32 widths ln = 26 - ln / 2 % 2 := by
  simp only [L32, widths, lane32x8_ofLanes32x8 _ h, BitVec.toNat_ofNat]
  omega

theorem L32_and_masks (a : BitVec 256) {ln : Nat} (h : ln < 8) :
    L32 (a &&& masks) ln = L32 a ln % 2 ^ (26 - ln / 2 % 2) := by
  rw [L32, lane32x8_and, masks, lane32x8_ofLanes32x8 _ h]
  apply toNat_and_mask
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := Nat.pow_le_pow_right (by norm_num : 2 > 0) (by omega : 26 - ln / 2 % 2 ≤ 26)
  omega

theorem L32_mulu (a b : BitVec 256) {ln : Nat} (h : ln < 8) :
    L32 (mulu a b) ln = if ln % 2 = 0 then L32 a (2 * (ln / 2)) * L32 b (2 * (ln / 2)) % 2 ^ 32
      else L32 a (2 * (ln / 2)) * L32 b (2 * (ln / 2)) / 2 ^ 32 := by
  have e := L64_mulu a b (k := ln / 2) (by omega)
  simp only [L64, mulu, lane64x4_ofLanes64x4 _ (by omega : ln / 2 < 4)] at e
  simp only [L32, mulu, toNat_lane32x8_ofLanes64x4 _ h]
  rw [e]

theorem L32_set1x64 (c : Std.I64) {ln : Nat} (h : ln < 8) :
    L32 (set1x64 c) ln = if ln % 2 = 0 then c.bv.toNat % 2 ^ 32 else c.bv.toNat / 2 ^ 32 := by
  simp only [L32, set1x64, toNat_lane32x8_ofLanes64x4 _ h]



theorem i78 : (78#i32 : Std.I32).bv.toNat = 78 := by decide
theorem i204 : (204#i32 : Std.I32).bv.toNat = 204 := by decide
theorem i216 : (216#i32 : Std.I32).bv.toNat = 216 := by decide
theorem i19 : (19#i64 : Std.I64).bv.toNat = 19 := by decide

/-- The lanes of the intrinsics `reduce` calls. -/
theorem limb_reduceF (x : Vecs) {k : Nat} (hk : k < 4) {i : Nat} (hi : i < 10) :
    limb (reduceF x) k i = reduceN (limb x k) i := by
  have := L32_lt (x 0) 0; have := L32_lt (x 0) 1; have := L32_lt (x 0) 2; have := L32_lt (x 0) 3; have := L32_lt (x 0) 4; have := L32_lt (x 0) 5; have := L32_lt (x 0) 6; have := L32_lt (x 0) 7; have := L32_lt (x 1) 0; have := L32_lt (x 1) 1; have := L32_lt (x 1) 2; have := L32_lt (x 1) 3; have := L32_lt (x 1) 4; have := L32_lt (x 1) 5; have := L32_lt (x 1) 6; have := L32_lt (x 1) 7; have := L32_lt (x 2) 0; have := L32_lt (x 2) 1; have := L32_lt (x 2) 2; have := L32_lt (x 2) 3; have := L32_lt (x 2) 4; have := L32_lt (x 2) 5; have := L32_lt (x 2) 6; have := L32_lt (x 2) 7; have := L32_lt (x 3) 0; have := L32_lt (x 3) 1; have := L32_lt (x 3) 2; have := L32_lt (x 3) 3; have := L32_lt (x 3) 4; have := L32_lt (x 3) 5; have := L32_lt (x 3) 6; have := L32_lt (x 3) 7; have := L32_lt (x 4) 0; have := L32_lt (x 4) 1; have := L32_lt (x 4) 2; have := L32_lt (x 4) 3; have := L32_lt (x 4) 4; have := L32_lt (x 4) 5; have := L32_lt (x 4) 6; have := L32_lt (x 4) 7
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide (disch := decide) only [limb, reduceF, reduceN, limbLane, ↓reduceIte, Nat.reduceDiv,
      Nat.reduceMod, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd, Nat.reduceMul, limbWidth,
      L32_add32, L32_blend32, L32_pshufd, L32_srlv32, L32_widths, L32_and_masks, L32_mulu, L32_set1x64, L32_zero,
      Nat.reducePow, Nat.reduceSub, i78, i204, i216, i19] <;>
    simp (disch := omega) only [Nat.mod_eq_of_lt, Nat.div_eq_of_lt, Nat.add_zero] <;>
    omega


theorem L32_zero' (i : Nat) : L32 (0#256) i = 0 := by simp [L32, lane32x8]

/-! ## `unpack` -/

/-- `Fe4::unpack`: limb `i` of each lane in the low half of its 64-bit lane
of vector `i`. -/
def unpackF (x : Vecs) : Vecs := fun i => if i % 2 = 0 then unpacklo (x (i / 2)) 0 else unpackhi (x (i / 2)) 0

theorem L32_unpackF_lo (x : Vecs) {k : Nat} (hk : k < 4) (i : Nat) : L32 (unpackF x i) (2 * k) = limb x k i := by
  simp only [unpackF, limb]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) [h, L32_unpacklo, L32_unpackhi, limbLane]

theorem L32_unpackF_hi (x : Vecs) {k : Nat} (hk : k < 4) (i : Nat) : L32 (unpackF x i) (2 * k + 1) = 0 := by
  simp only [unpackF]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) [h, L32_unpacklo, L32_unpackhi, L32_zero']

theorem L64_unpackF (x : Vecs) {k : Nat} (hk : k < 4) (i : Nat) : L64 (unpackF x i) k = limb x k i := by
  rw [L64_eq _ hk, L32_unpackF_lo x hk, L32_unpackF_hi x hk]
  simp

/-! ## `reduce64` -/

/-- A vector's 64-bit lane `k` in each of ten vectors. -/
def natOf (z : Vecs) (k : Nat) : Nat → Nat := fun j => L64 (z j) k

/-- Masks of each 64-bit lane's low 25 and 26 bits. -/
def low25 : Std.I64 := 33554431#i64
def low26 : Std.I64 := 67108863#i64

theorem low25_toNat : low25.bv.toNat = 2 ^ 25 - 1 := by decide
theorem low26_toNat : low26.bv.toNat = 2 ^ 26 - 1 := by decide
theorem i25 : (25#i32 : Std.I32).bv.toNat = 25 := by decide
theorem i26 : (26#i32 : Std.I32).bv.toNat = 26 := by decide

/-- `reduce64`'s `carry`: limb `i` carried into limb `i + 1`. -/
def carryV (z : Vecs) (i : Nat) : Vecs := fun j =>
  if j = i + 1 then add64 (z (i + 1)) (srli64 (if i % 2 = 0 then 26#i32 else 25#i32) (z i))
  else if j = i then z i &&& set1x64 (if i % 2 = 0 then low26 else low25)
  else z j

theorem natOf_carryV (z : Vecs) {k : Nat} (hk : k < 4) (i : Nat)
    (h : natOf z k (i + 1) + natOf z k i / 2 ^ limbWidth i < 2 ^ 64) (j : Nat) :
    natOf (carryV z i) k j = carry (natOf z k) i j := by
  simp only [natOf] at h
  simp only [natOf, carryV, carry]
  have hne : (i = i + 1) = False := eq_false (by omega)
  have hne' : (i + 1 = i) = False := eq_false (by omega)
  by_cases h1 : j = i + 1
  · subst h1
    rcases Nat.mod_two_eq_zero_or_one i with hp | hp <;> simp only [limbWidth, hp] at h ⊢ <;>
      simp +decide only [↓reduceIte, hne', L64_add64 _ _ hk, L64_srli64 26#i32 _ hk (by decide),
        L64_srli64 25#i32 _ hk (by decide), i25, i26, Nat.reduceMod, Nat.reduceSub] at h ⊢ <;>
      exact Nat.mod_eq_of_lt h
  · by_cases h2 : j = i
    · subst h2
      rcases Nat.mod_two_eq_zero_or_one j with hp | hp <;> simp only [limbWidth, hp] <;>
        simp +decide only [↓reduceIte, hne, L64_and_set1 _ _ _ low25_toNat hk,
          L64_and_set1 _ _ _ low26_toNat hk]
    · simp only [h1, h2, ↓reduceIte]


theorem natOf_carryV' (z : Vecs) {k : Nat} (hk : k < 4) (i : Nat) (f : Nat → Nat) (hf : natOf z k = f)
    (h : f (i + 1) + f i / 2 ^ limbWidth i < 2 ^ 64) : natOf (carryV z i) k = carry f i := by
  subst hf
  funext j
  exact natOf_carryV z hk i h j

theorem R_lt (i : Nat) : R i < 2 ^ 32 := by
  simp only [R, limbWidth]
  have := Nat.pow_le_pow_right (by norm_num : 2 > 0) (by omega : 26 - i % 2 ≤ 26)
  omega

theorem L32_lo (v : BitVec 256) {k : Nat} (hk : k < 4) : L32 v (2 * k) = L64 v k % 2 ^ 32 := by
  rw [L64_eq v hk]
  have := L32_lt v (2 * k)
  omega

/-- `reduce64`'s fold of limb 9's carry, times 19, into limbs 0 and 1. -/
def foldV (z : Vecs) : Vecs :=
  let c := srli64 25#i32 (z 9)
  let x19 := set1x64 19#i64
  let c0 := mulu (c &&& set1x64 low26) x19
  let c1 := mulu (srli64 26#i32 c) x19
  fun j => if j = 0 then add64 (z 0) c0 else if j = 1 then add64 (z 1) c1
    else if j = 9 then z 9 &&& set1x64 low25 else z j

theorem natOf_foldV (z : Vecs) {k : Nat} (hk : k < 4) (f : Nat → Nat) (hf : natOf z k = f)
    (h0 : f 0 + 19 * (f 9 / 2 ^ 25 % 2 ^ 26) < 2 ^ 64) (h1 : f 1 + 19 * (f 9 / 2 ^ 25 / 2 ^ 26) < 2 ^ 64) :
    natOf (foldV z) k = fun j =>
      if j = 0 then f 0 + 19 * (f 9 / 2 ^ 25 % 2 ^ 26)
      else if j = 1 then f 1 + 19 * (f 9 / 2 ^ 25 / 2 ^ 26)
      else if j = 9 then f 9 % 2 ^ 25
      else f j := by
  subst hf
  funext j
  have h9 := L64_lt (z 9) k
  simp only [natOf] at h0 h1 ⊢
  simp only [foldV]
  by_cases e0 : j = 0
  · simp only [e0, ↓reduceIte, L64_add64 _ _ hk, L64_mulu _ _ hk, L32_lo _ hk,
      L64_and_set1 _ _ _ low26_toNat hk, L64_srli64 25#i32 _ hk (by decide), L64_set1x64 _ hk, i25, i19]
    norm_num at h0 h1 ⊢
    simp (disch := omega) only [Nat.mod_eq_of_lt]
    ring
  by_cases e1 : j = 1
  · simp only [e1, ↓reduceIte, L64_add64 _ _ hk, L64_mulu _ _ hk, L32_lo _ hk,
      L64_srli64 26#i32 _ hk (by decide), L64_srli64 25#i32 _ hk (by decide), L64_set1x64 _ hk, i25, i26, i19,
      show (1 : Nat) ≠ 0 by omega]
    norm_num at h0 h1 ⊢
    simp (disch := omega) only [Nat.mod_eq_of_lt]
    ring
  by_cases e9 : j = 9
  · simp only [e9, ↓reduceIte, L64_and_set1 _ _ _ low25_toNat hk, show (9 : Nat) ≠ 0 by omega,
      show (9 : Nat) ≠ 1 by omega]
  · simp only [e0, e1, e9, ↓reduceIte]

/-- `reduce64`'s repacking of two vectors of 64-bit lanes into one of 32-bit lanes. -/
def repack (x y : BitVec 256) : BitVec 256 := blend32 204#i32 (pshufd 216#i32 x) (pshufd 141#i32 y)

theorem i141 : (141#i32 : Std.I32).bv.toNat = 141 := by decide

theorem L32_repack (x y : BitVec 256) {k : Nat} (hk : k < 4) (par : Nat) (hp : par < 2) :
    L32 (repack x y) (limbLane k par) = if par = 0 then L32 x (2 * k) else L32 y (2 * k) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : par = 0 ∨ par = 1) with rfl | rfl <;>
    simp +decide (disch := decide) only [repack, limbLane, L32_blend32, L32_pshufd, i204, i216, i141,
      ↓reduceIte, Nat.reduceDiv, Nat.reduceMod, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd,
      Nat.reduceMul, Nat.reducePow]

/-- `Fe4::reduce64`. -/
def reduce64F (z : Vecs) : Vecs :=
  let w := carryV (carryV (carryV (carryV (carryV (carryV (carryV (carryV (carryV (carryV z 0) 4) 1) 5) 2) 6)
    3) 7) 4) 8
  let u := carryV (foldV w) 0
  fun j => repack (u (2 * j)) (u (2 * j + 1))

theorem limb_reduce64F (z : Vecs) {k : Nat} (hk : k < 4) (hz : ∀ j < 10, natOf z k j < 2 ^ 63) :
    ∀ i < 10, limb (reduce64F z) k i = reduce64N (natOf z k) i := by
  have b0 := hz 0 (by omega); have b1 := hz 1 (by omega); have b2 := hz 2 (by omega)
  have b3 := hz 3 (by omega); have b4 := hz 4 (by omega); have b5 := hz 5 (by omega)
  have b6 := hz 6 (by omega); have b7 := hz 7 (by omega); have b8 := hz 8 (by omega)
  have b9 := hz 9 (by omega)
  set n := natOf z k with hn
  have s0 := natOf_carryV' z hk 0 n rfl (by norm_num [limbWidth]; omega)
  have s1 := natOf_carryV' _ hk 4 _ s0 (by simp only [carry, limbWidth]; norm_num; omega)
  have s2 := natOf_carryV' _ hk 1 _ s1 (by simp only [carry, limbWidth]; norm_num; omega)
  have s3 := natOf_carryV' _ hk 5 _ s2 (by simp only [carry, limbWidth]; norm_num; omega)
  have s4 := natOf_carryV' _ hk 2 _ s3 (by simp only [carry, limbWidth]; norm_num; omega)
  have s5 := natOf_carryV' _ hk 6 _ s4 (by simp only [carry, limbWidth]; norm_num; omega)
  have s6 := natOf_carryV' _ hk 3 _ s5 (by simp only [carry, limbWidth]; norm_num; omega)
  have s7 := natOf_carryV' _ hk 7 _ s6 (by simp only [carry, limbWidth]; norm_num; omega)
  have s8 := natOf_carryV' _ hk 4 _ s7 (by simp only [carry, limbWidth]; norm_num; omega)
  have s9 := natOf_carryV' _ hk 8 _ s8 (by simp only [carry, limbWidth]; norm_num; omega)
  have sf := natOf_foldV _ hk _ s9 (by simp only [carry, limbWidth]; norm_num; omega)
    (by simp only [carry, limbWidth]; norm_num; omega)
  have sc := natOf_carryV' _ hk 0 _ sf (by simp only [carry, limbWidth]; norm_num; omega)
  have hlt := reduce64N_lt n hz
  intro i hi
  have e : limb (reduce64F z) k i = natOf (carryV (foldV (carryV (carryV (carryV (carryV (carryV (carryV
      (carryV (carryV (carryV (carryV z 0) 4) 1) 5) 2) 6) 3) 7) 4) 8)) 0) k i % 2 ^ 32 := by
    simp only [limb, reduce64F]
    rw [← limbLane_mod k i, L32_repack _ _ hk _ (Nat.mod_lt _ (by omega))]
    rcases Nat.mod_two_eq_zero_or_one i with hp | hp
    · rw [if_pos hp, L32_lo _ hk, show 2 * (i / 2) = i by omega, natOf]
    · rw [if_neg (by omega), L32_lo _ hk, show 2 * (i / 2) + 1 = i by omega, natOf]
  rw [e, sc]
  have hr := lt_trans (hlt i hi) (R_lt i)
  simp only [reduce64N] at hr ⊢
  rw [Nat.mod_eq_of_lt hr]


/-! ## `mul` -/

/-- Sums 64-bit lanes, first to last, as `sum` does. -/
def sumL : List (BitVec 256) → BitVec 256
  | [] => 0
  | a :: rest => rest.foldl add64 a

theorem L64_foldl_add64 (l : List (BitVec 256)) (acc : BitVec 256) {k : Nat} (hk : k < 4) :
    L64 (l.foldl add64 acc) k = (L64 acc k + (l.map (L64 · k)).sum) % 2 ^ 64 := by
  induction l generalizing acc with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero]; exact (Nat.mod_eq_of_lt (L64_lt acc k)).symm
  | cons a l ih =>
    rw [List.foldl_cons, ih, L64_add64 _ _ hk, List.map_cons, List.sum_cons]
    omega

theorem L64_sumL (a : BitVec 256) (l : List (BitVec 256)) {k : Nat} (hk : k < 4) :
    L64 (sumL (a :: l)) k = ((a :: l).map (L64 · k)).sum % 2 ^ 64 := by
  simp only [sumL, L64_foldl_add64 _ _ hk, List.map_cons, List.sum_cons]

/-- The ten lists of products `mul` sums, as it forms them from `self`'s
unpacked limbs `xs` and `rhs`'s `ys`. -/
def mulTerms (xs ys : Vecs) : Nat → List (BitVec 256) :=
  let v19 := set1x64 19#i64
  fun t => match t with
  | 0 => [mulu (xs 0) (ys 0),
      mulu (add32 (xs 1) (xs 1)) (mulu v19 (ys 9)),
      mulu (xs 2) (mulu v19 (ys 8)),
      mulu (add32 (xs 3) (xs 3)) (mulu v19 (ys 7)),
      mulu (xs 4) (mulu v19 (ys 6)),
      mulu (add32 (xs 5) (xs 5)) (mulu v19 (ys 5)),
      mulu (xs 6) (mulu v19 (ys 4)),
      mulu (add32 (xs 7) (xs 7)) (mulu v19 (ys 3)),
      mulu (xs 8) (mulu v19 (ys 2)),
      mulu (add32 (xs 9) (xs 9)) (mulu v19 (ys 1))]
  | 1 => [mulu (xs 0) (ys 1),
      mulu (xs 1) (ys 0),
      mulu (xs 2) (mulu v19 (ys 9)),
      mulu (xs 3) (mulu v19 (ys 8)),
      mulu (xs 4) (mulu v19 (ys 7)),
      mulu (xs 5) (mulu v19 (ys 6)),
      mulu (xs 6) (mulu v19 (ys 5)),
      mulu (xs 7) (mulu v19 (ys 4)),
      mulu (xs 8) (mulu v19 (ys 3)),
      mulu (xs 9) (mulu v19 (ys 2))]
  | 2 => [mulu (xs 0) (ys 2),
      mulu (add32 (xs 1) (xs 1)) (ys 1),
      mulu (xs 2) (ys 0),
      mulu (add32 (xs 3) (xs 3)) (mulu v19 (ys 9)),
      mulu (xs 4) (mulu v19 (ys 8)),
      mulu (add32 (xs 5) (xs 5)) (mulu v19 (ys 7)),
      mulu (xs 6) (mulu v19 (ys 6)),
      mulu (add32 (xs 7) (xs 7)) (mulu v19 (ys 5)),
      mulu (xs 8) (mulu v19 (ys 4)),
      mulu (add32 (xs 9) (xs 9)) (mulu v19 (ys 3))]
  | 3 => [mulu (xs 0) (ys 3),
      mulu (xs 1) (ys 2),
      mulu (xs 2) (ys 1),
      mulu (xs 3) (ys 0),
      mulu (xs 4) (mulu v19 (ys 9)),
      mulu (xs 5) (mulu v19 (ys 8)),
      mulu (xs 6) (mulu v19 (ys 7)),
      mulu (xs 7) (mulu v19 (ys 6)),
      mulu (xs 8) (mulu v19 (ys 5)),
      mulu (xs 9) (mulu v19 (ys 4))]
  | 4 => [mulu (xs 0) (ys 4),
      mulu (add32 (xs 1) (xs 1)) (ys 3),
      mulu (xs 2) (ys 2),
      mulu (add32 (xs 3) (xs 3)) (ys 1),
      mulu (xs 4) (ys 0),
      mulu (add32 (xs 5) (xs 5)) (mulu v19 (ys 9)),
      mulu (xs 6) (mulu v19 (ys 8)),
      mulu (add32 (xs 7) (xs 7)) (mulu v19 (ys 7)),
      mulu (xs 8) (mulu v19 (ys 6)),
      mulu (add32 (xs 9) (xs 9)) (mulu v19 (ys 5))]
  | 5 => [mulu (xs 0) (ys 5),
      mulu (xs 1) (ys 4),
      mulu (xs 2) (ys 3),
      mulu (xs 3) (ys 2),
      mulu (xs 4) (ys 1),
      mulu (xs 5) (ys 0),
      mulu (xs 6) (mulu v19 (ys 9)),
      mulu (xs 7) (mulu v19 (ys 8)),
      mulu (xs 8) (mulu v19 (ys 7)),
      mulu (xs 9) (mulu v19 (ys 6))]
  | 6 => [mulu (xs 0) (ys 6),
      mulu (add32 (xs 1) (xs 1)) (ys 5),
      mulu (xs 2) (ys 4),
      mulu (add32 (xs 3) (xs 3)) (ys 3),
      mulu (xs 4) (ys 2),
      mulu (add32 (xs 5) (xs 5)) (ys 1),
      mulu (xs 6) (ys 0),
      mulu (add32 (xs 7) (xs 7)) (mulu v19 (ys 9)),
      mulu (xs 8) (mulu v19 (ys 8)),
      mulu (add32 (xs 9) (xs 9)) (mulu v19 (ys 7))]
  | 7 => [mulu (xs 0) (ys 7),
      mulu (xs 1) (ys 6),
      mulu (xs 2) (ys 5),
      mulu (xs 3) (ys 4),
      mulu (xs 4) (ys 3),
      mulu (xs 5) (ys 2),
      mulu (xs 6) (ys 1),
      mulu (xs 7) (ys 0),
      mulu (xs 8) (mulu v19 (ys 9)),
      mulu (xs 9) (mulu v19 (ys 8))]
  | 8 => [mulu (xs 0) (ys 8),
      mulu (add32 (xs 1) (xs 1)) (ys 7),
      mulu (xs 2) (ys 6),
      mulu (add32 (xs 3) (xs 3)) (ys 5),
      mulu (xs 4) (ys 4),
      mulu (add32 (xs 5) (xs 5)) (ys 3),
      mulu (xs 6) (ys 2),
      mulu (add32 (xs 7) (xs 7)) (ys 1),
      mulu (xs 8) (ys 0),
      mulu (add32 (xs 9) (xs 9)) (mulu v19 (ys 9))]
  | 9 => [mulu (xs 0) (ys 9),
      mulu (xs 1) (ys 8),
      mulu (xs 2) (ys 7),
      mulu (xs 3) (ys 6),
      mulu (xs 4) (ys 5),
      mulu (xs 5) (ys 4),
      mulu (xs 6) (ys 3),
      mulu (xs 7) (ys 2),
      mulu (xs 8) (ys 1),
      mulu (xs 9) (ys 0)]
  | _ => []

/-- `Fe4::mul`. -/
def mulF (x y : Vecs) : Vecs := reduce64F fun t => sumL (mulTerms (unpackF x) (unpackF y) t)

theorem L32_mulu_v19 (b : BitVec 256) {k : Nat} (hk : k < 4) :
    L32 (mulu (set1x64 19#i64) b) (2 * k) = 19 * L32 b (2 * k) % 2 ^ 32 := by
  rw [L32_mulu _ _ (by omega), if_pos (by omega), show 2 * (2 * k / 2) = 2 * k by omega, L32_set1x64 _ (by omega),
    if_pos (by omega), i19]
  norm_num

theorem L32_add32_self (a : BitVec 256) {k : Nat} (hk : k < 4) :
    L32 (add32 a a) (2 * k) = 2 * L32 a (2 * k) % 2 ^ 32 := by
  rw [L32_add32 _ _ (by omega)]
  congr 1
  omega

set_option maxHeartbeats 4000000 in
theorem L64_mulTerms (x y : Vecs) {k : Nat} (hk : k < 4) (hx : ∀ i < 10, 2 * limb x k i < 2 ^ 32)
    (hy : ∀ i < 10, 19 * limb y k i < 2 ^ 32) (hs : ∀ t < 10, mulSum (limb x k) (limb y k) t < 2 ^ 64) :
    ∀ t < 10, L64 (sumL (mulTerms (unpackF x) (unpackF y) t)) k = mulSum (limb x k) (limb y k) t := by
  have := hx 0 (by omega); have := hx 1 (by omega); have := hx 2 (by omega); have := hx 3 (by omega)
  have := hx 4 (by omega); have := hx 5 (by omega); have := hx 6 (by omega); have := hx 7 (by omega)
  have := hx 8 (by omega); have := hx 9 (by omega)
  have := hy 0 (by omega); have := hy 1 (by omega); have := hy 2 (by omega); have := hy 3 (by omega)
  have := hy 4 (by omega); have := hy 5 (by omega); have := hy 6 (by omega); have := hy 7 (by omega)
  have := hy 8 (by omega); have := hy 9 (by omega)
  intro t ht
  have hst := hs t ht
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mulTerms, L64_sumL _ _ hk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      L64_mulu _ _ hk, L32_mulu_v19 _ hk, L32_add32_self _ hk, L32_unpackF_lo x hk, L32_unpackF_lo y hk]
    try simp (disch := omega) only [Nat.mod_eq_of_lt]
    simp only [mulSum] at hst ⊢
    rw [Nat.mod_eq_of_lt (by convert hst using 1; ring)]
    ring

theorem limb_mulF (x y : Vecs) {k : Nat} (hk : k < 4) (hx : ∀ i < 10, 2 * limb x k i < 2 ^ 32)
    (hy : ∀ i < 10, 19 * limb y k i < 2 ^ 32) (hs : ∀ t < 10, mulSum (limb x k) (limb y k) t < 2 ^ 63) :
    ∀ i < 10, limb (mulF x y) k i = reduce64N (mulSum (limb x k) (limb y k)) i := by
  have e := L64_mulTerms x y hk hx hy (fun t ht => lt_trans (hs t ht) (by norm_num))
  have h := limb_reduce64F (fun t => sumL (mulTerms (unpackF x) (unpackF y) t)) hk
    (fun j hj => by simp only [natOf]; rw [e j hj]; exact hs j hj)
  intro i hi
  rw [mulF, h i hi]
  congr 1
  funext t
  by_cases ht : t < 10
  · exact e t ht
  · obtain ⟨n, rfl⟩ : ∃ n, t = n + 10 := ⟨t - 10, by omega⟩
    simp [natOf, mulTerms, sumL, mulSum, L64, lane64x4]


/-! ## `square_and_negate_d` -/

/-- The ten product sums `square_and_negate_d` forms from the unpacked limbs
`xs`, each a `sum` of products, doubled ones shifted left by one bit. -/
def sqSums (xs : Vecs) : Nat → BitVec 256 :=
  let v19 := set1x64 19#i64
  fun t => match t with
  | 0 => sumL [mulu (xs 0) (xs 0), mulu (slli32 1#i32 (xs 2)) (mulu v19 (xs 8)), mulu (slli32 1#i32 (xs 4)) (mulu v19 (xs 6)), slli64 1#i32 (sumL [mulu (slli32 1#i32 (xs 1)) (mulu v19 (xs 9)), mulu (slli32 1#i32 (xs 3)) (mulu v19 (xs 7)), mulu (xs 5) (mulu v19 (xs 5))])]
  | 1 => sumL [mulu (slli32 1#i32 (xs 0)) (xs 1), mulu (slli32 1#i32 (xs 3)) (mulu v19 (xs 8)), mulu (slli32 1#i32 (xs 5)) (mulu v19 (xs 6)), slli64 1#i32 (sumL [mulu (xs 2) (mulu v19 (xs 9)), mulu (xs 4) (mulu v19 (xs 7))])]
  | 2 => sumL [mulu (slli32 1#i32 (xs 0)) (xs 2), mulu (slli32 1#i32 (xs 1)) (xs 1), mulu (slli32 1#i32 (xs 4)) (mulu v19 (xs 8)), mulu (xs 6) (mulu v19 (xs 6)), slli64 1#i32 (sumL [mulu (slli32 1#i32 (xs 3)) (mulu v19 (xs 9)), mulu (slli32 1#i32 (xs 5)) (mulu v19 (xs 7))])]
  | 3 => sumL [mulu (slli32 1#i32 (xs 0)) (xs 3), mulu (slli32 1#i32 (xs 1)) (xs 2), mulu (slli32 1#i32 (xs 5)) (mulu v19 (xs 8)), slli64 1#i32 (sumL [mulu (xs 4) (mulu v19 (xs 9)), mulu (xs 6) (mulu v19 (xs 7))])]
  | 4 => sumL [mulu (slli32 1#i32 (xs 0)) (xs 4), mulu (slli32 1#i32 (xs 1)) (slli32 1#i32 (xs 3)), mulu (xs 2) (xs 2), mulu (slli32 1#i32 (xs 6)) (mulu v19 (xs 8)), slli64 1#i32 (sumL [mulu (slli32 1#i32 (xs 5)) (mulu v19 (xs 9)), mulu (xs 7) (mulu v19 (xs 7))])]
  | 5 => sumL [mulu (slli32 1#i32 (xs 0)) (xs 5), mulu (slli32 1#i32 (xs 1)) (xs 4), mulu (slli32 1#i32 (xs 2)) (xs 3), mulu (slli32 1#i32 (xs 7)) (mulu v19 (xs 8)), slli64 1#i32 (mulu (xs 6) (mulu v19 (xs 9)))]
  | 6 => sumL [mulu (slli32 1#i32 (xs 0)) (xs 6), mulu (slli32 1#i32 (xs 1)) (slli32 1#i32 (xs 5)), mulu (slli32 1#i32 (xs 2)) (xs 4), mulu (slli32 1#i32 (xs 3)) (xs 3), mulu (xs 8) (mulu v19 (xs 8)), slli64 1#i32 (mulu (slli32 1#i32 (xs 7)) (mulu v19 (xs 9)))]
  | 7 => sumL [mulu (slli32 1#i32 (xs 0)) (xs 7), mulu (slli32 1#i32 (xs 1)) (xs 6), mulu (slli32 1#i32 (xs 2)) (xs 5), mulu (slli32 1#i32 (xs 3)) (xs 4), slli64 1#i32 (mulu (xs 8) (mulu v19 (xs 9)))]
  | 8 => sumL [mulu (slli32 1#i32 (xs 0)) (xs 8), mulu (slli32 1#i32 (xs 1)) (slli32 1#i32 (xs 7)), mulu (slli32 1#i32 (xs 2)) (xs 6), mulu (slli32 1#i32 (xs 3)) (slli32 1#i32 (xs 5)), mulu (xs 4) (xs 4), slli64 1#i32 (mulu (xs 9) (mulu v19 (xs 9)))]
  | 9 => sumL [mulu (slli32 1#i32 (xs 0)) (xs 9), mulu (slli32 1#i32 (xs 1)) (xs 8), mulu (slli32 1#i32 (xs 2)) (xs 7), mulu (slli32 1#i32 (xs 3)) (xs 6), mulu (slli32 1#i32 (xs 4)) (xs 5)]
  | _ => 0

/-- `2^37 p`'s limb `t`, which `square_and_negate_d` subtracts lane D from. -/
def p37 (t : Nat) : Std.I64 :=
  if t = 0 then 9223369425514659840#i64 else if t % 2 = 0 then 9223371899415822336#i64 else 4611685880988434432#i64

theorem p37_toNat (t : Nat) : (p37 t).bv.toNat = pLimb t * 2 ^ 37 := by
  simp only [p37, pLimb, limbWidth]
  split_ifs with h0 h2
  · decide
  · rw [h2]; decide
  · rw [show t % 2 = 1 by omega]; decide

/-- `Fe4::square_and_negate_d`. -/
def squareF (x : Vecs) : Vecs :=
  reduce64F fun t => blend32 192#i32 (sqSums (unpackF x) t) (sub64 (set1x64 (p37 t)) (sqSums (unpackF x) t))

theorem i1 : (1#i32 : Std.I32).bv.toNat = 1 := by decide
theorem i192 : (192#i32 : Std.I32).bv.toNat = 192 := by decide

theorem L32_slli32_one (a : BitVec 256) {k : Nat} (hk : k < 4) :
    L32 (slli32 1#i32 a) (2 * k) = 2 * L32 a (2 * k) % 2 ^ 32 := by
  rw [L32_slli32 _ _ (by omega) (by decide), i1]
  congr 1
  ring

theorem L64_slli64_one (a : BitVec 256) {k : Nat} (hk : k < 4) : L64 (slli64 1#i32 a) k = 2 * L64 a k % 2 ^ 64 := by
  rw [L64_slli64 _ _ hk (by decide), i1]
  congr 1
  ring

theorem L64_blend192 (a b : BitVec 256) {k : Nat} (hk : k < 4) :
    L64 (blend32 192#i32 a b) k = if k = 3 then L64 b k else L64 a k := by
  rw [L64_eq _ hk, L64_eq _ hk, L64_eq _ hk, L32_blend32 _ _ _ (by omega), L32_blend32 _ _ _ (by omega)]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp +decide [i192]

set_option maxHeartbeats 4000000 in
theorem L64_sqSums (x : Vecs) {k : Nat} (hk : k < 4) (hx : ∀ i < 10, 2 * limb x k i < 2 ^ 32)
    (hy : ∀ i < 10, 19 * limb x k i < 2 ^ 32) (hs : ∀ t < 10, mulSum (limb x k) (limb x k) t < 2 ^ 63) :
    ∀ t < 10, L64 (sqSums (unpackF x) t) k = mulSum (limb x k) (limb x k) t := by
  have := hx 0 (by omega); have := hx 1 (by omega); have := hx 2 (by omega); have := hx 3 (by omega)
  have := hx 4 (by omega); have := hx 5 (by omega); have := hx 6 (by omega); have := hx 7 (by omega)
  have := hx 8 (by omega); have := hx 9 (by omega)
  have := hy 0 (by omega); have := hy 1 (by omega); have := hy 2 (by omega); have := hy 3 (by omega)
  have := hy 4 (by omega); have := hy 5 (by omega); have := hy 6 (by omega); have := hy 7 (by omega)
  have := hy 8 (by omega); have := hy 9 (by omega)
  intro t ht
  have hst := hs t ht
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [sqSums, L64_sumL _ _ hk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      L64_mulu _ _ hk, L32_mulu_v19 _ hk, L32_slli32_one _ hk, L64_slli64_one _ hk, L32_unpackF_lo x hk]
    try simp (disch := omega) only [Nat.mod_eq_of_lt]
    simp only [mulSum] at hst ⊢
    ring_nf at hst ⊢
    simp (disch := omega) only [Nat.mod_eq_of_lt]
    try ring


theorem limb_squareF (x : Vecs) {k : Nat} (hk : k < 4) (hx : ∀ i < 10, 2 * limb x k i < 2 ^ 32)
    (hy : ∀ i < 10, 19 * limb x k i < 2 ^ 32) (hs : ∀ t < 10, mulSum (limb x k) (limb x k) t < 2 ^ 63)
    (hd : k = 3 → ∀ t < 10, mulSum (limb x k) (limb x k) t ≤ pLimb t * 2 ^ 37) :
    ∀ i < 10, limb (squareF x) k i = reduce64N (fun t =>
      if k = 3 then pLimb t * 2 ^ 37 - mulSum (limb x k) (limb x k) t else mulSum (limb x k) (limb x k) t) i := by
  have e := L64_sqSums x hk hx hy hs
  have hn : ∀ t < 10, natOf (fun t => blend32 192#i32 (sqSums (unpackF x) t)
      (sub64 (set1x64 (p37 t)) (sqSums (unpackF x) t))) k t =
      if k = 3 then pLimb t * 2 ^ 37 - mulSum (limb x k) (limb x k) t else mulSum (limb x k) (limb x k) t := by
    intro t ht
    simp only [natOf, L64_blend192 _ _ hk]
    split_ifs with h3
    · rw [L64_sub64 _ _ hk, L64_set1x64 _ hk, p37_toNat, e t ht]
      have := hd h3 t ht
      have := pLimb_le t
      omega
    · exact e t ht
  have hlt : ∀ t < 10, natOf (fun t => blend32 192#i32 (sqSums (unpackF x) t)
      (sub64 (set1x64 (p37 t)) (sqSums (unpackF x) t))) k t < 2 ^ 63 := by
    intro t ht
    rw [hn t ht]
    have := pLimb_le t
    have := hs t ht
    split_ifs
    · have : pLimb t * 2 ^ 37 < 2 ^ 26 * 2 ^ 37 := Nat.mul_lt_mul_of_pos_right (pLimb_lt t) (by norm_num)
      exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_le this (by norm_num))
    · omega
  intro i hi
  rw [squareF, limb_reduce64F _ hk hlt i hi]
  exact reduce64N_congr hn i hi

/-! ## `mul_small` -/

/-- `_mm256_setr_epi32`'s vector. -/
def setr (e0 e1 e2 e3 e4 e5 e6 e7 : Std.I32) : BitVec 256 :=
  e7.bv ++ e6.bv ++ e5.bv ++ e4.bv ++ e3.bv ++ e2.bv ++ e1.bv ++ e0.bv

theorem setr_eq (e0 e1 e2 e3 e4 e5 e6 e7 : Std.I32) :
    core.core_arch.x86.avx._mm256_setr_epi32 e0 e1 e2 e3 e4 e5 e6 e7 = ok (setr e0 e1 e2 e3 e4 e5 e6 e7) := rfl

theorem L32_setr (e0 e1 e2 e3 e4 e5 e6 e7 : Std.I32) {ln : Nat} (h : ln < 8) :
    L32 (setr e0 e1 e2 e3 e4 e5 e6 e7) ln = ([e0, e1, e2, e3, e4, e5, e6, e7][ln]!).bv.toNat := by
  rw [L32, setr, lane32x8_append8 _ _ _ _ _ _ _ _ h]
  rcases (by omega : ln = 0 ∨ ln = 1 ∨ ln = 2 ∨ ln = 3 ∨ ln = 4 ∨ ln = 5 ∨ ln = 6 ∨ ln = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `Fe4::mul_small`: lanes A, B, C, and D times `a`, `b`, `c`, and `d`. -/
def mulSmallF (x : Vecs) (a b c d : Std.I32) : Vecs :=
  reduce64F fun i => mulu (unpackF x i) (setr a 0#i32 b 0#i32 c 0#i32 d 0#i32)

theorem limb_mulSmallF (x : Vecs) (a b c d : Std.I32) {k : Nat} (hk : k < 4)
    (hs : ∀ t < 10, limb x k t * ([a, b, c, d][k]!).bv.toNat < 2 ^ 63) :
    ∀ i < 10, limb (mulSmallF x a b c d) k i = reduce64N (fun t => limb x k t * ([a, b, c, d][k]!).bv.toNat) i := by
  have hn : ∀ t, natOf (fun i => mulu (unpackF x i) (setr a 0#i32 b 0#i32 c 0#i32 d 0#i32)) k t =
      limb x k t * ([a, b, c, d][k]!).bv.toNat := by
    intro t
    simp only [natOf, L64_mulu _ _ hk, L32_unpackF_lo x hk, L32_setr _ _ _ _ _ _ _ _ (by omega : 2 * k < 8)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  intro i hi
  rw [mulSmallF, limb_reduce64F _ hk (fun j hj => by rw [hn j]; exact hs j hj) i hi]
  congr 1
  funext t
  exact hn t

end Avx2Field

end rind.x86_64
