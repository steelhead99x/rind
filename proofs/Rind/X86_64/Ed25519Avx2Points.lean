module
public import Rind.X86_64.Ed25519Avx2Field
@[expose] public section
open Aeneas Aeneas.Std rind.simd rind.spec rind.spec.Avx2 rind.edwards

/-!
# The AVX2 multiplication's point operations

`low::x86_64::edwards25519_msm_avx2`'s `Extended::double` and `add`, and
`Cached::from` and `neg`, modelled over `Rind.X86_64.Ed25519Avx2Field`'s
field operations, with the shuffle controls and blend masks they apply. Each
keeps every limb within `R`, the bound `reduce64` leaves, or for a cached
point within `2p`'s limbs, and computes dalek's formulas, which
`Rind/Ed25519Points.lean` proves give the group's double, sum, and negation.
`Rind.X86_64.Ed25519Avx2Lanes` proves the translated operations compute
these models.
-/

namespace rind.x86_64

namespace Avx2Points

open Avx2Vec Avx2Field

/-- Lane `k`'s field element. -/
def valOf (x : Vecs) (k : Nat) : Fp := (val10 (limb x k) : Fp)

/-- Every limb of lane `k` at most `b k i`. -/
def Bnd (x : Vecs) (b : Nat → Nat → Nat) : Prop := ∀ k < 4, ∀ i < 10, limb x k i ≤ b k i

theorem R_le (i : Nat) : R i ≤ 2 ^ 26 + 2 ^ 17 := by
  simp only [R, limbWidth]
  have := Nat.pow_le_pow_right (by norm_num : 2 > 0) (by omega : 26 - i % 2 ≤ 26)
  omega

theorem pLimb_le_R (i : Nat) : pLimb i ≤ R i := by
  simp only [pLimb, R, limbWidth]
  split_ifs with h
  · subst h; norm_num
  · have := Nat.one_le_two_pow (n := 26 - i % 2)
    omega

/-! ## Controls and blends -/

/-- The vector of a shuffle's control. -/
def ctl (l : List Nat) : BitVec 256 := ofLanes32x8 fun i => BitVec.ofNat 32 (l[i]!)

theorem L32_ctl (l : List Nat) {i : Nat} (hi : i < 8) (hl : ∀ j < 8, l[j]! < 8) : L32 (ctl l) i = l[i]! := by
  rw [L32, ctl, lane32x8_ofLanes32x8 _ hi, BitVec.toNat_ofNat]
  have := hl i hi
  omega

/-- Moves by a control, checked lane by lane. -/
theorem moves_of (l : List Nat) (π : List Nat) (hl : ∀ j < 8, l[j]! < 8)
    (h : ∀ k < 4, ∀ par < 2, l[limbLane k par]! % 8 = limbLane π[k]! par) : Moves (ctl l) (fun k => π[k]!) := by
  intro k hk par hp
  rw [L32_ctl _ (limbLane_lt hk par) hl]
  exact h k hk par hp

def ABAB := [0, 1, 2, 3, 0, 1, 2, 3]
def BADC := [1, 0, 3, 2, 5, 4, 7, 6]
def AAAA := [0, 0, 2, 2, 0, 0, 2, 2]
def BBBB := [1, 1, 3, 3, 1, 1, 3, 3]
def CACA := [4, 0, 6, 2, 4, 0, 6, 2]
def DBBD := [5, 1, 7, 3, 1, 5, 3, 7]
def ADDA := [0, 5, 2, 7, 5, 0, 7, 2]
def CBCB := [4, 1, 6, 3, 4, 1, 6, 3]
def BACD := [1, 0, 3, 2, 4, 5, 6, 7]
def ABDC := [0, 1, 2, 3, 5, 4, 7, 6]

theorem mv_ABAB : Moves (ctl ABAB) (fun k => [0, 1, 0, 1][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_BADC : Moves (ctl BADC) (fun k => [1, 0, 3, 2][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_AAAA : Moves (ctl AAAA) (fun k => [0, 0, 0, 0][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_BBBB : Moves (ctl BBBB) (fun k => [1, 1, 1, 1][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_CACA : Moves (ctl CACA) (fun k => [2, 0, 2, 0][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_DBBD : Moves (ctl DBBD) (fun k => [3, 1, 1, 3][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_ADDA : Moves (ctl ADDA) (fun k => [0, 3, 3, 0][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_CBCB : Moves (ctl CBCB) (fun k => [2, 1, 2, 1][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_BACD : Moves (ctl BACD) (fun k => [1, 0, 2, 3][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_ABDC : Moves (ctl ABDC) (fun k => [0, 1, 3, 2][k]!) :=
  moves_of _ _ (by decide) (by decide)

/-- A blend of whole lanes: lane `k` from `y` where `sel` holds. -/
theorem limb_blendF' (LANES : Std.I32) (sel : List Bool)
    (h : ∀ k < 4, ∀ par < 2, (LANES.bv.toNat % 256).testBit (limbLane k par) = sel[k]!) (x y : Vecs) {k : Nat}
    (hk : k < 4) (i : Nat) : limb (blendF LANES x y) k i = if sel[k]! then limb y k i else limb x k i := by
  rw [limb_blendF _ _ _ hk, ← limbLane_mod k i, h k hk (i % 2) (Nat.mod_lt _ (by omega))]

theorem bl_A_C : ∀ k < 4, ∀ par < 2, ((85#i32 : Std.I32).bv.toNat % 256).testBit (limbLane k par) =
    [true, false, true, false][k]! := by decide
theorem bl_AB : ∀ k < 4, ∀ par < 2, ((15#i32 : Std.I32).bv.toNat % 256).testBit (limbLane k par) =
    [true, true, false, false][k]! := by decide
theorem bl_C : ∀ k < 4, ∀ par < 2, ((80#i32 : Std.I32).bv.toNat % 256).testBit (limbLane k par) =
    [false, false, true, false][k]! := by decide
theorem bl_D : ∀ k < 4, ∀ par < 2, ((160#i32 : Std.I32).bv.toNat % 256).testBit (limbLane k par) =
    [false, false, false, true][k]! := by decide
theorem bl_AD : ∀ k < 4, ∀ par < 2, ((165#i32 : Std.I32).bv.toNat % 256).testBit (limbLane k par) =
    [true, false, false, true][k]! := by decide
theorem bl_BC : ∀ k < 4, ∀ par < 2, ((90#i32 : Std.I32).bv.toNat % 256).testBit (limbLane k par) =
    [false, true, true, false][k]! := by decide

/-- The zero `Fe4`. -/
def zeroF : Vecs := fun _ => 0

theorem limb_zeroF (k i : Nat) : limb zeroF k i = 0 := by
  simp [limb, zeroF, L32, lane32x8]

/-! ## Values and bounds through the field operations -/

theorem Bnd.mono {x : Vecs} {b b' : Nat → Nat → Nat} (h : Bnd x b)
    (hb : ∀ k < 4, ∀ i < 10, b k i ≤ b' k i) : Bnd x b' :=
  fun k hk i hi => le_trans (h k hk i hi) (hb k hk i hi)

theorem valOf_congr {x y : Vecs} {k l : Nat} (h : ∀ i < 10, limb x k i = limb y l i) :
    valOf x k = valOf y l := by
  simp only [valOf, val10_congr h]

theorem R_le_two_pLimb (i : Nat) : R i ≤ 2 * pLimb i := by
  simp only [pLimb, R, limbWidth]
  split_ifs with h
  · subst h; norm_num
  · have := Nat.pow_le_pow_right (by norm_num : 2 > 0) (by omega : 17 + 1 ≤ 26 - i % 2)
    rw [pow_succ] at this
    have : 2 ^ (26 - i % 2) = 2 * 2 ^ (26 - i % 2 - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-- Limbs within `c` times `p`'s subtracted from them: their negation. -/
theorem val10_c_sub {c : Nat} {l : Nat → Nat} (h : ∀ i < 10, l i ≤ c * pLimb i) :
    ((val10 (fun i => c * pLimb i - l i) : Nat) : Fp) = -(val10 l : Fp) := by
  have e := val10_sub (a := fun i => c * pLimb i) (s := l) h
  rw [val10_pLimb] at e
  have e' := congrArg (fun n : Nat => (n : Fp)) e
  simp only [Nat.cast_add, Nat.cast_mul, cast_p, mul_zero] at e'
  linear_combination e'

theorem shuffleF_spec {c : BitVec 256} {π : Nat → Nat} (hc : Moves c π) (hπ : ∀ k < 4, π k < 4)
    {x : Vecs} {b : Nat → Nat → Nat} (hx : Bnd x b) :
    Bnd (shuffleF c x) (fun k i => b (π k) i) ∧ ∀ k < 4, valOf (shuffleF c x) k = valOf x (π k) :=
  ⟨fun k hk i hi => by rw [limb_shuffleF c π hc x hk]; exact hx _ (hπ k hk) i hi,
    fun k hk => valOf_congr fun i _ => limb_shuffleF c π hc x hk i⟩

theorem blendF_spec (LANES : Std.I32) (sel : List Bool)
    (h : ∀ k < 4, ∀ par < 2, (LANES.bv.toNat % 256).testBit (limbLane k par) = sel[k]!) {x y : Vecs}
    {b b' : Nat → Nat → Nat} (hx : Bnd x b) (hy : Bnd y b') :
    Bnd (blendF LANES x y) (fun k i => if sel[k]! then b' k i else b k i) ∧
      ∀ k < 4, valOf (blendF LANES x y) k = if sel[k]! then valOf y k else valOf x k := by
  refine ⟨fun k hk i hi => ?_, fun k hk => ?_⟩
  · dsimp only
    rw [limb_blendF' LANES sel h x y hk]
    split_ifs
    · exact hy k hk i hi
    · exact hx k hk i hi
  · split_ifs with hs
    · exact valOf_congr fun i _ => by simp only [limb_blendF' LANES sel h x y hk, hs, ↓reduceIte]
    · exact valOf_congr fun i _ => by simp only [limb_blendF' LANES sel h x y hk, hs, ↓reduceIte, Bool.false_eq_true]

theorem addF_spec {x y : Vecs} {b b' : Nat → Nat → Nat} (hx : Bnd x b) (hy : Bnd y b')
    (h : ∀ k < 4, ∀ i < 10, b k i + b' k i < 2 ^ 32) :
    Bnd (addF x y) (fun k i => b k i + b' k i) ∧
      ∀ k < 4, valOf (addF x y) k = valOf x k + valOf y k := by
  have e : ∀ k < 4, ∀ i < 10, limb (addF x y) k i = limb x k i + limb y k i := fun k hk i hi => by
    rw [limb_addF x y hk, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.add_le_add (hx k hk i hi) (hy k hk i hi))
      (h k hk i hi))]
  refine ⟨fun k hk i hi => ?_, fun k hk => ?_⟩
  · rw [e k hk i hi]
    exact Nat.add_le_add (hx k hk i hi) (hy k hk i hi)
  · simp only [valOf]
    rw [val10_congr (e k hk), val10_add, Nat.cast_add]

theorem negLazyF_spec {x : Vecs} {b : Nat → Nat → Nat} (hx : Bnd x b)
    (h : ∀ k < 4, ∀ i < 10, b k i ≤ 2 * pLimb i) :
    Bnd (negLazyF x) (fun _ i => 2 * pLimb i) ∧ ∀ k < 4, valOf (negLazyF x) k = -valOf x k := by
  have e : ∀ k < 4, ∀ i < 10, limb (negLazyF x) k i = 2 * pLimb i - limb x k i := fun k hk i hi => by
    rw [limb_negLazyF x hk]
    have h1 := le_trans (hx k hk i hi) (h k hk i hi)
    have h2 := pLimb_lt i
    have h3 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
    have h4 : (2 : Nat) ^ 26 = 67108864 := by norm_num
    rw [h3]
    rw [h4] at h2
    omega
  refine ⟨fun k hk i hi => by dsimp only; rw [e k hk i hi]; omega, fun k hk => ?_⟩
  simp only [valOf]
  rw [val10_congr (e k hk)]
  exact val10_c_sub fun i hi => le_trans (hx k hk i hi) (h k hk i hi)

theorem mulF_spec {x y : Vecs} {b b' : Nat → Nat → Nat} (hx : Bnd x b) (hy : Bnd y b')
    (h2 : ∀ k < 4, ∀ i < 10, 2 * b k i < 2 ^ 32) (h19 : ∀ k < 4, ∀ i < 10, 19 * b' k i < 2 ^ 32)
    (hs : ∀ k < 4, ∀ t < 10, mulSum (b k) (b' k) t < 2 ^ 63) :
    Bnd (mulF x y) (fun _ i => R i) ∧ ∀ k < 4, valOf (mulF x y) k = valOf x k * valOf y k := by
  have hs' : ∀ k < 4, ∀ t < 10, mulSum (limb x k) (limb y k) t < 2 ^ 63 := fun k hk t ht =>
    lt_of_le_of_lt (mulSum_mono (hx k hk) (hy k hk) t ht) (hs k hk t ht)
  have e : ∀ k < 4, ∀ i < 10, limb (mulF x y) k i = reduce64N (mulSum (limb x k) (limb y k)) i :=
    fun k hk => limb_mulF x y hk
      (fun i hi => lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hx k hk i hi)) (h2 k hk i hi))
      (fun i hi => lt_of_le_of_lt (Nat.mul_le_mul_left 19 (hy k hk i hi)) (h19 k hk i hi)) (hs' k hk)
  refine ⟨fun k hk i hi => ?_, fun k hk => ?_⟩
  · rw [e k hk i hi]
    exact le_of_lt (reduce64N_lt _ (hs' k hk) i hi)
  · simp only [valOf]
    rw [val10_congr (e k hk), val10_reduce64N, val10_mulSum]

theorem squareF_spec {x : Vecs} {b : Nat → Nat → Nat} (hx : Bnd x b)
    (h19 : ∀ k < 4, ∀ i < 10, 19 * b k i < 2 ^ 32)
    (hs : ∀ k < 4, ∀ t < 10, mulSum (b k) (b k) t < 2 ^ 63)
    (hd : ∀ t < 10, mulSum (b 3) (b 3) t ≤ pLimb t * 2 ^ 37) :
    Bnd (squareF x) (fun _ i => R i) ∧
      ∀ k < 4, valOf (squareF x) k = if k = 3 then -(valOf x k ^ 2) else valOf x k ^ 2 := by
  have hs' : ∀ k < 4, ∀ t < 10, mulSum (limb x k) (limb x k) t < 2 ^ 63 := fun k hk t ht =>
    lt_of_le_of_lt (mulSum_mono (hx k hk) (hx k hk) t ht) (hs k hk t ht)
  have hd' : ∀ t < 10, mulSum (limb x 3) (limb x 3) t ≤ pLimb t * 2 ^ 37 := fun t ht =>
    le_trans (mulSum_mono (hx 3 (by omega)) (hx 3 (by omega)) t ht) (hd t ht)
  have e : ∀ k < 4, ∀ i < 10, limb (squareF x) k i = reduce64N (fun t =>
      if k = 3 then pLimb t * 2 ^ 37 - mulSum (limb x k) (limb x k) t
      else mulSum (limb x k) (limb x k) t) i := fun k hk =>
    limb_squareF x hk (fun i hi => by have := h19 k hk i hi; have := hx k hk i hi; omega)
      (fun i hi => lt_of_le_of_lt (Nat.mul_le_mul_left 19 (hx k hk i hi)) (h19 k hk i hi)) (hs' k hk)
      (fun h3 => by subst h3; exact hd')
  refine ⟨fun k hk i hi => ?_, fun k hk => ?_⟩
  · rw [e k hk i hi]
    refine le_of_lt (reduce64N_lt _ (fun t ht => ?_) i hi)
    split_ifs
    · have : pLimb t * 2 ^ 37 < 2 ^ 26 * 2 ^ 37 := Nat.mul_lt_mul_of_pos_right (pLimb_lt t) (by norm_num)
      exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_le this (by norm_num))
    · exact hs' k hk t ht
  · simp only [valOf]
    rw [val10_congr (e k hk), val10_reduce64N]
    split_ifs with h3
    · subst h3
      rw [val10_congr (z' := fun t => 2 ^ 37 * pLimb t - mulSum (limb x 3) (limb x 3) t)
        (fun t _ => by simp only [Nat.mul_comm]),
        val10_c_sub (fun t ht => by rw [Nat.mul_comm]; exact hd' t ht), val10_mulSum]
      ring
    · rw [val10_mulSum]
      ring

theorem i121666 : (121666#i32 : Std.I32).bv.toNat = 121666 := by decide
theorem i243332 : (243332#i32 : Std.I32).bv.toNat = 243332 := by decide
theorem i243330 : (243330#i32 : Std.I32).bv.toNat = 243330 := by decide

theorem mulSmallF_spec {x : Vecs} (a b c d : Std.I32) {bx : Nat → Nat → Nat} (hx : Bnd x bx)
    (hs : ∀ k < 4, ∀ t < 10, bx k t * ([a, b, c, d][k]!).bv.toNat < 2 ^ 63) :
    Bnd (mulSmallF x a b c d) (fun _ i => R i) ∧
      ∀ k < 4, valOf (mulSmallF x a b c d) k = valOf x k * (([a, b, c, d][k]!).bv.toNat : Fp) := by
  have hs' : ∀ k < 4, ∀ t < 10, limb x k t * ([a, b, c, d][k]!).bv.toNat < 2 ^ 63 := fun k hk t ht =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (hx k hk t ht)) (hs k hk t ht)
  have e := fun k (hk : k < 4) => limb_mulSmallF x a b c d hk (hs' k hk)
  refine ⟨fun k hk i hi => ?_, fun k hk => ?_⟩
  · rw [e k hk i hi]
    exact le_of_lt (reduce64N_lt _ (hs' k hk) i hi)
  · simp only [valOf]
    rw [val10_congr (e k hk), val10_reduce64N, val10_mul, Nat.cast_mul]

/-! ## An `Fe4`'s vectors -/

/-- The five vectors of an `Fe4`, the rest zero, as each translated
operation returns them. -/
def trunc (v : Vecs) : Vecs := fun j => if j < 5 then v j else 0

theorem limb_trunc (v : Vecs) {k i : Nat} (hi : i < 10) : limb (trunc v) k i = limb v k i := by
  simp [limb, trunc, show i / 2 < 5 by omega]

theorem Bnd.trunc {v : Vecs} {b : Nat → Nat → Nat} (h : Bnd v b) : Bnd (trunc v) b :=
  fun k hk i hi => by rw [limb_trunc v hi]; exact h k hk i hi

@[simp] theorem valOf_trunc (v : Vecs) (k : Nat) : valOf (trunc v) k = valOf v k := by
  simp only [valOf]
  rw [val10_congr fun i hi => limb_trunc v hi]

/-- `Fe4::neg`: `16p` less each limb, carried once by `reduce`. -/
def negF (x : Vecs) : Vecs := trunc (reduceF (trunc fun j => sub32 (pTimes 16 j) (x j)))

theorem reduceN_le (x : Nat → Nat) (hx : ∀ i < 10, x i < 2 ^ 32) : ∀ i < 10, reduceN x i ≤ R i := by
  have h0 := hx 0 (by omega); have h1 := hx 1 (by omega); have h2 := hx 2 (by omega)
  have h3 := hx 3 (by omega); have h4 := hx 4 (by omega); have h5 := hx 5 (by omega)
  have h6 := hx 6 (by omega); have h7 := hx 7 (by omega); have h8 := hx 8 (by omega)
  have h9 := hx 9 (by omega)
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [reduceN, R, limbWidth] <;> norm_num at * <;> omega

theorem negF_spec {x : Vecs} {b : Nat → Nat → Nat} (hx : Bnd x b)
    (h : ∀ k < 4, ∀ i < 10, b k i ≤ 16 * pLimb i) :
    Bnd (negF x) (fun _ i => R i) ∧ ∀ k < 4, valOf (negF x) k = -valOf x k := by
  have e1 : ∀ k < 4, ∀ i < 10, limb (trunc fun j => sub32 (pTimes 16 j) (x j)) k i =
      16 * pLimb i - limb x k i := fun k hk i hi => by
    rw [limb_trunc _ hi]
    simp only [limb]
    rw [L32_sub32 _ _ (limbLane_lt hk i), L32_pTimes (limbLane_lt hk i) (by norm_num), limbLane_div hk,
      show 2 * (i / 2) + i % 2 = i by omega]
    have h1 := le_trans (hx k hk i hi) (h k hk i hi)
    have h2 := pLimb_lt i
    have h3 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
    have h4 : (2 : Nat) ^ 26 = 67108864 := by norm_num
    simp only [limb] at h1
    rw [h3]
    rw [h4] at h2
    omega
  have e : ∀ k < 4, ∀ i < 10, limb (negF x) k i =
      reduceN (fun i => 16 * pLimb i - limb x k i) i := fun k hk i hi => by
    rw [negF, limb_trunc _ hi, limb_reduceF _ hk hi]
    simp only [reduceN]
    split_ifs with h0
    · subst h0; rw [e1 k hk 0 (by omega), e1 k hk 9 (by omega)]
    · rw [e1 k hk i hi, e1 k hk (i - 1) (by omega)]
  have hlt : ∀ k < 4, ∀ i < 10, 16 * pLimb i - limb x k i < 2 ^ 32 := fun k hk i hi => by
    have := pLimb_lt i
    have : 16 * pLimb i < 2 ^ 32 := by omega
    omega
  refine ⟨fun k hk i hi => ?_, fun k hk => ?_⟩
  · rw [e k hk i hi]
    exact reduceN_le _ (hlt k hk) i hi
  · simp only [valOf]
    rw [val10_congr (e k hk), val10_reduceN]
    exact val10_c_sub fun i hi => le_trans (hx k hk i hi) (h k hk i hi)

/-! ## `diff_sum` -/

/-- `Fe4::diff_sum`: `(B - A, B + A, D - C, D + C)`. -/
def diffSumF (x : Vecs) : Vecs :=
  trunc (addF (trunc (shuffleF (ctl BADC) x)) (trunc (blendF 85#i32 x (trunc (negLazyF x)))))

theorem diffSumF_spec {x : Vecs} (hx : Bnd x (fun _ i => R i)) :
    Bnd (diffSumF x) (fun _ i => 3 * R i) ∧
      valOf (diffSumF x) 0 = valOf x 1 - valOf x 0 ∧ valOf (diffSumF x) 1 = valOf x 1 + valOf x 0 ∧
      valOf (diffSumF x) 2 = valOf x 3 - valOf x 2 ∧ valOf (diffSumF x) 3 = valOf x 3 + valOf x 2 := by
  obtain ⟨hb1, hv1⟩ := shuffleF_spec mv_BADC (by decide) hx
  obtain ⟨hb2, hv2⟩ := negLazyF_spec hx (fun _ _ i _ => R_le_two_pLimb i)
  obtain ⟨hb3, hv3⟩ := blendF_spec 85#i32 [true, false, true, false] bl_A_C hx hb2.trunc
  obtain ⟨hb4, hv4⟩ := addF_spec hb1.trunc hb3.trunc (by decide +kernel)
  refine ⟨hb4.trunc.mono (by decide +kernel), ?_⟩
  simp (disch := decide) only [diffSumF, valOf_trunc, hv4, hv1, hv3, hv2, List.getElem!_cons_zero,
    List.getElem!_cons_succ, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-! ## The point operations -/

/-- `Cached::neg`. -/
def cnegF (x : Vecs) : Vecs :=
  trunc (blendF 160#i32 (trunc (shuffleF (ctl BACD) x)) (trunc (negLazyF (trunc (shuffleF (ctl BACD) x)))))

theorem cnegF_spec {x : Vecs} (hx : Bnd x (fun _ i => 2 * pLimb i)) :
    Bnd (cnegF x) (fun _ i => 2 * pLimb i) ∧
      ∀ {P : Point dF}, IsCached P (valOf x 0) (valOf x 1) (valOf x 2) (valOf x 3) →
        IsCached (-P) (valOf (cnegF x) 0) (valOf (cnegF x) 1) (valOf (cnegF x) 2) (valOf (cnegF x) 3) := by
  obtain ⟨hb1, hv1⟩ := shuffleF_spec mv_BACD (by decide) hx
  obtain ⟨hb2, hv2⟩ := negLazyF_spec hb1.trunc (fun _ _ _ _ => le_refl _)
  obtain ⟨hb3, hv3⟩ := blendF_spec 160#i32 [false, false, false, true] bl_D hb1.trunc hb2.trunc
  refine ⟨hb3.trunc.mono (fun k _ i _ => by split_ifs <;> exact le_refl _), fun hP => ?_⟩
  simp (disch := decide) only [cnegF, valOf_trunc, hv3, hv2, hv1, List.getElem!_cons_zero,
    List.getElem!_cons_succ, Bool.false_eq_true, ↓reduceIte]
  exact hP.neg

theorem bnd_zeroF : Bnd zeroF (fun _ _ => 0) := fun k _ i _ => by rw [limb_zeroF]

theorem valOf_zeroF (k : Nat) : valOf zeroF k = 0 := by
  simp [valOf, limb_zeroF, val10]

/-- `Extended::double`. -/
def doubleF (x : Vecs) : Vecs :=
  let t0 := trunc (shuffleF (ctl ABAB) x)
  let t1 := trunc (shuffleF (ctl BADC) t0)
  let t0 := trunc (blendF 160#i32 x (trunc (addF t0 t1)))
  let t1 := trunc (squareF t0)
  let s1 := trunc (shuffleF (ctl AAAA) t1)
  let s2 := trunc (shuffleF (ctl BBBB) t1)
  let t0 := trunc (blendF 80#i32 zeroF (trunc (addF t1 t1)))
  let t0 := trunc (blendF 160#i32 t0 t1)
  let t0 := trunc (addF t0 s1)
  let t0 := trunc (addF t0 (trunc (blendF 165#i32 zeroF s2)))
  let t0 := trunc (addF t0 (trunc (blendF 90#i32 zeroF (trunc (negLazyF s2)))))
  trunc (mulF (trunc (shuffleF (ctl CACA) t0)) (trunc (shuffleF (ctl DBBD) t0)))

theorem doubleF_spec {x : Vecs} (hx : Bnd x (fun _ i => R i)) :
    Bnd (doubleF x) (fun _ i => R i) ∧
      ∀ {P : Point dF}, IsExtended P (valOf x 0) (valOf x 1) (valOf x 2) (valOf x 3) →
        IsExtended (P + P) (valOf (doubleF x) 0) (valOf (doubleF x) 1) (valOf (doubleF x) 2)
          (valOf (doubleF x) 3) := by
  obtain ⟨hb1, hv1⟩ := shuffleF_spec mv_ABAB (by decide) hx
  obtain ⟨hb2, hv2⟩ := shuffleF_spec mv_BADC (by decide) hb1.trunc
  obtain ⟨hb3, hv3⟩ := addF_spec hb1.trunc hb2.trunc (by decide +kernel)
  obtain ⟨hb4, hv4⟩ := blendF_spec 160#i32 [false, false, false, true] bl_D hx hb3.trunc
  obtain ⟨hb5, hv5⟩ := squareF_spec hb4.trunc (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨hb6, hv6⟩ := shuffleF_spec mv_AAAA (by decide) hb5.trunc
  obtain ⟨hb7, hv7⟩ := shuffleF_spec mv_BBBB (by decide) hb5.trunc
  obtain ⟨hb8, hv8⟩ := addF_spec hb5.trunc hb5.trunc (by decide +kernel)
  obtain ⟨hb9, hv9⟩ := blendF_spec 80#i32 [false, false, true, false] bl_C bnd_zeroF hb8.trunc
  obtain ⟨hb10, hv10⟩ := blendF_spec 160#i32 [false, false, false, true] bl_D hb9.trunc hb5.trunc
  obtain ⟨hb11, hv11⟩ := addF_spec hb10.trunc hb6.trunc (by decide +kernel)
  obtain ⟨hb12, hv12⟩ := blendF_spec 165#i32 [true, false, false, true] bl_AD bnd_zeroF hb7.trunc
  obtain ⟨hb13, hv13⟩ := addF_spec hb11.trunc hb12.trunc (by decide +kernel)
  obtain ⟨hb14, hv14⟩ := negLazyF_spec hb7.trunc (fun _ _ i _ => R_le_two_pLimb i)
  obtain ⟨hb15, hv15⟩ := blendF_spec 90#i32 [false, true, true, false] bl_BC bnd_zeroF hb14.trunc
  obtain ⟨hb16, hv16⟩ := addF_spec hb13.trunc hb15.trunc (by decide +kernel)
  obtain ⟨hb17, hv17⟩ := shuffleF_spec mv_CACA (by decide) hb16.trunc
  obtain ⟨hb18, hv18⟩ := shuffleF_spec mv_DBBD (by decide) hb16.trunc
  obtain ⟨hb19, hv19⟩ := mulF_spec hb17.trunc hb18.trunc (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  refine ⟨hb19.trunc, fun hP => ?_⟩
  have h := hP.double
  simp only at h
  simp (disch := decide) only [doubleF, valOf_trunc, hv19, hv18, hv17, hv16, hv15, hv14, hv13, hv12, hv11,
    hv10, hv9, hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1, valOf_zeroF, List.getElem!_cons_zero,
    List.getElem!_cons_succ, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]
  convert h using 1 <;> ring

/-- `Extended::add`. -/
def addPF (x c : Vecs) : Vecs :=
  let t := trunc (blendF 15#i32 x (diffSumF x))
  let t := trunc (mulF t c)
  let t := diffSumF (trunc (shuffleF (ctl ABDC) t))
  trunc (mulF (trunc (shuffleF (ctl ADDA) t)) (trunc (shuffleF (ctl CBCB) t)))

theorem addPF_spec {x c : Vecs} (hx : Bnd x (fun _ i => R i)) (hc : Bnd c (fun _ i => 2 * pLimb i)) :
    Bnd (addPF x c) (fun _ i => R i) ∧
      ∀ {P Q : Point dF}, IsExtended P (valOf x 0) (valOf x 1) (valOf x 2) (valOf x 3) →
        IsCached Q (valOf c 0) (valOf c 1) (valOf c 2) (valOf c 3) →
        IsExtended (P + Q) (valOf (addPF x c) 0) (valOf (addPF x c) 1) (valOf (addPF x c) 2)
          (valOf (addPF x c) 3) := by
  obtain ⟨hb1, hv1⟩ := diffSumF_spec hx
  obtain ⟨hb2, hv2⟩ := blendF_spec 15#i32 [true, true, false, false] bl_AB hx hb1
  obtain ⟨hb3, hv3⟩ := mulF_spec hb2.trunc hc (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨hb4, hv4⟩ := shuffleF_spec mv_ABDC (by decide) hb3.trunc
  obtain ⟨hb5, hv5⟩ := diffSumF_spec hb4.trunc
  obtain ⟨hb6, hv6⟩ := shuffleF_spec mv_ADDA (by decide) hb5
  obtain ⟨hb7, hv7⟩ := shuffleF_spec mv_CBCB (by decide) hb5
  obtain ⟨hb8, hv8⟩ := mulF_spec hb6.trunc hb7.trunc (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  refine ⟨hb8.trunc, fun hP hQ => ?_⟩
  have h := hP.add hQ
  simp only at h
  obtain ⟨e0, e1, e2, e3⟩ := hv1
  obtain ⟨f0, f1, f2, f3⟩ := hv5
  simp (disch := decide) only [addPF, valOf_trunc, hv8, hv7, hv6, f0, f1, f2, f3, hv4, hv3, hv2, e0, e1,
    List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.false_eq_true, ↓reduceIte]
  convert h using 1
  ring

/-- `Cached::from`. -/
def fromF (x : Vecs) : Vecs :=
  let t := trunc (blendF 15#i32 x (diffSumF x))
  let t := trunc (mulSmallF t 121666#i32 121666#i32 243332#i32 243330#i32)
  trunc (blendF 160#i32 t (negF t))

theorem fromF_spec {x : Vecs} (hx : Bnd x (fun _ i => R i)) :
    Bnd (fromF x) (fun _ i => 2 * pLimb i) ∧
      ∀ {P : Point dF}, IsExtended P (valOf x 0) (valOf x 1) (valOf x 2) (valOf x 3) →
        IsCached P (valOf (fromF x) 0) (valOf (fromF x) 1) (valOf (fromF x) 2) (valOf (fromF x) 3) := by
  obtain ⟨hb1, hv1⟩ := diffSumF_spec hx
  obtain ⟨hb2, hv2⟩ := blendF_spec 15#i32 [true, true, false, false] bl_AB hx hb1
  obtain ⟨hb3, hv3⟩ := mulSmallF_spec 121666#i32 121666#i32 243332#i32 243330#i32 hb2.trunc
    (by decide +kernel)
  obtain ⟨hb4, hv4⟩ := negF_spec hb3.trunc (fun _ _ i _ => le_trans (R_le_two_pLimb i) (by omega))
  obtain ⟨hb5, hv5⟩ := blendF_spec 160#i32 [false, false, false, true] bl_D hb3.trunc hb4
  refine ⟨hb5.trunc.mono (fun k _ i _ => by have := R_le_two_pLimb i; split_ifs <;> omega), fun hP => ?_⟩
  have h := hP.cached
  obtain ⟨e0, e1, e2, e3⟩ := hv1
  simp (disch := decide) only [fromF, valOf_trunc, hv5, hv4, hv3, hv2, e0, e1, List.getElem!_cons_zero,
    List.getElem!_cons_succ, Bool.false_eq_true, ↓reduceIte, i121666, i243332, i243330]
  convert h using 1 <;> push_cast <;> ring

end Avx2Points

end rind.x86_64
