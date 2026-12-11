module
public import Rind.X86_64.Simd
public import Rind.Ed25519Avx2Arith
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd

/-!
# The AVX2 intrinsics of Ed25519's multiplication, lane by lane

`low::x86_64::edwards25519_msm_avx2` computes on each lane of a vector
alone but for its shuffles: these state the lanes of each vector
`Rind.X86_64.Simd`'s models build, as natural numbers, one 32-bit lane
(`lane32x8`) or one 64-bit lane (`lane64x4`) at a time, so `simp` can push a
lane through a chain of intrinsics and `omega` finish.
-/

namespace rind.x86_64

namespace Avx2Vec

theorem toNat_append' {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-! ## Lanes of the lane constructors -/

theorem lane32x8_ofLanes32x8 (f : Nat → BitVec 32) {i : Nat} (hi : i < 8) :
    lane32x8 (ofLanes32x8 f) i = f i := by
  have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt; have := (f 3).isLt
  have := (f 4).isLt; have := (f 5).isLt; have := (f 6).isLt; have := (f 7).isLt
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [lane32x8, ofLanes32x8, BitVec.extractLsb'_toNat, toNat_append',
      Nat.shiftRight_eq_div_pow] <;> omega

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

theorem toNat_lane32x8_ofLanes64x4 (f : Nat → BitVec 64) {i : Nat} (hi : i < 8) :
    (lane32x8 (ofLanes64x4 f) i).toNat =
      if i % 2 = 0 then (f (i / 2)).toNat % 2 ^ 32 else (f (i / 2)).toNat / 2 ^ 32 := by
  have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt; have := (f 3).isLt
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [lane32x8, ofLanes64x4, BitVec.extractLsb'_toNat, toNat_append',
      Nat.shiftRight_eq_div_pow] <;> norm_num <;> omega

theorem toNat_lane64x4_ofLanes32x8 (f : Nat → BitVec 32) {k : Nat} (hk : k < 4) :
    (lane64x4 (ofLanes32x8 f) k).toNat = (f (2 * k)).toNat + (f (2 * k + 1)).toNat * 2 ^ 32 := by
  rw [toNat_lane64x4 _ hk, lane32x8_ofLanes32x8 _ (by omega), lane32x8_ofLanes32x8 _ (by omega)]

theorem lane32x8_ofHalves (f : Nat → BitVec 128) {i : Nat} (hi : i < 8) :
    lane32x8 (ofHalves f) i = lane32 (f (i / 4)) (i % 4) := by
  have := (f 0).isLt; have := (f 1).isLt
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [lane32x8, lane32, ofHalves, BitVec.extractLsb'_toNat, toNat_append',
      Nat.shiftRight_eq_div_pow] <;> norm_num <;> omega

theorem lane32_ofLanes32 (f : Nat → BitVec 32) {i : Nat} (hi : i < 4) :
    lane32 (ofLanes32 f) i = f i := by
  have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt; have := (f 3).isLt
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp only [lane32, ofLanes32, BitVec.extractLsb'_toNat, toNat_append',
      Nat.shiftRight_eq_div_pow] <;> omega

theorem lane32_append4 (a b c d : BitVec 32) {i : Nat} (hi : i < 4) :
    lane32 (a ++ b ++ c ++ d) i = [d, c, b, a][i]! := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp only [lane32, BitVec.extractLsb'_toNat, toNat_append', Nat.shiftRight_eq_div_pow] <;>
    norm_num <;> omega

theorem lane32_half (x : BitVec 256) {j i : Nat} (hj : j < 2) (hi : i < 4) :
    lane32 (half x j) i = lane32x8 x (4 * j + i) := by
  have := x.isLt
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp only [lane32, half, lane32x8, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;> omega

theorem lane32x8_append8 (e7 e6 e5 e4 e3 e2 e1 e0 : BitVec 32) {i : Nat} (hi : i < 8) :
    lane32x8 (e7 ++ e6 ++ e5 ++ e4 ++ e3 ++ e2 ++ e1 ++ e0) i = [e0, e1, e2, e3, e4, e5, e6, e7][i]! :=
  lane32x8_ofLanes32x8 (fun i => [e0, e1, e2, e3, e4, e5, e6, e7][i]!) hi

theorem lane32x8_and (a b : BitVec 256) (i : Nat) :
    lane32x8 (a &&& b) i = lane32x8 a i &&& lane32x8 b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro c hc
  simp [lane32x8, hc]

theorem lane64x4_and (a b : BitVec 256) (i : Nat) :
    lane64x4 (a &&& b) i = lane64x4 a i &&& lane64x4 b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro c hc
  simp [lane64x4, hc]

theorem lane32x8_zero (i : Nat) : lane32x8 0 i = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [lane32x8]

theorem lane64x4_zero (i : Nat) : lane64x4 0 i = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [lane64x4]

/-- A mask of a lane's low `w` bits. -/
theorem toNat_and_mask {n : Nat} (a m : BitVec n) (w : Nat) (hm : m.toNat = 2 ^ w - 1) :
    (a &&& m).toNat = a.toNat % 2 ^ w := by
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

/-! ## The intrinsics' vectors, without `Result` -/

/-- `_mm256_add_epi32`. -/
def add32 (a b : BitVec 256) : BitVec 256 := ofLanes32x8 fun i => lane32x8 a i + lane32x8 b i
/-- `_mm256_sub_epi32`. -/
def sub32 (a b : BitVec 256) : BitVec 256 := ofLanes32x8 fun i => lane32x8 a i - lane32x8 b i
/-- `_mm256_blend_epi32::<IMM8>`. -/
def blend32 (IMM8 : Std.I32) (a b : BitVec 256) : BitVec 256 :=
  ofLanes32x8 fun i => if (IMM8.bv.toNat % 256).testBit i then lane32x8 b i else lane32x8 a i
/-- `_mm256_permutevar8x32_epi32`. -/
def perm32 (a c : BitVec 256) : BitVec 256 := ofLanes32x8 fun i => lane32x8 a ((lane32x8 c i).toNat % 8)
/-- `_mm256_srlv_epi32`. -/
def srlv32 (a c : BitVec 256) : BitVec 256 :=
  ofLanes32x8 fun i => if (lane32x8 c i).toNat > 31 then 0 else lane32x8 a i >>> (lane32x8 c i).toNat
/-- `_mm256_shuffle_epi32::<MASK>`. -/
def pshufd (MASK : Std.I32) (a : BitVec 256) : BitVec 256 :=
  ofHalves fun j => ofLanes32 fun i => lane32 (half a j) (MASK.bv.toNat / 4 ^ i % 4)
/-- `_mm256_unpacklo_epi32`. -/
def unpacklo (a b : BitVec 256) : BitVec 256 :=
  ofHalves fun j =>
    let x := half a j
    let y := half b j
    lane32 y 1 ++ lane32 x 1 ++ lane32 y 0 ++ lane32 x 0
/-- `_mm256_unpackhi_epi32`. -/
def unpackhi (a b : BitVec 256) : BitVec 256 :=
  ofHalves fun j =>
    let x := half a j
    let y := half b j
    lane32 y 3 ++ lane32 x 3 ++ lane32 y 2 ++ lane32 x 2
/-- `_mm256_add_epi64`. -/
def add64 (a b : BitVec 256) : BitVec 256 := ofLanes64x4 fun i => lane64x4 a i + lane64x4 b i
/-- `_mm256_sub_epi64`. -/
def sub64 (a b : BitVec 256) : BitVec 256 := ofLanes64x4 fun i => lane64x4 a i - lane64x4 b i
/-- `_mm256_mul_epu32`. -/
def mulu (a b : BitVec 256) : BitVec 256 :=
  ofLanes64x4 fun i => (lane32x8 a (2 * i)).setWidth 64 * (lane32x8 b (2 * i)).setWidth 64
/-- `_mm256_srli_epi64::<IMM8>`. -/
def srli64 (IMM8 : Std.I32) (a : BitVec 256) : BitVec 256 :=
  ofLanes64x4 fun i => if IMM8.bv.toNat % 256 > 63 then 0 else lane64x4 a i >>> (IMM8.bv.toNat % 256)
/-- `_mm256_slli_epi64::<IMM8>`. -/
def slli64 (IMM8 : Std.I32) (a : BitVec 256) : BitVec 256 :=
  ofLanes64x4 fun i => if IMM8.bv.toNat % 256 > 63 then 0 else lane64x4 a i <<< (IMM8.bv.toNat % 256)
/-- `_mm256_slli_epi32::<IMM8>`. -/
def slli32 (IMM8 : Std.I32) (a : BitVec 256) : BitVec 256 :=
  ofLanes32x8 fun i => if IMM8.bv.toNat % 256 > 31 then 0 else lane32x8 a i <<< (IMM8.bv.toNat % 256)
/-- `_mm256_set1_epi64x`. -/
def set1x64 (a : Std.I64) : BitVec 256 := ofLanes64x4 fun _ => a.bv

theorem add_epi32_eq (a b : BitVec 256) : core.core_arch.x86.avx2._mm256_add_epi32 a b = ok (add32 a b) := rfl
theorem sub_epi32_eq (a b : BitVec 256) : core.core_arch.x86.avx2._mm256_sub_epi32 a b = ok (sub32 a b) := rfl
theorem blend_epi32_eq (IMM8 : Std.I32) (a b : BitVec 256) :
    core.core_arch.x86.avx2._mm256_blend_epi32 IMM8 a b = ok (blend32 IMM8 a b) := rfl
theorem permutevar_eq (a c : BitVec 256) :
    core.core_arch.x86.avx2._mm256_permutevar8x32_epi32 a c = ok (perm32 a c) := rfl
theorem srlv_epi32_eq (a c : BitVec 256) : core.core_arch.x86.avx2._mm256_srlv_epi32 a c = ok (srlv32 a c) := rfl
theorem shuffle_epi32_eq (MASK : Std.I32) (a : BitVec 256) :
    core.core_arch.x86.avx2._mm256_shuffle_epi32 MASK a = ok (pshufd MASK a) := rfl
theorem unpacklo_eq (a b : BitVec 256) : core.core_arch.x86.avx2._mm256_unpacklo_epi32 a b = ok (unpacklo a b) := rfl
theorem unpackhi_eq (a b : BitVec 256) : core.core_arch.x86.avx2._mm256_unpackhi_epi32 a b = ok (unpackhi a b) := rfl
theorem add_epi64_eq (a b : BitVec 256) : core.core_arch.x86.avx2._mm256_add_epi64 a b = ok (add64 a b) := rfl
theorem sub_epi64_eq (a b : BitVec 256) : core.core_arch.x86.avx2._mm256_sub_epi64 a b = ok (sub64 a b) := rfl
theorem mul_epu32_eq (a b : BitVec 256) : core.core_arch.x86.avx2._mm256_mul_epu32 a b = ok (mulu a b) := rfl
theorem srli_epi64_eq (IMM8 : Std.I32) (a : BitVec 256) :
    core.core_arch.x86.avx2._mm256_srli_epi64 IMM8 a = ok (srli64 IMM8 a) := rfl
theorem slli_epi64_eq (IMM8 : Std.I32) (a : BitVec 256) :
    core.core_arch.x86.avx2._mm256_slli_epi64 IMM8 a = ok (slli64 IMM8 a) := rfl
theorem slli_epi32_eq (IMM8 : Std.I32) (a : BitVec 256) :
    core.core_arch.x86.avx2._mm256_slli_epi32 IMM8 a = ok (slli32 IMM8 a) := rfl
theorem set1_epi64x_eq (a : Std.I64) : core.core_arch.x86.avx._mm256_set1_epi64x a = ok (set1x64 a) := rfl
theorem and_si256_eq (a b : BitVec 256) : core.core_arch.x86.avx2._mm256_and_si256 a b = ok (a &&& b) := rfl
theorem setzero_eq : core.core_arch.x86.avx._mm256_setzero_si256 = ok 0 := rfl

/-! ## Each intrinsic's lanes -/

/-- A vector's 32-bit lane as a natural number. -/
abbrev L32 (v : BitVec 256) (i : Nat) : Nat := (lane32x8 v i).toNat

/-- A vector's 64-bit lane as a natural number. -/
abbrev L64 (v : BitVec 256) (k : Nat) : Nat := (lane64x4 v k).toNat

theorem L32_lt (v : BitVec 256) (i : Nat) : L32 v i < 2 ^ 32 := (lane32x8 v i).isLt
theorem L64_lt (v : BitVec 256) (k : Nat) : L64 v k < 2 ^ 64 := (lane64x4 v k).isLt

theorem L64_eq (v : BitVec 256) {k : Nat} (hk : k < 4) : L64 v k = L32 v (2 * k) + L32 v (2 * k + 1) * 2 ^ 32 :=
  toNat_lane64x4 v hk

theorem L32_add32 (a b : BitVec 256) {i : Nat} (hi : i < 8) : L32 (add32 a b) i = (L32 a i + L32 b i) % 2 ^ 32 := by
  simp [L32, add32, lane32x8_ofLanes32x8 _ hi, BitVec.toNat_add]

theorem L32_sub32 (a b : BitVec 256) {i : Nat} (hi : i < 8) :
    L32 (sub32 a b) i = (L32 a i + (2 ^ 32 - L32 b i)) % 2 ^ 32 := by
  simp only [L32, sub32, lane32x8_ofLanes32x8 _ hi, BitVec.toNat_sub]
  omega

theorem L32_blend32 (IMM8 : Std.I32) (a b : BitVec 256) {i : Nat} (hi : i < 8) :
    L32 (blend32 IMM8 a b) i = if (IMM8.bv.toNat % 256).testBit i then L32 b i else L32 a i := by
  simp only [L32, blend32, lane32x8_ofLanes32x8 _ hi]
  split <;> rfl

theorem L32_perm32 (a c : BitVec 256) {i : Nat} (hi : i < 8) : L32 (perm32 a c) i = L32 a (L32 c i % 8) := by
  simp only [L32, perm32, lane32x8_ofLanes32x8 _ hi]

theorem L32_srlv32 (a c : BitVec 256) {i : Nat} (hi : i < 8) (hc : L32 c i ≤ 31) :
    L32 (srlv32 a c) i = L32 a i / 2 ^ L32 c i := by
  simp only [L32] at hc
  simp only [L32, srlv32, lane32x8_ofLanes32x8 _ hi]
  split_ifs with h
  · omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem L32_pshufd (MASK : Std.I32) (a : BitVec 256) {i : Nat} (hi : i < 8) :
    L32 (pshufd MASK a) i = L32 a (4 * (i / 4) + MASK.bv.toNat / 4 ^ (i % 4) % 4) := by
  simp only [L32, pshufd, lane32x8_ofHalves _ hi, lane32_ofLanes32 _ (Nat.mod_lt _ (by omega : 4 > 0))]
  rw [lane32_half _ (by omega) (Nat.mod_lt _ (by omega))]

theorem L32_unpacklo (a b : BitVec 256) {i : Nat} (hi : i < 8) :
    L32 (unpacklo a b) i = if i % 2 = 0 then L32 a (4 * (i / 4) + i % 4 / 2) else L32 b (4 * (i / 4) + i % 4 / 2) := by
  simp only [L32, unpacklo, lane32x8_ofHalves _ hi, lane32_append4 _ _ _ _ (Nat.mod_lt _ (by omega : 4 > 0))]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [lane32_half _ (by omega : (0 : Nat) < 2) (by omega : (0 : Nat) < 4),
      lane32_half _ (by omega : (0 : Nat) < 2) (by omega : (1 : Nat) < 4),
      lane32_half _ (by omega : (1 : Nat) < 2) (by omega : (0 : Nat) < 4),
      lane32_half _ (by omega : (1 : Nat) < 2) (by omega : (1 : Nat) < 4)]

theorem L32_unpackhi (a b : BitVec 256) {i : Nat} (hi : i < 8) :
    L32 (unpackhi a b) i =
      if i % 2 = 0 then L32 a (4 * (i / 4) + 2 + i % 4 / 2) else L32 b (4 * (i / 4) + 2 + i % 4 / 2) := by
  simp only [L32, unpackhi, lane32x8_ofHalves _ hi, lane32_append4 _ _ _ _ (Nat.mod_lt _ (by omega : 4 > 0))]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [lane32_half _ (by omega : (0 : Nat) < 2) (by omega : (2 : Nat) < 4),
      lane32_half _ (by omega : (0 : Nat) < 2) (by omega : (3 : Nat) < 4),
      lane32_half _ (by omega : (1 : Nat) < 2) (by omega : (2 : Nat) < 4),
      lane32_half _ (by omega : (1 : Nat) < 2) (by omega : (3 : Nat) < 4)]

theorem L32_and (a b : BitVec 256) (i : Nat) : L32 (a &&& b) i = (lane32x8 a i &&& lane32x8 b i).toNat := by
  rw [L32, lane32x8_and]

theorem L64_add64 (a b : BitVec 256) {k : Nat} (hk : k < 4) : L64 (add64 a b) k = (L64 a k + L64 b k) % 2 ^ 64 := by
  simp [L64, add64, lane64x4_ofLanes64x4 _ hk, BitVec.toNat_add]

theorem L64_sub64 (a b : BitVec 256) {k : Nat} (hk : k < 4) :
    L64 (sub64 a b) k = (L64 a k + (2 ^ 64 - L64 b k)) % 2 ^ 64 := by
  simp only [L64, sub64, lane64x4_ofLanes64x4 _ hk, BitVec.toNat_sub]
  omega

theorem L64_mulu (a b : BitVec 256) {k : Nat} (hk : k < 4) : L64 (mulu a b) k = L32 a (2 * k) * L32 b (2 * k) := by
  simp only [L64, L32, mulu, lane64x4_ofLanes64x4 _ hk, BitVec.toNat_mul, BitVec.toNat_setWidth]
  have ha := (lane32x8 a (2 * k)).isLt
  have hb := (lane32x8 b (2 * k)).isLt
  rw [Nat.mod_eq_of_lt (by omega : (lane32x8 a (2 * k)).toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (lane32x8 b (2 * k)).toNat < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by
    calc (lane32x8 a (2 * k)).toNat * (lane32x8 b (2 * k)).toNat < 2 ^ 32 * 2 ^ 32 :=
          Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 64 := by norm_num)

theorem L64_srli64 (IMM8 : Std.I32) (a : BitVec 256) {k : Nat} (hk : k < 4) (h : IMM8.bv.toNat % 256 ≤ 63) :
    L64 (srli64 IMM8 a) k = L64 a k / 2 ^ (IMM8.bv.toNat % 256) := by
  simp only [L64, srli64, lane64x4_ofLanes64x4 _ hk]
  split_ifs with h'
  · omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem L64_slli64 (IMM8 : Std.I32) (a : BitVec 256) {k : Nat} (hk : k < 4) (h : IMM8.bv.toNat % 256 ≤ 63) :
    L64 (slli64 IMM8 a) k = L64 a k * 2 ^ (IMM8.bv.toNat % 256) % 2 ^ 64 := by
  simp only [L64, slli64, lane64x4_ofLanes64x4 _ hk]
  split_ifs with h'
  · omega
  · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem L32_slli32 (IMM8 : Std.I32) (a : BitVec 256) {i : Nat} (hi : i < 8) (h : IMM8.bv.toNat % 256 ≤ 31) :
    L32 (slli32 IMM8 a) i = L32 a i * 2 ^ (IMM8.bv.toNat % 256) % 2 ^ 32 := by
  simp only [L32, slli32, lane32x8_ofLanes32x8 _ hi]
  split_ifs with h'
  · omega
  · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem L64_set1x64 (a : Std.I64) {k : Nat} (hk : k < 4) : L64 (set1x64 a) k = a.bv.toNat := by
  simp [L64, set1x64, lane64x4_ofLanes64x4 _ hk]

theorem L64_and_set1 (a : BitVec 256) (m : Std.I64) (w : Nat) (hm : m.bv.toNat = 2 ^ w - 1) {k : Nat} (hk : k < 4) :
    L64 (a &&& set1x64 m) k = L64 a k % 2 ^ w := by
  rw [L64, lane64x4_and, set1x64, lane64x4_ofLanes64x4 _ hk, toNat_and_mask _ _ w hm]

theorem L32_zero (i : Nat) : L32 0 i = 0 := by simp [L32, lane32x8]
theorem L64_zero (k : Nat) : L64 0 k = 0 := by simp [L64, lane64x4]

end Avx2Vec

end rind.x86_64
