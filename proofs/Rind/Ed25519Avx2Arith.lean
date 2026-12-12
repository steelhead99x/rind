module
public import Rind.Ed25519Limbs
@[expose] public section
open rind.edwards

/-!
# The arithmetic of dalek's AVX2 field elements, limb by limb

`Rind.X86_64.Ed25519Avx2Field` proves what each of
`low::x86_64::edwards25519_msm_avx2`'s `Fe4` operations does to each lane's
ten limbs, as natural numbers; these prove what that does to the lane's value
mod p: the carry chains of `reduce64` and `reduce` keep it, and the product
sums of `mul` and `square_and_negate_d` multiply it, since `2^255 = 19` mod p.
-/

namespace rind.spec

namespace Avx2

/-- The value of ten limbs, written out. -/
def val10 (z : Nat → Nat) : Nat :=
  z 0 + z 1 * 2 ^ 26 + z 2 * 2 ^ 51 + z 3 * 2 ^ 77 + z 4 * 2 ^ 102 + z 5 * 2 ^ 128 +
    z 6 * 2 ^ 153 + z 7 * 2 ^ 179 + z 8 * 2 ^ 204 + z 9 * 2 ^ 230

theorem limbsValue_eq (z : Nat → Nat) : limbsValue z = val10 z := by
  simp [limbsValue, Finset.sum_range_succ, limbOffset, val10]

theorem val10_congr {z z' : Nat → Nat} (h : ∀ i < 10, z i = z' i) : val10 z = val10 z' := by
  simp only [val10, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega)]

theorem two_pow_255 : ((2 : Fp) ^ 255) = 19 := by
  decide +kernel

theorem cast_p : ((p25519 : Nat) : Fp) = 0 := ZMod.natCast_self _

/-! ## Carries -/

/-- Limb `i` of `z` carried into limb `i + 1`. -/
def carry (z : Nat → Nat) (i : Nat) : Nat → Nat := fun j =>
  if j = i then z i % 2 ^ limbWidth i
  else if j = i + 1 then z (i + 1) + z i / 2 ^ limbWidth i
  else z j

theorem val10_carry (z : Nat → Nat) {i : Nat} (hi : i < 9) : val10 (carry z i) = val10 z := by
  have := Nat.div_add_mod (z i) (2 ^ limbWidth i)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [val10, carry, limbWidth] at this ⊢ <;> norm_num at this ⊢ <;> omega

/-- `reduce64`'s carries: two interleaved chains, the top carry folded into
limbs 0 and 1 times 19, and limb 0 carried again. -/
def reduce64N (z : Nat → Nat) : Nat → Nat :=
  let z := carry (carry (carry (carry (carry (carry (carry (carry (carry (carry z 0) 4) 1) 5) 2) 6) 3) 7) 4) 8
  let c := z 9 / 2 ^ 25
  carry (fun j =>
    if j = 0 then z 0 + 19 * (c % 2 ^ 26)
    else if j = 1 then z 1 + 19 * (c / 2 ^ 26)
    else if j = 9 then z 9 % 2 ^ 25
    else z j) 0

theorem val10_reduce64N (z : Nat → Nat) : (val10 (reduce64N z) : Fp) = val10 z := by
  simp only [reduce64N]
  set w := carry (carry (carry (carry (carry (carry (carry (carry (carry (carry z 0) 4) 1) 5) 2) 6) 3)
    7) 4) 8 with hw
  have hw' : val10 w = val10 z := by
    simp only [hw, val10_carry _ (by omega : (8 : Nat) < 9), val10_carry _ (by omega : (4 : Nat) < 9),
      val10_carry _ (by omega : (7 : Nat) < 9), val10_carry _ (by omega : (3 : Nat) < 9),
      val10_carry _ (by omega : (6 : Nat) < 9), val10_carry _ (by omega : (2 : Nat) < 9),
      val10_carry _ (by omega : (5 : Nat) < 9), val10_carry _ (by omega : (1 : Nat) < 9),
      val10_carry _ (by omega : (0 : Nat) < 9)]
  rw [val10_carry _ (by omega), ← hw']
  have h1 := Nat.div_add_mod (w 9) (2 ^ 25)
  have h2 := Nat.div_add_mod (w 9 / 2 ^ 25) (2 ^ 26)
  have e : val10 w + 19 * (w 9 / 2 ^ 25) = val10 (fun j =>
      if j = 0 then w 0 + 19 * (w 9 / 2 ^ 25 % 2 ^ 26)
      else if j = 1 then w 1 + 19 * (w 9 / 2 ^ 25 / 2 ^ 26)
      else if j = 9 then w 9 % 2 ^ 25
      else w j) + 2 ^ 255 * (w 9 / 2 ^ 25) := by
    simp only [val10]
    norm_num at h1 h2 ⊢
    omega
  have e' := congrArg (fun n : Nat => (n : Fp)) e
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e'
  rw [two_pow_255] at e'
  linear_combination -e'

/-- `reduce`'s one carry of each limb into the next, the top one folded into
limb 0 times 19. -/
def reduceN (x : Nat → Nat) : Nat → Nat := fun i =>
  if i = 0 then x 0 % 2 ^ 26 + 19 * (x 9 / 2 ^ 25)
  else x i % 2 ^ limbWidth i + x (i - 1) / 2 ^ limbWidth (i - 1)

theorem val10_reduceN (x : Nat → Nat) : (val10 (reduceN x) : Fp) = val10 x := by
  have e : val10 x + 19 * (x 9 / 2 ^ 25) = val10 (reduceN x) + 2 ^ 255 * (x 9 / 2 ^ 25) := by
    have := Nat.div_add_mod (x 0) (2 ^ 26); have := Nat.div_add_mod (x 1) (2 ^ 25)
    have := Nat.div_add_mod (x 2) (2 ^ 26); have := Nat.div_add_mod (x 3) (2 ^ 25)
    have := Nat.div_add_mod (x 4) (2 ^ 26); have := Nat.div_add_mod (x 5) (2 ^ 25)
    have := Nat.div_add_mod (x 6) (2 ^ 26); have := Nat.div_add_mod (x 7) (2 ^ 25)
    have := Nat.div_add_mod (x 8) (2 ^ 26); have := Nat.div_add_mod (x 9) (2 ^ 25)
    simp only [val10, reduceN, limbWidth]
    norm_num at *
    omega
  have e' := congrArg (fun n : Nat => (n : Fp)) e
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e'
  rw [two_pow_255] at e'
  linear_combination -e'

/-! ## Products -/

/-- The ten product sums of `mul`, schoolbook with `2^255 = 19`: a product of
two odd limbs, each 2^25.5 short of its weight, counts twice. -/
def mulSum (x y : Nat → Nat) : Nat → Nat
  | 0 => x 0 * y 0 + 38 * x 1 * y 9 + 19 * x 2 * y 8 + 38 * x 3 * y 7 + 19 * x 4 * y 6 + 38 * x 5 * y 5 +
      19 * x 6 * y 4 + 38 * x 7 * y 3 + 19 * x 8 * y 2 + 38 * x 9 * y 1
  | 1 => x 0 * y 1 + x 1 * y 0 + 19 * x 2 * y 9 + 19 * x 3 * y 8 + 19 * x 4 * y 7 + 19 * x 5 * y 6 +
      19 * x 6 * y 5 + 19 * x 7 * y 4 + 19 * x 8 * y 3 + 19 * x 9 * y 2
  | 2 => x 0 * y 2 + 2 * x 1 * y 1 + x 2 * y 0 + 38 * x 3 * y 9 + 19 * x 4 * y 8 + 38 * x 5 * y 7 +
      19 * x 6 * y 6 + 38 * x 7 * y 5 + 19 * x 8 * y 4 + 38 * x 9 * y 3
  | 3 => x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 + 19 * x 4 * y 9 + 19 * x 5 * y 8 + 19 * x 6 * y 7 +
      19 * x 7 * y 6 + 19 * x 8 * y 5 + 19 * x 9 * y 4
  | 4 => x 0 * y 4 + 2 * x 1 * y 3 + x 2 * y 2 + 2 * x 3 * y 1 + x 4 * y 0 + 38 * x 5 * y 9 + 19 * x 6 * y 8 +
      38 * x 7 * y 7 + 19 * x 8 * y 6 + 38 * x 9 * y 5
  | 5 => x 0 * y 5 + x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1 + x 5 * y 0 + 19 * x 6 * y 9 +
      19 * x 7 * y 8 + 19 * x 8 * y 7 + 19 * x 9 * y 6
  | 6 => x 0 * y 6 + 2 * x 1 * y 5 + x 2 * y 4 + 2 * x 3 * y 3 + x 4 * y 2 + 2 * x 5 * y 1 + x 6 * y 0 +
      38 * x 7 * y 9 + 19 * x 8 * y 8 + 38 * x 9 * y 7
  | 7 => x 0 * y 7 + x 1 * y 6 + x 2 * y 5 + x 3 * y 4 + x 4 * y 3 + x 5 * y 2 + x 6 * y 1 + x 7 * y 0 +
      19 * x 8 * y 9 + 19 * x 9 * y 8
  | 8 => x 0 * y 8 + 2 * x 1 * y 7 + x 2 * y 6 + 2 * x 3 * y 5 + x 4 * y 4 + 2 * x 5 * y 3 + x 6 * y 2 +
      2 * x 7 * y 1 + x 8 * y 0 + 38 * x 9 * y 9
  | 9 => x 0 * y 9 + x 1 * y 8 + x 2 * y 7 + x 3 * y 6 + x 4 * y 5 + x 5 * y 4 + x 6 * y 3 + x 7 * y 2 +
      x 8 * y 1 + x 9 * y 0
  | _ => 0

theorem val10_mulSum (x y : Nat → Nat) :
    (val10 (mulSum x y) : Fp) = (val10 x : Fp) * val10 y := by
  simp only [val10, mulSum]
  push_cast
  linear_combination (-(2 * (x 1 : Fp) * y 9 * 2 ^ 0 + 1 * x 2 * y 8 * 2 ^ 0 + 1 * x 2 * y 9 * 2 ^ 26 +
    2 * x 3 * y 7 * 2 ^ 0 + 1 * x 3 * y 8 * 2 ^ 26 + 2 * x 3 * y 9 * 2 ^ 51 + 1 * x 4 * y 6 * 2 ^ 0 +
    1 * x 4 * y 7 * 2 ^ 26 + 1 * x 4 * y 8 * 2 ^ 51 + 1 * x 4 * y 9 * 2 ^ 77 + 2 * x 5 * y 5 * 2 ^ 0 +
    1 * x 5 * y 6 * 2 ^ 26 + 2 * x 5 * y 7 * 2 ^ 51 + 1 * x 5 * y 8 * 2 ^ 77 + 2 * x 5 * y 9 * 2 ^ 102 +
    1 * x 6 * y 4 * 2 ^ 0 + 1 * x 6 * y 5 * 2 ^ 26 + 1 * x 6 * y 6 * 2 ^ 51 + 1 * x 6 * y 7 * 2 ^ 77 +
    1 * x 6 * y 8 * 2 ^ 102 + 1 * x 6 * y 9 * 2 ^ 128 + 2 * x 7 * y 3 * 2 ^ 0 + 1 * x 7 * y 4 * 2 ^ 26 +
    2 * x 7 * y 5 * 2 ^ 51 + 1 * x 7 * y 6 * 2 ^ 77 + 2 * x 7 * y 7 * 2 ^ 102 + 1 * x 7 * y 8 * 2 ^ 128 +
    2 * x 7 * y 9 * 2 ^ 153 + 1 * x 8 * y 2 * 2 ^ 0 + 1 * x 8 * y 3 * 2 ^ 26 + 1 * x 8 * y 4 * 2 ^ 51 +
    1 * x 8 * y 5 * 2 ^ 77 + 1 * x 8 * y 6 * 2 ^ 102 + 1 * x 8 * y 7 * 2 ^ 128 + 1 * x 8 * y 8 * 2 ^ 153 +
    1 * x 8 * y 9 * 2 ^ 179 + 2 * x 9 * y 1 * 2 ^ 0 + 1 * x 9 * y 2 * 2 ^ 26 + 2 * x 9 * y 3 * 2 ^ 51 +
    1 * x 9 * y 4 * 2 ^ 77 + 2 * x 9 * y 5 * 2 ^ 102 + 1 * x 9 * y 6 * 2 ^ 128 + 2 * x 9 * y 7 * 2 ^ 153 +
    1 * x 9 * y 8 * 2 ^ 179 + 2 * x 9 * y 9 * 2 ^ 204)) * two_pow_255

/-- A reduced limb's bound: its width, and a little for the carries
`reduce64` adds into limbs 1 and 5 after carrying them. -/
def R (i : Nat) : Nat := 2 ^ limbWidth i + 2 ^ 17

theorem reduce64N_lt (z : Nat → Nat) (hz : ∀ j < 10, z j < 2 ^ 63) : ∀ i < 10, reduce64N z i < R i := by
  have h0 := hz 0 (by omega); have h1 := hz 1 (by omega); have h2 := hz 2 (by omega)
  have h3 := hz 3 (by omega); have h4 := hz 4 (by omega); have h5 := hz 5 (by omega)
  have h6 := hz 6 (by omega); have h7 := hz 7 (by omega); have h8 := hz 8 (by omega)
  have h9 := hz 9 (by omega)
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [reduce64N, carry, R, limbWidth] <;> norm_num <;> omega

theorem mulSum_mono {x y X Y : Nat → Nat} (hx : ∀ i < 10, x i ≤ X i) (hy : ∀ i < 10, y i ≤ Y i) :
    ∀ t < 10, mulSum x y t ≤ mulSum X Y t := by
  have hx0 := hx 0 (by omega); have hx1 := hx 1 (by omega); have hx2 := hx 2 (by omega)
  have hx3 := hx 3 (by omega); have hx4 := hx 4 (by omega); have hx5 := hx 5 (by omega)
  have hx6 := hx 6 (by omega); have hx7 := hx 7 (by omega); have hx8 := hx 8 (by omega)
  have hx9 := hx 9 (by omega)
  have hy0 := hy 0 (by omega); have hy1 := hy 1 (by omega); have hy2 := hy 2 (by omega)
  have hy3 := hy 3 (by omega); have hy4 := hy 4 (by omega); have hy5 := hy 5 (by omega)
  have hy6 := hy 6 (by omega); have hy7 := hy 7 (by omega); have hy8 := hy 8 (by omega)
  have hy9 := hy 9 (by omega)
  intro t ht
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mulSum] <;> gcongr

theorem reduce64N_congr {f g : Nat → Nat} (h : ∀ j < 10, f j = g j) : ∀ i < 10, reduce64N f i = reduce64N g i := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  have h8 := h 8 (by omega); have h9 := h 9 (by omega)
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [reduce64N, carry, limbWidth] <;> norm_num <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem val10_sub {a s : Nat → Nat} (h : ∀ t < 10, s t ≤ a t) :
    val10 (fun t => a t - s t) + val10 s = val10 a := by
  have := h 0 (by omega); have := h 1 (by omega); have := h 2 (by omega); have := h 3 (by omega)
  have := h 4 (by omega); have := h 5 (by omega); have := h 6 (by omega); have := h 7 (by omega)
  have := h 8 (by omega); have := h 9 (by omega)
  simp only [val10]
  omega

theorem val10_add (a b : Nat → Nat) : val10 (fun t => a t + b t) = val10 a + val10 b := by
  simp only [val10]
  ring

theorem val10_mul (c : Nat) (a : Nat → Nat) : val10 (fun t => a t * c) = val10 a * c := by
  simp only [val10]
  ring

end Avx2

end rind.spec
