module
public import Proofs.Curve25519.Ristretto.Map
public import Proofs.Helpers.RistrettoCompress
import all ForHumans.Specs.Constants
import all ForHumans.Specs.Ristretto
import Proofs.Curve25519.Ristretto.Even
import Proofs.Curve25519.Ristretto.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace rind.spec.ristretto255

open curve25519 in
/-- The RFC decoder permits any inverse-square-root output on its failure
branch. This connects s2n-bignum's weaker contract to the canonical decoder. -/
theorem decode_with_invsqrt {α : Type} (pack : ZMod p → ZMod p → α) (n : ℕ) (r : ZMod p) :
    let s : ZMod p := n
    let u1 := 1 - s ^ 2
    let u2 := 1 + s ^ 2
    let v := -(d * u1 ^ 2) - u2 ^ 2
    let q := sqrtRatioM1 1 (v * u2 ^ 2)
    let x := (2 * s * (r * u2)).abs
    let y := u1 * (r * (r * u2) * v)
    (q.1 = true → r = q.2) →
    (if n < p ∧ ¬ s.IsNeg ∧ q.1 = true ∧ ¬ (x * y).IsNeg ∧ y ≠ 0 then some (pack x y)
     else none) = (Ristretto.decodeRepNat n).map (fun P => pack P.x P.y) := by
  dsimp only
  intro hr
  unfold Ristretto.decodeRepNat
  split_ifs <;> simp_all <;> assumption

open curve25519 in
/-- RFC 9496 §4.3.2 with a supplied inverse square root, on extended coordinates. -/
noncomputable def encodeWithRoot (x y z t r : ZMod p) : ZMod p :=
  let d₁ := r * ((z + y) * (z - y))
  let d₂ := r * (x * y)
  let inv := d₁ * d₂ * t
  let rotate := (t * inv).IsNeg
  let xr := if rotate then y * sqrtM1 else x
  let yr := if rotate then x * sqrtM1 else y
  let den := if rotate then d₁ * invsqrtAMinusD else d₂
  (den * (z - (if (xr * inv).IsNeg then -yr else yr))).abs

open curve25519 TwistedEdwardsModel Curve25519Dalek.RistrettoCompress in
/-- On an even point the inverse root succeeds unless X·Y vanishes. In that
case the encoder returns zero whatever the assembly routine writes. -/
theorem encode_even (P : edwards.Point) (even : Even P) (z r : ZMod p) (hz : z ≠ 0)
    (root : let w := (z + z * P.y) * (z - z * P.y) * (z * P.x * (z * P.y)) ^ 2
            (sqrtRatioM1 1 w).1 = true → r = (sqrtRatioM1 1 w).2) :
    (encodeWithRoot (z * P.x) (z * P.y) z (z * (P.x * P.y)) r).val =
      Ristretto.encodeRepNat P := by
  have hxy' : z * P.x * (z * P.y) = z ^ 2 * (P.x * P.y) := by ring
  by_cases hxy : P.x * P.y = 0
  · rw [Ristretto.encodeRepNat_of_mul_eq_zero hxy]
    simp [encodeWithRoot, hxy', hxy, ZMod.not_isNeg_zero, ZMod.abs_zero]
  let w := (1 + P.y) * (1 - P.y) * (P.x * P.y) ^ 2
  have hx : P.x ≠ 0 := fun h => hxy (by rw [h, zero_mul])
  have hw : w ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero 2 hxy)
    · intro h
      exact y_ne_neg_one_of_x_ne_zero P.equation hx (by linear_combination h)
    · intro h
      exact y_ne_one_of_x_ne_zero P.equation hx (by linear_combination -h)
  obtain ⟨q, hq⟩ := (even_iff_isSquare P).mp even
  have hsq : IsSquare w := Proofs.enc_W_isSquare hq
  have scale : (z + z * P.y) * (z - z * P.y) * (z * P.x * (z * P.y)) ^ 2 =
      z ^ 6 * w := by dsimp [w]; ring
  rw [root (by rw [sqrtRatioM1_one_fst_iff, scale]
               exact ⟨mul_ne_zero (pow_ne_zero _ hz) hw, (isSquare_pow_six_mul_iff hz).mpr hsq⟩)]
  have h := compressProj_eq_encodeRepNat P (c := (invsqrtAMinusD : ZMod p)) rfl hz
    (show z * P.x * (z * P.y) = z * (z * (P.x * P.y)) by ring)
    (by field_simp) (by field_simp)
  simpa only [compressProj, encodeWithRoot, mul_assoc] using h

open curve25519 in
/-- RFC 9496 §4.2. Multiplying the candidate by √−1 flips its squared
sign. The fourth roots of unity exhaust the four possible checks. -/
theorem sqrt_ratio_m1 (u v : ZMod p) :
    let r := (u * v ^ 3) * (u * v ^ 7) ^ ((p - 5) / 8)
    let c := v * r ^ 2
    let i : ZMod p := sqrtM1
    sqrtRatioM1 u v =
      (decide (c = u ∨ c = -u), (if c = -u ∨ c = -u * i then i * r else r).abs) := by
  by_cases hv : v = 0
  · subst v
    by_cases hu : u = 0
    · simp [hu, sqrtRatioM1_of_v_eq_zero rfl, ZMod.abs_zero]
    · simp [hu, Ne.symm hu, sqrtRatioM1_of_v_eq_zero rfl, ZMod.abs_zero]
  by_cases hu : u = 0
  · subst u
    simp [sqrtRatioM1_zero_left, ZMod.abs_zero]
  let n := (p - 5) / 8
  let w := u * v ^ 7
  let k := w ^ (2 * n + 1)
  let r := (u * v ^ 3) * w ^ n
  let i : ZMod p := sqrtM1
  have hc : v * r ^ 2 = u * k := by dsimp [r, k, w]; ring
  have hk : k ^ 4 = 1 := by
    rw [show k ^ 4 = w ^ ((2 * n + 1) * 4) by rw [← pow_mul],
      show (2 * n + 1) * 4 = p - 1 by dsimp [n]; rw [p_eq_numeral]]
    exact ZMod.pow_card_sub_one_eq_one (mul_ne_zero hu (pow_ne_zero _ hv))
  have hi : i ^ 2 = -1 := sqrtM1_sq
  have hf : (k - 1) * (k + 1) * ((k - i) * (k + i)) = 0 := by
    linear_combination hk - (k ^ 2 - 1) * hi
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hf
  change sqrtRatioM1 u v = (decide (v * r ^ 2 = u ∨ v * r ^ 2 = -u),
    (if v * r ^ 2 = -u ∨ v * r ^ 2 = -u * i then i * r else r).abs)
  rw [hc]
  have hm : ∀ a b : ZMod p, u * a = u * b ↔ a = b := fun _ _ => mul_right_inj' hu
  have hu' : ∀ a : ZMod p, u * a = u ↔ a = 1 := fun a => by
    simpa only [mul_one] using hm a 1
  have hun : ∀ a : ZMod p, u * a = -u ↔ a = -1 := fun a => by
    simpa only [mul_neg_one] using hm a (-1)
  simp only [hu', hun, neg_mul, ← mul_neg, hm]
  have h₁ : (1 : ZMod p) ≠ -1 := by decide +kernel
  have h₂ : i ≠ 1 := by dsimp [i]; decide +kernel
  have h₃ : i ≠ -1 := by dsimp [i]; decide +kernel
  have h₄ : i ≠ -i := by dsimp [i]; decide +kernel
  have h₅ : (1 : ZMod p) ≠ -i := by dsimp [i]; decide +kernel
  rcases hf with (e | e) | (e | e)
  all_goals rw [e] at hc ⊢
  all_goals simp [h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm, h₄, h₅, neg_eq_iff_eq_neg] at hc ⊢
  all_goals first
    | apply sqrtRatioM1_eq_of_mul_sq_eq hv _ (ZMod.not_isNeg_abs _)
    | apply sqrtRatioM1_eq_of_mul_sq_eq_sqrtM1_mul hu hv _ (ZMod.not_isNeg_abs _)
  all_goals rw [ZMod.abs_sq]
  all_goals first | exact hc | linear_combination hc | (rw [mul_pow, hi]; change _ = _; linear_combination -hc)

open curve25519 in
/-- The four products emitted by RFC 9496 MAP represent the specification's
affine point in extended coordinates, including the T coordinate used by addition. -/
theorem map_extended (t : ZMod p) :
    let r := sqrtM1 * t ^ 2
    let u := (r + 1) * oneMinusDSq
    let v := (-1 - r * d) * (r + d)
    let q := sqrtRatioM1 u v
    let s := if q.1 then q.2 else -(q.2 * t).abs
    let c := if q.1 then -1 else r
    let w₀ := 2 * s * v
    let w₁ := (c * (r - 1) * dMinusOneSq - v) * sqrtAdMinusOne
    let w₂ := 1 - s ^ 2
    let w₃ := 1 + s ^ 2
    let P := Ristretto.mapRepField t
    let z := w₁ * w₃
    z ≠ 0 ∧ P.x * z = w₀ * w₃ ∧ P.y * z = w₂ * w₁ ∧
      P.x * P.y * z = w₀ * w₂ := by
  dsimp only
  have h₁ := Ristretto.mapRepField_den_ne_zero t
  have h₃ := Ristretto.mapRepField_one_add_sq_ne_zero t
  dsimp only at h₁ h₃
  rw [Ristretto.mapRepField_x, Ristretto.mapRepField_y]
  dsimp only
  exact aux _ _ _ _ h₁ h₃
where
  aux (v₀ v₁ v₂ v₃ : ZMod p) (h₁ : v₁ ≠ 0) (h₃ : v₃ ≠ 0) :
      v₁ * v₃ ≠ 0 ∧ v₀ / v₁ * (v₁ * v₃) = v₀ * v₃ ∧
      v₂ / v₃ * (v₁ * v₃) = v₂ * v₁ ∧ v₀ / v₁ * (v₂ / v₃) * (v₁ * v₃) = v₀ * v₂ := by
    refine ⟨mul_ne_zero h₁ h₃, ?_, ?_, ?_⟩ <;> field_simp

end rind.spec.ristretto255
