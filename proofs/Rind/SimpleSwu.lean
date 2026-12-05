module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
@[expose] public section

namespace rind.spec.swu

variable {F : Type*} [Field F] [DecidableEq F]

/-- The right side of the short Weierstrass equation. -/
def g (a b x : F) : F := x ^ 3 + a * x + b

/-- RFC 9380 §6.6.2's first candidate, including inv0's exceptional case. -/
def firstX (a b z t : F) : F :=
  if t ^ 2 + t = 0 then b / (z * a) else -(b / a) * (1 + (t ^ 2 + t)⁻¹)

/-- Appendix F.2 represents the first candidate as a ratio with an everywhere
nonzero denominator, including at u = 0. Here t = Z u². -/
theorem first_ratio (a b z t : F) (ha : a ≠ 0) (hz : z ≠ 0) :
    let d := a * (if t ^ 2 + t = 0 then z else -(t ^ 2 + t))
    d ≠ 0 ∧ b * (t ^ 2 + t + 1) / d = firstX a b z t := by
  by_cases he : t ^ 2 + t = 0
  · simp [he, firstX, ha, hz, mul_comm]
  · simp only [he, ite_false, firstX]
    refine ⟨mul_ne_zero ha (neg_ne_zero.mpr he), ?_⟩
    generalize hk : t ^ 2 + t = k at he ⊢
    field_simp [he, ha] <;> ring

/-- The second candidate has g(x₂) = t³ g(x₁) off the exceptional case.
This identity justifies the nonsquare arm of the square-root ratio map. -/
theorem second_rhs (a b z t : F) (ha : a ≠ 0) (he : t ^ 2 + t ≠ 0) :
    g a b (t * firstX a b z t) = t ^ 3 * g a b (firstX a b z t) := by
  let x := firstX a b z t
  have h : a * (t ^ 2 + t) * x = -b * (t ^ 2 + t + 1) := by
    simp only [x, firstX, he, ite_false]
    generalize hk : t ^ 2 + t = k at he ⊢
    field_simp [he, ha] <;> ring
  change g a b (t * x) = t ^ 3 * g a b x
  unfold g
  linear_combination (1 - t) * h

/-- A successful square-root ratio supplies the first candidate's ordinate.
In the other arm the RFC suite condition excludes the exceptional x₁,
and multiplying the returned root by t·u gives the ordinate at x₂. -/
theorem ordinate (a b z u y : F) (qr : Bool) (ha : a ≠ 0)
    (exceptional : IsSquare (g a b (b / (z * a))))
    (flag : qr = true ↔ IsSquare (g a b (firstX a b z (z * u ^ 2))))
    (root : y ^ 2 = (if qr then 1 else z) * g a b (firstX a b z (z * u ^ 2))) :
    let t := z * u ^ 2
    let x := firstX a b z t
    (if qr then y else t * u * y) ^ 2 = g a b (if qr then x else t * x) := by
  cases qr with
  | true => simpa using root
  | false =>
    let t := z * u ^ 2
    have he : t ^ 2 + t ≠ 0 := by
      intro h
      have hx : firstX a b z t = b / (z * a) := ite_eq_left h
      apply Bool.noConfusion (flag.mpr ?_)
      change IsSquare (g a b (firstX a b z t))
      rwa [hx]
    simp only [Bool.false_eq_true, ite_false] at root ⊢
    change (t * u * y) ^ 2 = g a b (t * firstX a b z t)
    rw [second_rhs a b z t ha he, mul_pow, root]
    dsimp [t]
    ring

end rind.spec.swu
