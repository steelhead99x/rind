module
public import Rind.P521Group
public import Rind.NistOrder
@[expose] public section

/-!
# P-521's points' order

ECDSA verification adds multiples of a key's point Q in its own Rust, and
needs Q's multiples below n to be finite and distinct. `Rind.P521Group`
proves G's order n; with `Rind.NistOrder`'s count of the curve's points,
every finite point has it: `p521_order`, HOL Light's
`P521_GROUP_ELEMENT_ORDER`.
-/

namespace rind.spec

/-- Every point of the curve is one of Mathlib's. -/
theorem p521_exists_fromM (P : nist.Point) (hP : p521OnCurve P) : ∃ X : p521Curve.Point, nist.fromM X = P :=
  nist.exists_fromM b521_ne_two.1 b521_ne_two.2 hP

/-- x³ - 3x + b has no root mod p, so no point has order 2. -/
theorem p521_noRoot : nist.noRoot p521 b521 = true := by
  simp only [p521, b521]; decide +kernel

/-- Every finite point of the curve has order n, HOL Light's
`P521_GROUP_ELEMENT_ORDER`. -/
theorem p521_order (P : nist.Point) (hP : p521OnCurve P) (hP0 : P ≠ none) : nist.OrderOf p521 n521 P := by
  obtain ⟨X, -, hX0, hn⟩ := p521_fromM_G
  exact nist.order_of_onCurve b521_ne_two.1 b521_ne_two.2 p521_noRoot (by simp [p521, n521]) hX0 hn hP hP0

/-- A finite point of the curve, as one of Mathlib's, has additive order n. -/
theorem p521_addOrderOf (X : p521Curve.Point) (hX0 : X ≠ 0) : addOrderOf X = n521 := by
  obtain ⟨G, -, hG0, hn⟩ := p521_fromM_G
  exact nist.addOrderOf_eq p521_noRoot (by simp [p521, n521]) hG0 hn hX0

end rind.spec

end
