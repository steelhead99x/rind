module
public import Rind.X86_64.Funs
public import Rind.SimpleSwu
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.x86_64

/-- The field operations used by RFC 9380 Appendix F.2.1.2, on the curve's
representation of reduced field elements (Montgomery on P-256 and P-384). -/
structure SqrtRatioField {C : Type} (ops : mid.hash_to_curve.Curve C) (p : ℕ)
    (repr : ZMod p → C) (c₂ : ZMod p) where
  mul : ∀ a b, ops.mul (repr a) (repr b) = ok (repr (a * b))
  sqr : ∀ a, ops.sqr (repr a) = ok (repr (a ^ 2))
  pow_c1 : ∀ a, ops.pow_c1 (repr a) = ok (repr (a ^ ((p - 3) / 4)))
  c2 : ops.SQRT_MINUS_Z = ok (repr c₂)
  eq : ∀ a b, ops.ct_eq (repr a) (repr b) = ok (decide (a = b))
  select : ∀ a b (choice : Bool), ops.select (repr a) (repr b) choice =
    ok (repr (if choice then b else a))

/-- For a nonzero denominator, the translated square-root ratio test succeeds
exactly on squares and returns a root of u/v or Z·u/v in the two cases. -/
theorem sqrt_ratio_spec {C : Type} (ops : mid.hash_to_curve.Curve C)
    (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (repr : ZMod p → C)
    (z c₂ : ZMod p) (hc₂ : c₂ ^ 2 = -z) (h : SqrtRatioField ops p repr c₂)
    (u v : ZMod p) (hv : v ≠ 0) :
    ∃ (qr : Bool) (y : ZMod p),
      mid.hash_to_curve.sqrt_ratio ops (repr u) (repr v) = ok (qr, repr y) ∧
      (qr = true ↔ IsSquare (u / v)) ∧ y ^ 2 * v = (if qr then u else z * u) := by
  let a := v ^ 2 * (u * v)
  let r := a ^ ((p - 3) / 4) * (u * v)
  have hr : r ^ 2 * v = u * a ^ (p / 2) := by
    calc r ^ 2 * v = u * ((a ^ ((p - 3) / 4)) ^ 2 * a) := by
           change (a ^ ((p - 3) / 4) * (u * v)) ^ 2 * v =
             u * ((a ^ ((p - 3) / 4)) ^ 2 * (v ^ 2 * (u * v)))
           ring
         _ = u * a ^ (p / 2) := by
           rw [← pow_mul, ← pow_succ, show (p - 3) / 4 * 2 + 1 = p / 2 by omega]
  have run : mid.hash_to_curve.sqrt_ratio ops (repr u) (repr v) =
      ok (decide (r ^ 2 * v = u), repr (if r ^ 2 * v = u then r else r * c₂)) := by
    simp [mid.hash_to_curve.sqrt_ratio, h.mul, h.sqr, h.pow_c1, h.c2, h.eq, h.select,
      bind_ok, r, a]
  by_cases hs : r ^ 2 * v = u
  · refine ⟨true, r, by simpa [hs] using run, ?_, by simpa using hs⟩
    simp only [true_iff]
    exact ⟨r, by rw [← hs, mul_div_cancel_right₀ _ hv, pow_two]⟩
  · have hu : u ≠ 0 := by
      rintro rfl
      exact hs (by simp [r])
    have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) (mul_ne_zero hu hv)
    have hχ : a ^ (p / 2) ≠ 1 := fun e => hs (by rw [hr, e, mul_one])
    have hn := (ZMod.pow_div_two_eq_neg_one_or_one p ha).resolve_left hχ
    refine ⟨false, r * c₂, by simpa [hs] using run, ?_, ?_⟩
    · simp only [Bool.false_eq_true, false_iff]
      rintro ⟨w, hw⟩
      apply hχ
      apply (ZMod.euler_criterion p ha).mp
      refine ⟨w * v ^ 2, ?_⟩
      have he := (div_eq_iff hv).mp hw
      dsimp [a]
      rw [he]
      ring
    · simp only [Bool.false_eq_true, ite_false, mul_pow, hc₂]
      rw [hn, mul_neg_one] at hr
      linear_combination (-z) * hr

/-- The extra field operations used by the straight-line SWU map. -/
structure SwuField {C : Type} (ops : mid.hash_to_curve.Curve C) (p : ℕ)
    (repr : ZMod p → C) (a b z c₂ : ZMod p) extends SqrtRatioField ops p repr c₂ where
  zero : ops.ZERO = ok (repr 0)
  one : ops.ONE = ok (repr 1)
  coeffA : ops.A = ok (repr a)
  coeffB : ops.B = ok (repr b)
  nonSquare : ops.Z = ok (repr z)
  add : ∀ x y, ops.add (repr x) (repr y) = ok (repr (x + y))
  neg : ∀ x, ops.neg (repr x) = ok (repr (-x))
  sign : ∀ x, ops.sgn0 (repr x) = ok (⟨BitVec.ofNat 8 (x.val % 2)⟩)

/-- The Rust SWU map returns the RFC affine candidate in Jacobian coordinates.
Its ordinate satisfies the curve equation and uses Appendix F.2's sign choice. -/
theorem map_to_curve_spec {C : Type} (ops : mid.hash_to_curve.Curve C)
    (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (repr : ZMod p → C)
    (a b z c₂ : ZMod p) (ha : a ≠ 0) (hz : z ≠ 0) (hc₂ : c₂ ^ 2 = -z)
    (he : IsSquare (rind.spec.swu.g a b (b / (z * a))))
    (h : SwuField ops p repr a b z c₂) (u : ZMod p) :
    let t := z * u ^ 2
    let x₁ := rind.spec.swu.firstX a b z t
    ∃ (qr : Bool) (y d : ZMod p),
      let x := if qr then x₁ else t * x₁
      let ys := if u.val % 2 = y.val % 2 then y else -y
      (qr = true ↔ IsSquare (rind.spec.swu.g a b x₁)) ∧ d ≠ 0 ∧
      y ^ 2 = rind.spec.swu.g a b x ∧
      mid.hash_to_curve.map_to_curve ops (repr u) =
        ok (Array.make 3#usize [repr (x * d ^ 2), repr (ys * d ^ 3), repr d]) := by
  let t := z * u ^ 2
  let k := t ^ 2 + t
  let n := b * (k + 1)
  let d := a * (if k = 0 then z else -k)
  let num := (n ^ 2 + a * d ^ 2) * n + b * (d ^ 2 * d)
  obtain ⟨hd, hx⟩ := rind.spec.swu.first_ratio a b z t ha hz
  change d ≠ 0 at hd
  change n / d = rind.spec.swu.firstX a b z t at hx
  have hd3 := mul_ne_zero (pow_ne_zero 2 hd) hd
  obtain ⟨qr, r, hr, hqr, hs⟩ := sqrt_ratio_spec ops p hp repr z c₂ hc₂ h.toSqrtRatioField
    num (d ^ 2 * d) hd3
  have hg : num / (d ^ 2 * d) = rind.spec.swu.g a b (rind.spec.swu.firstX a b z t) := by
    rw [← hx]
    dsimp [num, rind.spec.swu.g]
    field_simp
    <;> ring
  rw [hg] at hqr
  have hroot : r ^ 2 = (if qr then 1 else z) * rind.spec.swu.g a b (rind.spec.swu.firstX a b z t) := by
    rw [← hg]
    cases qr <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, ← mul_div_assoc] at hs ⊢
    all_goals exact (eq_div_iff hd3).mpr hs
  let y := if qr then r else t * u * r
  refine ⟨qr, y, d, hqr, hd, rind.spec.swu.ordinate a b z u r qr ha he hqr hroot, ?_⟩
  have hsign : ((⟨BitVec.ofNat 8 (u.val % 2)⟩ : U8) = ⟨BitVec.ofNat 8 (y.val % 2)⟩) ↔
      u.val % 2 = y.val % 2 := by
    constructor
    · intro e
      have := congrArg UScalar.val e
      change u.val % 2 % 256 = y.val % 2 % 256 at this
      omega
    · rintro e
      rw [e]
  have hxn : (if qr then n else t * n) * d =
      (if qr then rind.spec.swu.firstX a b z t else t * rind.spec.swu.firstX a b z t) * d ^ 2 := by
    rw [← hx]
    cases qr <;> simp <;> field_simp <;> ring
  dsimp only [num, d, n, k, t] at hr
  simp only [mid.hash_to_curve.map_to_curve, h.nonSquare, h.sqr, h.mul, h.add, h.coeffB,
    h.one, h.coeffA, h.neg, h.zero, h.eq, h.select, h.sign, bind_ok, decide_eq_true_eq,
    ite_not, hr]
  change (do
    let y₂ ← ops.mul (repr (t * u)) (repr r)
    let y₃ ← ops.select y₂ (repr r) qr
    let ny ← ops.neg y₃
    let sy ← ops.sgn0 y₃
    let ys ← ops.select ny y₃ (decide ((⟨BitVec.ofNat 8 (u.val % 2)⟩ : U8) = sy))
    let Y ← ops.mul ys (repr (d ^ 2 * d))
    ok (Array.make 3#usize [repr ((if qr then n else t * n) * d), Y, repr d])) = _
  simp only [h.mul, h.select, h.neg, h.sign, bind_tc_eq, bind_ok, decide_eq_true_eq, hxn]
  change ok (Array.make 3#usize [_, repr ((if
    ((⟨BitVec.ofNat 8 (u.val % 2)⟩ : U8) = ⟨BitVec.ofNat 8 (y.val % 2)⟩)
    then y else -y) * (d ^ 2 * d)), repr d]) = _
  simp only [hsign, ← pow_succ]
  rfl

/-- Three Jacobian coordinates in the order the translated point routines take. -/
def triple {C : Type} (repr : ZMod p → C) (x y z : ZMod p) : Array C 3#usize :=
  Array.make 3#usize [repr x, repr y, repr z]

private theorem triple_x {C : Type} (repr : ZMod p → C) (x y z : ZMod p) :
    Array.index_usize (triple repr x y z) 0#usize = ok (repr x) := by rfl

private theorem triple_y {C : Type} (repr : ZMod p → C) (x y z : ZMod p) :
    Array.index_usize (triple repr x y z) 1#usize = ok (repr y) := by rfl

private theorem triple_z {C : Type} (repr : ZMod p → C) (x y z : ZMod p) :
    Array.index_usize (triple repr x y z) 2#usize = ok (repr z) := by rfl

/-- On finite Jacobian inputs the translated complete addition selects by
affine equality, even when the two representatives have unrelated scales.
Opposite points keep the addition's X and Y and set Z to zero. -/
theorem sum_spec {C : Type} (ops : mid.hash_to_curve.Curve C) (p : ℕ) [Fact p.Prime]
    (repr : ZMod p → C) (a b z c₂ : ZMod p) (h : SwuField ops p repr a b z c₂)
    (x₀ y₀ z₀ x₁ y₁ z₁ ax ay az dx dy dz : ZMod p) (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (added : ops.add_points (triple repr x₀ y₀ z₀) (triple repr x₁ y₁ z₁) =
      ok (triple repr ax ay az))
    (doubled : ops.double_point (triple repr x₀ y₀ z₀) = ok (triple repr dx dy dz)) :
    mid.hash_to_curve.sum ops (triple repr x₀ y₀ z₀) (triple repr x₁ y₁ z₁) =
      ok (if x₀ / z₀ ^ 2 = x₁ / z₁ ^ 2 then
          if y₀ / z₀ ^ 3 = y₁ / z₁ ^ 3 then triple repr dx dy dz else triple repr ax ay 0
        else triple repr ax ay az) := by
  simp only [div_eq_div_iff (pow_ne_zero 2 hz₀) (pow_ne_zero 2 hz₁),
    div_eq_div_iff (pow_ne_zero 3 hz₀) (pow_ne_zero 3 hz₁)]
  simp only [mid.hash_to_curve.sum, triple_x, triple_y, triple_z, bind_ok, h.mul, h.sqr, h.eq,
    h.select, h.zero, added, doubled, ← pow_succ]
  by_cases hx : x₀ * z₁ ^ 2 = x₁ * z₀ ^ 2 <;>
    by_cases hy : y₀ * z₁ ^ 3 = y₁ * z₀ ^ 3 <;> simp [hx, hy, triple]

/-- The assembly addition may return arbitrary limbs at equal inputs.
The complete wrapper discards them before exposing the result. -/
theorem sum_select {C : Type} (ops : mid.hash_to_curve.Curve C) (p : ℕ) [Fact p.Prime]
    (repr : ZMod p → C) (a b z c₂ : ZMod p) (h : SwuField ops p repr a b z c₂)
    (sel : ∀ (x y : C) (b : Bool), ops.select x y b = ok (if b then y else x))
    (x₀ y₀ z₀ x₁ y₁ z₁ : ZMod p) (ax ay az dx dy dz : C) (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (added : ops.add_points (triple repr x₀ y₀ z₀) (triple repr x₁ y₁ z₁) =
      ok (Array.make 3#usize [ax, ay, az]))
    (doubled : ops.double_point (triple repr x₀ y₀ z₀) = ok (Array.make 3#usize [dx, dy, dz])) :
    mid.hash_to_curve.sum ops (triple repr x₀ y₀ z₀) (triple repr x₁ y₁ z₁) =
      ok (if x₀ / z₀ ^ 2 = x₁ / z₁ ^ 2 then
            if y₀ / z₀ ^ 3 = y₁ / z₁ ^ 3 then Array.make 3#usize [dx, dy, dz]
            else Array.make 3#usize [ax, ay, repr 0]
          else Array.make 3#usize [ax, ay, az]) := by
  have ix (x y z : C) : Array.index_usize (Array.make 3#usize [x,y,z]) 0#usize = ok x := by rfl
  have iy (x y z : C) : Array.index_usize (Array.make 3#usize [x,y,z]) 1#usize = ok y := by rfl
  have iz (x y z : C) : Array.index_usize (Array.make 3#usize [x,y,z]) 2#usize = ok z := by rfl
  simp only [div_eq_div_iff (pow_ne_zero 2 hz₀) (pow_ne_zero 2 hz₁),
    div_eq_div_iff (pow_ne_zero 3 hz₀) (pow_ne_zero 3 hz₁)]
  simp only [mid.hash_to_curve.sum, triple_x, triple_y, triple_z, bind_ok, h.mul, h.sqr, h.eq,
    added, doubled, ix, iy, iz, sel, h.zero, ← pow_succ]
  by_cases hx : x₀ * z₁ ^ 2 = x₁ * z₀ ^ 2 <;>
    by_cases hy : y₀ * z₁ ^ 3 = y₁ * z₀ ^ 3 <;> simp [hx, hy]

/-- The public-key boundary refuses the point at infinity. On a finite point
it returns the result of the curve's affine conversion. -/
theorem affine_or_small_order_spec {C P T : Type} (ops : mid.hash_to_curve.Curve C)
    (convert : core.ops.function.FnOnce T (Array C 3#usize) P) (affine : T)
    (p : ℕ) [Fact p.Prime] (repr : ZMod p → C) (a b z c₂ : ZMod p)
    (h : SwuField ops p repr a b z c₂) (X Y Z : ZMod p) :
    mid.hash_to_curve.affine_or_small_order ops convert (triple repr X Y Z) affine =
      (if Z = 0 then ok (core.result.Result.Err (error.Error.KeyRejected .SmallOrder))
       else do
         let out ← convert.call_once affine (triple repr X Y Z)
         ok (core.result.Result.Ok out)) := by
  by_cases hz : Z = 0 <;>
    simp [mid.hash_to_curve.affine_or_small_order, triple_z, h.zero, h.eq, low.ct.into_public,
      core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from,
      error.Error.Insts.CoreConvertFromKeyFormatError, hz, bind_ok]

end rind.x86_64
