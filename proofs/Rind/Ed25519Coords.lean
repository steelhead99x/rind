module
public import Rind.Ed25519
public import Rind.SpecTest.Ed25519
@[expose] public section
open Aeneas Aeneas.Std

/-!
# s2n-bignum's projective coordinates and `Rind.Ed25519`'s

The generated axioms state edwards25519's projective coordinates as HOL Light
defines them, `edProjectiveXyz` and `edExprojectiveXyzw`, by division in the
field; the hand-written statements, as `Projective` and `ExProjective`, by
congruences of the words. These agree for a point on the curve.
-/

namespace rind.spec

section Projective

local notation "F" => ZMod p25519

/-- A number below p as an element of the field, read back. -/
theorem ed_val_cast {x : Int} (h0 : 0 ≤ x) (h : x < p25519) : (((x : F).val : Nat) : Int) = x := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h]

theorem ed_cast_ne {Z : Nat} (h : Z < p25519) (h0 : Z ≠ 0) : (Z : F) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => h0 (Nat.eq_zero_of_dvd_of_lt hd h)

/-- `X / Z` is `x`, for `x` and `Z` in [0, p) and `Z` nonzero, exactly when
`X ≡ x Z`. -/
theorem ed_div_iff {X Z : Nat} {x : Int} (hZ : Z < p25519) (hZ0 : Z ≠ 0) (hx0 : 0 ≤ x) (hx : x < p25519) :
    ((((X : F) * (Z : F)⁻¹).val : Nat) : Int) = x ↔ (X : Int) ≡ x * Z [ZMOD p25519] := by
  have hz := ed_cast_ne hZ hZ0
  rw [← div_eq_mul_inv, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  constructor
  · intro h
    have h' := congrArg (fun i : Int => (i : F)) h
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h'
    rw [← h', div_mul_cancel₀ _ hz]
  · intro h
    rw [h, mul_div_cancel_right₀ _ hz]
    exact ed_val_cast hx0 hx

/-- `P`'s coordinates are in [0, p), as `edOnCurve` and `edProjectiveXyz` say. -/
def edReduced (P : EdPoint) : Prop := 0 ≤ P.1 ∧ P.1 < p25519 ∧ 0 ≤ P.2 ∧ P.2 < p25519

theorem edReduced_of_onCurve {P : EdPoint} (h : edOnCurve P) : edReduced P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem edReduced_of_xyz {P : EdPoint} {q : Nat × Nat × Nat} (h : edProjectiveXyz P q) : edReduced P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem projective_xyz {P : EdPoint} (hP : edReduced P) {q : List U64} :
    Projective P q ↔ edProjectiveXyz P (tripleNat q) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  unfold Projective edProjectiveXyz tripleNat
  constructor
  · rintro ⟨hx, hy, hz, hz0, ex, ey⟩
    exact ⟨h1, h2, h3, h4, hx, hy, hz, hz0, (ed_div_iff hz hz0 h1 h2).2 ex, (ed_div_iff hz hz0 h3 h4).2 ey⟩
  · rintro ⟨-, -, -, -, hx, hy, hz, hz0, ex, ey⟩
    exact ⟨hx, hy, hz, hz0, (ed_div_iff hz hz0 h1 h2).1 ex, (ed_div_iff hz hz0 h3 h4).1 ey⟩

/-- With `X ≡ x Z` and `Y ≡ y Z`, `W / Z` is `x y` exactly when `W Z ≡ X Y`. -/
theorem ed_w_iff {X Y Z W : Nat} {x y : Int} (hZ : Z < p25519) (hZ0 : Z ≠ 0)
    (ex : (X : Int) ≡ x * Z [ZMOD p25519]) (ey : (Y : Int) ≡ y * Z [ZMOD p25519]) :
    ((((W : F) * (Z : F)⁻¹).val : Nat) : Int) = ((((x * y : Int) : F).val : Nat) : Int) ↔
      (W : Int) * Z ≡ (X : Int) * Y [ZMOD p25519] := by
  have hz := ed_cast_ne hZ hZ0
  rw [← div_eq_mul_inv]
  rw [← ZMod.intCast_eq_intCast_iff] at ex ey ⊢
  push_cast at ex ey ⊢
  rw [Int.natCast_inj, (ZMod.val_injective _).eq_iff, ex, ey, div_eq_iff hz]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply mul_right_cancel₀ hz
    rw [h]
    ring

theorem exProjective_xyzw {P : EdPoint} (hP : edReduced P) {q : List U64} :
    ExProjective P q ↔ edExprojectiveXyzw P (quadrupleNat q) := by
  unfold ExProjective edExprojectiveXyzw quadrupleNat
  constructor
  · rintro ⟨hpr, hw, ew⟩
    refine ⟨(projective_xyz hP).1 hpr, hw, ?_⟩
    obtain ⟨-, -, hz, hz0, ex, ey⟩ := hpr
    exact (ed_w_iff hz hz0 ex ey).2 ew
  · rintro ⟨hpr, hw, ew⟩
    have hpr' : Projective P q := (projective_xyz hP).2 hpr
    refine ⟨hpr', hw, ?_⟩
    obtain ⟨-, -, hz, hz0, ex, ey⟩ := hpr'
    exact (ed_w_iff hz hz0 ex ey).1 ew

end Projective

end rind.spec
