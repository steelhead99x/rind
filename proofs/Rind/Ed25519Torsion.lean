module
public import Rind.Ed25519Group
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
@[expose] public section
open Aeneas Aeneas.Std rind.spec rind.edwards

/-!
# edwards25519's points of small order

A point's multiple by the cofactor 8 is the identity exactly when its y is in
libsodium's list, `edSmallOrderY`, which `high::ed25519::has_small_order`
checks: `edPow_8_eq_id_iff`. So that check is RFC 9381 section 5.4.5's
`ECVRF_validate_key` on a point that decodes.

The group has 8L points (`card_eq`), and `T₈ + B` has order 8L, so it is
cyclic, and at most 8 of its points have a multiple by 8 that is the identity:
the 8 multiples of `T₈`, whose y the kernel computes. A point with one of
those y is one of them or its negation, as the two points with one y have
opposite x.
-/

namespace rind.spec

noncomputable instance : Fintype (Point dF) := Fintype.ofFinite _

/-- `T₈`, a point of order 8, in the group. -/
noncomputable def t8 : Point dF := toPoint edT8 edOnCurve_T8

theorem addOrderOf_t8 : addOrderOf t8 = 8 := by
  have hT4 := edMulCheck_spec t8 256 _ _ (coords_toPoint edT8 edOnCurve_T8 ▸ mulCheck_T8_4)
  have hT8 := edMulCheck_spec t8 256 _ _ (coords_toPoint edT8 edOnCurve_T8 ▸ mulCheck_T8_8)
  refine (addOrderOf_eq_prime_pow (p := 2) (n := 2) (fun h0 => ?_)
    (eq_zero_of_coords (by simpa using hT8))).trans (by norm_num)
  have := congrArg coords h0
  rw [show 2 ^ 2 = 4 by rfl, hT4] at this
  norm_num [coords, ZMod.val_zero, ZMod.val_one, p25519] at this

theorem addOrderOf_B : addOrderOf (toPoint edB edOnCurve_B) = n25519 := by
  have hB := edMulCheck_spec (toPoint edB edOnCurve_B) 256 _ _ (coords_toPoint edB edOnCurve_B ▸ mulCheck_B)
  refine addOrderOf_eq_prime (eq_zero_of_coords hB) fun h0 => ?_
  have := congrArg coords h0
  rw [coords_toPoint] at this
  simp [coords, edB, ZMod.val_one] at this

instance : IsAddCyclic (Point dF) := by
  refine isAddCyclic_of_addOrderOf_eq_card (t8 + toPoint edB edOnCurve_B) ?_
  rw [(AddCommute.all _ _).addOrderOf_add_eq_mul_addOrderOf_of_coprime
    (by rw [addOrderOf_t8, addOrderOf_B]; decide), addOrderOf_t8, addOrderOf_B, card_eq]

/-- A point whose multiple by 8 is the identity is a multiple of `T₈`. -/
theorem torsion_mem {Q : Point dF} (h : 8 • Q = 0) : ∃ k < 8, Q = k • t8 := by
  classical
  let S := Finset.univ.filter fun a : Point dF => 8 • a = 0
  let T := (Finset.range 8).image fun k => k • t8
  have hT : T.card = 8 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    exact nsmul_injOn_Iio_addOrderOf (x := t8) (by rw [addOrderOf_t8]; simpa using hi)
      (by rw [addOrderOf_t8]; simpa using hj) e
  have hTS : T ⊆ S := by
    intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← mul_nsmul', mul_comm, mul_nsmul', ← addOrderOf_t8, addOrderOf_nsmul_eq_zero, nsmul_zero]
  have hS : S.card ≤ 8 := IsAddCyclic.card_nsmul_eq_zero_le (by norm_num)
  have e : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
  have hQ : Q ∈ S := by simp [S, h]
  rw [← e] at hQ
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
  exact ⟨k, Finset.mem_range.mp hk, rfl⟩

/-- Each multiple of `T₈` below 8 has its y in the list, and each y in the
list below p is one of theirs: checked by the kernel. -/
theorem t8_ys :
    ((List.range 8).all fun k => match edMulCheck (edT8.1.toNat, edT8.2.toNat) 256 k with
      | some R => decide (R.2 ∈ edSmallOrderY)
      | none => false) = true ∧
    ((edSmallOrderY.filter (· < p25519)).all fun y => (List.range 8).any fun k =>
      (edMulCheck (edT8.1.toNat, edT8.2.toNat) 256 k).map Prod.snd == some y) = true := by
  decide +kernel

/-- Two points with one y are equal or opposite. -/
theorem eq_or_neg_of_y {Q R : Point dF} (h : Q.1.2 = R.1.2) : Q = R ∨ Q = -R := by
  have hQ := x_sq Q.2
  have hR := x_sq R.2
  rw [h] at hQ
  rcases sq_eq (hQ.trans hR.symm) with e | e
  · exact Or.inl (Point.ext (Prod.ext e h))
  · exact Or.inr (Point.ext (Prod.ext e h))

/-- A point's multiple by 8 is the identity exactly when its y is in
libsodium's list. -/
theorem edPow_8_eq_id_iff {P : EdPoint} (hP : edOnCurve P) :
    edPow P 8 = (0, 1) ↔ P.2.toNat ∈ edSmallOrderY := by
  obtain ⟨Q, rfl⟩ := exists_ofPoint hP
  have hy : (ofPoint Q).2.toNat = (coords Q).2 := by
    show (Q.1.2.val : Int).toNat = Q.1.2.val
    exact Int.toNat_natCast _
  have hc : coords t8 = (edT8.1.toNat, edT8.2.toNat) := coords_toPoint edT8 edOnCurve_T8
  rw [hy, show ((0, 1) : EdPoint) = edId from rfl, edPow_ofPoint, edId_ofPoint]
  have inj : ofPoint (8 • Q) = ofPoint 0 ↔ 8 • Q = 0 := by
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    simp only [ofPoint, Prod.mk.injEq, Int.natCast_inj] at e
    exact Point.ext (Prod.ext (ZMod.val_injective _ e.1) (ZMod.val_injective _ e.2))
  rw [inj]
  obtain ⟨ys, xs⟩ := t8_ys
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := torsion_mem h
    have hm := List.all_eq_true.mp ys k (List.mem_range.mpr hk)
    rcases e : edMulCheck (edT8.1.toNat, edT8.2.toNat) 256 k with _ | R
    · simp [e] at hm
    · rw [e] at hm
      rw [edMulCheck_spec t8 256 k R (hc ▸ e)]
      simpa using hm
  · intro h
    have hlt : (coords Q).2 < p25519 := ZMod.val_lt Q.1.2
    have hm := List.all_eq_true.mp xs _ (List.mem_filter.mpr ⟨h, by simpa using hlt⟩)
    obtain ⟨k, hk, hk'⟩ := List.any_eq_true.mp hm
    rcases e : edMulCheck (edT8.1.toNat, edT8.2.toNat) 256 k with _ | R
    · simp [e] at hk'
    · rw [e] at hk'
      have hR := edMulCheck_spec t8 256 k R (hc ▸ e)
      have hyR : (coords (k • t8)).2 = (coords Q).2 := by rw [hR]; simpa using hk'
      have hzero : 8 • (k • t8) = 0 := by
        rw [← mul_nsmul', mul_comm, mul_nsmul', ← addOrderOf_t8, addOrderOf_nsmul_eq_zero, nsmul_zero]
      rcases eq_or_neg_of_y (Q := Q) (R := k • t8) (ZMod.val_injective _ (by simpa [coords] using hyR.symm)) with
        e' | e'
      · rw [e', hzero]
      · rw [e', smul_neg, hzero, neg_zero]

end rind.spec
