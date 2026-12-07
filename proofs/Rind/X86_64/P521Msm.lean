module
public import Rind.X86_64.S2nBignum
public import Rind.X86_64.Naf
public import Rind.X86_64.NistKeys
public import Rind.RsaLemmas
public import Rind.P521Group
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec
open rind.x86_64.Naf (nafVal nafDigit nafVal_drop naf_bounded_spec)

/-!
# P-521's public sums, `JacobianPoint::public_sum`

`public_sum_spec` proves that `mid::p521`'s `public_sum` returns each point
times its scalar, summed, in Mathlib's group of the curve's points, over
s2n-bignum's point routines, which hold reduced coordinates rather than
Montgomery forms. It is `Rind.X86_64.P256Sum`'s Straus loop, over the
point operations this file proves first: `public_add_affine` compares the
points before it adds, so it is P-521's addition for any two points.
-/

namespace rind.x86_64.P521

abbrev feNat (fe : mid.p521.FieldElement) := wordsNat fe.val

@[step]
theorem point_x_spec (pt : mid.p521.AffinePoint) :
    mid.p521.AffinePoint.x pt ⦃ fe => feNat fe = wordsNat (pt.xy.val.take 9) ⦄ := by
  unfold mid.p521.AffinePoint.x
  have hl : pt.xy.val.length = 18 := pt.xy.property
  step* <;> simp_all [feNat, mid.p521.AffinePoint.X, List.slice, Slice.length]

@[step]
theorem point_y_spec (pt : mid.p521.AffinePoint) :
    mid.p521.AffinePoint.y pt ⦃ fe => feNat fe = wordsNat ((pt.xy.val.drop 9).take 9) ⦄ := by
  unfold mid.p521.AffinePoint.y
  have hl : pt.xy.val.length = 18 := pt.xy.property
  step* <;> simp_all [feNat, mid.p521.AffinePoint.Y, List.slice, Slice.length]

@[step]
theorem jac_x_spec (j : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.x j ⦃ fe => feNat fe = wordsNat (j.xyz.val.take 9) ⦄ := by
  apply WP.spec_mono (Swu.jac_x_spec j)
  intro fe hfe
  simp [feNat, hfe]

@[step]
theorem jac_y_spec (j : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.y j ⦃ fe => feNat fe = wordsNat ((j.xyz.val.drop 9).take 9) ⦄ := by
  apply WP.spec_mono (Swu.jac_y_spec j)
  intro fe hfe
  simp [feNat, hfe]

@[step]
theorem jac_z_spec (j : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.z j ⦃ fe => feNat fe = wordsNat ((j.xyz.val.drop 18).take 9) ⦄ := by
  apply WP.spec_mono (Swu.jac_z_spec j)
  intro fe hfe
  simp [feNat, hfe]

@[step]
theorem mul_spec (_hr : Runs) (a b : mid.p521.FieldElement) (ha : feNat a < p521) (hb : feNat b < p521) :
    mid.p521.FieldElement.mul a b ⦃ r => feNat r = (feNat a * feNat b) % p521 ⦄ := by
  unfold mid.p521.FieldElement.mul mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step with bignum_mul_p521_mux_spec _hr _ a b as ⟨r, hr⟩
  exact hr ha hb

@[step]
theorem sqr_spec (_hr : Runs) (a : mid.p521.FieldElement) (ha : feNat a < p521) :
    mid.p521.FieldElement.sqr a ⦃ r => feNat r = (feNat a ^ 2) % p521 ⦄ := by
  unfold mid.p521.FieldElement.sqr mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step with bignum_sqr_p521_mux_spec _hr _ a as ⟨r, hr⟩
  exact hr ha

@[step]
theorem negate_spec (_hr : Runs) (a : mid.p521.FieldElement) (ha : feNat a < p521) :
    mid.p521.FieldElement.negate a ⦃ r => feNat r = (p521 - feNat a) % p521 ⦄ := by
  unfold mid.p521.FieldElement.negate mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step with bignum_neg_p521_spec _ a as ⟨r, hr⟩
  exact hr ha.le

@[step]
theorem double_spec (_hr : Runs) (pt : mid.p521.JacobianPoint) (P : nist.Point)
    (h : p521Represents P pt.xyz.val) :
    mid.p521.JacobianPoint.double pt ⦃ r => p521Represents (nist.add p521 P P) r.xyz.val ⦄ := by
  unfold mid.p521.JacobianPoint.double mid.p521.JacobianPoint.infinity
  step*

@[step]
theorem add_affine_ne_spec (_hr : Runs) (pt : mid.p521.JacobianPoint) (p : mid.p521.AffinePoint)
    (P Q : nist.Point) (hP : p521Represents P pt.xyz.val) (hQ : p521Affine Q p.xy.val) (hne : P ≠ Q) :
    mid.p521.JacobianPoint.add_affine pt p ⦃ r => p521Represents (nist.add p521 P Q) r.xyz.val ⦄ := by
  unfold mid.p521.JacobianPoint.add_affine mid.p521.JacobianPoint.infinity
  step*

/-! ## The field -/

theorem p521_pos : 0 < p521 := by simp only [p521]; decide

/-- Numbers below the prime are equal where their residues are. -/
theorem cast_inj {a b : Nat} (ha : a < p521) (hb : b < p521) : a = b ↔ (a : ZMod p521) = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- A number below the prime is a residue's value where it casts to it. -/
theorem eq_val_iff {a : Nat} (ha : a < p521) (v : ZMod p521) : a = v.val ↔ (a : ZMod p521) = v := by
  constructor
  · rintro rfl; exact ZMod.natCast_zmod_val v
  · rintro rfl; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]

theorem ofJacobian_zero (x y : Nat) : nist.ofJacobian p521 x y 0 = none := by
  simp [nist.ofJacobian]

theorem ofJacobian_ne (x y z : Nat) (hz : z ≠ 0) :
    nist.ofJacobian p521 x y z =
      some (((x : ZMod p521) * ((z : ZMod p521) ^ 2)⁻¹).val, ((y : ZMod p521) * ((z : ZMod p521) ^ 3)⁻¹).val) := by
  unfold nist.ofJacobian
  rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]

theorem wordsNat_zeros (n : Nat) : wordsNat (List.replicate n 0#u64) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordsNat, List.replicate_succ, List.map_cons, Nat.ofDigits_cons] at ih ⊢
    rw [ih]
    rfl

@[step]
theorem array_eq_spec (a b : Std.Array U64 9#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b ⦃ r => r ↔ a.val = b.val ⦄ := by
  have : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.val_to_slice]
  rw [this]
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ (fun x y => by simp [liftFun2]))
  intro r hr
  rw [hr, Slice.eq_iff, Array.val_to_slice, Array.val_to_slice]

@[step]
theorem fe_public_eq_spec (a b : mid.p521.FieldElement) :
    mid.p521.FieldElement.public_eq a b ⦃ r => r ↔ feNat a = feNat b ⦄ := by
  unfold mid.p521.FieldElement.public_eq
  apply WP.spec_mono (array_eq_spec a b)
  intro r hr
  rw [hr]
  exact ⟨fun h => by simp [feNat, h],
    fun h => rind.spec.rsa.wordsNat_inj _ _ (by rw [a.property, b.property]) h⟩

/-! ## Points -/

instance : Inhabited mid.p521.AffinePoint := ⟨⟨Array.repeat 18#usize 0#u64⟩⟩

/-- `pt` holds `P` in s2n-bignum's Jacobian coordinates. -/
abbrev jrep (P : nist.Point) (pt : mid.p521.JacobianPoint) : Prop := p521Represents P pt.xyz.val

@[step]
theorem infinity_spec : mid.p521.JacobianPoint.infinity ⦃ pt => jrep none pt ⦄ := by
  unfold mid.p521.JacobianPoint.infinity
  simp only [WP.spec_ok, jrep, p521Represents, Std.Array.repeat_val, List.take_replicate, List.drop_replicate,
    wordsNat_zeros]
  exact ⟨p521_pos, p521_pos, p521_pos, ofJacobian_zero 0 0⟩

@[step]
theorem is_infinity_spec (pt : mid.p521.JacobianPoint) (P : nist.Point) (h : jrep P pt) :
    mid.p521.JacobianPoint.public_is_infinity pt ⦃ b => b ↔ P = none ⦄ := by
  unfold mid.p521.JacobianPoint.public_is_infinity mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨fz, hfz⟩
  step as ⟨b, hb⟩
  obtain ⟨-, -, -, hP⟩ := h
  have h0 : feNat (Array.repeat 9#usize core.default.DefaultU64.default) = 0 := by
    simp [feNat, Std.Array.repeat_val, core.default.DefaultU64.default, wordsNat, Nat.ofDigits]
  rw [hb, h0, ← hP, ← hfz]
  by_cases hz : feNat fz = 0
  · simp [hz, ofJacobian_zero]
  · simp [hz, ofJacobian_ne _ _ _ hz]

theorem from_affine_val (p : mid.p521.AffinePoint) :
    mid.p521.JacobianPoint.from_affine p ⦃ pt => pt.xyz.val = p.xy.val ++ mid.p521.CURVE_ONE.val ⦄ := by
  unfold mid.p521.JacobianPoint.from_affine
  have hl : (p.xy.val).length = 18 := p.xy.property
  step*
  · simp [mid.p521.JacobianPoint.XY]
  · simp [mid.p521.JacobianPoint.XY]
  · simp [s_post1, s1_post, mid.p521.JacobianPoint.XY, hl]
  · simp [mid.p521.JacobianPoint.Z]
  · simp [mid.p521.JacobianPoint.Z]
  · simp [s3_post1, s4_post, mid.p521.JacobianPoint.Z, mid.p521.CURVE_ONE, Array.make]
  · rw [s3_post2, s5_post, s4_post, s2_post, s_post2, s1_post]
    simp [mid.p521.JacobianPoint.XY, mid.p521.JacobianPoint.Z, Array.val_to_slice, List.setSlice!, hl,
      Std.Array.repeat_val, mid.p521.CURVE_ONE, Array.make]

theorem CURVE_ONE_val : wordsNat mid.p521.CURVE_ONE.val = 1 := by
  simp [mid.p521.CURVE_ONE, Array.make, wordsNat, Nat.ofDigits]

@[step]
theorem from_affine_spec (p : mid.p521.AffinePoint) (P : nist.Point) (h : p521Affine P p.xy.val) :
    mid.p521.JacobianPoint.from_affine p ⦃ pt => jrep P pt ⦄ := by
  apply WP.spec_mono (from_affine_val p)
  intro pt hpt
  have hl : p.xy.val.length = 18 := p.xy.property
  have hol : mid.p521.CURVE_ONE.val.length = 9 := mid.p521.CURVE_ONE.property
  obtain ⟨hx, hy, rfl⟩ := h
  have e1 : (p.xy.val ++ mid.p521.CURVE_ONE.val).take 9 = p.xy.val.take 9 := by
    simp [List.take_append, hl]
  have e2 : ((p.xy.val ++ mid.p521.CURVE_ONE.val).drop 9).take 9 = (p.xy.val.drop 9).take 9 := by
    simp [List.drop_append, hl]
  have e3 : ((p.xy.val ++ mid.p521.CURVE_ONE.val).drop 18).take 9 = mid.p521.CURVE_ONE.val := by
    simp [hl, hol]
  simp only [jrep, p521Represents, hpt, e1, e2, e3, CURVE_ONE_val]
  refine ⟨hx, hy, by simp only [p521]; decide, ?_⟩
  rw [ofJacobian_ne _ _ _ one_ne_zero]
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

@[step]
theorem negate_y_spec (_hr : Runs) (pt : mid.p521.AffinePoint) (P : nist.Point) (h : p521Affine P pt.xy.val) :
    mid.p521.AffinePoint.negate_y pt ⦃ r => p521Affine (nist.neg p521 P) r.xy.val ⦄ := by
  unfold mid.p521.AffinePoint.negate_y
  have hl : (pt.xy.val).length = 18 := pt.xy.property
  simp only [p521Affine] at h
  obtain ⟨hx, hy, rfl⟩ := h
  step as ⟨fy, hfy⟩
  step with negate_spec _hr fy (by rw [hfy]; exact hy) as ⟨ny, hny⟩
  step*
  · simp [mid.p521.AffinePoint.Y]
  · simp [mid.p521.AffinePoint.Y]
  · simp [s_post1, s1_post, mid.p521.AffinePoint.Y]
  · have hny' : ny.val.length = 9 := ny.property
    have hv : (index_mut_back s2).val = pt.xy.val.take 9 ++ ny.val := by
      rw [s_post2, s2_post, s1_post, Array.val_to_slice]
      simp [mid.p521.AffinePoint.Y, List.setSlice!, hl, hny']
    rw [hv]
    have e1 : (pt.xy.val.take 9 ++ ny.val).take 9 = pt.xy.val.take 9 := by simp [hl]
    have e2 : ((pt.xy.val.take 9 ++ ny.val).drop 9).take 9 = ny.val := by simp [hl, hny']
    simp only [p521Affine, e1, e2, nist.neg]
    refine ⟨hx, ?_, ?_⟩
    · show feNat ny < p521
      rw [hny]; exact Nat.mod_lt _ p521_pos
    · rw [show wordsNat ny.val = feNat ny from rfl, hny, hfy, Nat.mod_eq_of_lt hy]

/-- A reduced product `x · w` is `X` where `x` is `X / c`, for `w` naming `c`. -/
theorem cmp_iff {x X w : Nat} (c : ZMod p521) (hx : x < p521) (hX : X < p521) (hw : (w : ZMod p521) = c)
    (hc : c ≠ 0) : x * w % p521 = X ↔ x = ((X : ZMod p521) * c⁻¹).val := by
  rw [cast_inj (Nat.mod_lt _ p521_pos) hX, eq_val_iff hx, eq_mul_inv_iff_mul_eq₀ hc, ZMod.natCast_mod,
    Nat.cast_mul, hw]

/-- `public_add_affine`: the sum, for any two points. It compares them first,
so `p521_jmixadd` only ever adds distinct ones. -/
@[step]
theorem add_affine_spec (_hr : Runs) (pt : mid.p521.JacobianPoint) (p : mid.p521.AffinePoint)
    (P1 P2 : nist.Point) (h1 : jrep P1 pt) (h2 : p521Affine P2 p.xy.val) :
    mid.p521.JacobianPoint.public_add_affine pt p ⦃ r => jrep (nist.add p521 P1 P2) r ⦄ := by
  unfold mid.p521.JacobianPoint.public_add_affine
  step with is_infinity_spec pt P1 h1 as ⟨b, hb⟩
  split
  · rename_i hbt
    rw [hb.mp hbt]
    step with from_affine_spec p P2 h2 as ⟨r, hr⟩
    exact hr
  · rename_i hbf
    have hP1 : P1 ≠ none := fun h => hbf (hb.mpr h)
    have h1' := h1
    have h2' := h2
    simp only [jrep, p521Represents] at h1'
    simp only [p521Affine] at h2'
    obtain ⟨hX, hY, hZ, hP1eq⟩ := h1'
    obtain ⟨hpx, hpy, hP2⟩ := h2'
    generalize hXd : wordsNat (pt.xyz.val.take 9) = X at hX hP1eq
    generalize hYd : wordsNat ((pt.xyz.val.drop 9).take 9) = Y at hY hP1eq
    generalize hZd : wordsNat ((pt.xyz.val.drop 18).take 9) = Z at hZ hP1eq
    generalize hxd : wordsNat (p.xy.val.take 9) = px at hpx hP2
    generalize hyd : wordsNat ((p.xy.val.drop 9).take 9) = py at hpy hP2
    have hZ0 : Z ≠ 0 := fun h => hP1 (by rw [← hP1eq, h, ofJacobian_zero])
    have hz : (Z : ZMod p521) ≠ 0 := fun h => hZ0 ((cast_inj hZ p521_pos).mpr (by simpa using h))
    rw [ofJacobian_ne _ _ _ hZ0] at hP1eq
    have hlt : ∀ x, x % p521 < p521 := fun x => Nat.mod_lt _ p521_pos
    step as ⟨fz, hfz⟩
    rw [hZd] at hfz
    step with sqr_spec _hr fz (by rw [hfz]; exact hZ) as ⟨z2, hz2⟩
    step as ⟨fe1, hfe1⟩
    rw [hxd] at hfe1
    step with mul_spec _hr fe1 z2 (by rw [hfe1]; exact hpx) (by rw [hz2]; exact hlt _) as ⟨fe2, hfe2⟩
    step as ⟨fe3, hfe3⟩
    rw [hXd] at hfe3
    step as ⟨b1, hb1⟩
    have hxe : b1 ↔ px = ((X : ZMod p521) * ((Z : ZMod p521) ^ 2)⁻¹).val := by
      rw [hb1, hfe2, hfe1, hfe3]
      exact cmp_iff _ hpx hX (by rw [hz2, hfz, ZMod.natCast_mod, Nat.cast_pow]) (pow_ne_zero 2 hz)
    split
    · rename_i hb1t
      step as ⟨fe4, hfe4⟩
      rw [hyd] at hfe4
      step with mul_spec _hr z2 fz (by rw [hz2]; exact hlt _) (by rw [hfz]; exact hZ) as ⟨fe5, hfe5⟩
      step with mul_spec _hr fe4 fe5 (by rw [hfe4]; exact hpy) (by rw [hfe5]; exact hlt _) as ⟨fe6, hfe6⟩
      step as ⟨fe7, hfe7⟩
      rw [hYd] at hfe7
      step as ⟨b2, hb2⟩
      have hye : b2 ↔ py = ((Y : ZMod p521) * ((Z : ZMod p521) ^ 3)⁻¹).val := by
        rw [hb2, hfe6, hfe4, hfe7]
        exact cmp_iff _ hpy hY (by rw [hfe5, hz2, hfz]; push_cast [ZMod.natCast_mod]; ring) (pow_ne_zero 3 hz)
      split
      · rename_i hb2t
        have heq : P1 = P2 := by rw [← hP1eq, ← hP2, hxe.mp hb1t, hye.mp hb2t]
        step with double_spec _hr pt P1 h1 as ⟨r, hr⟩
        rw [← heq]; exact hr
      · rename_i hb2f
        step as ⟨r, hr⟩
        have hn : nist.add p521 P1 P2 = none := by
          rw [← hP1eq, ← hP2]
          have hy' : py ≠ ((Y : ZMod p521) * ((Z : ZMod p521) ^ 3)⁻¹).val := fun h => hb2f (hye.mpr h)
          simp only [nist.add, hxe.mp hb1t, ite_true]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy' h.1.symm))]
        rw [hn]; exact hr
    · rename_i hb1f
      have hne : P1 ≠ P2 := by
        rw [← hP1eq, ← hP2]
        intro h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact hb1f (hxe.mpr h.1.symm)
      step with add_affine_ne_spec _hr pt p P1 P2 h1 h2 hne as ⟨r, hr⟩
      exact hr

/-! ## Sums

`public_sum` is `Rind.X86_64.P256Sum`'s Straus loop over the operations
above: each column doubles the sum and adds or subtracts each point whose
width-two digit there is nonzero. The scalars must be below 2⁵²¹, as reduced
scalars are, for their 522 digits to name them. -/

variable {b : ℕ}

set_option quotPrecheck false in
/-- The curve's points, Mathlib's group, for any `b`: the sum never reads it. -/
local notation "C" => (nist.curve p521 b).Point

instance : Inhabited C := ⟨0⟩

/-- An affine point and its scalar's form. -/
abbrev Form := mid.p521.AffinePoint × Std.Array I8 522#usize

/-- The points beside their forms' digits. -/
def pairs (Xs : List C) (ts : List Form) : List (C × List I8) :=
  List.zipWith (fun X t => (X, t.2.val)) Xs ts

/-- Each point times its form's digits from `i` up, summed. -/
noncomputable def prefixes (ps : List (C × List I8)) (i : Nat) : C :=
  (ps.map fun p => nafVal (p.2.drop i) • p.1).sum

/-- Each point times its form's digit `i`, summed. -/
noncomputable def column (ps : List (C × List I8)) (i : Nat) : C :=
  (ps.map fun p => (p.2[i]!).val • p.1).sum

theorem prefixes_step (ps : List (C × List I8)) (i : Nat) (hi : ∀ p ∈ ps, i < p.2.length) :
    prefixes ps i = prefixes ps (i + 1) + prefixes ps (i + 1) + column ps i := by
  induction ps with
  | nil => simp [prefixes, column]
  | cons p ps ih =>
    have hp := hi p List.mem_cons_self
    have hps := ih (fun q hq => hi q (List.mem_cons_of_mem _ hq))
    simp only [prefixes, column, List.map_cons, List.sum_cons] at hps ⊢
    rw [hps, nafVal_drop p.2 i hp, add_zsmul, mul_zsmul, two_zsmul]
    abel

/-- Each term's point is the affine point it holds, and its form's digits are
width-two digits. -/
def FormOk (X : C) (t : Form) : Prop :=
  p521Affine (nist.fromM X) t.1.xy.val ∧ ∀ j < 522, nafDigit 2 (t.2.val[j]!).val

theorem pairs_take_succ (Xs : List C) (ts : List Form) (n : Nat) (hX : n < Xs.length) (ht : n < ts.length) :
    pairs (Xs.take (n + 1)) (ts.take (n + 1)) = pairs (Xs.take n) (ts.take n) ++ [(Xs[n], ts[n].2.val)] := by
  simp only [pairs, List.take_add_one, List.getElem?_eq_getElem hX, List.getElem?_eq_getElem ht,
    Option.toList_some]
  rw [List.zipWith_append (by simp; omega)]
  rfl

theorem pairs_mem {Xs : List C} {ts : List Form} {p : C × List I8} (hp : p ∈ pairs Xs ts) :
    p.2.length = 522 := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hp
  simp only [pairs, List.getElem_zipWith]
  exact (ts[n]'(by simp [pairs] at hn; omega)).2.property

/-- A step of a slice's iterator: the element at its index, until the end. -/
theorem slice_next_spec {T : Type} (it : core.slice.iter.Iter T) :
    core.slice.iter.IteratorSliceIter.next it ⦃ o it' => it'.slice = it.slice ∧
      if h : it.i < it.slice.val.length then o = some it.slice.val[it.i] ∧ it'.i = it.i + 1
      else o = none ∧ it'.i = it.i ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases h : it.i < it.slice.val.length
  · rw [dite_eq_left (by simpa [Slice.len, Slice.length] using h)]
    simp only [WP.spec_ok, dite_eq_left h]
    exact ⟨rfl, rfl, rfl⟩
  · rw [dite_eq_right (by simpa [Slice.len, Slice.length] using h)]
    simp only [WP.spec_ok, dite_eq_right h]
    exact ⟨rfl, rfl, rfl⟩

/-- `public_add_digit` adds the point times a width-two digit. -/
@[step]
theorem add_digit_spec (_hr : Runs) (self : mid.p521.JacobianPoint) (point : mid.p521.AffinePoint)
    (d : I8) (A X : C) (ha : jrep (nist.fromM A) self) (hp : p521Affine (nist.fromM X) point.xy.val)
    (hd : nafDigit 2 d.val) :
    mid.p521.JacobianPoint.public_add_digit self point d ⦃ r => jrep (nist.fromM (A + d.val • X)) r ⦄ := by
  unfold mid.p521.JacobianPoint.public_add_digit
  split
  · rename_i hpos
    have hpos' : 0 < d.val := by simpa using (IScalar.lt_equiv _ _).mp hpos
    have h1 : d.val = 1 := by rcases hd with h | ⟨-, -, h⟩ <;> omega
    step with add_affine_spec _hr self point _ _ ha hp as ⟨r, hr⟩
    rwa [h1, one_zsmul, ← nist.fromM_add]
  · rename_i hpos
    split
    · rename_i hneg
      have hneg' : d.val < 0 := by simpa using (IScalar.lt_equiv _ _).mp hneg
      have h1 : d.val = -1 := by rcases hd with h | ⟨-, h, -⟩ <;> omega
      step with negate_y_spec _hr point _ hp as ⟨q, hq⟩
      rw [nist.neg_fromM] at hq
      step with add_affine_spec _hr self q _ _ ha hq as ⟨r, hr⟩
      rwa [h1, neg_one_zsmul, ← nist.fromM_add]
    · rename_i hneg
      have h0 : d.val = 0 := by
        have h1 : ¬ 0 < d.val := fun h => hpos ((IScalar.lt_equiv _ _).mpr (by simpa using h))
        have h2 : ¬ d.val < 0 := fun h => hneg ((IScalar.lt_equiv _ _).mpr (by simpa using h))
        omega
      simp only [WP.spec_ok]
      rwa [h0, zero_zsmul, add_zero]

theorem add_column_loop_spec (_hr : Runs) (i : Usize) (hi : i.val < 522) (terms : Slice Form) (Xs : List C)
    (hXl : Xs.length = terms.val.length) (hok : ∀ n < terms.val.length, FormOk Xs[n]! terms.val[n]!)
    (A : C) (n : Nat) (hn : n ≤ terms.val.length) (sum : mid.p521.JacobianPoint)
    (hs : jrep (nist.fromM (A + column (pairs (Xs.take n) (terms.val.take n)) i.val)) sum) :
    mid.p521.JacobianPoint.public_add_column_loop ⟨terms, n⟩ sum i ⦃ r =>
      jrep (nist.fromM (A + column (pairs Xs terms.val) i.val)) r ⦄ := by
  unfold mid.p521.JacobianPoint.public_add_column_loop
  apply loop.spec_decr_nat (fun x => terms.val.length - x.1.i)
    (fun x => x.1.slice = terms ∧ x.1.i ≤ terms.val.length ∧
      jrep (nist.fromM (A + column (pairs (Xs.take x.1.i) (terms.val.take x.1.i)) i.val)) x.2)
  · rintro ⟨⟨s, k⟩, sum⟩ ⟨hs, hk, hsum⟩
    simp only at hs hk hsum ⊢
    subst hs
    unfold mid.p521.JacobianPoint.public_add_column_loop.body
    step with slice_next_spec as ⟨o, it1, hsl, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hi1⟩ := ho
      simp only
      have hk' : k < s.val.length := hlt
      have hok' := hok k hk'
      rw [getElem!_pos s.val k hk'] at hok'
      rcases hpk : s.val[k] with ⟨pt, dg⟩
      rw [hpk] at hok'
      obtain ⟨hpt, hdg⟩ := hok'
      have hdl : dg.val.length = 522 := dg.property
      step as ⟨d, hd⟩
      have hd' : d = dg.val[i.val]! := by rw [hd, getElem!_pos _ _ (by omega)]
      step with add_digit_spec _hr sum pt d _ Xs[k]! hsum hpt (by rw [hd']; exact hdg i.val hi) as ⟨r, hr⟩
      refine ⟨by rw [hsl], by omega, ?_, by omega⟩
      rw [hi1, pairs_take_succ Xs s.val k (by omega) hk', hpk]
      rw [getElem!_pos Xs k (by omega), hd'] at hr
      simpa [column, add_assoc] using hr
    · obtain ⟨rfl, -⟩ := ho
      simp only [WP.spec_ok]
      have hk' : k = s.val.length := by omega
      rw [hk', List.take_of_length_le (by omega), List.take_of_length_le (le_refl _)] at hsum
      exact hsum
  · exact ⟨rfl, hn, hs⟩

@[step]
theorem add_column_spec (_hr : Runs) (sum : mid.p521.JacobianPoint) (terms : Slice Form) (i : Usize)
    (hi : i.val < 522) (Xs : List C) (hXl : Xs.length = terms.val.length)
    (hok : ∀ n < terms.val.length, FormOk Xs[n]! terms.val[n]!) (A : C) (hs : jrep (nist.fromM A) sum) :
    mid.p521.JacobianPoint.public_add_column sum terms i ⦃ r =>
      jrep (nist.fromM (A + column (pairs Xs terms.val) i.val)) r ⦄ := by
  unfold mid.p521.JacobianPoint.public_add_column
  rw [show SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter terms = ok ⟨terms, 0⟩ from rfl,
    bind_ok]
  exact add_column_loop_spec _hr i hi terms Xs hXl hok A 0 (by omega) sum (by simpa [column, pairs] using hs)

theorem straus_loop_spec (_hr : Runs) (terms : Slice Form) (Xs : List C) (hXl : Xs.length = terms.val.length)
    (hok : ∀ n < terms.val.length, FormOk Xs[n]! terms.val[n]!)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hs : iter.iter.start.val = 0)
    (he : iter.iter.end.val ≤ 522) (sum : mid.p521.JacobianPoint)
    (hsum : jrep (nist.fromM (prefixes (pairs Xs terms.val) iter.iter.end.val)) sum) :
    mid.p521.JacobianPoint.public_straus_loop iter terms sum ⦃ r =>
      jrep (nist.fromM (prefixes (pairs Xs terms.val) 0)) r ⦄ := by
  unfold mid.p521.JacobianPoint.public_straus_loop
  apply loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start.val = 0 ∧ x.1.iter.end.val ≤ 522 ∧
      jrep (nist.fromM (prefixes (pairs Xs terms.val) x.1.iter.end.val)) x.2)
  · rintro ⟨it, sum⟩ ⟨hs, he, hsum⟩
    simp only at hs he hsum ⊢
    unfold mid.p521.JacobianPoint.public_straus_loop.body
    step as ⟨o, it1, hst, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he1⟩ := ho
      simp only
      set S := prefixes (pairs Xs terms.val) it.iter.end.val
      step with is_infinity_spec sum _ hsum as ⟨b, hb⟩
      apply WP.spec_bind (Pₘ := fun r1 => jrep (nist.fromM (S + S)) r1)
      · split
        · rename_i hbt
          simp only [WP.spec_ok]
          have h0 : S = 0 := nist.eq_zero_of_fromM (hb.mp hbt)
          rw [h0, add_zero, ← h0]
          exact hsum
        · step with double_spec _hr sum _ hsum as ⟨r1, hr1⟩
          rw [← nist.fromM_add]; exact hr1
      intro r1 hr1
      step with add_column_spec _hr r1 terms it1.iter.end (by omega) Xs hXl hok _ hr1 as ⟨r2, hr2⟩
      refine ⟨by rw [hst]; exact hs, by omega, ?_, by omega⟩
      have hie : it1.iter.end.val + 1 = it.iter.end.val := he1
      rw [prefixes_step _ it1.iter.end.val (fun p hp => by rw [pairs_mem hp]; omega), hie]
      exact hr2
    · obtain rfl := ho
      simp only [WP.spec_ok]
      rwa [show it.iter.end.val = 0 by omega] at hsum
  · exact ⟨hs, he, hsum⟩

theorem prefixes_top (ps : List (C × List I8)) (hl : ∀ p ∈ ps, p.2.length = 522) : prefixes ps 522 = 0 := by
  simp only [prefixes]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  rw [List.drop_of_length_le (by rw [hl p hp])]
  simp [nafVal]

@[step]
theorem straus_spec (_hr : Runs) (terms : Slice Form) (Xs : List C) (hXl : Xs.length = terms.val.length)
    (hok : ∀ n < terms.val.length, FormOk Xs[n]! terms.val[n]!) :
    mid.p521.JacobianPoint.public_straus terms ⦃ r =>
      jrep (nist.fromM (prefixes (pairs Xs terms.val) 0)) r ⦄ := by
  unfold mid.p521.JacobianPoint.public_straus
  step as ⟨sum, hsum⟩
  step as ⟨iter, hiter⟩
  apply straus_loop_spec _hr terms Xs hXl hok iter (by simp [hiter]) (by simp [hiter])
  rw [show iter.iter.end.val = 522 by simp [hiter], prefixes_top _ (fun p hp => pairs_mem hp)]
  exact hsum

/-- Each point times its scalar, summed. -/
noncomputable def inputs (Xs : List C) (ts : List (mid.p521.AffinePoint × Std.Array U64 9#usize)) : C :=
  (List.zipWith (fun X (t : mid.p521.AffinePoint × Std.Array U64 9#usize) => (wordsNat t.2.val : Int) • X)
    Xs ts).sum

/-- What the term loop keeps: each form holds its term's point and its
scalar's width-two digits. -/
def FormsOf (terms : List (mid.p521.AffinePoint × Std.Array U64 9#usize)) (forms : List Form) : Prop :=
  forms.length ≤ terms.length ∧ ∀ m < forms.length, (forms[m]!).1 = (terms[m]!).1 ∧
    nafVal (forms[m]!).2.val = wordsNat (terms[m]!).2.val ∧ ∀ j < 522, nafDigit 2 ((forms[m]!).2.val[j]!).val

theorem sum_loop_spec (terms : Slice (mid.p521.AffinePoint × Std.Array U64 9#usize)) (n : Nat)
    (hn : n ≤ terms.val.length) (hs : ∀ m < terms.val.length, wordsNat (terms.val[m]!).2.val < 2 ^ 521)
    (forms : alloc.vec.Vec Form) (hf : forms.val.length = n) (hinv : FormsOf terms.val forms.val) :
    mid.p521.JacobianPoint.public_sum_loop ⟨terms, n⟩ forms ⦃ r =>
      r.val.length = terms.val.length ∧ FormsOf terms.val r.val ⦄ := by
  unfold mid.p521.JacobianPoint.public_sum_loop
  apply loop.spec_decr_nat (fun x => terms.val.length - x.1.i)
    (fun x => x.1.slice = terms ∧ x.1.i ≤ terms.val.length ∧ x.2.val.length = x.1.i ∧ FormsOf terms.val x.2.val)
  · rintro ⟨⟨s, k⟩, fs⟩ ⟨hs, hk, hfl, hinv⟩
    simp only at hs hk hfl hinv ⊢
    subst hs
    unfold mid.p521.JacobianPoint.public_sum_loop.body
    step with slice_next_spec as ⟨o, it1, hsl, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hi1⟩ := ho
      simp only
      have hk' : k < s.val.length := hlt
      rcases hpk : s.val[k] with ⟨pt, sc⟩
      have hscl : sc.val.length = 9 := sc.property
      have hsc : wordsNat sc.val < 2 ^ 521 := by
        have := hs k hk'
        rwa [getElem!_pos s.val k hk', hpk] at this
      simp only [lift, bind_ok, Array.to_slice_mut]
      step with naf_bounded_spec 2#u32 (by simp) sc.to_slice 521 (by rwa [Array.val_to_slice]) (by norm_num)
        (by simp [Slice.length, hscl]) (Array.repeat 522#usize 0#i8).to_slice
        (by show (Array.to_slice _).val.length = _; rw [Array.val_to_slice]; exact (Array.repeat 522#usize 0#i8).property)
        as ⟨r, hrl, hrv, hrd⟩
      have hlen : fs.val.length < Usize.max := by
        have : s.val.length ≤ Usize.max := s.property
        omega
      step as ⟨fs1, hfs1⟩
      have hdv : (Array.from_slice (Array.repeat 522#usize 0#i8) r).val = r.val :=
        Array.from_slice_val _ _ (by simp [Slice.length] at hrl; simpa using hrl)
      refine ⟨by rw [hsl], by omega, by rw [hfs1, hi1]; simp [hfl], ⟨by rw [hfs1]; simp; omega, ?_⟩, by omega⟩
      intro m hm
      rw [hfs1] at hm ⊢
      simp only [List.length_append, List.length_singleton] at hm
      rcases Nat.lt_or_ge m fs.val.length with hm' | hm'
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left hm', ← getElem!_pos]
        exact hinv.2 m hm'
      · obtain rfl : m = fs.val.length := by omega
        rw [getElem!_pos _ _ (by simp), List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero, hfl]
        rw [getElem!_pos s.val k hk', hpk]
        refine ⟨rfl, by rw [hdv, hrv, Array.val_to_slice], fun j hj => ?_⟩
        rw [hdv]
        simpa using hrd j (by omega)
    · obtain ⟨rfl, -⟩ := ho
      simp only [WP.spec_ok]
      exact ⟨by omega, hinv⟩
  · exact ⟨rfl, hn, hf, hinv⟩

theorem prefixes_inputs (Xs : List C) (terms : List (mid.p521.AffinePoint × Std.Array U64 9#usize))
    (forms : List Form) (hl : Xs.length = terms.length) (hfl : forms.length = terms.length)
    (hf : FormsOf terms forms) : prefixes (pairs Xs forms) 0 = inputs Xs terms := by
  simp only [prefixes, inputs, pairs, List.drop_zero]
  congr 1
  apply List.ext_getElem (by simp [hl, hfl])
  intro m h1 h2
  simp only [List.length_map, List.length_zipWith] at h1
  simp only [List.getElem_map, List.getElem_zipWith]
  have := (hf.2 m (by omega)).2.1
  rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)] at this
  rw [this]

/-- `public_sum` returns each point times its scalar, summed, for affine
points of the curve. -/
theorem public_sum_spec (_hr : Runs) (terms : Slice (mid.p521.AffinePoint × Std.Array U64 9#usize))
    (Xs : List C) (hl : Xs.length = terms.val.length)
    (hX : ∀ n < terms.val.length, p521Affine (nist.fromM Xs[n]!) (terms.val[n]!).1.xy.val)
    (hs : ∀ n < terms.val.length, wordsNat (terms.val[n]!).2.val < 2 ^ 521) :
    mid.p521.JacobianPoint.public_sum terms ⦃ r => jrep (nist.fromM (inputs Xs terms.val)) r ⦄ := by
  unfold mid.p521.JacobianPoint.public_sum
  rw [show SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter terms = ok ⟨terms, 0⟩ from rfl,
    bind_ok]
  step with sum_loop_spec terms 0 (by omega) hs (alloc.vec.Vec.new _) (by simp) ⟨by simp, by simp⟩ as
    ⟨forms, hfl, hf⟩
  have hd : (alloc.vec.Vec.deref forms).val = forms.val := by simp [alloc.vec.Vec.deref]
  have hok : ∀ n < (alloc.vec.Vec.deref forms).val.length, FormOk Xs[n]! (alloc.vec.Vec.deref forms).val[n]! := by
    intro n hn
    rw [hd] at hn ⊢
    obtain ⟨hpt, -, hdg⟩ := hf.2 n hn
    exact ⟨by rw [hpt]; exact hX n (by omega), hdg⟩
  apply WP.spec_mono (straus_spec _hr (alloc.vec.Vec.deref forms) Xs (by rw [hd]; omega) hok)
  intro r hr
  rw [hd, prefixes_inputs Xs terms.val forms.val hl hfl hf] at hr
  exact hr

/-- Affine coordinates recover the same point when the Jacobian point is finite. -/
theorem as_affine_spec (hr : Runs) (pt : mid.p521.JacobianPoint) (P : nist.Point)
    (hp : jrep P pt) (hne : P ≠ none) :
    mid.p521.JacobianPoint.as_affine pt ⦃ a => p521Affine P a.xy.val ⦄ := by
  let x : ZMod p521 := wordsNat (pt.xyz.val.take 9)
  let y : ZMod p521 := wordsNat ((pt.xyz.val.drop 9).take 9)
  let z : ZMod p521 := wordsNat ((pt.xyz.val.drop 18).take 9)
  obtain ⟨hx, hy, hz, hP⟩ := hp
  have vx : x.val = wordsNat (pt.xyz.val.take 9) := by
    simp [x, ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  have vy : y.val = wordsNat ((pt.xyz.val.drop 9).take 9) := by
    simp [y, ZMod.val_natCast, Nat.mod_eq_of_lt hy]
  have vz : z.val = wordsNat ((pt.xyz.val.drop 18).take 9) := by
    simp [z, ZMod.val_natCast, Nat.mod_eq_of_lt hz]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at vz
    rw [← vz, ofJacobian_zero] at hP
    exact hne hP.symm
  have bytes : pt.xyz.val = (Swu.repr x).val ++ (Swu.repr y).val ++ (Swu.repr z).val := by
    have len : pt.xyz.val.length = 27 := pt.xyz.property
    have repr_bytes (a : ZMod p521) (w : List U64) (hw : w.length = 9)
        (hv : a.val = wordsNat w) : (Swu.repr a).val = w :=
      rsa.wordsNat_inj _ _ (by simp [hw]) ((Swu.value a).trans hv)
    have parts : (pt.xyz.val.take 9) ++ (pt.xyz.val.drop 9).take 9 ++
        (pt.xyz.val.drop 18).take 9 = pt.xyz.val := by
      rw [List.take_of_length_le (show (pt.xyz.val.drop 18).length ≤ 9 by simp [len])]
      rw [List.append_assoc, ← show (pt.xyz.val.drop 9).drop 9 = pt.xyz.val.drop 18 by
        rw [List.drop_drop], List.take_append_drop, List.take_append_drop]
    rw [repr_bytes x _ (by simp [len]) vx, repr_bytes y _ (by simp [len]) vy,
      repr_bytes z _ (by simp [len]) vz]
    exact parts.symm
  apply WP.spec_mono (Swu.affine hr x y z hz0 pt bytes)
  intro out hout
  have hl : (Swu.repr (x / z ^ 2)).val.length = 9 := (Swu.repr _).property
  have hr : (Swu.repr (y / z ^ 3)).val.length = 9 := (Swu.repr _).property
  unfold p521Affine
  rw [hout, List.take_left' hl, List.drop_left' hl, List.take_of_length_le hr.le, Swu.value, Swu.value]
  refine ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
  have hzv : z.val ≠ 0 := by
    intro h
    exact hz0 (by simpa [h] using (ZMod.natCast_zmod_val z).symm)
  rw [← vx, ← vy, ← vz, ofJacobian_ne _ _ _ hzv] at hP
  simpa only [ZMod.natCast_zmod_val, div_eq_mul_inv] using hP

/-- A pass returns the affine sum, or `none` exactly when it is infinity. -/
theorem public_sum_pass_spec (hr : Runs) (terms : Slice (mid.p521.AffinePoint × Std.Array U64 9#usize))
    (Xs : List C) (hl : Xs.length = terms.val.length)
    (hX : ∀ n < terms.val.length, p521Affine (nist.fromM Xs[n]!) (terms.val[n]!).1.xy.val)
    (hs : ∀ n < terms.val.length, wordsNat (terms.val[n]!).2.val < 2 ^ 521) :
    mid.p521.JacobianPoint.public_sum_pass terms ⦃ r =>
      match r with
      | none => inputs Xs terms.val = 0
      | some a => p521Affine (nist.fromM (inputs Xs terms.val)) a.xy.val ⦄ := by
  unfold mid.p521.JacobianPoint.public_sum_pass
  step with public_sum_spec hr terms Xs hl hX hs as ⟨j, hj⟩
  step with is_infinity_spec j _ hj as ⟨isInf, hInf⟩
  split
  · rename_i ht
    simp only [WP.spec_ok]
    exact nist.eq_zero_of_fromM (hInf.mp ht)
  · rename_i hf
    step with as_affine_spec hr j _ hj (fun hn => hf (hInf.mpr hn)) as ⟨a, ha⟩
    exact ha


/-! ## Passes

`public_mul_sum` sums its terms in `sum_passes`'s passes, each carrying the
last one's affine sum as a term of scalar one, or nothing at infinity. -/

/-- A term's affine point holds `X`, and its scalar is below `2^521`. -/
def Holds (X : C) (t : mid.p521.AffinePoint × Std.Array U64 9#usize) : Prop :=
  p521Affine (nist.fromM X) t.1.xy.val ∧ wordsNat t.2.val < 2 ^ 521

/-- A term's scalar times `X`. -/
noncomputable def times (X : C) (t : mid.p521.AffinePoint × Std.Array U64 9#usize) : C :=
  (wordsNat t.2.val : Int) • X

/-- A term stands for its scalar times the point its affine point holds. -/
def TermRep (t : mid.p521.AffinePoint × Std.Array U64 9#usize) (g : C) : Prop :=
  ∃ X : C, Holds X t ∧ g = times X t

/-- A pass's sum stands for its affine point, or zero at infinity. -/
def SumRep (r : Option mid.p521.AffinePoint) (g : C) : Prop :=
  match r with
  | none => g = 0
  | some a => p521Affine (nist.fromM g) a.xy.val

/-- The scalar one, as `carry` writes it: a one word, then zeros. -/
theorem wordsNat_one (n : Usize) (hn : 0 < n.val) :
    wordsNat ((Array.repeat n 0#u64).set 0#usize 1#u64).val = 1 := by
  rw [Array.set_val_eq, Array.repeat_val]
  obtain ⟨k, hk⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1, by omega⟩
  rw [hk]
  simp [wordsNat, Nat.ofDigits, List.replicate_succ]

-- `2 ^ 521` bounds the scalar one.
set_option exponentiation.threshold 1024 in
theorem carry_spec (r : Option mid.p521.AffinePoint) (g : C) (hr : SumRep r g) :
    mid.p521.JacobianPoint.Insts.RindMidSumPassPointScalarPairAffinePointArrayU649OptionPoint.carry r
      ⦃ c => ∃ gs, List.Forall₂ TermRep c.toList gs ∧ gs.sum = g ⦄ := by
  unfold mid.p521.JacobianPoint.Insts.RindMidSumPassPointScalarPairAffinePointArrayU649OptionPoint.carry
  cases r with
  | none =>
    simp [core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    exact hr.symm
  | some a =>
    simp [core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    step as ⟨one, hone⟩
    simp only [Option.toList_some]
    have h1 : wordsNat one.val = 1 := by rw [hone]; exact wordsNat_one _ (by simp)
    have h2 : wordsNat one.val < 2 ^ 521 := h1 ▸ Nat.one_lt_two_pow (by omega)
    refine ⟨[g], List.Forall₂.cons ⟨g, ⟨hr, h2⟩, ?_⟩ List.Forall₂.nil, by simp⟩
    unfold times
    simp [h1]

theorem pass_spec (hr : Runs) (ts : Slice (mid.p521.AffinePoint × Std.Array U64 9#usize))
    (gs : List C) (h : List.Forall₂ TermRep ts.val gs) :
    mid.p521.JacobianPoint.Insts.RindMidSumPassPointScalarPairAffinePointArrayU649OptionPoint.pass ts
      ⦃ r => SumRep r gs.sum ⦄ := by
  obtain ⟨Xs, hl, hX, rfl⟩ := rind.publicSum.zipWith_of_forall₂ Holds times ts.val gs h
  unfold mid.p521.JacobianPoint.Insts.RindMidSumPassPointScalarPairAffinePointArrayU649OptionPoint.pass
  step with public_sum_pass_spec hr ts Xs hl (fun n hn => (hX n hn).1) (fun n hn => (hX n hn).2) as ⟨o, ho⟩
  cases o with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, SumRep]
    exact ho
  | some a =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, SumRep]
    exact ho

/-- `few`, whose body is `pass`'s. -/
theorem few_spec (hr : Runs) (ts : Slice (mid.p521.AffinePoint × Std.Array U64 9#usize))
    (gs : List C) (h : List.Forall₂ TermRep ts.val gs) :
    mid.p521.JacobianPoint.Insts.RindMidSumPassPointScalarPairAffinePointArrayU649OptionPoint.few ts
      ⦃ r => SumRep r gs.sum ⦄ := by
  have := pass_spec hr ts gs h
  unfold mid.p521.JacobianPoint.Insts.RindMidSumPassPointScalarPairAffinePointArrayU649OptionPoint.pass at this
  unfold mid.p521.JacobianPoint.Insts.RindMidSumPassPointScalarPairAffinePointArrayU649OptionPoint.few
  exact this

/-- `Point::public_mul_sum` over the points and scalars its iterator yields:
each point times its scalar, summed, as an affine point or `None` at
infinity, whatever the batch, through `sum_passes`'s passes. -/
theorem public_mul_sum_spec (hr : Runs) {T1 I : Type}
    (inst : core.iter.traits.collect.IntoIterator T1 (mid.p521.AffinePoint × Std.Array U64 9#usize) I)
    (terms : T1) (it : I) (hit : inst.into_iter terms = ok it)
    (xs : List (mid.p521.AffinePoint × Std.Array U64 9#usize))
    (hy : rind.publicSum.Yields inst.iteratorInst.next it xs) (Xs : List C) (hl : Xs.length = xs.length)
    (hX : ∀ n < xs.length, p521Affine (nist.fromM Xs[n]!) (xs[n]!).1.xy.val)
    (hs : ∀ n < xs.length, wordsNat (xs[n]!).2.val < 2 ^ 521) :
    mid.p521.Point.public_mul_sum inst terms ⦃ r => SumRep r (inputs Xs xs) ⦄ := by
  unfold mid.p521.Point.public_mul_sum
  rw [hit, bind_ok]
  unfold mid.sum_passes
  exact rind.publicSum.Ops.sumPasses_spec _ TermRep TermRep SumRep
    (fun p s g h => by simpa [mid.p521.JacobianPoint.Insts.RindMidSumPassPointScalarPairAffinePointArrayU649OptionPoint.term] using h)
    carry_spec (fun ts gs _ h => few_spec hr ts gs h) (fun ts gs _ h => pass_spec hr ts gs h) it xs _ hy
    (rind.publicSum.forall₂_of_zipWith Holds times Xs xs hl (fun n hn => ⟨hX n hn, hs n hn⟩))

end rind.x86_64.P521
