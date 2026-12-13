module
public import Rind.X86_64.P521Keygen
public import Rind.X86_64.NistScalars
public import Rind.X86_64.P256Ecdsa
public import Rind.P521Multiples
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec
open rind.x86_64.Naf (nafVal nafDigit nafVal_drop naf_spec naf_bounded_spec)

/-!
# P-521 ECDSA, proven from rind's signature API to s2n-bignum's contracts

The proof follows `Rind.X86_64.P384Ecdsa`'s, over P-521's field and point
lemmas in `Rind.X86_64.P521Msm` and `Rind.X86_64.P521Keygen`, whose field is
direct rather than Montgomery's, and over Mathlib's group of the curve's
points rather than `P384Laws`. The twin multiplication of verification looks
the generator's multiples up in the first comb table, which
`Rind.X86_64.P521Table` checks holds G to 16G; key generation and each
signature's k·G run the comb `Rind.X86_64.P521Keygen` proves. `admin/prove`
writes the aarch64 proof from this file by renaming the target.
-/

set_option exponentiation.threshold 600

namespace rind.x86_64
namespace P521

/-! ## Scalars mod n, `mid::p521::Scalar` -/

/-- HOL Light's `inverse_mod n_521 (2 EXP 576)`. -/
def n521RInv : Nat :=
  3456741608341858044226647312734204742178973885991393882627514146021406702243005561891980523351771275216371199276427210526853736535481236138591504083100465013

theorem n521RInv_spec : 2 ^ 576 * n521RInv % n521 = 1 % n521 := by
  simp only [n521RInv, n521]; decide

theorem n521_lt : n521 < 2 ^ 576 := by unfold n521; decide

theorem n521_odd : n521 % 2 = 1 := by unfold n521; decide

theorem CURVE_ORDER_val' : wordsNat mid.p521.CURVE_ORDER.val = n521 := by
  simp only [mid.p521.CURVE_ORDER, Array.make, wordsNat, n521]; decide

/-- `CURVE_ORDER_MM`, 2¹¹⁵² mod n, the Montgomery form of 2⁵⁷⁶. -/
def n521MM : Nat :=
  820262179356669389252247220032729317216859361276338524165319363428293530193717412450739390761601145906431905839170676488717241522438266371783910619599985924

theorem n521MM_spec : n521MM < n521 ∧ n521RInv * n521MM % n521 = 2 ^ 576 % n521 := by
  unfold n521MM n521RInv n521; decide

theorem CURVE_ORDER_MM_val : wordsNat mid.p521.CURVE_ORDER_MM.val = n521MM := by
  simp only [mid.p521.CURVE_ORDER_MM, Array.make, wordsNat, n521MM]; decide

theorem repeat_length9 : (Array.repeat 9#usize core.default.DefaultU64.default).val.length = 9 := by
  simp [Array.repeat]

/-- A result written through a scalar's slice is the scalar with its limbs. -/
theorem from_slice9 (s s4 : Slice U64) (hs : s.val = (Array.repeat 9#usize core.default.DefaultU64.default).val)
    (h : s4.length = s.length) :
    ((Array.repeat 9#usize core.default.DefaultU64.default).from_slice s4).val = s4.val := by
  apply Array.from_slice_val
  rw [show s4.val.length = s4.length from rfl, h, Slice.length, hs, repeat_length9]; rfl

theorem slice_length9 (s : Slice U64) (hs : s.val = (Array.repeat 9#usize core.default.DefaultU64.default).val) :
    s.length = 9 := by
  rw [Slice.length, hs, repeat_length9]

theorem mul_lt_mont (a b : Nat) (ha : a < n521) (hb : b < n521) : a * b ≤ 2 ^ 576 * n521 :=
  le_of_lt (lt_of_lt_of_le (Nat.mul_lt_mul'' ha hb) (Nat.mul_le_mul_right _ (le_of_lt n521_lt)))

@[step]
theorem scalar_mont_mul_spec (a b : mid.p521.Scalar) (ha : scNat a < n521) (hb : scNat b < n521) :
    mid.p521.Scalar.mont_mul a b ⦃ r => scNat r = n521RInv * scNat a * scNat b % n521 ⦄ := by
  unfold mid.p521.Scalar.mont_mul mid.p521.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*
  rw [to_slice_mut_back_post, scNat, from_slice9 s s4 s_post s4_post]
  rw [slice_length9 s s_post, s1_post, s2_post, s3_post] at s4_post1
  simp only [Array.val_to_slice, CURVE_ORDER_val'] at s4_post1
  exact s4_post1 n521_odd (mul_lt_mont _ _ ha hb) n521RInv n521RInv_spec

@[step]
theorem scalar_as_mont_spec (a : mid.p521.Scalar) (ha : scNat a < n521) :
    mid.p521.Scalar.as_mont a ⦃ r => scNat r = 2 ^ 576 * scNat a % n521 ⦄ := by
  unfold mid.p521.Scalar.as_mont mid.p521.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*
  rw [to_slice_mut_back_post, scNat, from_slice9 s s4 s_post s4_post]
  rw [slice_length9 s s_post, s1_post, s2_post, s3_post] at s4_post1
  simp only [Array.val_to_slice, CURVE_ORDER_val', CURVE_ORDER_MM_val] at s4_post1
  rw [s4_post1 n521_odd (mul_lt_mont _ _ ha n521MM_spec.1) n521RInv n521RInv_spec,
    show n521RInv * wordsNat a.val * n521MM = wordsNat a.val * (n521RInv * n521MM) by ring,
    Nat.mul_mod, n521MM_spec.2, ← Nat.mul_mod, Nat.mul_comm (wordsNat a.val)]

@[step]
theorem scalar_demont_spec (a : mid.p521.Scalar) :
    mid.p521.Scalar.demont a ⦃ r => scNat r = n521RInv * scNat a % n521 ⦄ := by
  unfold mid.p521.Scalar.demont mid.p521.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*
  rw [to_slice_mut_back_post, scNat, from_slice9 s s3 s_post s3_post]
  rw [slice_length9 s s_post, s1_post, s2_post] at s3_post1
  simp only [Array.val_to_slice, CURVE_ORDER_val'] at s3_post1
  exact s3_post1 n521_odd n521RInv n521RInv_spec

@[step]
theorem scalar_add_spec (a b : mid.p521.Scalar) (ha : scNat a < n521) (hb : scNat b < n521) :
    mid.p521.Scalar.add a b ⦃ r => scNat r = (scNat a + scNat b) % n521 ⦄ := by
  unfold mid.p521.Scalar.add mid.p521.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*
  · simpa [s1_post, s3_post, CURVE_ORDER_val'] using ha
  · simpa [s2_post, s3_post, CURVE_ORDER_val'] using hb
  · rw [to_slice_mut_back_post, scNat, from_slice9 s s4 s_post s4_post]
    simpa [s1_post, s2_post, s3_post, CURVE_ORDER_val'] using s4_post1

@[step]
theorem scalar_inv_spec (a : mid.p521.Scalar) (ha0 : 0 < scNat a) (ha : scNat a < n521) :
    mid.p521.Scalar.inv a ⦃ r => scNat r < n521 ∧ scNat a * scNat r % n521 = 1 ⦄ := by
  unfold mid.p521.Scalar.inv mid.p521.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*
  rw [to_slice_mut_back_post, scNat, from_slice9 s s4 s_post s4_post]
  rw [s1_post, s2_post] at s4_post1
  simp only [Array.val_to_slice, CURVE_ORDER_val'] at s4_post1
  exact s4_post1 ((n521_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha0 ha)).symm)
    n521_odd (by unfold n521; decide)

theorem n521_pos : 0 < n521 := n521_prime.pos

/-- A number below n is the value of its residue. -/
theorem val_of_eq (x : Nat) (z : ZMod n521) (hx : x < n521) (h : (x : ZMod n521) = z) : x = z.val := by
  rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hx]

theorem RInv_mul : ((2 ^ 576 : Nat) : ZMod n521) * (n521RInv : ZMod n521) = 1 := by
  have := congrArg (fun x : Nat => (x : ZMod n521)) n521RInv_spec
  simpa [Nat.cast_mul] using this


/-! ## Signing, `StaticPrivateKey::raw_ecdsa_sign` -/

/-- `raw_ecdsa_sign`: (e + rd)/k mod n. -/
theorem raw_ecdsa_sign_spec (d k : mid.p521.StaticPrivateKey) (e r : mid.p521.Scalar)
    (hd : scNat d.scalar < n521) (hk0 : 0 < scNat k.scalar) (hk : scNat k.scalar < n521)
    (he : scNat e < n521) (hr : scNat r < n521) :
    mid.p521.StaticPrivateKey.raw_ecdsa_sign d k e r ⦃ s =>
      scNat s = (((scNat e + scNat r * scNat d.scalar : Nat) : ZMod n521) *
        (scNat k.scalar : ZMod n521)⁻¹).val ⦄ := by
  unfold mid.p521.StaticPrivateKey.raw_ecdsa_sign low.ct.into_public
  have hlt : ∀ x, x % n521 < n521 := fun x => Nat.mod_lt _ n521_pos
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with scalar_mont_mul_spec a b (by rw [ha]; exact hlt _) (by rw [hb]; exact hlt _) as ⟨c, hc⟩
  step as ⟨c1, hc1⟩
  step with scalar_add_spec c1 e (by rw [hc1]; exact hlt _) he as ⟨c2, hc2⟩
  step with scalar_as_mont_spec c2 (by rw [hc2]; exact hlt _) as ⟨l, hl⟩
  step with scalar_inv_spec k.scalar hk0 hk as ⟨ki, hki, hkk⟩
  step with scalar_mont_mul_spec ki l hki (by rw [hl]; exact hlt _) as ⟨s6, hs6⟩
  apply val_of_eq _ _ (by rw [hs6]; exact hlt _)
  have hkk' : (scNat k.scalar : ZMod n521) * (scNat ki : ZMod n521) = 1 := by
    have := congrArg (fun x : Nat => (x : ZMod n521)) hkk
    simpa [Nat.cast_mul] using this
  have hkinv : (scNat ki : ZMod n521) = (scNat k.scalar : ZMod n521)⁻¹ := by
    exact (inv_eq_of_mul_eq_one_right hkk').symm
  simp only [scNat] at *
  rw [hs6, hl, hc2, hc1, hc, ha, hb]
  push_cast [ZMod.natCast_mod]
  rw [hkinv]
  have hR := RInv_mul
  push_cast at hR
  set t : ZMod n521 := (2 ^ 576 : ZMod n521) * (n521RInv : ZMod n521)
  linear_combination (scNat k.scalar : ZMod n521)⁻¹ *
    ((t ^ 2 + t + 1) * (scNat d.scalar : ZMod n521) * (scNat r : ZMod n521) + (scNat e : ZMod n521)) * hR

/-! ## Non-adjacent form, `low::generic::naf::public_naf`, which `Rind.X86_64.Naf` proves -/

@[step]
theorem scalar_naf_spec (W : U32) (hW : W.val = 5 ∨ W.val = 6) (s : mid.p521.Scalar) (hs : scNat s < 2 ^ 521) :
    mid.p521.Scalar.public_naf W s ⦃ ds =>
      nafVal ds.val = scNat s ∧ ∀ j < 522, nafDigit (2 ^ (W.val - 1)) (ds.val[j]!).val ⦄ := by
  unfold mid.p521.Scalar.public_naf
  step as ⟨sl, hsl⟩
  step as ⟨s1, back, hs1, hback⟩
  step with naf_bounded_spec W (Or.inr (hW.imp_right Or.inl)) sl 521 (by rw [hsl]; simpa using hs) (by norm_num)
      (by rw [hsl]; simp) s1
      (by rw [Slice.length, hs1]; exact (Array.repeat 522#usize 0#i8).property) as
    ⟨s2, hl2, hv2, hd2⟩
  have hv : (back s2).val = s2.val := by
    rw [hback]; exact Array.from_slice_val _ _ (by simpa [Slice.length] using hl2)
  rw [hv, hsl] at *
  exact ⟨by simpa [Array.val_to_slice] using hv2, hd2⟩

/-! ## Twin multiplication, `JacobianPoint::public_twin_multiply` -/

theorem public_lookup_spec (table : Std.Array U64 288#usize) (idx : U8) (h1 : 1 ≤ idx.val) (h16 : idx.val ≤ 16) :
    mid.p521.AffinePoint.public_lookup_comb table idx ⦃ pt =>
      pt.xy.val = (table.val.drop (18 * (idx.val - 1))).take 18 ⦄ := by
  unfold mid.p521.AffinePoint.public_lookup_comb mid.p521.AffinePoint.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*
  have hi1v : i1.val = idx.val - 1 := by
    rw [i1_post, UScalar.cast_val_eq, i_post]; apply Nat.mod_eq_of_lt; scalar_tac
  have hs1l : s1.val.length = 18 := by
    have := s1_post1; simp only [Slice.length] at this; omega
  rw [to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ (by simp [hs1l]), s1_post,
    Array.val_to_slice, i2_post, offs_post, hi1v]
  simp only [List.slice, Nat.add_sub_cancel_left]
  rw [Nat.mul_comm]

set_option quotPrecheck false in
local notation "C" => p521Curve.Point

/-- `odd` holds Y's odd multiples from `base`: entry i is Y times 2i + base. -/
def OddMultiples (Y : C) (base : Nat) (odd : Std.Array mid.p521.AffinePoint 8#usize) : Prop :=
  ∀ i < 8, p521Affine (nist.fromM ((2 * i + base : Nat) • Y)) (odd.val[i]!).xy.val

/-- The point a nonzero digit names, as the twin multiplication looks it up. -/
theorem digit_point (_hr : Runs) (Y : C) (d : I8) (pt : mid.p521.AffinePoint)
    (hpt : p521Affine (nist.fromM (d.val.natAbs • Y)) pt.xy.val) :
    (if d < 0#i8 then mid.p521.AffinePoint.negate_y pt else ok pt) ⦃ r =>
      p521Affine (nist.fromM (d.val • Y)) r.xy.val ⦄ := by
  split
  · rename_i hneg
    have hneg' : d.val < 0 := by simpa using (IScalar.lt_equiv _ _).mp hneg
    apply WP.spec_mono (negate_y_spec _hr pt _ hpt)
    intro r hr
    rw [nist.neg_fromM] at hr
    rwa [← natCast_zsmul, ← neg_zsmul, show -(d.val.natAbs : Int) = d.val by omega] at hr
  · rename_i hpos
    have hpos' : ¬ d.val < 0 := fun h => hpos ((IScalar.lt_equiv _ _).mpr (by simpa using h))
    simp only [WP.spec_ok]
    rwa [← natCast_zsmul, show (d.val.natAbs : Int) = d.val by omega] at hpt

/-- `row` holds X to 16X, as the first comb table does for G. -/
def GRow (X : C) (row : Std.Array U64 288#usize) : Prop :=
  ∀ d, 1 ≤ d → d ≤ 16 → p521Affine (nist.fromM (d • X)) (row.val.drop (18 * (d - 1)))

/-- The first comb table holds G to 16G. -/
theorem first_row (X : C) (hX : nist.fromM X = p521G) :
    GRow X (mid.p521.precomp.CURVE_GENERATOR_PRECOMP_COMB.val[0]!) := by
  intro d hd1 hd
  have := tabulated 0 (by norm_num) d hd1 hd
  rw [← hX, p521Pow, nist.pow_fromM] at this
  simpa using this

/-! ## The x-coordinate check, `JacobianPoint::public_x_is` -/

theorem x_is_loop_spec (a : Std.Array U64 9#usize) (iter : core.ops.range.Range Usize)
    (rpn : Std.Array U64 9#usize) (carry : Bool) (hs : iter.start.val ≤ 9) (he : iter.end.val = 9)
    (hinv : wordsNat (rpn.val.take iter.start.val) + 2 ^ (64 * iter.start.val) * carry.toNat =
      wordsNat (a.val.take iter.start.val) + wordsNat (mid.p521.CURVE_ORDER.val.take iter.start.val))
    (ha : wordsNat a.val < n521) :
    mid.p521.JacobianPoint.public_x_is_loop iter a rpn carry ⦃ r =>
      wordsNat r.val = wordsNat a.val + n521 ⦄ := by
  unfold mid.p521.JacobianPoint.public_x_is_loop
  have hal : a.val.length = 9 := a.property
  have hnl : mid.p521.CURVE_ORDER.val.length = 9 := mid.p521.CURVE_ORDER.property
  apply loop.spec_decr_nat (fun x => 9 - x.1.start.val)
    (fun x => x.1.start.val ≤ 9 ∧ x.1.end.val = 9 ∧
      wordsNat (x.2.1.val.take x.1.start.val) + 2 ^ (64 * x.1.start.val) * x.2.2.toNat =
        wordsNat (a.val.take x.1.start.val) + wordsNat (mid.p521.CURVE_ORDER.val.take x.1.start.val))
  · rintro ⟨it, r, c⟩ ⟨hs, he, hinv⟩
    simp only at hs he hinv ⊢
    unfold mid.p521.JacobianPoint.public_x_is_loop.body
    have hrl : r.val.length = 9 := r.property
    step as ⟨o, iter1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have h1 := core.num.U64.overflowing_add_eq i1 i2
      rcases hsc : core.num.U64.overflowing_add i1 i2 with ⟨s', c1⟩
      rw [hsc] at h1
      simp only [lift, bind_ok]
      have h2 := core.num.U64.overflowing_add_eq s' (core.convert.num.FromU64Bool.from c)
      rcases hsc2 : core.num.U64.overflowing_add s' (core.convert.num.FromU64Bool.from c) with ⟨s1, c2⟩
      rw [hsc2] at h2
      simp only at h1 h2
      change (do
        let a1 ← r.update it.start (core.num.U64.overflowing_add s' (core.convert.num.FromU64Bool.from c)).1
        ok (ControlFlow.cont (iter1, a1,
          c1 || (core.num.U64.overflowing_add s' (core.convert.num.FromU64Bool.from c)).2))) ⦃ _ ⦄
      rw [hsc2]
      dsimp only
      have hc : (core.convert.num.FromU64Bool.from c).val = c.toNat := by
        cases c <;> rfl
      simp only [hc] at h1 h2 ⊢
      have hsize : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
      have hmax : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [U64.max_def, U64.numBits]
      have hsum : s1.val + 2 ^ 64 * (c1 || c2).toNat = i1.val + i2.val + c.toNat := by
        have hb1 := i1.hBounds; have hb2 := i2.hBounds; have hbs := s'.hBounds
        simp only [UScalarTy.numBits] at hb1 hb2 hbs
        rw [hsize, hmax] at h1 h2
        have hcv : c.toNat ≤ 1 := by cases c <;> decide
        generalize (2 : Nat) ^ 64 = M at *
        split_ifs at h1 with g1 <;> split_ifs at h2 with g2 <;> obtain ⟨e1, rfl⟩ := h1 <;>
          obtain ⟨e2, rfl⟩ := h2 <;> simp only [Bool.or_true, Bool.or_false, Bool.toNat_true,
            Bool.toNat_false] <;> omega
      step as ⟨a1, ha1⟩
      refine ⟨by omega, by rw [he1]; exact he, ?_, by omega⟩
      have hi9 : it.start.val < 9 := by omega
      have hal1 : (a1.val).length = 9 := a1.property
      have hset : a1.val = r.val.set it.start.val s1 := by rw [ha1, Std.Array.set_val_eq]
      rw [hst, P256.wordsNat_take_succ _ _ (by omega), P256.wordsNat_take_succ _ _ (by omega),
        P256.wordsNat_take_succ _ _ (by omega)]
      have htk : a1.val.take it.start.val = r.val.take it.start.val := by
        rw [hset, List.take_set_of_le (by omega)]
      have hgi : (a1.val[it.start.val]!) = s1 := by
        rw [hset]; simp [hrl, hi9]
      rw [htk, hgi, ← getElem_eq_getElem! _ _ (by omega), ← getElem_eq_getElem! _ _ (by omega), ← hi1, ← hi2,
        show 64 * (it.start.val + 1) = 64 * it.start.val + 64 by ring, pow_add]
      have e : 2 ^ (64 * it.start.val) * s1.val + 2 ^ (64 * it.start.val) * 2 ^ 64 * (c1 || c2).toNat =
          2 ^ (64 * it.start.val) * (i1.val + i2.val + c.toNat) := by rw [← hsum]; ring
      linear_combination e + hinv
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have h9 : it.start.val = 9 := by omega
      rw [h9, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
        List.take_of_length_le (by omega), CURVE_ORDER_val'] at hinv
      have hn : wordsNat a.val + n521 < 2 ^ 576 := by
        have : n521 + n521 < 2 ^ 576 := by unfold n521; decide
        omega
      cases c
      · simpa using hinv
      · simp only [Bool.toNat_true, Nat.mul_one] at hinv; omega
  · exact ⟨hs, he, hinv⟩

theorem x_is_closure_spec (_hr : Runs) (pt : mid.p521.JacobianPoint) (z2 : mid.p521.FieldElement) (x : Nat)
    (_hX : wordsNat (pt.xyz.val.take 9) < p521) (hz2 : feNat z2 < p521)
    (heq : ∀ v : Nat, v < p521 → (v * feNat z2 % p521 = wordsNat (pt.xyz.val.take 9) ↔ v = x))
    (v : Std.Array U64 9#usize) (hv : wordsNat v.val < p521) :
    mid.p521.JacobianPoint.public_x_is.closure.Insts.CoreOpsFunctionFnTupleArrayU649Bool.call (z2, pt) v
      ⦃ b => b ↔ wordsNat v.val = x ⦄ := by
  unfold mid.p521.JacobianPoint.public_x_is.closure.Insts.CoreOpsFunctionFnTupleArrayU649Bool.call
  step with mul_spec _hr v z2 hv hz2 as ⟨fe2, hfe2⟩
  step as ⟨fe3, hfe3X⟩
  step as ⟨b, hb⟩
  rw [hb, hfe3X, hfe2]
  exact heq _ hv

theorem p521_lt_two_n : p521 < 2 * n521 := by unfold p521 n521; decide
theorem n521_lt_p521 : n521 < p521 := by unfold p521 n521; decide

theorem x_is_spec (_hr : Runs) (pt : mid.p521.JacobianPoint) (x y : Nat) (h : jrep (some (x, y)) pt)
    (r : mid.p521.Scalar) (hr : scNat r < n521) :
    mid.p521.JacobianPoint.public_x_is pt r ⦃ b => b ↔ x % n521 = scNat r ⦄ := by
  have h' := h
  obtain ⟨hX, hY, hZ, hP⟩ := h'
  generalize hXd : wordsNat (pt.xyz.val.take 9) = X at hX hP
  generalize hZd : wordsNat ((pt.xyz.val.drop 18).take 9) = Z at hZ hP
  have hZ0 : Z ≠ 0 := fun h0 => by rw [h0, ofJacobian_zero] at hP; cases hP
  have hz : (Z : ZMod p521) ≠ 0 := fun h => hZ0 ((cast_inj hZ p521_pos).mpr (by simpa using h))
  rw [ofJacobian_ne _ _ _ hZ0] at hP
  simp only [Option.some.injEq, Prod.mk.injEq] at hP
  obtain ⟨hxv, -⟩ := hP
  have hx : x < p521 := by rw [← hxv]; exact ZMod.val_lt _
  unfold mid.p521.JacobianPoint.public_x_is
  step as ⟨fz, hfz⟩
  rw [hZd] at hfz
  step with sqr_spec _hr fz (by rw [hfz]; exact hZ) as ⟨z2, hz2⟩
  have hz2p : feNat z2 < p521 := by rw [hz2]; exact Nat.mod_lt _ p521_pos
  have heq : ∀ v : Nat, v < p521 → (v * feNat z2 % p521 = wordsNat (pt.xyz.val.take 9) ↔ v = x) := by
    intro v hv
    rw [hXd, ← hxv]
    exact cmp_iff _ hv hX (by rw [hz2, hfz, ZMod.natCast_mod, Nat.cast_pow]) (pow_ne_zero 2 hz)
  have hrp : scNat r < p521 := lt_trans hr n521_lt_p521
  have hp2n := p521_lt_two_n
  have hmod : x % n521 = scNat r ↔ x = scNat r ∨ x = scNat r + n521 := by
    constructor
    · intro h
      by_cases hxn : x < n521
      · left; rw [← h, Nat.mod_eq_of_lt hxn]
      · right; rw [← h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (rfl | rfl)
      · exact Nat.mod_eq_of_lt hr
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  step with x_is_closure_spec _hr pt z2 x (by rw [hXd]; exact hX) hz2p heq r hrp as ⟨b, hb⟩
  rw [hmod]
  split
  · rename_i hbt
    simp only [WP.spec_ok, true_iff]
    exact Or.inl (hb.mp hbt).symm
  · rename_i hbf
    have hxr : x ≠ scNat r := fun h => hbf (hb.mpr h.symm)
    step with x_is_loop_spec r { start := 0#usize, «end» := 9#usize } (Array.repeat 9#usize 0#u64) false
      (by simp) (by simp) (by simp [wordsNat]) (by simpa [scNat] using hr) as ⟨rpn, hrpn⟩
    step with below_p_spec rpn as ⟨b1, hb1⟩
    rw [hrpn] at hb1
    split
    · rename_i hb1t
      have hlt := hb1.mp hb1t
      step with x_is_closure_spec _hr pt z2 x (by rw [hXd]; exact hX) hz2p heq rpn (by rw [hrpn]; exact hlt) as
        ⟨b2, hb2⟩
      rw [hrpn] at hb2
      rw [hb2]
      constructor
      · intro h; exact Or.inr h.symm
      · rintro (h | h)
        · exact absurd h hxr
        · exact h.symm
    · rename_i hb1f
      rw [WP.spec_ok]
      refine ⟨fun h => absurd h (by simp), ?_⟩
      rintro (h | h)
      · exact absurd h hxr
      · simp only [scNat] at h hrpn ⊢
        exact absurd (hb1.mpr (by omega)) hb1f

/-- The twin sum `a·X + b·Y`. -/
abbrev twin (X Y : C) (a b : Int) : nist.Point := nist.fromM (a • X + b • Y)

theorem twin_double_rep (_hr : Runs) (X Y : C) (a b : Int) (res : mid.p521.JacobianPoint)
    (hres : jrep (twin X Y a b) res) (bb : Bool) (hbb : bb = true ↔ twin X Y a b = none) :
    (if bb then ok res else mid.p521.JacobianPoint.double res) ⦃ r =>
      jrep (twin X Y (2 * a) (2 * b)) r ⦄ := by
  have e : (2 * a) • X + (2 * b) • Y = (a • X + b • Y) + (a • X + b • Y) := by
    rw [mul_zsmul, mul_zsmul, two_zsmul, two_zsmul]; abel
  split
  · rename_i hbt
    simp only [WP.spec_ok]
    have h0 := nist.eq_zero_of_fromM (hbb.mp hbt)
    rw [twin, e, h0, add_zero, ← h0]
    exact hres
  · step with double_spec _hr res _ hres as ⟨r1, hr1⟩
    rwa [nist.fromM_add, ← e] at hr1

theorem twin_loop_spec (_hr : Runs) (X Y : C) (_hX : nist.fromM X = p521G)
    (odd : Std.Array mid.p521.AffinePoint 8#usize) (hodd : OddMultiples Y 1 odd)
    (more : Option (Std.Array mid.p521.AffinePoint 8#usize))
    (hmore : ∀ m, more = some m → OddMultiples Y 17 m)
    (g p : Std.Array I8 522#usize) (hg : ∀ j < 522, nafDigit 16 (g.val[j]!).val)
    (hp : ∀ j < 522, nafDigit (if more = none then 16 else 32) (p.val[j]!).val)
    (gm : Std.Array U64 288#usize) (hgm : GRow X gm)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hs : iter.iter.start.val = 0)
    (he : iter.iter.end.val ≤ 522) (result : mid.p521.JacobianPoint)
    (hres : jrep (twin X Y (nafVal (g.val.drop iter.iter.end.val)) (nafVal (p.val.drop iter.iter.end.val)))
      result) :
    mid.p521.JacobianPoint.public_twin_multiply_naf_loop iter g p odd more gm result ⦃ r =>
      jrep (twin X Y (nafVal g.val) (nafVal p.val)) r ⦄ := by
  unfold mid.p521.JacobianPoint.public_twin_multiply_naf_loop
  apply loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start.val = 0 ∧ x.1.iter.end.val ≤ 522 ∧ x.2.1 = more ∧
      jrep (twin X Y (nafVal (g.val.drop x.1.iter.end.val)) (nafVal (p.val.drop x.1.iter.end.val))) x.2.2)
  · rintro ⟨it, m1, res⟩ ⟨hs, he, hm1, hres⟩
    simp only at hs he hm1 hres ⊢
    rw [hm1]
    unfold mid.p521.JacobianPoint.public_twin_multiply_naf_loop.body
    step as ⟨o, it1, hst, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he1⟩ := ho
      simp only
      set A := nafVal (g.val.drop it.iter.end.val)
      set B := nafVal (p.val.drop it.iter.end.val)
      have hi : it1.iter.end.val < 522 := by omega
      have hgl : g.val.length = 522 := g.property
      have hpl : p.val.length = 522 := p.property
      step as ⟨gd, hgd⟩
      step as ⟨pd, hpd⟩
      have hgd' : gd = g.val[it1.iter.end.val]! := by rw [hgd, getElem_eq_getElem! _ _ (by omega)]
      have hpd' : pd = p.val[it1.iter.end.val]! := by rw [hpd, getElem_eq_getElem! _ _ (by omega)]
      step with is_infinity_spec res _ hres as ⟨bb, hbb⟩
      apply WP.spec_bind (twin_double_rep _hr X Y A B res hres bb hbb)
      intro r1 hr1
      apply WP.spec_bind (Pₘ := fun x : Option (Std.Array mid.p521.AffinePoint 8#usize) ×
          mid.p521.JacobianPoint => x.1 = more ∧ jrep (twin X Y (2 * A) (2 * B + pd.val)) x.2)
      · split
        · rename_i hpne
          have hpv : pd.val ≠ 0 := by
            intro h
            have : pd = 0#i8 := (IScalar.eq_equiv _ _).mpr (by rw [h]; rfl)
            simp [this] at hpne
          have hdig := hp it1.iter.end.val hi
          rw [← hpd'] at hdig
          have hA' : (if more = none then (16 : Int) else 32) = 16 ∨ (if more = none then (16 : Int) else 32) = 32 := by
            split <;> simp
          obtain ⟨hodd', hlt'⟩ := P256.i8_natAbs pd _ hA' hdig hpv
          step as ⟨i1, hi1⟩
          step as ⟨i2, hi2⟩
          simp only [lift, bind_ok]
          generalize hi3 : core.convert.num.FromUsizeU8.from i2 = i3
          have hi3v : i3.val = pd.val.natAbs / 2 := by
            rw [← hi3, core.convert.num.FromUsizeU8.from_val_eq, hi2, hi1]
          have h2i3 : 2 * i3.val + 1 = pd.val.natAbs := by omega
          apply WP.spec_bind (Pₘ := fun tmp : mid.p521.AffinePoint =>
            p521Affine (nist.fromM (pd.val.natAbs • Y)) tmp.xy.val)
          · rcases hmo : more with _ | m
            · simp only [hmo, ↓reduceIte] at hlt'
              have h8 : i3.val < 8 := by omega
              step as ⟨tmp, htmp⟩
              rw [htmp, getElem_eq_getElem! _ _ (by simp; omega), ← h2i3]
              exact hodd _ h8
            · simp only [hmo, reduceCtorEq, ↓reduceIte] at hlt'
              simp only
              split
              · rename_i hge
                have hge' : 8 ≤ i3.val := by simpa using hge
                step as ⟨i4, hi4⟩
                step as ⟨tmp, htmp⟩
                rw [htmp, getElem_eq_getElem! _ _ (by simp; omega)]
                have := hmore m hmo (i4.val) (by omega)
                rwa [show 2 * i4.val + 17 = pd.val.natAbs by omega] at this
              · rename_i hge
                have h8 : i3.val < 8 := by simp at hge; omega
                step as ⟨tmp, htmp⟩
                rw [htmp, getElem_eq_getElem! _ _ (by simp; omega), ← h2i3]
                exact hodd _ h8
          intro tmp htmp
          step with digit_point _hr Y pd tmp htmp as ⟨tmp1, htmp1⟩
          step with add_affine_spec _hr r1 tmp1 _ _ hr1 htmp1 as ⟨r3, hr3⟩
          rw [nist.fromM_add] at hr3
          simp only [twin] at hr3 ⊢
          have e : (2 * A) • X + (2 * B + pd.val) • Y = (2 * A) • X + (2 * B) • Y + pd.val • Y := by
            rw [add_zsmul, ← add_assoc]
          rw [e]
          exact hr3
        · rename_i hpe
          simp only [WP.spec_ok]
          have : pd.val = 0 := by simpa using hpe
          rw [this, add_zero]
          exact ⟨trivial, hr1⟩
      rintro ⟨m2, r2⟩ ⟨hm2, hr2⟩
      simp only at hm2 hr2 ⊢
      rw [hm2]
      have hie : it1.iter.end.val + 1 = it.iter.end.val := he1
      have hA' : nafVal (g.val.drop it1.iter.end.val) = gd.val + 2 * A := by
        rw [nafVal_drop _ _ (by omega), hie, hgd']
      have hB' : nafVal (p.val.drop it1.iter.end.val) = pd.val + 2 * B := by
        rw [nafVal_drop _ _ (by omega), hie, hpd']
      have hfin : ∀ r, jrep (twin X Y (2 * A + gd.val) (2 * B + pd.val)) r →
          it1.iter.start.val = 0 ∧ it1.iter.end.val ≤ 522 ∧
            jrep (twin X Y (nafVal (g.val.drop it1.iter.end.val)) (nafVal (p.val.drop it1.iter.end.val))) r ∧
            it1.iter.end.val < it.iter.end.val := by
        intro r hr
        refine ⟨by rw [hst]; exact hs, by omega, ?_, by omega⟩
        rw [hA', hB', add_comm (gd.val), add_comm (pd.val)]; exact hr
      split
      · rename_i hgne
        have hgv : gd.val ≠ 0 := by
          intro h
          have : gd = 0#i8 := (IScalar.eq_equiv _ _).mpr (by rw [h]; rfl)
          simp [this] at hgne
        have hdig := hg it1.iter.end.val hi
        rw [← hgd'] at hdig
        obtain ⟨hodd', hlt'⟩ := P256.i8_natAbs gd 16 (by simp) hdig hgv
        step as ⟨i1, hi1⟩
        step with public_lookup_spec gm i1 (by rw [hi1]; omega) (by rw [hi1]; simp at hlt'; omega) as ⟨tmp, htmp⟩
        have htab0 := hgm i1.val (by rw [hi1]; omega) (by rw [hi1]; simp at hlt'; omega)
        have hrep : p521Affine (nist.fromM (gd.val.natAbs • X)) tmp.xy.val := by
          rw [htmp, affine_take18, ← hi1]; exact htab0
        step with digit_point _hr X gd tmp hrep as ⟨tmp1, htmp1⟩
        step with add_affine_spec _hr r2 tmp1 _ _ hr2 htmp1 as ⟨r3, hr3⟩
        rw [nist.fromM_add] at hr3
        apply hfin r3
        simp only [twin] at hr3 ⊢
        have e : (2 * A + gd.val) • X + (2 * B + pd.val) • Y =
            ((2 * A) • X + (2 * B + pd.val) • Y) + gd.val • X := by
          rw [add_zsmul]; abel
        rw [e]
        exact hr3
      · rename_i hge
        have : gd.val = 0 := by simpa using hge
        have h := hfin r2 (by rw [this, add_zero]; exact hr2)
        show WP.spec (ok (ControlFlow.cont (it1, more, r2))) _
        rw [WP.spec_ok]
        exact ⟨h.1, h.2.1, rfl, h.2.2⟩
    · rw [ho]
      simp only [WP.spec_ok]
      have h0 : it.iter.end.val = 0 := by omega
      rwa [h0, List.drop_zero, List.drop_zero] at hres
  · exact ⟨hs, he, rfl, hres⟩

theorem twin_multiply_spec (_hr : Runs) (g p : mid.p521.Scalar) (hg : scNat g < 2 ^ 521) (hp : scNat p < 2 ^ 521)
    (X Y : C) (hX : nist.fromM X = p521G) (odd : Std.Array mid.p521.AffinePoint 8#usize)
    (hodd : OddMultiples Y 1 odd) (more : Option (Std.Array mid.p521.AffinePoint 8#usize))
    (hmore : ∀ m, more = some m → OddMultiples Y 17 m) :
    mid.p521.JacobianPoint.public_twin_multiply g p odd more ⦃ r =>
      jrep (twin X Y (scNat g) (scNat p)) r ⦄ := by
  unfold mid.p521.JacobianPoint.public_twin_multiply
  step with scalar_naf_spec 5#u32 (by simp) g hg as ⟨gd, hgv, hgd⟩
  apply WP.spec_bind (Pₘ := fun pd : Std.Array I8 522#usize => nafVal pd.val = scNat p ∧
    ∀ j < 522, nafDigit (if more = none then 16 else 32) (pd.val[j]!).val)
  · rcases more with _ | m
    · simp only
      apply WP.spec_mono (scalar_naf_spec 5#u32 (by simp) p hp)
      intro pd hpd; simpa using hpd
    · simp only
      apply WP.spec_mono (scalar_naf_spec 6#u32 (by simp) p hp)
      intro pd hpd; simpa using hpd
  intro pd ⟨hpv, hpd⟩
  unfold mid.p521.JacobianPoint.public_twin_multiply_naf
  step as ⟨a1, ha1⟩
  step*
  have hgl : gd.val.length = 522 := gd.property
  have hpl : pd.val.length = 522 := pd.property
  have hend : iter.iter.end.val = 522 := by rw [iter_post]; simp [s_post, Slice.len, hgl]
  have hrow : GRow X a1 := by
    rw [ha1, getElem_eq_getElem! _ _ (by simp)]; exact first_row X hX
  apply WP.spec_mono (twin_loop_spec _hr X Y hX odd hodd more hmore gd pd (by simpa using hgd) hpd a1
    hrow iter (by rw [iter_post]; rfl)
    (by omega) result (by
      rw [hend, List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
      simp only [nafVal, twin, zero_zsmul, add_zero]
      exact result_post))
  intro r hr
  rwa [hgv, hpv] at hr

/-! ## Affine conversion, `JacobianPoint::public_batch_as_affine` -/

theorem fe_inv_spec (a : mid.p521.FieldElement) (ha : feNat a < p521) :
    mid.p521.FieldElement.inv a ⦃ r => feNat r < p521 ∧ (feNat r : ZMod p521) = (feNat a : ZMod p521)⁻¹ ⦄ := by
  unfold mid.p521.FieldElement.inv mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, e⟩
  have e := e ha
  have hv : ((feNat a : ZMod p521)).val = feNat a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  have : wordsNat r.val = ((feNat a : ZMod p521)⁻¹).val := by
    rw [e, ← nist.inv_val, hv]
  refine ⟨by rw [show feNat r = wordsNat r.val from rfl, this]; exact ZMod.val_lt _, ?_⟩
  rw [show feNat r = wordsNat r.val from rfl, this, ZMod.natCast_zmod_val]

/-- The z of a Jacobian point, as a residue. -/
abbrev zOf (pt : mid.p521.JacobianPoint) : ZMod p521 := (wordsNat ((pt.xyz.val.drop 18).take 9) : ZMod p521)

/-- A finite point's z is nonzero. -/
theorem zOf_ne (P : nist.Point) (pt : mid.p521.JacobianPoint) (h : jrep P pt) (hne : P ≠ none) : zOf pt ≠ 0 := by
  obtain ⟨-, -, hZ, hP⟩ := h
  intro h0
  have : wordsNat ((pt.xyz.val.drop 18).take 9) = 0 :=
    (cast_inj hZ p521_pos).mpr (by simpa using h0)
  rw [this, ofJacobian_zero] at hP
  exact hne hP.symm

theorem as_affine_by_spec (_hr : Runs) (pt : mid.p521.JacobianPoint) (P : nist.Point) (h : jrep P pt)
    (hne : P ≠ none) (zi : mid.p521.FieldElement) (hzi : feNat zi < p521)
    (hinv : (feNat zi : ZMod p521) = (zOf pt)⁻¹) :
    mid.p521.JacobianPoint.as_affine_by pt zi ⦃ a => p521Affine P a.xy.val ⦄ := by
  have hz0 := zOf_ne P pt h hne
  obtain ⟨hX, hY, hZ, hP⟩ := h
  have hZ0 : wordsNat ((pt.xyz.val.drop 18).take 9) ≠ 0 := fun h0 => hz0 (by simp [zOf, h0])
  rw [ofJacobian_ne _ _ _ hZ0] at hP
  have hlt : ∀ x, x % p521 < p521 := fun x => Nat.mod_lt _ p521_pos
  unfold mid.p521.JacobianPoint.as_affine_by
  step with sqr_spec _hr zi hzi as ⟨z2, hz2⟩
  step with mul_spec _hr z2 zi (by rw [hz2]; exact hlt _) hzi as ⟨z3, hz3⟩
  step with jac_x_spec pt as ⟨fx, hfx⟩
  step with mul_spec _hr fx z2 (by rw [hfx]; exact hX) (by rw [hz2]; exact hlt _) as ⟨x, hx⟩
  step with jac_y_spec pt as ⟨fy, hfy⟩
  step with mul_spec _hr fy z3 (by rw [hfy]; exact hY) (by rw [hz3]; exact hlt _) as ⟨y, hy⟩
  step with from_xy_spec x y as ⟨a, ha⟩
  have hxl : x.val.length = 9 := x.property
  have hyl : y.val.length = 9 := y.property
  simp only [p521Affine, ha, List.take_left' hxl, List.drop_left' hxl, List.take_of_length_le hyl.le]
  refine ⟨by rw [show wordsNat x.val = feNat x from rfl, hx]; exact hlt _,
    by rw [show wordsNat y.val = feNat y from rfl, hy]; exact hlt _, ?_⟩
  rw [← hP]
  have ex : feNat x = ((wordsNat (pt.xyz.val.take 9) : ZMod p521) * (zOf pt ^ 2)⁻¹).val := by
    rw [eq_val_iff (by rw [hx]; exact hlt _), hx, ZMod.natCast_mod, Nat.cast_mul, hfx, hz2, ZMod.natCast_mod,
      Nat.cast_pow, hinv, inv_pow]
  have ey : feNat y = ((wordsNat ((pt.xyz.val.drop 9).take 9) : ZMod p521) * (zOf pt ^ 3)⁻¹).val := by
    rw [eq_val_iff (by rw [hy]; exact hlt _), hy, ZMod.natCast_mod, Nat.cast_mul, hfy, hz3, ZMod.natCast_mod,
      Nat.cast_mul, hz2, ZMod.natCast_mod, Nat.cast_pow, hinv]
    field_simp
  rw [show wordsNat x.val = feNat x from rfl, show wordsNat y.val = feNat y from rfl, ex, ey]

instance : Inhabited mid.p521.JacobianPoint := ⟨⟨Array.repeat 27#usize 0#u64⟩⟩

/-- The z of point `j`. -/
abbrev zv (pts : Std.Array mid.p521.JacobianPoint 8#usize) (j : Nat) : ZMod p521 := zOf (pts.val[j]!)

theorem jac_z_lt (P : nist.Point) (pt : mid.p521.JacobianPoint) (h : jrep P pt) :
    wordsNat ((pt.xyz.val.drop 18).take 9) < p521 := h.2.2.1

theorem batch_loop0_spec (_hr : Runs) (pts : Std.Array mid.p521.JacobianPoint 8#usize)
    (hz : ∀ j < 8, wordsNat (((pts.val[j]!).xyz.val.drop 18).take 9) < p521)
    (iter : core.ops.range.Range Usize) (pre : Std.Array mid.p521.FieldElement 8#usize)
    (hs1 : 1 ≤ iter.start.val) (hs : iter.start.val ≤ 8) (he : iter.end.val = 8)
    (hpre : ∀ j < iter.start.val, feNat (pre.val[j]!) < p521 ∧
      (feNat (pre.val[j]!) : ZMod p521) = ∏ t ∈ Finset.range j, zv pts t) :
    mid.p521.JacobianPoint.public_batch_as_affine_loop0 iter pts pre ⦃ r =>
      ∀ j < 8, feNat (r.val[j]!) < p521 ∧ (feNat (r.val[j]!) : ZMod p521) = ∏ t ∈ Finset.range j, zv pts t ⦄ := by
  unfold mid.p521.JacobianPoint.public_batch_as_affine_loop0
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ 8 ∧ x.1.end.val = 8 ∧
      ∀ j < x.1.start.val, feNat (x.2.val[j]!) < p521 ∧
        (feNat (x.2.val[j]!) : ZMod p521) = ∏ t ∈ Finset.range j, zv pts t)
  · rintro ⟨it, pr⟩ ⟨hs1, hs, he, hpr⟩
    simp only at hs1 hs he hpr ⊢
    unfold mid.p521.JacobianPoint.public_batch_as_affine_loop0.body
    have hprl : pr.val.length = 8 := pr.property
    have hptl : pts.val.length = 8 := pts.property
    step as ⟨o, iter1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨i1, hi1⟩
      step as ⟨fe, hfe⟩
      step as ⟨jmp, hjmp⟩
      step with jac_z_spec jmp as ⟨fz, hfz⟩
      have hfe' : fe = pr.val[it.start.val - 1]! := by rw [hfe, getElem_eq_getElem! _ _ (by omega), hi1]
      have hjmp' : jmp = pts.val[it.start.val - 1]! := by rw [hjmp, getElem_eq_getElem! _ _ (by omega), hi1]
      have hfzv : feNat fz = wordsNat (((pts.val[it.start.val - 1]!).xyz.val.drop 18).take 9) := by
        rw [hfz, hjmp']
      obtain ⟨hfelt, hfev⟩ := hpr (it.start.val - 1) (by omega)
      rw [← hfe'] at hfelt hfev
      step with mul_spec _hr fe fz hfelt (by rw [hfzv]; exact hz _ (by omega)) as ⟨fe2, hfe2⟩
      step as ⟨a, ha⟩
      refine ⟨by omega, by omega, by rw [he1]; exact he, ?_, by omega⟩
      intro j hj
      have hav : a.val = pr.val.set it.start.val fe2 := by rw [ha, Std.Array.set_val_eq]
      by_cases hji : j = it.start.val
      · subst hji
        have : a.val[it.start.val]! = fe2 := by
          rw [hav]; simp [hprl, show it.start.val < 8 by omega]
        rw [this, hfe2]
        refine ⟨Nat.mod_lt _ p521_pos, ?_⟩
        rw [ZMod.natCast_mod, Nat.cast_mul, hfev, hfzv]
        conv_rhs => rw [show it.start.val = (it.start.val - 1) + 1 by omega, Finset.prod_range_succ]
      · have : a.val[j]! = pr.val[j]! := by
          rw [hav]; simp [List.getElem!_eq_getElem?_getD, Ne.symm hji]
        rw [this]; exact hpr j (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      intro j hj; exact hpr j (by omega)
  · exact ⟨hs1, hs, he, hpre⟩

theorem zv_ne_zero (pts : Std.Array mid.p521.JacobianPoint 8#usize) (Ps : Nat → nist.Point)
    (h : ∀ j < 8, jrep (Ps j) (pts.val[j]!) ∧ Ps j ≠ none) (j : Nat) (hj : j < 8) : zv pts j ≠ 0 :=
  zOf_ne _ _ (h j hj).1 (h j hj).2

theorem batch_loop1_spec (_hr : Runs) (pts : Std.Array mid.p521.JacobianPoint 8#usize) (Ps : Nat → nist.Point)
    (h : ∀ j < 8, jrep (Ps j) (pts.val[j]!) ∧ Ps j ≠ none) (pre : Std.Array mid.p521.FieldElement 8#usize)
    (hpre : ∀ j < 8, feNat (pre.val[j]!) < p521 ∧
      (feNat (pre.val[j]!) : ZMod p521) = ∏ t ∈ Finset.range j, zv pts t)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hs : iter.iter.start.val = 0)
    (he : iter.iter.end.val ≤ 8) (inv : mid.p521.FieldElement)
    (hinv : feNat inv < p521 ∧ (feNat inv : ZMod p521) = (∏ t ∈ Finset.range iter.iter.end.val, zv pts t)⁻¹)
    (r : Std.Array mid.p521.AffinePoint 8#usize)
    (hr : ∀ j, iter.iter.end.val ≤ j → j < 8 → p521Affine (Ps j) (r.val[j]!).xy.val) :
    mid.p521.JacobianPoint.public_batch_as_affine_loop1 iter pts pre inv r ⦃ r' =>
      ∀ j < 8, p521Affine (Ps j) (r'.val[j]!).xy.val ⦄ := by
  unfold mid.p521.JacobianPoint.public_batch_as_affine_loop1
  have hlt : ∀ x, x % p521 < p521 := fun x => Nat.mod_lt _ p521_pos
  apply loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start.val = 0 ∧ x.1.iter.end.val ≤ 8 ∧
      (feNat x.2.1 < p521 ∧ (feNat x.2.1 : ZMod p521) = (∏ t ∈ Finset.range x.1.iter.end.val, zv pts t)⁻¹) ∧
      ∀ j, x.1.iter.end.val ≤ j → j < 8 → p521Affine (Ps j) (x.2.2.val[j]!).xy.val)
  · rintro ⟨it, iv, rr⟩ ⟨hs, he, ⟨hivl, hiv⟩, hrr⟩
    simp only at hs he hivl hiv hrr ⊢
    unfold mid.p521.JacobianPoint.public_batch_as_affine_loop1.body
    have hrl : rr.val.length = 8 := rr.property
    have hptl : pts.val.length = 8 := pts.property
    have hprl : pre.val.length = 8 := pre.property
    step as ⟨o, it1, hst, ho⟩
    split_ifs at ho with hlt'
    · obtain ⟨rfl, he1⟩ := ho
      simp only
      set i := it1.iter.end.val
      have hi8 : i < 8 := by omega
      step as ⟨jmp, hjmp⟩
      step as ⟨fe, hfe⟩
      have hjmp' : jmp = pts.val[i]! := by rw [hjmp, getElem_eq_getElem! _ _ (by omega)]
      have hfe' : fe = pre.val[i]! := by rw [hfe, getElem_eq_getElem! _ _ (by omega)]
      obtain ⟨hfel, hfev⟩ := hpre i hi8
      rw [← hfe'] at hfel hfev
      have hzi8 := zv_ne_zero pts Ps h i hi8
      have hp : ∏ t ∈ Finset.range i, zv pts t ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun t ht => zv_ne_zero pts Ps h t (by simp at ht; omega)
      step with mul_spec _hr iv fe hivl hfel as ⟨fe1, hfe1⟩
      have hzi : (feNat fe1 : ZMod p521) = (zOf jmp)⁻¹ := by
        rw [hfe1, ZMod.natCast_mod, Nat.cast_mul, hiv, hfev, ← he1, Finset.prod_range_succ, hjmp']
        field_simp
      obtain ⟨hj1, hj2⟩ := h i hi8
      rw [← hjmp'] at hj1
      step with as_affine_by_spec _hr jmp (Ps i) hj1 hj2 fe1 (by rw [hfe1]; exact hlt _) hzi as ⟨amp, hamp⟩
      step as ⟨a, ha⟩
      step with jac_z_spec jmp as ⟨fz, hfz⟩
      have hzl : feNat fz < p521 := by rw [hfz]; exact jac_z_lt _ _ hj1
      step with mul_spec _hr iv fz hivl hzl as ⟨iv1, hiv1⟩
      have hiv1v : (feNat iv1 : ZMod p521) = (∏ t ∈ Finset.range i, zv pts t)⁻¹ := by
        rw [hiv1, ZMod.natCast_mod, Nat.cast_mul, hiv, hfz, ← he1, Finset.prod_range_succ, hjmp']
        field_simp
      have hfin : ∀ j, i ≤ j → j < 8 → p521Affine (Ps j) (a.val[j]!).xy.val := by
        have hav : a.val = rr.val.set i amp := by rw [ha, Std.Array.set_val_eq]
        intro j hj1' hj8
        by_cases hji : j = i
        · rw [hji]
          have : a.val[i]! = amp := by
            rw [hav]; simp [hrl, hi8]
          rw [this]; exact hamp
        · have : a.val[j]! = rr.val[j]! := by
            rw [hav]; simp [List.getElem!_eq_getElem?_getD, Ne.symm hji]
          rw [this]; exact hrr j (by omega) hj8
      have hit1 : it1.iter.start.val = 0 := by rw [hst]; exact hs
      have hiv1l : feNat iv1 < p521 := by rw [hiv1]; exact hlt _
      exact ⟨hit1, by omega, hiv1l, hiv1v, hfin, by omega⟩
    · rw [ho]
      simp only [WP.spec_ok]
      intro j hj; exact hrr j (by omega) hj
  · exact ⟨hs, he, hinv, hr⟩

theorem batch_spec (_hr : Runs) (pts : Std.Array mid.p521.JacobianPoint 8#usize) (Ps : Nat → nist.Point)
    (h : ∀ j < 8, jrep (Ps j) (pts.val[j]!) ∧ Ps j ≠ none) :
    mid.p521.JacobianPoint.public_batch_as_affine pts ⦃ r =>
      ∀ j < 8, p521Affine (Ps j) (r.val[j]!).xy.val ⦄ := by
  unfold mid.p521.JacobianPoint.public_batch_as_affine
  have hlt : ∀ x, x % p521 < p521 := fun x => Nat.mod_lt _ p521_pos
  have hptl : pts.val.length = 8 := pts.property
  have hz : ∀ j < 8, wordsNat (((pts.val[j]!).xyz.val.drop 18).take 9) < p521 :=
    fun j hj => jac_z_lt _ _ (h j hj).1
  step as ⟨sl, hsl⟩
  step with batch_loop0_spec _hr pts hz { start := 1#usize, «end» := Slice.len sl }
    (Array.repeat 8#usize mid.p521.CURVE_ONE) (by simp) (by simp) (by simp [hsl, Slice.len])
    (by
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      have : (Array.repeat 8#usize mid.p521.CURVE_ONE).val[0]! = mid.p521.CURVE_ONE := by
        simp [Array.repeat]
      rw [this, show feNat mid.p521.CURVE_ONE = 1 from CURVE_ONE_val]
      exact ⟨by simp only [p521]; decide, by simp⟩) as ⟨pre, hpre⟩
  step as ⟨fe, hfe⟩
  step as ⟨jmp, hjmp⟩
  step with jac_z_spec jmp as ⟨fz, hfz⟩
  have hfe' : fe = pre.val[7]! := by rw [hfe, getElem_eq_getElem! _ _ (by simp)]
  have hjmp' : jmp = pts.val[7]! := by rw [hjmp, getElem_eq_getElem! _ _ (by simp)]
  have hfzv : feNat fz = wordsNat (((pts.val[7]!).xyz.val.drop 18).take 9) := by rw [hfz, hjmp']
  obtain ⟨hfel, hfev⟩ := hpre 7 (by norm_num)
  rw [← hfe'] at hfel hfev
  step with mul_spec _hr fe fz hfel (by rw [hfzv]; exact hz 7 (by norm_num)) as ⟨pr, hpr⟩
  have hprv : (feNat pr : ZMod p521) = ∏ t ∈ Finset.range 8, zv pts t := by
    rw [hpr, ZMod.natCast_mod, Nat.cast_mul, hfev, hfzv, Finset.prod_range_succ (fun t => zv pts t) 7]
  step with fe_inv_spec pr (by rw [hpr]; exact hlt _) as ⟨iv, hivl, hiv⟩
  simp only [mid.p521.AffinePoint.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]
  step as ⟨sl1, hsl1⟩
  step as ⟨it, hit⟩
  apply batch_loop1_spec _hr pts Ps h pre hpre it (by rw [hit]; rfl) (by rw [hit]; simp [hsl1, Slice.len])
    iv ⟨hivl, by rw [hiv, hprv, hit]; simp [hsl1, Slice.len]⟩
  intro j hj; rw [hit] at hj; simp [hsl1, Slice.len] at hj; omega

/-! ## A key's odd multiples, `AffinePoint::public_odd_multiples` -/

@[step]
theorem jac_add_spec (_hr : Runs) (pt q : mid.p521.JacobianPoint) (P1 P2 : nist.Point) (h1 : jrep P1 pt)
    (h2 : jrep P2 q) (hne : P1 ≠ P2) :
    mid.p521.JacobianPoint.add pt q ⦃ r => jrep (nist.add p521 P1 P2) r ⦄ := by
  unfold mid.p521.JacobianPoint.add mid.p521.JacobianPoint.infinity
  step as ⟨r, hr⟩
  exact hr P1 P2 h1 h2 (fun h => absurd h hne)

/-- Multiples of a point of order n by distinct numbers below n differ. -/
theorem smul_ne (Y : C) (hord : addOrderOf Y = n521) (a b : Nat) (ha : a < n521) (hb : b < n521) (hab : a ≠ b) :
    nist.fromM (a • Y) ≠ nist.fromM (b • Y) := by
  intro he
  have := fromM_inj _ _ he
  rw [nsmul_eq_nsmul_iff_modEq, hord] at this
  exact hab (Nat.ModEq.eq_of_lt_of_lt this ha hb)

/-- Multiples of a point of order n by [1, n) are finite. -/
theorem smul_ne_none (Y : C) (hord : addOrderOf Y = n521) (a : Nat) (ha0 : 0 < a) (ha : a < n521) :
    nist.fromM (a • Y) ≠ none := by
  intro h
  have h0 := nist.eq_zero_of_fromM h
  have := addOrderOf_dvd_of_nsmul_eq_zero h0
  rw [hord] at this
  exact absurd (Nat.le_of_dvd ha0 this) (by omega)

theorem n521_big : 64 < n521 := by unfold n521; decide

theorem odd_loop_spec (_hr : Runs) (Y : C) (hord : addOrderOf Y = n521)
    (p2 : mid.p521.JacobianPoint) (hp2 : jrep (nist.fromM ((2 : Nat) • Y)) p2) (iter : core.ops.range.Range Usize)
    (m : Std.Array mid.p521.JacobianPoint 8#usize) (hs1 : 1 ≤ iter.start.val) (hs : iter.start.val ≤ 8)
    (he : iter.end.val = 8) (hm : ∀ j : Nat, j < iter.start.val → jrep (nist.fromM ((2 * j + 1) • Y)) (m.val[j]!)) :
    mid.p521.AffinePoint.public_odd_multiples_loop iter p2 m ⦃ r =>
      ∀ j : Nat, j < 8 → jrep (nist.fromM ((2 * j + 1) • Y)) (r.val[j]!) ⦄ := by
  unfold mid.p521.AffinePoint.public_odd_multiples_loop
  have hn := n521_big
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ 8 ∧ x.1.end.val = 8 ∧
      ∀ j : Nat, j < x.1.start.val → jrep (nist.fromM ((2 * j + 1) • Y)) (x.2.val[j]!))
  · rintro ⟨it, mm⟩ ⟨hs1, hs, he, hmm⟩
    simp only at hs1 hs he hmm ⊢
    unfold mid.p521.AffinePoint.public_odd_multiples_loop.body
    have hml : mm.val.length = 8 := mm.property
    step as ⟨o, iter1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨i1, hi1⟩
      step as ⟨jmp, hjmp⟩
      have hjmp' : jmp = mm.val[it.start.val - 1]! := by rw [hjmp, getElem_eq_getElem! _ _ (by omega), hi1]
      have hj := hmm (it.start.val - 1) (by omega)
      rw [← hjmp'] at hj
      step with jac_add_spec _hr jmp p2 _ _ hj hp2
        (smul_ne Y hord _ _ (by omega) (by omega) (by omega)) as ⟨s1, hs1'⟩
      rw [nist.fromM_add, ← add_nsmul] at hs1'
      step as ⟨a, ha⟩
      refine ⟨by omega, by omega, by rw [he1]; exact he, ?_, by omega⟩
      have hav : a.val = mm.val.set it.start.val s1 := by rw [ha, Std.Array.set_val_eq]
      intro j hj'
      by_cases hji : j = it.start.val
      · rw [hji]
        have : a.val[it.start.val]! = s1 := by
          rw [hav]; simp [hml, show it.start.val < 8 by omega]
        rw [this]
        rwa [show 2 * (it.start.val - 1) + 1 + 2 = 2 * it.start.val + 1 by omega] at hs1'
      · have : a.val[j]! = mm.val[j]! := by
          rw [hav]; simp [List.getElem!_eq_getElem?_getD, Ne.symm hji]
        rw [this]; exact hmm j (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      intro j hj; exact hmm j (by omega)
  · exact ⟨hs1, hs, he, hm⟩

theorem odd_multiples_spec (_hr : Runs) (pt : mid.p521.AffinePoint) (Y : C) (hord : addOrderOf Y = n521)
    (h : p521Affine (nist.fromM Y) pt.xy.val) :
    mid.p521.AffinePoint.public_odd_multiples pt ⦃ m => OddMultiples Y 1 m ⦄ := by
  unfold mid.p521.AffinePoint.public_odd_multiples
  have hn := n521_big
  step with from_affine_spec pt _ h as ⟨p, hp⟩
  step with double_spec _hr p _ hp as ⟨p2, hp2⟩
  rw [nist.fromM_add, ← two_nsmul] at hp2
  step as ⟨sl, hsl⟩
  step with odd_loop_spec _hr Y hord p2 hp2 { start := 1#usize, «end» := Slice.len sl }
    (Array.repeat 8#usize p) (by simp) (by simp) (by simp [hsl, Slice.len])
    (by
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      have : (Array.repeat 8#usize p).val[0]! = p := by simp [Array.repeat]
      rw [this]; simpa using hp) as ⟨m, hm⟩
  apply WP.spec_mono (batch_spec _hr m (fun j => nist.fromM ((2 * j + 1) • Y))
    (fun j hj => ⟨hm j hj, smul_ne_none Y hord _ (by omega) (by omega)⟩))
  intro r hr j hj
  exact hr j hj

/-- The odd multiples a key's cache builds: 17Y to 31Y, from its Y to 15Y. -/
theorem more_odd_spec (_hr : Runs) (Y : C) (hord : addOrderOf Y = n521)
    (odd : Std.Array mid.p521.AffinePoint 8#usize) (hodd : OddMultiples Y 1 odd) :
    mid.p521.AffinePoint.public_more_odd_multiples odd ⦃ m => OddMultiples Y 17 m ⦄ := by
  unfold mid.p521.AffinePoint.public_more_odd_multiples
  have hn := n521_big
  have hol : odd.val.length = 8 := odd.property
  step as ⟨a7, ha7⟩
  have h7 := hodd 7 (by norm_num)
  rw [← getElem_eq_getElem! _ _ (by omega), ← ha7] at h7
  step with from_affine_spec a7 _ h7 as ⟨p16, hp16⟩
  step as ⟨a0, ha0⟩
  have h0 := hodd 0 (by norm_num)
  rw [← getElem_eq_getElem! _ _ (by omega), ← ha0] at h0
  step with add_affine_ne_spec _hr p16 a0 _ _ hp16 h0
    (smul_ne Y hord _ _ (by norm_num; omega) (by norm_num; omega) (by norm_num)) as ⟨p161, hp161⟩
  rw [nist.fromM_add, ← add_nsmul] at hp161
  have hadd : ∀ x, mid.p521.JacobianPoint.add_affine p161 x ⦃ r =>
      ∀ k : Nat, 1 ≤ k → k ≤ 15 → p521Affine (nist.fromM (k • Y)) x.xy.val →
        jrep (nist.fromM ((16 + k) • Y)) r ⦄ := by
    intro x
    unfold mid.p521.JacobianPoint.add_affine mid.p521.JacobianPoint.infinity
    step as ⟨a, ha⟩
    intro k hk1 hk15 hrep
    have := ha _ _ hp161 hrep (smul_ne Y hord _ _ (by omega) (by omega) (by omega))
    rwa [nist.fromM_add, ← add_nsmul] at this
  step with P256.map_spec
    mid.p521.AffinePoint.public_more_odd_multiples.closure.Insts.CoreOpsFunctionFnMutTupleAffinePointJacobianPoint
    odd p161 (fun x r => ∀ k : Nat, 1 ≤ k → k ≤ 15 → p521Affine (nist.fromM (k • Y)) x.xy.val →
      jrep (nist.fromM ((16 + k) • Y)) r) (fun x _ => by
    simp only [mid.p521.AffinePoint.public_more_odd_multiples.closure.Insts.CoreOpsFunctionFnMutTupleAffinePointJacobianPoint.call_mut]
    step with hadd x as ⟨r, hr⟩
    exact hr) as ⟨l, hl⟩
  apply WP.spec_mono (batch_spec _hr l (fun j => nist.fromM ((16 + (2 * j + 1)) • Y)) (by
    intro j hj
    refine ⟨?_, smul_ne_none Y hord _ (by omega) (by omega)⟩
    exact hl j (by simpa using hj) (2 * j + 1) (by omega) (by omega) (hodd j hj)))
  intro r hr j hj
  have := hr j hj
  rwa [show 16 + (2 * j + 1) = 2 * j + 17 by omega] at this

/-! ## Raw verification, `VerifyingKey::raw_ecdsa_verify` -/

/-- A verifying key's caches of P, ..., 15P and 17P, ..., 31P own what
builds from the key's point, which never changes after the key is made,
return: `Rind.ReuseCache`'s invariant. -/
def Caches (key : mid.p521.VerifyingKey) : Prop :=
  rind.reuseCache.Owns key.odd_multiples (mid.p521.AffinePoint.public_odd_multiples key.point) ∧
    rind.reuseCache.Owns key.more_odd_multiples (do
      let o ← mid.p521.AffinePoint.public_odd_multiples key.point
      mid.p521.AffinePoint.public_more_odd_multiples o)

/-- The default multiples a verifying key's caches start from. -/
theorem multiples_default : ∃ v, (core.default.DefaultArray 8#usize
    mid.p521.AffinePoint.Insts.CoreDefaultDefault).default = ok v :=
  ⟨_, by
    simp [core.default.DefaultArray.default, mid.p521.AffinePoint.Insts.CoreDefaultDefault.default]
    rfl⟩

/-- `ReuseCache::new` of a verifying key's multiples returns a cache that
owns every build. -/
theorem multiples_cache_new : ∃ c, low.generic.reuse_cache.ReuseCache.new
    (core.default.DefaultArray 8#usize mid.p521.AffinePoint.Insts.CoreDefaultDefault) = ok c ∧
    ∀ b, rind.reuseCache.Owns c b :=
  have ⟨v, hv⟩ := multiples_default
  rind.reuseCache.new_exists _ v hv

/-- A clone of a verifying key owns its caches as the key does. -/
theorem vk_clone_spec (key : mid.p521.VerifyingKey) (hc : Caches key) :
    mid.p521.VerifyingKey.Insts.CoreCloneClone.clone key ⦃ key' =>
      key'.point = key.point ∧ Caches key' ⦄ := by
  obtain ⟨v, hv⟩ := multiples_default
  unfold mid.p521.VerifyingKey.Insts.CoreCloneClone.clone
  simp only [mid.p521.AffinePoint.Insts.CoreCloneClone.clone, bind_ok]
  step with rind.reuseCache.clone_spec _ v hv key.odd_multiples _ hc.1 as ⟨rc, hrc⟩
  step with rind.reuseCache.clone_spec _ v hv key.more_odd_multiples _ hc.2 as ⟨rc1, hrc1⟩
  exact ⟨hrc, hrc1⟩

theorem lt_2_521 (x : Nat) (h : x < n521) : x < 2 ^ 521 := lt_trans h (by unfold n521; decide)

/-- `VerifyingKey::raw_ecdsa_verify`: ECDSA verification of `r`, `s`, and
`e` under the key's point `Q`, by rind's twin multiplication. -/
theorem raw_verify_spec (_hr : Runs) (key : mid.p521.VerifyingKey) (hc : Caches key)
    (Q : nist.Point) (hQ : p521OnCurve Q) (hQ0 : Q ≠ none) (hpt : p521Affine Q key.point.xy.val)
    (r s e : mid.p521.Scalar) (hr0 : 0 < scNat r) (hr : scNat r < n521) (hs0 : 0 < scNat s)
    (hs : scNat s < n521) (he : scNat e < n521) :
    mid.p521.VerifyingKey.raw_ecdsa_verify key r s e ⦃ res =>
      (ecdsaP521Verifies Q (scNat e) (scNat r) (scNat s) ∧ res = core.result.Result.Ok ()) ∨
        (¬ ecdsaP521Verifies Q (scNat e) (scNat r) (scNat s) ∧
          res = core.result.Result.Err error.Error.BadSignature) ⦄ := by
  obtain ⟨X, hX, hX0, hn⟩ := p521_fromM_G
  obtain ⟨Y, rfl⟩ := p521_exists_fromM Q hQ
  have hY0 : Y ≠ 0 := by rintro rfl; exact hQ0 rfl
  have hord := p521_addOrderOf Y hY0
  unfold mid.p521.VerifyingKey.raw_ecdsa_verify
  have hlt : ∀ x, x % n521 < n521 := fun x => Nat.mod_lt _ n521_pos
  step with scalar_inv_spec s hs0 hs as ⟨si, hsi, hssi⟩
  step with scalar_as_mont_spec si hsi as ⟨sm, hsm⟩
  step with scalar_as_mont_spec e he as ⟨em, hem⟩
  step with scalar_mont_mul_spec sm em (by rw [hsm]; exact hlt _) (by rw [hem]; exact hlt _) as ⟨s3, hs3⟩
  step as ⟨u1, hu1⟩
  step with scalar_as_mont_spec r hr as ⟨rm, hrm⟩
  step with scalar_mont_mul_spec sm rm (by rw [hsm]; exact hlt _) (by rw [hrm]; exact hlt _) as ⟨s5, hs5⟩
  step as ⟨u2, hu2⟩
  have hodd_spec := odd_multiples_spec _hr key.point Y hord hpt
  step with rind.reuseCache.get_or_build_now_spec
    mid.p521.VerifyingKey.raw_ecdsa_verify.closure.Insts.CoreOpsFunctionFnOnceTupleArrayAffinePoint8
    key.odd_multiples key _ hc.1 _ hodd_spec hodd_spec as ⟨odd, hodd⟩
  step with rind.reuseCache.get_or_build_spec
    mid.p521.VerifyingKey.raw_ecdsa_verify.closure_1.Insts.CoreOpsFunctionFnOnceTupleArrayAffinePoint8
    key.more_odd_multiples odd _ hc.2 _ (WP.spec_bind hodd_spec fun o ho => more_odd_spec _hr Y hord o ho)
    (more_odd_spec _hr Y hord odd hodd) as ⟨more, hmore⟩
  have hs' : (scNat s : ZMod n521) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hs0 hs
  have hsinv : (scNat si : ZMod n521) = (scNat s : ZMod n521)⁻¹ := by
    have := congrArg (fun x : Nat => (x : ZMod n521)) hssi
    simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_one] at this
    exact (inv_eq_of_mul_eq_one_right this).symm
  have hR := RInv_mul
  push_cast at hR
  have hu1v : scNat u1 = ((scNat e : ZMod n521) * (scNat s : ZMod n521)⁻¹).val := by
    apply val_of_eq _ _ (by rw [hu1]; exact hlt _)
    simp only [scNat] at *
    rw [hu1, hs3, hsm, hem]
    push_cast [ZMod.natCast_mod]
    rw [hsinv]
    set t : ZMod n521 := (2 ^ 576 : ZMod n521) * (n521RInv : ZMod n521)
    linear_combination (scNat s : ZMod n521)⁻¹ * (scNat e : ZMod n521) * (t + 1) * hR
  have hu2v : scNat u2 = ((scNat r : ZMod n521) * (scNat s : ZMod n521)⁻¹).val := by
    apply val_of_eq _ _ (by rw [hu2]; exact hlt _)
    simp only [scNat] at *
    rw [hu2, hs5, hsm, hrm]
    push_cast [ZMod.natCast_mod]
    rw [hsinv]
    set t : ZMod n521 := (2 ^ 576 : ZMod n521) * (n521RInv : ZMod n521)
    linear_combination (scNat s : ZMod n521)⁻¹ * (scNat r : ZMod n521) * (t + 1) * hR
  have hmore' : ∀ m, more = some m → OddMultiples Y 17 m := by
    intro m hm
    rcases hmore with h | ⟨m', h, hm'⟩
    · rw [h] at hm; cases hm
    · rw [h] at hm; cases hm; exact hm'
  step with twin_multiply_spec _hr u1 u2 (lt_2_521 _ (by rw [hu1]; exact hlt _))
    (lt_2_521 _ (by rw [hu2]; exact hlt _)) X Y hX odd hodd more hmore' as ⟨pt, hpt⟩
  have hT : nist.add p521 (nist.pow p521 p521G ((scNat e : ZMod n521) * (scNat s : ZMod n521)⁻¹).val)
      (nist.pow p521 (nist.fromM Y) ((scNat r : ZMod n521) * (scNat s : ZMod n521)⁻¹).val) =
      twin X Y (scNat u1) (scNat u2) := by
    rw [← hX, nist.pow_fromM, nist.pow_fromM, nist.fromM_add, twin, natCast_zsmul, natCast_zsmul, hu1v, hu2v]
  unfold ecdsaP521Verifies nist.ecdsaVerifies
  rw [hT]
  rcases hT' : twin X Y (scNat u1) (scNat u2) with _ | ⟨x, y⟩
  · rw [hT'] at hpt
    step with is_infinity_spec pt none hpt as ⟨b, hb⟩
    rw [ite_eq_left (hb.mpr trivial)]
    simp only [WP.spec_ok]
    right
    simp
  · rw [hT'] at hpt
    step with is_infinity_spec pt _ hpt as ⟨b, hb⟩
    have hbf : ¬ b = true := fun h => by cases hb.mp h
    rw [ite_eq_right hbf]
    step with x_is_spec _hr pt x y hpt r hr as ⟨b1, hb1⟩
    split
    · rename_i h1
      rw [WP.spec_ok]
      left
      exact ⟨hr0, hr, hs0, hs, hb1.mp h1, rfl⟩
    · rename_i h1
      rw [WP.spec_ok]
      right
      exact ⟨fun h => h1 (hb1.mpr h.2.2.2.2), rfl⟩

/-! ## Verifying keys, `mid::p521::VerifyingKey` -/

/-- An X9.62 key's parse outcome: refused unless an uncompressed point on the
curve, with coordinates below p, and otherwise `good` of what it builds. -/
def x962Outcome {α : Type} (bytes : List U8) (good : α → Prop) (r : core.result.Result α error.Error) :
    Prop :=
  match bytes.head? with
  | none => r = .Err (.KeyRejected .WrongLength)
  | some b0 =>
    if b0 = 4#u8 then
      if bytes.length = 133 then
        if p521OnCurve (some (p521Coords bytes)) then ∃ a, r = .Ok a ∧ good a
        else r = .Err (.KeyRejected .NotOnCurve)
      else r = .Err (.KeyRejected .WrongLength)
    else r = .Err (.KeyRejected .Compressed)

/-- A verifying key for the point `Q`. -/
def VKey (Q : nist.Point) (key : mid.p521.VerifyingKey) : Prop :=
  p521OnCurve Q ∧ Q ≠ none ∧ p521Affine Q key.point.xy.val ∧ Caches key

theorem vk_from_x962_spec (h : Runs) (hheld : Held) (bytes : Slice U8) :
    mid.p521.VerifyingKey.from_x962_uncompressed bytes ⦃ r =>
      x962Outcome bytes.val (VKey (some (p521Coords bytes.val))) r ⦄ := by
  unfold mid.p521.VerifyingKey.from_x962_uncompressed
  rw [hheld]
  simp only [bind_ok]
  step with public_from_x962_spec h bytes as ⟨r, hr⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  unfold x962Outcome
  rcases hb : bytes.val.head? with _ | b0
  · simp only [hb] at hr; subst hr; simp
  · simp only [hb] at hr ⊢
    by_cases h4 : b0 = 4#u8 <;> simp only [h4, ↓reduceIte] at hr ⊢
    · by_cases hl : bytes.length = 133 <;> simp only [hl, ↓reduceIte] at hr ⊢
      · by_cases hon : p521OnCurve (some (p521Coords bytes.val)) <;> simp only [hon, ↓reduceIte] at hr ⊢
        · obtain ⟨pk, rfl, hpk⟩ := hr
          simp only
          obtain ⟨c, hcv, hco⟩ := multiples_cache_new
          rw [hcv]
          simp only [bind_ok, WP.spec_ok]
          exact ⟨_, rfl, hon, by simp, hpk, hco _, hco _⟩
        · subst hr; simp
      · subst hr; simp
    · subst hr; simp

/-! ## The generic ECDSA layer, `high::ecdsa`, at P-521 -/

theorem from_bytes_reduced_spec (h : Runs) (bytes : Slice U8) (hl : bytes.length ≤ 66) :
    mid.p521.Scalar.Insts.RindHighCurveScalar.from_bytes_reduced bytes ⦃ sc =>
      scNat sc = beNat bytes.val % n521 ⦄ := by
  unfold mid.p521.Scalar.Insts.RindHighCurveScalar.from_bytes_reduced mid.p521.Scalar.from_bytes_reduced
  have hlt : beNat bytes.val < 2 ^ 576 := by
    have := beNat_lt bytes.val
    have hl' : bytes.val.length ≤ 66 := hl
    calc beNat bytes.val < 256 ^ bytes.val.length := this
      _ ≤ 256 ^ 66 := Nat.pow_le_pow_right (by norm_num) hl'
      _ < 2 ^ 576 := by norm_num
  step with be_any_size_9_spec bytes as ⟨o, ho⟩
  rw [ite_eq_left hlt] at ho
  obtain ⟨w, rfl, hw⟩ := ho
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with reduce_mod_n_spec h w as ⟨r, hr⟩
  simp only [core.result.Result.unwrap, WP.spec_ok]
  simp only [scNat] at *
  rw [hr, hw]

/-- Signature verification's outcome under the key `Q`, for the message's
digest `dg`: accepted if `sig` is 132 bytes, its halves big-endian r and s,
that verify over the digest's first 66 bytes, and otherwise refused. -/
def ecdsaVerifyOutcome (Q : nist.Point) (dg sig : List U8) (r : core.result.Result Unit error.Error) : Prop :=
  (sig.length = 132 ∧
    ecdsaP521Verifies Q (beNat (dg.take 66) % n521) (beNat (sig.take 66)) (beNat (sig.drop 66)) ∧ r = .Ok ()) ∨
  (¬ (sig.length = 132 ∧
      ecdsaP521Verifies Q (beNat (dg.take 66) % n521) (beNat (sig.take 66)) (beNat (sig.drop 66))) ∧
    r = .Err .BadSignature)

theorem hash_to_scalar_spec (h : Runs) (dg : Slice U8) :
    high.ecdsa.hash_to_scalar P521C dg ⦃ r =>
      ∃ e, r = .Ok e ∧ scNat e = beNat (dg.val.take 66) % n521 ⦄ := by
  unfold high.ecdsa.hash_to_scalar
  simp only [mid.p521.Scalar.Insts.RindHighCurveScalar.LEN_BYTES, mid.p521.Scalar.BYTES, bind_ok]
  apply WP.spec_bind (Pₘ := fun h66 : Slice U8 => h66.val = dg.val.take 66)
  · split
    · step as ⟨h66, hh66, _⟩
      simp [hh66, List.slice]
    · rename_i hle
      simp only [WP.spec_ok]
      rw [List.take_of_length_le]
      have : ¬ dg.length > 66 := by simpa [Slice.len] using hle
      simp only [Slice.length] at this ⊢; omega
  intro h66 hh66
  have hl : h66.length ≤ 66 := by
    simp only [Slice.length, hh66, List.length_take]; omega
  step with from_bytes_reduced_spec h h66 hl as ⟨e, he⟩
  rw [hh66] at he
  exact ⟨e, rfl, he⟩

theorem ecdsa_verify_spec (h : Runs) {H Ctx St : Type}
    (hinst : high.hash.SignatureHash H Ctx St) (key : P521VerifyingKey)
    (Q : nist.Point) (hk : VKey Q key.public_key) (msg sig dg : Slice U8)
    (d : high.digest.Digest) (hd : hinst.HashInst.hash msg = ok d)
    (hdg' : high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg) :
    high.ecdsa.VerifyingKey.verify P521C hinst key msg sig ⦃ r => ecdsaVerifyOutcome Q dg.val sig.val r ⦄ := by
  unfold high.ecdsa.VerifyingKey.verify
  step
  simp only [mid.p521.Scalar.Insts.RindHighCurveScalar.LEN_BYTES, mid.p521.Scalar.BYTES]
  step as ⟨i2, hi2⟩
  unfold ecdsaVerifyOutcome
  by_cases hlen : sig.length = 132
  · have hne : (sig.len != i2) = false := by
      simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; simp [Slice.len, hi2]
      simpa [Slice.length] using hlen
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen, true_and]
    have hsl : sig.val.length = 132 := hlen
    step as ⟨sr, hsr, _⟩
    have hsrv : sr.val = sig.val.take 66 := by rw [hsr]; simp [List.slice]
    unfold mid.p521.Scalar.Insts.RindHighCurveScalar.from_bytes_checked
    step with from_bytes_checked_spec h sr as ⟨rr, hrr⟩
    rw [hsrv] at hrr
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      high.ecdsa.VerifyingKey.verify.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      high.ecdsa.VerifyingKey.verify.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    by_cases hra : 0 < beNat (sig.val.take 66) ∧ beNat (sig.val.take 66) < n521
    · rw [ite_eq_left hra] at hrr
      obtain ⟨scr, rfl, hscr⟩ := hrr
      simp only [bind_ok]
      step as ⟨ss, hss, _⟩
      have hssv : ss.val = sig.val.drop 66 := by simp [hss]
      step with from_bytes_checked_spec h ss as ⟨rs, hrs⟩
      rw [hssv] at hrs
      by_cases hsa : 0 < beNat (sig.val.drop 66) ∧ beNat (sig.val.drop 66) < n521
      · rw [ite_eq_left hsa] at hrs
        obtain ⟨scs, rfl, hscs⟩ := hrs
        simp only [bind_ok]
        rw [hd]
        simp only [bind_ok]
        rw [hdg']
        simp only [bind_ok]
        step with hash_to_scalar_spec h dg as ⟨r4, e, hr4, he⟩
        subst hr4
        simp only [bind_ok, mid.p521.VerifyingKey.Insts.RindHighCurvePublicKeyScalar.raw_ecdsa_verify]
        obtain ⟨hQ, hQ0, hpt, hc⟩ := hk
        apply WP.spec_mono (raw_verify_spec h key.public_key hc Q hQ hQ0 hpt scr scs e
          (by unfold scNat; rw [hscr]; exact hra.1) (by unfold scNat; rw [hscr]; exact hra.2)
          (by unfold scNat; rw [hscs]; exact hsa.1) (by unfold scNat; rw [hscs]; exact hsa.2)
          (by rw [he]; exact Nat.mod_lt _ n521_pos))
        intro r hr
        simp only [scNat] at hr he
        rw [hscr, hscs, he] at hr
        rcases hr with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
        · left; exact ⟨hv, rfl⟩
        · right; exact ⟨hv, rfl⟩
      · rw [ite_eq_right hsa] at hrs
        subst hrs
        simp only [bind_ok, WP.spec_ok]
        right
        exact ⟨fun hv => hsa ⟨hv.2.2.1, hv.2.2.2.1⟩, trivial⟩
    · rw [ite_eq_right hra] at hrr
      subst hrr
      simp only [bind_tc_ok, bind_ok, WP.spec_ok]
      right
      exact ⟨fun hv => hra ⟨hv.1, hv.2.1⟩, rfl⟩
  · have hne : (sig.len != i2) = true := by
      simp only [bne_iff_ne, ne_eq]; intro he; apply hlen
      have := congrArg UScalar.val he; simp [Slice.len, hi2] at this; simpa [Slice.length] using this
    simp only [hne, ↓reduceIte, WP.spec_ok, hlen, false_and, not_false_eq_true, true_and, or_true]

/-- `ecdsa::VerifyingKey::from_x962_uncompressed` at P-521. -/
theorem ecdsa_vk_from_x962_spec (h : Runs) (hheld : Held) (bytes : Slice U8) :
    high.ecdsa.VerifyingKey.from_x962_uncompressed P521C bytes ⦃ r =>
      x962Outcome bytes.val (fun key => VKey (some (p521Coords bytes.val)) key.public_key) r ⦄ := by
  unfold high.ecdsa.VerifyingKey.from_x962_uncompressed
  step
  simp only [P521C, mid.p521.VerifyingKey.Insts.RindHighCurvePublicKeyScalar,
    mid.p521.VerifyingKey.Insts.RindHighCurvePublicKeyScalar.from_x962_uncompressed]
  step with vk_from_x962_spec h hheld bytes as ⟨r, hr⟩
  simp only [core.result.Result.map,
    high.ecdsa.VerifyingKey.from_x962_uncompressed.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_PublicKeyVerifyingKey.call_once]
  unfold x962Outcome at hr ⊢
  rcases hb : bytes.val.head? with _ | b0
  · simp only [hb] at hr; subst hr; simp
  · simp only [hb] at hr ⊢
    split_ifs at hr ⊢
    · obtain ⟨k, rfl, hk⟩ := hr; simp [hk]
    all_goals (subst hr; simp)

/-! ## Signing's r, `StaticPrivateKey::public_key_x_scalar` -/

theorem x_scalar_spec (k : mid.p521.StaticPrivateKey) (h : Runs) (hk : scNat k.scalar < n521) (x y : Nat)
    (hq : p521Pow p521G (scNat k.scalar) = some (x, y)) (hc : p521OnCurve (some (x, y))) :
    mid.p521.StaticPrivateKey.public_key_x_scalar k ⦃ r => scNat r = x % n521 ⦄ := by
  unfold mid.p521.StaticPrivateKey.public_key_x_scalar mid.p521.AffinePoint.x_scalar
  step with new_secret_spec h
  step with public_point_spec h k x y hk hq hc as ⟨pt, hpx, hpy, hpx', hpy'⟩
  step with point_x_spec pt as ⟨fe, hfe⟩
  step with reduce_mod_n_spec h fe as ⟨r, hr⟩
  simp only [scNat] at *
  rw [hr, show wordsNat fe.val = feNat fe from rfl, hfe, hpx']

theorem scalar_is_zero_spec (a : mid.p521.Scalar) :
    mid.p521.Scalar.is_zero a ⦃ b => b ↔ scNat a = 0 ⦄ := by
  unfold mid.p521.Scalar.is_zero mid.p521.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step with private_eq_spec as ⟨b, hb⟩
  have : wordsNat (Array.repeat 9#usize core.default.DefaultU64.default).val = 0 := by
    simp [wordsNat, Array.repeat, Nat.ofDigits, core.default.DefaultU64.default]
  rw [hb, this]
  simp [scNat]

/-- A generated key is in [1, n), and generation refuses only with `RngFailed`. -/
def Keygen (res : core.result.Result mid.p521.PrivateKey error.Error) : Prop :=
  (∀ k, res = .Ok k → 0 < wordsNat k.scalar.val ∧ wordsNat k.scalar.val < n521) ∧
    ∀ e, res = .Err e → e = .RngFailed

theorem generate_from_loop_spec (h : Runs) {T : Type} (inst : mid.rng.RandomSource T) (hd : Draws inst)
    (n : Nat) (rng : T) : mid.p521.PrivateKey.generate_from_loop inst n rng ⦃ res => Keygen res.1 ⦄ := by
  induction n generalizing rng with
  | zero => simp [mid.p521.PrivateKey.generate_from_loop, Keygen]
  | succ n ih =>
    simp only [mid.p521.PrivateKey.generate_from_loop, Array.to_slice_mut, lift, bind_ok]
    apply WP.spec_bind (hd rng _)
    rintro ⟨r1, rng1, s1⟩ hr1
    rcases r1 with _ | e
    · step with from_draw_spec h _ as ⟨p, hp⟩
      split_ifs at hp with hin
      · obtain ⟨k, rfl, hk⟩ := hp
        show (ok (core.result.Result.Ok k, rng1) : Result _) ⦃ res => Keygen res.1 ⦄
        simp only [WP.spec_ok, Keygen]
        refine ⟨fun k' hk' => ?_, fun e h => nomatch h⟩
        cases hk'
        rw [hk]; exact hin
      · subst hp
        exact ih rng1
    · show (ok (core.result.Result.Err e, rng1) : Result _) ⦃ res => Keygen res.1 ⦄
      simp only [WP.spec_ok, Keygen]
      exact ⟨fun k h => (nomatch h), fun e' h => by cases h; exact hr1 e rfl⟩

/-- `p521::StaticPrivateKey::generate`, P-521's `generate_random_key`. -/
theorem static_generate_spec (h : Runs) {T : Type} (inst : mid.rng.RandomSource T) (hd : Draws inst)
    (rng : T) : mid.p521.StaticPrivateKey.generate inst rng ⦃ res => Keygen res.1 ⦄ := by
  unfold mid.p521.StaticPrivateKey.generate
  exact generate_from_loop_spec h inst hd 64 rng

/-- The nonce loop: if it returns a signature, it is (r, s) for some nonce in
[1, n), with neither zero. -/
theorem sign_nonces_spec (h : Runs) {T : Type}
    (inst : mid.rng.RandomSource T) (hdr : Draws inst) (key : P521SigningKey)
    (hd : scNat key.private_key.scalar < n521)
    (e : mid.p521.Scalar) (he : scNat e < n521) (rng : T) :
    high.ecdsa.SigningKey.sign_with_nonces_loop P521C inst key e rng ⦃ res =>
      (∀ rs, res.1 = .Ok rs → ∃ k, 0 < k ∧ k < n521 ∧
        ecdsaP521Sign (scNat key.private_key.scalar) k (scNat e) = some (scNat rs.1, scNat rs.2) ∧
        scNat rs.1 ≠ 0 ∧ scNat rs.2 ≠ 0) ∧ ∀ err, res.1 = .Err err → err = .RngFailed ⦄div := by
  unfold high.ecdsa.SigningKey.sign_with_nonces_loop
  revert rng
  dspec_induction loop
  intros loop' ih x
  simp only
  unfold high.ecdsa.SigningKey.sign_with_nonces_loop.body
  simp only [
    mid.p521.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.public_key_x_scalar,
    mid.p521.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.raw_ecdsa_sign,
    mid.p521.Scalar.Insts.RindHighCurveScalar.is_zero]
  step with static_generate_spec h inst hdr x as ⟨res, hres⟩
  obtain ⟨hok, herr⟩ := hres
  obtain ⟨rr, nx⟩ := res
  simp only at hok herr ⊢
  rcases rr with k | err
  · obtain ⟨hk0, hk⟩ := hok k rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨x, y, hq, hc⟩ := p521_g_mult _ hk0 hk
    step with x_scalar_spec k h hk x y hq hc as ⟨r1, hr1⟩
    step with scalar_is_zero_spec as ⟨b, hb⟩
    split
    · simp only [bind_ok]
      exact ih nx
    · rename_i hbf
      have hr0 : scNat r1 ≠ 0 := fun h0 => hbf (hb.mpr h0)
      step with raw_ecdsa_sign_spec key.private_key k e r1 hd hk0 hk he (by rw [hr1]; exact Nat.mod_lt _ n521_pos)
        as ⟨s1, hs1⟩
      step with scalar_is_zero_spec as ⟨b1, hb1⟩
      split
      · simp only [bind_ok]
        exact ih nx
      · rename_i hb1f
        have hs0 : scNat s1 ≠ 0 := fun h0 => hb1f (hb1.mpr h0)
        simp only [bind_ok, WP.dspec_ok]
        refine ⟨fun rs hrs => ?_, fun err h => by cases h⟩
        cases hrs
        refine ⟨scNat k.scalar, hk0, hk, ?_, hr0, hs0⟩
        simp only [ecdsaP521Sign, nist.ecdsaSign, hq, hr1, hs1]
  · simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.dspec_ok]
    refine ⟨(fun rs h => nomatch h), fun e2 h => ?_⟩
    simp only [core.convert.FromSame.from, core.result.Result.Err.injEq] at h
    rw [← h]; exact herr err rfl

theorem scalar_as_bytes_spec (sc : mid.p521.Scalar) (hsc : scNat sc < n521) :
    mid.p521.Scalar.as_bytes sc ⦃ b => beNat b.val = scNat sc ⦄ := by
  unfold mid.p521.Scalar.as_bytes
  simp only [mid.p521.Scalar.BYTES, Array.index_SliceIndexRangeFromUsizeSlice]
  step with u64x9_to_be_spec as ⟨a, ha⟩
  have hal : a.val.length = 72 := a.property
  step as ⟨i, hi⟩
  step as ⟨s, hs, hsl⟩
  step with core.array.TryFromArrayCopySlice.try_from.step 66#usize core.marker.CopyU8 s as ⟨r, hr⟩
  rcases r with b | e
  · obtain ⟨hb, -⟩ := hr
    simp only [core.result.Result.unwrap, WP.spec_ok]
    have hlt : beNat a.val < 256 ^ (a.val.length - i.val) := by
      rw [ha, hal, hi]
      exact lt_of_lt_of_le hsc (by simp only [n521]; decide)
    rw [hb, hs, Array.val_to_slice, beNat_drop_of_lt _ _ (by simp [hi, hal]) hlt, ha]
  · exact absurd (by simp [hsl, hi, hal]) hr

theorem write_bytes_spec (sc : mid.p521.Scalar) (hsc : scNat sc < n521) (target : Slice U8)
    (hl : target.length = 66) :
    mid.p521.Scalar.Insts.RindHighCurveScalar.write_bytes sc target ⦃ r =>
      r.length = 66 ∧ beNat r.val = scNat sc ⦄ := by
  unfold mid.p521.Scalar.Insts.RindHighCurveScalar.write_bytes
  step with scalar_as_bytes_spec sc hsc as ⟨a, ha⟩
  step as ⟨sl, hsl⟩
  step as ⟨r, hr⟩
  refine ⟨by simp [Slice.length, hr, hsl], ?_⟩
  rw [hr, hsl, Array.val_to_slice, ha]

theorem encode_spec (k : mid.p521.StaticPrivateKey) (hk : scNat k.scalar < n521) (out : Slice U8)
    (hl : 66 ≤ out.length) :
    mid.p521.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.encode k out ⦃ r =>
      ∃ sl, r.1 = .Ok sl ⦄ := by
  unfold mid.p521.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.encode
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get_mut,
    mid.p521.Scalar.BYTES]
  rw [ite_eq_left (by simp; omega)]
  simp only [bind_ok, mid.p521.StaticPrivateKey.secret_bytes, mid.p521.PrivateKey.secret_bytes]
  step with scalar_as_bytes_spec k.scalar hk
  step*

/-- An ECDSA signature's outcome, for private key `d` and the hash's integer
`e`: 132 bytes at the start of the output, the big-endian r and s of some
nonce in [1, n), neither zero; refused if the output is short, a nonce draw
fails, or none of a nonce's 64 draws is in [1, n). -/
def ecdsaSignOutcome (d e : Nat) (outLen : Nat)
    (r : core.result.Result (Slice U8) error.Error × Slice U8) : Prop :=
  (∀ out, r.1 = .Ok out → out.length = 132 ∧ r.2.length = outLen ∧ r.2.val.take 132 = out.val ∧
    ∃ k, 0 < k ∧ k < n521 ∧
    ecdsaP521Sign d k e = some (beNat (out.val.take 66), beNat (out.val.drop 66)) ∧
    beNat (out.val.take 66) ≠ 0 ∧ beNat (out.val.drop 66) ≠ 0) ∧
  ∀ err, r.1 = .Err err → (outLen < 132 ∧ err = .WrongLength) ∨ err = .RngFailed

theorem p521c_len : P521C.ScalarInst.LEN_BYTES = ok 66#usize := by
  simp only [mid.p521.Scalar.Insts.RindHighCurveScalar.LEN_BYTES, mid.p521.Scalar.BYTES]

theorem get_mut_rangeTo (s : Slice U8) (r : core.ops.range.RangeTo Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s r =
      core.slice.index.SliceIndexRangeToUsizeSlice.get_mut r s := rfl

theorem rfc6979_spec (h : Runs) (hdrbg : Drbg) {H Ctx St : Type}
    (hinst : high.hash.Hash H Ctx St) (key : P521SigningKey)
    (hd : scNat key.private_key.scalar < n521)
    (msg random sig dg : Slice U8) (d : high.digest.Digest) (hhash : hinst.hash msg = ok d)
    (hdg' : high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg) :
    high.ecdsa.SigningKey.rfc6979_sign_with_random P521C hinst key msg random sig ⦃ r =>
      ecdsaSignOutcome (scNat key.private_key.scalar) (beNat (dg.val.take 66) % n521) sig.length r ⦄div := by
  unfold high.ecdsa.SigningKey.rfc6979_sign_with_random
  rw [p521c_len]
  simp only [bind_ok]
  step as ⟨i1, hi1⟩
  rw [get_mut_rangeTo]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.get_mut
  have hsl' : sig.val.length = sig.length := rfl
  by_cases hlen : 132 ≤ sig.length
  swap
  · rw [ite_eq_right (by rw [hi1]; simp; omega)]
    simp only [uncurry, bind_ok, WP.dspec_ok, ecdsaSignOutcome]
    refine ⟨(fun out h => nomatch h), fun err h => ?_⟩
    cases h; left; exact ⟨by omega, rfl⟩
  rw [ite_eq_left (by rw [hi1]; simp; omega)]
  simp only [uncurry, bind_ok]
  rw [hhash]
  simp only [bind_ok]
  step as ⟨s, back, hs, hback⟩
  step with encode_spec key.private_key hd s (by simp [Slice.length, hs, Array.repeat]) as ⟨er, eb, sl, hsl⟩
  rw [hsl]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [hdg']
  simp only [bind_ok]
  step with hash_to_scalar_spec h dg as ⟨r1, e, hr1, he⟩
  subst hr1
  have he' : scNat e < n521 := by rw [he]; exact Nat.mod_lt _ n521_pos
  simp only [bind_ok]
  step as ⟨s2, back2, hs2, hs2l, hback2⟩
  step with write_bytes_spec e he' s2 (by simp [Slice.length, hs2, Array.repeat, List.slice]) as ⟨s3, hs3l, hs3⟩
  step as ⟨s4, hs4, hs4l⟩
  obtain ⟨g, hg⟩ := hdrbg.seeds hinst sl s4 random
  rw [hg]
  simp only [bind_ok, high.ecdsa.SigningKey.sign_with_nonces]
  apply WP.dspec_bind (sign_nonces_spec h _ (hdrbg.draws_spec hinst) key hd e he' g)
  rintro ⟨r2, g2⟩ ⟨hr2ok, hr2err⟩
  simp only at hr2ok hr2err
  simp only [uncurry]
  rcases r2 with ⟨rr, ss⟩ | err
  · obtain ⟨k, hk0, hk, hsign, hr0, hs0⟩ := hr2ok _ rfl
    have hrr : scNat rr < n521 := by
      simp only [ecdsaP521Sign, nist.ecdsaSign] at hsign
      split at hsign
      · simp only [Option.some.injEq, Prod.mk.injEq] at hsign
        rw [← hsign.1]; exact Nat.mod_lt _ n521_pos
      · cases hsign
    have hss : scNat ss < n521 := by
      simp only [ecdsaP521Sign, nist.ecdsaSign] at hsign
      split at hsign
      · simp only [Option.some.injEq, Prod.mk.injEq] at hsign
        rw [← hsign.2]; exact ZMod.val_lt _
      · cases hsign
    simp only [bind_ok]
    step as ⟨s6, back6, hs6, hs6l, hback6⟩
    step with write_bytes_spec rr hrr s6 (by rw [hs6l]) as ⟨s7, hs7l, hs7⟩
    set O := List.slice 0 i1.val sig.val with hOdef
    have hOl : O.length = 132 := by simp [hOdef, List.slice, hi1]; omega
    have h6 : (back6 s7).val = s7.val ++ O.drop 66 := by
      rw [hback6, Slice.from_val]
      have := setSlice!_append [] (O.take 66) (O.drop 66) s7.val (by simp [Slice.length] at hs7l; simp [hs7l, hOl])
      simp only [List.nil_append, List.take_append_drop, List.length_nil] at this
      rw [← this]
    have hs7l' : s7.val.length = 66 := hs7l
    have hb6l : (back6 s7).val.length = 132 := by simp [h6, hs7l', hOl]
    step as ⟨s8, back8, hs8, hs8l, hback8⟩
    have hs8v : s8.length = 66 := by rw [hs8l]; simp only [Slice.length, hb6l]
    step with write_bytes_spec ss hss s8 hs8v as ⟨s9, hs9l, hs9⟩
    have h8 : (back8 s9).val = s7.val ++ s9.val := by
      rw [hback8, h6]
      have := setSlice!_append s7.val (O.drop 66) [] s9.val (by simp [Slice.length] at hs9l; simp [hs9l, hOl])
      simp only [List.append_nil, hs7l'] at this
      exact this
    step as ⟨i2, hi2⟩
    step as ⟨s10, hs10, hs10l⟩
    simp only [WP.dspec_ok, ecdsaSignOutcome]
    have hs9l' : s9.val.length = 66 := hs9l
    have hv : s10.val = s7.val ++ s9.val := by
      rw [hs10, h8, hi2]; simp [List.slice, hs7l', hs9l']
    refine ⟨fun out hout => ?_, fun err h => nomatch h⟩
    cases hout
    have hb8 : (back8 s9).val.length = 132 := by simp [h8, hs7l', hs9l']
    have hb8l : (back8 s9).length = i1.val := by simp only [Slice.length, hb8, hi1]
    refine ⟨by simp [Slice.length, hv, hs7l', hs9l'], ?_, ?_, k, hk0, hk, ?_⟩
    · simp only [hb8l, ↓reduceDIte]
      simp [Slice.length]
    · simp only [hb8l, ↓reduceDIte, Slice.from_val]
      have := take_setSlice! sig.val (back8 s9).val 0 (by omega)
      simp only [zero_add, hb8, List.take_zero, List.nil_append] at this
      rw [this, hv, h8]
    rw [hv, List.take_left' hs7l', List.drop_left' hs7l', hs7, hs9, ← he]
    exact ⟨hsign, hr0, hs0⟩
  · simp only [bind_tc_ok, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.dspec_ok, ecdsaSignOutcome]
    refine ⟨(fun out h => nomatch h), fun e2 h => ?_⟩
    cases h; right; exact hr2err _ rfl

/-- `ecdsa::SigningKey::sign` at P-521. -/
theorem ecdsa_sign_spec (h : Runs) (hdrbg : Drbg) (hfill : Fills)
    {H Ctx St : Type} (hinst : high.hash.SignatureHash H Ctx St) (key : P521SigningKey)
    (hd : scNat key.private_key.scalar < n521)
    (msg sig dg : Slice U8) (d : high.digest.Digest) (hhash : hinst.HashInst.hash msg = ok d)
    (hdg' : high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg) :
    high.ecdsa.SigningKey.sign P521C hinst key msg sig ⦃ r =>
      ecdsaSignOutcome (scNat key.private_key.scalar) (beNat (dg.val.take 66) % n521) sig.length r ⦄div := by
  unfold high.ecdsa.SigningKey.sign mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  step with new_secret_spec h
  step as ⟨rs, back, hrs, hback⟩
  obtain ⟨⟨fr, fs⟩, hf⟩ := hfill rs
  rw [hf]
  simp only [bind_ok, uncurry]
  rcases fr with _ | ferr
  · simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨rnd, hrnd⟩
    exact rfc6979_spec h hdrbg hinst.HashInst key hd msg rnd sig dg d hhash hdg'
  · simp only [core.result.Result.map_err, bind_tc_ok, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ecdsaSignOutcome]
    simp

end P521

end rind.x86_64
