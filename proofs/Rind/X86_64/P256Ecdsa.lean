module
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.P256
public import Rind.X86_64.Rng
public import Rind.X86_64.EcdsaDispatch
public import Rind.P256Multiples
public import Rind.P256Booth
public import Rind.ReuseCache
import all Rind.ReuseCache
import all Rind.ReuseCache.TypesExternal
public import Rind.X86_64.Naf
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist
open rind.x86_64.Naf (nafVal nafDigit nafVal_drop naf_spec)

/-!
# P-256 ECDSA, through rind's signature API

The one-shot twin multiplication uses the generator table's first row.
A reused key's four slices share a chain of 64 doublings and add the
generator term from the whole table, with one signed digit per row.
`admin/prove` shares this proof across targets, substituting the low-level
scalar and point contracts of the generic backend on ARMv7.
-/

set_option exponentiation.threshold 400

namespace rind.x86_64

namespace P256

-- BEGIN assembly
/-! ## Scalars mod n, `mid::p256::Scalar` -/

/-- HOL Light's `inverse_mod n_256 (2 EXP 256)`. -/
def n256RInv : Nat :=
  43790243014242295660885426880012836369732278457577312309071968676491870960761

theorem n256RInv_spec : 2 ^ 256 * n256RInv % n256 = 1 % n256 := by
  simp only [n256RInv, n256]; decide

theorem n256_lt : n256 < 2 ^ 256 := by unfold n256; decide

theorem n256_odd : n256 % 2 = 1 := by unfold n256; decide

theorem CURVE_ORDER_val : wordsNat mid.p256.CURVE_ORDER.val = n256 := by
  simp only [mid.p256.CURVE_ORDER, Array.make, wordsNat, n256]; decide

/-- `CURVE_ORDER_MM`, 2⁵¹² mod n, the Montgomery form of 2²⁵⁶. -/
def n256MM : Nat := 46533765739406314298121036767150998762426774378559716911348521029833835802274

theorem n256MM_spec : n256MM < n256 ∧ n256RInv * n256MM % n256 = 2 ^ 256 % n256 := by
  unfold n256MM n256RInv n256; decide

theorem CURVE_ORDER_MM_val : wordsNat mid.p256.CURVE_ORDER_MM.val = n256MM := by
  simp only [mid.p256.CURVE_ORDER_MM, Array.make, wordsNat, n256MM]; decide

/-- The number a scalar's limbs encode. -/
abbrev scNat (s : mid.p256.Scalar) : Nat := wordsNat s.val

theorem repeat_length4 : (Array.repeat 4#usize core.default.DefaultU64.default).val.length = 4 := by
  simp [Array.repeat]

/-- A result written through a scalar's slice is the scalar with its limbs. -/
theorem from_slice4 (s s4 : Slice U64) (hs : s.val = (Array.repeat 4#usize core.default.DefaultU64.default).val)
    (h : s4.length = s.length) :
    ((Array.repeat 4#usize core.default.DefaultU64.default).from_slice s4).val = s4.val := by
  apply Array.from_slice_val
  rw [show s4.val.length = s4.length from rfl, h, Slice.length, hs, repeat_length4]; rfl

theorem slice_length4 (s : Slice U64) (hs : s.val = (Array.repeat 4#usize core.default.DefaultU64.default).val) :
    s.length = 4 := by
  rw [Slice.length, hs, repeat_length4]

theorem mul_lt_mont (a b : Nat) (ha : a < n256) (hb : b < n256) : a * b ≤ 2 ^ 256 * n256 :=
  le_of_lt (lt_of_lt_of_le (Nat.mul_lt_mul'' ha hb) (Nat.mul_le_mul_right _ (le_of_lt n256_lt)))

@[step]
theorem scalar_mont_mul_spec (a b : mid.p256.Scalar) (ha : scNat a < n256) (hb : scNat b < n256) :
    mid.p256.Scalar.mont_mul a b ⦃ r => scNat r = n256RInv * scNat a * scNat b % n256 ⦄ := by
  unfold mid.p256.Scalar.mont_mul mid.p256.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*
  rw [to_slice_mut_back_post, scNat, from_slice4 s s4 s_post s4_post]
  rw [slice_length4 s s_post, s1_post, s2_post, s3_post] at s4_post1
  simp only [Array.val_to_slice, CURVE_ORDER_val] at s4_post1
  exact s4_post1 n256_odd (mul_lt_mont _ _ ha hb) n256RInv n256RInv_spec

@[step]
theorem scalar_as_mont_spec (a : mid.p256.Scalar) (ha : scNat a < n256) :
    mid.p256.Scalar.as_mont a ⦃ r => scNat r = 2 ^ 256 * scNat a % n256 ⦄ := by
  unfold mid.p256.Scalar.as_mont mid.p256.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*
  rw [to_slice_mut_back_post, scNat, from_slice4 s s4 s_post s4_post]
  rw [slice_length4 s s_post, s1_post, s2_post, s3_post] at s4_post1
  simp only [Array.val_to_slice, CURVE_ORDER_val, CURVE_ORDER_MM_val] at s4_post1
  rw [s4_post1 n256_odd (mul_lt_mont _ _ ha n256MM_spec.1) n256RInv n256RInv_spec,
    show n256RInv * wordsNat a.val * n256MM = wordsNat a.val * (n256RInv * n256MM) by ring,
    Nat.mul_mod, n256MM_spec.2, ← Nat.mul_mod, Nat.mul_comm (wordsNat a.val)]

@[step]
theorem scalar_demont_spec (a : mid.p256.Scalar) (_ha : scNat a < n256) :
    mid.p256.Scalar.demont a ⦃ r => scNat r = n256RInv * scNat a % n256 ⦄ := by
  unfold mid.p256.Scalar.demont mid.p256.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*
  rw [to_slice_mut_back_post, scNat, from_slice4 s s3 s_post s3_post]
  rw [slice_length4 s s_post, s1_post, s2_post] at s3_post1
  simp only [Array.val_to_slice, CURVE_ORDER_val] at s3_post1
  exact s3_post1 n256_odd n256RInv n256RInv_spec

@[step]
theorem scalar_add_spec (a b : mid.p256.Scalar) (ha : scNat a < n256) (hb : scNat b < n256) :
    mid.p256.Scalar.add a b ⦃ r => scNat r = (scNat a + scNat b) % n256 ⦄ := by
  unfold mid.p256.Scalar.add mid.p256.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*
  · simpa [s1_post, s3_post, CURVE_ORDER_val] using ha
  · simpa [s2_post, s3_post, CURVE_ORDER_val] using hb
  · rw [to_slice_mut_back_post, scNat, from_slice4 s s4 s_post s4_post]
    simpa [s1_post, s2_post, s3_post, CURVE_ORDER_val] using s4_post1

@[step]
theorem scalar_inv_spec (a : mid.p256.Scalar) (ha0 : 0 < scNat a) (ha : scNat a < n256) :
    mid.p256.Scalar.inv a ⦃ r => scNat r < n256 ∧ scNat a * scNat r % n256 = 1 ⦄ := by
  unfold mid.p256.Scalar.inv mid.p256.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*
  rw [to_slice_mut_back_post, scNat, from_slice4 s s4 s_post s4_post]
  rw [s1_post, s2_post] at s4_post1
  simp only [Array.val_to_slice, CURVE_ORDER_val] at s4_post1
  exact s4_post1 ((prime_n256.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha0 ha)).symm)
    n256_odd (by unfold n256; decide)

-- END assembly
instance : Fact (Nat.Prime n256) := ⟨prime_n256⟩

theorem n256_pos : 0 < n256 := prime_n256.pos

/-- A number below n is the value of its residue. -/
theorem val_of_eq (x : Nat) (z : ZMod n256) (hx : x < n256) (h : (x : ZMod n256) = z) : x = z.val := by
  rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hx]

theorem RInv_mul : ((2 ^ 256 : Nat) : ZMod n256) * (n256RInv : ZMod n256) = 1 := by
  have := congrArg (fun x : Nat => (x : ZMod n256)) n256RInv_spec
  simpa [Nat.cast_mul] using this

/-- `raw_ecdsa_sign`: (e + rd)/k mod n. -/
theorem raw_ecdsa_sign_spec (d k : mid.p256.StaticPrivateKey) (e r : mid.p256.Scalar)
    (hd : scNat d.scalar < n256) (hk0 : 0 < scNat k.scalar) (hk : scNat k.scalar < n256)
    (he : scNat e < n256) (hr : scNat r < n256) :
    mid.p256.StaticPrivateKey.raw_ecdsa_sign d k e r ⦃ s =>
      scNat s = (((scNat e + scNat r * scNat d.scalar : Nat) : ZMod n256) *
        (scNat k.scalar : ZMod n256)⁻¹).val ⦄ := by
  unfold mid.p256.StaticPrivateKey.raw_ecdsa_sign low.ct.into_public
  have hlt : ∀ x, x % n256 < n256 := fun x => Nat.mod_lt _ n256_pos
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with scalar_mont_mul_spec a b (by rw [ha]; exact hlt _) (by rw [hb]; exact hlt _) as ⟨c, hc⟩
  step with scalar_demont_spec c (by rw [hc]; exact hlt _) as ⟨c1, hc1⟩
  step with scalar_add_spec c1 e (by rw [hc1]; exact hlt _) he as ⟨c2, hc2⟩
  step with scalar_as_mont_spec c2 (by rw [hc2]; exact hlt _) as ⟨l, hl⟩
  step with scalar_inv_spec k.scalar hk0 hk as ⟨ki, hki, hkk⟩
  step with scalar_mont_mul_spec ki l hki (by rw [hl]; exact hlt _) as ⟨s6, hs6⟩
  apply val_of_eq _ _ (by rw [hs6]; exact hlt _)
  have hk' : (scNat k.scalar : ZMod n256) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hk0 hk
  have hkk' : (scNat k.scalar : ZMod n256) * (scNat ki : ZMod n256) = 1 := by
    have := congrArg (fun x : Nat => (x : ZMod n256)) hkk
    simpa [Nat.cast_mul] using this
  have hkinv : (scNat ki : ZMod n256) = (scNat k.scalar : ZMod n256)⁻¹ := by
    exact (inv_eq_of_mul_eq_one_right hkk').symm
  simp only [scNat] at *
  rw [hs6, hl, hc2, hc1, hc, ha, hb]
  push_cast [ZMod.natCast_mod]
  rw [hkinv]
  have hR := RInv_mul
  push_cast at hR
  set t : ZMod n256 := (2 ^ 256 : ZMod n256) * (n256RInv : ZMod n256)
  linear_combination (scNat k.scalar : ZMod n256)⁻¹ *
    ((t ^ 2 + t + 1) * (scNat d.scalar : ZMod n256) * (scNat r : ZMod n256) + (scNat e : ZMod n256)) * hR

/-! ## Field elements, `mid::p256::FieldElement` -/

@[step]
theorem array_eq_spec (a b : Std.Array U64 4#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b ⦃ r => r ↔ a.val = b.val ⦄ := by
  have : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.val_to_slice]
  rw [this]
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ (fun x y => by simp [liftFun2]))
  intro r hr
  rw [hr, Slice.eq_iff, Array.val_to_slice, Array.val_to_slice]

theorem wordsNat_inj4 (a b : List U64) (ha : a.length = 4) (hb : b.length = 4)
    (h : wordsNat a = wordsNat b) : a = b := by
  match a, ha, b, hb with
  | [a0, a1, a2, a3], _, [b0, b1, b2, b3], _ =>
    have := a0.hBounds; have := a1.hBounds; have := a2.hBounds; have := a3.hBounds
    have := b0.hBounds; have := b1.hBounds; have := b2.hBounds; have := b3.hBounds
    simp only [UScalarTy.numBits] at *
    simp only [wordsNat, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil] at h
    have e0 : a0.val = b0.val := by omega
    have e1 : a1.val = b1.val := by omega
    have e2 : a2.val = b2.val := by omega
    have e3 : a3.val = b3.val := by omega
    simp [UScalar.eq_of_val_eq e0, UScalar.eq_of_val_eq e1, UScalar.eq_of_val_eq e2,
      UScalar.eq_of_val_eq e3]

@[step]
theorem fe_public_eq_spec (a b : mid.p256.FieldElement) :
    mid.p256.FieldElement.public_eq a b ⦃ r => r ↔ feNat a = feNat b ⦄ := by
  unfold mid.p256.FieldElement.public_eq
  apply WP.spec_mono (array_eq_spec a b)
  intro r hr
  rw [hr]
  exact ⟨fun h => by simp [feNat, h], fun h => wordsNat_inj4 _ _ a.property b.property h⟩

@[step]
theorem fe_inv_spec (a : mid.p256.FieldElement) :
    mid.p256.FieldElement.inv a ⦃ r => feNat r < p256 ∧
      (feNat a % p256 ≠ 0 → feNat a * feNat r % p256 = 1) ∧ (feNat a % p256 = 0 → feNat r = 0) ⦄ := by
  unfold mid.p256.FieldElement.inv mid.p256.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*

@[step]
theorem fe_negate_spec (a : mid.p256.FieldElement) (ha : feNat a ≤ p256) :
    mid.p256.FieldElement.negate_mod_p a ⦃ r => feNat r = (p256 - feNat a) % p256 ⦄ := by
  unfold mid.p256.FieldElement.negate_mod_p mid.p256.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*

/-- A number's value as a field element in Montgomery form: it times 2⁻²⁵⁶. -/
abbrev dec (x : Nat) : ZMod p256 := (p256RInv : ZMod p256) * x

theorem R_mul_RInv : ((2 ^ 256 : Nat) : ZMod p256) * (p256RInv : ZMod p256) = 1 := by
  have := congrArg (fun n : Nat => (n : ZMod p256)) p256RInv_spec.2
  simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_one] using this

theorem RInv_ne_zero : (p256RInv : ZMod p256) ≠ 0 := fun h => by
  have := R_mul_RInv; rw [h, mul_zero] at this; exact zero_ne_one this

theorem cast_mod_p (x : Nat) : ((x % p256 : Nat) : ZMod p256) = x := ZMod.natCast_mod _ _

/-- Numbers below p are equal when their values are. -/
theorem eq_of_dec (x y : Nat) (hx : x < p256) (hy : y < p256) : x = y ↔ dec x = dec y := by
  constructor
  · intro h; rw [h]
  · intro h
    have h' : (x : ZMod p256) = y := mul_left_cancel₀ RInv_ne_zero h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'
    exact h'

theorem dec_mont_mul (a b : Nat) : dec (p256RInv * a * b % p256) = dec a * dec b := by
  simp only [dec, cast_mod_p, Nat.cast_mul]; ring

theorem dec_mont_sqr (a : Nat) : dec (p256RInv * a ^ 2 % p256) = dec a ^ 2 := by
  simp only [dec, cast_mod_p, Nat.cast_mul, Nat.cast_pow]; ring

theorem val_dec (x : Nat) : p256RInv * x % p256 = (dec x).val := by
  rw [dec, ← Nat.cast_mul, ZMod.val_natCast]

theorem ofJacobian_dec (x y z : Nat) :
    p256OfJacobian (p256RInv * x % p256) (p256RInv * y % p256) (p256RInv * z % p256) =
      if dec z = 0 then none
      else some ((dec x * (dec z ^ 2)⁻¹).val, (dec y * (dec z ^ 3)⁻¹).val) := by
  unfold p256OfJacobian
  simp only [val_dec, ZMod.natCast_val, ZMod.cast_id', id, ZMod.val_eq_zero]

/-- `pt` holds `P` in Jacobian Montgomery form, as the low-level routines read it. -/
def jrep (P : P256Point) (pt : mid.p256.JacobianMontPoint) : Prop :=
  p256Represents P (tripleNat pt.xyz.val)

@[step]
theorem jac_x_spec (pt : mid.p256.JacobianMontPoint) :
    mid.p256.JacobianMontPoint.x pt ⦃ fe => fe.val = (pt.xyz.val.drop 0).take 4 ⦄ := by
  unfold mid.p256.JacobianMontPoint.x
  have hl : (pt.xyz.val).length = 12 := pt.xyz.property
  step*
  · simp [mid.p256.JacobianMontPoint.X]
  · simp [mid.p256.JacobianMontPoint.X]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p256.JacobianMontPoint.X]) r_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    simp [ha, s_post, mid.p256.JacobianMontPoint.X, List.slice]

@[step]
theorem jac_y_spec (pt : mid.p256.JacobianMontPoint) :
    mid.p256.JacobianMontPoint.y pt ⦃ fe => fe.val = (pt.xyz.val.drop 4).take 4 ⦄ := by
  unfold mid.p256.JacobianMontPoint.y
  have hl : (pt.xyz.val).length = 12 := pt.xyz.property
  step*
  · simp [mid.p256.JacobianMontPoint.Y]
  · simp [mid.p256.JacobianMontPoint.Y]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p256.JacobianMontPoint.Y]) r_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    simp [ha, s_post, mid.p256.JacobianMontPoint.Y, List.slice]

@[step]
theorem jac_z_spec (pt : mid.p256.JacobianMontPoint) :
    mid.p256.JacobianMontPoint.z pt ⦃ fe => fe.val = (pt.xyz.val.drop 8).take 4 ⦄ := by
  unfold mid.p256.JacobianMontPoint.z
  have hl : (pt.xyz.val).length = 12 := pt.xyz.property
  step*
  · simp [mid.p256.JacobianMontPoint.Z]
  · simp [mid.p256.JacobianMontPoint.Z]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p256.JacobianMontPoint.Z]) r_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    simp [ha, s_post, mid.p256.JacobianMontPoint.Z, List.slice]

theorem tripleNat_eq (pt : mid.p256.JacobianMontPoint) (fx fy fz : mid.p256.FieldElement)
    (hx : fx.val = (pt.xyz.val.drop 0).take 4) (hy : fy.val = (pt.xyz.val.drop 4).take 4)
    (hz : fz.val = (pt.xyz.val.drop 8).take 4) :
    tripleNat pt.xyz.val = (feNat fx, feNat fy, feNat fz) := by
  simp only [tripleNat, feNat, hx, hy, hz, List.drop_zero]

theorem jrep_iff (P : P256Point) (pt : mid.p256.JacobianMontPoint) (fx fy fz : mid.p256.FieldElement)
    (hx : fx.val = (pt.xyz.val.drop 0).take 4) (hy : fy.val = (pt.xyz.val.drop 4).take 4)
    (hz : fz.val = (pt.xyz.val.drop 8).take 4) :
    jrep P pt ↔ feNat fx < p256 ∧ feNat fy < p256 ∧ feNat fz < p256 ∧
      P = if dec (feNat fz) = 0 then none
        else some ((dec (feNat fx) * (dec (feNat fz) ^ 2)⁻¹).val,
          (dec (feNat fy) * (dec (feNat fz) ^ 3)⁻¹).val) := by
  rw [jrep, tripleNat_eq pt fx fy fz hx hy hz, p256Represents]
  simp only [ofJacobian_dec, eq_comm (a := P)]

@[step]
theorem infinity_spec : mid.p256.JacobianMontPoint.infinity ⦃ pt => jrep none pt ⦄ := by
  unfold mid.p256.JacobianMontPoint.infinity
  simp only [WP.spec_ok, jrep, p256Represents, tripleNat, Array.make]
  refine ⟨by simp [wordsNat, Nat.ofDigits, p256], by simp [wordsNat, Nat.ofDigits, p256],
    by simp [wordsNat, Nat.ofDigits, p256], ?_⟩
  simp [wordsNat, Nat.ofDigits, p256OfJacobian]

@[step]
theorem is_infinity_spec (pt : mid.p256.JacobianMontPoint) (P : P256Point) (h : jrep P pt) :
    mid.p256.JacobianMontPoint.public_is_infinity pt ⦃ b => b ↔ P = none ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_is_infinity mid.p256.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨fz, hfz⟩
  step as ⟨b, hb⟩
  have hz : (tripleNat pt.xyz.val).2.2 = feNat fz := by simp [tripleNat, feNat, hfz]
  obtain ⟨-, -, hzp, hP⟩ := h
  rw [ofJacobian_dec] at hP
  rw [hz] at hzp hP
  have h0 : feNat (Array.repeat 4#usize core.default.DefaultU64.default) = 0 := by
    simp [feNat, wordsNat, Array.repeat, Nat.ofDigits, core.default.DefaultU64.default]
  rw [hb, h0, ← hP]
  constructor
  · intro hz0; rw [hz0]; simp
  · intro hn
    by_contra hz0
    have : dec (feNat fz) ≠ 0 := fun hd => hz0 ((eq_of_dec _ 0 hzp p256_pos).mpr (by rw [hd]; simp))
    simp [this] at hn

theorem from_affine_val (p : mid.p256.AffineMontPoint) :
    mid.p256.JacobianMontPoint.from_affine p ⦃ pt => pt.xyz.val = p.xy.val ++ mid.p256.CURVE_ONE_MONT.val ⦄ := by
  unfold mid.p256.JacobianMontPoint.from_affine core.default.DefaultArray.default
  have hl : (p.xy.val).length = 8 := p.xy.property
  step*
  · simp [mid.p256.JacobianMontPoint.XY]
  · simp [mid.p256.JacobianMontPoint.XY]
  · simp [s_post1, s1_post, mid.p256.JacobianMontPoint.XY, hl]
  · simp [mid.p256.JacobianMontPoint.Z]
  · simp [mid.p256.JacobianMontPoint.Z]
  · simp [s3_post1, s4_post, mid.p256.JacobianMontPoint.Z, mid.p256.CURVE_ONE_MONT, Array.make]
  · rw [s3_post2, s5_post, s4_post, s2_post, s_post2, s1_post]
    simp only [mid.p256.JacobianMontPoint.XY, mid.p256.JacobianMontPoint.Z, Array.val_to_slice]
    generalize p.xy.val = l at hl ⊢
    match l, hl with
    | [a, b, c, d, e, f, g, h], _ =>
      simp [Array.repeat, mid.p256.CURVE_ONE_MONT, Array.make, List.setSlice!]

theorem CURVE_ONE_MONT_val : feNat mid.p256.CURVE_ONE_MONT = 2 ^ 256 % p256 := by
  simp only [feNat, mid.p256.CURVE_ONE_MONT, Array.make, wordsNat, p256]; decide

theorem dec_one : dec (2 ^ 256 % p256) = 1 := by
  rw [dec, cast_mod_p, mul_comm]; exact R_mul_RInv

theorem tripleNat_append (a b : List U64) (ha : a.length = 8) (hb : b.length = 4) :
    tripleNat (a ++ b) = ((pairNat a).1, (pairNat a).2, wordsNat b) := by
  simp [tripleNat, pairNat, List.take_append, List.drop_append, ha, hb, List.take_of_length_le]

/-- A pair of coordinates represents the point their values name. -/
theorem rep2_dec (P : P256Point) (xy : Nat × Nat) (h : p256Represents2 P xy) :
    xy.1 < p256 ∧ xy.2 < p256 ∧ P = some ((dec xy.1).val, (dec xy.2).val) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, by rw [← h3, val_dec, val_dec]⟩

@[step]
theorem from_affine_spec (p : mid.p256.AffineMontPoint) (P : P256Point)
    (h : p256Represents2 P (pairNat p.xy.val)) :
    mid.p256.JacobianMontPoint.from_affine p ⦃ pt => jrep P pt ⦄ := by
  apply WP.spec_mono (from_affine_val p)
  intro pt hpt
  obtain ⟨h1, h2, rfl⟩ := rep2_dec P _ h
  rw [jrep, hpt, tripleNat_append _ _ p.xy.property mid.p256.CURVE_ONE_MONT.property, p256Represents]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [show wordsNat mid.p256.CURVE_ONE_MONT.val = feNat mid.p256.CURVE_ONE_MONT from rfl, CURVE_ONE_MONT_val]
    exact Nat.mod_lt _ p256_pos
  · rw [ofJacobian_dec, show wordsNat mid.p256.CURVE_ONE_MONT.val = feNat mid.p256.CURVE_ONE_MONT from rfl,
      CURVE_ONE_MONT_val, dec_one]
    simp

@[step]
theorem double_spec (_hr : Runs) (pt : mid.p256.JacobianMontPoint) (P : P256Point) (h : jrep P pt) :
    mid.p256.JacobianMontPoint.double pt ⦃ r => jrep (p256Add P P) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.double mid.p256.JacobianMontPoint.zero
-- BEGIN assembly
  step*
  exact a_post P h

-- END assembly
  -- armv7: simp only [bind_ok]
  -- armv7: step with p256_montjdouble_spec _ _ h as ⟨r, hr⟩
  -- armv7: exact hr
/-- `p256_montjmixadd` adds unequal points, and leaves z zero for equal or
opposite ones. -/
theorem add_inplace_affine_full_spec (_hr : Runs) (pt : mid.p256.JacobianMontPoint)
    (p : mid.p256.AffineMontPoint) (P1 P2 : P256Point) (h1 : jrep P1 pt)
    (h2 : p256Represents2 P2 (pairNat p.xy.val)) :
    mid.p256.JacobianMontPoint.add_inplace_affine pt p ⦃ r =>
      (P1 ≠ P2 → jrep (p256Add P1 P2) r) ∧
      (P1 = P2 ∨ P1 = p256Neg P2 → (tripleNat r.xyz.val).2.2 = 0) ⦄ := by
  unfold mid.p256.JacobianMontPoint.add_inplace_affine
-- BEGIN assembly
  step*
  exact a_post P1 P2 h1 h2

-- END assembly
  -- armv7: step as ⟨r, _⟩
  -- armv7: step with p256_montjmixadd_spec r.xyz _ _ h1 h2 as ⟨s, hs, hz⟩
  -- armv7: exact ⟨hs, hz⟩
@[step]
theorem add_inplace_affine_spec (_hr : Runs) (pt : mid.p256.JacobianMontPoint) (p : mid.p256.AffineMontPoint)
    (P1 P2 : P256Point) (h1 : jrep P1 pt) (h2 : p256Represents2 P2 (pairNat p.xy.val)) (hne : P1 ≠ P2) :
    mid.p256.JacobianMontPoint.add_inplace_affine pt p ⦃ r => jrep (p256Add P1 P2) r ⦄ := by
  apply WP.spec_mono (add_inplace_affine_full_spec _hr pt p P1 P2 h1 h2)
  intro r hr
  exact hr.1 hne

@[step]
theorem jac_add_spec (_hr : Runs) (pt q : mid.p256.JacobianMontPoint) (P1 P2 : P256Point) (h1 : jrep P1 pt)
    (h2 : jrep P2 q) (hne : P1 = P2 → P2 = none) :
    mid.p256.JacobianMontPoint.add pt q ⦃ r => jrep (p256Add P1 P2) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.add
-- BEGIN assembly
  step*
  exact a_post P1 P2 h1 h2 hne

-- END assembly
  -- armv7: step as ⟨r, _⟩
  -- armv7: step with p256_montjadd_spec r.xyz _ _ h1 h2 as ⟨s, hs⟩
  -- armv7: exact hs hne
/-- Two points of the curve that sum to infinity are opposite. -/
theorem eq_neg_of_add_none (P Q : P256Point) (hP : p256OnCurve P) (hQ : p256OnCurve Q)
    (h : p256Add P Q = none) : Q = p256Neg P := by
  have hN := p256Neg_onCurve P hP
  calc Q = p256Add (p256Add (p256Neg P) P) Q := by
        rw [p256Laws.mul_comm _ _ hN hP, p256Laws.mul_neg P hP, p256Laws.mul_none Q hQ]
    _ = p256Neg P := by
        rw [p256Laws.mul_assoc _ _ _ hN hP hQ, h, p256Laws.mul_comm (p256Neg P) none hN trivial, p256Laws.mul_none _ hN]

/-- `public_is_infinity` tests z alone, whatever point the coordinates hold. -/
theorem is_infinity_z_spec (pt : mid.p256.JacobianMontPoint) :
    mid.p256.JacobianMontPoint.public_is_infinity pt ⦃ b => b ↔ (tripleNat pt.xyz.val).2.2 = 0 ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_is_infinity mid.p256.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨fz, hfz⟩
  step as ⟨b, hb⟩
  have hz : (tripleNat pt.xyz.val).2.2 = feNat fz := by simp [tripleNat, feNat, hfz]
  have h0 : feNat (Array.repeat 4#usize core.default.DefaultU64.default) = 0 := by
    simp [feNat, wordsNat, Array.repeat, Nat.ofDigits, core.default.DefaultU64.default]
  rw [hb, h0, hz]

theorem dec_lt (x : Nat) : (dec x).val < p256 := ZMod.val_lt _

theorem val_inj (a b : ZMod p256) : a.val = b.val ↔ a = b := ⟨fun h => ZMod.val_injective _ h, fun h => h ▸ rfl⟩

@[step]
theorem add_affine_spec (_hr : Runs) (pt : mid.p256.JacobianMontPoint) (p : mid.p256.AffineMontPoint)
    (P1 P2 : P256Point) (hc1 : p256OnCurve P1) (hc2 : p256OnCurve P2) (h1 : jrep P1 pt)
    (h2 : p256Represents2 P2 (pairNat p.xy.val)) :
    mid.p256.JacobianMontPoint.public_add_affine pt p ⦃ r => jrep (p256Add P1 P2) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_add_affine
  step with is_infinity_spec pt P1 h1 as ⟨b, hb⟩
  split
  · rename_i hbt
    rw [hb.mp hbt]
    step with from_affine_spec p P2 h2 as ⟨r, hr⟩
    rw [p256Laws.mul_none P2 hc2]; exact hr
  · rename_i hbf
    step with add_inplace_affine_full_spec _hr pt p P1 P2 h1 h2 as ⟨s, hsum, hsame⟩
    step with is_infinity_z_spec s as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      -- The sum's z is zero, so the points are equal or their sum is at infinity.
      have hinf : P1 ≠ P2 → p256Add P1 P2 = none := fun hne => by
        obtain ⟨-, -, -, hQ⟩ := hsum hne
        rw [ofJacobian_dec, hb1.mp hb1t] at hQ
        simpa using hQ.symm
      have hP1 : P1 ≠ none := fun h => hbf (hb.mpr h)
      obtain ⟨hpx, hpy, hP2⟩ := rep2_dec P2 _ h2
      have hl : (p.xy.val).length = 8 := p.xy.property
      obtain ⟨hX, hY, hZ, hP1eq⟩ := id h1
      rw [ofJacobian_dec] at hP1eq
      set X := (tripleNat pt.xyz.val).1
      set Y := (tripleNat pt.xyz.val).2.1
      set Z := (tripleNat pt.xyz.val).2.2
      have hZ0 : dec Z ≠ 0 := fun h => hP1 (by rw [← hP1eq, ite_eq_left h])
      rw [ite_eq_right hZ0] at hP1eq
      set px := (pairNat p.xy.val).1
      set py := (pairNat p.xy.val).2
      have hlt : ∀ x, x % p256 < p256 := fun x => Nat.mod_lt _ p256_pos
      -- Equal or opposite, the points share x.
      have hxe : (dec px).val = (dec X * (dec Z ^ 2)⁻¹).val := by
        by_cases hne : P1 = P2
        · rw [← hP1eq, hP2] at hne
          simp only [Option.some.injEq, Prod.mk.injEq] at hne
          exact hne.1.symm
        · have hneg := eq_neg_of_add_none P1 P2 hc1 hc2 (hinf hne)
          rw [← hP1eq, hP2] at hneg
          simp only [p256Neg, nist.neg, Option.some.injEq, Prod.mk.injEq] at hneg
          exact hneg.1
      step as ⟨fz, hfz⟩
      have hfzZ : feNat fz = Z := by simp [Z, tripleNat, feNat, hfz]
      step with mont_sqr_spec _hr fz (by rw [hfzZ]; exact hZ) as ⟨z2, hz2⟩
      step with mont_mul_spec _hr z2 fz (by rw [hz2]; exact hlt _) (by rw [hfzZ]; exact hZ) as ⟨z3, hz3⟩
      step as ⟨fe4, hfe4⟩
      have hfe4y : feNat fe4 = py := by
        simp [py, pairNat, feNat, hfe4, List.take_of_length_le, hl]
      step with mont_mul_spec _hr fe4 z3 (by rw [hfe4y]; exact hpy) (by rw [hz3]; exact hlt _) as ⟨fe6, hfe6⟩
      step as ⟨fe7, hfe7⟩
      have hfe7Y : feNat fe7 = Y := by simp [Y, tripleNat, feNat, hfe7]
      step as ⟨b2, hb2⟩
      have hyeq : b2 ↔ (dec py).val = (dec Y * (dec Z ^ 3)⁻¹).val := by
        rw [hb2, hfe7Y, eq_of_dec _ _ (by rw [hfe6]; exact hlt _) hY, hfe6, dec_mont_mul, hz3,
          dec_mont_mul, hz2, dec_mont_sqr, hfzZ, hfe4y, val_inj,
          eq_mul_inv_iff_mul_eq₀ (pow_ne_zero 3 hZ0)]
        constructor <;> intro h <;> linear_combination h
      split
      · rename_i hb2t
        have heq : P1 = P2 := by rw [← hP1eq, hP2, hxe, hyeq.mp hb2t]
        step with double_spec _hr pt P1 h1 as ⟨r, hr⟩
        rw [← heq]; exact hr
      · rename_i hb2f
        have hne : P1 ≠ P2 := by
          rw [← hP1eq, hP2]
          intro h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact hb2f (hyeq.mpr h.2.symm)
        step as ⟨r, hr⟩
        rw [hinf hne]; exact hr
    · rename_i hb1f
      simp only [WP.spec_ok]
      exact hsum (fun h => hb1f (hb1.mpr (hsame (Or.inl h))))

/-! ## Non-adjacent form, `low::generic::naf::public_naf`, which `Rind.X86_64.Naf` proves -/

@[step]
theorem scalar_naf_spec (W : U32) (hW : W.val = 4 ∨ W.val = 5 ∨ W.val = 6) (s : mid.p256.Scalar) :
    mid.p256.Scalar.public_naf W s ⦃ ds =>
      nafVal ds.val = scNat s ∧ ∀ j < 257, nafDigit (2 ^ (W.val - 1)) (ds.val[j]!).val ⦄ := by
  unfold mid.p256.Scalar.public_naf
  step as ⟨sl, hsl⟩
  step as ⟨s1, back, hs1, hback⟩
  step with naf_spec W (by omega) sl 256 (by rw [hsl]; simp) (by norm_num) (by rw [hsl]; simp) s1
      (by rw [Slice.length, hs1]; exact (Array.repeat 257#usize 0#i8).property) as
    ⟨s2, hl2, hv2, hd2⟩
  have hv : (back s2).val = s2.val := by
    rw [hback]; exact Array.from_slice_val _ _ (by simpa [Slice.length] using hl2)
  rw [hv, hsl] at *
  exact ⟨by simpa [Array.val_to_slice] using hv2, hd2⟩

theorem neg_val (v : ZMod p256) : (p256 - v.val % p256) % p256 = (-v).val := by
  have h := nist.natCast_neg_mod (p := p256) v.val
  rw [ZMod.natCast_val, ZMod.cast_id', id] at h
  rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)]

theorem dec_neg (y : Nat) (hy : y < p256) : dec ((p256 - y) % p256) = -(dec y) := by
  have := nist.natCast_neg_mod (p := p256) y
  rw [Nat.mod_eq_of_lt hy] at this
  simp only [dec]; rw [this]; ring

/-- `negate_y`: the point's opposite, `p256Neg`. -/
@[step]
theorem negate_y_spec (pt : mid.p256.AffineMontPoint) (P : P256Point)
    (h : p256Represents2 P (pairNat pt.xy.val)) :
    mid.p256.AffineMontPoint.negate_y pt ⦃ r => p256Represents2 (p256Neg P) (pairNat r.xy.val) ⦄ := by
  unfold mid.p256.AffineMontPoint.negate_y
  have hl : (pt.xy.val).length = 8 := pt.xy.property
  obtain ⟨hx, hy, rfl⟩ := rep2_dec P _ h
  step as ⟨fy, hfy⟩
  have hfyv : feNat fy = (pairNat pt.xy.val).2 := by
    simp [feNat, hfy, pairNat, List.take_of_length_le, hl]
  step with fe_negate_spec fy (by rw [hfyv]; omega) as ⟨ny, hny⟩
  step*
  · simp [mid.p256.AffineMontPoint.Y]
  · simp [mid.p256.AffineMontPoint.Y]
  · simp [s_post1, s1_post, mid.p256.AffineMontPoint.Y]
  · have hny' : ny.val.length = 4 := ny.property
    have hv : (index_mut_back s2).val = pt.xy.val.take 4 ++ ny.val := by
      rw [s_post2, s2_post, s1_post, Array.val_to_slice]
      simp only [mid.p256.AffineMontPoint.Y]
      generalize pt.xy.val = l at hl ⊢
      match l, hl with
      | [a, b, c, d, e, f, g, h'], _ =>
        generalize ny.val = m at hny' ⊢
        match m, hny' with
        | [a', b', c', d'], _ => simp [List.setSlice!]
    rw [hv, pairNat_append _ _ (by simp [hl]) hny']
    simp only [p256Neg]
    refine ⟨by simpa [pairNat] using hx, ?_, ?_⟩
    · rw [show wordsNat ny.val = feNat ny from rfl, hny]; exact Nat.mod_lt _ p256_pos
    · congr 2
      · rw [val_dec]; rfl
      · rw [show wordsNat ny.val = feNat ny from rfl, hny, hfyv, neg_val]
        dsimp only
        rw [val_dec, dec_neg _ hy]

/-! ## Twin multiplication, `JacobianMontPoint::public_twin_multiply` -/

theorem pairNat_take8 (l : List U64) : pairNat (l.take 8) = pairNat l := by
  simp [pairNat, List.take_take, List.drop_take]

theorem lookup_spec (row : Slice U64) (idx : U8) (h1 : 1 ≤ idx.val)
    (hrow : 8 * idx.val ≤ row.length) :
    mid.p256.AffineMontPoint.public_lookup row idx ⦃ pt =>
      pairNat pt.xy.val = pairNat (row.val.drop (8 * (idx.val - 1))) ⦄ := by
  unfold mid.p256.AffineMontPoint.public_lookup core.slice.Slice.as_chunks
  have h8 : (8#usize).val = 8 := rfl
  simp only [h8, show (8 : Nat) ≠ 0 by norm_num, ↓reduceIte, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hiv : i.val = idx.val := by rw [hi, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac
  step as ⟨a, ha⟩
  · simp only [Slice.length, Slice.from_val, List.length_ofFn] at hrow ⊢; omega
  rw [ha]
  simp only [Slice.from_val, List.getElem_ofFn, Array.from_val, Fin.val_cast, pairNat_take8]
  congr 2; rw [hi1, hiv]; ring

instance : Inhabited mid.p256.AffineMontPoint := ⟨⟨Array.repeat 8#usize 0#u64⟩⟩

/-- `odd` holds Q's odd multiples from `base`: entry i is Q times 2i + base. -/
def OddMultiples (Q : P256Point) (base : Nat) (odd : Std.Array mid.p256.AffineMontPoint 8#usize) : Prop :=
  ∀ i < 8, p256Represents2 (p256Pow Q (2 * i + base)) (pairNat (odd.val[i]!).xy.val)

theorem i8_natAbs (d : I8) (A : Int) (hd : nafDigit A d.val) (hne : d.val ≠ 0) :
    d.val.natAbs % 2 = 1 ∧ d.val.natAbs < A.toNat := by
  rcases hd with h | ⟨h1, h2, h3⟩
  · exact absurd h hne
  · omega

/-- The point a nonzero digit names, as the twin multiplication looks it up. -/
theorem digit_point (P : P256Point) (hP : p256OnCurve P) (d : I8) (pt : mid.p256.AffineMontPoint)
    (hpt : p256Represents2 (p256Pow P d.val.natAbs) (pairNat pt.xy.val)) :
    (if d < 0#i8 then mid.p256.AffineMontPoint.negate_y pt else ok pt) ⦃ r =>
      p256Represents2 (p256ZPow P d.val) (pairNat r.xy.val) ⦄ := by
  split
  · rename_i hneg
    have hneg' : d.val < 0 := by simpa using (IScalar.lt_equiv _ _).mp hneg
    apply WP.spec_mono (negate_y_spec pt _ hpt)
    intro r hr
    rwa [← P256Laws.zpow_natCast, p256Laws.neg_zpow P hP, show -(d.val.natAbs : Int) = d.val by omega] at hr
  · rename_i hpos
    have hpos' : ¬ d.val < 0 := fun h => hpos ((IScalar.lt_equiv _ _).mpr (by simpa using h))
    simp only [WP.spec_ok]
    rwa [← P256Laws.zpow_natCast, show (d.val.natAbs : Int) = d.val by omega] at hpt

theorem twin_loop_spec (_hr : Runs) (Q : P256Point) (hQ : p256OnCurve Q)
    (odd : Std.Array mid.p256.AffineMontPoint 8#usize) (hodd : OddMultiples Q 1 odd)
    (g p : Std.Array I8 257#usize) (hg : ∀ j < 257, nafDigit 32 (g.val[j]!).val)
    (hp : ∀ j < 257, nafDigit 16 (p.val[j]!).val)
    (gm : Slice U64) (hgm : p256GRow gm.val)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hs : iter.iter.start.val = 0)
    (he : iter.iter.end.val ≤ 257) (result : mid.p256.JacobianMontPoint)
    (hres : jrep (twin p256G Q (nafVal (g.val.drop iter.iter.end.val)) (nafVal (p.val.drop iter.iter.end.val)))
      result) :
    mid.p256.JacobianMontPoint.public_twin_multiply_loop iter odd g p gm result ⦃ r =>
      jrep (twin p256G Q (nafVal g.val) (nafVal p.val)) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_twin_multiply_loop
  have hGc := p256OnCurve_G
  apply loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start.val = 0 ∧ x.1.iter.end.val ≤ 257 ∧
      jrep (twin p256G Q (nafVal (g.val.drop x.1.iter.end.val)) (nafVal (p.val.drop x.1.iter.end.val))) x.2)
  · rintro ⟨it, res⟩ ⟨hs, he, hres⟩
    simp only at hs he hres ⊢
    unfold mid.p256.JacobianMontPoint.public_twin_multiply_loop.body
    step as ⟨o, it1, hst, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he1⟩ := ho
      simp only
      set A := nafVal (g.val.drop it.iter.end.val)
      set B := nafVal (p.val.drop it.iter.end.val)
      have hi : it1.iter.end.val < 257 := by omega
      have hgl : g.val.length = 257 := g.property
      have hpl : p.val.length = 257 := p.property
      step as ⟨gd, hgd⟩
      step as ⟨pd, hpd⟩
      have hgd' : gd = g.val[it1.iter.end.val]! := by rw [hgd, getElem_eq_getElem! _ _ (by omega)]
      have hpd' : pd = p.val[it1.iter.end.val]! := by rw [hpd, getElem_eq_getElem! _ _ (by omega)]
      step with is_infinity_spec res _ hres as ⟨b, hb⟩
      have hT := p256Laws.twin_onCurve p256G Q hGc hQ
      apply WP.spec_bind (Pₘ := fun r1 => jrep (twin p256G Q (2 * A) (2 * B)) r1)
      · split
        · rename_i hbt
          simp only [WP.spec_ok]
          have h0 := hb.mp hbt
          rw [← p256Laws.twin_double p256G Q hGc hQ, h0, p256Laws.mul_none none trivial, ← h0]
          exact hres
        · step with double_spec _hr res _ hres as ⟨r1, hr1⟩
          rwa [p256Laws.twin_double p256G Q hGc hQ] at hr1
      intro r1 hr1
      apply WP.spec_bind (Pₘ := fun x => jrep (twin p256G Q (2 * A) (2 * B + pd.val)) x)
      · split
        · rename_i hpne
          have hpv : pd.val ≠ 0 := by
            intro h
            have : pd = 0#i8 := (IScalar.eq_equiv _ _).mpr (by rw [h]; rfl)
            simp [this] at hpne
          have hdig := hp it1.iter.end.val hi
          rw [← hpd'] at hdig
          obtain ⟨hodd', hlt'⟩ := i8_natAbs pd 16 hdig hpv
          norm_num at hlt'
          step as ⟨i1, hi1⟩
          step as ⟨i2, hi2⟩
          simp only [lift, bind_ok]
          generalize hi3 : core.convert.num.FromUsizeU8.from i2 = i3
          have hi3v : i3.val = pd.val.natAbs / 2 := by
            rw [← hi3, core.convert.num.FromUsizeU8.from_val_eq, hi2, hi1]
          have h2i3 : 2 * i3.val + 1 = pd.val.natAbs := by omega
          step as ⟨tmp, htmp⟩
          have hrep : p256Represents2 (p256Pow Q pd.val.natAbs) (pairNat tmp.xy.val) := by
            rw [htmp, getElem_eq_getElem! _ _ (by simp; omega), ← h2i3]
            exact hodd _ (by omega)
          step with digit_point Q hQ pd tmp hrep as ⟨tmp1, htmp1⟩
          step with add_affine_spec _hr r1 tmp1 _ _ (hT _ _) (p256Laws.zpow_onCurve Q hQ _) hr1 htmp1 as ⟨r3, hr3⟩
          rw [p256Laws.twin_add_right p256G Q hGc hQ] at hr3
          exact hr3
        · rename_i hpe
          simp only [WP.spec_ok]
          have : pd.val = 0 := by simpa using hpe
          rw [this, add_zero]
          exact hr1
      intro r2 hr2
      have hie : it1.iter.end.val + 1 = it.iter.end.val := he1
      have hA' : nafVal (g.val.drop it1.iter.end.val) = gd.val + 2 * A := by
        rw [nafVal_drop _ _ (by omega), hie, hgd']
      have hB' : nafVal (p.val.drop it1.iter.end.val) = pd.val + 2 * B := by
        rw [nafVal_drop _ _ (by omega), hie, hpd']
      have hfin : ∀ r, jrep (twin p256G Q (2 * A + gd.val) (2 * B + pd.val)) r →
          it1.iter.start.val = 0 ∧ it1.iter.end.val ≤ 257 ∧
            jrep (twin p256G Q (nafVal (g.val.drop it1.iter.end.val)) (nafVal (p.val.drop it1.iter.end.val))) r ∧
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
        obtain ⟨hodd', hlt'⟩ := i8_natAbs gd 32 hdig hgv
        step as ⟨i1, hi1⟩
        step with lookup_spec gm i1 (by rw [hi1]; omega) (by have := hgm.1; rw [hi1, Slice.length]; simp at hlt'; omega) as ⟨tmp, htmp⟩
        have htab0 := hgm.2 i1.val (by rw [hi1]; omega) (by rw [hi1]; simp at hlt'; omega)
        have hrep : p256Represents2 (p256Pow p256G gd.val.natAbs) (pairNat tmp.xy.val) := by
          rw [htmp, ← hi1]; exact htab0
        step with digit_point p256G hGc gd tmp hrep as ⟨tmp1, htmp1⟩
        step with add_affine_spec _hr r2 tmp1 _ _ (hT _ _) (p256Laws.zpow_onCurve p256G hGc _) hr2 htmp1 as
          ⟨r3, hr3⟩
        rw [p256Laws.twin_add_left p256G Q hGc hQ] at hr3
        have h := hfin r3 hr3
        exact h
      · rename_i hge
        have : gd.val = 0 := by simpa using hge
        have h := hfin r2 (by rw [this, add_zero]; exact hr2)
        simpa only [WP.spec_ok] using h
    · rw [ho]
      simp only [WP.spec_ok]
      have h0 : it.iter.end.val = 0 := by omega
      rwa [h0, List.drop_zero, List.drop_zero] at hres
  · exact ⟨hs, he, hres⟩

theorem twin_multiply_spec (_hr : Runs) (g p : mid.p256.Scalar) (Q : P256Point)
    (hQ : p256OnCurve Q) (odd : Std.Array mid.p256.AffineMontPoint 8#usize) (hodd : OddMultiples Q 1 odd) :
    mid.p256.JacobianMontPoint.public_twin_multiply g p odd ⦃ r =>
      jrep (twin p256G Q (scNat g) (scNat p)) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_twin_multiply
  step with scalar_naf_spec 6#u32 (by simp) g as ⟨gd, hgv, hgd⟩
  step with scalar_naf_spec 5#u32 (by simp) p as ⟨pd, hpv, hpd⟩
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]
  step as ⟨a1, ha1⟩
  step*
  have hgl : gd.val.length = 257 := gd.property
  have hpl : pd.val.length = 257 := pd.property
  have hend : iter.iter.end.val = 257 := by rw [iter_post]; simp [s_post, Slice.len, hgl]
  have hgm : a1.to_slice.val = (mid.p256.precomp.CURVE_GENERATOR_PRECOMP.val[0]!).val := by
    rw [Array.val_to_slice, ha1, getElem_eq_getElem! _ _ (by simp)]
  have hrow : p256GRow a1.to_slice.val := by
    refine ⟨?_, hgm ▸ first_row⟩
    have hl := a1.property
    simp only [Array.val_to_slice] at hl ⊢
    rw [hl]
    simp
  apply WP.spec_mono (twin_loop_spec _hr Q hQ odd hodd gd pd hgd hpd a1.to_slice
    hrow iter (by rw [iter_post]; rfl)
    (by omega) result (by
      rw [hend, List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
      simp only [nafVal]
      rw [p256Laws.twin_zero p256G Q p256OnCurve_G hQ]; exact result_post))
  intro r hr
  rwa [hgv, hpv] at hr

/-! ## The x-coordinate check, `JacobianMontPoint::public_x_is` -/

theorem wordsNat_take_succ (l : List U64) (i : Nat) (hi : i < l.length) :
    wordsNat (l.take (i + 1)) = wordsNat (l.take i) + 2 ^ (64 * i) * (l[i]!).val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, wordsNat, List.map_append,
    Nat.ofDigits_append, List.length_map, List.length_take, Nat.min_eq_left (by omega), ← wordsNat,
    getElem_eq_getElem! _ _ hi, ← pow_mul]
  simp []

theorem x_is_loop_spec (a : Std.Array U64 4#usize) (iter : core.ops.range.Range Usize)
    (rpn : Std.Array U64 4#usize) (carry : Bool) (hs : iter.start.val ≤ 4) (he : iter.end.val = 4)
    (hinv : wordsNat (rpn.val.take iter.start.val) + 2 ^ (64 * iter.start.val) * carry.toNat =
      wordsNat (a.val.take iter.start.val) + wordsNat (mid.p256.CURVE_ORDER.val.take iter.start.val)) :
    mid.p256.JacobianMontPoint.public_x_is_loop iter a rpn carry ⦃ r =>
      wordsNat r.1.val + 2 ^ 256 * r.2.toNat = wordsNat a.val + n256 ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_x_is_loop
  have hal : a.val.length = 4 := a.property
  have hnl : mid.p256.CURVE_ORDER.val.length = 4 := mid.p256.CURVE_ORDER.property
  apply loop.spec_decr_nat (fun x => 4 - x.1.start.val)
    (fun x => x.1.start.val ≤ 4 ∧ x.1.end.val = 4 ∧
      wordsNat (x.2.1.val.take x.1.start.val) + 2 ^ (64 * x.1.start.val) * x.2.2.toNat =
        wordsNat (a.val.take x.1.start.val) + wordsNat (mid.p256.CURVE_ORDER.val.take x.1.start.val))
  · rintro ⟨it, r, c⟩ ⟨hs, he, hinv⟩
    simp only at hs he hinv ⊢
    unfold mid.p256.JacobianMontPoint.public_x_is_loop.body
    have hrl : r.val.length = 4 := r.property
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
      have hi4 : it.start.val < 4 := by omega
      have hal1 : (a1.val).length = 4 := a1.property
      have hset : a1.val = r.val.set it.start.val s1 := by rw [ha1, Std.Array.set_val_eq]
      rw [hst, wordsNat_take_succ _ _ (by omega), wordsNat_take_succ _ _ (by omega),
        wordsNat_take_succ _ _ (by omega)]
      have htk : a1.val.take it.start.val = r.val.take it.start.val := by
        rw [hset, List.take_set_of_le (by omega)]
      have hgi : (a1.val[it.start.val]!) = s1 := by
        rw [hset]; simp [hrl, hi4]
      rw [htk, hgi, ← getElem_eq_getElem! _ _ (by omega), ← getElem_eq_getElem! _ _ (by omega), ← hi1, ← hi2,
        show 64 * (it.start.val + 1) = 64 * it.start.val + 64 by ring, pow_add]
      have e : 2 ^ (64 * it.start.val) * s1.val + 2 ^ (64 * it.start.val) * 2 ^ 64 * (c1 || c2).toNat =
          2 ^ (64 * it.start.val) * (i1.val + i2.val + c.toNat) := by rw [← hsum]; ring
      linear_combination e + hinv
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have h4 : it.start.val = 4 := by omega
      rw [h4, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
        List.take_of_length_le (by omega), CURVE_ORDER_val] at hinv
      exact hinv
  · exact ⟨hs, he, hinv⟩

theorem dec_tomont (v : Nat) : dec (2 ^ 256 * v % p256) = v := by
  simp only [dec, cast_mod_p, Nat.cast_mul]
  rw [← mul_assoc, mul_comm (p256RInv : ZMod p256), R_mul_RInv, one_mul]

theorem x_is_closure_spec (_hr : Runs) (pt : mid.p256.JacobianMontPoint) (z2 : mid.p256.FieldElement) (x : Nat)
    (hx : x < p256) (hX : (tripleNat pt.xyz.val).1 < p256) (hz2 : feNat z2 < p256)
    (heq : ∀ v : Nat, dec (feNat z2) * v = dec (tripleNat pt.xyz.val).1 ↔ (v : ZMod p256) = x)
    (v : Std.Array U64 4#usize) :
    mid.p256.JacobianMontPoint.public_x_is.closure.Insts.CoreOpsFunctionFnTupleArrayU644Bool.call (z2, pt) v
      ⦃ b => b ↔ wordsNat v.val % p256 = x ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_x_is.closure.Insts.CoreOpsFunctionFnTupleArrayU644Bool.call
  step with as_mont_spec _hr v as ⟨fe1, hfe1⟩
  step with mont_mul_spec _hr fe1 z2 (by rw [hfe1]; exact Nat.mod_lt _ p256_pos) hz2 as ⟨fe2, hfe2⟩
  step as ⟨fe3, hfe3⟩
  have hfe3X : feNat fe3 = (tripleNat pt.xyz.val).1 := by simp [tripleNat, feNat, hfe3]
  step as ⟨b, hb⟩
  rw [hb, hfe3X, eq_of_dec _ _ (by rw [hfe2]; exact Nat.mod_lt _ p256_pos) hX, hfe2, dec_mont_mul, hfe1,
    dec_tomont, mul_comm, heq, ← cast_mod_p, ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_eq_of_lt hx]

theorem p256_lt_two_n : p256 < 2 * n256 := by unfold p256 n256; decide
theorem n256_lt_p256 : n256 < p256 := by unfold p256 n256; decide

theorem x_is_spec (_hr : Runs) (pt : mid.p256.JacobianMontPoint) (x y : Nat) (h : jrep (some (x, y)) pt)
    (r : mid.p256.Scalar) (hr : scNat r < n256) :
    mid.p256.JacobianMontPoint.public_x_is pt r ⦃ b => b ↔ x % n256 = scNat r ⦄ := by
  obtain ⟨hX, hY, hZ, hP⟩ := h
  rw [ofJacobian_dec] at hP
  set X := (tripleNat pt.xyz.val).1
  set Z := (tripleNat pt.xyz.val).2.2
  have hZ0 : dec Z ≠ 0 := fun h0 => by rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)] at hP; cases hP
  rw [ite_eq_right_iff.mpr (fun h => absurd h hZ0)] at hP
  simp only [Option.some.injEq, Prod.mk.injEq] at hP
  obtain ⟨hxv, -⟩ := hP
  have hx : x < p256 := by rw [← hxv]; exact ZMod.val_lt _
  unfold mid.p256.JacobianMontPoint.public_x_is
  step as ⟨fz, hfz⟩
  have hfzZ : feNat fz = Z := by simp [Z, tripleNat, feNat, hfz]
  step with mont_sqr_spec _hr fz (by rw [hfzZ]; exact hZ) as ⟨z2, hz2⟩
  have hz2p : feNat z2 < p256 := by rw [hz2]; exact Nat.mod_lt _ p256_pos
  have heq : ∀ v : Nat, dec (feNat z2) * v = dec X ↔ (v : ZMod p256) = x := by
    intro v
    rw [hz2, dec_mont_sqr, hfzZ, ← hxv, ZMod.natCast_val, ZMod.cast_id', id,
      eq_mul_inv_iff_mul_eq₀ (pow_ne_zero 2 hZ0), mul_comm]
  have hrp : scNat r < p256 := lt_trans hr n256_lt_p256
  have hp2n := p256_lt_two_n
  have hmod : x % n256 = scNat r ↔ x = scNat r ∨ x = scNat r + n256 := by
    constructor
    · intro h
      by_cases hxn : x < n256
      · left; rw [← h, Nat.mod_eq_of_lt hxn]
      · right; rw [← h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (rfl | rfl)
      · exact Nat.mod_eq_of_lt hr
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  step with x_is_closure_spec _hr pt z2 x hx hX hz2p heq r as ⟨b, hb⟩
  rw [show wordsNat r.val % p256 = scNat r from Nat.mod_eq_of_lt hrp] at hb
  rw [hmod]
  split
  · rename_i hbt
    simp only [WP.spec_ok, true_iff]
    exact Or.inl (hb.mp hbt).symm
  · rename_i hbf
    have hxr : x ≠ scNat r := fun h => hbf (hb.mpr h.symm)
    step with x_is_loop_spec r { start := 0#usize, «end» := 4#usize } (Array.repeat 4#usize 0#u64) false
      (by simp) (by simp) (by simp [wordsNat]) as ⟨rpn, carry, hrpn⟩
    split
    · rename_i hc
      simp only [hc, Bool.toNat_true, Nat.mul_one] at hrpn
      rw [WP.spec_ok]
      refine ⟨fun h => absurd h (by simp), ?_⟩
      rintro (h | h)
      · exact absurd h hxr
      · have hp := p256_lt
        simp only [scNat] at h hrpn
        generalize (2 : Nat) ^ 256 = M at *
        omega
    · rename_i hc
      simp only [hc, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hrpn
      step with below_p_spec rpn as ⟨b1, hb1⟩
      rw [hrpn] at hb1
      split
      · rename_i hb1t
        have hlt := hb1.mp hb1t
        step with x_is_closure_spec _hr pt z2 x hx hX hz2p heq rpn as ⟨b2, hb2⟩
        rw [hrpn, Nat.mod_eq_of_lt hlt] at hb2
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

/-! ## Affine conversion, `JacobianMontPoint::public_batch_as_affine` -/

/-- A finite point's Jacobian coordinates, as their values: z is nonzero and
the point is (x/z², y/z³). -/
theorem jrep_some (P : P256Point) (pt : mid.p256.JacobianMontPoint) (h : jrep P pt) (hne : P ≠ none) :
    (tripleNat pt.xyz.val).1 < p256 ∧ (tripleNat pt.xyz.val).2.1 < p256 ∧ (tripleNat pt.xyz.val).2.2 < p256 ∧
      dec (tripleNat pt.xyz.val).2.2 ≠ 0 ∧
      P = some ((dec (tripleNat pt.xyz.val).1 * (dec (tripleNat pt.xyz.val).2.2 ^ 2)⁻¹).val,
        (dec (tripleNat pt.xyz.val).2.1 * (dec (tripleNat pt.xyz.val).2.2 ^ 3)⁻¹).val) := by
  obtain ⟨hX, hY, hZ, hP⟩ := h
  rw [ofJacobian_dec] at hP
  have hZ0 : dec (tripleNat pt.xyz.val).2.2 ≠ 0 := fun h0 => by
    rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)] at hP; exact hne hP.symm
  rw [ite_eq_right_iff.mpr (fun h => absurd h hZ0)] at hP
  exact ⟨hX, hY, hZ, hZ0, hP.symm⟩

theorem as_affine_by_spec (_hr : Runs) (pt : mid.p256.JacobianMontPoint) (P : P256Point) (h : jrep P pt) (hne : P ≠ none)
    (zi : mid.p256.FieldElement) (hzi : feNat zi < p256)
    (hinv : dec (feNat zi) = (dec (tripleNat pt.xyz.val).2.2)⁻¹) :
    mid.p256.JacobianMontPoint.as_affine_by pt zi ⦃ a => p256Represents2 P (pairNat a.xy.val) ⦄ := by
  obtain ⟨hX, hY, hZ, hZ0, rfl⟩ := jrep_some P pt h hne
  have hlt : ∀ x, x % p256 < p256 := fun x => Nat.mod_lt _ p256_pos
  unfold mid.p256.JacobianMontPoint.as_affine_by
  step with mont_sqr_spec _hr zi hzi as ⟨z2, hz2⟩
  step with mont_mul_spec _hr z2 zi (by rw [hz2]; exact hlt _) hzi as ⟨z3, hz3⟩
  step as ⟨fx, hfx⟩
  have hfxX : feNat fx = (tripleNat pt.xyz.val).1 := by simp [tripleNat, feNat, hfx]
  step with mont_mul_spec _hr fx z2 (by rw [hfxX]; exact hX) (by rw [hz2]; exact hlt _) as ⟨x, hx⟩
  step as ⟨fy, hfy⟩
  have hfyY : feNat fy = (tripleNat pt.xyz.val).2.1 := by simp [tripleNat, feNat, hfy]
  step with mont_mul_spec _hr fy z3 (by rw [hfyY]; exact hY) (by rw [hz3]; exact hlt _) as ⟨y, hy⟩
  step as ⟨a, ha⟩
  rw [ha, pairNat_append _ _ x.property y.property]
  refine ⟨by rw [show wordsNat x.val = feNat x from rfl, hx]; exact hlt _,
    by rw [show wordsNat y.val = feNat y from rfl, hy]; exact hlt _, ?_⟩
  rw [show wordsNat x.val = feNat x from rfl, show wordsNat y.val = feNat y from rfl, val_dec, val_dec, hx, hy,
    dec_mont_mul, dec_mont_mul, hz3, hz2, dec_mont_mul, dec_mont_sqr, hinv, hfxX, hfyY]
  congr 3 <;> field_simp

instance : Inhabited mid.p256.JacobianMontPoint := ⟨⟨Array.repeat 12#usize 0#u64⟩⟩

/-- The value of the z of point `j`. -/
abbrev zv {N : Usize} (pts : Std.Array mid.p256.JacobianMontPoint N) (j : Nat) : ZMod p256 :=
  dec (tripleNat (pts.val[j]!).xyz.val).2.2

theorem batch_loop0_spec (_hr : Runs) {N : Usize} (pts : Std.Array mid.p256.JacobianMontPoint N)
    (hz : ∀ j < N.val, (tripleNat (pts.val[j]!).xyz.val).2.2 < p256)
    (iter : core.ops.range.Range Usize) (pre : Std.Array mid.p256.FieldElement N)
    (hs1 : 1 ≤ iter.start.val) (hs : iter.start.val ≤ N.val) (he : iter.end.val = N.val)
    (hpre : ∀ j < iter.start.val, feNat (pre.val[j]!) < p256 ∧ dec (feNat (pre.val[j]!)) = ∏ t ∈ Finset.range j, zv pts t) :
    mid.p256.JacobianMontPoint.public_batch_as_affine_loop0 iter pts pre ⦃ r =>
      ∀ j < N.val, feNat (r.val[j]!) < p256 ∧ dec (feNat (r.val[j]!)) = ∏ t ∈ Finset.range j, zv pts t ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_batch_as_affine_loop0
  apply loop.spec_decr_nat (fun x => N.val - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ N.val ∧ x.1.end.val = N.val ∧
      ∀ j < x.1.start.val, feNat (x.2.val[j]!) < p256 ∧ dec (feNat (x.2.val[j]!)) = ∏ t ∈ Finset.range j, zv pts t)
  · rintro ⟨it, pr⟩ ⟨hs1, hs, he, hpr⟩
    simp only at hs1 hs he hpr ⊢
    unfold mid.p256.JacobianMontPoint.public_batch_as_affine_loop0.body
    have hprl : pr.val.length = N.val := pr.property
    have hptl : pts.val.length = N.val := pts.property
    step as ⟨o, iter1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨i1, hi1⟩
      step as ⟨fe, hfe⟩
      step as ⟨jmp, hjmp⟩
      step as ⟨fz, hfz⟩
      have hfe' : fe = pr.val[it.start.val - 1]! := by rw [hfe, getElem_eq_getElem! _ _ (by omega), hi1]
      have hjmp' : jmp = pts.val[it.start.val - 1]! := by rw [hjmp, getElem_eq_getElem! _ _ (by omega), hi1]
      have hfzv : feNat fz = (tripleNat (pts.val[it.start.val - 1]!).xyz.val).2.2 := by
        rw [← hjmp']; simp [tripleNat, feNat, hfz]
      obtain ⟨hfelt, hfev⟩ := hpr (it.start.val - 1) (by omega)
      rw [← hfe'] at hfelt hfev
      step with mont_mul_spec _hr fe fz hfelt (by rw [hfzv]; exact hz _ (by omega)) as ⟨fe2, hfe2⟩
      step as ⟨a, ha⟩
      refine ⟨by omega, by omega, by rw [he1]; exact he, ?_, by omega⟩
      intro j hj
      have hav : a.val = pr.val.set it.start.val fe2 := by rw [ha, Std.Array.set_val_eq]
      by_cases hji : j = it.start.val
      · subst hji
        have : a.val[it.start.val]! = fe2 := by
          rw [hav]; simp [hprl, show it.start.val < N.val by omega]
        rw [this, hfe2]
        refine ⟨Nat.mod_lt _ p256_pos, ?_⟩
        rw [dec_mont_mul, hfev, hfzv, show it.start.val = (it.start.val - 1) + 1 by omega,
          Finset.prod_range_succ]
        simp
      · have : a.val[j]! = pr.val[j]! := by
          rw [hav]; simp [List.getElem!_eq_getElem?_getD, Ne.symm hji]
        rw [this]; exact hpr j (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      intro j hj; exact hpr j (by omega)
  · exact ⟨hs1, hs, he, hpre⟩

theorem zv_ne_zero {N : Usize} (pts : Std.Array mid.p256.JacobianMontPoint N) (Ps : Nat → P256Point)
    (h : ∀ j < N.val, jrep (Ps j) (pts.val[j]!) ∧ Ps j ≠ none) (j : Nat) (hj : j < N.val) : zv pts j ≠ 0 :=
  (jrep_some _ _ (h j hj).1 (h j hj).2).2.2.2.1

theorem batch_loop1_spec (_hr : Runs) {N : Usize} (pts : Std.Array mid.p256.JacobianMontPoint N) (Ps : Nat → P256Point)
    (h : ∀ j < N.val, jrep (Ps j) (pts.val[j]!) ∧ Ps j ≠ none) (pre : Std.Array mid.p256.FieldElement N)
    (hpre : ∀ j < N.val, feNat (pre.val[j]!) < p256 ∧ dec (feNat (pre.val[j]!)) = ∏ t ∈ Finset.range j, zv pts t)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hs : iter.iter.start.val = 0)
    (he : iter.iter.end.val ≤ N.val) (inv : mid.p256.FieldElement)
    (hinv : feNat inv < p256 ∧ dec (feNat inv) = (∏ t ∈ Finset.range iter.iter.end.val, zv pts t)⁻¹)
    (r : Std.Array mid.p256.AffineMontPoint N)
    (hr : ∀ j, iter.iter.end.val ≤ j → j < N.val → p256Represents2 (Ps j) (pairNat (r.val[j]!).xy.val)) :
    mid.p256.JacobianMontPoint.public_batch_as_affine_loop1 iter pts pre inv r ⦃ r' =>
      ∀ j < N.val, p256Represents2 (Ps j) (pairNat (r'.val[j]!).xy.val) ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_batch_as_affine_loop1
  have hlt : ∀ x, x % p256 < p256 := fun x => Nat.mod_lt _ p256_pos
  apply loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start.val = 0 ∧ x.1.iter.end.val ≤ N.val ∧
      (feNat x.2.1 < p256 ∧ dec (feNat x.2.1) = (∏ t ∈ Finset.range x.1.iter.end.val, zv pts t)⁻¹) ∧
      ∀ j, x.1.iter.end.val ≤ j → j < N.val → p256Represents2 (Ps j) (pairNat (x.2.2.val[j]!).xy.val))
  · rintro ⟨it, iv, rr⟩ ⟨hs, he, ⟨hivl, hiv⟩, hrr⟩
    simp only at hs he hivl hiv hrr ⊢
    unfold mid.p256.JacobianMontPoint.public_batch_as_affine_loop1.body
    have hrl : rr.val.length = N.val := rr.property
    have hptl : pts.val.length = N.val := pts.property
    have hprl : pre.val.length = N.val := pre.property
    step as ⟨o, it1, hst, ho⟩
    split_ifs at ho with hlt'
    · obtain ⟨rfl, he1⟩ := ho
      simp only
      set i := it1.iter.end.val
      have hi8 : i < N.val := by omega
      step as ⟨jmp, hjmp⟩
      step as ⟨fe, hfe⟩
      have hjmp' : jmp = pts.val[i]! := by rw [hjmp, getElem_eq_getElem! _ _ (by omega)]
      have hfe' : fe = pre.val[i]! := by rw [hfe, getElem_eq_getElem! _ _ (by omega)]
      obtain ⟨hfel, hfev⟩ := hpre i hi8
      rw [← hfe'] at hfel hfev
      step with mont_mul_spec _hr iv fe hivl hfel as ⟨fe1, hfe1⟩
      have hzi : dec (feNat fe1) = (dec (tripleNat jmp.xyz.val).2.2)⁻¹ := by
        rw [hfe1, dec_mont_mul, hiv, hfev, ← he1, Finset.prod_range_succ, hjmp']
        have := zv_ne_zero pts Ps h i hi8
        have hp : ∏ t ∈ Finset.range i, zv pts t ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun t ht => zv_ne_zero pts Ps h t (by simp at ht; omega)
        field_simp
      obtain ⟨hj1, hj2⟩ := h i hi8
      rw [← hjmp'] at hj1
      step with as_affine_by_spec _hr jmp (Ps i) hj1 hj2 fe1 (by rw [hfe1]; exact hlt _) hzi as ⟨amp, hamp⟩
      step as ⟨a, ha⟩
      step as ⟨fz, hfz⟩
      have hfzv : feNat fz = (tripleNat jmp.xyz.val).2.2 := by simp [tripleNat, feNat, hfz]
      have hzl : feNat fz < p256 := by rw [hfzv]; exact (jrep_some _ _ hj1 hj2).2.2.1
      step with mont_mul_spec _hr iv fz hivl hzl as ⟨iv1, hiv1⟩
      have hiv1v : dec (feNat iv1) = (∏ t ∈ Finset.range i, zv pts t)⁻¹ := by
        rw [hiv1, dec_mont_mul, hiv, hfzv, ← he1, Finset.prod_range_succ, hjmp']
        have := zv_ne_zero pts Ps h i hi8
        have hp : ∏ t ∈ Finset.range i, zv pts t ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun t ht => zv_ne_zero pts Ps h t (by simp at ht; omega)
        field_simp
        try exact div_self this
      have hfin : ∀ j, i ≤ j → j < N.val → p256Represents2 (Ps j) (pairNat (a.val[j]!).xy.val) := by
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
      have hiv1l : feNat iv1 < p256 := by rw [hiv1]; exact hlt _
      exact ⟨hit1, by omega, hiv1l, hiv1v, hfin, by omega⟩
    · rw [ho]
      simp only [WP.spec_ok]
      intro j hj; exact hrr j (by omega) hj
  · exact ⟨hs, he, hinv, hr⟩

theorem batch_spec (_hr : Runs) {N : Usize} (hN : 0 < N.val) (pts : Std.Array mid.p256.JacobianMontPoint N) (Ps : Nat → P256Point)
    (h : ∀ j < N.val, jrep (Ps j) (pts.val[j]!) ∧ Ps j ≠ none) :
    mid.p256.JacobianMontPoint.public_batch_as_affine pts ⦃ r =>
      ∀ j < N.val, p256Represents2 (Ps j) (pairNat (r.val[j]!).xy.val) ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_batch_as_affine
  have hlt : ∀ x, x % p256 < p256 := fun x => Nat.mod_lt _ p256_pos
  have hptl : pts.val.length = N.val := pts.property
  have hz : ∀ j < N.val, (tripleNat (pts.val[j]!).xyz.val).2.2 < p256 := fun j hj => (h j hj).1.2.2.1
  step as ⟨sl, hsl⟩
  step with batch_loop0_spec _hr pts hz { start := 1#usize, «end» := Slice.len sl }
    (Array.repeat N mid.p256.CURVE_ONE_MONT) (by simp) (by simp; omega) (by simp [hsl, Slice.len])
    (by
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      have : (Array.repeat N mid.p256.CURVE_ONE_MONT).val[0]! = mid.p256.CURVE_ONE_MONT := by
        simp [Array.repeat, hN]
      rw [this, CURVE_ONE_MONT_val, dec_one]
      exact ⟨hlt _, by simp⟩) as ⟨pre, hpre⟩
  step as ⟨last, hlast⟩
  step as ⟨fe, hfe⟩
  step as ⟨jmp, hjmp⟩
  step as ⟨fz, hfz⟩
  have hfe' : fe = pre.val[N.val - 1]! := by rw [hfe, getElem_eq_getElem! _ _ (by simp; omega), hlast]
  have hjmp' : jmp = pts.val[N.val - 1]! := by rw [hjmp, getElem_eq_getElem! _ _ (by simp; omega), hlast]
  have hfzv : feNat fz = (tripleNat (pts.val[N.val - 1]!).xyz.val).2.2 := by rw [← hjmp']; simp [tripleNat, feNat, hfz]
  obtain ⟨hfel, hfev⟩ := hpre (N.val - 1) (by omega)
  rw [← hfe'] at hfel hfev
  step with mont_mul_spec _hr fe fz hfel (by rw [hfzv]; exact hz (N.val - 1) (by omega)) as ⟨pr, hpr⟩
  have hprv : dec (feNat pr) = ∏ t ∈ Finset.range N.val, zv pts t := by
    rw [hpr, dec_mont_mul, hfev, hfzv, ← Finset.prod_range_succ, Nat.sub_add_cancel hN]
  have hp8 : ∏ t ∈ Finset.range N.val, zv pts t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t ht => zv_ne_zero pts Ps h t (by simp at ht; omega)
  step with demont_spec _hr pr (by rw [hpr]; exact hlt _) as ⟨f2, hf2⟩
  have hf2v : ((feNat f2 : Nat) : ZMod p256) = ∏ t ∈ Finset.range N.val, zv pts t := by
    rw [hf2, cast_mod_p, ← hprv]; push_cast; rfl
  step as ⟨f3, hf3l, hf3, _⟩
  have hf2nz : feNat f2 % p256 ≠ 0 := by
    intro h0; apply hp8; rw [← hf2v, ← cast_mod_p, h0]; simp
  have hf3v : ((feNat f3 : Nat) : ZMod p256) = (∏ t ∈ Finset.range N.val, zv pts t)⁻¹ := by
    have := congrArg (fun x : Nat => (x : ZMod p256)) (hf3 hf2nz)
    simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_one] at this
    rw [← hf2v]; exact (inv_eq_of_mul_eq_one_right this).symm
  step with as_mont_spec _hr f3 as ⟨iv, hiv⟩
  simp only [mid.p256.AffineMontPoint.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default,
    ]
  step as ⟨sl1, hsl1⟩
  step as ⟨it, hit⟩
  apply batch_loop1_spec _hr pts Ps h pre hpre it (by rw [hit]; rfl) (by rw [hit]; simp [hsl1, Slice.len])
    iv ⟨by rw [hiv]; exact hlt _, by rw [hiv, dec_tomont, hf3v, hit]; simp [hsl1, Slice.len]⟩
  intro j hj; rw [hit] at hj; simp [hsl1, Slice.len] at hj; omega

/-! ## A key's odd multiples, `AffineMontPoint::public_odd_multiples` -/

theorem n256_big : 64 < n256 := by unfold n256; decide

theorem odd_loop_spec (_hr : Runs) (Q : P256Point) (hQ : p256OnCurve Q) (hQo : P256OrderOf Q)
    (p2 : mid.p256.JacobianMontPoint) (hp2 : jrep (p256ZPow Q 2) p2) (iter : core.ops.range.Range Usize)
    (m : Std.Array mid.p256.JacobianMontPoint 8#usize) (hs1 : 1 ≤ iter.start.val) (hs : iter.start.val ≤ 8)
    (he : iter.end.val = 8) (hm : ∀ j : Nat, j < iter.start.val → jrep (p256ZPow Q (2 * (j : Int) + 1)) (m.val[j]!)) :
    mid.p256.AffineMontPoint.public_odd_multiples_loop iter p2 m ⦃ r =>
      ∀ j : Nat, j < 8 → jrep (p256ZPow Q (2 * (j : Int) + 1)) (r.val[j]!) ⦄ := by
  unfold mid.p256.AffineMontPoint.public_odd_multiples_loop
  have hn := n256_big
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ 8 ∧ x.1.end.val = 8 ∧
      ∀ j : Nat, j < x.1.start.val → jrep (p256ZPow Q (2 * (j : Int) + 1)) (x.2.val[j]!))
  · rintro ⟨it, mm⟩ ⟨hs1, hs, he, hmm⟩
    simp only at hs1 hs he hmm ⊢
    unfold mid.p256.AffineMontPoint.public_odd_multiples_loop.body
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
      step with jac_add_spec _hr jmp p2 _ _ hj hp2 (fun h => absurd h (p256Laws.zpow_ne Q hQ hQo _ _
        (by omega) (by omega))) as ⟨s1, hs1'⟩
      rw [p256Laws.mul_zpow Q hQ] at hs1'
      step as ⟨a, ha⟩
      refine ⟨by omega, by omega, by rw [he1]; exact he, ?_, by omega⟩
      have hav : a.val = mm.val.set it.start.val s1 := by rw [ha, Std.Array.set_val_eq]
      intro j hj'
      by_cases hji : j = it.start.val
      · rw [hji]
        have : a.val[it.start.val]! = s1 := by
          rw [hav]; simp [hml, show it.start.val < 8 by omega]
        rw [this]
        have e : (2 * ((it.start.val - 1 : Nat) : Int) + 1 + 2) = 2 * (it.start.val : Int) + 1 := by omega
        rwa [e] at hs1'
      · have : a.val[j]! = mm.val[j]! := by
          rw [hav]; simp [List.getElem!_eq_getElem?_getD, Ne.symm hji]
        rw [this]; exact hmm j (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      intro j hj; exact hmm j (by omega)
  · exact ⟨hs1, hs, he, hm⟩

theorem odd_multiples_spec (_hr : Runs) (pt : mid.p256.AffineMontPoint) (Q : P256Point)
    (hQ : p256OnCurve Q) (hQo : P256OrderOf Q) (h : p256Represents2 Q (pairNat pt.xy.val)) :
    mid.p256.AffineMontPoint.public_odd_multiples pt ⦃ m => OddMultiples Q 1 m ⦄ := by
  unfold mid.p256.AffineMontPoint.public_odd_multiples
  have hn := n256_big
  step with from_affine_spec pt Q h as ⟨p, hp⟩
  step with double_spec _hr p Q hp as ⟨p2, hp2⟩
  have hQ1 := p256Laws.zpow_one Q hQ
  rw [← hQ1, p256Laws.mul_zpow Q hQ] at hp2
  rw [← hQ1] at hp
  step as ⟨sl, hsl⟩
  step with odd_loop_spec _hr Q hQ hQo p2 hp2 { start := 1#usize, «end» := Slice.len sl }
    (Array.repeat 8#usize p) (by simp) (by simp) (by simp [hsl, Slice.len])
    (by
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      have : (Array.repeat 8#usize p).val[0]! = p := by simp [Array.repeat]
      rw [this]; simpa using hp) as ⟨m, hm⟩
  apply WP.spec_mono (batch_spec _hr (by decide) m (fun j => p256ZPow Q (2 * j + 1))
    (fun j hj => ⟨hm j hj, p256Laws.zpow_ne_none Q hQ hQo _ (by omega) (by simp at hj; omega)⟩))
  intro r hr j hj
  have := hr j hj
  rwa [show (2 * (j : Int) + 1) = ((2 * j + 1 : Nat) : Int) by push_cast; ring, P256Laws.zpow_natCast] at this

/-- `<[T; N]>::map`'s fold, for a step that keeps the closure: each element
goes to its image, after `acc`. -/
theorem map_fold_spec {T F U : Type} [Inhabited T] [Inhabited U] (g : List U × F → T → Result (List U × F))
    (f : F) (P : T → U → Prop) (l : List T)
    (hg : ∀ x ∈ l, ∀ acc, g (acc, f) x ⦃ r => ∃ y, r = (acc ++ [y], f) ∧ P x y ⦄) (acc : List U) :
    l.foldlM g (acc, f) ⦃ res =>
      res.1.length = acc.length + l.length ∧ res.1.take acc.length = acc ∧
        ∀ i < l.length, P l[i]! res.1[acc.length + i]! ⦄ := by
  induction l generalizing acc with
  | nil =>
    show (ok (acc, f) : Result _) ⦃ _ ⦄
    simp [WP.spec_ok]
  | cons x xs ih =>
    show Std.bind (g (acc, f) x) (fun s => List.foldlM g s xs) ⦃ _ ⦄
    apply WP.spec_bind (hg x (by simp) acc)
    rintro _ ⟨y, rfl, hP⟩
    apply WP.spec_mono (ih (fun z hz => hg z (by simp [hz])) (acc ++ [y]))
    rintro ⟨r, _⟩ ⟨hl, ht, hall⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hl ht hall ⊢
    have hres : r = acc ++ y :: r.drop (acc.length + 1) := by
      conv_lhs => rw [← List.take_append_drop (acc.length + 1) r, ht]
      simp
    refine ⟨by omega, ?_, ?_⟩
    · rw [hres]; simp
    · intro i hi
      cases i with
      | zero =>
        have : r[acc.length]! = y := by rw [hres]; simp
        simpa [this] using hP
      | succ i =>
        have := hall i (by omega)
        simpa [show acc.length + 1 + i = acc.length + (i + 1) by omega] using this

/-- `<[T; N]>::map`, for a closure that keeps its state. -/
theorem map_spec {T F U : Type} [Inhabited T] [Inhabited U] {N : Usize} (inst : core.ops.function.FnMut F T U)
    (a : Std.Array T N) (f : F) (P : T → U → Prop)
    (h : ∀ x ∈ a.val, inst.call_mut f x ⦃ r => P x r.1 ∧ r.2 = f ⦄) :
    core.array.Array.map inst a f ⦃ r => ∀ i < N.val, P a.val[i]! r.val[i]! ⦄ := by
  unfold core.array.Array.map
  have hf := map_fold_spec (fun (acc, f) x => do
    let (y, f) ← inst.call_mut f x
    ok (acc ++ [y], f)) f P a.val (fun x hx acc => by
      simp only
      step with h x hx as ⟨y, g, hy, hg⟩
      exact ⟨y, rfl, hg, hy⟩) []
  apply WP.spec_bind hf
  rintro ⟨l, g⟩ ⟨hl, -, hall⟩
  replace hl : l.length = a.val.length := by simpa using hl
  replace hall : ∀ i < a.val.length, P a.val[i]! l[i]! := by simpa using hall
  show (if h : l.length = N.val then ok (Array.from l h) else fail Error.panic) ⦃ _ ⦄
  have hl' : l.length = N.val := by rw [hl]; exact a.property
  simp only [dite_eq_left hl', WP.spec_ok]
  intro i hi
  have := hall i (by rw [a.property]; exact hi)
  simpa [Array.from_val] using this

/-! ## Four slices of a public key

Split the 257 digits of a single NAF. The three low slices each stop at
their boundary, the fourth includes the carry. In `columns` subtract the
suffix beyond each of those three boundaries, shifted by the number of
columns still to process. At column zero the subtractions cancel exactly.
-/

/-- Scalar represented by columns 64 down to i. -/
def columns (ds : List I8) (i : Nat) : Int :=
  nafVal (ds.drop i) + 2^64 * nafVal (ds.drop (i+64)) +
    2^128 * nafVal (ds.drop (i+128)) + 2^192 * nafVal (ds.drop (i+192)) -
    2^(64-i) * (nafVal (ds.drop 64) + 2^64 * nafVal (ds.drop 128) + 2^128 * nafVal (ds.drop 192))

theorem columns_zero (ds : List I8) : columns ds 0 = nafVal ds := by
  simp only [columns, List.drop_zero, Nat.zero_add, Nat.sub_zero]
  ring

theorem columns_top (ds : List I8) (hl : ds.length = 257) :
    columns ds 64 = 2^192 * (ds[256]!).val := by
  have h := nafVal_drop ds 256 (by omega)
  rw [List.drop_of_length_le (by omega : ds.length ≤ 256 + 1), nafVal] at h
  unfold columns
  norm_num [h]

theorem columns_step (ds : List I8) (hl : ds.length = 257) (i : Nat) (hi : i < 64) :
    columns ds i = 2 * columns ds (i+1) + (ds[i]!).val + 2^64 * (ds[i+64]!).val +
      2^128 * (ds[i+128]!).val + 2^192 * (ds[i+192]!).val := by
  unfold columns
  rw [nafVal_drop ds i (by omega), nafVal_drop ds (i+64) (by omega),
      nafVal_drop ds (i+128) (by omega), nafVal_drop ds (i+192) (by omega),
      show 64-i = 64-(i+1)+1 by omega, pow_succ (2 : Int) (64-(i+1))]
  simp only [show i+64+1 = i+1+64 by omega, show i+128+1 = i+1+128 by omega,
    show i+192+1 = i+1+192 by omega]
  ring

/-- The scalar of the flat table's entry i. -/
def sliceScalar (i : Nat) : Int := 2^(64 * (i / 4)) * (2 * (i % 4 : Nat) + 1 : Int)

/-- Each of the 16 points is finite, including the largest, 7·2^192 Q. -/
theorem sliceScalar_bound (i : Nat) (hi : i < 16) :
    sliceScalar i ≠ 0 ∧ (sliceScalar i).natAbs < n256 := by
  interval_cases i <;> unfold sliceScalar n256 <;> decide

/-- What the cache holds, including the offset of each slice. -/
def Slices (Q : P256Point) (t : Std.Array mid.p256.AffineMontPoint 16#usize) : Prop :=
  ∀ i < 16, p256Represents2 (p256ZPow Q (sliceScalar i)) (pairNat (t.val[i]!).xy.val)

theorem add_slice_digit_spec (hr : Runs) (Q : P256Point) (hQ : p256OnCurve Q)
    (table : Std.Array mid.p256.AffineMontPoint 16#usize) (ht : Slices Q table)
    (pt : mid.p256.JacobianMontPoint) (v : Int) (hpt : jrep (p256ZPow Q v) pt)
    (start : Usize) (j : Nat) (hj : j < 4) (hs : start.val = 4 * j)
    (d : I8) (hd : nafDigit 8 d.val) :
    mid.p256.JacobianMontPoint.public_add_slice_digit pt table start d ⦃ r =>
      jrep (p256ZPow Q (v + 2^(64*j) * d.val)) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_add_slice_digit
  split
  · rename_i he
    have : d.val = 0 := by rw [he]; rfl
    simpa [this] using hpt
  · rename_i hne
    have hd0 : d.val ≠ 0 := by
      intro h
      exact hne ((IScalar.eq_equiv _ _).mpr (by rw [h]; rfl))
    obtain ⟨ho, hb⟩ := i8_natAbs d 8 hd hd0
    norm_num at hb
    step as ⟨a, ha⟩
    step as ⟨b, hb'⟩
    simp only [lift, bind_ok]
    step as ⟨i, hi⟩
    rw [core.convert.num.FromUsizeU8.from_val_eq, hb', ha, hs] at hi
    step as ⟨p, hp⟩
    have hrep : p256Represents2 (p256ZPow Q (sliceScalar i.val)) (pairNat p.xy.val) := by
      rw [hp, getElem_eq_getElem! _ _ (by simp; omega)]
      exact ht i.val (by omega)
    have hscalar : sliceScalar i.val = 2^(64*j) * (d.val.natAbs : Int) := by
      unfold sliceScalar
      rw [show i.val / 4 = j by omega, show (2 * ((i.val % 4 : Nat) : Int) + 1) = d.val.natAbs by omega]
    rw [hscalar] at hrep
    apply WP.spec_bind (Pₘ := fun q : mid.p256.AffineMontPoint =>
      p256Represents2 (p256ZPow Q (2^(64*j) * d.val)) (pairNat q.xy.val))
    · split
      · rename_i hn
        have hn' : d.val < 0 := by simpa using (IScalar.lt_equiv _ _).mp hn
        step with negate_y_spec _ _ hrep as ⟨q, hq⟩
        rw [p256Laws.neg_zpow Q hQ, ← mul_neg, show -(d.val.natAbs : Int) = d.val by omega] at hq
        exact hq
      · rename_i hn
        have hn' : ¬ d.val < 0 := by simpa using mt (IScalar.lt_equiv _ _).mpr hn
        rw [show d.val = (d.val.natAbs : Int) by omega]
        simpa only [WP.spec_ok] using hrep
    intro q hq
    rw [← p256Laws.mul_zpow Q hQ]
    exact add_affine_spec hr pt q _ _ (p256Laws.zpow_onCurve Q hQ _) (p256Laws.zpow_onCurve Q hQ _) hpt hq

theorem columns_spec (hr : Runs) (Q : P256Point) (hQ : p256OnCurve Q)
    (table : Std.Array mid.p256.AffineMontPoint 16#usize) (ht : Slices Q table)
    (ds : Std.Array I8 257#usize) (hd : ∀ i < 257, nafDigit 8 (ds.val[i]!).val)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hs : iter.iter.start.val = 0) (he : iter.iter.end.val ≤ 64)
    (pt : mid.p256.JacobianMontPoint) (hpt : jrep (p256ZPow Q (columns ds.val iter.iter.end.val)) pt) :
    mid.p256.JacobianMontPoint.public_sliced_multiply_loop iter table ds pt ⦃ r =>
      jrep (p256ZPow Q (nafVal ds.val)) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_sliced_multiply_loop
  have hl : ds.val.length = 257 := ds.property
  apply loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start.val = 0 ∧ x.1.iter.end.val ≤ 64 ∧
      jrep (p256ZPow Q (columns ds.val x.1.iter.end.val)) x.2)
  · rintro ⟨it, res⟩ ⟨hs, he, hres⟩
    simp only at hs he hres ⊢
    unfold mid.p256.JacobianMontPoint.public_sliced_multiply_loop.body
    step as ⟨o, next, hst, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hend⟩ := ho
      simp only
      have hi : next.iter.end.val < 64 := by omega
      step with double_spec hr res _ hres as ⟨r, hr0⟩
      rw [p256Laws.mul_zpow Q hQ, ← two_mul] at hr0
      step as ⟨d0, hd0⟩
      rw [getElem_eq_getElem! _ _ (by omega)] at hd0
      subst d0
      step with add_slice_digit_spec hr Q hQ table ht r _ hr0 0#usize 0 (by decide) rfl _
        (hd (next.iter.end.val) (by omega))
        as ⟨r1, hr1⟩
      step as ⟨i1, hi1⟩
      step as ⟨d1, hd1⟩
      rw [getElem_eq_getElem! _ _ (by omega), hi1] at hd1
      subst d1
      step with add_slice_digit_spec hr Q hQ table ht r1 _ hr1 4#usize 1 (by decide) rfl _
        (hd (next.iter.end.val+64) (by omega))
        as ⟨r2, hr2⟩
      step as ⟨i2, hi2⟩
      step as ⟨d2, hd2⟩
      rw [getElem_eq_getElem! _ _ (by omega), hi2] at hd2
      subst d2
      step with add_slice_digit_spec hr Q hQ table ht r2 _ hr2 8#usize 2 (by decide) rfl _
        (hd (next.iter.end.val+128) (by omega))
        as ⟨r3, hr3⟩
      step as ⟨i3, hi3⟩
      step as ⟨d3, hd3⟩
      rw [getElem_eq_getElem! _ _ (by omega), hi3] at hd3
      subst d3
      step with add_slice_digit_spec hr Q hQ table ht r3 _ hr3 12#usize 3 (by decide) rfl _
        (hd (next.iter.end.val+192) (by omega))
        as ⟨r4, hr4⟩
      refine ⟨by rw [hst]; exact hs, by omega, ?_, by omega⟩
      rw [columns_step ds.val hl _ hi, show next.iter.end.val + 1 = it.iter.end.val by omega]
      simpa only [Nat.mul_zero, pow_zero, one_mul] using hr4
    · rw [ho]
      simp only [WP.spec_ok]
      rwa [show it.iter.end.val = 0 by omega, columns_zero] at hres
  · exact ⟨hs, he, hpt⟩

/-- Successive doublings advance one slice without changing its odd digit. -/
theorem double_n_spec (hr : Runs) (Q : P256Point) (hQ : p256OnCurve Q)
    (base : mid.p256.JacobianMontPoint) (v : Int) (hb : jrep (p256ZPow Q v) base) :
    mid.p256.JacobianMontPoint.double_inplace_n base 64#usize ⦃ r =>
      jrep (p256ZPow Q (2^64 * v)) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.double_inplace_n
  unfold mid.p256.JacobianMontPoint.double_inplace_n_loop
  apply loop.spec_decr_nat (fun x => 64 - x.1.start.val)
    (fun x => x.1.start.val ≤ 64 ∧ x.1.end.val = 64 ∧
      jrep (p256ZPow Q (2^x.1.start.val * v)) x.2)
  · rintro ⟨it, pt⟩ ⟨hs, he, hpt⟩
    simp only at hs he hpt ⊢
    unfold mid.p256.JacobianMontPoint.double_inplace_n_loop.body
    step as ⟨o, next, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hn⟩ := ho
      simp only
      step with double_spec hr pt _ hpt as ⟨q, hq⟩
      refine ⟨by omega, by rw [he1]; exact he, ?_, by omega⟩
      rw [p256Laws.mul_zpow Q hQ, ← two_mul, ← mul_assoc, ← pow_succ'] at hq
      rwa [hn]
    · obtain ⟨rfl, _⟩ := ho
      rw [show it.start.val = 64 by omega] at hpt
      simpa only [WP.spec_ok] using hpt
  · simp [hb]

/-- Adding 2B to B, 3B or 5B is within the unequal-point contract. -/
theorem next_odd_spec (hr : Runs) (Q : P256Point) (hQ : p256OnCurve Q) (hQo : P256OrderOf Q)
    (j : Nat) (hj : j < 4) (k : Nat) (hk : k < 3) (a b : mid.p256.JacobianMontPoint)
    (ha : jrep (p256ZPow Q (sliceScalar (4*j+k))) a)
    (hb : jrep (p256ZPow Q (2^(64*j) + 2^(64*j))) b) :
    mid.p256.JacobianMontPoint.add a b ⦃ c =>
      jrep (p256ZPow Q (sliceScalar (4*j+(k+1)))) c ⦄ := by
  have hdiff : sliceScalar (4*j+k) ≠ 2^(64*j) + 2^(64*j) ∧
      (sliceScalar (4*j+k) - (2^(64*j) + 2^(64*j))).natAbs < n256 ∧
      sliceScalar (4*j+k) + (2^(64*j) + 2^(64*j)) = sliceScalar (4*j+(k+1)) := by
    interval_cases j <;> interval_cases k <;> unfold sliceScalar n256 <;> decide
  apply WP.spec_mono (jac_add_spec hr a b _ _ ha hb
    (fun e => absurd e (p256Laws.zpow_ne Q hQ hQo _ _ hdiff.1 hdiff.2.1)))
  intro c hc
  rwa [p256Laws.mul_zpow Q hQ, hdiff.2.2] at hc

/-- The completed prefix of the Jacobian table before batch normalization. -/
def Built (Q : P256Point) (n : Nat) (a : Std.Array mid.p256.JacobianMontPoint 16#usize) : Prop :=
  ∀ i < n, jrep (p256ZPow Q (sliceScalar i)) (a.val[i]!)

theorem built_set (Q : P256Point) (n : Nat) (a : Std.Array mid.p256.JacobianMontPoint 16#usize)
    (h : Built Q n a) (hn : n < 16) (b : mid.p256.JacobianMontPoint)
    (hb : jrep (p256ZPow Q (sliceScalar n)) b)
    (a' : Std.Array mid.p256.JacobianMontPoint 16#usize) (ha : a'.val = a.val.set n b) :
    Built Q (n+1) a' := by
  intro i hi
  rw [ha]
  have hl : a.val.length = 16 := a.property
  by_cases e : n = i
  · subst i; simpa [hl, hn] using hb
  · simpa [List.getElem!_eq_getElem?_getD, e] using h i (by omega)

theorem build_loop_spec (hr : Runs) (Q : P256Point) (hQ : p256OnCurve Q) (hQo : P256OrderOf Q)
    (iter : core.ops.range.Range Usize) (hs : iter.start.val = 0) (he : iter.end.val = 4)
    (pt : mid.p256.JacobianMontPoint) (hpt : jrep Q pt) :
    mid.p256.AffineMontPoint.build_slices_loop iter pt (Array.repeat 16#usize pt) ⦃ r =>
      Built Q 16 r ⦄ := by
  unfold mid.p256.AffineMontPoint.build_slices_loop
  apply loop.spec_decr_nat (fun x => 4 - x.1.start.val)
    (fun x => x.1.start.val ≤ 4 ∧ x.1.end.val = 4 ∧
      jrep (p256ZPow Q (2^(64*(x.1.start.val-1)))) x.2.1 ∧ Built Q (4*x.1.start.val) x.2.2)
  · rintro ⟨it, base, a⟩ ⟨hs, he, hb, ha⟩
    simp only at hs he hb ha ⊢
    unfold mid.p256.AffineMontPoint.build_slices_loop.body
    step as ⟨o, next, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hn⟩ := ho
      simp only
      let j := it.start.val
      have hj : j < 4 := by unfold j; omega
      apply WP.spec_bind (Pₘ := fun b => jrep (p256ZPow Q (2^(64*j))) b)
      · split
        · rename_i hne
          have hj0 : j ≠ 0 := by simpa [j] using hne
          apply WP.spec_mono (double_n_spec hr Q hQ base _ hb)
          intro b h
          rwa [← pow_add, show 64 + 64*(it.start.val-1) = 64*j by unfold j at *; omega] at h
        · rename_i hz
          have hj0 : j = 0 := by simpa [j] using hz
          simpa [j, show it.start.val = 0 from hj0] using hb
      intro b hb'
      step with double_spec hr b _ hb' as ⟨twice, ht⟩
      rw [p256Laws.mul_zpow Q hQ] at ht
      step as ⟨i, hi⟩
      step as ⟨a0, ha0⟩
      have hb0 : jrep (p256ZPow Q (sliceScalar (4*j))) b := by
        simpa [sliceScalar] using hb'
      have h0 := built_set Q (4*j) a ha (by omega) b hb0 a0 (by rw [ha0, Std.Array.set_val_eq, hi])
      step with next_odd_spec hr Q hQ hQo j hj 0 (by decide) b twice hb0 ht as ⟨p1, hp1⟩
      step as ⟨i1, hi1⟩
      step as ⟨a1, ha1⟩
      have h1 := built_set Q (4*j+1) a0 h0 (by omega) p1 hp1 a1
        (by rw [ha1, Std.Array.set_val_eq, hi1, hi])
      step as ⟨q1, hq1⟩
      have eq1 : q1 = p1 := by
        rw [hq1, getElem_eq_getElem! _ _ (by simp; omega), ha1, Std.Array.set_val_eq, hi1]
        simp [show i.val + 1 < 16 by omega]
      rw [eq1]
      step with next_odd_spec hr Q hQ hQo j hj 1 (by decide) p1 twice hp1 ht as ⟨p2, hp2⟩
      step as ⟨i2, hi2⟩
      step as ⟨a2, ha2⟩
      have h2 := built_set Q (4*j+2) a1 h1 (by omega) p2 hp2 a2
        (by rw [ha2, Std.Array.set_val_eq, hi2, hi])
      step as ⟨q2, hq2⟩
      have eq2 : q2 = p2 := by
        rw [hq2, getElem_eq_getElem! _ _ (by simp; omega), ha2, Std.Array.set_val_eq, hi2]
        simp [show i.val + 2 < 16 by omega]
      rw [eq2]
      step with next_odd_spec hr Q hQ hQo j hj 2 (by decide) p2 twice hp2 ht as ⟨p3, hp3⟩
      step as ⟨i3, hi3⟩
      step as ⟨a3, ha3⟩
      have h3 := built_set Q (4*j+3) a2 h2 (by omega) p3 hp3 a3
        (by rw [ha3, Std.Array.set_val_eq, hi3, hi])
      refine ⟨by omega, by rw [he1]; exact he, ?_, ?_, by omega⟩
      · rwa [show next.start.val - 1 = j by unfold j; omega]
      · rwa [show 4*next.start.val = 4*j+3+1 by unfold j; omega]
    · obtain ⟨rfl, _⟩ := ho
      simp only [WP.spec_ok]
      rwa [show 4*it.start.val = 16 by omega] at ha
  · simp [hs, he, p256Laws.zpow_one Q hQ, hpt, Built]

theorem build_slices_spec (hr : Runs) (pt : mid.p256.AffineMontPoint) (Q : P256Point)
    (hQ : p256OnCurve Q) (hQo : P256OrderOf Q) (h : p256Represents2 Q (pairNat pt.xy.val)) :
    mid.p256.AffineMontPoint.build_slices pt ⦃ r => Slices Q r ⦄ := by
  unfold mid.p256.AffineMontPoint.build_slices
  step with from_affine_spec pt Q h as ⟨p, hp⟩
  step with build_loop_spec hr Q hQ hQo { start := 0#usize, «end» := 4#usize } rfl rfl p hp as ⟨a, ha⟩
  exact batch_spec hr (by decide) a (fun i => p256ZPow Q (sliceScalar i)) fun i hi =>
    ⟨ha i hi, p256Laws.zpow_ne_none Q hQ hQo _ (sliceScalar_bound i hi).1 (sliceScalar_bound i hi).2⟩

/-! ## Signed generator windows -/

open rind.spec.booth256

/-- After i rows, the unprocessed part is the high bits plus the carry,
at weight 2^(width*i). -/
def generatorPrefix (g i carry : Nat) : Int :=
  (g : Int) - 2^(rowBits*i) * ((g / 2^(rowBits*i) : Nat) + (carry : Int))

theorem generator_step (g i c c' : Nat) (d : Int)
    (hd : d = (↑(g / 2^(rowBits*i) % 2^rowBits) : Int) + c - 2^rowBits * c') :
    generatorPrefix g (i+1) c' = generatorPrefix g i c + 2^(rowBits*i) * d := by
  have h := congrArg (fun n : Nat => (n : Int)) (Nat.mod_add_div (g / 2^(rowBits*i)) (2^rowBits))
  unfold generatorPrefix
  rw [hd, Nat.mul_add, Nat.mul_one, pow_add, pow_add, ← Nat.div_div_eq_div_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  linear_combination -(2 : Int)^(rowBits*i) * h

theorem generator_end (g : Nat) (hg : g < 2^256) (carry : Nat) (hc : carry ≤ 1) :
    g / 2 ^ (rowBits * (rowCount - 1)) % 2^rowBits + carry ≤ 2^rowBits / 2 := by
  norm_num [rowBits, rowCount] at *
  omega

theorem generator_start (g : Nat) : generatorPrefix g 0 0 = 0 := by simp [generatorPrefix]

theorem generator_done (g : Nat) (hg : g < 2^256) : generatorPrefix g rowCount 0 = g := by
  have h : g / 2^(rowBits*rowCount) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hg (by decide))
  simp [generatorPrefix, h]

theorem low_window (a b s : Nat) (hs : s + rowBits ≤ 64) :
    (a + 2^64 * b) / 2^s % 2^rowBits = a / 2^s % 2^rowBits := by
  have hd : 2^s * 2^rowBits ∣ (2:Nat)^64 := by rw [← pow_add]; exact Nat.pow_dvd_pow 2 hs
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self a, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd b), add_zero, Nat.mod_mod]

theorem public_bits (g bit a b : Nat)
    (h : g / 2^(64*(bit/64)) % 2^128 = a + 2^64*b) :
    g / 2^bit % 2^rowBits = (a + 2^64*b) / 2^(bit%64) % 2^rowBits := by
  have hd : 2^rowBits ∣ (256:Nat) := by decide
  rw [← Nat.mod_mod_of_dvd _ hd, window_bits g bit a b h, Nat.mod_mod_of_dvd _ hd]

theorem window_hi (a b : BitVec 64) (s : Nat) (hs : s < 64) :
    (a >>> s ||| b <<< (64-s)).toNat % 2^rowBits =
      (a.toNat + 2^64*b.toNat) / 2^s % 2^rowBits := by
  have h := bv_window_hi a b s hs
  rw [BitVec.toNat_and, show (255#64).toNat = 2^8-1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h
  have hd : 2^rowBits ∣ (256:Nat) := by decide
  rw [← Nat.mod_mod_of_dvd _ hd, show (256:Nat) = 2^8 by decide, h, Nat.mod_mod_of_dvd _ hd]

/-- A lookup uses only the public digit, and each row is already shifted. -/
theorem public_row_spec (i : Nat) (hi : i < rowCount)
    (row : Slice U64) (hr : row.val = (mid.p256.precomp.CURVE_GENERATOR_PRECOMP.val[i]!).val)
    (d : U8) (hd : d.val ≠ 0) (hb : d.val ≤ 2^rowBits / 2) :
    mid.p256.AffineMontPoint.public_lookup row d ⦃ p =>
      p256Represents2 (p256ZPow p256G (2^(rowBits*i) * d.val)) (pairNat p.xy.val) ⦄ := by
  have hl : row.val.length = rowWords := by rw [hr]; exact (mid.p256.precomp.CURVE_GENERATOR_PRECOMP.val[i]!).property
  have h : 8 * (2^rowBits / 2) = rowWords := by decide
  apply WP.spec_mono (lookup_spec row d (by omega) (by unfold Slice.length; omega))
  intro p hp
  rw [hp, hr, show (2^(rowBits*i) * d.val : Int) = ((2^(rowBits*i)*d.val : Nat) : Int) by push_cast; rfl,
    P256Laws.zpow_natCast]
  exact generator_row i hi d.val (by omega) hb

/-- A carry and the selected magnitude represent the original unsigned
window plus its incoming carry. This includes a full radix, which selects
nothing and carries one. -/
theorem recode (g i c : Nat) (hc : c ≤ 1) (d : Nat)
    (hd : d = g / 2^(rowBits*i) % 2^rowBits + c) (neg : Bool)
    (hn : neg = true ↔ 2^rowBits / 2 < d) (m : Nat)
    (hm : m = if neg then 2^rowBits - d else d) :
    m ≤ 2^rowBits / 2 ∧
    generatorPrefix g (i+1) neg.toNat = generatorPrefix g i c +
      (if neg then -(2^(rowBits*i) * (m : Int)) else 2^(rowBits*i) * m) := by
  have hb : d ≤ 2^rowBits := by
    have h := Nat.mod_lt (g / 2^(rowBits*i)) (show 0 < 2^rowBits by positivity)
    omega
  cases neg <;> simp only [Bool.toNat, Bool.false_eq_true, false_iff, ↓reduceIte, true_iff] at *
  · exact ⟨by omega, generator_step g i c 0 m (by rw [hm, hd]; simp)⟩
  · rw [← mul_neg]
    exact ⟨by omega, generator_step g i c 1 (-(m:Int)) (by rw [hm, Nat.cast_sub hb, hd, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; ring)⟩

theorem generator_loop_spec (hr : Runs) (g : mid.p256.Scalar) (Q : P256Point) (hQ : p256OnCurve Q)
    (p : Int) (r : mid.p256.JacobianMontPoint) (hr0 : jrep (twin p256G Q 0 p) r)
    (iter : core.ops.range.Range Usize) (hs : iter.start.val = 0) (he : iter.end.val = rowCount)
    (radix : U8) (hrad : radix.val = 2^rowBits) :
    mid.p256.JacobianMontPoint.public_add_generator_loop iter g
      mid.p256.precomp.CURVE_GENERATOR_PRECOMP radix 0#u8 r ⦃ out =>
      jrep (twin p256G Q (scNat g) p) out ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_add_generator_loop
  have hl : g.val.length = 4 := g.property
  have hg : scNat g < 2^256 := by simpa [hl] using rind.spec.rsa.wordsNat_lt' g.val
  have hw67 : rowBits = 6 ∨ rowBits = 7 := by decide
  have hlast : rowBits * (rowCount - 1) = 252 := by decide
  have hrad' : 2^rowBits = (64:Nat) ∨ 2^rowBits = (128:Nat) := by decide
  apply loop.spec_decr_nat (fun x => rowCount - x.1.start.val)
    (fun x => x.1.start.val ≤ rowCount ∧ x.1.end.val = rowCount ∧ x.2.1 = g ∧ x.2.2.1.val ≤ 1 ∧
      (x.1.start.val = rowCount → x.2.2.1.val = 0) ∧
      jrep (twin p256G Q (generatorPrefix (scNat g) x.1.start.val x.2.2.1.val) p) x.2.2.2)
  · rintro ⟨it, g1, c, pt⟩ ⟨hs, he, hg1, hc, hec, hpt⟩
    simp only at hs he hg1 hc hec hpt ⊢
    subst g1
    unfold mid.p256.JacobianMontPoint.public_add_generator_loop.body
    step as ⟨o, next, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hn⟩ := ho
      simp only
      have hi : it.start.val < rowCount := by omega
      have hbound : it.start.val * rowBits ≤ 252 := by
        rw [mul_comm, ← hlast]; exact Nat.mul_le_mul_left _ (by omega)
      step as ⟨bit, hbit⟩
      change bit.val = it.start.val * rowBits at hbit
      step as ⟨word, hword⟩
      step as ⟨shift, hshift⟩
      step as ⟨a, ha⟩
      step as ⟨value, hv0, hvalue⟩
      have hchunk := wordsNat_chunk g.val hl word.val (by omega)
      have hbits := public_bits (scNat g) bit.val _ _ (by rw [← hword]; exact hchunk)
      have ha' : a = g.val[word.val]! := by rw [ha, getElem!_pos _ _ (by omega)]
      step as ⟨s, hsum⟩
      apply WP.spec_bind (Pₘ := fun x : core.ops.range.Range Usize × U64 =>
        x.1 = next ∧ x.2.val % 2^rowBits = scNat g / 2^bit.val % 2^rowBits)
      · rw [hbits, ← hshift, ← ha']
        split
        · split
          · have hw3 : word.val < 3 := by scalar_tac
            step as ⟨idx, hidx⟩
            step as ⟨b, hb⟩
            step as ⟨t, ht, _⟩
            step as ⟨y, _, hy⟩
            have hb' : b = g.val[word.val+1]! := by
              rw [hb, getElem!_pos _ _ (by omega)]; simp only [hidx]
            simp only [show word.val+1 < 4 by scalar_tac, ↓reduceIte]
            show (value ||| y).bv.toNat % 2^rowBits = _
            rw [UScalar.bv_or, hvalue, hy, ht, ← hb']
            exact window_hi a.bv b.bv shift.val (by omega)
          · simp only [bind_ok, WP.spec_ok, true_and, show ¬ word.val+1 < 4 by scalar_tac,
              ↓reduceIte, mul_zero, add_zero]
            rw [hv0, Nat.shiftRight_eq_div_pow]
        · simp only [WP.spec_ok, true_and]
          rw [low_window _ _ _ (by unfold rowBits; scalar_tac), hv0, Nat.shiftRight_eq_div_pow]
      rintro ⟨it2, v⟩ ⟨heit, hv⟩
      simp only at heit hv ⊢
      subst it2
      step as ⟨byte, hbyte⟩
      step as ⟨mask, hmask⟩
      step as ⟨win, hwin⟩
      have hv' : win.val = scNat g / 2^(rowBits * it.start.val) % 2^rowBits := by
        rw [hwin, UScalar.val_and, hmask, hrad, Nat.and_two_pow_sub_one_eq_mod, hbyte,
          UScalar.cast_val_eq, Nat.mod_mod_of_dvd _ (show 2^rowBits ∣ 2^UScalarTy.U8.numBits by decide),
          hv, hbit, mul_comm it.start.val]
      have hwb : win.val < 2^rowBits := by rw [hv']; exact Nat.mod_lt _ (by positivity)
      step as ⟨d, hd⟩
      step as ⟨half, hhalf⟩
      let neg := decide (d > half)
      have hneg : neg = true ↔ 2^rowBits / 2 < d.val := by simp [neg, hhalf, hrad]
      simp only [lift, bind_ok]
      apply WP.spec_bind (Pₘ := fun m : U8 => m.val = if neg then 2^rowBits - d.val else d.val)
      · split
        · step as ⟨m, hm⟩
          simp [neg, *]
        · simp [neg, *]
      intro m hm
      obtain ⟨hmb, hprefix⟩ := recode (scNat g) it.start.val c.val hc d.val
        (by rw [hd, hv']) neg hneg m.val hm
      have hcarry : (core.convert.num.FromU8Bool.from (decide (d > half))).val = neg.toNat := by
        unfold neg; cases decide (d > half) <;> rfl
      have hfinish : next.start.val = rowCount → neg.toNat = 0 := by
        intro h
        have e : it.start.val = rowCount - 1 := by omega
        have hle := generator_end (scNat g) hg c.val hc
        rw [← e, ← hv', ← hd] at hle
        have : neg = false := Bool.eq_false_iff.mpr (fun h => (not_lt_of_ge hle) (hneg.mp h))
        rw [this]; rfl
      split
      · rename_i hm0
        have hmn : m.val ≠ 0 := by simpa using hm0
        step as ⟨row, hrow⟩
        step with public_row_spec _ hi row.to_slice (by rw [Array.val_to_slice, hrow,
          getElem_eq_getElem! _ _ (by simp [rowCount] at *; omega)]) m hmn hmb as ⟨q, hq⟩
        apply WP.spec_bind (Pₘ := fun q' : mid.p256.AffineMontPoint =>
          p256Represents2 (p256ZPow p256G (if neg then -(2^(rowBits*it.start.val) * (m.val : Int))
            else 2^(rowBits*it.start.val) * m.val)) (pairNat q'.xy.val))
        · split
          · step with negate_y_spec _ _ hq as ⟨q', h⟩
            rw [p256Laws.neg_zpow _ p256OnCurve_G] at h
            simpa [neg, *] using h
          · simpa [neg, *] using hq
        intro q' hq'
        step with add_affine_spec hr pt q' _ _ (p256Laws.twin_onCurve _ _ p256OnCurve_G hQ _ _)
          (p256Laws.zpow_onCurve _ p256OnCurve_G _) hpt hq' as ⟨r', hr'⟩
        rw [p256Laws.twin_add_left _ _ p256OnCurve_G hQ, ← hprefix] at hr'
        simp only [hcarry]
        exact ⟨by omega, by rw [he1]; exact he, by cases neg <;> decide, hfinish, by rwa [hn], by omega⟩
      · rename_i hm0
        have hz : m.val = 0 := by simpa using hm0
        simp [hz] at hprefix
        simp only [WP.spec_ok, hcarry]
        exact ⟨by omega, by rw [he1]; exact he, trivial, by cases neg <;> decide, hfinish,
          by rwa [hn, hprefix], by omega⟩
    · obtain ⟨rfl, _⟩ := ho
      have heq : it.start.val = rowCount := by omega
      simp only [WP.spec_ok]
      rwa [hec heq, heq, generator_done _ hg] at hpt
  · simp [hs, he, generator_start, hr0, rowCount]

theorem generator_spec (hr : Runs) (g : mid.p256.Scalar) (Q : P256Point) (hQ : p256OnCurve Q)
    (p : Int) (r : mid.p256.JacobianMontPoint) (hr0 : jrep (p256ZPow Q p) r) :
    mid.p256.JacobianMontPoint.public_add_generator r g ⦃ out =>
      jrep (twin p256G Q (scNat g) p) out ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_add_generator
  step as ⟨radix, hrad, _⟩
  step as ⟨sl, hsl⟩
  apply generator_loop_spec hr g Q hQ p r _ { start := 0#usize, «end» := Slice.len sl } rfl
    (by simp [hsl, Slice.len, rowCount]) radix (by rw [hrad]; norm_num [U8.size, U8.numBits, rowBits, Nat.shiftLeft_eq])
  rw [twin, show p256ZPow p256G 0 = none from p256Laws.pow_zero p256G, p256Laws.mul_none _ (p256Laws.zpow_onCurve Q hQ p)]
  exact hr0

theorem sliced_multiply_spec (hr : Runs) (g p : mid.p256.Scalar) (Q : P256Point) (hQ : p256OnCurve Q)
    (table : Std.Array mid.p256.AffineMontPoint 16#usize) (ht : Slices Q table) :
    mid.p256.JacobianMontPoint.public_sliced_multiply g p table ⦃ r =>
      jrep (twin p256G Q (scNat g) (scNat p)) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_sliced_multiply
  step with scalar_naf_spec 4#u32 (by simp) p as ⟨ds, hv, hd⟩
  step with infinity_spec as ⟨zero, hz⟩
  step as ⟨digit, hdigit⟩
  rw [getElem_eq_getElem! _ _ (by simp)] at hdigit
  subst digit
  have hz' : jrep (p256ZPow Q 0) zero := by simpa [p256ZPow, p256Laws.pow_zero] using hz
  step with add_slice_digit_spec hr Q hQ table ht zero 0 hz' 12#usize 3 (by decide) rfl _
    (hd 256 (by decide)) as ⟨r, hr0⟩
  step as ⟨it, hit⟩
  step with columns_spec hr Q hQ table ht ds hd it (by rw [hit]; rfl) (by rw [hit]; decide) r
    (by rw [hit]; change jrep (p256ZPow Q (columns ds.val 64)) r
        rw [columns_top ds.val ds.property]; simpa using hr0) as ⟨q, hq⟩
  rw [hv] at hq
  exact generator_spec hr g Q hQ _ q hq


/-! ## Raw verification, `VerifyingKey::raw_ecdsa_verify` -/

end P256

/-- rind's debug-only check that an operation holds its entry guard passes,
as every caller holds one; release builds compile it out. -/
def Held : Prop := low.entry.Entry.assert_held = ok ()

/-- The one invariant of the cache in a P-256 signing key: X9.62's
uncompressed encoding of the key's scalar times G, in the first 65 bytes. -/
@[no_expose] def KeepsPublicKey (key : P256SigningKey) : Prop :=
  rind.reuseCache.Owns key.public_key fun ep =>
    ep.len.val = 65 ∧ p256PublicKey (P256.scNat key.private_key.scalar) (ep.bytes.val.take 65)

/-- `ReuseCache::new` gives a new key it. -/
theorem KeepsPublicKey.new : ∃ c, low.generic.reuse_cache.ReuseCache.new
    high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault = ok c ∧
    ∀ key : P256SigningKey, key.public_key = c → KeepsPublicKey key :=
  have ⟨c, hc, h⟩ := rind.reuseCache.new_exists high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault _
    (by simp [high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault.default]; rfl)
  ⟨c, hc, by rintro _ rfl; exact h _⟩

/-- Every read of the kept public key gives it, if the read's build does. -/
theorem KeepsPublicKey.get_or_build_now {F : Type} {key : P256SigningKey} (h : KeepsPublicKey key)
    {C : core.marker.Copy high.ecdsa.EncodedPoint} {D : core.default.Default high.ecdsa.EncodedPoint}
    (B : core.ops.function.FnOnce F Unit high.ecdsa.EncodedPoint) (build : F)
    (hbuild : B.call_once build () ⦃ ep =>
      ep.len.val = 65 ∧ p256PublicKey (P256.scNat key.private_key.scalar) (ep.bytes.val.take 65) ⦄) :
    low.generic.reuse_cache.ReuseCache.get_or_build_now C D B key.public_key build ⦃ ep =>
      ep.len.val = 65 ∧ p256PublicKey (P256.scNat key.private_key.scalar) (ep.bytes.val.take 65) ⦄ :=
  rind.reuseCache.get_or_build_now_spec B key.public_key build _ h hbuild

/-- A signing key whose private scalar is `d`, in [1, n). -/
def SigningKeyOf (key : P256SigningKey) (d : Nat) : Prop :=
  P256.scNat key.private_key.scalar = d ∧ 0 < d ∧ d < n256 ∧ KeepsPublicKey key

/-- The one invariant of the cache in a verifying key: the four slices of the
point the key holds. -/
@[no_expose] def Caches (key : mid.p256.VerifyingKey) : Prop :=
  rind.reuseCache.Owns key.slices fun t =>
    ∃ Q : P256Point, p256Represents2 Q (pairNat key.point.xy.val) ∧ P256.Slices Q t

/-- The default slices a verifying key's cache starts from. -/
theorem multiples_default : ∃ v, (core.default.DefaultArray 16#usize
    mid.p256.AffineMontPoint.Insts.CoreDefaultDefault).default = ok v :=
  ⟨_, by
    simp [core.default.DefaultArray.default, mid.p256.AffineMontPoint.Insts.CoreDefaultDefault.default]
    rfl⟩

/-- `ReuseCache::new` gives a new key it. -/
theorem Caches.new : ∃ c, low.generic.reuse_cache.ReuseCache.new
    (core.default.DefaultArray 16#usize mid.p256.AffineMontPoint.Insts.CoreDefaultDefault) = ok c ∧
    ∀ key : mid.p256.VerifyingKey, key.slices = c → Caches key :=
  have ⟨v, hv⟩ := multiples_default
  have ⟨c, hc, h⟩ := rind.reuseCache.new_exists _ v hv
  ⟨c, hc, by rintro _ rfl; exact h _⟩

/-- A verification finds no slices, or the four of the key's point. -/
theorem Caches.get_or_build {key : mid.p256.VerifyingKey} (h : Caches key) (hr : Runs) {Q : P256Point}
    (hQ : p256OnCurve Q) (hQo : P256OrderOf Q) (hpt : p256Represents2 Q (pairNat key.point.xy.val)) :
    low.generic.reuse_cache.ReuseCache.get_or_build
      (core.default.DefaultArray 16#usize mid.p256.AffineMontPoint.Insts.CoreDefaultDefault)
      mid.p256.VerifyingKey.raw_ecdsa_verify.closure.Insts.CoreOpsFunctionFnOnceTupleArrayAffineMontPoint16
      key.slices key ⦃ r => r = none ∨ ∃ t, r = some t ∧ P256.Slices Q t ⦄ := by
  refine WP.spec_mono (rind.reuseCache.get_or_build_spec
    mid.p256.VerifyingKey.raw_ecdsa_verify.closure.Insts.CoreOpsFunctionFnOnceTupleArrayAffineMontPoint16
    key.slices key _ h
    (WP.spec_mono (P256.build_slices_spec hr key.point Q hQ hQo hpt) fun _ ht => ⟨Q, hpt, ht⟩)) ?_
  rintro r (rfl | ⟨t, rfl, Q', hpt', ht⟩)
  · exact .inl rfl
  · exact .inr ⟨t, rfl, hpt'.2.2.symm.trans hpt.2.2 ▸ ht⟩

/-- A clone of a verifying key has the same point, and the invariant of it. -/
theorem vk_clone_spec (key : mid.p256.VerifyingKey) (hc : Caches key) :
    mid.p256.VerifyingKey.Insts.CoreCloneClone.clone key ⦃ key' =>
      key'.point = key.point ∧ Caches key' ⦄ := by
  obtain ⟨v, hv⟩ := multiples_default
  unfold mid.p256.VerifyingKey.Insts.CoreCloneClone.clone
  simp only [mid.p256.AffineMontPoint.Insts.CoreCloneClone.clone, bind_ok]
  step with rind.reuseCache.clone_spec _ _ v hv key.slices _ hc as ⟨rc, hrc⟩
  exact hrc

namespace P256

-- BEGIN vg
/-- `vg_verify`: pyca/verified-garbage's ECDSA verification of `r`, `s`, and
`e` under the point `Q`. -/
-- BEGIN x86_64
theorem vg_verify_spec (h : Runs) (vg : low.x86_64.p256_vg.P256) (point : mid.p256.AffineMontPoint)
-- END x86_64
/- BEGIN aarch64
theorem vg_verify_spec (h : Runs) (run : vg_p256_verify_exec) (vg : low.x86_64.p256_vg.P256)
    (point : mid.p256.AffineMontPoint)
END aarch64 -/
    (Q : P256Point) (hQ : p256OnCurve Q) (hpt : p256Represents2 Q (pairNat point.xy.val))
    (r s e : mid.p256.Scalar) :
    mid.p256.vg_verify vg point r s e ⦃ res =>
      (ecdsaP256Verifies Q (scNat e) (scNat r) (scNat s) ∧ res = core.result.Result.Ok ()) ∨
        (¬ ecdsaP256Verifies Q (scNat e) (scNat r) (scNat s) ∧
          res = core.result.Result.Err error.Error.BadSignature) ⦄ := by
  unfold mid.p256.vg_verify mid.p256.Scalar.as_bytes
  obtain ⟨hx, hy, hQe⟩ := hpt
  step*
  all_goals try (simp [*, Slice.length, Array.repeat, mid.p256.Scalar.BYTES]; done)
  have hs1l : s1.length = 64 := by simp [Slice.length, s1_post, Array.repeat]
  obtain ⟨hsig, hsigl⟩ := r_bytes_post4 r_bytes1 s_bytes1
    (by simp [r_bytes1_post, s2_post, mid.p256.Scalar.BYTES])
    (by simp [s_bytes1_post, s3_post, hs1l, mid.p256.Scalar.BYTES])
  have hsgv : (to_slice_mut_back (split_at_mut_back (r_bytes1, s_bytes1))).val = a.val ++ a1.val := by
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [← Slice.length, hsigl, hs1l]; rfl), hsig,
      r_bytes1_post, s2_post, s_bytes1_post, s3_post, Array.val_to_slice, Array.val_to_slice]
  step with as_bytes_uncompressed_spec h point hx hy as ⟨b, hb4, hbc⟩
  step with u64x4_to_be_spec e as ⟨c, hc⟩
-- BEGIN x86_64
  step with vg_p256_verify_spec as ⟨bb, hbb⟩
-- END x86_64
  -- aarch64: step with vg_p256_verify_spec run as ⟨bb, hbb⟩
  have hcb : some (vgNist.coords vgP256.C b.val) = Q := by
    rw [← hQe]; exact congrArg some hbc
  have hdec := vgNist.decode_bv vgP256.curve_matches b.val b.property hb4
  rw [vgBytes, vgBytes, vgBytes, vgNist.hashToInt_len vgP256.curve_matches c.val c.property, hc, hsgv] at hbb
  unfold VG.Spec.Ecdsa.verify at hbb
  rcases hd : VG.Spec.EcKey.decodePublicKey vgP256.C (b.val.map (·.bv)) with _ | Q'
  · rw [hd] at hdec; exact absurd (hcb ▸ hQ) hdec
  rw [hd] at hdec hbb
  obtain ⟨hon, hQ'⟩ := hdec
  have hr : VG.Spec.Weierstrass.ofBytes ((List.map (·.bv) (a.val ++ a1.val)).take vgP256.C.len) = scNat r := by
    rw [List.map_append, List.take_left' (by simp; rfl), vgNist.ofBytes_bv, a_post]
  have hs : VG.Spec.Weierstrass.ofBytes ((List.map (·.bv) (a.val ++ a1.val)).drop vgP256.C.len) = scNat s := by
    rw [List.map_append, List.drop_left' (by simp; rfl), vgNist.ofBytes_bv, a1_post]
  simp only [hr, hs] at hbb
  have hiff := vgNist.verifyWith_iff vgP256.curve_matches (by simp [n256]) Q' (hQ' ▸ hon) (scNat e) (scNat r) (scNat s)
  rw [hQ', hcb] at hiff
  subst hbb
  by_cases hv : ecdsaP256Verifies Q (scNat e) (scNat r) (scNat s)
  · simp [hiff.mpr hv, hv]
  · have : VG.Spec.Ecdsa.verifyWith vgP256.C Q' (scNat e) (scNat r) (scNat s) = false := by
      simpa using mt hiff.mp hv
    simp [this, hv]

-- END vg
/-- The ECDSA verification a key's raw check computes, for `r`, `s`, and
`e` the signature's scalars and the hash's. -/
theorem raw_verify_spec (_hr : Runs) (hvg : RunsP256) (key : mid.p256.VerifyingKey) (Q : P256Point)
    (hc : Caches key) (hQ : p256OnCurve Q) (hQo : P256OrderOf Q) (hpt : p256Represents2 Q (pairNat key.point.xy.val))
    (r s e : mid.p256.Scalar) (hr0 : 0 < scNat r) (hr : scNat r < n256) (hs0 : 0 < scNat s)
    (hs : scNat s < n256) (he : scNat e < n256) :
    mid.p256.VerifyingKey.raw_ecdsa_verify key r s e ⦃ res =>
      (ecdsaP256Verifies Q (scNat e) (scNat r) (scNat s) ∧ res = core.result.Result.Ok ()) ∨
        (¬ ecdsaP256Verifies Q (scNat e) (scNat r) (scNat s) ∧
          res = core.result.Result.Err error.Error.BadSignature) ⦄ := by
  unfold mid.p256.VerifyingKey.raw_ecdsa_verify
  step with hc.get_or_build _hr hQ hQo hpt as ⟨slices, hslices⟩
-- BEGIN vg
  -- aarch64: obtain ⟨hvg, hv⟩ := hvg
  obtain ⟨⟨t, ht⟩, -⟩ := hvg
  simp only [ht, bind_ok]
  split
  case' isTrue =>
    rcases t with _ | vg
-- BEGIN x86_64
    case some => exact vg_verify_spec _hr vg key.point Q hQ hpt r s e
-- END x86_64
    -- aarch64: case some => exact hv.verify _hr vg key.point Q hQ hpt r s e
  all_goals
    try simp only
-- END vg
  -- armv7: simp only [low.generic.p256_vg.P256.check, bind_ok]
  all_goals
    have hlt : ∀ x, x % n256 < n256 := fun x => Nat.mod_lt _ n256_pos
    step with scalar_inv_spec s hs0 hs as ⟨si, hsi, hssi⟩
    step with scalar_as_mont_spec si hsi as ⟨sm, hsm⟩
    step with scalar_as_mont_spec e he as ⟨em, hem⟩
    step with scalar_mont_mul_spec sm em (by rw [hsm]; exact hlt _) (by rw [hem]; exact hlt _) as ⟨s3, hs3⟩
    step with scalar_demont_spec s3 (by rw [hs3]; exact hlt _) as ⟨u1, hu1⟩
    step with scalar_as_mont_spec r hr as ⟨rm, hrm⟩
    step with scalar_mont_mul_spec sm rm (by rw [hsm]; exact hlt _) (by rw [hrm]; exact hlt _) as ⟨s5, hs5⟩
    step with scalar_demont_spec s5 (by rw [hs5]; exact hlt _) as ⟨u2, hu2⟩
    have hs' : (scNat s : ZMod n256) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hs0 hs
    have hsinv : (scNat si : ZMod n256) = (scNat s : ZMod n256)⁻¹ := by
      have := congrArg (fun x : Nat => (x : ZMod n256)) hssi
      simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_one] at this
      exact (inv_eq_of_mul_eq_one_right this).symm
    have hR := RInv_mul
    push_cast at hR
    have hu1v : scNat u1 = ((scNat e : ZMod n256) * (scNat s : ZMod n256)⁻¹).val := by
      apply val_of_eq _ _ (by rw [hu1]; exact hlt _)
      simp only [scNat] at *
      rw [hu1, hs3, hsm, hem]
      push_cast [ZMod.natCast_mod]
      rw [hsinv]
      set t : ZMod n256 := (2 ^ 256 : ZMod n256) * (n256RInv : ZMod n256)
      linear_combination (scNat s : ZMod n256)⁻¹ * (scNat e : ZMod n256) * (t + 1) * hR
    have hu2v : scNat u2 = ((scNat r : ZMod n256) * (scNat s : ZMod n256)⁻¹).val := by
      apply val_of_eq _ _ (by rw [hu2]; exact hlt _)
      simp only [scNat] at *
      rw [hu2, hs5, hsm, hrm]
      push_cast [ZMod.natCast_mod]
      rw [hsinv]
      set t : ZMod n256 := (2 ^ 256 : ZMod n256) * (n256RInv : ZMod n256)
      linear_combination (scNat s : ZMod n256)⁻¹ * (scNat r : ZMod n256) * (t + 1) * hR
    apply WP.spec_bind (Pₘ := fun pt => jrep (twin p256G Q (scNat u1) (scNat u2)) pt)
    · unfold mid.p256.AffineMontPoint.public_mul_base_add
      rcases slices with _ | table
      · simp only
        step with odd_multiples_spec _hr key.point Q hQ hQo hpt as ⟨odd, hodd⟩
        exact twin_multiply_spec _hr u1 u2 Q hQ odd hodd
      · exact sliced_multiply_spec _hr u1 u2 Q hQ table (by simpa using hslices)
    intro pt hpt
    rw [twin, show ((scNat u1 : Nat) : Int) = Int.ofNat (scNat u1) from rfl, show ((scNat u2 : Nat) : Int) = Int.ofNat (scNat u2) from rfl] at hpt
    simp only [p256ZPow] at hpt
    rw [hu1v, hu2v] at hpt
    unfold ecdsaP256Verifies nist.ecdsaVerifies
    dsimp only [p256Add, p256Pow] at hpt
    rcases hT : nist.add p256 (nist.pow p256 p256G ((scNat e : ZMod n256) * (scNat s : ZMod n256)⁻¹).val)
        (nist.pow p256 Q ((scNat r : ZMod n256) * (scNat s : ZMod n256)⁻¹).val) with _ | ⟨x, y⟩
    · rw [hT] at hpt
      step with is_infinity_spec pt none hpt as ⟨b, hb⟩
      rw [ite_eq_left (hb.mpr trivial)]
      simp only [WP.spec_ok]
      right
      simp
    · rw [hT] at hpt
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

/-! ## Verifying keys, `mid::p256::VerifyingKey` -/

/-- An X9.62 key's parse outcome: refused unless an uncompressed point on the
curve, with coordinates below p, and otherwise `good` of what it builds. -/
def x962Outcome {α : Type} (bytes : List U8) (good : α → Prop) (r : core.result.Result α error.Error) :
    Prop :=
  match bytes.head? with
  | none => r = .Err (.KeyRejected .WrongLength)
  | some b0 =>
    if b0 = 4#u8 then
      if bytes.length = 65 then
        if p256OnCurve (some (x962Coords bytes)) then ∃ a, r = .Ok a ∧ good a
        else r = .Err (.KeyRejected .NotOnCurve)
      else r = .Err (.KeyRejected .WrongLength)
    else r = .Err (.KeyRejected .Compressed)

/-- A verifying key for the point `Q`. -/
def VKey (Q : P256Point) (key : mid.p256.VerifyingKey) : Prop :=
  p256OnCurve Q ∧ Q ≠ none ∧ p256Represents2 Q (pairNat key.point.xy.val) ∧ Caches key

theorem vk_from_x962_spec (h : Runs) (hheld : Held) (bytes : Slice U8) :
    mid.p256.VerifyingKey.from_x962_uncompressed bytes ⦃ r =>
      x962Outcome bytes.val (VKey (some (x962Coords bytes.val))) r ⦄ := by
  unfold mid.p256.VerifyingKey.from_x962_uncompressed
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
    · by_cases hl : bytes.length = 65 <;> simp only [hl, ↓reduceIte] at hr ⊢
      · by_cases hon : p256OnCurve (some (x962Coords bytes.val)) <;> simp only [hon, ↓reduceIte] at hr ⊢
        · obtain ⟨pk, rfl, hpk⟩ := hr
          simp only
          obtain ⟨c, hcv, hco⟩ := Caches.new
          rw [hcv]
          simp only [bind_ok, WP.spec_ok]
          exact ⟨_, rfl, hon, by simp, hpk, hco _ rfl⟩
        · subst hr; simp
      · subst hr; simp
    · subst hr; simp

/-! ## The generic ECDSA layer, `high::ecdsa`, at P-256 -/

theorem from_bytes_reduced_spec (bytes : Slice U8) (hl : bytes.length = 32) :
    mid.p256.Scalar.Insts.RindHighCurveScalar.from_bytes_reduced bytes ⦃ sc =>
      scNat sc = beNat bytes.val % n256 ⦄ := by
  unfold mid.p256.Scalar.Insts.RindHighCurveScalar.from_bytes_reduced mid.p256.Scalar.from_bytes_reduced
  step with be_any_size_32_spec bytes hl as ⟨o, w, ho, hw⟩
  subst ho
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step as ⟨r, hr⟩
  simp only [core.result.Result.unwrap, WP.spec_ok]
  simp only [scNat] at *
  rw [hr, hw]

/-- Signature verification's outcome under the key `Q`, for the message's
digest `dg`: accepted if `sig` is 64 bytes, its halves big-endian r and s,
that verify over the digest's first 32 bytes, and otherwise refused. -/
def ecdsaVerifyOutcome (Q : P256Point) (dg sig : List U8) (r : core.result.Result Unit error.Error) : Prop :=
  (sig.length = 64 ∧ ecdsaP256Verifies Q (beNat (dg.take 32) % n256) (beNat (sig.take 32)) (beNat (sig.drop 32)) ∧
    r = .Ok ()) ∨
  (¬ (sig.length = 64 ∧
      ecdsaP256Verifies Q (beNat (dg.take 32) % n256) (beNat (sig.take 32)) (beNat (sig.drop 32))) ∧
    r = .Err .BadSignature)

theorem hash_to_scalar_spec (dg : Slice U8) (hdg : 32 ≤ dg.length) :
    high.ecdsa.hash_to_scalar P256C dg ⦃ r =>
      ∃ e, r = .Ok e ∧ scNat e = beNat (dg.val.take 32) % n256 ⦄ := by
  unfold high.ecdsa.hash_to_scalar
  simp only [mid.p256.Scalar.Insts.RindHighCurveScalar.LEN_BYTES, mid.p256.Scalar.BYTES, 
    bind_ok]
  apply WP.spec_bind (Pₘ := fun h32 : Slice U8 => h32.val = dg.val.take 32)
  · split
    · step as ⟨h32, hh32, _⟩
      simp [hh32, List.slice]
    · rename_i hle
      simp only [WP.spec_ok]
      rw [List.take_of_length_le]
      have : ¬ dg.length > 32 := by simpa [Slice.len] using hle
      simp only [Slice.length] at hdg this ⊢; omega
  intro h32 hh32
  have hl : h32.length = 32 := by
    simp only [Slice.length, hh32, List.length_take]; simp only [Slice.length] at hdg; omega
  step with from_bytes_reduced_spec h32 hl as ⟨e, he⟩
  rw [hh32] at he
  exact ⟨e, rfl, he⟩

theorem ecdsa_verify_spec (h : Runs) (hvg : RunsP256) {H Ctx St : Type}
    (hinst : high.hash.SignatureHash H Ctx St)
    (key : high.ecdsa.VerifyingKey high.curve.P256 mid.p256.StaticPrivateKey mid.p256.VerifyingKey mid.p256.Scalar)
    (Q : P256Point) (hk : VKey Q key.public_key) (hQo : P256OrderOf Q) (msg sig dg : Slice U8)
    (d : high.digest.Digest) (hd : hinst.HashInst.hash msg = ok d)
    (hdg' : high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg) (hdg : 32 ≤ dg.length) :
    high.ecdsa.VerifyingKey.verify P256C hinst key msg sig ⦃ r => ecdsaVerifyOutcome Q dg.val sig.val r ⦄ := by
  unfold high.ecdsa.VerifyingKey.verify
  step
  simp only [mid.p256.Scalar.Insts.RindHighCurveScalar.LEN_BYTES, mid.p256.Scalar.BYTES]
  step as ⟨i2, hi2⟩
  unfold ecdsaVerifyOutcome
  by_cases hlen : sig.length = 64
  · have hne : (sig.len != i2) = false := by
      simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; simp [Slice.len, hi2]
      simpa [Slice.length] using hlen
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen, true_and]
    have hsl : sig.val.length = 64 := hlen
    step as ⟨sr, hsr, _⟩
    have hsrv : sr.val = sig.val.take 32 := by rw [hsr]; simp [List.slice]
    unfold mid.p256.Scalar.Insts.RindHighCurveScalar.from_bytes_checked
    step with from_bytes_checked_spec sr as ⟨rr, hrr⟩
    rw [hsrv] at hrr
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      
      high.ecdsa.VerifyingKey.verify.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      
      high.ecdsa.VerifyingKey.verify.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    by_cases hra : 0 < beNat (sig.val.take 32) ∧ beNat (sig.val.take 32) < n256
    · rw [ite_eq_left hra] at hrr
      obtain ⟨scr, rfl, hscr⟩ := hrr
      simp only [bind_ok]
      step as ⟨ss, hss, _⟩
      have hssv : ss.val = sig.val.drop 32 := by simp [hss]
      step with from_bytes_checked_spec ss as ⟨rs, hrs⟩
      rw [hssv] at hrs
      by_cases hsa : 0 < beNat (sig.val.drop 32) ∧ beNat (sig.val.drop 32) < n256
      · rw [ite_eq_left hsa] at hrs
        obtain ⟨scs, rfl, hscs⟩ := hrs
        simp only [bind_ok]
        rw [hd]
        simp only [bind_ok]
        rw [hdg']
        simp only [bind_ok]
        step with hash_to_scalar_spec dg hdg as ⟨r4, e, hr4, he⟩
        subst hr4
        simp only [bind_ok, mid.p256.VerifyingKey.Insts.RindHighCurvePublicKeyScalar.raw_ecdsa_verify]
        obtain ⟨hQ, -, hpt, hc⟩ := hk
        apply WP.spec_mono (raw_verify_spec h hvg key.public_key Q hc hQ hQo hpt scr scs e
          (by unfold scNat; rw [hscr]; exact hra.1) (by unfold scNat; rw [hscr]; exact hra.2)
          (by unfold scNat; rw [hscs]; exact hsa.1) (by unfold scNat; rw [hscs]; exact hsa.2)
          (by rw [he]; exact Nat.mod_lt _ n256_pos))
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

/-- `ecdsa::VerifyingKey::from_x962_uncompressed` at P-256. -/
theorem ecdsa_vk_from_x962_spec (h : Runs) (hheld : Held) (bytes : Slice U8) :
    high.ecdsa.VerifyingKey.from_x962_uncompressed P256C bytes ⦃ r =>
      x962Outcome bytes.val (fun key => VKey (some (x962Coords bytes.val)) key.public_key) r ⦄ := by
  unfold high.ecdsa.VerifyingKey.from_x962_uncompressed
  step
  simp only [P256C, 
    mid.p256.VerifyingKey.Insts.RindHighCurvePublicKeyScalar,
    mid.p256.VerifyingKey.Insts.RindHighCurvePublicKeyScalar.from_x962_uncompressed]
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

theorem x_scalar_spec (k : mid.p256.StaticPrivateKey) (h : Runs) (hvg : RunsP256) (hk : scNat k.scalar < n256) (x y : Nat)
    (hq : p256Pow p256G (scNat k.scalar) = some (x, y)) (hc : p256OnCurve (some (x, y))) :
    mid.p256.StaticPrivateKey.public_key_x_scalar k ⦃ r => scNat r = x % n256 ⦄ := by
  unfold mid.p256.StaticPrivateKey.public_key_x_scalar mid.p256.AffineMontPoint.x_scalar
  step
-- BEGIN vg
  -- aarch64: obtain ⟨hvg, hv⟩ := hvg
  obtain ⟨-, t, ht⟩ := hvg
  simp only [ht, bind_ok]
  rcases t with _ | vg
  swap
-- BEGIN x86_64
  · step with vg_public_key_spec h vg k hk x y hq hc as ⟨b, hb4, hbc⟩
-- END x86_64
  -- aarch64: · step with hv.public_key h vg k hk x y hq hc as ⟨b, hb4, hbc⟩
    simp only [mid.p256.Scalar.BYTES]
    step as ⟨i, hi⟩
    step as ⟨sl, hsl, hsll⟩
    have hbl : b.val.length = 65 := b.property
    have hslv : beNat sl.val = x := by
      have := congrArg Prod.fst hbc
      simp only [x962Coords] at this
      rw [← this, hsl, Array.val_to_slice]
      simp [hi]
    show mid.p256.Scalar.Insts.RindHighCurveScalar.from_bytes_reduced sl ⦃ _ ⦄
    apply WP.spec_mono (from_bytes_reduced_spec sl (by rw [hsll]; simp [hi]))
    intro r hr
    rw [hr, hslv]
  simp only
-- END vg
  -- armv7: simp only [low.generic.p256_vg.P256.check_public_key, bind_ok]
  step with public_point_spec h k hk x y hq hc as ⟨pt, hpt⟩
  have hp : 0 < p256 := p256_pos
  step with as_bytes_uncompressed_spec h pt (by rw [hpt]; exact Nat.mod_lt _ hp)
    (by rw [hpt]; exact Nat.mod_lt _ hp) as ⟨b, hb4, hbc⟩
  rw [hpt] at hbc
  simp only [rinv_tomont _ hc.1, rinv_tomont _ hc.2.1] at hbc
  simp only [mid.p256.Scalar.BYTES]
  step as ⟨i, hi⟩
  step as ⟨sl, hsl, hsll⟩
  have hbl : b.val.length = 65 := b.property
  have hslv : beNat sl.val = x := by
    have := congrArg Prod.fst hbc
    simp only [x962Coords] at this
    rw [← this, hsl, Array.val_to_slice]
    simp [hi]
  show mid.p256.Scalar.Insts.RindHighCurveScalar.from_bytes_reduced sl ⦃ _ ⦄
  apply WP.spec_mono (from_bytes_reduced_spec sl (by rw [hsll]; simp [hi]))
  intro r hr
  rw [hr, hslv]

@[step]
theorem is_zero_spec (a : mid.p256.Scalar) :
    mid.p256.Scalar.is_zero a ⦃ b => b ↔ scNat a = 0 ⦄ := by
  unfold mid.p256.Scalar.is_zero mid.p256.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨b, hb⟩
  have : wordsNat (Array.repeat 4#usize core.default.DefaultU64.default).val = 0 := by
    simp [wordsNat, Array.repeat, Nat.ofDigits, core.default.DefaultU64.default]
  rw [hb, this]
  simp [scNat]

end P256

namespace P256

/-- A generated key is in [1, n), and generation refuses only with `RngFailed`. -/
def Keygen (res : core.result.Result mid.p256.PrivateKey error.Error) : Prop :=
  (∀ k, res = .Ok k → 0 < wordsNat k.scalar.val ∧ wordsNat k.scalar.val < n256) ∧
    ∀ e, res = .Err e → e = .RngFailed

/-- `p256::StaticPrivateKey::generate`, P-256's `generate_random_key`. -/
theorem static_generate_spec (h : Runs) {T : Type} (inst : mid.rng.RandomSource T) {Inv : T → Prop}
    (hd : DrawsAt inst 32#usize Inv)
    (rng : T) (hrng : Inv rng) : mid.p256.StaticPrivateKey.generate inst rng ⦃ res => Keygen res.1 ∧ Inv res.2 ⦄ := by
  have hk := drawKey_spec inst (P := fun k : mid.p256.PrivateKey => 0 < wordsNat k.scalar.val ∧ wordsNat k.scalar.val < n256)
    hd (fun a => WP.spec_mono (read_draw_spec a) (by
      rintro _ (⟨hv, k, rfl, hk⟩ | ⟨-, e, rfl⟩) k' h
      · cases h; rw [hk]; exact hv
      · cases h)) 64 rng hrng
  unfold mid.p256.StaticPrivateKey.generate mid.p256.PrivateKey.generate
  step with new_secret_spec h
  step with new_secret_spec h
  rw [generate_loop_eq]
  step with hk as ⟨r, rng', hk, he, hn⟩
  rcases r with k | e <;>
    simp only [core.result.Result.map, mid.p256.StaticPrivateKey.constructor,
      P.Insts.CoreOpsFunctionFnOnceTuplePrivateKeyStaticPrivateKey.call_once, bind_ok, WP.spec_ok] <;>
    exact ⟨⟨hk, he⟩, hn⟩

/-- The nonce loop: if it returns a signature, it is (r, s) for some nonce in
[1, n), with neither zero. -/
theorem sign_nonces_spec (h : Runs) (hvg : RunsP256) {T : Type}
    (inst : mid.rng.RandomSource T) {Inv : T → Prop} (hdr : DrawsAt inst 32#usize Inv)
    (key : high.ecdsa.SigningKey high.curve.P256 mid.p256.StaticPrivateKey mid.p256.VerifyingKey mid.p256.Scalar)
    (hd : scNat key.private_key.scalar < n256)
    (e : mid.p256.Scalar) (he : scNat e < n256) (rng : {x // Inv x}) :
    high.ecdsa.SigningKey.sign_with_nonces_loop P256C inst key e rng.val ⦃ res =>
      (∀ rs, res.1 = .Ok rs → ∃ k, 0 < k ∧ k < n256 ∧
        ecdsaP256Sign (scNat key.private_key.scalar) k (scNat e) = some (scNat rs.1, scNat rs.2) ∧
        scNat rs.1 ≠ 0 ∧ scNat rs.2 ≠ 0) ∧ ∀ err, res.1 = .Err err → err = .RngFailed ⦄div := by
  unfold high.ecdsa.SigningKey.sign_with_nonces_loop
  revert rng
  dspec_induction loop
  intros loop' ih x
  simp only
  unfold high.ecdsa.SigningKey.sign_with_nonces_loop.body
  simp only [
    high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key,
    mid.p256.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.public_key_x_scalar,
    mid.p256.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.raw_ecdsa_sign,
    mid.p256.Scalar.Insts.RindHighCurveScalar.is_zero]
  step with static_generate_spec h inst hdr x.val x.property as ⟨res, hres, hn⟩
  obtain ⟨hok, herr⟩ := hres
  obtain ⟨rr, nx⟩ := res
  simp only at hok herr ⊢
  rcases rr with k | err
  · obtain ⟨hk0, hk⟩ := hok k rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨x, y, hq, hc⟩ := g_mult _ hk0 hk
    step with x_scalar_spec k h hvg hk x y hq hc as ⟨r1, hr1⟩
    step as ⟨b, hb⟩
    split
    · rename_i hbt
      simp only [bind_ok]
      exact ih ⟨nx, hn⟩
    · rename_i hbf
      have hr0 : scNat r1 ≠ 0 := fun h0 => hbf (hb.mpr h0)
      step with raw_ecdsa_sign_spec key.private_key k e r1 hd hk0 hk he (by rw [hr1]; exact Nat.mod_lt _ n256_pos)
        as ⟨s1, hs1⟩
      step as ⟨b1, hb1⟩
      split
      · simp only [bind_ok]
        exact ih ⟨nx, hn⟩
      · rename_i hb1f
        have hs0 : scNat s1 ≠ 0 := fun h0 => hb1f (hb1.mpr h0)
        simp only [bind_ok, WP.dspec_ok]
        refine ⟨fun rs hrs => ?_, fun err h => by cases h⟩
        cases hrs
        refine ⟨scNat k.scalar, hk0, hk, ?_, hr0, hs0⟩
        simp only [ecdsaP256Sign, nist.ecdsaSign, hq, hr1, hs1]
  · simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.dspec_ok]
    refine ⟨(fun rs h => nomatch h), fun e2 h => ?_⟩
    simp only [core.convert.FromSame.from, core.result.Result.Err.injEq] at h
    rw [← h]; exact herr err rfl

@[step]
theorem write_bytes_spec (sc : mid.p256.Scalar) (target : Slice U8) (hl : target.length = 32) :
    mid.p256.Scalar.Insts.RindHighCurveScalar.write_bytes sc target ⦃ r =>
      r.length = 32 ∧ beNat r.val = scNat sc ⦄ := by
  unfold mid.p256.Scalar.Insts.RindHighCurveScalar.write_bytes mid.p256.Scalar.as_bytes
  step as ⟨a, ha⟩
  step as ⟨sl, hsl⟩
  step as ⟨r, hr⟩
  refine ⟨by simp [Slice.length, hr, hsl], ?_⟩
  rw [hr, hsl, Array.val_to_slice, ha]

theorem encode_spec (k : mid.p256.StaticPrivateKey) (out : Slice U8) (hl : 32 ≤ out.length) :
    mid.p256.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.encode k out ⦃ r =>
      ∃ sl, r.1 = .Ok sl ∧ sl.length = 32 ⦄ := by
  unfold mid.p256.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.encode
  simp only [core.slice.Slice.get_mut, 
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  rw [ite_eq_left (by simp; omega)]
  simp only [bind_ok, mid.p256.StaticPrivateKey.secret_bytes, mid.p256.PrivateKey.secret_bytes,
    mid.p256.Scalar.as_bytes]
  step*

end P256

/-- RFC 6979 starts in a valid state for the signing inputs and preserves
it over every scalar draw. No claim about an arbitrary generator state is needed. -/
def Drbg {H C S : Type} (inst : high.hash.Hash H C S) (n : Usize) : Prop :=
  ∃ Inv, (∀ a b c : Slice U8, a.length = n.val → b.length = n.val → c.length = 16 →
    high.hmac_drbg.Rfc6979.new inst a b c ⦃ g => Inv g ⦄) ∧
    DrawsAt (high.hmac_drbg.Rfc6979.Insts.RindMidRngRandomSource inst) n Inv

namespace P256

/-- An ECDSA signature's outcome, for private key `d` and the hash's integer
`e`: 64 bytes at the start of the output, the big-endian r and s of some
nonce in [1, n), neither zero; refused if the output is short, a nonce draw
fails, or none of a nonce's 64 draws is in [1, n). -/
def ecdsaSignOutcome (d e : Nat) (outLen : Nat)
    (r : core.result.Result (Slice U8) error.Error × Slice U8) : Prop :=
  (∀ out, r.1 = .Ok out → out.length = 64 ∧ r.2.length = outLen ∧ r.2.val.take 64 = out.val ∧
    ∃ k, 0 < k ∧ k < n256 ∧
    ecdsaP256Sign d k e = some (beNat (out.val.take 32), beNat (out.val.drop 32)) ∧
    beNat (out.val.take 32) ≠ 0 ∧ beNat (out.val.drop 32) ≠ 0) ∧
  ∀ err, r.1 = .Err err → (outLen < 64 ∧ err = .WrongLength) ∨ err = .RngFailed

theorem p256c_len : P256C.ScalarInst.LEN_BYTES = ok 32#usize := by
  simp only [
    mid.p256.Scalar.Insts.RindHighCurveScalar.LEN_BYTES,
    mid.p256.Scalar.BYTES]

theorem get_mut_rangeTo (s : Slice U8) (r : core.ops.range.RangeTo Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s r =
      core.slice.index.SliceIndexRangeToUsizeSlice.get_mut r s := rfl

theorem rfc6979_spec (h : Runs) (hvg : RunsP256) {H Ctx St : Type}
    (hinst : high.hash.Hash H Ctx St) (hdrbg : Drbg hinst 32#usize)
    (key : high.ecdsa.SigningKey high.curve.P256 mid.p256.StaticPrivateKey mid.p256.VerifyingKey mid.p256.Scalar)
    (hd : scNat key.private_key.scalar < n256)
    (msg random sig dg : Slice U8) (hrnd : random.length = 16) (d : high.digest.Digest) (hhash : hinst.hash msg = ok d)
    (hdg' : high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg) (hdg : 32 ≤ dg.length) :
    high.ecdsa.SigningKey.rfc6979_sign_with_random P256C hinst key msg random sig ⦃ r =>
      ecdsaSignOutcome (scNat key.private_key.scalar) (beNat (dg.val.take 32) % n256) sig.length r ⦄div := by
  unfold high.ecdsa.SigningKey.rfc6979_sign_with_random
  rw [p256c_len]
  simp only [bind_ok]
  step as ⟨i1, hi1⟩
  rw [get_mut_rangeTo]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.get_mut
  have hsl' : sig.val.length = sig.length := rfl
  by_cases hlen : 64 ≤ sig.length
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
  step with encode_spec key.private_key s (by simp [Slice.length, hs, Array.repeat]) as ⟨er, eb, sl, hsl, hslLen⟩
  rw [hsl]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [hdg']
  simp only [bind_ok]
  step with hash_to_scalar_spec dg hdg as ⟨r1, e, hr1, he⟩
  subst hr1
  simp only [bind_ok]
  step as ⟨s2, back2, hs2, hs2l, hback2⟩
  step with write_bytes_spec e s2 (by simp [Slice.length, hs2, Array.repeat, List.slice]) as ⟨s3, hs3l, hs3⟩
  step as ⟨s4, hs4, hs4l⟩
  obtain ⟨Inv, seed, draws⟩ := hdrbg
  step with seed sl s4 random hslLen (by scalar_tac) hrnd as ⟨g, hg⟩
  simp only [high.ecdsa.SigningKey.sign_with_nonces]
  apply WP.dspec_bind (sign_nonces_spec h hvg _ draws key hd e (by rw [he]; exact Nat.mod_lt _ n256_pos) ⟨g, hg⟩)
  rintro ⟨r2, g2⟩ ⟨hr2ok, hr2err⟩
  simp only at hr2ok hr2err
  simp only [uncurry]
  rcases r2 with ⟨rr, ss⟩ | err
  · obtain ⟨k, hk0, hk, hsign, hr0, hs0⟩ := hr2ok _ rfl
    simp only [bind_ok]
    step as ⟨s6, back6, hs6, hs6l, hback6⟩
    · simp [Slice.length, List.slice, hi1]; omega
    step with write_bytes_spec rr s6 (by rw [hs6l]) as ⟨s7, hs7l, hs7⟩
    set O := List.slice 0 i1.val sig.val with hOdef
    have hOl : O.length = 64 := by simp [hOdef, List.slice, hi1]; omega
    have h6 : (back6 s7).val = s7.val ++ O.drop 32 := by
      rw [hback6, Slice.from_val]
      have := setSlice!_append [] (O.take 32) (O.drop 32) s7.val (by simp [Slice.length] at hs7l; simp [hs7l, hOl])
      simp only [List.nil_append, List.take_append_drop, List.length_nil] at this
      rw [← this]
    have hs7l' : s7.val.length = 32 := hs7l
    have hb6l : (back6 s7).val.length = 64 := by simp [h6, hs7l', hOl]
    step as ⟨s8, back8, hs8, hs8l, hback8⟩
    have hs8v : s8.length = 32 := by rw [hs8l]; simp only [Slice.length, hb6l]
    step with write_bytes_spec ss s8 hs8v as ⟨s9, hs9l, hs9⟩
    have h8 : (back8 s9).val = s7.val ++ s9.val := by
      rw [hback8, h6]
      have := setSlice!_append s7.val (O.drop 32) [] s9.val (by simp [Slice.length] at hs9l; simp [hs9l, hOl])
      simp only [List.append_nil, hs7l'] at this
      exact this
    step as ⟨i2, hi2⟩
    have hs9l' : s9.val.length = 32 := hs9l
    step as ⟨s10, hs10, hs10l⟩
    · simp [Slice.length, h8, hi2, hs7l', hs9l']
    simp only [WP.dspec_ok, ecdsaSignOutcome]
    have hv : s10.val = s7.val ++ s9.val := by
      rw [hs10, h8, hi2]; simp [List.slice, hs7l', hs9l']
    refine ⟨fun out hout => ?_, fun err h => nomatch h⟩
    cases hout
    have hb8 : (back8 s9).val.length = 64 := by simp [h8, hs7l', hs9l']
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

end P256

namespace P256

/-- `ecdsa::SigningKey::sign` at P-256. -/
theorem ecdsa_sign_spec (h : Runs) (hvg : RunsP256) (hfill : getrandom.Returns 16#usize)
    {H Ctx St : Type} (hinst : high.hash.SignatureHash H Ctx St) (hdrbg : Drbg hinst.HashInst 32#usize)
    (key : high.ecdsa.SigningKey high.curve.P256 mid.p256.StaticPrivateKey mid.p256.VerifyingKey mid.p256.Scalar)
    (hd : scNat key.private_key.scalar < n256)
    (msg sig dg : Slice U8) (d : high.digest.Digest) (hhash : hinst.HashInst.hash msg = ok d)
    (hdg' : high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d = ok dg) (hdg : 32 ≤ dg.length) :
    high.ecdsa.SigningKey.sign P256C hinst key msg sig ⦃ r =>
      ecdsaSignOutcome (scNat key.private_key.scalar) (beNat (dg.val.take 32) % n256) sig.length r ⦄div := by
  unfold high.ecdsa.SigningKey.sign mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  step
  simp only [Array.to_slice_mut, lift, bind_ok, uncurry]
  obtain ⟨fr, fs, hf⟩ := getrandom.fill_returns hfill
  rw [hf]
  simp only [bind_ok]
  rcases fr with _ | ferr
  · simp only [core.result.Result.map_err, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact rfc6979_spec h hvg hinst.HashInst hdrbg key hd msg ((Array.repeat 16#usize 0#u8).from_slice fs).to_slice sig dg
      (by simp only [Slice.length, Array.val_to_slice]; exact ((Array.repeat 16#usize 0#u8).from_slice fs).property) d hhash hdg' hdg
  · simp only [core.result.Result.map_err, uncurry, bind_tc_ok, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ecdsaSignOutcome]
    simp

end P256

end rind.x86_64
