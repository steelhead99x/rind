module
public import Rind.X86_64.MlKem.Funs
public import Rind.MlKem
@[expose] public section

open Aeneas Aeneas.Std Result Spec.MLKEM rind.x86_64.mlkem

/-!
# Portable ML-KEM coefficient reduction and Montgomery conversion

The fallback on x86_64 without AVX2 uses the same coefficient arithmetic as
mlkem-native's portable C. These specifications are about the translation of
rind's Rust and use FIPS 203's field `Zq` (§2.4.1).
-/

namespace rind.x86_64.MlKemPortable

open mlkem.low.generic.mlkem_poly

theorem i16_bounds (a : I16) : -32768 ≤ a.val ∧ a.val < 32768 := by
  scalar_tac

theorem bmod16_eq {a : ℤ} (lo : -32768 ≤ a) (hi : a < 32768) :
    a.bmod 65536 = a :=
  Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds 15 a lo hi

theorem bmod32_eq {a : ℤ} (lo : -2147483648 ≤ a) (hi : a < 2147483648) :
    a.bmod 4294967296 = a :=
  Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds 31 a lo hi

/-- Barrett reduction keeps the coefficient modulo q and centers it. The
16-bit multiply may wrap, but its subsequent subtraction recovers the exact
centered difference. -/
theorem barrett_reduce_spec (a : I16) :
    barrett_reduce a ⦃ r => -1664 ≤ r.val ∧ r.val ≤ 1664 ∧ (r.val : Zq) = (a.val : Zq) ⦄ := by
  have ha := i16_bounds a
  unfold barrett_reduce
  step as ⟨a32, ha32⟩
  have ha32val : a32.val = a.val := by simp [ha32]
  step as ⟨product, hproduct⟩
  have hp : product.val = 20159 * a.val := by
    rw [hproduct, core.num.I32.wrapping_mul_val_eq, ha32val, barrett_reduce.MAGIC]
    change (20159 * a.val).bmod 4294967296 = _
    exact bmod32_eq (by omega) (by omega)
  step as ⟨bias, hbias, _⟩
  have hb : bias.val = 33554432 := hbias.trans (by
    rw [I32.size, I32.numBits]
    decide +kernel)
  step as ⟨biased, hbiased⟩
  have hbb : biased.val = 20159 * a.val + 33554432 := by
    rw [hbiased, core.num.I32.wrapping_add_val_eq, hp, hb]
    change (20159 * a.val + 33554432).bmod 4294967296 = _
    exact bmod32_eq (by omega) (by omega)
  step as ⟨t, ht, _⟩
  have htval : t.val = (20159 * a.val + 33554432) / 67108864 := by
    rw [ht, hbb, Int.shiftRight_eq_div_pow]
    rfl
  step as ⟨t16, ht16⟩
  have ht16val : t16.val = t.val := by
    rw [ht16, IScalar.cast_val_eq]
    change t.val.bmod 65536 = _
    exact bmod16_eq (by omega) (by omega)
  step as ⟨multiple, hmultiple⟩
  have hm : multiple.val = (t.val * 3329).bmod 65536 := by
    rw [hmultiple, core.num.I16.wrapping_mul_val_eq, ht16val, Q]
    rfl
  have hr : -1664 ≤ a.val - t.val * 3329 ∧ a.val - t.val * 3329 ≤ 1664 := by
    omega
  simp only [core.num.I16.wrapping_sub_val_eq, hm, show (2 ^ 16 : ℕ) = 65536 by decide, Int.sub_bmod_bmod]
  rw [bmod16_eq (by omega) (by omega)]
  exact ⟨hr.1, hr.2, by push_cast; norm_num⟩

/-- Montgomery reduction gives a representative of `a * 2⁻¹⁶` for any input
whose difference from `t * q` cannot overflow: `65536 * r` is `a` less a
multiple `t * q` of `q` with `|t| ≤ 2 ^ 15`. -/
theorem montgomery_reduce_spec' (a : I32) (ha : |a.val| ≤ 2038398975) :
    montgomery_reduce a ⦃ r =>
      |65536 * r.val - a.val| ≤ 109084672 ∧ (65536 : Zq) * (r.val : Zq) = (a.val : Zq) ⦄ := by
  have ha' := abs_le.mp ha
  unfold montgomery_reduce
  step as ⟨lo, hlo⟩
  have hl : (lo.val : ℤ) = a.val % 65536 := by
    rw [hlo, IScalar.hcast_val_eq]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  step as ⟨product, hproduct⟩
  have hp : (product.val : ℤ) = (a.val * 62209) % 65536 := by
    rw [hproduct, montgomery_reduce.QINV]
    change (((lo.val * 62209) % 65536 : ℕ) : ℤ) = _
    rw [Int.natCast_emod, Int.natCast_mul, hl]
    exact (Int.mul_emod a.val 62209 65536).symm
  step as ⟨t, ht⟩
  have htv : t.val = (a.val * 62209).bmod 65536 := by
    rw [ht, UScalar.hcast_val_eq]
    change (product.val : ℤ).bmod 65536 = _
    rw [hp]
    exact Int.emod_bmod _ 65536
  have htb := i16_bounds t
  step as ⟨t32, ht32⟩
  have ht32val : t32.val = t.val := by simp [ht32]
  step as ⟨q32, hq32⟩
  have hq : q32.val = 3329 := by rw [hq32, Q]; decide
  step as ⟨multiple, hmultiple⟩
  have hm : multiple.val = t.val * 3329 := by
    rw [hmultiple, core.num.I32.wrapping_mul_val_eq, ht32val, hq]
    change (t.val * 3329).bmod 4294967296 = _
    exact bmod32_eq (by omega) (by omega)
  step as ⟨difference, hdifference⟩
  have hd : difference.val = a.val - t.val * 3329 := by
    rw [hdifference, core.num.I32.wrapping_sub_val_eq, hm]
    change (a.val - t.val * 3329).bmod 4294967296 = _
    exact bmod32_eq (by omega) (by omega)
  obtain ⟨k, hk⟩ := Int.dvd_bmod_sub_self (x := a.val * 62209) (m := 65536)
  rw [← htv] at hk
  -- 62209 * 3329 = 1 + 3160 * 65536, so the shift divides exactly.
  have hdiv : 65536 ∣ difference.val := ⟨-3160 * a.val - k * 3329, by omega⟩
  step as ⟨quotient, hquotient, _⟩
  have hqr : quotient.val = difference.val / 65536 := by
    rw [hquotient, Int.shiftRight_eq_div_pow]
    rfl
  have hexact : 65536 * quotient.val = difference.val := by
    rw [hqr, Int.mul_ediv_cancel_of_dvd hdiv]
  have hbounds : -32768 ≤ quotient.val ∧ quotient.val < 32768 := by omega
  simp only [IScalar.cast_val_eq, show (2 ^ min IScalarTy.I16.numBits IScalarTy.I32.numBits : ℕ) = 65536 by decide]
  rw [bmod16_eq hbounds.1 hbounds.2]
  refine ⟨abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
  have hcast := congrArg (fun x : ℤ => (x : Zq)) (hexact.trans hd)
  push_cast at hcast
  simpa using hcast

/-- Montgomery reduction gives a representative of `a * 2⁻¹⁶` in
`[-3328, 3328]` for the input interval used by the portable arithmetic. -/
theorem montgomery_reduce_spec (a : I32) (ha : -109084672 < a.val ∧ a.val < 109084672) :
    montgomery_reduce a ⦃ r =>
      -3328 ≤ r.val ∧ r.val ≤ 3328 ∧ (65536 : Zq) * (r.val : Zq) = (a.val : Zq) ⦄ := by
  apply WP.spec_mono (montgomery_reduce_spec' a (abs_le.mpr ⟨by omega, by omega⟩))
  intro r ⟨hb, hc⟩
  have := abs_le.mp hb
  exact ⟨by omega, by omega, hc⟩

/-- Field multiplication, scaled by `2^-16`: `65536 * r` is `a * b` less a
multiple `t * q` of `q` with `|t| ≤ 2 ^ 15`. -/
theorem fqmul_spec' (a b : I16) :
    fqmul a b ⦃ r =>
      |65536 * r.val - a.val * b.val| ≤ 109084672 ∧
        (65536 : Zq) * (r.val : Zq) = (a.val : Zq) * (b.val : Zq) ⦄ := by
  have ha := i16_bounds a
  have hb := i16_bounds b
  have haa : |a.val| ≤ 32768 := abs_le.mpr ⟨ha.1, by omega⟩
  have hbb : |b.val| ≤ 32768 := abs_le.mpr ⟨hb.1, by omega⟩
  have hbound : |a.val * b.val| ≤ 1073741824 := by
    rw [abs_mul]
    exact mul_le_mul haa hbb (abs_nonneg _) (by decide)
  have hab := abs_le.mp hbound
  unfold fqmul
  step as ⟨a32, ha32⟩
  step as ⟨b32, hb32⟩
  step as ⟨p, hp⟩
  have hprod : p.val = a.val * b.val := by
    rw [hp, core.num.I32.wrapping_mul_val_eq]
    simp only [ha32, hb32, IScalar.val_mod_pow_greater_numBits _ _ (by decide : IScalarTy.I16.numBits ≤ IScalarTy.I32.numBits)]
    exact bmod32_eq (by omega) (by omega)
  apply WP.spec_mono (montgomery_reduce_spec' p (abs_le.mpr ⟨by omega, by omega⟩))
  intro r hr
  exact ⟨by rw [← hprod]; exact hr.1, by rw [hr.2, hprod, Int.cast_mul]⟩

/-- Field multiplication by a centered constant, scaled by `2^-16`. -/
theorem fqmul_spec (a b : I16) (hb : |b.val| ≤ 1664) :
    fqmul a b ⦃ r =>
      -3328 ≤ r.val ∧ r.val ≤ 3328 ∧ (65536 : Zq) * (r.val : Zq) = (a.val : Zq) * (b.val : Zq) ⦄ := by
  have ha := i16_bounds a
  have haa : |a.val| ≤ 32768 := abs_le.mpr ⟨ha.1, by omega⟩
  have hbound : |a.val * b.val| ≤ 54525952 := by
    rw [abs_mul]
    exact mul_le_mul haa hb (abs_nonneg _) (by decide)
  have hab := abs_le.mp hbound
  apply WP.spec_mono (fqmul_spec' a b)
  intro r ⟨h1, h2⟩
  have := abs_le.mp h1
  exact ⟨by omega, by omega, h2⟩

/-- The value barrier `low::ct::opaque` on an `i16` is the identity: it sign
extends the value to a `u32` and truncates it back. -/
private theorem opaque_i16 (x : I16) : low.ct.opaque I16.Insts.RindLowCtOpaque x = ok x := by
  simp only [low.ct.opaque, I16.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32, lift, bind_ok]
  congr 1
  rw [IScalar.eq_equiv_bv_eq, UScalar.hcast_bv_eq, IScalar.hcast_bv_eq]
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [show i < 32 by simp at hi; omega, show i < 16 by simpa using hi, BitVec.getLsbD_eq_getElem]

private def canonical (x : I16) : Result I16 := do
  let t ← barrett_reduce x
  let mask ← t >>> 15#i32
  let sign ← low.ct.opaque I16.Insts.RindLowCtOpaque mask
  ok (core.num.I16.wrapping_add t (sign &&& Q))

/-- Canonical representative of the same FIPS 203 coefficient. -/
def Reduced (x y : I16) : Prop :=
  0 ≤ y.val ∧ y.val ≤ 3328 ∧ (y.val : Zq) = (x.val : Zq)

private theorem canonical_spec (x : I16) : canonical x ⦃ y => Reduced x y ⦄ := by
  unfold canonical
  step with barrett_reduce_spec as ⟨t, hlo, hhi, ht⟩
  step as ⟨sign, hs, _⟩
  simp only [opaque_i16, bind_ok, WP.spec_ok]
  have hs' : sign.val = t.val / 32768 := by rw [hs, Int.shiftRight_eq_div_pow]; rfl
  unfold Reduced
  rw [core.num.I16.wrapping_add_val_eq]
  by_cases h : t.val < 0
  · have hsneg : sign = (-1)#i16 := IScalar.eq_of_val_eq (by rw [hs']; change t.val / 32768 = -1; omega)
    have hm : (sign &&& Q).val = 3329 := by rw [hsneg, Q]; decide
    simp only [hm, show (2 ^ 16 : ℕ) = 65536 by decide]
    rw [bmod16_eq (by omega) (by omega)]
    exact ⟨by omega, by omega, by push_cast; norm_num; exact ht⟩
  · have hspos : sign = 0#i16 := IScalar.eq_of_val_eq (by rw [hs']; change t.val / 32768 = 0; omega)
    have hm : (sign &&& Q).val = 0 := by rw [hspos, Q]; decide
    simpa [hm] using (show 0 ≤ t.val ∧ t.val ≤ 3328 ∧ (t.val : Zq) = (x.val : Zq) from ⟨by omega, by omega, ht⟩)

/-- A bounded representative of the coefficient scaled by the Montgomery factor. -/
def Converted (x y : I16) : Prop :=
  -3328 ≤ y.val ∧ y.val ≤ 3328 ∧ (y.val : Zq) = (65536 : Zq) * (x.val : Zq)

private theorem tomont_spec (x : I16) : fqmul x mlkem_tomont.F ⦃ y => Converted x y ⦄ := by
  have hb : |mlkem_tomont.F.val| ≤ 1664 := by rw [mlkem_tomont.F]; decide
  apply WP.spec_mono (fqmul_spec x mlkem_tomont.F hb)
  intro y hy
  refine ⟨hy.1, hy.2.1, ?_⟩
  apply mul_left_cancel₀ (a := (65536 : Zq)) (by decide)
  rw [hy.2.2, mlkem_tomont.F]
  change (x.val : Zq) * (1353 : Zq) = (65536 : Zq) * (65536 * (x.val : Zq))
  rw [← mul_assoc, show (65536 : Zq) * 65536 = 1353 by decide, mul_comm]

open Aeneas.Std.core.slice

/-- Canonical reduction, coefficient by coefficient, in natural order. -/
theorem mlkem_reduce_spec (a : low.generic.mlkem.MlkemPoly) :
    mlkem_reduce a ⦃ r => ∀ i < 256, Reduced a.val[i]! r.val[i]! ⦄ := by
  unfold mlkem_reduce mlkem_reduce_loop
  simp only [lift, Array.to_slice_mut, core.slice.Slice.iter_mut, bind_ok]
  apply WP.spec_bind (iter.IterMut.loop_updateBody.spec canonical (fun _ => Reduced) mlkem_reduce_loop.body
    ⟨Array.to_slice a, 0⟩ rfl (fun j _ => canonical_spec (Array.to_slice a).val[j]!) (by
      intro it back
      unfold mlkem_reduce_loop.body iter.IterMut.updateBody canonical
      fcongr 1
      funext ⟨o, _, _⟩
      cases o
      · rfl
      · simp only [Aeneas.Std.bind_assoc, lift, bind_ok]
        rfl))
  intro res ⟨hlen, hres⟩
  have hr : res.slice.val.length = 256 := by simpa [Slice.length] using hlen
  simp only [WP.spec_ok, Array.from_slice_val a res.slice (by simpa using hr)]
  simpa [Slice.length] using hres

/-- Montgomery conversion, coefficient by coefficient, in natural order. -/
theorem mlkem_tomont_spec (a : low.generic.mlkem.MlkemPoly) :
    mlkem_tomont a ⦃ r => ∀ i < 256, Converted a.val[i]! r.val[i]! ⦄ := by
  unfold mlkem_tomont mlkem_tomont_loop
  simp only [lift, Array.to_slice_mut, core.slice.Slice.iter_mut, bind_ok]
  apply WP.spec_bind (iter.IterMut.loop_updateBody.spec (fun x => fqmul x mlkem_tomont.F) (fun _ => Converted)
    mlkem_tomont_loop.body ⟨Array.to_slice a, 0⟩ rfl (fun j _ => tomont_spec (Array.to_slice a).val[j]!))
  intro res ⟨hlen, hres⟩
  have hr : res.slice.val.length = 256 := by simpa [Slice.length] using hlen
  simp only [WP.spec_ok, Array.from_slice_val a res.slice (by simpa using hr)]
  simpa [Slice.length] using hres

-- BEGIN x86_64
/-! ## Dispatch -/

/-- The x86_64 canonical reduction wrapper uses the portable reduction without AVX2. -/
theorem mlkem_reduce_fallback_spec (a : low.generic.mlkem.MlkemPoly)
    (h : low.x86_64.cpu.HaveAvx2.check = ok none) :
    low.x86_64.mlkem.mlkem_reduce a ⦃ r => ∀ i < 256, Reduced a.val[i]! r.val[i]! ⦄ := by
  simpa only [low.x86_64.mlkem.mlkem_reduce, h, bind_ok] using mlkem_reduce_spec a

/-- The x86_64 Montgomery conversion wrapper uses the portable conversion without AVX2. -/
theorem mlkem_tomont_fallback_spec (a : low.generic.mlkem.MlkemPoly)
    (h : low.x86_64.cpu.HaveAvx2.check = ok none) :
    low.x86_64.mlkem.mlkem_tomont a ⦃ r => ∀ i < 256, Converted a.val[i]! r.val[i]! ⦄ := by
  simpa only [low.x86_64.mlkem.mlkem_tomont, h, bind_ok] using mlkem_tomont_spec a
-- END x86_64

end rind.x86_64.MlKemPortable
