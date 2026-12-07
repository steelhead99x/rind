module
public import Rind.X86_64.MlDsaW1
public import Rind.MlDsaSigning
@[expose] public section

/-!
# ML-DSA's `z` packing on x86_64

`pack_z` packs a polynomial of a signature's `z`, whose coefficients lie in
`[-(γ₁ - 1), γ₁]`, as FIPS 204's `BitPack(z, γ₁ - 1, γ₁)` (Algorithm 17, in
Algorithm 26's `sigEncode`): `γ₁ - zᵢ` in 18 bits each for ML-DSA-44 and 20
for ML-DSA-65 and -87.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaPackZ

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaW1

/-- `γ₁ - x`, as `γ₁.wrapping_sub(x) as u32` computes it, for `x` in
`[-(γ₁ - 1), γ₁]` and `γ₁ = 2 ^ k`: its bits are `γ₁ - x`'s, below `2 ^ (k + 1)`. -/
theorem sub_cast (g x : I32) (k : ℕ) (hk : k ≤ 19) (hg : g.val = 2 ^ k)
    (hx : -(2 ^ k - 1 : ℤ) ≤ x.val ∧ x.val ≤ 2 ^ k) :
    (IScalar.hcast .U32 (core.num.I32.wrapping_sub g x)).bv.toNat = (2 ^ k - x.val).toNat ∧
      (2 ^ k - x.val).toNat < 2 ^ (k + 1) := by
  have hp : (2 : ℤ) ^ k ≤ 2 ^ 19 := pow_le_pow_right₀ (by norm_num) hk
  have hp0 : (0 : ℤ) < 2 ^ k := by positivity
  have hp' : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * 2 ^ k := by push_cast; ring
  have hw : (core.num.I32.wrapping_sub g x).val = 2 ^ k - x.val := by
    rw [core.num.I32.wrapping_sub_val_eq, hg]
    exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  refine ⟨?_, by omega⟩
  rw [UScalar.bv_toNat, IScalar.hcast_val_eq, hw, show UScalarTy.U32.numBits = 32 from rfl,
    Int.emod_eq_of_lt (by omega) (by omega)]

/-- A byte of `(x >> s) as u8`: bits `s` to `s + 7` of `x`. -/
theorem byte_shr (x : BitVec 32) (s b : ℕ) (hb : b < 8) :
    ((x >>> s).setWidth 8).getLsbD b = x.toNat.testBit (s + b) := by
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hb, decide_true, Bool.true_and,
    BitVec.testBit_toNat, Nat.add_comm s b]

/-- A byte of `((x >> s) | (y << t)) as u8`: the top `t` bits of `x` below
`2 ^ (s + t)`, then `y`'s. -/
theorem byte_or (x y : BitVec 32) (s t b : ℕ) (hx : x.toNat < 2 ^ (s + t))
    (hb : b < 8) :
    (((x >>> s) ||| (y <<< t)).setWidth 8).getLsbD b =
      if b < t then x.toNat.testBit (s + b) else y.toNat.testBit (b - t) := by
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    hb, decide_true, Bool.true_and, show b < 32 by omega, BitVec.testBit_toNat, Nat.add_comm s b]
  by_cases h : b < t
  · simp [h]
  · simp only [h, decide_false, Bool.not_false, Bool.true_and, ite_false]
    rw [show x.getLsbD (b + s) = false by
      rw [← BitVec.testBit_toNat]; exact testBit_small _ _ _ hx (by omega), Bool.false_or]

theorem cast8_bv (x : U32) : U8.bv (UScalar.cast UScalarTy.U8 x) = (U32.bv x).setWidth 8 :=
  UScalar.cast_bv_eq _ _

theorem gamma19_eq : mid.mldsa.pack_z19.GAMMA1 = ok 524288#i32 := by
  unfold mid.mldsa.pack_z19.GAMMA1; rfl

theorem gamma17_eq : mid.mldsa.pack_z17.GAMMA1 = ok 131072#i32 := by
  unfold mid.mldsa.pack_z17.GAMMA1; rfl

/-- `a` holds `w`'s `γ₁ - wᵢ`, for `γ₁ = 2 ^ k`, with `wᵢ ∈ [-(γ₁ - 1), γ₁]`. -/
def Packs (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (k : ℕ) : Prop :=
  ∀ j < 256, -(2 ^ k - 1 : ℤ) ≤ (a.val[j]!).val ∧ (a.val[j]!).val ≤ 2 ^ k ∧
    (2 ^ k - (a.val[j]!).val).toNat = w[j]!

theorem pack_z19_loop_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (ha : Packs a w 19)
    (iter : core.ops.range.Range Usize) (r : Std.Array U8 640#usize) (he : iter.end.val = 128)
    (hs : iter.start.val = 0) :
    mid.mldsa.pack_z19_loop iter a r ⦃ out => ∀ p < 640, ∀ b < 8,
      (out.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 20]!).testBit ((8 * p + b) % 20) ⦄ := by
  unfold mid.mldsa.pack_z19_loop
  apply range_loop' (σ := low.generic.mldsa_poly.MldsaPoly × Std.Array U8 640#usize) 128
    (fun t s => s.1 = a ∧ ∀ p < 5 * t, ∀ b < 8,
      (s.2.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 20]!).testBit ((8 * p + b) % 20)) _
    (fun x => mid.mldsa.pack_z19_loop.body x.1 x.2.1 x.2.2) _ iter (a, r) he (by omega)
    ⟨rfl, by rw [hs]; intro p hp; omega⟩
  rintro it ⟨a', r'⟩ he' hs' ⟨rfl, hinv⟩
  unfold mid.mldsa.pack_z19_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only [gamma19_eq]
    step*
    simp only at ha hinv
    refine ⟨by rw [he1]; exact he', hst, by omega, fun p hp b hb => ?_⟩
    rw [hst] at hp
    have hl : a'.val.length = 256 := by simp
    have hc : ∀ (x : I32) (y : I32) (j : Usize) (hj : j.val < a'.val.length), x = a'.val[j.val] → j.val < 256 →
        y = core.num.I32.wrapping_sub 524288#i32 x →
        (IScalar.hcast UScalarTy.U32 y).bv.toNat = w[j.val]! ∧ w[j.val]! < 2 ^ 20 := by
      intro x y j hj hx hj' hy
      have hb := ha j.val hj'
      have hx' : (a'.val[j.val]!) = x := by rw [hx, getElem!_pos a'.val j.val hj]
      rw [hx'] at hb
      rw [hy]
      have := sub_cast 524288#i32 x 19 (by omega) rfl ⟨hb.1, hb.2.1⟩
      rw [hb.2.2] at this
      exact this
    have h5 := hc i2 i4 i1 (by omega) i2_post (by omega) i4_post
    have h9 := hc i7 i8 i6 (by omega) i7_post (by omega) i8_post
    rw [i1_post] at h5
    rw [i6_post, i1_post] at h9
    rw [← i5_post] at h5
    rw [← i9_post] at h9
    have e10 : i10 = i5 := by rw [i10_post]; rfl
    have e17 : i17 = i9 := by rw [i17_post]; rfl
    have k0 : (U8.bv i12).getLsbD b = (w[2 * it.start.val]!).testBit b := by
      rw [i12_post, cast8_bv, BitVec.getLsbD_setWidth, e10, ← h5.1]
      simp only [hb, decide_true, Bool.true_and, BitVec.testBit_toNat]
    have k1 : (U8.bv i15).getLsbD b = (w[2 * it.start.val]!).testBit (8 + b) := by
      have q : i13.bv = i10.bv >>> 8 := i13_post1
      rw [i15_post, cast8_bv, q, e10, ← h5.1]
      exact byte_shr _ 8 b hb
    have k2 : (U8.bv i21).getLsbD b = if b < 4 then (w[2 * it.start.val]!).testBit (16 + b)
        else (w[2 * it.start.val + 1]!).testBit (b - 4) := by
      have q19 : i19.bv = i16.bv ||| i18.bv := i19_post1
      have q16 : i16.bv = i10.bv >>> 16 := i16_post1
      have q18 : i18.bv = i17.bv <<< 4 := i18_post1
      rw [i21_post, cast8_bv, q19, q16, q18, e10, e17, ← h5.1, ← h9.1]
      exact byte_or _ _ 16 4 b (by rw [h5.1]; exact h5.2) hb
    have k3 : (U8.bv i24).getLsbD b = (w[2 * it.start.val + 1]!).testBit (4 + b) := by
      have q : i22.bv = i17.bv >>> 4 := i22_post1
      rw [i24_post, cast8_bv, q, e17, ← h9.1]
      exact byte_shr _ 4 b hb
    have k4 : (U8.bv i27).getLsbD b = (w[2 * it.start.val + 1]!).testBit (12 + b) := by
      have q : i25.bv = i17.bv >>> 12 := i25_post1
      rw [i27_post, cast8_bv, q, e17, ← h9.1]
      exact byte_shr _ 12 b hb
    have hr1 : (r'.val.set i11.val i12).length = 640 := by simp
    have hr2 : ((r'.val.set i11.val i12).set i14.val i15).length = 640 := by simp
    have hr3 : (((r'.val.set i11.val i12).set i14.val i15).set i20.val i21).length = 640 := by simp
    have hr4 : ((((r'.val.set i11.val i12).set i14.val i15).set i20.val i21).set i23.val i24).length = 640 := by
      simp
    rw [a1_post, Std.Array.set_val_eq, r4_post, Std.Array.set_val_eq, r3_post, Std.Array.set_val_eq,
      r2_post, Std.Array.set_val_eq, r1_post, Std.Array.set_val_eq,
      list_set_getElem! _ _ _ (by rw [hr4]; omega), list_set_getElem! _ _ _ (by rw [hr3]; omega),
      list_set_getElem! _ _ _ (by rw [hr2]; omega), list_set_getElem! _ _ _ (by rw [hr1]; omega),
      list_set_getElem! _ _ _ (by simp; omega)]
    split_ifs with p4 p3 p2 p1 p0
    · rw [k4, show (8 * p + b) / 20 = 2 * it.start.val + 1 by omega, show (8 * p + b) % 20 = 12 + b by omega]
    · rw [k3, show (8 * p + b) / 20 = 2 * it.start.val + 1 by omega, show (8 * p + b) % 20 = 4 + b by omega]
    · rw [k2]
      split_ifs with hb4
      · rw [show (8 * p + b) / 20 = 2 * it.start.val by omega, show (8 * p + b) % 20 = 16 + b by omega]
      · rw [show (8 * p + b) / 20 = 2 * it.start.val + 1 by omega, show (8 * p + b) % 20 = b - 4 by omega]
    · rw [k1, show (8 * p + b) / 20 = 2 * it.start.val by omega, show (8 * p + b) % 20 = 8 + b by omega]
    · rw [k0, show (8 * p + b) / 20 = 2 * it.start.val by omega, show (8 * p + b) % 20 = b by omega]
    · exact hinv p (by omega) b hb
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 128 := by omega
    rw [this] at hinv
    exact hinv

theorem pack_z17_inner_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (ha : Packs a w 17)
    (i : Usize) (hi : i.val < 64) (iter : core.ops.range.Range Usize) (he : iter.end.val = 4)
    (hs : iter.start.val = 0) (t : Std.Array U32 4#usize) :
    mid.mldsa.pack_z17_loop0_loop0 iter a i t ⦃ r => r.1 = a ∧
      ∀ j < 4, (U32.bv (r.2.val[j]!)).toNat = w[4 * i.val + j]! ∧ w[4 * i.val + j]! < 2 ^ 18 ⦄ := by
  unfold mid.mldsa.pack_z17_loop0_loop0
  apply range_loop' (σ := low.generic.mldsa_poly.MldsaPoly × Std.Array U32 4#usize) 4
    (fun n s => s.1 = a ∧ ∀ j < n,
      (U32.bv (s.2.val[j]!)).toNat = w[4 * i.val + j]! ∧ w[4 * i.val + j]! < 2 ^ 18) _
    (fun x => mid.mldsa.pack_z17_loop0_loop0.body i x.1 x.2.1 x.2.2) _ iter (a, t) he (by omega)
    ⟨rfl, by rw [hs]; intro j hj; omega⟩
  rintro it ⟨a', t'⟩ he' hs' ⟨rfl, hinv⟩
  unfold mid.mldsa.pack_z17_loop0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only [gamma17_eq]
    step*
    simp only at hinv ha
    refine ⟨by rw [he1]; exact he', hst, by omega, fun j hj => ?_⟩
    rw [hst] at hj
    have hl : a'.val.length = 256 := by simp
    rw [a1_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by simp; omega)]
    by_cases hj' : it.start.val = j
    · rw [ite_eq_left hj']
      subst hj'
      have hb := ha i2.val (by omega)
      have hx' : (a'.val[i2.val]!) = i3 := by rw [i3_post, getElem!_pos a'.val i2.val (by omega)]
      rw [hx'] at hb
      have := sub_cast 131072#i32 i3 17 (by omega) rfl ⟨hb.1, hb.2.1⟩
      rw [hb.2.2, ← i5_post, ← i6_post, i2_post, i1_post] at this
      exact this
    · rw [ite_eq_right hj']
      exact hinv j (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 4 := by omega
    rw [this] at hinv
    exact ⟨trivial, hinv⟩

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem pack_z17_loop_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (ha : Packs a w 17)
    (iter : core.ops.range.Range Usize) (r : Std.Array U8 576#usize) (he : iter.end.val = 64)
    (hs : iter.start.val = 0) :
    mid.mldsa.pack_z17_loop0 iter a r ⦃ out => ∀ p < 576, ∀ b < 8,
      (out.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 18]!).testBit ((8 * p + b) % 18) ⦄ := by
  unfold mid.mldsa.pack_z17_loop0
  apply range_loop' (σ := low.generic.mldsa_poly.MldsaPoly × Std.Array U8 576#usize) 64
    (fun t s => s.1 = a ∧ ∀ p < 9 * t, ∀ b < 8,
      (s.2.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 18]!).testBit ((8 * p + b) % 18)) _
    (fun x => mid.mldsa.pack_z17_loop0.body x.1 x.2.1 x.2.2) _ iter (a, r) he (by omega)
    ⟨rfl, by rw [hs]; intro p hp; omega⟩
  rintro it ⟨a', r'⟩ he' hs' ⟨rfl, hinv⟩
  unfold mid.mldsa.pack_z17_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only at ha hinv
    step with pack_z17_inner_spec a' w ha it.start (by omega) { start := 0#usize, «end» := 4#usize } rfl rfl _
      as ⟨a1, t1, hat1, ht⟩
    subst hat1
    step*
    refine ⟨by rw [he1]; exact he', hst, by omega, fun p hp b hb => ?_⟩
    rw [hst] at hp
    have ht1 : t1.val.length = 4 := t1.property
    have g : ∀ (j : ℕ) (hj : j < 4) (x : U32), x = t1.val[j] →
        (U32.bv x).toNat = w[4 * it.start.val + j]! ∧ w[4 * it.start.val + j]! < 2 ^ 18 := by
      intro j hj x hx
      rw [hx, ← getElem!_pos t1.val j (by omega)]
      exact ht j hj
    have g0 := g 0 (by omega) i1 i1_post
    have g1 := g 1 (by omega) i8 i8_post
    have g2 := g 2 (by omega) i17 i17_post
    have g3 := g 3 (by omega) i26 i26_post
    rw [Nat.add_zero] at g0
    set s := it.start.val with hs_def
    have k0 : (U8.bv i3).getLsbD b = (w[4 * s]!).testBit b := by
      rw [i3_post, cast8_bv, BitVec.getLsbD_setWidth, ← g0.1]
      simp only [hb, decide_true, Bool.true_and, BitVec.testBit_toNat]
    have k1 : (U8.bv i6).getLsbD b = (w[4 * s]!).testBit (8 + b) := by
      have q : i4.bv = i1.bv >>> 8 := i4_post1
      rw [i6_post, cast8_bv, q, ← g0.1]
      exact byte_shr _ 8 b hb
    have k2 : (U8.bv i12).getLsbD b = if b < 2 then (w[4 * s]!).testBit (16 + b)
        else (w[4 * s + 1]!).testBit (b - 2) := by
      have q10 : i10.bv = i7.bv ||| i9.bv := i10_post1
      have q7 : i7.bv = i1.bv >>> 16 := i7_post1
      have q9 : i9.bv = i8.bv <<< 2 := i9_post1
      rw [i12_post, cast8_bv, q10, q7, q9, ← g0.1, ← g1.1]
      exact byte_or _ _ 16 2 b (by rw [g0.1]; exact g0.2) hb
    have k3 : (U8.bv i15).getLsbD b = (w[4 * s + 1]!).testBit (6 + b) := by
      have q : i13.bv = i8.bv >>> 6 := i13_post1
      rw [i15_post, cast8_bv, q, ← g1.1]
      exact byte_shr _ 6 b hb
    have k4 : (U8.bv i21).getLsbD b = if b < 4 then (w[4 * s + 1]!).testBit (14 + b)
        else (w[4 * s + 2]!).testBit (b - 4) := by
      have q19 : i19.bv = i16.bv ||| i18.bv := i19_post1
      have q16 : i16.bv = i8.bv >>> 14 := i16_post1
      have q18 : i18.bv = i17.bv <<< 4 := i18_post1
      rw [i21_post, cast8_bv, q19, q16, q18, ← g1.1, ← g2.1]
      exact byte_or _ _ 14 4 b (by rw [g1.1]; exact g1.2) hb
    have k5 : (U8.bv i24).getLsbD b = (w[4 * s + 2]!).testBit (4 + b) := by
      have q : i22.bv = i17.bv >>> 4 := i22_post1
      rw [i24_post, cast8_bv, q, ← g2.1]
      exact byte_shr _ 4 b hb
    have k6 : (U8.bv i30).getLsbD b = if b < 6 then (w[4 * s + 2]!).testBit (12 + b)
        else (w[4 * s + 3]!).testBit (b - 6) := by
      have q28 : i28.bv = i25.bv ||| i27.bv := i28_post1
      have q25 : i25.bv = i17.bv >>> 12 := i25_post1
      have q27 : i27.bv = i26.bv <<< 6 := i27_post1
      rw [i30_post, cast8_bv, q28, q25, q27, ← g2.1, ← g3.1]
      exact byte_or _ _ 12 6 b (by rw [g2.1]; exact g2.2) hb
    have k7 : (U8.bv i33).getLsbD b = (w[4 * s + 3]!).testBit (2 + b) := by
      have q : i31.bv = i26.bv >>> 2 := i31_post1
      rw [i33_post, cast8_bv, q, ← g3.1]
      exact byte_shr _ 2 b hb
    have k8 : (U8.bv i36).getLsbD b = (w[4 * s + 3]!).testBit (10 + b) := by
      have q : i34.bv = i26.bv >>> 10 := i34_post1
      rw [i36_post, cast8_bv, q, ← g3.1]
      exact byte_shr _ 10 b hb
    have hr' : r'.val.length = 576 := r'.property
    rw [a2_post, Std.Array.set_val_eq, r8_post, Std.Array.set_val_eq, r7_post, Std.Array.set_val_eq,
      r6_post, Std.Array.set_val_eq, r5_post, Std.Array.set_val_eq, r4_post, Std.Array.set_val_eq,
      r3_post, Std.Array.set_val_eq, r2_post, Std.Array.set_val_eq, r1_post, Std.Array.set_val_eq]
    rw [list_set_getElem! _ _ _ (by simp only [List.length_set, hr']; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hr']; omega),
      list_set_getElem! _ _ _ (by simp only [List.length_set, hr']; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hr']; omega),
      list_set_getElem! _ _ _ (by simp only [List.length_set, hr']; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hr']; omega),
      list_set_getElem! _ _ _ (by simp only [List.length_set, hr']; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hr']; omega),
      list_set_getElem! _ _ _ (by simp only [List.length_set, hr']; omega)]
    split_ifs with p8 p7 p6 p5 p4 p3 p2 p1 p0
    · rw [k8, show (8 * p + b) / 18 = 4 * s + 3 by omega, show (8 * p + b) % 18 = 10 + b by omega]
    · rw [k7, show (8 * p + b) / 18 = 4 * s + 3 by omega, show (8 * p + b) % 18 = 2 + b by omega]
    · rw [k6]
      split_ifs with hb6
      · rw [show (8 * p + b) / 18 = 4 * s + 2 by omega, show (8 * p + b) % 18 = 12 + b by omega]
      · rw [show (8 * p + b) / 18 = 4 * s + 3 by omega, show (8 * p + b) % 18 = b - 6 by omega]
    · rw [k5, show (8 * p + b) / 18 = 4 * s + 2 by omega, show (8 * p + b) % 18 = 4 + b by omega]
    · rw [k4]
      split_ifs with hb4
      · rw [show (8 * p + b) / 18 = 4 * s + 1 by omega, show (8 * p + b) % 18 = 14 + b by omega]
      · rw [show (8 * p + b) / 18 = 4 * s + 2 by omega, show (8 * p + b) % 18 = b - 4 by omega]
    · rw [k3, show (8 * p + b) / 18 = 4 * s + 1 by omega, show (8 * p + b) % 18 = 6 + b by omega]
    · rw [k2]
      split_ifs with hb2
      · rw [show (8 * p + b) / 18 = 4 * s by omega, show (8 * p + b) % 18 = 16 + b by omega]
      · rw [show (8 * p + b) / 18 = 4 * s + 1 by omega, show (8 * p + b) % 18 = b - 2 by omega]
    · rw [k1, show (8 * p + b) / 18 = 4 * s by omega, show (8 * p + b) % 18 = 8 + b by omega]
    · rw [k0, show (8 * p + b) / 18 = 4 * s by omega, show (8 * p + b) % 18 = b by omega]
    · exact hinv p (by omega) b hb
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 64 := by omega
    rw [this] at hinv
    exact hinv

theorem bitlen_17 : bitlen (2 ^ 17 - 1 + 2 ^ 17) = 18 := by decide +kernel

theorem bitlen_19 : bitlen (2 ^ 19 - 1 + 2 ^ 19) = 20 := by decide +kernel

theorem pack_z17_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (ha : Packs a w 17) :
    mid.mldsa.pack_z17 a ⦃ out => out.val.map (·.bv) = simpleBitPack w (2 ^ 17 - 1 + 2 ^ 17) ⦄ := by
  unfold mid.mldsa.pack_z17
  simp only [mid.mldsa.N]
  step as ⟨i, hi⟩
  refine WP.spec_mono (pack_z17_loop_spec a w ha { start := 0#usize, «end» := i } _
    (by have := hi; simp at this; omega) rfl) ?_
  intro out hout
  exact bytes_simpleBitPack out.val w _ 18 bitlen_17 (by simp) (fun p hp b hb => hout p (by omega) b hb)

theorem pack_z19_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (ha : Packs a w 19) :
    mid.mldsa.pack_z19 a ⦃ out => out.val.map (·.bv) = simpleBitPack w (2 ^ 19 - 1 + 2 ^ 19) ⦄ := by
  unfold mid.mldsa.pack_z19
  simp only [mid.mldsa.N]
  step as ⟨i, hi⟩
  refine WP.spec_mono (pack_z19_loop_spec a w ha { start := 0#usize, «end» := i } _
    (by have := hi; simp at this; omega) rfl) ?_
  intro out hout
  exact bytes_simpleBitPack out.val w _ 20 bitlen_19 (by simp) (fun p hp b hb => hout p (by omega) b hb)

/-- `pack_z` writes `BitPack(z, γ₁ - 1, γ₁)` over `r`, for `a` holding `z`,
whose coefficients lie in `[-(γ₁ - 1), γ₁]`, and `γ₁ = 2 ^ GAMMA1_BITS`. -/
theorem pack_z_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (bits : U32)
    (hbits : P.GAMMA1_BITS = ok bits) (hb : bits.val = 17 ∨ bits.val = 19)
    (r : Slice U8) (hr : r.length = 32 * (bits.val + 1)) (a : low.generic.mldsa_poly.MldsaPoly) (z : IPoly)
    (hz : ∀ j < 256, (a.val[j]!).val = z[j]! ∧ -(2 ^ bits.val - 1 : ℤ) ≤ z[j]! ∧ z[j]! ≤ 2 ^ bits.val) :
    mid.mldsa.pack_z P r a ⦃ s => bv s.val = bitPack z (2 ^ bits.val - 1) (2 ^ bits.val) ∧
      s.length = r.length ⦄ := by
  have hpk : ∀ k, (k = 17 ∨ k = 19) → k = bits.val → Packs a (z.map fun zi => (((2 ^ k : ℕ) : ℤ) - zi).toNat) k := by
    intro k _ hk j hj
    obtain ⟨e, h1, h2⟩ := hz j hj
    rw [← hk] at h1 h2
    refine ⟨by rw [e]; exact h1, by rw [e]; exact h2, ?_⟩
    rw [e, getElem!_pos (Vector.map _ z) j hj, Vector.getElem_map, ← getElem!_pos z j hj]
    push_cast
    rfl
  have hr' : r.val.length = 32 * (bits.val + 1) := hr
  rw [bitPack_simple]
  unfold mid.mldsa.pack_z
  simp only [hbits, bind_ok]
  rcases hb with h17 | h19
  · obtain rfl : bits = 17#u32 := UScalar.eq_of_val_eq h17
    split
    · step with pack_z17_spec a _ (hpk 17 (Or.inl rfl) rfl) as ⟨a1, ha1⟩
      simp only [lift, bind_ok]
      step with core.slice.Slice.copy_from_slice.step_spec _ r a1.to_slice (by simp; omega) as ⟨s, hs⟩
      refine ⟨?_, by rw [hs]; simp; omega⟩
      rw [hs, Std.Array.val_to_slice, bv, ha1, h17]
    · rename_i hne
      exact absurd rfl hne
  · obtain rfl : bits = 19#u32 := UScalar.eq_of_val_eq h19
    split
    · rename_i heq
      exact absurd heq (by decide)
    · step with pack_z19_spec a _ (hpk 19 (Or.inr rfl) rfl) as ⟨a1, ha1⟩
      simp only [lift, bind_ok]
      step with core.slice.Slice.copy_from_slice.step_spec _ r a1.to_slice (by simp; omega) as ⟨s, hs⟩
      refine ⟨?_, by rw [hs]; simp; omega⟩
      rw [hs, Std.Array.val_to_slice, bv, ha1, h19]

end MlDsaPackZ

end rind.x86_64
