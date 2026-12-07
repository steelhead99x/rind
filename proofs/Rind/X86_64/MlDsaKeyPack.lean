module
public import Rind.X86_64.MlDsaVerify
@[expose] public section

/-!
# ML-DSA's key packing on x86_64

The pieces of key generation that split `t` and pack the keys, against FIPS
204: `power2round` is `Power2Round` (Algorithm 35) through
`MlDsaRounding.power2Round_eq`, `pack_t1` is `SimpleBitPack` of `t₁`
(Algorithm 22's), `pack_t0` and `pack_eta` are `BitPack` of `t₀`, `s₁`, and
`s₂` (Algorithm 24's), and `add` adds two polynomials. Each packer's bit `b`
of byte `p` is bit `8p + b` of the packing, which `bytes_simpleBitPack` turns
into `SimpleBitPack`'s bytes, and `bitPack_eq` reads `BitPack(w, a, b)` as
`SimpleBitPack` of `b - w`.
-/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaKeyPack

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaW1 MlDsaVerify

theorem d_eq : mid.mldsa.D = 13#u32 := by unfold mid.mldsa.D; rfl

theorem power2round_spec (a : Coeffs)
    (ha : ∀ i < 256, 0 ≤ (a.val[i]!).val ∧ (a.val[i]!).val < 8380417) :
    mid.mldsa.power2round a ⦃ r => ∀ i < 256,
      (r.1.val[i]!).val = ((a.val[i]!).val + 4095) / 8192 ∧
      (r.2.val[i]!).val = (a.val[i]!).val - ((a.val[i]!).val + 4095) / 8192 * 8192 ⦄ := by
  unfold mid.mldsa.power2round mid.mldsa.power2round_loop
  simp only [mid.mldsa.N]
  apply range_loop' (σ := Coeffs × Coeffs) 256
    (fun t (g : Coeffs × Coeffs) =>
      (∀ i < t, (g.2.val[i]!).val = ((a.val[i]!).val + 4095) / 8192 ∧
        (g.1.val[i]!).val = (a.val[i]!).val - ((a.val[i]!).val + 4095) / 8192 * 8192) ∧
      ∀ i, t ≤ i → g.1.val[i]! = a.val[i]!) _ _ _
    { start := 0#usize, «end» := 256#usize } (a, _) rfl (by simp)
    ⟨fun i hi => by simp at hi, fun _ _ => rfl⟩
  rintro it ⟨g, t1⟩ he' hs' ⟨hinv, hrest⟩
  simp only at hinv hrest
  unfold mid.mldsa.power2round_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl : g.val.length = 256 := g.property
    have htl : t1.val.length = 256 := t1.property
    simp only [d_eq]
    step*
    case hmin =>
      rw [i2_post, i1_post]
      simp only [I32.size, I32.numBits, IScalarTy.numBits, Int.shiftLeft_eq]
      have e : Int.bmod ((1 : ℤ) * 2 ^ (13 - 1)) (2 ^ 32) = 4096 := by decide
      rw [e]
      scalar_tac
    have hj : it.start.val < 256 := by omega
    have hx : i.val = (a.val[it.start.val]!).val := by
      rw [i_post, ← getElem!_pos g.val _ (by omega), hrest _ le_rfl]
    have hxb := ha _ hj
    generalize hxa : (a.val[it.start.val]!).val = x at hx hxb
    have hi1 : i1.val = 12 := by rw [i1_post]
    have hi2 : i2.val = 4096 := by
      rw [i2_post, hi1]
      simp only [I32.size, I32.numBits, IScalarTy.numBits, Int.shiftLeft_eq]
      decide
    have hi3 : i3.val = 4095 := by rw [i3_post, hi2]; rfl
    have hi4 : i4.val = x + 4095 := by
      rw [i4_post, core.num.I32.wrapping_add_val_eq, hx, hi3]
      exact bmod32 _ (by omega) (by omega)
    have hi5 : i5.val = (x + 4095) / 8192 := by
      rw [i5_post, hi4, Int.shiftRight_eq_div_pow]; rfl
    have hi6 : i6 = i5 := by
      rw [i6_post, a1_post]; simp [Std.Array.set_val_eq]
    have hi7 : i7.val = (x + 4095) / 8192 * 8192 := by
      rw [i7_post, hi6, hi5, Int.shiftLeft_eq, show (2 : ℤ) ^ 13 = 8192 by norm_num,
        show I32.size = 2 ^ 32 by simp only [I32.size, I32.numBits, IScalarTy.numBits]]
      exact bmod32 ((x + 4095) / 8192 * 8192) (by omega) (by omega)
    have hi8 : i8.val = x - (x + 4095) / 8192 * 8192 := by
      rw [i8_post, core.num.I32.wrapping_sub_val_eq, hx, hi7]
      exact bmod32 _ (by omega) (by omega)
    refine ⟨by rw [he1]; exact he', hst, hj, fun k hk => ?_, fun k hk => ?_⟩
    · rw [a1_post, a2_post, Std.Array.set_val_eq, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by omega),
        list_set_getElem! _ _ _ (by omega)]
      by_cases hke : it.start.val = k
      · subst hke
        rw [ite_eq_left rfl, ite_eq_left rfl, hi5, hi8, hxa]
        exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hke, ite_eq_right hke]
        exact hinv k (by omega)
    · rw [a2_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by omega), ite_eq_right (by omega)]
      exact hrest k (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    intro i hi
    exact hinv i (by omega)


theorem byte_low (w b : ℕ) (hb : b < 8) :
    ((BitVec.ofNat 32 w).signExtend 8).getLsbD b = w.testBit b := by
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat, show b < 32 by omega, hb, decide_true,
    ite_true, Bool.true_and]

theorem byte_high (w s : ℕ) (hs : s ≤ 24) (b : ℕ) (hb : b < 8) :
    (((BitVec.ofNat 32 w).sshiftRight s).signExtend 8).getLsbD b = w.testBit (b + s) := by
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ofNat, hb,
    show b < 32 by omega, show b + s < 32 by omega, show ¬ 32 ≤ b by omega, decide_true, decide_false,
    ite_true, Bool.true_and, Bool.not_false, Nat.add_comm s b]

theorem pack_t1_loop_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (ha : Holds a w 10)
    (iter : core.ops.range.Range Usize) (r : Std.Array U8 320#usize) (he : iter.end.val = 64)
    (hs : iter.start.val = 0) :
    mid.mldsa.pack_t1_loop iter a r ⦃ out => ∀ p < 320, ∀ b < 8,
      (out.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 10]!).testBit ((8 * p + b) % 10) ⦄ := by
  unfold mid.mldsa.pack_t1_loop
  apply range_loop' (σ := low.generic.mldsa_poly.MldsaPoly × Std.Array U8 320#usize) 64
    (fun t s => s.1 = a ∧ ∀ p < 5 * t, ∀ b < 8,
      (s.2.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 10]!).testBit ((8 * p + b) % 10)) _
    (fun x => mid.mldsa.pack_t1_loop.body x.1 x.2.1 x.2.2) _ iter (a, r) he (by omega)
    ⟨rfl, by rw [hs]; intro p hp; omega⟩
  rintro it ⟨a', r'⟩ he' hs' ⟨rfl, hinv⟩
  unfold mid.mldsa.pack_t1_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    step*
    simp only at ha hinv
    refine ⟨by rw [he1]; exact he', hst, by omega, fun p hp b hb => ?_⟩
    rw [hst] at hp
    have hl : a'.val.length = 256 := by simp
    have hc : ∀ (x : I32) (j : Usize) (hj : j.val < a'.val.length), x = a'.val[j.val] → j.val < 256 →
        x.bv = BitVec.ofNat 32 (w[j.val]!) := by
      intro x j hj hx hj'
      rw [hx, ← getElem!_pos a'.val j.val hj]
      exact (ha _ hj').1
    have h2 := hc i2 i1 _ i2_post (by omega)
    have h4 := hc i4 i3 _ i4_post (by omega)
    have h6 := hc i6 i5 _ i6_post (by omega)
    have h8 := hc i8 i7 _ i8_post (by omega)
    rw [i1_post] at h2
    rw [i3_post, i1_post] at h4
    rw [i5_post, i1_post] at h6
    rw [i7_post, i1_post] at h8
    have e9 : i9 = i2 := by rw [i9_post]; rfl
    have e13 : i13 = i4 := by rw [i13_post]; rfl
    have e19 : i19 = i6 := by rw [i19_post]; rfl
    have e25 : i25 = i8 := by rw [i25_post]; rfl
    have hcast : ∀ x : I32, U8.bv (IScalar.hcast UScalarTy.U8 x) = (I32.bv x).signExtend 8 :=
      fun x => IScalar.hcast_bv_eq _ _
    have k0 : (U8.bv i11).getLsbD b = (w[4 * it.start.val]!).testBit b := by
      rw [i11_post, hcast, e9, h2]
      exact byte_low _ b hb
    have k1 : (U8.bv i17).getLsbD b = if b < 2 then (w[4 * it.start.val]!).testBit (b + 8)
        else (w[4 * it.start.val + 1]!).testBit (b - 2) := by
      have qi15 : i15.bv = i12.bv ||| i14.bv := i15_post1
      have qi12 : i12.bv = i9.bv.sshiftRight 8 := i12_post1
      have qi14 : i14.bv = i13.bv <<< 2 := i14_post1
      rw [i17_post, hcast, qi15, qi12, qi14, e9, e13, h2, h4]
      exact byte_mid _ _ 8 2 (by omega) (by omega) (ha _ (by omega)).2 b hb
    have k2 : (U8.bv i23).getLsbD b = if b < 4 then (w[4 * it.start.val + 1]!).testBit (b + 6)
        else (w[4 * it.start.val + 2]!).testBit (b - 4) := by
      have qi21 : i21.bv = i18.bv ||| i20.bv := i21_post1
      have qi18 : i18.bv = i13.bv.sshiftRight 6 := i18_post1
      have qi20 : i20.bv = i19.bv <<< 4 := i20_post1
      rw [i23_post, hcast, qi21, qi18, qi20, e13, e19, h4, h6]
      exact byte_mid _ _ 6 4 (by omega) (by omega) (ha _ (by omega)).2 b hb
    have k3 : (U8.bv i29).getLsbD b = if b < 6 then (w[4 * it.start.val + 2]!).testBit (b + 4)
        else (w[4 * it.start.val + 3]!).testBit (b - 6) := by
      have qi27 : i27.bv = i24.bv ||| i26.bv := i27_post1
      have qi24 : i24.bv = i19.bv.sshiftRight 4 := i24_post1
      have qi26 : i26.bv = i25.bv <<< 6 := i26_post1
      rw [i29_post, hcast, qi27, qi24, qi26, e19, e25, h6, h8]
      exact byte_mid _ _ 4 6 (by omega) (by omega) (ha _ (by omega)).2 b hb
    have k4 : (U8.bv i32).getLsbD b = (w[4 * it.start.val + 3]!).testBit (b + 2) := by
      have qi30 : i30.bv = i25.bv.sshiftRight 2 := i30_post1
      rw [i32_post, hcast, qi30, e25, h8]
      exact byte_high _ 2 (by omega) b hb
    rw [a1_post, Std.Array.set_val_eq, r4_post, Std.Array.set_val_eq, r3_post, Std.Array.set_val_eq,
      r2_post, Std.Array.set_val_eq, r1_post, Std.Array.set_val_eq,
      list_set_getElem! _ _ _ (by simp; omega), list_set_getElem! _ _ _ (by simp; omega),
      list_set_getElem! _ _ _ (by simp; omega), list_set_getElem! _ _ _ (by simp; omega),
      list_set_getElem! _ _ _ (by simp; omega)]
    split_ifs with p4 p3 p2 p1 p0
    · rw [k4, show (8 * p + b) / 10 = 4 * it.start.val + 3 by omega,
        show (8 * p + b) % 10 = b + 2 by omega]
    · rw [k3]
      split_ifs with hb'
      · rw [show (8 * p + b) / 10 = 4 * it.start.val + 2 by omega, show (8 * p + b) % 10 = b + 4 by omega]
      · rw [show (8 * p + b) / 10 = 4 * it.start.val + 3 by omega, show (8 * p + b) % 10 = b - 6 by omega]
    · rw [k2]
      split_ifs with hb'
      · rw [show (8 * p + b) / 10 = 4 * it.start.val + 1 by omega, show (8 * p + b) % 10 = b + 6 by omega]
      · rw [show (8 * p + b) / 10 = 4 * it.start.val + 2 by omega, show (8 * p + b) % 10 = b - 4 by omega]
    · rw [k1]
      split_ifs with hb'
      · rw [show (8 * p + b) / 10 = 4 * it.start.val by omega, show (8 * p + b) % 10 = b + 8 by omega]
      · rw [show (8 * p + b) / 10 = 4 * it.start.val + 1 by omega, show (8 * p + b) % 10 = b - 2 by omega]
    · rw [k0, show (8 * p + b) / 10 = 4 * it.start.val by omega, show (8 * p + b) % 10 = b by omega]
    · exact hinv p (by omega) b hb
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 64 := by omega
    rw [this] at hinv
    exact hinv


theorem pack_t1_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (ha : Holds a w 10) :
    mid.mldsa.pack_t1 a ⦃ out => out.val.map (·.bv) = simpleBitPack w t1Max ⦄ := by
  unfold mid.mldsa.pack_t1
  simp only [mid.mldsa.N]
  step as ⟨i, hi⟩
  refine WP.spec_mono (pack_t1_loop_spec a w ha { start := 0#usize, «end» := i } _
    (by have := hi; simp at this; omega) rfl) ?_
  intro out hout
  exact bytes_simpleBitPack out.val w t1Max 10 bitlen_t1Max (by simp) (fun p hp b hb => hout p (by omega) b hb)

/-- A nonnegative `i32`'s bits. -/
theorem i32_bv_of_nonneg (x : I32) (h : 0 ≤ x.val) : x.bv = BitVec.ofNat 32 x.val.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := i32_nonneg x h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := x.bv.isLt; omega)]
  omega

theorem byte32_low (w b : ℕ) (hb : b < 8) :
    ((BitVec.ofNat 32 w).setWidth 8).getLsbD b = w.testBit b := by
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, show b < 32 by omega, hb, decide_true,
    Bool.true_and]

theorem byte32_high (w s : ℕ) (hs : s ≤ 24) (b : ℕ) (hb : b < 8) :
    (((BitVec.ofNat 32 w) >>> s).setWidth 8).getLsbD b = w.testBit (b + s) := by
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hb,
    show b + s < 32 by omega, decide_true, Bool.true_and, Nat.add_comm s b]

theorem byte32_mid (w0 w1 s t : ℕ) (ht : t ≤ 8) (hs : s ≤ 24) (h0 : w0 < 2 ^ (s + t)) (b : ℕ) (hb : b < 8) :
    ((((BitVec.ofNat 32 w0) >>> s) ||| (BitVec.ofNat 32 w1) <<< t).setWidth 8).getLsbD b =
      if b < t then w0.testBit (b + s) else w1.testBit (b - t) := by
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hb, show b + s < 32 by omega, show b < 32 by omega,
    show b - t < 32 by omega, decide_true, Bool.true_and, Nat.add_comm s b]
  by_cases h4 : b < t
  · simp [h4]
  · simp [h4, testBit_small w0 (s + t) (b + s) h0 (by omega)]

/-- Each `t` of `pack_t0`'s batch `i`: `w`'s coefficients, for `a = 2 ^ 12 - w`. -/
theorem pack_t0_inner_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256)
    (hw : ∀ j < 256, (a.val[j]!).val = 4096 - ((w[j]! : ℕ) : ℤ) ∧ w[j]! < 2 ^ 13) (i : Usize) (hi : i.val < 32)
    (t : Std.Array U32 8#usize) :
    mid.mldsa.pack_t0_loop0_loop0 { start := 0#usize, «end» := 8#usize } a i t ⦃ r =>
      r.1 = a ∧ ∀ j < 8, (r.2.val[j]!).bv = BitVec.ofNat 32 (w[8 * i.val + j]!) ⦄ := by
  unfold mid.mldsa.pack_t0_loop0_loop0
  apply range_loop' (σ := low.generic.mldsa_poly.MldsaPoly × Std.Array U32 8#usize) 8
    (fun n g => g.1 = a ∧ ∀ j < n, (g.2.val[j]!).bv = BitVec.ofNat 32 (w[8 * i.val + j]!)) _
    (fun x => mid.mldsa.pack_t0_loop0_loop0.body i x.1 x.2.1 x.2.2) _ _ (a, t) rfl (by simp)
    ⟨rfl, fun j hj => by simp at hj⟩
  rintro it ⟨a', t'⟩ he' hs' ⟨rfl, hinv⟩
  simp only at hinv
  unfold mid.mldsa.pack_t0_loop0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only [d_eq]
    step*
    have hj : it.start.val < 8 := by omega
    have hk : i4.val < 256 := by rw [i4_post, i3_post]; omega
    have hi2 : i2.val = 4096 := by
      rw [i2_post, i1_post]
      simp only [I32.size, I32.numBits, IScalarTy.numBits, Int.shiftLeft_eq]
      decide
    obtain ⟨hwa, hwb⟩ := hw i4.val hk
    have hi5 : i5.val = 4096 - ((w[i4.val]! : ℕ) : ℤ) := by
      rw [i5_post, ← getElem!_pos a'.val _ (by simp; omega)]
      exact hwa
    have hi6 : i6.val = ((w[i4.val]! : ℕ) : ℤ) := by
      rw [i6_post, core.num.I32.wrapping_sub_val_eq, hi2, hi5]
      rw [show (4096 : ℤ) - (4096 - ((w[i4.val]! : ℕ) : ℤ)) = ((w[i4.val]! : ℕ) : ℤ) by ring]
      exact bmod32 _ (by omega) (by omega)
    have hi7 : i7.bv = BitVec.ofNat 32 (w[i4.val]!) := by
      rw [i7_post, show U32.bv (IScalar.hcast UScalarTy.U32 i6) = (I32.bv i6).signExtend 32 from
        IScalar.hcast_bv_eq _ _, BitVec.signExtend_eq, i32_bv_of_nonneg i6 (by omega), hi6]
      simp
    refine ⟨by rw [he1]; exact he', hst, hj, fun j hj' => ?_⟩
    rw [a1_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by simp; omega)]
    by_cases hje : it.start.val = j
    · subst hje
      rw [ite_eq_left rfl, hi7, i4_post, i3_post]
    · rw [ite_eq_right hje]
      exact hinv j (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    exact ⟨trivial, fun j hj => hinv j (by omega)⟩


set_option maxHeartbeats 1000000 in
theorem pack_t0_loop_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256)
    (hw : ∀ j < 256, (a.val[j]!).val = 4096 - ((w[j]! : ℕ) : ℤ) ∧ w[j]! < 2 ^ 13)
    (iter : core.ops.range.Range Usize) (r : Std.Array U8 416#usize) (he : iter.end.val = 32)
    (hs : iter.start.val = 0) :
    mid.mldsa.pack_t0_loop0 iter a r ⦃ out => ∀ p < 416, ∀ b < 8,
      (out.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 13]!).testBit ((8 * p + b) % 13) ⦄ := by
  unfold mid.mldsa.pack_t0_loop0
  apply range_loop' (σ := low.generic.mldsa_poly.MldsaPoly × Std.Array U8 416#usize) 32
    (fun t s => s.1 = a ∧ ∀ p < 13 * t, ∀ b < 8,
      (s.2.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 13]!).testBit ((8 * p + b) % 13)) _
    (fun x => mid.mldsa.pack_t0_loop0.body x.1 x.2.1 x.2.2) _ iter (a, r) he (by omega)
    ⟨rfl, by rw [hs]; intro p hp; omega⟩
  rintro it ⟨a', r'⟩ he' hs' ⟨rfl, hinv⟩
  unfold mid.mldsa.pack_t0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only at hw hinv
    step with pack_t0_inner_spec a' w hw it.start (by omega) _ as ⟨a1, t1, ha1, ht1⟩
    have hlt' : it.start.val < 32 := by omega
    step*
    repeat (on_goal 1 => (rw [i2_post]; scalar_tac))
    refine ⟨by rw [he1]; exact he', hst, by omega, ha1, fun p hp b hb => ?_⟩
    rw [hst] at hp
    have hrl : r'.val.length = 416 := r'.property
    have hc8 : ∀ x : U32, U8.bv (UScalar.cast UScalarTy.U8 x) = (U32.bv x).setWidth 8 :=
      fun x => UScalar.cast_bv_eq _ _
    have hwb : ∀ j < 8, w[8 * it.start.val + j]! < 2 ^ 13 := fun j hj => (hw _ (by omega)).2
    have h0 : i1.bv = BitVec.ofNat 32 (w[8 * it.start.val + 0]!) := by
      rw [i1_post, ← getElem!_pos t1.val 0 (by simp)]
      exact ht1 0 (by omega)
    have h1 : i5.bv = BitVec.ofNat 32 (w[8 * it.start.val + 1]!) := by
      rw [i5_post, ← getElem!_pos t1.val 1 (by simp)]
      exact ht1 1 (by omega)
    have h2 : i14.bv = BitVec.ofNat 32 (w[8 * it.start.val + 2]!) := by
      rw [i14_post, ← getElem!_pos t1.val 2 (by simp)]
      exact ht1 2 (by omega)
    have h3 : i20.bv = BitVec.ofNat 32 (w[8 * it.start.val + 3]!) := by
      rw [i20_post, ← getElem!_pos t1.val 3 (by simp)]
      exact ht1 3 (by omega)
    have h4 : i29.bv = BitVec.ofNat 32 (w[8 * it.start.val + 4]!) := by
      rw [i29_post, ← getElem!_pos t1.val 4 (by simp)]
      exact ht1 4 (by omega)
    have h5 : i38.bv = BitVec.ofNat 32 (w[8 * it.start.val + 5]!) := by
      rw [i38_post, ← getElem!_pos t1.val 5 (by simp)]
      exact ht1 5 (by omega)
    have h6 : i44.bv = BitVec.ofNat 32 (w[8 * it.start.val + 6]!) := by
      rw [i44_post, ← getElem!_pos t1.val 6 (by simp)]
      exact ht1 6 (by omega)
    have h7 : i53.bv = BitVec.ofNat 32 (w[8 * it.start.val + 7]!) := by
      rw [i53_post, ← getElem!_pos t1.val 7 (by simp)]
      exact ht1 7 (by omega)
    have k0 : (U8.bv i3).getLsbD b = (w[8 * it.start.val + 0]!).testBit b := by
      rw [i3_post, hc8, h0]
      exact byte32_low _ b hb
    have k1 : (U8.bv i9).getLsbD b = if b < 5 then (w[8 * it.start.val + 0]!).testBit (b + 8)
        else (w[8 * it.start.val + 1]!).testBit (b - 5) := by
      have q : i7.bv = i4.bv ||| i6.bv := i7_post1
      have qx : i4.bv = i1.bv >>> 8 := i4_post1
      have qy : i6.bv = i5.bv <<< 5 := i6_post1
      rw [i9_post, hc8, q, qx, qy, h0, h1]
      exact byte32_mid _ _ 8 5 (by omega) (by omega) (hwb 0 (by omega)) b hb
    have k2 : (U8.bv i12).getLsbD b = (w[8 * it.start.val + 1]!).testBit (b + 3) := by
      have q : i10.bv = i5.bv >>> 3 := i10_post1
      rw [i12_post, hc8, q, h1]
      exact byte32_high _ 3 (by omega) b hb
    have k3 : (U8.bv i18).getLsbD b = if b < 2 then (w[8 * it.start.val + 1]!).testBit (b + 11)
        else (w[8 * it.start.val + 2]!).testBit (b - 2) := by
      have q : i16.bv = i13.bv ||| i15.bv := i16_post1
      have qx : i13.bv = i5.bv >>> 11 := i13_post1
      have qy : i15.bv = i14.bv <<< 2 := i15_post1
      rw [i18_post, hc8, q, qx, qy, h1, h2]
      exact byte32_mid _ _ 11 2 (by omega) (by omega) (hwb 1 (by omega)) b hb
    have k4 : (U8.bv i24).getLsbD b = if b < 7 then (w[8 * it.start.val + 2]!).testBit (b + 6)
        else (w[8 * it.start.val + 3]!).testBit (b - 7) := by
      have q : i22.bv = i19.bv ||| i21.bv := i22_post1
      have qx : i19.bv = i14.bv >>> 6 := i19_post1
      have qy : i21.bv = i20.bv <<< 7 := i21_post1
      rw [i24_post, hc8, q, qx, qy, h2, h3]
      exact byte32_mid _ _ 6 7 (by omega) (by omega) (hwb 2 (by omega)) b hb
    have k5 : (U8.bv i27).getLsbD b = (w[8 * it.start.val + 3]!).testBit (b + 1) := by
      have q : i25.bv = i20.bv >>> 1 := i25_post1
      rw [i27_post, hc8, q, h3]
      exact byte32_high _ 1 (by omega) b hb
    have k6 : (U8.bv i33).getLsbD b = if b < 4 then (w[8 * it.start.val + 3]!).testBit (b + 9)
        else (w[8 * it.start.val + 4]!).testBit (b - 4) := by
      have q : i31.bv = i28.bv ||| i30.bv := i31_post1
      have qx : i28.bv = i20.bv >>> 9 := i28_post1
      have qy : i30.bv = i29.bv <<< 4 := i30_post1
      rw [i33_post, hc8, q, qx, qy, h3, h4]
      exact byte32_mid _ _ 9 4 (by omega) (by omega) (hwb 3 (by omega)) b hb
    have k7 : (U8.bv i36).getLsbD b = (w[8 * it.start.val + 4]!).testBit (b + 4) := by
      have q : i34.bv = i29.bv >>> 4 := i34_post1
      rw [i36_post, hc8, q, h4]
      exact byte32_high _ 4 (by omega) b hb
    have k8 : (U8.bv i42).getLsbD b = if b < 1 then (w[8 * it.start.val + 4]!).testBit (b + 12)
        else (w[8 * it.start.val + 5]!).testBit (b - 1) := by
      have q : i40.bv = i37.bv ||| i39.bv := i40_post1
      have qx : i37.bv = i29.bv >>> 12 := i37_post1
      have qy : i39.bv = i38.bv <<< 1 := i39_post1
      rw [i42_post, hc8, q, qx, qy, h4, h5]
      exact byte32_mid _ _ 12 1 (by omega) (by omega) (hwb 4 (by omega)) b hb
    have k9 : (U8.bv i48).getLsbD b = if b < 6 then (w[8 * it.start.val + 5]!).testBit (b + 7)
        else (w[8 * it.start.val + 6]!).testBit (b - 6) := by
      have q : i46.bv = i43.bv ||| i45.bv := i46_post1
      have qx : i43.bv = i38.bv >>> 7 := i43_post1
      have qy : i45.bv = i44.bv <<< 6 := i45_post1
      rw [i48_post, hc8, q, qx, qy, h5, h6]
      exact byte32_mid _ _ 7 6 (by omega) (by omega) (hwb 5 (by omega)) b hb
    have k10 : (U8.bv i51).getLsbD b = (w[8 * it.start.val + 6]!).testBit (b + 2) := by
      have q : i49.bv = i44.bv >>> 2 := i49_post1
      rw [i51_post, hc8, q, h6]
      exact byte32_high _ 2 (by omega) b hb
    have k11 : (U8.bv i57).getLsbD b = if b < 3 then (w[8 * it.start.val + 6]!).testBit (b + 10)
        else (w[8 * it.start.val + 7]!).testBit (b - 3) := by
      have q : i55.bv = i52.bv ||| i54.bv := i55_post1
      have qx : i52.bv = i44.bv >>> 10 := i52_post1
      have qy : i54.bv = i53.bv <<< 3 := i54_post1
      rw [i57_post, hc8, q, qx, qy, h6, h7]
      exact byte32_mid _ _ 10 3 (by omega) (by omega) (hwb 6 (by omega)) b hb
    have k12 : (U8.bv i60).getLsbD b = (w[8 * it.start.val + 7]!).testBit (b + 5) := by
      have q : i58.bv = i53.bv >>> 5 := i58_post1
      rw [i60_post, hc8, q, h7]
      exact byte32_high _ 5 (by omega) b hb
    rw [a2_post, Std.Array.set_val_eq, r12_post, Std.Array.set_val_eq, r11_post, Std.Array.set_val_eq, r10_post, Std.Array.set_val_eq, r9_post, Std.Array.set_val_eq, r8_post, Std.Array.set_val_eq, r7_post, Std.Array.set_val_eq, r6_post, Std.Array.set_val_eq, r5_post, Std.Array.set_val_eq, r4_post, Std.Array.set_val_eq, r3_post, Std.Array.set_val_eq, r2_post, Std.Array.set_val_eq, r1_post, Std.Array.set_val_eq,
      list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega), list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega), list_set_getElem! _ _ _ (by simp only [hrl]; omega)]
    by_cases hlo : p < 13 * it.start.val
    · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_right (show ¬ (i56.val = p) by omega), ite_eq_right (show ¬ (i50.val = p) by omega), ite_eq_right (show ¬ (i47.val = p) by omega), ite_eq_right (show ¬ (i41.val = p) by omega), ite_eq_right (show ¬ (i35.val = p) by omega), ite_eq_right (show ¬ (i32.val = p) by omega), ite_eq_right (show ¬ (i26.val = p) by omega), ite_eq_right (show ¬ (i23.val = p) by omega), ite_eq_right (show ¬ (i17.val = p) by omega), ite_eq_right (show ¬ (i11.val = p) by omega), ite_eq_right (show ¬ (i8.val = p) by omega), ite_eq_right (show ¬ (i2.val = p) by omega)]
      exact hinv p hlo b hb
    · obtain ⟨k, hk, hpk⟩ : ∃ k, k < 13 ∧ p = 13 * it.start.val + k := ⟨p - 13 * it.start.val, by omega, by omega⟩
      interval_cases k
      · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_right (show ¬ (i56.val = p) by omega), ite_eq_right (show ¬ (i50.val = p) by omega), ite_eq_right (show ¬ (i47.val = p) by omega), ite_eq_right (show ¬ (i41.val = p) by omega), ite_eq_right (show ¬ (i35.val = p) by omega), ite_eq_right (show ¬ (i32.val = p) by omega), ite_eq_right (show ¬ (i26.val = p) by omega), ite_eq_right (show ¬ (i23.val = p) by omega), ite_eq_right (show ¬ (i17.val = p) by omega), ite_eq_right (show ¬ (i11.val = p) by omega), ite_eq_right (show ¬ (i8.val = p) by omega), ite_eq_left (show i2.val = p by omega), k0]
        rw [show (8 * p + b) / 13 = 8 * it.start.val + 0 by omega, show (8 * p + b) % 13 = b by omega]
      · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_right (show ¬ (i56.val = p) by omega), ite_eq_right (show ¬ (i50.val = p) by omega), ite_eq_right (show ¬ (i47.val = p) by omega), ite_eq_right (show ¬ (i41.val = p) by omega), ite_eq_right (show ¬ (i35.val = p) by omega), ite_eq_right (show ¬ (i32.val = p) by omega), ite_eq_right (show ¬ (i26.val = p) by omega), ite_eq_right (show ¬ (i23.val = p) by omega), ite_eq_right (show ¬ (i17.val = p) by omega), ite_eq_right (show ¬ (i11.val = p) by omega), ite_eq_left (show i8.val = p by omega), k1]
        split_ifs with hb'
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 0 by omega, show (8 * p + b) % 13 = b + 8 by omega]
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 1 by omega, show (8 * p + b) % 13 = b - 5 by omega]
      · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_right (show ¬ (i56.val = p) by omega), ite_eq_right (show ¬ (i50.val = p) by omega), ite_eq_right (show ¬ (i47.val = p) by omega), ite_eq_right (show ¬ (i41.val = p) by omega), ite_eq_right (show ¬ (i35.val = p) by omega), ite_eq_right (show ¬ (i32.val = p) by omega), ite_eq_right (show ¬ (i26.val = p) by omega), ite_eq_right (show ¬ (i23.val = p) by omega), ite_eq_right (show ¬ (i17.val = p) by omega), ite_eq_left (show i11.val = p by omega), k2]
        rw [show (8 * p + b) / 13 = 8 * it.start.val + 1 by omega, show (8 * p + b) % 13 = b + 3 by omega]
      · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_right (show ¬ (i56.val = p) by omega), ite_eq_right (show ¬ (i50.val = p) by omega), ite_eq_right (show ¬ (i47.val = p) by omega), ite_eq_right (show ¬ (i41.val = p) by omega), ite_eq_right (show ¬ (i35.val = p) by omega), ite_eq_right (show ¬ (i32.val = p) by omega), ite_eq_right (show ¬ (i26.val = p) by omega), ite_eq_right (show ¬ (i23.val = p) by omega), ite_eq_left (show i17.val = p by omega), k3]
        split_ifs with hb'
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 1 by omega, show (8 * p + b) % 13 = b + 11 by omega]
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 2 by omega, show (8 * p + b) % 13 = b - 2 by omega]
      · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_right (show ¬ (i56.val = p) by omega), ite_eq_right (show ¬ (i50.val = p) by omega), ite_eq_right (show ¬ (i47.val = p) by omega), ite_eq_right (show ¬ (i41.val = p) by omega), ite_eq_right (show ¬ (i35.val = p) by omega), ite_eq_right (show ¬ (i32.val = p) by omega), ite_eq_right (show ¬ (i26.val = p) by omega), ite_eq_left (show i23.val = p by omega), k4]
        split_ifs with hb'
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 2 by omega, show (8 * p + b) % 13 = b + 6 by omega]
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 3 by omega, show (8 * p + b) % 13 = b - 7 by omega]
      · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_right (show ¬ (i56.val = p) by omega), ite_eq_right (show ¬ (i50.val = p) by omega), ite_eq_right (show ¬ (i47.val = p) by omega), ite_eq_right (show ¬ (i41.val = p) by omega), ite_eq_right (show ¬ (i35.val = p) by omega), ite_eq_right (show ¬ (i32.val = p) by omega), ite_eq_left (show i26.val = p by omega), k5]
        rw [show (8 * p + b) / 13 = 8 * it.start.val + 3 by omega, show (8 * p + b) % 13 = b + 1 by omega]
      · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_right (show ¬ (i56.val = p) by omega), ite_eq_right (show ¬ (i50.val = p) by omega), ite_eq_right (show ¬ (i47.val = p) by omega), ite_eq_right (show ¬ (i41.val = p) by omega), ite_eq_right (show ¬ (i35.val = p) by omega), ite_eq_left (show i32.val = p by omega), k6]
        split_ifs with hb'
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 3 by omega, show (8 * p + b) % 13 = b + 9 by omega]
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 4 by omega, show (8 * p + b) % 13 = b - 4 by omega]
      · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_right (show ¬ (i56.val = p) by omega), ite_eq_right (show ¬ (i50.val = p) by omega), ite_eq_right (show ¬ (i47.val = p) by omega), ite_eq_right (show ¬ (i41.val = p) by omega), ite_eq_left (show i35.val = p by omega), k7]
        rw [show (8 * p + b) / 13 = 8 * it.start.val + 4 by omega, show (8 * p + b) % 13 = b + 4 by omega]
      · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_right (show ¬ (i56.val = p) by omega), ite_eq_right (show ¬ (i50.val = p) by omega), ite_eq_right (show ¬ (i47.val = p) by omega), ite_eq_left (show i41.val = p by omega), k8]
        split_ifs with hb'
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 4 by omega, show (8 * p + b) % 13 = b + 12 by omega]
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 5 by omega, show (8 * p + b) % 13 = b - 1 by omega]
      · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_right (show ¬ (i56.val = p) by omega), ite_eq_right (show ¬ (i50.val = p) by omega), ite_eq_left (show i47.val = p by omega), k9]
        split_ifs with hb'
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 5 by omega, show (8 * p + b) % 13 = b + 7 by omega]
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 6 by omega, show (8 * p + b) % 13 = b - 6 by omega]
      · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_right (show ¬ (i56.val = p) by omega), ite_eq_left (show i50.val = p by omega), k10]
        rw [show (8 * p + b) / 13 = 8 * it.start.val + 6 by omega, show (8 * p + b) % 13 = b + 2 by omega]
      · rw [ite_eq_right (show ¬ (i59.val = p) by omega), ite_eq_left (show i56.val = p by omega), k11]
        split_ifs with hb'
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 6 by omega, show (8 * p + b) % 13 = b + 10 by omega]
        · rw [show (8 * p + b) / 13 = 8 * it.start.val + 7 by omega, show (8 * p + b) % 13 = b - 3 by omega]
      · rw [ite_eq_left (show i59.val = p by omega), k12]
        rw [show (8 * p + b) / 13 = 8 * it.start.val + 7 by omega, show (8 * p + b) % 13 = b + 5 by omega]
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 32 := by omega
    rw [this] at hinv
    exact hinv



theorem bitlen_8191 : bitlen 8191 = 13 := by decide +kernel

/-- `pack_t0` is `SimpleBitPack(w, 2 ^ 13 - 1)`, for `a = 2 ^ 12 - w`. -/
theorem pack_t0_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256)
    (hw : ∀ j < 256, (a.val[j]!).val = 4096 - ((w[j]! : ℕ) : ℤ) ∧ w[j]! < 2 ^ 13) :
    mid.mldsa.pack_t0 a ⦃ out => out.val.map (·.bv) = simpleBitPack w 8191 ⦄ := by
  unfold mid.mldsa.pack_t0
  simp only [mid.mldsa.N]
  step as ⟨i, hi⟩
  refine WP.spec_mono (pack_t0_loop_spec a w hw { start := 0#usize, «end» := i } _
    (by have := hi; simp at this; omega) rfl) ?_
  intro out hout
  exact bytes_simpleBitPack out.val w 8191 13 bitlen_8191 (by simp) (fun p hp b hb => hout p (by omega) b hb)

/-- An `i32` holding `w < 2 ^ 7`, cast to `u8`. -/
theorem hcast_u8 (x : I32) (w : ℕ) (hx : x.val = w) (hw : w < 2 ^ 7) :
    U8.bv (IScalar.hcast UScalarTy.U8 x) = BitVec.ofNat 8 w := by
  rw [show U8.bv (IScalar.hcast UScalarTy.U8 x) = (I32.bv x).signExtend 8 from IScalar.hcast_bv_eq _ _,
    i32_bv_of_nonneg x (by omega), hx, Int.toNat_natCast]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [byte_low w b hb, BitVec.getLsbD_ofNat]
  simp [hb]

/-- `pack_eta4` packs `w`'s 4-bit coefficients, for `a = 4 - w`. -/
theorem pack_eta4_loop_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256)
    (hw : ∀ j < 256, (a.val[j]!).val = 4 - ((w[j]! : ℕ) : ℤ) ∧ w[j]! < 2 ^ 4)
    (iter : core.ops.range.Range Usize) (r : Std.Array U8 128#usize) (he : iter.end.val = 128)
    (hs : iter.start.val = 0) :
    mid.mldsa.pack_eta4_loop iter a r ⦃ out => ∀ p < 128, ∀ b < 8,
      (out.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 4]!).testBit ((8 * p + b) % 4) ⦄ := by
  unfold mid.mldsa.pack_eta4_loop
  apply range_loop' (σ := low.generic.mldsa_poly.MldsaPoly × Std.Array U8 128#usize) 128
    (fun t s => s.1 = a ∧ ∀ p < t, ∀ b < 8,
      (s.2.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 4]!).testBit ((8 * p + b) % 4)) _
    (fun x => mid.mldsa.pack_eta4_loop.body x.1 x.2.1 x.2.2) _ iter (a, r) he (by omega)
    ⟨rfl, by rw [hs]; intro p hp; omega⟩
  rintro it ⟨a', r'⟩ he' hs' ⟨rfl, hinv⟩
  unfold mid.mldsa.pack_eta4_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only at hw hinv
    step*
    refine ⟨by rw [he1]; exact he', hst, by omega, fun p hp b hb => ?_⟩
    rw [hst] at hp
    have hl : a'.val.length = 256 := by simp
    have hv : ∀ (x y : I32) (j : Usize), j.val < 256 → x = a'.val[j.val]! →
        y = core.num.I32.wrapping_sub 4#i32 x → y.val = ((w[j.val]! : ℕ) : ℤ) := by
      intro x y j hj hx hy
      rw [hy, core.num.I32.wrapping_sub_val_eq, hx, (hw _ hj).1]
      have e4 : (4#i32 : I32).val = 4 := rfl
      simp only [e4, Nat.cast_ofNat, sub_sub_cancel]
      have := (hw _ hj).2
      exact bmod32 _ (by omega) (by omega)
    have h3 := hv i2 i3 i1 (by omega) (by rw [i2_post, getElem!_pos a'.val _ (by omega)]) i3_post
    have h7 := hv i6 i7 i5 (by omega) (by rw [i6_post, getElem!_pos a'.val _ (by omega)]) i7_post
    have h4 : i4.bv = BitVec.ofNat 8 (w[i1.val]!) := by
      rw [i4_post]; exact hcast_u8 _ _ h3 (by have := (hw i1.val (by omega)).2; omega)
    have h8 : i8.bv = BitVec.ofNat 8 (w[i5.val]!) := by
      rw [i8_post]; exact hcast_u8 _ _ h7 (by have := (hw i5.val (by omega)).2; omega)
    have q10 : i10.bv = i4.bv ||| i8.bv <<< 4 := by
      have e1 : i10.bv = i4.bv ||| i9.bv := i10_post1
      have e2 : i9.bv = i8.bv <<< 4 := i9_post1
      rw [e1, e2]
    have hz : ∀ c, 4 ≤ c → (w[i1.val]!).testBit c = false :=
      fun c hc => testBit_small _ 4 c (hw _ (by omega)).2 hc
    rw [a1_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by simp; omega)]
    by_cases hpe : it.start.val = p
    · subst hpe
      rw [ite_eq_left rfl, q10, h4, h8, i5_post, i1_post]
      rw [show (8 * it.start.val + b) / 4 = 2 * it.start.val + b / 4 by omega,
        show (8 * it.start.val + b) % 4 = b % 4 by omega]
      rw [i1_post] at hz
      interval_cases b <;> simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat] <;> simp [hz]
    · rw [ite_eq_right hpe]
      exact hinv p (by omega) b hb
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 128 := by omega
    rw [this] at hinv
    exact hinv


theorem bitlen_8 : bitlen 8 = 4 := by decide +kernel

theorem bitlen_4 : bitlen 4 = 3 := by decide +kernel

/-- `pack_eta4` is `SimpleBitPack(w, 8)`, for `a = 4 - w`. -/
theorem pack_eta4_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256)
    (hw : ∀ j < 256, (a.val[j]!).val = 4 - ((w[j]! : ℕ) : ℤ) ∧ w[j]! < 2 ^ 4) :
    mid.mldsa.pack_eta4 a ⦃ out => out.val.map (·.bv) = simpleBitPack w 8 ⦄ := by
  unfold mid.mldsa.pack_eta4
  simp only [mid.mldsa.N]
  step as ⟨i, hi⟩
  refine WP.spec_mono (pack_eta4_loop_spec a w hw { start := 0#usize, «end» := i } _
    (by have := hi; simp at this; omega) rfl) ?_
  intro out hout
  exact bytes_simpleBitPack out.val w 8 4 bitlen_8 (by simp) (fun p hp b hb => hout p (by omega) b hb)

/-- Each `t` of `pack_eta2`'s batch `i`: `w`'s coefficients, for `a = 2 - w`. -/
theorem pack_eta2_inner_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256)
    (hw : ∀ j < 256, (a.val[j]!).val = 2 - ((w[j]! : ℕ) : ℤ) ∧ w[j]! < 2 ^ 3) (i : Usize) (hi : i.val < 32)
    (t : Std.Array U8 8#usize) :
    mid.mldsa.pack_eta2_loop0_loop0 { start := 0#usize, «end» := 8#usize } a i t ⦃ r =>
      r.1 = a ∧ ∀ j < 8, (r.2.val[j]!).bv = BitVec.ofNat 8 (w[8 * i.val + j]!) ⦄ := by
  unfold mid.mldsa.pack_eta2_loop0_loop0
  apply range_loop' (σ := low.generic.mldsa_poly.MldsaPoly × Std.Array U8 8#usize) 8
    (fun n g => g.1 = a ∧ ∀ j < n, (g.2.val[j]!).bv = BitVec.ofNat 8 (w[8 * i.val + j]!)) _
    (fun x => mid.mldsa.pack_eta2_loop0_loop0.body i x.1 x.2.1 x.2.2) _ _ (a, t) rfl (by simp)
    ⟨rfl, fun j hj => by simp at hj⟩
  rintro it ⟨a', t'⟩ he' hs' ⟨rfl, hinv⟩
  simp only at hinv
  unfold mid.mldsa.pack_eta2_loop0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hj : it.start.val < 8 := by omega
    step*
    have hk : i2.val < 256 := by rw [i2_post, i1_post]; omega
    obtain ⟨hwa, hwb⟩ := hw i2.val hk
    have hi3 : i3.val = 2 - ((w[i2.val]! : ℕ) : ℤ) := by
      rw [i3_post, ← getElem!_pos a'.val _ (by simp; omega)]
      exact hwa
    have hi4 : i4.val = ((w[i2.val]! : ℕ) : ℤ) := by
      rw [i4_post, core.num.I32.wrapping_sub_val_eq, hi3]
      have e2 : (2#i32 : I32).val = 2 := rfl
      simp only [e2, sub_sub_cancel]
      exact bmod32 _ (by omega) (by omega)
    have hi5 : i5.bv = BitVec.ofNat 8 (w[i2.val]!) := by
      rw [i5_post]; exact hcast_u8 _ _ hi4 (by omega)
    refine ⟨by rw [he1]; exact he', hst, hj, fun j hj' => ?_⟩
    rw [a1_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by simp; omega)]
    by_cases hje : it.start.val = j
    · subst hje
      rw [ite_eq_left rfl, hi5, i2_post, i1_post]
    · rw [ite_eq_right hje]
      exact hinv j (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    exact ⟨trivial, fun j hj => hinv j (by omega)⟩

set_option maxHeartbeats 1000000 in
/-- `pack_eta2` packs `w`'s 3-bit coefficients, for `a = 2 - w`. -/
theorem pack_eta2_loop_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256)
    (hw : ∀ j < 256, (a.val[j]!).val = 2 - ((w[j]! : ℕ) : ℤ) ∧ w[j]! < 2 ^ 3)
    (iter : core.ops.range.Range Usize) (r : Std.Array U8 96#usize) (he : iter.end.val = 32)
    (hs : iter.start.val = 0) :
    mid.mldsa.pack_eta2_loop0 iter a r ⦃ out => ∀ p < 96, ∀ b < 8,
      (out.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 3]!).testBit ((8 * p + b) % 3) ⦄ := by
  unfold mid.mldsa.pack_eta2_loop0
  apply range_loop' (σ := low.generic.mldsa_poly.MldsaPoly × Std.Array U8 96#usize) 32
    (fun t s => s.1 = a ∧ ∀ p < 3 * t, ∀ b < 8,
      (s.2.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 3]!).testBit ((8 * p + b) % 3)) _
    (fun x => mid.mldsa.pack_eta2_loop0.body x.1 x.2.1 x.2.2) _ iter (a, r) he (by omega)
    ⟨rfl, by rw [hs]; intro p hp; omega⟩
  rintro it ⟨a', r'⟩ he' hs' ⟨rfl, hinv⟩
  unfold mid.mldsa.pack_eta2_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only at hw hinv
    step with pack_eta2_inner_spec a' w hw it.start (by omega) _ as ⟨a1, t1, ha1, ht1⟩
    have hlt' : it.start.val < 32 := by omega
    step*
    repeat (on_goal 1 => (rw [i7_post]; scalar_tac))
    refine ⟨by rw [he1]; exact he', hst, by omega, ha1, fun p hp b hb => ?_⟩
    rw [hst] at hp
    have hrl : r'.val.length = 96 := r'.property
    have hv : ∀ (x : U8) (j : ℕ) (hj : j < 8), x = t1.val[j]! → x.bv = BitVec.ofNat 8 (w[8 * it.start.val + j]!) :=
      fun x j hj hx => by rw [hx]; exact ht1 j hj
    have h0 : i1.bv = BitVec.ofNat 8 (w[8 * it.start.val]!) := by
      simpa using hv i1 0 (by omega) (by rw [i1_post, getElem!_pos t1.val 0 (by simp)])
    have h1 := hv i2 1 (by omega) (by rw [i2_post, getElem!_pos t1.val 1 (by simp)])
    have h2 := hv i5 2 (by omega) (by rw [i5_post, getElem!_pos t1.val 2 (by simp)])
    have h3 := hv i10 3 (by omega) (by rw [i10_post, getElem!_pos t1.val 3 (by simp)])
    have h4 := hv i13 4 (by omega) (by rw [i13_post, getElem!_pos t1.val 4 (by simp)])
    have h5 := hv i16 5 (by omega) (by rw [i16_post, getElem!_pos t1.val 5 (by simp)])
    have h6 := hv i21 6 (by omega) (by rw [i21_post, getElem!_pos t1.val 6 (by simp)])
    have h7 := hv i24 7 (by omega) (by rw [i24_post, getElem!_pos t1.val 7 (by simp)])
    have hz : ∀ j < 8, ∀ c, 3 ≤ c → (w[8 * it.start.val + j]!).testBit c = false :=
      fun j hj c hc => testBit_small _ 3 c (hw _ (by omega)).2 hc
    have hz0 : ∀ c, 3 ≤ c → (w[8 * it.start.val]!).testBit c = false := by simpa using hz 0 (by omega)
    have hz1 := hz 1 (by omega)
    have hz2 := hz 2 (by omega)
    have hz3 := hz 3 (by omega)
    have hz4 := hz 4 (by omega)
    have hz5 := hz 5 (by omega)
    have hz6 := hz 6 (by omega)
    have hz7 := hz 7 (by omega)
    have q8 : i8.bv = (i1.bv ||| i2.bv <<< 3) ||| i5.bv <<< 6 := by
      have e1 : i8.bv = i4.bv ||| i6.bv := i8_post1
      have e2 : i4.bv = i1.bv ||| i3.bv := i4_post1
      have e3 : i3.bv = i2.bv <<< 3 := i3_post1
      have e4 : i6.bv = i5.bv <<< 6 := i6_post1
      rw [e1, e2, e3, e4]
    have q19 : i19.bv = ((i5.bv >>> 2 ||| i10.bv <<< 1) ||| i13.bv <<< 4) ||| i16.bv <<< 7 := by
      have e1 : i19.bv = i15.bv ||| i17.bv := i19_post1
      have e2 : i15.bv = i12.bv ||| i14.bv := i15_post1
      have e3 : i12.bv = i9.bv ||| i11.bv := i12_post1
      have e4 : i9.bv = i5.bv >>> 2 := i9_post1
      have e5 : i11.bv = i10.bv <<< 1 := i11_post1
      have e6 : i14.bv = i13.bv <<< 4 := i14_post1
      have e7 : i17.bv = i16.bv <<< 7 := i17_post1
      rw [e1, e2, e3, e4, e5, e6, e7]
    have q27 : i27.bv = (i16.bv >>> 1 ||| i21.bv <<< 2) ||| i24.bv <<< 5 := by
      have e1 : i27.bv = i23.bv ||| i25.bv := i27_post1
      have e2 : i23.bv = i20.bv ||| i22.bv := i23_post1
      have e3 : i20.bv = i16.bv >>> 1 := i20_post1
      have e4 : i22.bv = i21.bv <<< 2 := i22_post1
      have e5 : i25.bv = i24.bv <<< 5 := i25_post1
      rw [e1, e2, e3, e4, e5]
    rw [a2_post, Std.Array.set_val_eq, r2_post, Std.Array.set_val_eq, r1_post, Std.Array.set_val_eq,
      list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega),
      list_set_getElem! _ _ _ (by simp only [List.length_set, hrl]; omega),
      list_set_getElem! _ _ _ (by simp only [hrl]; omega)]
    by_cases hlo : p < 3 * it.start.val
    · rw [ite_eq_right (show ¬ (i26.val = p) by omega), ite_eq_right (show ¬ (i18.val = p) by omega),
        ite_eq_right (show ¬ (i7.val = p) by omega)]
      exact hinv p hlo b hb
    · obtain ⟨k, hk, hpk⟩ : ∃ k, k < 3 ∧ p = 3 * it.start.val + k := ⟨p - 3 * it.start.val, by omega, by omega⟩
      interval_cases k
      · rw [ite_eq_right (show ¬ (i26.val = p) by omega), ite_eq_right (show ¬ (i18.val = p) by omega),
          ite_eq_left (show i7.val = p by omega), q8, h0, h1, h2,
          show (8 * p + b) / 3 = 8 * it.start.val + (8 * 0 + b) / 3 by omega,
          show (8 * p + b) % 3 = (8 * 0 + b) % 3 by omega]
        interval_cases b <;> simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_ofNat] <;> simp [hz0, hz1, hz2]
      · rw [ite_eq_right (show ¬ (i26.val = p) by omega), ite_eq_left (show i18.val = p by omega), q19,
          h2, h3, h4, h5,
          show (8 * p + b) / 3 = 8 * it.start.val + (8 * 1 + b) / 3 by omega,
          show (8 * p + b) % 3 = (8 * 1 + b) % 3 by omega]
        interval_cases b <;> simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_ofNat] <;> simp [hz2, hz3, hz4, hz5]
      · rw [ite_eq_left (show i26.val = p by omega), q27, h5, h6, h7,
          show (8 * p + b) / 3 = 8 * it.start.val + (8 * 2 + b) / 3 by omega,
          show (8 * p + b) % 3 = (8 * 2 + b) % 3 by omega]
        interval_cases b <;> simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_ofNat] <;> simp [hz5, hz6, hz7]
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 32 := by omega
    rw [this] at hinv
    exact hinv


/-- `pack_eta2` is `SimpleBitPack(w, 4)`, for `a = 2 - w`. -/
theorem pack_eta2_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256)
    (hw : ∀ j < 256, (a.val[j]!).val = 2 - ((w[j]! : ℕ) : ℤ) ∧ w[j]! < 2 ^ 3) :
    mid.mldsa.pack_eta2 a ⦃ out => out.val.map (·.bv) = simpleBitPack w 4 ⦄ := by
  unfold mid.mldsa.pack_eta2
  simp only [mid.mldsa.N]
  step as ⟨i, hi⟩
  refine WP.spec_mono (pack_eta2_loop_spec a w hw { start := 0#usize, «end» := i } _
    (by have := hi; simp at this; omega) rfl) ?_
  intro out hout
  exact bytes_simpleBitPack out.val w 4 3 bitlen_4 (by simp) (fun p hp b hb => hout p (by omega) b hb)

/-- `BitPack(w, a, b)` is `SimpleBitPack` of `b - w`. -/
theorem bitPack_eq (w : IPoly) (a b : ℕ) :
    bitPack w a b = simpleBitPack (w.map fun wi => ((b : ℤ) - wi).toNat) (a + b) := by
  simp only [bitPack, simpleBitPack, Vector.toList_map, List.flatMap_map]

theorem map_get {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (v : Vector α 256) (j : ℕ) (hj : j < 256) :
    (v.map f)[j]! = f v[j]! := by
  rw [getElem!_pos _ j hj, getElem!_pos v j hj, Vector.getElem_map]

/-- `pack_eta` is `BitPack(c, η, η)` of a polynomial `c` of coefficients in
`[-η, η]`, for the parameter set's `η`, 2 or 4. -/
theorem pack_eta_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (E : I32)
    (hE : P.ETA = ok E) (hEv : E.val = 2 ∨ E.val = 4) (r : Slice U8)
    (hr : r.length = 32 * bitlen (2 * E.val.toNat)) (a : low.generic.mldsa_poly.MldsaPoly) (c : IPoly)
    (hc : ∀ j < 256, (a.val[j]!).val = c[j]! ∧ -E.val ≤ c[j]! ∧ c[j]! ≤ E.val) :
    mid.mldsa.pack_eta P r a ⦃ s => s.val.map (·.bv) = bitPack c E.val.toNat E.val.toNat ⦄ := by
  unfold mid.mldsa.pack_eta
  have hr' : r.val.length = r.length := rfl
  rw [bitPack_eq]
  rcases hEv with h | h
  · obtain rfl : E = 2#i32 := IScalar.eq_of_val_eq h
    simp only [hE, bind_ok]
    have hw : ∀ j < 256, (a.val[j]!).val = 2 - (((c.map fun ci => ((2 : ℤ) - ci).toNat)[j]! : ℕ) : ℤ) ∧
        (c.map fun ci => ((2 : ℤ) - ci).toNat)[j]! < 2 ^ 3 := by
      intro j hj
      rw [map_get _ _ j hj]
      obtain ⟨h1, h2, h3⟩ := hc j hj
      rw [h] at h2 h3
      refine ⟨by rw [h1]; omega, by omega⟩
    split
    · step with pack_eta2_spec a _ hw as ⟨a1, ha1⟩
      simp only [lift, bind_ok]
      step with core.slice.Slice.copy_from_slice.step_spec _ r a1.to_slice
        (by simp only [Slice.length, Std.Array.val_to_slice, a1.property]; rw [hr', hr, h]; decide +kernel)
        as ⟨s1, hs1⟩
      rw [hs1, Std.Array.val_to_slice, ha1, h]
      rfl
    · rename_i hne
      exact absurd rfl hne
  · obtain rfl : E = 4#i32 := IScalar.eq_of_val_eq h
    simp only [hE, bind_ok]
    have hw : ∀ j < 256, (a.val[j]!).val = 4 - (((c.map fun ci => ((4 : ℤ) - ci).toNat)[j]! : ℕ) : ℤ) ∧
        (c.map fun ci => ((4 : ℤ) - ci).toNat)[j]! < 2 ^ 4 := by
      intro j hj
      rw [map_get _ _ j hj]
      obtain ⟨h1, h2, h3⟩ := hc j hj
      rw [h] at h2 h3
      refine ⟨by rw [h1]; omega, by omega⟩
    split
    · rename_i heq
      exact absurd heq (by decide)
    · step with pack_eta4_spec a _ hw as ⟨a1, ha1⟩
      simp only [lift, bind_ok]
      step with core.slice.Slice.copy_from_slice.step_spec _ r a1.to_slice
        (by simp only [Slice.length, Std.Array.val_to_slice, a1.property]; rw [hr', hr, h]; decide +kernel)
        as ⟨s1, hs1⟩
      rw [hs1, Std.Array.val_to_slice, ha1, h]
      rfl


/-- `add` adds coefficientwise, for coefficients at most `q - 1` in
magnitude. -/
theorem add_spec (a b : Coeffs) (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416)
    (hb : ∀ i < 256, |(b.val[i]!).val| ≤ 8380416) :
    mid.mldsa.add a b ⦃ r => ∀ i < 256, (r.val[i]!).val = (a.val[i]!).val + (b.val[i]!).val ⦄ := by
  unfold mid.mldsa.add mid.mldsa.add_loop
  simp only [mid.mldsa.N]
  apply range_loop' (σ := Coeffs × Coeffs) 256
    (fun t (g : Coeffs × Coeffs) => g.2 = b ∧
      (∀ i < t, (g.1.val[i]!).val = (a.val[i]!).val + (b.val[i]!).val) ∧
      ∀ i, t ≤ i → g.1.val[i]! = a.val[i]!) _ _ _
    { start := 0#usize, «end» := 256#usize } (a, b) rfl (by simp)
    ⟨rfl, fun i hi => by simp at hi, fun _ _ => rfl⟩
  rintro it ⟨g, b'⟩ he' hs' ⟨rfl, hinv, hrest⟩
  simp only at hb hinv hrest
  unfold mid.mldsa.add_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl : g.val.length = 256 := g.property
    step*
    have hgs : g.val[it.start.val]! = a.val[it.start.val]! := hrest _ le_rfl
    refine ⟨by rw [he1]; exact he', hst, by omega, fun i hi => ?_, fun i hi => ?_⟩
    · rw [a1_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by omega)]
      by_cases hie : it.start.val = i
      · subst hie
        have h1 := abs_le.mp (ha it.start.val (by omega))
        have h2 := abs_le.mp (hb it.start.val (by omega))
        rw [ite_eq_left rfl, i2_post, core.num.I32.wrapping_add_val_eq, i_post, i1_post,
          ← getElem!_pos g.val _ (by omega), ← getElem!_pos b'.val _ (by have : b'.val.length = 256 := b'.property; omega), hgs]
        generalize (a.val[it.start.val]!).val = x at h1 ⊢
        generalize (b'.val[it.start.val]!).val = y at h2 ⊢
        exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
      · rw [ite_eq_right hie]
        exact hinv i (by omega)
    · rw [a1_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by omega), ite_eq_right (by omega)]
      exact hrest i (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    intro i hi
    exact hinv i (by omega)

end MlDsaKeyPack

end rind.x86_64
