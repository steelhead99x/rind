module
public import Rind.X86_64.MlDsaPack
@[expose] public section

/-!
# ML-DSA's `w1Encode` on x86_64

`pack_w1` packs a polynomial of `w1'` as FIPS 204's `SimpleBitPack` does
(Algorithm 28's `w1Encode`), 4 bits a coefficient for ML-DSA-65 and -87 and 6
for ML-DSA-44.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaW1

open MlKemCoding MlDsaRoutines MlDsaPack

/-- rind's polynomial `a` holds `w`, whose coefficients are below `2 ^ W`. -/
def Holds (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (W : ℕ) : Prop :=
  ∀ j < 256, (a.val[j]!).bv = BitVec.ofNat 32 (w[j]!) ∧ w[j]! < 2 ^ W

theorem testBit_small (x k i : ℕ) (hx : x < 2 ^ k) (hi : k ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))

/-- A byte of `pack_w1`: the `t` low bits of `w0`, then `w1`'s. -/
theorem byte_lo (w0 w1 t : ℕ) (ht : t ≤ 8) (h0 : w0 < 2 ^ t) (b : ℕ) (hb : b < 8) :
    (((BitVec.ofNat 32 w0) ||| (BitVec.ofNat 32 w1) <<< t).signExtend 8).getLsbD b =
      if b < t then w0.testBit b else w1.testBit (b - t) := by
  have h32 : b < 32 := by omega
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    h32, hb, decide_true, ite_true, Bool.true_and, show b - t < 32 by omega]
  by_cases h4 : b < t
  · simp [h4]
  · simp [h4, testBit_small w0 t b h0 (by omega)]

/-- A byte of `pack_w1_88`: `w0`'s bits from `s` on, `t` of them, then `w1`'s. -/
theorem byte_mid (w0 w1 s t : ℕ) (ht : t ≤ 8) (hs : s ≤ 24) (h0 : w0 < 2 ^ (s + t)) (b : ℕ) (hb : b < 8) :
    ((((BitVec.ofNat 32 w0).sshiftRight s) ||| (BitVec.ofNat 32 w1) <<< t).signExtend 8).getLsbD b =
      if b < t then w0.testBit (b + s) else w1.testBit (b - t) := by
  have h32 : b < 32 := by omega
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_sshiftRight, h32, hb, decide_true, ite_true, Bool.true_and, show b - t < 32 by omega,
    show s + b < 32 by omega, show ¬ 32 ≤ b by omega, decide_false, Bool.not_false]
  by_cases h4 : b < t
  · simp [h4, Nat.add_comm s b]
  · simp [h4, Nat.add_comm s b, testBit_small w0 (s + t) (b + s) h0 (by omega)]

theorem pack_w1_32_loop_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (ha : Holds a w 4)
    (iter : core.ops.range.Range Usize) (r : Std.Array U8 128#usize) (he : iter.end.val = 128)
    (hs : iter.start.val = 0) :
    mid.mldsa.pack_w1_32_loop iter a r ⦃ out => ∀ p < 128, ∀ b < 8,
      (out.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 4]!).testBit ((8 * p + b) % 4) ⦄ := by
  unfold mid.mldsa.pack_w1_32_loop
  apply range_loop' (σ := low.generic.mldsa_poly.MldsaPoly × Std.Array U8 128#usize) 128
    (fun t s => s.1 = a ∧ ∀ p < t, ∀ b < 8,
      (s.2.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 4]!).testBit ((8 * p + b) % 4)) _
    (fun x => mid.mldsa.pack_w1_32_loop.body x.1 x.2.1 x.2.2) _ iter (a, r) he (by omega)
    ⟨rfl, by rw [hs]; intro p hp; omega⟩
  rintro it ⟨a', r'⟩ he' hs' ⟨rfl, hinv⟩
  unfold mid.mldsa.pack_w1_32_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    step*
    simp only at ha
    refine ⟨by rw [he1]; exact he', hst, by omega, fun p hp b hb => ?_⟩
    rw [hst] at hp
    have hl : a'.val.length = 256 := by simp
    have h2 : i2.bv = BitVec.ofNat 32 (w[2 * it.start.val]!) := by
      rw [i2_post, ← getElem!_pos a'.val i1.val (by omega), i1_post]
      exact (ha _ (by omega)).1
    have h4 : i4.bv = BitVec.ofNat 32 (w[2 * it.start.val + 1]!) := by
      rw [i4_post, ← getElem!_pos a'.val i3.val (by omega), i3_post, i1_post]
      exact (ha _ (by omega)).1
    rw [a1_post, Std.Array.set_val_eq]
    by_cases hpi : p = it.start.val
    · rw [hpi, getElem!_set_self _ _ _ (by simp; omega), i7_post,
        show U8.bv (IScalar.hcast UScalarTy.U8 i6) = (I32.bv i6).signExtend 8 from IScalar.hcast_bv_eq _ _]
      have q6 : i6.bv = i2.bv ||| i5.bv := i6_post1
      have q5 : i5.bv = i4.bv <<< 4 := i5_post1
      rw [q6, q5, h2, h4]
      rw [byte_lo _ _ 4 (by omega) (ha _ (by omega)).2 b hb]
      split_ifs with hb4
      · rw [show (8 * it.start.val + b) / 4 = 2 * it.start.val by omega,
          show (8 * it.start.val + b) % 4 = b by omega]
      · rw [show (8 * it.start.val + b) / 4 = 2 * it.start.val + 1 by omega,
          show (8 * it.start.val + b) % 4 = b - 4 by omega]
    · rw [getElem!_set_ne _ _ _ _ (Ne.symm hpi)]
      simp only at hinv
      exact hinv p (by omega) b hb
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 128 := by omega
    rw [this] at hinv
    exact hinv

theorem pack_w1_88_loop_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (ha : Holds a w 6)
    (iter : core.ops.range.Range Usize) (r : Std.Array U8 192#usize) (he : iter.end.val = 64)
    (hs : iter.start.val = 0) :
    mid.mldsa.pack_w1_88_loop iter a r ⦃ out => ∀ p < 192, ∀ b < 8,
      (out.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 6]!).testBit ((8 * p + b) % 6) ⦄ := by
  unfold mid.mldsa.pack_w1_88_loop
  apply range_loop' (σ := low.generic.mldsa_poly.MldsaPoly × Std.Array U8 192#usize) 64
    (fun t s => s.1 = a ∧ ∀ p < 3 * t, ∀ b < 8,
      (s.2.val[p]!).bv.getLsbD b = (w[(8 * p + b) / 6]!).testBit ((8 * p + b) % 6)) _
    (fun x => mid.mldsa.pack_w1_88_loop.body x.1 x.2.1 x.2.2) _ iter (a, r) he (by omega)
    ⟨rfl, by rw [hs]; intro p hp; omega⟩
  rintro it ⟨a', r'⟩ he' hs' ⟨rfl, hinv⟩
  unfold mid.mldsa.pack_w1_88_loop.body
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
    have e10 : i10 = i4 := by rw [i10_post]; rfl
    have e16 : i16 = i6 := by rw [i16_post]; rfl
    have e22 : i22 = i8 := by rw [i22_post]; rfl
    have k0 : (U8.bv i14).getLsbD b = if b < 6 then (w[4 * it.start.val]!).testBit b
        else (w[4 * it.start.val + 1]!).testBit (b - 6) := by
      rw [i14_post, show U8.bv (IScalar.hcast UScalarTy.U8 i12) = (I32.bv i12).signExtend 8 from
        IScalar.hcast_bv_eq _ _]
      have q12 : i12.bv = i9.bv ||| i11.bv := i12_post1
      have q11 : i11.bv = i10.bv <<< 6 := i11_post1
      rw [q12, q11, e9, e10, h2, h4]
      exact byte_lo _ _ 6 (by omega) (ha _ (by omega)).2 b hb
    have k1 : (U8.bv i20).getLsbD b = if b < 4 then (w[4 * it.start.val + 1]!).testBit (b + 2)
        else (w[4 * it.start.val + 2]!).testBit (b - 4) := by
      rw [i20_post, show U8.bv (IScalar.hcast UScalarTy.U8 i18) = (I32.bv i18).signExtend 8 from
        IScalar.hcast_bv_eq _ _]
      have q18 : i18.bv = i15.bv ||| i17.bv := i18_post1
      have q15 : i15.bv = i10.bv.sshiftRight 2 := i15_post1
      have q17 : i17.bv = i16.bv <<< 4 := i17_post1
      rw [q18, q15, q17, e10, e16, h4, h6]
      exact byte_mid _ _ 2 4 (by omega) (by omega) (ha _ (by omega)).2 b hb
    have k2 : (U8.bv i26).getLsbD b = if b < 2 then (w[4 * it.start.val + 2]!).testBit (b + 4)
        else (w[4 * it.start.val + 3]!).testBit (b - 2) := by
      rw [i26_post, show U8.bv (IScalar.hcast UScalarTy.U8 i24) = (I32.bv i24).signExtend 8 from
        IScalar.hcast_bv_eq _ _]
      have q24 : i24.bv = i21.bv ||| i23.bv := i24_post1
      have q21 : i21.bv = i16.bv.sshiftRight 4 := i21_post1
      have q23 : i23.bv = i22.bv <<< 2 := i23_post1
      rw [q24, q21, q23, e16, e22, h6, h8]
      exact byte_mid _ _ 4 2 (by omega) (by omega) (ha _ (by omega)).2 b hb
    have hr1 : (r'.val.set i13.val i14).length = 192 := by simp
    have hr2 : ((r'.val.set i13.val i14).set i19.val i20).length = 192 := by simp
    rw [a1_post, Std.Array.set_val_eq, r2_post, Std.Array.set_val_eq, r1_post, Std.Array.set_val_eq,
      list_set_getElem! _ _ _ (by rw [hr2]; omega), list_set_getElem! _ _ _ (by rw [hr1]; omega),
      list_set_getElem! _ _ _ (by simp; omega)]
    split_ifs with p2 p1 p0
    · rw [k2]
      split_ifs with hb2
      · rw [show (8 * p + b) / 6 = 4 * it.start.val + 2 by omega, show (8 * p + b) % 6 = b + 4 by omega]
      · rw [show (8 * p + b) / 6 = 4 * it.start.val + 3 by omega, show (8 * p + b) % 6 = b - 2 by omega]
    · rw [k1]
      split_ifs with hb2
      · rw [show (8 * p + b) / 6 = 4 * it.start.val + 1 by omega, show (8 * p + b) % 6 = b + 2 by omega]
      · rw [show (8 * p + b) / 6 = 4 * it.start.val + 2 by omega, show (8 * p + b) % 6 = b - 4 by omega]
    · rw [k0]
      split_ifs with hb2
      · rw [show (8 * p + b) / 6 = 4 * it.start.val by omega, show (8 * p + b) % 6 = b by omega]
      · rw [show (8 * p + b) / 6 = 4 * it.start.val + 1 by omega, show (8 * p + b) % 6 = b - 6 by omega]
    · exact hinv p (by omega) b hb
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 64 := by omega
    rw [this] at hinv
    exact hinv

/-- rind's bytes, whose bit `b` of byte `p` is bit `8p + b` of the packing, are
`SimpleBitPack(w, B)`. -/
theorem bytes_simpleBitPack (out : List U8) (w : Vector ℕ 256) (B W : ℕ) (hB : bitlen B = W)
    (hlen : out.length = 32 * W)
    (hbits : ∀ p < 32 * W, ∀ b < 8, (out[p]!).bv.getLsbD b = (w[(8 * p + b) / W]!).testBit ((8 * p + b) % W)) :
    out.map (·.bv) = simpleBitPack w B := by
  apply bv_eq_simpleBitPack out w B (by rw [hB]; exact hlen)
  intro k hk
  rw [hB] at hk ⊢
  rw [leNat_testBit, show (out[k / 8]!).val.testBit (k % 8) = (out[k / 8]!).bv.getLsbD (k % 8) from
    BitVec.testBit_toNat _, hbits (k / 8) (by omega) (k % 8) (by omega), show 8 * (k / 8) + k % 8 = k by omega]

theorem bitlen_15 : bitlen 15 = 4 := by decide +kernel

theorem bitlen_43 : bitlen 43 = 6 := by decide +kernel

/-- `pack_w1_32` is `SimpleBitPack(w, 15)`. -/
theorem pack_w1_32_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (ha : Holds a w 4) :
    mid.mldsa.pack_w1_32 a ⦃ out => out.val.map (·.bv) = simpleBitPack w 15 ⦄ := by
  unfold mid.mldsa.pack_w1_32
  simp only [mid.mldsa.N]
  step as ⟨i, hi⟩
  refine WP.spec_mono (pack_w1_32_loop_spec a w ha { start := 0#usize, «end» := i } _
    (by have := hi; simp at this; omega) rfl) ?_
  intro out hout
  exact bytes_simpleBitPack out.val w 15 4 bitlen_15 (by simp) (fun p hp b hb => hout p (by omega) b hb)

/-- `pack_w1_88` is `SimpleBitPack(w, 43)`. -/
theorem pack_w1_88_spec (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (ha : Holds a w 6) :
    mid.mldsa.pack_w1_88 a ⦃ out => out.val.map (·.bv) = simpleBitPack w 43 ⦄ := by
  unfold mid.mldsa.pack_w1_88
  simp only [mid.mldsa.N]
  step as ⟨i, hi⟩
  refine WP.spec_mono (pack_w1_88_loop_spec a w ha { start := 0#usize, «end» := i } _
    (by have := hi; simp at this; omega) rfl) ?_
  intro out hout
  exact bytes_simpleBitPack out.val w 43 6 bitlen_43 (by simp) (fun p hp b hb => hout p (by omega) b hb)

/-- `pack_w1` packs a polynomial of `w1'` as `w1Encode` does: 6 bits a
coefficient when `W1_PACKED` is 192 (ML-DSA-44), and 4 otherwise. -/
theorem pack_w1_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (WP : Usize)
    (hW : P.W1_PACKED = ok WP) (r : Slice U8) (hr : r.length = WP.val)
    (a : low.generic.mldsa_poly.MldsaPoly) (w : Vector ℕ 256) (B : ℕ)
    (hcase : (WP.val = 192 ∧ B = 43 ∧ Holds a w 6) ∨ (WP.val = 128 ∧ B = 15 ∧ Holds a w 4)) :
    mid.mldsa.pack_w1 P r a ⦃ s => s.val.map (·.bv) = simpleBitPack w B ⦄ := by
  unfold mid.mldsa.pack_w1
  simp only [hW, bind_ok]
  have hr' : r.val.length = WP.val := hr
  rcases hcase with ⟨h192, rfl, ha⟩ | ⟨h128, rfl, ha⟩
  · split
    · step with pack_w1_88_spec a w ha as ⟨a1, ha1⟩
      simp only [lift, bind_ok]
      step with core.slice.Slice.copy_from_slice.step_spec _ r a1.to_slice (by simp; omega) as ⟨s, hs⟩
      rw [hs, Std.Array.val_to_slice]
      exact ha1
    · rename_i hne
      exact absurd h192 hne
  · split
    · rename_i heq
      omega
    · step with pack_w1_32_spec a w ha as ⟨a1, ha1⟩
      simp only [lift, bind_ok]
      step with core.slice.Slice.copy_from_slice.step_spec _ r a1.to_slice (by simp; omega) as ⟨s, hs⟩
      rw [hs, Std.Array.val_to_slice]
      exact ha1

/-! ## UseHint -/

theorem high32_lt (r : Zq) : (holDecompose 523776 r.val).1 < 16 := by
  have hr := r.isLt
  unfold holDecompose cmod
  dsimp only
  split <;> split <;> simp_all [q] <;> omega

theorem high88_lt (r : Zq) : (holDecompose 190464 r.val).1 < 44 := by
  have hr := r.isLt
  unfold holDecompose cmod
  dsimp only
  split <;> split <;> simp_all [q] <;> omega

/-- `UseHint` for ML-DSA-65 and -87 is a 4-bit natural number. -/
theorem useHint32_nat (r : Zq) (h : Bool) : ∃ m : ℕ, m < 2 ^ 4 ∧ useHint 261888 h r = m := by
  refine ⟨holUseHint32 h.toNat r.val, ?_, (useHint32_eq r h).symm⟩
  have := high32_lt r
  unfold holUseHint32
  generalize holDecompose 523776 r.val = p at *
  obtain ⟨hi, lo⟩ := p
  dsimp only at *
  split_ifs <;> omega

/-- `UseHint` for ML-DSA-44 is a natural number below 44. -/
theorem useHint88_nat (r : Zq) (h : Bool) : ∃ m : ℕ, m < 2 ^ 6 ∧ useHint 95232 h r = m := by
  refine ⟨holUseHint88 h.toNat r.val, ?_, (useHint88_eq r h).symm⟩
  have := high88_lt r
  unfold holUseHint88
  generalize holDecompose 190464 r.val = p at *
  obtain ⟨hi, lo⟩ := p
  dsimp only at *
  split_ifs <;> omega

theorem holds_of_useHint (out : Coeffs) (γ W : ℕ) (f : Fin 256 → Zq) (b : Fin 256 → Bool)
    (hγ : ∀ r h, ∃ m : ℕ, m < 2 ^ W ∧ useHint γ h r = m)
    (hout : ∀ i : Fin 256, (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint γ (b i) (f i))) :
    Holds out (Vector.ofFn fun j => (useHint γ (b j) (f j)).toNat) W := by
  intro j hj
  obtain ⟨m, hm, he⟩ := hγ (f ⟨j, hj⟩) (b ⟨j, hj⟩)
  have hv : (Vector.ofFn fun j => (useHint γ (b j) (f j)).toNat)[j]! = m := by
    rw [getElem!_pos _ j hj, Vector.getElem_ofFn]
    simp [he]
  rw [hv]
  refine ⟨?_, hm⟩
  rw [hout ⟨j, hj⟩, he]
  simp

/-- `use_hint` applies Algorithm 40 to each coefficient, with ML-DSA-44's
`γ₂` or the others'. -/
theorem use_hint_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (G2 : I32)
    (hG : P.GAMMA2 = ok G2) (γ : ℕ) (hγ : (γ : ℤ) = G2.val) (hγv : γ = 95232 ∨ γ = 261888)
    (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool) (hh : ∀ i, unsigned h i = (b i).toNat) :
    mid.mldsa.use_hint P a h ⦃ out => Holds out (Vector.ofFn fun j => (useHint γ (b j) (coeff a ha j)).toNat)
      (if γ = 95232 then 6 else 4) ⦄ := by
  unfold mid.mldsa.use_hint
  simp only [mid.mldsa.Q, hG, bind_ok]
  step*
  all_goals rename_i heq
  all_goals have hi1 : i1.val = 95232 := (by rw [i1_post, i_post]; decide)
  · have hg : γ = 95232 := by
      have : G2.val = i1.val := by rw [heq]
      omega
    subst hg
    step with useHint88_spec havx a h ha b hh as ⟨out, hout⟩
    exact holds_of_useHint out 95232 6 _ b useHint88_nat hout
  · have hg : γ = 261888 := by
      have : G2.val ≠ i1.val := fun e => heq (IScalar.eq_of_val_eq e)
      omega
    subst hg
    step with useHint32_spec havx a h ha b hh as ⟨out, hout⟩
    exact holds_of_useHint out 261888 4 _ b useHint32_nat hout

end MlDsaW1

end rind.x86_64
