module
public import Rind.X86_64.MlDsaKeygen
public import Rind.X86_64.MlDsaMask
public import Rind.X86_64.MlDsaPackZ
@[expose] public section

/-!
# ML-DSA signing on x86_64

`attempt`, one turn of signing's rejection-sampling loop, step by step
against FIPS 204's Algorithm 7 (VG's `signIteration`), and `sign_internal`'s
loop over the turns against `signLoop`.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaSign

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaW1 MlDsaVerify MlDsaMask MlDsaPackZ MlDsaKeyPack MlDsaComputeT MlDsaKeygen
open Fin.CommRing rind.spec.s2n.mldsa MlDsaBall MlDsaVerifyFips

/-! ## `ŷ = NTT(y)` -/

/-- The first loop copies each of `y`'s `L` polynomials after them and moves
the copy into the NTT domain. -/
theorem ntt_y_spec (havx : MlDsaRoutines.HasAvx2) (L : Usize) (scratch : Slice Coeffs) (hl : 2 * L.val ≤ scratch.length)
    (hb : ∀ m < L.val, ∀ j < 256, |((scratch.val[m]!).val[j]!).val| ≤ 8380416) :
    mid.mldsa.attempt_loop0 { start := 0#usize, «end» := L } scratch L ⦃ r => r.length = scratch.length ∧
      (∀ m < L.val, r.val[m]! = scratch.val[m]!) ∧
      ∀ m < L.val, nttPoly (r.val[L.val + m]!) = ntt (toPoly (scratch.val[m]!)) ∧
        ∀ j < 256, |((r.val[L.val + m]!).val[j]!).val| ≤ 75423752 ⦄ := by
  unfold mid.mldsa.attempt_loop0
  apply range_loop' (σ := Slice Coeffs) L.val
    (fun t (g : Slice Coeffs) => g.length = scratch.length ∧ (∀ m < L.val, g.val[m]! = scratch.val[m]!) ∧
      ∀ m < t, nttPoly (g.val[L.val + m]!) = ntt (toPoly (scratch.val[m]!)) ∧
        ∀ j < 256, |((g.val[L.val + m]!).val[j]!).val| ≤ 75423752) _ _ _
    { start := 0#usize, «end» := L } scratch rfl (by simp) ⟨rfl, fun _ _ => rfl, fun m hm => by simp at hm⟩
  rintro it g he' hs' ⟨hgl, hlo, hinv⟩
  unfold mid.mldsa.attempt_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    step*
    have hgl' : g.val.length = scratch.length := hgl
    have hs0 : it.start.val < L.val := by omega
    have hmp1 : mp1 = scratch.val[it.start.val]! := by
      rw [mp1_post, ← getElem!_pos _ _ (by rw [scratch1_post, Slice.set_val_eq, List.length_set]; omega),
        scratch1_post, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega), ite_eq_left rfl, mp_post,
        ← getElem!_pos g.val _ (by omega), hlo _ hs0]
    step with mldsa_ntt_spec havx mp1 (by rw [hmp1]; exact hb _ hs0) as ⟨a, ha, hab⟩
    have hset : ∀ m, (index_mut_back a).val[m]! = if i1.val = m then a else g.val[m]! := by
      intro m
      rw [index_mut_back_post, Slice.set_val_eq, list_set_getElem! _ _ _ (by
        rw [scratch1_post, Slice.set_val_eq, List.length_set]; omega), scratch1_post, Slice.set_val_eq]
      by_cases hm : i1.val = m
      · rw [ite_eq_left hm, ite_eq_left hm]
      · rw [ite_eq_right hm, ite_eq_right hm, list_set_getElem! _ _ _ (by omega), ite_eq_right hm]
    refine ⟨by rw [he1]; exact he', hst, by omega, by rw [index_mut_back_post, scratch1_post]; simp [hgl],
      fun m hm => ?_, fun m hm => ?_⟩
    · rw [hset m, ite_eq_right (by omega)]
      exact hlo m hm
    · rw [hset]
      by_cases hme : m = it.start.val
      · subst hme
        rw [ite_eq_left (by omega)]
        exact ⟨by rw [ha, hmp1], hab⟩
      · rw [ite_eq_right (by omega)]
        exact hinv m (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = L.val := by omega
    rw [this] at hinv
    exact ⟨hgl, hlo, hinv⟩

/-! ## `w = NTT⁻¹(Â ŷ)`, decomposed and packed -/

/-- Row `i` of `w = NTT⁻¹(Â ∘ ŷ)`, from row `i` of `Â` and `ŷ`. -/
def wRow (Arow yHat : List Poly) : Poly := nttInv ((List.zipWith multiplyNTT Arow yHat).foldl add zero)

/-- A row of `w₁ = HighBits(w)`. -/
def w1Vec (γ : ℕ) (w : Poly) : Vector ℕ 256 := w.map fun c => (highBits γ c).toNat

/-- One row of `w`, after `caddq`, as the routines' Montgomery factors cancel. -/
theorem w_row_eq (s s1 : Slice Coeffs) (a2 a5 a6 : Coeffs) (Arow yHat : List Poly)
    (hl : Arow.length = s.length) (hyl : yHat.length = s.length)
    (hA : ∀ m < s.length, ∀ j < 256, (nttPoly (s.val[m]!))[j]! = (Arow[m]!)[j]!)
    (hY : ∀ m < s.length, ∀ j < 256, (nttPoly (s1.val[m]!))[j]! = (yHat[m]!)[j]!)
    (h2 : ∀ j < 256, (a2.val[j]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range s.length,
      ((s.val[k]!).val[j]!).val * ((s1.val[k]!).val[j]!).val [ZMOD 8380417])
    (h5 : ∀ j < 256, (toPoly a5)[j]! = (2 : Zq) ^ 32 * (nttInv (nttPoly a2))[j]!)
    (h6 : ∀ j < 256, (a6.val[j]!).val = (a5.val[j]!).val % 8380417) :
    ∀ j < 256, (toPoly a6)[j]! = (wRow Arow yHat)[j]! := by
  intro j hj
  have e6 : (toPoly a6)[j]! = (toPoly a5)[j]! := by
    rw [toPoly_get _ _ hj, toPoly_get _ _ hj, h6 j hj]
    exact ofInt_of_modEq (Int.mod_modEq _ _)
  rw [e6, h5 j hj, wRow]
  apply nttInv_scale _ _ _ j hj
  intro i hi
  simp only [Nat.cast_ofNat]
  rw [accRow_get _ _ (by rw [hl, hyl]) i hi, acc_zq _ _ _ i hi (h2 _ (layout_lt i hi)), hl]
  exact Finset.sum_congr rfl fun k hk => by
    rw [hA k (Finset.mem_range.1 hk) i hi, hY k (Finset.mem_range.1 hk) i hi]

/-- An `i32` whose bits read below `2 ^ 31` is that number. -/
theorem i32_val_of_toNat (x : I32) (h : x.bv.toNat < 2 ^ 31) : x.val = (x.bv.toNat : ℤ) := by
  have e : x.val = x.bv.toInt := rfl
  rw [e, BitVec.toInt_eq_toNat_cond]
  split_ifs with hc
  · rfl
  · omega

/-- `Decompose`'s high part is below `(q - 1)/(2γ₂)`. -/
theorem high_bound (g : ℕ) (hg : g = 95232 ∨ g = 261888) (w : Zq) :
    0 ≤ (decompose g w).1 ∧ (decompose g w).1 < ((q - 1) / (2 * g) : ℕ) := by
  obtain ⟨hr, -⟩ := decompose_char g hg w
  unfold DecompRange at hr
  have : 0 < ((q - 1) / (2 * g) : ℕ) := by rcases hg with rfl | rfl <;> decide
  omega

/-- `decompose` splits each canonical coefficient into Algorithm 36's parts,
with ML-DSA-44's `γ₂` or the others'. -/
theorem decompose_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (G2 : I32)
    (hG : P.GAMMA2 = ok G2) (γ : ℕ) (hγ : (γ : ℤ) = G2.val) (hγv : γ = 95232 ∨ γ = 261888)
    (a1 a0 : Coeffs) (ha : Canonical a0) :
    mid.mldsa.decompose P a1 a0 ⦃ out => ∀ j (hj : j < 256),
      (out.1.val[j]!).val = (decompose γ (coeff a0 ha ⟨j, by omega⟩)).1 ∧
      (out.2.val[j]!).val = (decompose γ (coeff a0 ha ⟨j, by omega⟩)).2 ⦄ := by
  have fin : ∀ (out : Coeffs × Coeffs), (∀ i, (((parts out i).1 : ℤ), (parts out i).2) =
      decompose γ (coeff a0 ha i)) → ∀ j (hj : j < 256),
      (out.1.val[j]!).val = (decompose γ (coeff a0 ha ⟨j, by omega⟩)).1 ∧
      (out.2.val[j]!).val = (decompose γ (coeff a0 ha ⟨j, by omega⟩)).2 := by
    intro out hout j hj
    have e := hout ⟨j, hj⟩
    rw [Prod.ext_iff] at e
    simp only [parts, unsigned] at e
    obtain ⟨e1, e2⟩ := e
    have hb := high_bound γ hγv (coeff a0 ha ⟨j, hj⟩)
    have hlt : ((q - 1) / (2 * γ) : ℕ) ≤ 44 := by rcases hγv with rfl | rfl <;> decide
    refine ⟨?_, e2⟩
    rw [i32_val_of_toNat _ (by omega), e1]
  unfold mid.mldsa.decompose
  simp only [mid.mldsa.Q, hG, bind_ok]
  step*
  all_goals rename_i heq
  all_goals have hi1 : i1.val = 95232 := (by rw [i1_post, i_post]; decide)
  · have hg : γ = 95232 := by
      have : G2.val = i1.val := by rw [heq]
      omega
    subst hg
    step with decompose88_spec havx a1 a0 ha as ⟨o, hout⟩
    exact fin o hout _ _
  · have hg : γ = 261888 := by
      have : G2.val ≠ i1.val := fun e => heq (IScalar.eq_of_val_eq e)
      omega
    subst hg
    step with decompose32_spec havx a1 a0 ha as ⟨o, hout⟩
    exact fin o hout _ _

theorem set_get_self {α : Type} (v : Slice α) (i : Usize) (x : α) (h : i.val < (v.set i x).val.length) :
    (v.set i x).val[i.val]'h = x := by
  simp [Slice.set_val_eq]

theorem slice_set_get {α : Type} [Inhabited α] (v : Slice α) (i : Usize) (x : α) (j : ℕ)
    (hi : i.val < v.length) : (v.set i x).val[j]! = if i.val = j then x else v.val[j]! := by
  rw [Slice.set_val_eq]
  exact list_set_getElem! _ _ _ hi

set_option maxHeartbeats 2000000 in
/-- `attempt`'s second loop writes row `i` of `w`'s low parts to `w0`, its
high parts to `w1`, and `w1Encode` of the high parts, packed, to
`w1_packed`. -/
theorem w_rows_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L W1P : Usize) (G2 : I32) (γ B : ℕ)
    (hW1P : P.W1_PACKED = ok W1P) (hG : P.GAMMA2 = ok G2) (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ B = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ B = 15))
    (hL : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hK : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (a : Slice Coeffs) (ha : K.val * L.val ≤ a.length)
    (Ahat : List (List Poly)) (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val)
    (hA : ∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((a.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ))
    (y : Slice Coeffs) (hyl : y.length = 2 * L.val) (yHat : List Poly) (hyhl : yHat.length = L.val)
    (hy : ∀ m < L.val, nttPoly (y.val[L.val + m]!) = yHat[m]! ∧
      ∀ j < 256, |((y.val[L.val + m]!).val[j]!).val| ≤ 75423752)
    (w0 w1 : Slice Coeffs) (hw0 : w0.length = K.val) (hw1 : w1.length = K.val)
    (w1_packed : Std.Array U8 1024#usize) :
    mid.mldsa.attempt_loop1 P { start := 0#usize, «end» := K } a L y w0 w1 w1_packed ⦃ r =>
      r.1.length = K.val ∧ r.2.1.length = K.val ∧
      (∀ i < K.val, ∀ j < 256,
        ((r.1.val[i]!).val[j]!).val = (decompose γ ((wRow (Ahat[i]!) yHat)[j]!)).2 ∧
        ((r.2.1.val[i]!).val[j]!).val = (decompose γ ((wRow (Ahat[i]!) yHat)[j]!)).1) ∧
      bv (r.2.2.val.take (K.val * W1P.val)) = (List.range K.val).flatMap fun i =>
        simpleBitPack (w1Vec γ (wRow (Ahat[i]!) yHat)) B ⦄ := by
  have hγ' : γ = 95232 ∨ γ = 261888 := hγv.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  unfold mid.mldsa.attempt_loop1
  apply range_loop' (σ := Slice Coeffs × Slice Coeffs × Std.Array U8 1024#usize) K.val
    (fun t (g : Slice Coeffs × Slice Coeffs × Std.Array U8 1024#usize) =>
      g.1.length = K.val ∧ g.2.1.length = K.val ∧
      (∀ i < t, ∀ j < 256,
        ((g.1.val[i]!).val[j]!).val = (decompose γ ((wRow (Ahat[i]!) yHat)[j]!)).2 ∧
        ((g.2.1.val[i]!).val[j]!).val = (decompose γ ((wRow (Ahat[i]!) yHat)[j]!)).1) ∧
      bv (g.2.2.val.take (t * W1P.val)) = (List.range t).flatMap fun i =>
        simpleBitPack (w1Vec γ (wRow (Ahat[i]!) yHat)) B)
    _ _ _ { start := 0#usize, «end» := K } (w0, w1, w1_packed) rfl (by simp)
    ⟨hw0, hw1, fun i hi => by simp at hi, by simp [bv]⟩
  rintro it ⟨g0, g1, wp⟩ he' hs' ⟨hg0l, hg1l, hinv, hpk⟩
  simp only at hg0l hg1l hinv hpk
  unfold mid.mldsa.attempt_loop1.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < K.val := by omega
    have hKL : K.val * L.val ≤ 56 := by rcases hL with h | h | h <;> rw [h] <;> omega
    have hrow : (it.start.val + 1) * L.val ≤ K.val * L.val := Nat.mul_le_mul_right _ (by omega)
    have hm1 : it.start.val * L.val ≤ (it.start.val + 1) * L.val := Nat.mul_le_mul_right _ (by omega)
    have hm1' : it.start.val * L.val ≤ 56 := le_trans hm1 (le_trans hrow hKL)
    have hg0i : it.start.val < g0.length := by omega
    have hg1i : it.start.val < g1.length := by omega
    have hg0v : g0.val.length = K.val := hg0l
    have hg1v : g1.val.length = K.val := hg1l
    step as ⟨mp, back, hmp, hback⟩
    subst hback
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi3b : i2.val * L.val ≤ 56 := by rw [hi2]; exact le_trans hrow hKL
    step as ⟨i3, hi3⟩
    have h13 : i1.val ≤ i3.val := by rw [hi1, hi3, hi2]; exact hm1
    have h3a : i3.val ≤ a.length := by rw [hi3, hi2]; exact le_trans hrow ha
    step as ⟨s, hs, hsl⟩
    step as ⟨s1, hs1, hs1l⟩
    have hsL : s.length = L.val := by rw [hsl, hi3, hi1, hi2, Nat.add_mul, one_mul]; omega
    have hs1L : s1.length = L.val := by rw [hs1l, hyl]; omega
    have hsA : ∀ m < L.val, s.val[m]! = a.val[it.start.val * L.val + m]! := by
      intro m hm
      rw [hs, List.getElem!_slice _ _ _ _ ⟨h3a, by rw [hi1, hi3, hi2, Nat.add_mul, one_mul]; omega⟩, hi1]
    have hs1Y : ∀ m < L.val, s1.val[m]! = y.val[L.val + m]! := by
      intro m hm
      rw [hs1, MlDsaKeygen.drop_get]
    have hq : q = 8380417 := rfl
    step with pointwiseAcc_spec havx mp s s1 (by rw [hsL, hs1L]) (by rw [hsL]; exact hL)
      (fun m hm j hj => by
        rw [hsL] at hm
        obtain ⟨p, hp, rfl⟩ := layout_surj j hj
        rw [hsA m hm, hA it.start.val hi m hm p hp]
        have := (((Ahat[it.start.val]!)[m]!)[p]!).isLt
        exact abs_le.mpr ⟨by omega, by omega⟩)
      (fun m hm j hj => by
        rw [hs1L] at hm
        rw [hs1Y m hm]
        exact (hy m hm).2 j hj)
      as ⟨a2, ha2⟩
    step as ⟨mp1, back1, hmp1, hback1⟩
    subst hback1
    rw [set_get_self] at hmp1
    subst mp1
    step with mldsa_intt_spec havx a2 (fun j hj => (ha2 j hj).2) as ⟨a5, ha5, ha5b⟩
    step as ⟨mp2, back2, hmp2, hback2⟩
    subst hback2
    rw [set_get_self] at hmp2
    subst mp2
    step with mldsa_caddq_spec havx a5 (fun j hj => lt_of_le_of_lt (ha5b j hj) (by norm_num)) as ⟨a6, ha6⟩
    step as ⟨mp3, back3, hmp3, hback3⟩
    subst hback3
    step as ⟨mp4, back4, hmp4, hback4⟩
    subst hback4
    rw [set_get_self] at hmp4
    subst mp4
    have h6n : ∀ j < 256, 0 ≤ (a6.val[j]!).val ∧ (a6.val[j]!).val < 8380417 := fun j hj => by
      rw [ha6 j hj]
      omega
    have hcan : Canonical a6 := fun j => by
      have h0 := h6n j.val j.isLt
      have e := i32_nonneg _ h0.1
      unfold unsigned
      omega
    have hrowEq := w_row_eq s s1 a2 a5 a6 (Ahat[it.start.val]!) yHat
      (by rw [hAl _ hi, hsL]) (by rw [hyhl, hsL])
      (fun m hm j hj => by
        rw [hsL] at hm
        rw [nttPoly_get _ _ hj, hsA m hm, hA it.start.val hi m hm j hj, ofInt_eq_cast, zq_cast])
      (fun m hm j hj => by
        rw [hsL] at hm
        rw [hs1Y m hm, (hy m hm).1])
      (fun j hj => (ha2 j hj).1) ha5 ha6
    have hco : ∀ j (hj : j < 256), coeff a6 hcan ⟨j, hj⟩ = (wRow (Ahat[it.start.val]!) yHat)[j]! := fun j hj => by
      rw [coeff_of_nonneg a6 hcan ⟨j, hj⟩ (h6n j hj).1, hrowEq j hj]
    step with decompose_spec havx P G2 hG γ hγ hγ' mp3 a6 hcan as ⟨hi', lo', hdec⟩
    simp only [hW1P, bind_ok]
    have hW1 : W1P.val ≤ 192 := by omega
    have hi5b : it.start.val * W1P.val ≤ 1024 := le_trans (Nat.mul_le_mul_right _ (by omega)) hKW
    step as ⟨i5, hi5⟩
    have hi6b : i2.val * W1P.val ≤ 1024 := by rw [hi2]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hKW
    step as ⟨i6, hi6⟩
    have h56 : i5.val ≤ i6.val := by rw [hi5, hi6, hi2]; exact Nat.mul_le_mul_right _ (by omega)
    have h6w : i6.val ≤ wp.length := by have : wp.length = 1024 := by simp
                                        omega
    step as ⟨s2, back, hs2, hs2l, hback⟩
    have hs2l' : s2.length = W1P.val := by rw [hs2l, hi6, hi5, hi2, Nat.add_mul, one_mul]; omega
    step as ⟨mp7, hmp7⟩
    rw [set_get_self] at hmp7
    subst mp7
    have hhold : ∀ W, ((q - 1) / (2 * γ) : ℕ) ≤ 2 ^ W →
        Holds hi' (w1Vec γ (wRow (Ahat[it.start.val]!) yHat)) W := by
      intro W hW j hj
      have hd := (hdec j hj).1
      rw [hco j hj] at hd
      have hb := high_bound γ hγ' ((wRow (Ahat[it.start.val]!) yHat)[j]!)
      have hv : (w1Vec γ (wRow (Ahat[it.start.val]!) yHat))[j]! =
          (decompose γ ((wRow (Ahat[it.start.val]!) yHat)[j]!)).1.toNat := by
        rw [w1Vec, map_get _ _ _ hj]
        rfl
      rw [hv]
      refine ⟨?_, by omega⟩
      rw [i32_bv_of_nonneg _ (by omega), hd]
    step with pack_w1_spec P W1P hW1P s2 hs2l' hi' (w1Vec γ (wRow (Ahat[it.start.val]!) yHat)) B (by
        rcases hγv with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
        · exact Or.inl ⟨h1, h2, hhold 6 (by decide)⟩
        · exact Or.inr ⟨h1, h2, hhold 4 (by decide)⟩) as ⟨s3, hs3⟩
    have hs3l : s3.val.length = W1P.val := by
      have := congrArg List.length hs3
      rw [List.length_map, simpleBitPack_length] at this
      rw [this]
      rcases hγv with ⟨_, h1, rfl⟩ | ⟨_, h1, rfl⟩ <;> rw [h1] <;> decide
    refine ⟨by rw [he1]; exact he', hst, hi, by simp [Slice.length, hg0v], by simp [Slice.length, hg1v],
      fun i' hi' j hj => ?_, ?_⟩
    · rw [hst] at hi'
      rw [slice_set_get _ _ _ _ (by simp [Slice.length, hg0v]; omega), slice_set_get _ _ _ _ hg1i]
      by_cases hie : it.start.val = i'
      · subst hie
        rw [ite_eq_left rfl, ite_eq_left rfl, hdec j hj |>.1, hdec j hj |>.2, hco j hj]
        exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hie, ite_eq_right hie, slice_set_get _ _ _ _ (by simp [Slice.length, hg0v]; omega),
          ite_eq_right hie, slice_set_get _ _ _ _ (by simp [Slice.length, hg0v]; omega), ite_eq_right hie,
          slice_set_get _ _ _ _ hg0i, ite_eq_right hie]
        exact hinv i' (by omega) j hj
    · have hwl : wp.val.length = 1024 := by simp
      rw [hback, hst, Nat.add_mul, one_mul, hi5.symm.trans rfl, ← hs3l,
        take_setSlice! _ _ _ (by rw [hs3l, hwl]; omega)]
      have e : bv (wp.val.take i5.val ++ s3.val) = bv (wp.val.take i5.val) ++ bv s3.val := List.map_append ..
      rw [e, hi5, hpk, List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact congrArg _ hs3
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = K.val := by omega
    rw [this] at hinv hpk
    exact ⟨hg0l, hg1l, hinv, hpk⟩

/-! ## `c`, and `z = y + c s₁` -/

/-- `rejected` declassifies whether a check failed. -/
theorem rejected_spec (c : U64) : mid.mldsa.rejected c ⦃ b => (b = true ↔ c.val ≠ 0) ⦄ := by
  unfold mid.mldsa.rejected low.ct.into_public
  simp only [bind_ok, WP.spec_ok, bne_iff_ne, ne_eq]
  constructor
  · intro h e
    exact h (UScalar.eq_of_val_eq (by rw [e]; rfl))
  · intro h e
    exact h (by rw [e]; rfl)

/-- `NTT⁻¹(ĉ ∘ ŝ)`, as `pointwise` then `intt` compute it. -/
theorem cs_row (a b a1 a2 : Coeffs) (cHat sHat : Poly) (ha : nttPoly a = cHat) (hb : nttPoly b = sHat)
    (h1 : ∀ i < 256, (nttPoly a1)[i]! * (2 : Zq) ^ 32 = (nttPoly a)[i]! * (nttPoly b)[i]!)
    (h2 : ∀ j < 256, (toPoly a2)[j]! = (2 : Zq) ^ 32 * (nttInv (nttPoly a1))[j]!) :
    ∀ j < 256, (toPoly a2)[j]! = (nttInv (multiplyNTT cHat sHat))[j]! := by
  intro j hj
  rw [h2 j hj]
  apply nttInv_scale _ _ _ j hj
  intro i hi
  simp only [Nat.cast_ofNat]
  rw [h1 i hi, ha, hb, multiplyNTT, zipWith_get _ _ _ i hi]

/-- Row `m` of `z = y + NTT⁻¹(ĉ ∘ ŝ₁)`. -/
def zRow (cHat sHat : Poly) (yi : IPoly) : Poly := add (toRq yi) (nttInv (multiplyNTT cHat sHat))

theorem z_coeff (a2 a3 : Coeffs) (yi : IPoly) (cHat sHat : Poly) (j : ℕ) (hj : j < 256)
    (h2 : (toPoly a2)[j]! = (nttInv (multiplyNTT cHat sHat))[j]!)
    (h3 : (a3.val[j]!).val ≡ (a2.val[j]!).val + yi[j]! [ZMOD 8380417]) :
    ofInt (a3.val[j]!).val = (zRow cHat sHat yi)[j]! := by
  rw [ofInt_of_modEq h3, zRow, add, zipWith_get _ _ _ j hj, toRq_get _ _ hj, ← h2, toPoly_get _ _ hj,
    ofInt_eq_cast, ofInt_eq_cast, ofInt_eq_cast]
  push_cast
  ring

/-- The bytes `BitPack` writes for row `m` of `z`, centered. -/
def zBytes (cHat : Poly) (s1Hat : List Poly) (yv : List IPoly) (bits m : ℕ) : List Byte :=
  bitPack ((zRow cHat (s1Hat[m]!) (yv[m]!)).map fun c => modPm c.val q) (2 ^ bits - 1) (2 ^ bits)

set_option maxHeartbeats 2000000 in
/-- `attempt`'s third loop computes each row of `z = y + c s₁`, stops as soon
as a coefficient's `‖·‖∞` reaches `γ₁ - β`, and otherwise packs the row after
`c̃`. -/
theorem z_rows_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (CT KL L ZP : Usize) (G B : I32) (bits : U32)
    (hZ : P.Z_PACKED = ok ZP) (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B) (hbits : P.GAMMA1_BITS = ok bits)
    (hbv : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1))
    (hGv : G.val = 2 ^ bits.val) (hBv : 0 ≤ B.val ∧ B.val ≤ 1000)
    (expanded : Slice Coeffs) (hel : KL.val + L.val ≤ expanded.length) (hKL : KL.val + L.val ≤ 100)
    (s1Hat : List Poly)
    (hs1 : ∀ m < L.val, nttPoly (expanded.val[KL.val + m]!) = s1Hat[m]! ∧
      ∀ j < 256, |((expanded.val[KL.val + m]!).val[j]!).val| ≤ 75423752)
    (y : Slice Coeffs) (hyl : L.val ≤ y.length) (yv : List IPoly)
    (hy : ∀ m < L.val, ∀ j < 256, ((y.val[m]!).val[j]!).val = (yv[m]!)[j]! ∧ |(yv[m]!)[j]!| ≤ 2 ^ 19)
    (a : Coeffs) (cHat : Poly) (ha : nttPoly a = cHat) (hab : ∀ j < 256, |(a.val[j]!).val| ≤ 75423752)
    (sig : Slice U8) (hsl : CT.val + ZP.val * L.val ≤ sig.length) (tmp : Coeffs) :
    mid.mldsa.attempt_loop2 P CT { start := 0#usize, «end» := L } expanded sig KL y a tmp ⦃ r =>
      r.1.length = sig.length ∧
      (r.2.2 = true ↔ ∀ m < L.val, ∀ j < 256,
        (normZq ((zRow cHat (s1Hat[m]!) (yv[m]!))[j]!) : ℤ) < G.val - B.val) ∧
      (r.2.2 = true → bv r.1.val = bv (sig.val.take CT.val) ++
        (List.range L.val).flatMap (zBytes cHat s1Hat yv bits.val) ++
        bv (sig.val.drop (CT.val + ZP.val * L.val))) ⦄ := by
  have hsl' : sig.val.length = sig.length := rfl
  have hGB : 0 < G.val - B.val ∧ G.val - B.val ≤ 2 ^ 19 := by
    rcases hbv with h | h <;> rw [h] at hGv <;> omega
  have hZl : ∀ m, (zBytes cHat s1Hat yv bits.val m).length = ZP.val := fun m => by
    rw [zBytes, rind.spec.mldsa.bitPack_length, hZP]
    rcases hbv with h | h <;> rw [h] <;> decide
  unfold mid.mldsa.attempt_loop2
  apply range_loop' (σ := Slice U8 × Coeffs) L.val
    (fun t (g : Slice U8 × Coeffs) => g.1.length = sig.length ∧
      (∀ m < t, ∀ j < 256, (normZq ((zRow cHat (s1Hat[m]!) (yv[m]!))[j]!) : ℤ) < G.val - B.val) ∧
      bv g.1.val = bv (sig.val.take CT.val) ++ (List.range t).flatMap (zBytes cHat s1Hat yv bits.val) ++
        bv (sig.val.drop (CT.val + ZP.val * t)))
    _ _ _ { start := 0#usize, «end» := L } (sig, tmp) rfl (by simp)
    ⟨rfl, fun m hm => by simp at hm, by simp [bv]⟩
  rintro it ⟨g, tg⟩ he' hs' ⟨hgl, hok, hgb⟩
  simp only at hgl hok hgb
  unfold mid.mldsa.attempt_loop2.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hm : it.start.val < L.val := by omega
    have hel' : expanded.val.length = expanded.length := rfl
    have hyl' : y.val.length = y.length := rfl
    step as ⟨i2, hi2⟩
    step as ⟨mp, hmp⟩
    have hmpv : mp = expanded.val[KL.val + it.start.val]! := by
      rw [hmp, ← getElem!_pos expanded.val _ (by omega), hi2]
    step with mldsa_pointwise_spec havx tg a mp hab (by rw [hmpv]; exact (hs1 _ hm).2) as ⟨a1, ha1, ha1b⟩
    step with mldsa_intt_spec havx a1 ha1b as ⟨a2, ha2, ha2b⟩
    have hcs := cs_row a mp a1 a2 cHat (s1Hat[it.start.val]!) ha (by rw [hmpv]; exact (hs1 _ hm).1) ha1 ha2
    step as ⟨mp1, hmp1⟩
    have hmp1v : mp1 = y.val[it.start.val]! := by
      rw [hmp1, ← getElem!_pos y.val _ (by omega)]
    have hyv : ∀ j < 256, (mp1.val[j]!).val = (yv[it.start.val]!)[j]! ∧ |(yv[it.start.val]!)[j]!| ≤ 2 ^ 19 :=
      fun j hj => by rw [hmp1v]; exact hy _ hm j hj
    step with add_spec a2 mp1 ha2b (fun j hj => by
      rw [(hyv j hj).1]; exact le_trans (hyv j hj).2 (by norm_num)) as ⟨t1, ht1⟩
    step with mldsa_reduce_spec havx t1 (fun j hj => by
      rw [ht1 j hj, (hyv j hj).1, show (2 : ℤ) ^ 24 = 16777216 by norm_num]
      have h1 := abs_le.mp (ha2b j hj)
      have h2 := abs_le.mp (hyv j hj).2
      exact abs_le.mpr ⟨by omega, by omega⟩) as ⟨a3, ha3⟩
    have hz : ∀ j < 256, ofInt (a3.val[j]!).val = (zRow cHat (s1Hat[it.start.val]!) (yv[it.start.val]!))[j]! :=
      fun j hj => z_coeff a2 a3 _ _ _ j hj (hcs j hj) (by rw [← (hyv j hj).1, ← ht1 j hj]; exact (ha3 j hj).1)
    have hcen : ∀ j < 256, ((G.val - B.val ≤ |(a3.val[j]!).val| ↔
        G.val - B.val ≤ (normZq ((zRow cHat (s1Hat[it.start.val]!) (yv[it.start.val]!))[j]!) : ℤ)) ∧
        (|(a3.val[j]!).val| < G.val - B.val →
          modPm ((zRow cHat (s1Hat[it.start.val]!) (yv[it.start.val]!))[j]!).val q = (a3.val[j]!).val)) :=
      fun j hj => by rw [← hz j hj]; exact centered _ _ (ha3 j hj).2 (by omega)
    simp only [hG, hB, bind_ok]
    step as ⟨i5, hi5⟩
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by simp [U64.max, U64.numBits]
    step with IScalar.hcast_inBounds_spec UScalarTy.U64 i5 (by
      rw [hi5, hmax]; constructor <;> omega) as ⟨i6, hi6⟩
    have hi6v : ((i6.val : ℕ) : ℤ) = G.val - B.val := by rw [hi6, hi5]
    have hi6lt : i6.val < 2 ^ 31 := by
      have : (i6.val : ℤ) < 2 ^ 31 := by rw [hi6v]; omega
      exact_mod_cast this
    step with chknorm_spec havx a3 i6 hi6lt (fun j hj => lt_of_le_of_lt (ha3 j hj).2 (by norm_num)) as ⟨i7, hi7⟩
    step with rejected_spec i7 as ⟨b, hb⟩
    split_ifs with hbt
    · simp only [WP.spec_ok]
      refine ⟨hgl, ?_, fun h => by cases h⟩
      simp only [Bool.false_eq_true, false_iff, not_forall, not_lt]
      have hne : i7.val ≠ 0 := hb.mp hbt
      rw [hi7] at hne
      split_ifs at hne with hex
      · obtain ⟨j, hj, hle⟩ := hex
        rw [hi6v] at hle
        exact ⟨it.start.val, hm, j, hj, ((hcen j hj).1.mp hle)⟩
      · exact absurd rfl hne
    · have hall : ∀ j < 256, |(a3.val[j]!).val| < G.val - B.val := by
        have h0 : i7.val = 0 := by
          by_contra hne
          exact hbt (hb.mpr hne)
        rw [hi7] at h0
        split_ifs at h0 with hex
        intro j hj
        by_contra hlt'
        exact hex ⟨j, hj, by rw [hi6v]; omega⟩
      simp only [hZ, bind_ok]
      have hrow1 : CT.val + ZP.val * (it.start.val + 1) ≤ sig.length :=
        le_trans (by have := Nat.mul_le_mul_left ZP.val (show it.start.val + 1 ≤ L.val by omega); omega) hsl
      have hsmax : sig.length ≤ Usize.max := sig.property
      have hm9 : it.start.val * ZP.val + ZP.val ≤ ZP.val * (it.start.val + 1) := by ring_nf; omega
      step as ⟨i9, hi9⟩
      step as ⟨at', hat⟩
      step as ⟨i10, hi10⟩
      have hatv : at'.val = CT.val + ZP.val * it.start.val := by rw [hat, hi9]; ring
      step as ⟨s, back, hs, hsl2, hback⟩
      have hsl2' : s.length = 32 * (bits.val + 1) := by rw [hsl2, hi10, hatv]; omega
      step with pack_z_spec P bits hbits hbv s hsl2' a3
        ((zRow cHat (s1Hat[it.start.val]!) (yv[it.start.val]!)).map fun c => modPm c.val q) (fun j hj => by
          have hlt' := hall j hj
          rw [map_get _ _ _ hj, (hcen j hj).2 hlt']
          rw [abs_lt] at hlt'
          omega) as ⟨s1, hs1v, hs1l⟩
      refine ⟨by rw [he1]; exact he', hst, hm, ?_, fun m hm' j hj => ?_, ?_⟩
      · rw [show (back s1).length = (back s1).val.length from rfl, hback, Slice.setSlice!_val,
          List.length_setSlice!]
        exact hgl
      · rw [hst] at hm'
        by_cases hme : m = it.start.val
        · subst hme
          have := hall j hj
          by_contra hge
          exact absurd ((hcen j hj).1.mpr (by omega)) (by omega)
        · exact hok m (by omega) j hj
      · simp only [bv] at hgb ⊢
        rw [hback, Slice.setSlice!_val, hatv, hst]
        exact chunk_step_off (·.bv) g.val sig.val s1.val _ CT.val ZP.val it.start.val hgb (fun j _ => hZl j)
          (by show bv s1.val = _; rw [hs1v]; rfl)
          (by rw [show s1.val.length = s1.length from rfl, hs1l, hsl2']; omega) (by rw [hsl']; exact hrow1)
          (by rw [show g.val.length = g.length from rfl, hgl])
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = L.val := by omega
    rw [this] at hok hgb
    exact ⟨hgl, iff_of_true trivial hok, fun _ => hgb⟩

/-! ## `r₀ = LowBits(w - c s₂)`, `c t₀`, and the hints' inputs -/

/-- `NTT⁻¹(ĉ ∘ ŝ)`: `c s` in `R_q`. -/
def csRow (cHat sHat : Poly) : Poly := nttInv (multiplyNTT cHat sHat)

theorem modEq_of_ofInt (x y : ℤ) (h : ofInt x = ofInt y) : x ≡ y [ZMOD 8380417] := by
  have e := congrArg (fun z : Zq => (z.val : ℤ)) h
  simp only [val_ofInt] at e
  exact e

theorem eq_of_modEq_small (x y : ℤ) (h : x ≡ y [ZMOD 8380417]) (hb : |x - y| < 8380417) : x = y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  rw [abs_lt] at hb
  omega

/-- `w - c s₂ + c t₀`, from residues of integers, is the residue of their
sum. -/
theorem val_sub_add (w : Zq) (e f : ℤ) : ((w - ofInt e + ofInt f).val : ℤ) = ((w.val : ℤ) - e + f) % 8380417 := by
  rw [← val_ofInt]
  congr 2
  rw [ofInt_eq_cast, ofInt_eq_cast, ofInt_eq_cast]
  push_cast
  rfl

/-- The hint `MakeHint(-c t₀, w - c s₂ + c t₀)`, as `pack_hints` tests it:
from `w`'s high part and the corrected low part `r₀ + c t₀`. -/
theorem hint_eq (γ β : ℕ) (hγv : γ = 95232 ∨ γ = 261888) (w : Zq) (e f : ℤ)
    (he : |(decompose γ w).2 - e| < (γ : ℤ) - β) (hf : |f| < γ) :
    makeHint γ (-ofInt f) (w - ofInt e + ofInt f) =
      decide ((decompose γ w).2 - e + f > (γ : ℤ) ∨ (decompose γ w).2 - e + f < -(γ : ℤ) ∨
        ((decompose γ w).2 - e + f = -(γ : ℤ) ∧ (decompose γ w).1 ≠ 0)) := by
  obtain ⟨-, k, hk⟩ := decompose_char γ hγv w
  have hb := high_bound γ hγv w
  apply makeHint_eq γ hγv.symm _ _ hb
  · rw [abs_lt] at he hf
    constructor <;> omega
  · rw [val_sub_add, hk, show ((q : ℕ) : ℤ) = 8380417 from rfl]
    generalize (decompose γ w).1 = hi
    generalize (decompose γ w).2 = lo
    rcases hγv with rfl | rfl <;> push_cast <;> omega
  · rw [add_neg_cancel_right, highBits, decompose_sub γ hγv w e (by
      rw [abs_lt] at he ⊢; constructor <;> omega)]

set_option maxHeartbeats 4000000 in
/-- `attempt`'s last loop computes each row of `r₀ = w₀ - c s₂` and stops as
soon as `‖r₀‖∞` reaches `γ₂ - β`, then each row of `c t₀` and stops as soon as
`‖c t₀‖∞` reaches `γ₂`, and otherwise leaves `r₀ + c t₀`, whose comparisons
with `±γ₂` are `MakeHint(-c t₀, w - c s₂ + c t₀)`. -/
theorem r_rows_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L KL : Usize) (G2 B : I32) (γ β : ℕ)
    (hG : P.GAMMA2 = ok G2) (hB : P.BETA = ok B) (hγ : (γ : ℤ) = G2.val) (hβ : (β : ℤ) = B.val)
    (hγv : γ = 95232 ∨ γ = 261888) (hβv : β ≤ 1000)
    (expanded : Slice Coeffs) (hel : KL.val + L.val + K.val + K.val ≤ expanded.length)
    (hKLv : KL.val + L.val + K.val + K.val ≤ 100)
    (s2Hat t0Hat : List Poly)
    (hs2 : ∀ i < K.val, nttPoly (expanded.val[KL.val + L.val + i]!) = s2Hat[i]! ∧
      ∀ j < 256, |((expanded.val[KL.val + L.val + i]!).val[j]!).val| ≤ 75423752)
    (ht0 : ∀ i < K.val, nttPoly (expanded.val[KL.val + L.val + K.val + i]!) = t0Hat[i]! ∧
      ∀ j < 256, |((expanded.val[KL.val + L.val + K.val + i]!).val[j]!).val| ≤ 75423752)
    (a : Coeffs) (cHat : Poly) (ha : nttPoly a = cHat) (hab : ∀ j < 256, |(a.val[j]!).val| ≤ 75423752)
    (hcs : ∀ i < K.val, ∀ j < 256, ∃ e : ℤ, (csRow cHat (s2Hat[i]!))[j]! = ofInt e ∧ |e| ≤ β)
    (W : ℕ → Poly) (w0 : Slice Coeffs) (hw0 : w0.length = K.val)
    (hw : ∀ i < K.val, ∀ j < 256, ((w0.val[i]!).val[j]!).val = (decompose γ ((W i)[j]!)).2)
    (tmp : Coeffs) :
    mid.mldsa.attempt_loop3 P { start := 0#usize, «end» := K } expanded K L KL w0 a tmp true ⦃ r =>
      r.1.length = K.val ∧
      (r.2 = true ↔ (∀ i < K.val, ∀ j < 256, |lowBits γ ((W i)[j]! - (csRow cHat (s2Hat[i]!))[j]!)| < (γ : ℤ) - β) ∧
        ∀ i < K.val, ∀ j < 256, (normZq ((csRow cHat (t0Hat[i]!))[j]!) : ℤ) < γ) ∧
      (r.2 = true → ∀ i < K.val, ∀ j < 256,
        makeHint γ (-(csRow cHat (t0Hat[i]!))[j]!)
          ((W i)[j]! - (csRow cHat (s2Hat[i]!))[j]! + (csRow cHat (t0Hat[i]!))[j]!) =
        decide (((r.1.val[i]!).val[j]!).val > (γ : ℤ) ∨ ((r.1.val[i]!).val[j]!).val < -(γ : ℤ) ∨
          (((r.1.val[i]!).val[j]!).val = -(γ : ℤ) ∧ (decompose γ ((W i)[j]!)).1 ≠ 0))) ⦄ := by
  have hlob : ∀ (i j : ℕ), |(decompose γ ((W i)[j]!)).2| ≤ γ := fun i j => by
    obtain ⟨hr, -⟩ := decompose_char γ hγv ((W i)[j]!)
    unfold DecompRange at hr
    rw [abs_le]
    omega
  unfold mid.mldsa.attempt_loop3
  apply range_loop' (σ := Slice Coeffs × Coeffs) K.val
    (fun t (g : Slice Coeffs × Coeffs) => g.1.length = K.val ∧
      (∀ i < t, ∀ j < 256, |lowBits γ ((W i)[j]! - (csRow cHat (s2Hat[i]!))[j]!)| < (γ : ℤ) - β) ∧
      (∀ i < t, ∀ j < 256, (normZq ((csRow cHat (t0Hat[i]!))[j]!) : ℤ) < γ) ∧
      (∀ i < t, ∀ j < 256,
        makeHint γ (-(csRow cHat (t0Hat[i]!))[j]!)
          ((W i)[j]! - (csRow cHat (s2Hat[i]!))[j]! + (csRow cHat (t0Hat[i]!))[j]!) =
        decide (((g.1.val[i]!).val[j]!).val > (γ : ℤ) ∨ ((g.1.val[i]!).val[j]!).val < -(γ : ℤ) ∨
          (((g.1.val[i]!).val[j]!).val = -(γ : ℤ) ∧ (decompose γ ((W i)[j]!)).1 ≠ 0))) ∧
      ∀ i, t ≤ i → g.1.val[i]! = w0.val[i]!)
    _ _ _ { start := 0#usize, «end» := K } (w0, tmp) rfl (by simp)
    ⟨hw0, fun i hi => by simp at hi, fun i hi => by simp at hi, fun i hi => by simp at hi, fun _ _ => rfl⟩
  rintro it ⟨g, tg⟩ he' hs' ⟨hgl, hr0, hct, hmh, hrest⟩
  simp only at hgl hr0 hct hmh hrest
  unfold mid.mldsa.attempt_loop3.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < K.val := by omega
    have hel' : expanded.val.length = expanded.length := rfl
    have hgv : g.val.length = K.val := hgl
    have hgi : it.start.val < g.length := by omega
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨mp, hmp⟩
    have hmpv : mp = expanded.val[KL.val + L.val + it.start.val]! := by
      rw [hmp, ← getElem!_pos expanded.val _ (by omega), hi2, hi1]
    step with mldsa_pointwise_spec havx tg a mp hab (by rw [hmpv]; exact (hs2 _ hi).2) as ⟨a1, ha1, ha1b⟩
    step with mldsa_intt_spec havx a1 ha1b as ⟨a2, ha2, ha2b⟩
    have hcs2 := cs_row a mp a1 a2 cHat (s2Hat[it.start.val]!) ha (by rw [hmpv]; exact (hs2 _ hi).1) ha1 ha2
    step as ⟨mp1, back, hmp1, hback⟩
    subst hback
    have hmp1v : mp1 = w0.val[it.start.val]! := by
      rw [hmp1, ← getElem!_pos g.val _ (by omega), hrest _ le_rfl]
    have hlo : ∀ j < 256, (mp1.val[j]!).val = (decompose γ ((W it.start.val)[j]!)).2 := fun j hj => by
      rw [hmp1v]; exact hw _ hi j hj
    step with sub_spec mp1 a2 (fun j hj => by
      rw [hlo j hj]; exact le_trans (hlob _ _) (by omega)) ha2b as ⟨mp2, hmp2⟩
    step as ⟨mp3, back1, hmp3, hback1⟩
    subst hback1
    rw [set_get_self] at hmp3
    subst mp3
    step with mldsa_reduce_spec havx mp2 (fun j hj => by
      have h1 := abs_le.mp (ha2b j hj)
      have h2 := abs_le.mp (hlob it.start.val j)
      rw [hmp2 j hj, hlo j hj, show (2 : ℤ) ^ 24 = 16777216 by norm_num]
      exact abs_le.mpr ⟨by omega, by omega⟩) as ⟨a3, ha3⟩
    step as ⟨mp4, hmp4⟩
    rw [set_get_self] at hmp4
    subst mp4
    have hr0v : ∀ j < 256, ∃ e : ℤ, (csRow cHat (s2Hat[it.start.val]!))[j]! = ofInt e ∧ |e| ≤ β ∧
        (a3.val[j]!).val = (decompose γ ((W it.start.val)[j]!)).2 - e := fun j hj => by
      obtain ⟨e, he1, he2⟩ := hcs _ hi j hj
      refine ⟨e, he1, he2, ?_⟩
      have hae : (a2.val[j]!).val ≡ e [ZMOD 8380417] := by
        apply modEq_of_ofInt
        rw [← toPoly_get _ _ hj, hcs2 j hj, ← he1, csRow]
      have hm : (a3.val[j]!).val ≡ (decompose γ ((W it.start.val)[j]!)).2 - e [ZMOD 8380417] := by
        rw [← hlo j hj]
        exact (ha3 j hj).1.trans (by rw [hmp2 j hj]; exact Int.ModEq.sub_left _ hae)
      apply eq_of_modEq_small _ _ hm
      have h1 := abs_le.mp (ha3 j hj).2
      have h2 := abs_le.mp (hlob it.start.val j)
      rw [abs_le] at he2
      rw [abs_lt]
      constructor <;> omega
    have hcen0 : ∀ j < 256, ((γ : ℤ) - β ≤ |(a3.val[j]!).val| ↔
        (γ : ℤ) - β ≤ |lowBits γ ((W it.start.val)[j]! - (csRow cHat (s2Hat[it.start.val]!))[j]!)|) := by
      intro j hj
      obtain ⟨e, he1, he2, he3⟩ := hr0v j hj
      rw [he3, he1, lowBits_sub_iff γ hγv β hβv _ e he2]
    simp only [hG, hB, bind_ok]
    step as ⟨i5, hi5⟩
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by simp [U64.max, U64.numBits]
    have hγ4 : (γ : ℤ) ≤ 261888 := by omega
    step with IScalar.hcast_inBounds_spec UScalarTy.U64 i5 (by
      rw [hi5, hmax, ← hγ, ← hβ]; constructor <;> omega) as ⟨i6, hi6⟩
    have hi6v : ((i6.val : ℕ) : ℤ) = γ - β := by rw [hi6, hi5, hγ, hβ]
    have hi6lt : i6.val < 2 ^ 31 := by
      have : (i6.val : ℤ) < 2 ^ 31 := by rw [hi6v]; omega
      exact_mod_cast this
    step with chknorm_spec havx a3 i6 hi6lt (fun j hj => lt_of_le_of_lt (ha3 j hj).2 (by norm_num)) as ⟨i7, hi7⟩
    step with rejected_spec i7 as ⟨b, hb⟩
    split_ifs with hbt
    · simp only [WP.spec_ok]
      refine ⟨by simp [Slice.length, hgv], ?_, fun h => by cases h⟩
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro hall _
      have hne : i7.val ≠ 0 := hb.mp hbt
      rw [hi7] at hne
      split_ifs at hne with hex
      · obtain ⟨j, hj, hle⟩ := hex
        rw [hi6v] at hle
        exact absurd (hall it.start.val hi j hj) (not_lt.mpr ((hcen0 j hj).mp hle))
      · exact absurd rfl hne
    · have hall0 : ∀ j < 256, |(a3.val[j]!).val| < (γ : ℤ) - β := by
        have h0 : i7.val = 0 := by
          by_contra hne
          exact hbt (hb.mpr hne)
        rw [hi7] at h0
        split_ifs at h0 with hex
        intro j hj
        by_contra hlt'
        exact hex ⟨j, hj, by rw [hi6v]; omega⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨mp5, hmp5⟩
      have hmp5v : mp5 = expanded.val[KL.val + L.val + K.val + it.start.val]! := by
        rw [hmp5, ← getElem!_pos expanded.val _ (by omega), hi9, hi8, hi1]
      step with mldsa_pointwise_spec havx a2 a mp5 hab (by rw [hmp5v]; exact (ht0 _ hi).2) as ⟨a4, ha4, ha4b⟩
      step with mldsa_intt_spec havx a4 ha4b as ⟨a5, ha5, ha5b⟩
      have hct0 := cs_row a mp5 a4 a5 cHat (t0Hat[it.start.val]!) ha (by rw [hmp5v]; exact (ht0 _ hi).1) ha4 ha5
      step with mldsa_reduce_spec havx a5 (fun j hj => le_trans (ha5b j hj) (by norm_num)) as ⟨a6, ha6⟩
      have hz6 : ∀ j < 256, ofInt (a6.val[j]!).val = (csRow cHat (t0Hat[it.start.val]!))[j]! := fun j hj => by
        rw [ofInt_of_modEq (ha6 j hj).1, ← toPoly_get _ _ hj, hct0 j hj, csRow]
      have hcen6 : ∀ j < 256, ((γ : ℤ) ≤ |(a6.val[j]!).val| ↔
          (γ : ℤ) ≤ (normZq ((csRow cHat (t0Hat[it.start.val]!))[j]!) : ℤ)) := fun j hj => by
        rw [← hz6 j hj]
        exact (centered _ _ (ha6 j hj).2 (by omega)).1
      step with IScalar.hcast_inBounds_spec UScalarTy.U64 G2 (by
        rw [hmax, ← hγ]; constructor <;> omega) as ⟨i10, hi10⟩
      have hi10v : ((i10.val : ℕ) : ℤ) = γ := by rw [hi10, hγ]
      have hi10lt : i10.val < 2 ^ 31 := by
        have : (i10.val : ℤ) < 2 ^ 31 := by rw [hi10v]; omega
        exact_mod_cast this
      step with chknorm_spec havx a6 i10 hi10lt (fun j hj => lt_of_le_of_lt (ha6 j hj).2 (by norm_num)) as ⟨i11, hi11⟩
      step with rejected_spec i11 as ⟨b1, hb1⟩
      split_ifs with hbt1
      · simp only [WP.spec_ok]
        refine ⟨by simp [Slice.length, hgv], ?_, fun h => by cases h⟩
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro _ hall
        have hne : i11.val ≠ 0 := hb1.mp hbt1
        rw [hi11] at hne
        split_ifs at hne with hex
        · obtain ⟨j, hj, hle⟩ := hex
          rw [hi10v] at hle
          exact absurd (hall it.start.val hi j hj) (not_lt.mpr ((hcen6 j hj).mp hle))
        · exact absurd rfl hne
      · have hall6 : ∀ j < 256, |(a6.val[j]!).val| < (γ : ℤ) := by
          have h0 : i11.val = 0 := by
            by_contra hne
            exact hbt1 (hb1.mpr hne)
          rw [hi11] at h0
          split_ifs at h0 with hex
          intro j hj
          by_contra hlt'
          exact hex ⟨j, hj, by rw [hi10v]; omega⟩
        step as ⟨mp6, back2, hmp6, hback2⟩
        subst hback2
        rw [set_get_self] at hmp6
        subst mp6
        step with add_spec a3 a6 (fun j hj => le_trans (ha3 j hj).2 (by norm_num))
          (fun j hj => le_trans (ha6 j hj).2 (by norm_num)) as ⟨mp7, hmp7⟩
        have hlen1 : (g.set it.start mp2).length = g.length := by simp [Slice.length]
        have hlen2 : ((g.set it.start mp2).set it.start a3).length = g.length := by simp [Slice.length]
        have hget : ∀ i', (((g.set it.start mp2).set it.start a3).set it.start mp7).val[i']! =
            if it.start.val = i' then mp7 else g.val[i']! := fun i' => by
          rw [slice_set_get _ _ _ _ (by omega), slice_set_get _ _ _ _ (by omega), slice_set_get _ _ _ _ hgi]
          by_cases h : it.start.val = i'
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h]
        refine ⟨by rw [he1]; exact he', hst, hi, by simp [Slice.length, hgv], fun i' hi' j hj => ?_,
          fun i' hi' j hj => ?_, fun i' hi' j hj => ?_, fun i' hi' => ?_⟩
        · rw [hst] at hi'
          by_cases hie : i' = it.start.val
          · subst hie
            have := hall0 j hj
            by_contra hge
            exact absurd ((hcen0 j hj).mpr (by omega)) (by omega)
          · exact hr0 i' (by omega) j hj
        · rw [hst] at hi'
          by_cases hie : i' = it.start.val
          · subst hie
            have := hall6 j hj
            by_contra hge
            exact absurd ((hcen6 j hj).mpr (by omega)) (by omega)
          · exact hct i' (by omega) j hj
        · rw [hst] at hi'
          rw [hget]
          by_cases hie : it.start.val = i'
          · subst hie
            rw [ite_eq_left rfl, hmp7 j hj]
            obtain ⟨e, he1, he2, he3⟩ := hr0v j hj
            rw [he3, he1, ← hz6 j hj]
            exact hint_eq γ β hγv _ e _ (by rw [← he3]; exact hall0 j hj) (hall6 j hj)
          · rw [ite_eq_right hie]
            exact hmh i' (by omega) j hj
        · rw [hget, ite_eq_right (by omega)]
          exact hrest i' (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = K.val := by omega
    rw [this] at hr0 hct hmh
    exact ⟨hgl, iff_of_true trivial ⟨hr0, hct⟩, fun _ => hmh⟩

/-! ## The hints -/

/-- One coefficient of Algorithm 20's inner loop: the hint's index, if set. -/
def hintStep (h : List (Vector Bool n)) (i : ℕ) (st : Array Byte × ℕ) (j : ℕ) : Array Byte × ℕ :=
  if (h.getD i (Vector.replicate n false))[j]! then (st.1.set! st.2 (BitVec.ofNat 8 j), st.2 + 1) else st

/-- One polynomial of Algorithm 20's outer loop: its hints' indices, then the
running count. -/
def hintRow (ω : ℕ) (h : List (Vector Bool n)) (st : Array Byte × ℕ) (i : ℕ) : Array Byte × ℕ :=
  let st' := (List.range n).foldl (hintStep h i) st
  (st'.1.set! (ω + i) (BitVec.ofNat 8 st'.2), st'.2)

/-- `HintBitPack`, as folds. -/
theorem hintBitPack_eq (ω k : ℕ) (h : List (Vector Bool n)) :
    hintBitPack ω k h = ((List.range k).foldl (hintRow ω h) (Array.replicate (ω + k) 0, 0)).1.toList := by
  unfold hintBitPack
  have e1 : ∀ i (s : Array Byte × ℕ), (forIn (m := Id) (List.range n) (s.1, s.2) fun j __s =>
      if (h.getD i (Vector.replicate n false))[j]! = true then
        pure (ForInStep.yield (__s.1.set! __s.2 (BitVec.ofNat 8 j), __s.2 + 1))
      else pure (ForInStep.yield (__s.1, __s.2))) = pure ((List.range n).foldl (hintStep h i) s) := by
    intro i s
    rw [show (fun j (__s : Array Byte × ℕ) => if (h.getD i (Vector.replicate n false))[j]! = true then
        (pure (ForInStep.yield (__s.1.set! __s.2 (BitVec.ofNat 8 j), __s.2 + 1)) : Id _)
      else pure (ForInStep.yield (__s.1, __s.2))) = fun j __s => pure (ForInStep.yield (hintStep h i __s j)) from
      funext fun j => funext fun s => by unfold hintStep; split <;> rfl]
    rw [List.forIn_pure_yield_eq_foldl]
  simp only [Id.run, e1, pure_bind]
  rw [List.forIn_pure_yield_eq_foldl]
  rfl

theorem hintStep_count (h : List (Vector Bool n)) (i : ℕ) : ∀ (t : ℕ) (st : Array Byte × ℕ),
    ((List.range t).foldl (hintStep h i) st).2 =
      st.2 + ((List.range t).filter fun j => (h.getD i (Vector.replicate n false))[j]!).length
  | 0, st => by simp
  | t + 1, st => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append,
      List.length_append]
    have e := hintStep_count h i t st
    generalize List.foldl (hintStep h i) st (List.range t) = F at e ⊢
    unfold hintStep
    split_ifs with hc <;>
      simp only [List.filter_cons, List.filter_nil, hc, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.length_nil] <;> omega

theorem count_row (v : Vector Bool n) :
    ((List.range n).filter fun j => v[j]!).length = (v.toList.filter id).length := by
  have e : v.toList = (List.range n).map fun j => v[j]! := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have hj : j < n := by simpa using h2
    rw [List.getElem_map, List.getElem_range, Vector.getElem_toList, getElem!_pos v j hj]
  rw [e, List.filter_map, List.length_map]
  rfl

theorem hintRow_count (ω : ℕ) (h : List (Vector Bool n)) : ∀ (k : ℕ) (st : Array Byte × ℕ),
    ((List.range k).foldl (hintRow ω h) st).2 =
      st.2 + ((List.range k).map fun i => ((h.getD i (Vector.replicate n false)).toList.filter id).length).sum
  | 0, st => by simp
  | k + 1, st => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.sum_append]
    have e := hintRow_count ω h k st
    generalize List.foldl (hintRow ω h) st (List.range k) = F at e ⊢
    unfold hintRow
    simp only
    rw [hintStep_count, e, count_row]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- The hint vectors, from each coefficient's test. -/
def hintVecs (H : ℕ → ℕ → Bool) (k : ℕ) : List (Vector Bool n) :=
  (List.range k).map fun i => Vector.ofFn fun j => H i j.val

theorem hintVecs_get (H : ℕ → ℕ → Bool) (k i j : ℕ) (hi : i < k) (hj : j < n) :
    ((hintVecs H k).getD i (Vector.replicate n false))[j]! = H i j := by
  rw [hintVecs, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
    getElem!_pos _ j hj, Vector.getElem_ofFn]

/-- How many hints are set. -/
theorem hints_count (H : ℕ → ℕ → Bool) (ω k : ℕ) :
    ((List.range k).foldl (hintRow ω (hintVecs H k)) (Array.replicate (ω + k) 0, 0)).2 =
      ((hintVecs H k).map fun hi => (hi.toList.filter id).length).sum := by
  rw [hintRow_count, Nat.zero_add]
  congr 1
  rw [hintVecs, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [Function.comp]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem byte_of_cast (x : Usize) : U8.bv (UScalar.cast UScalarTy.U8 x) = BitVec.ofNat 8 x.val := by
  apply BitVec.eq_of_toNat_eq
  rw [UScalar.bv_toNat, UScalar.cast_val_eq]
  simp [UScalarTy.numBits]

theorem bv_drop_set (l : List U8) (a k : ℕ) (x : U8) :
    bv ((l.set (a + k) x).drop a) = (bv (l.drop a)).set k x.bv := by
  simp only [bv, List.drop_set]
  split_ifs with h
  · omega
  · rw [show a + k - a = k by omega, List.map_set]

theorem take_set_add (l : List U8) (a k : ℕ) (x : U8) : (l.set (a + k) x).take a = l.take a :=
  List.take_set_of_le (by omega)

theorem toList_set! (y : Array Byte) (i : ℕ) (x : Byte) : (y.set! i x).toList = y.toList.set i x := by
  simp [Array.set!_eq_setIfInBounds]

set_option maxHeartbeats 4000000 in
/-- `pack_hints`' inner loop writes row `r`'s hints' indices as Algorithm 20
does, while their count is within `ω`. -/
theorem hints_inner_spec (OM : Usize) (G2 : I32) (γ : ℕ) (hγ : (γ : ℤ) = G2.val)
    (mg : I32) (hmg : mg.val = -(γ : ℤ)) (w0 w1 : Slice Coeffs) (r : Usize) (hr0 : r.val < w0.length)
    (hr1 : r.val < w1.length) (hv : List (Vector Bool n))
    (hH : ∀ j < 256, (hv.getD r.val (Vector.replicate n false))[j]! =
      decide (((w0.val[r.val]!).val[j]!).val > (γ : ℤ) ∨ ((w0.val[r.val]!).val[j]!).val < -(γ : ℤ) ∨
        (((w0.val[r.val]!).val[j]!).val = -(γ : ℤ) ∧ ((w1.val[r.val]!).val[j]!).val ≠ 0)))
    (at' : Usize) (sig : Slice U8) (hat : at'.val + OM.val ≤ sig.length)
    (st0 : Array Byte × ℕ) (cnt : Usize) (hn : cnt.val = st0.2) (hnb : st0.2 ≤ 2048)
    (hst0 : cnt.val ≤ OM.val → bv (sig.val.drop at'.val) = st0.1.toList) :
    mid.mldsa.pack_hints_loop0_loop0 OM G2 { start := 0#usize, «end» := mid.mldsa.N } sig w0 w1 at' mg cnt r
      ⦃ res => res.1.length = sig.length ∧ res.1.val.take at'.val = sig.val.take at'.val ∧
        res.2.val = ((List.range n).foldl (hintStep hv r.val) st0).2 ∧
        (res.2.val ≤ OM.val → bv (res.1.val.drop at'.val) = ((List.range n).foldl (hintStep hv r.val) st0).1.toList) ⦄ := by
  unfold mid.mldsa.pack_hints_loop0_loop0
  simp only [mid.mldsa.N]
  apply range_loop' (σ := Slice U8 × Usize) 256
    (fun t (g : Slice U8 × Usize) => g.1.length = sig.length ∧ g.1.val.take at'.val = sig.val.take at'.val ∧
      g.2.val = ((List.range t).foldl (hintStep hv r.val) st0).2 ∧
      (g.2.val ≤ OM.val → bv (g.1.val.drop at'.val) = ((List.range t).foldl (hintStep hv r.val) st0).1.toList))
    _ _ _ { start := 0#usize, «end» := 256#usize } (sig, cnt) rfl (by simp) ⟨rfl, rfl, hn, hst0⟩
  rintro it ⟨g, c⟩ he' hs' ⟨hgl, hgt, hc, hgb⟩
  simp only at hgl hgt hc hgb
  unfold mid.mldsa.pack_hints_loop0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hj : it.start.val < 256 := by omega
    have hcb : c.val ≤ 2048 + it.start.val := by
      rw [hc, hintStep_count]
      have := List.length_filter_le (fun j => (hv.getD r.val (Vector.replicate n false))[j]!) (List.range it.start.val)
      simp only [List.length_range] at this
      omega
    have hfold : (List.range (it.start.val + 1)).foldl (hintStep hv r.val) st0 =
        hintStep hv r.val ((List.range it.start.val).foldl (hintStep hv r.val) st0) it.start.val := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set S := (List.range it.start.val).foldl (hintStep hv r.val) st0 with hS
    -- The three outcomes of one coefficient.
    have hA : (hv.getD r.val (Vector.replicate n false))[it.start.val]! = true → c.val < OM.val →
        ∀ s' : Slice U8, s'.val = g.val.set (at'.val + c.val) (UScalar.cast UScalarTy.U8 it.start) →
        ∀ c' : Usize, c'.val = c.val + 1 →
        s'.length = sig.length ∧ s'.val.take at'.val = sig.val.take at'.val ∧
        c'.val = ((List.range (it.start.val + 1)).foldl (hintStep hv r.val) st0).2 ∧
        (c'.val ≤ OM.val → bv (s'.val.drop at'.val) =
          ((List.range (it.start.val + 1)).foldl (hintStep hv r.val) st0).1.toList) := by
      intro hH1 hlt s' hs' c' hc'
      rw [hfold]
      unfold hintStep
      simp only [hH1, ↓reduceIte]
      refine ⟨?_, ?_, by rw [hc', hc], fun _ => ?_⟩
      · rw [show s'.length = s'.val.length from rfl, hs', List.length_set]; exact hgl
      · rw [hs', take_set_add, hgt]
      · rw [hs', bv_drop_set, hgb (by omega), byte_of_cast, toList_set!, ← hc]
    have hB : (hv.getD r.val (Vector.replicate n false))[it.start.val]! = true → ¬c.val < OM.val →
        ∀ c' : Usize, c'.val = c.val + 1 →
        g.length = sig.length ∧ g.val.take at'.val = sig.val.take at'.val ∧
        c'.val = ((List.range (it.start.val + 1)).foldl (hintStep hv r.val) st0).2 ∧
        (c'.val ≤ OM.val → bv (g.val.drop at'.val) =
          ((List.range (it.start.val + 1)).foldl (hintStep hv r.val) st0).1.toList) := by
      intro hH1 hge c' hc'
      rw [hfold]
      unfold hintStep
      simp only [hH1, ↓reduceIte]
      exact ⟨hgl, hgt, by rw [hc', hc], fun h => by omega⟩
    have hC : (hv.getD r.val (Vector.replicate n false))[it.start.val]! = false →
        g.length = sig.length ∧ g.val.take at'.val = sig.val.take at'.val ∧
        c.val = ((List.range (it.start.val + 1)).foldl (hintStep hv r.val) st0).2 ∧
        (c.val ≤ OM.val → bv (g.val.drop at'.val) =
          ((List.range (it.start.val + 1)).foldl (hintStep hv r.val) st0).1.toList) := by
      intro hH0
      rw [hfold]
      unfold hintStep
      simp only [hH0, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hgl, hgt, hc, hgb⟩
    have hw0l : w0.val.length = w0.length := rfl
    have hw1l : w1.val.length = w1.length := rfl
    step as ⟨mp, hmp⟩
    step as ⟨a0, ha0⟩
    step as ⟨mp1, hmp1⟩
    step as ⟨a1, ha1⟩
    have ha0v : a0.val = ((w0.val[r.val]!).val[it.start.val]!).val := by
      rw [ha0, hmp, ← getElem!_pos w0.val _ (by omega), ← getElem!_pos (w0.val[r.val]!).val _ (by simp; omega)]
    have ha1v : a1.val = ((w1.val[r.val]!).val[it.start.val]!).val := by
      rw [ha1, hmp1, ← getElem!_pos w1.val _ (by omega), ← getElem!_pos (w1.val[r.val]!).val _ (by simp; omega)]
    have hHv := hH it.start.val hj
    rw [← ha0v, ← ha1v] at hHv
    have hcOM : c.val < OM.val → at'.val + c.val < g.length := fun h => by omega
    have hHc : (hv.getD r.val (Vector.replicate n false))[it.start.val]! =
        decide (a0 > G2 ∨ a0 < mg ∨ (a0 = mg ∧ (a1 != 0#i32) = true)) := by
      rw [hHv]
      apply decide_eq_decide.mpr
      simp only [gt_iff_lt, IScalar.lt_equiv, IScalar.eq_equiv, bne_iff_ne, ne_eq, hmg, ← hγ]
      have : (0#i32 : I32).val = 0 := rfl
      rw [this]
    split_ifs
    all_goals first
      | (step as ⟨i3, hi3⟩
         step as ⟨i4, hi4⟩
         step as ⟨s', hs'⟩
         step as ⟨c', hc'⟩
         obtain ⟨h1, h2, h3, h4⟩ := hA (by rw [hHc]; simp only [decide_eq_true_eq]; tauto) (by assumption) s'
           (by rw [hs', Slice.set_val_eq, hi3, hi4]) c' hc'
         exact ⟨by rw [he1]; exact he', hst, hj, h1, h2, by rw [hst]; exact h3, by rw [hst]; exact h4⟩)
      | (simp only [bind_ok]
         step as ⟨c', hc'⟩
         obtain ⟨h1, h2, h3, h4⟩ := hB (by rw [hHc]; simp only [decide_eq_true_eq]; tauto) (by assumption) c' hc'
         exact ⟨by rw [he1]; exact he', hst, hj, h1, h2, by rw [hst]; exact h3, by rw [hst]; exact h4⟩)
      | (simp only [WP.spec_ok]
         obtain ⟨h1, h2, h3, h4⟩ := hC (by rw [hHc]; simp only [decide_eq_false_iff_not]; tauto)
         exact ⟨by rw [he1]; exact he', hst, hj, h1, h2, by rw [hst]; exact h3, by rw [hst]; exact h4⟩)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 256 := by omega
    rw [this] at hc hgb
    exact ⟨hgl, hgt, hc, hgb⟩

set_option maxHeartbeats 2000000 in
/-- `pack_hints`' outer loop writes each row's hints' indices and the running
count as Algorithm 20 does, while their count is within `ω`. -/
theorem hints_outer_spec (OM K : Usize) (G2 : I32) (γ : ℕ) (hγ : (γ : ℤ) = G2.val)
    (mg : I32) (hmg : mg.val = -(γ : ℤ)) (w0 w1 : Slice Coeffs) (hK8 : K.val ≤ 8)
    (hw0 : K.val ≤ w0.length) (hw1 : K.val ≤ w1.length) (H : ℕ → ℕ → Bool)
    (hH : ∀ i < K.val, ∀ j < 256, H i j =
      decide (((w0.val[i]!).val[j]!).val > (γ : ℤ) ∨ ((w0.val[i]!).val[j]!).val < -(γ : ℤ) ∨
        (((w0.val[i]!).val[j]!).val = -(γ : ℤ) ∧ ((w1.val[i]!).val[j]!).val ≠ 0)))
    (at' : Usize) (sig : Slice U8) (hsl : sig.length = at'.val + OM.val + K.val)
    (hz : bv (sig.val.drop at'.val) = (Array.replicate (OM.val + K.val) (0 : Byte)).toList) :
    mid.mldsa.pack_hints_loop0 OM G2 { start := 0#usize, «end» := K } sig w0 w1 at' mg 0#usize ⦃ res =>
      res.1.length = sig.length ∧ res.1.val.take at'.val = sig.val.take at'.val ∧
      res.2.val = ((List.range K.val).foldl (hintRow OM.val (hintVecs H K.val))
        (Array.replicate (OM.val + K.val) 0, 0)).2 ∧
      (res.2.val ≤ OM.val → bv (res.1.val.drop at'.val) = ((List.range K.val).foldl
        (hintRow OM.val (hintVecs H K.val)) (Array.replicate (OM.val + K.val) 0, 0)).1.toList) ⦄ := by
  set hv := hintVecs H K.val with hhv
  set S0 : Array Byte × ℕ := (Array.replicate (OM.val + K.val) 0, 0) with hS0
  unfold mid.mldsa.pack_hints_loop0
  apply range_loop' (σ := Slice U8 × Usize) K.val
    (fun t (g : Slice U8 × Usize) => g.1.length = sig.length ∧ g.1.val.take at'.val = sig.val.take at'.val ∧
      g.2.val = ((List.range t).foldl (hintRow OM.val hv) S0).2 ∧ g.2.val ≤ 256 * t ∧
      (g.2.val ≤ OM.val → bv (g.1.val.drop at'.val) = ((List.range t).foldl (hintRow OM.val hv) S0).1.toList))
    _ _ _ { start := 0#usize, «end» := K } (sig, 0#usize) rfl (by simp) ⟨rfl, rfl, rfl, by simp, fun _ => hz⟩
  rintro it ⟨g, c⟩ he' hs' ⟨hgl, hgt, hc, hcb, hgb⟩
  simp only at hgl hgt hc hcb hgb
  unfold mid.mldsa.pack_hints_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < K.val := by omega
    have hfold : (List.range (it.start.val + 1)).foldl (hintRow OM.val hv) S0 =
        hintRow OM.val hv ((List.range it.start.val).foldl (hintRow OM.val hv) S0) it.start.val := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hS : (List.range it.start.val).foldl (hintRow OM.val hv) S0 = S at hc hgb hfold
    step with hints_inner_spec OM G2 γ hγ mg hmg w0 w1 it.start (by omega) (by omega) hv
      (fun j hj => by rw [hhv, hintVecs_get H K.val _ j hi hj]; exact hH _ hi j hj)
      at' g (by omega) S c hc (by have : 256 * it.start.val ≤ 2048 := by omega
                                  omega) hgb as ⟨g1, c1, hg1l, hg1t, hc1, hg1b⟩
    have hc1b : c1.val ≤ 256 * (it.start.val + 1) := by
      have hf := List.length_filter_le
        (fun j => ((hintVecs H K.val).getD it.start.val (Vector.replicate n false))[j]!) (List.range n)
      rw [List.length_range] at hf
      rw [hc1, hintStep_count, ← hc]
      have : (n : ℕ) = 256 := rfl
      omega
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨s, hs⟩
    have hi4v : i4.val = at'.val + (OM.val + it.start.val) := by rw [hi4, hi3]; ring
    refine ⟨by rw [he1]; exact he', hst, hi, ?_, ?_, ?_, ?_, fun hle => ?_⟩
    · rw [hs, show (g1.set i4 i5).length = (g1.set i4 i5).val.length from rfl, Slice.set_val_eq,
        List.length_set]
      exact hg1l.trans hgl
    · rw [hs, Slice.set_val_eq, hi4v, take_set_add, hg1t, hgt]
    · rw [hst, hfold, hc1]
      rfl
    · rw [hst]; exact hc1b
    · rw [hst, hfold, hs, Slice.set_val_eq, hi4v, bv_drop_set, hg1b hle, hi5, byte_of_cast]
      unfold hintRow
      simp only
      rw [toList_set!, hc1]
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = K.val := by omega
    rw [this] at hc hgb
    exact ⟨hgl, hgt, hc, hgb⟩

/-- `pack_hints` writes `HintBitPack` of the hints `w0` and `w1` set at the end
of the signature, and accepts just if at most `ω` are set. -/
theorem pack_hints_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM : Usize) (G2 : I32) (γ : ℕ)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hG : P.GAMMA2 = ok G2) (hγ : (γ : ℤ) = G2.val)
    (hK8 : K.val ≤ 8) (hsz : CT.val + L.val * ZP.val + OM.val + K.val ≤ 10000)
    (sig : Slice U8) (hsl : sig.length = CT.val + L.val * ZP.val + OM.val + K.val)
    (w0 w1 : Slice Coeffs) (hw0 : K.val ≤ w0.length) (hw1 : K.val ≤ w1.length) (H : ℕ → ℕ → Bool)
    (hH : ∀ i < K.val, ∀ j < 256, H i j =
      decide (((w0.val[i]!).val[j]!).val > (γ : ℤ) ∨ ((w0.val[i]!).val[j]!).val < -(γ : ℤ) ∨
        (((w0.val[i]!).val[j]!).val = -(γ : ℤ) ∧ ((w1.val[i]!).val[j]!).val ≠ 0))) :
    mid.mldsa.pack_hints P sig w0 w1 ⦃ r =>
      (r.1 = true ↔ ((hintVecs H K.val).map fun hi => (hi.toList.filter id).length).sum ≤ OM.val) ∧
      r.2.length = sig.length ∧
      r.2.val.take (CT.val + L.val * ZP.val) = sig.val.take (CT.val + L.val * ZP.val) ∧
      (r.1 = true → bv (r.2.val.drop (CT.val + L.val * ZP.val)) = hintBitPack OM.val K.val (hintVecs H K.val)) ⦄ := by
  unfold mid.mldsa.pack_hints
  simp only [mid.mldsa.signature_len, hK, hL, hZ, hCT, hO, hG, bind_ok]
  have hsl' : sig.val.length = sig.length := rfl
  step as ⟨x1, hx1⟩
  step as ⟨x2, hx2⟩
  step as ⟨x3, hx3⟩
  step as ⟨x4, hx4⟩
  step as ⟨i2, hi2⟩
  step as ⟨i4, hi4⟩
  have hi4v : i4.val = CT.val + L.val * ZP.val := by rw [hi4, hi2, hx4, hx3, hx2, hx1]; omega
  step as ⟨s, back, hs, hsl2, hback⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp [WP.spec_ok]) as ⟨s1, hs1l, hs1⟩
  step as ⟨i6, hi6⟩
  have hb1 : (back s1).val = sig.val.take i4.val ++ List.replicate (OM.val + K.val) 0#u8 := by
    rw [hback, hs1, hsl2, setSlice!_split _ _ _ (by simp; omega), List.length_replicate,
      List.drop_of_length_le (by rw [hsl']; omega), List.append_nil, hsl]
    congr 2
    omega
  have hb1l : (back s1).length = sig.length := by
    rw [show (back s1).length = (back s1).val.length from rfl, hb1, List.length_append, List.length_take,
      List.length_replicate, hsl']
    omega
  step with hints_outer_spec OM K G2 γ hγ i6 (by rw [hi6, hγ]) w0 w1 hK8 hw0 hw1 H hH i4 (back s1)
    (by rw [hb1l, hsl, hi4v]) (by
      rw [hb1, List.drop_left' (by simp; omega)]
      simp [bv]) as ⟨g, c, hgl, hgt, hc, hgb⟩
  have hcnt := hints_count H OM.val K.val
  refine ⟨?_, by rw [hgl, hb1l], ?_, fun h => ?_⟩
  · rw [← hcnt, ← hc]
    simp
  · rw [← hi4v, hgt, hb1, List.take_left' (by simp; omega)]
  · have h' : c.val ≤ OM.val := by simpa using h
    rw [← hi4v, hgb h', hintBitPack_eq]

/-! ## One attempt -/

/-- `BitUnpack`'s coefficients lie in `(b - 2 ^ bitlen (a + b), b]`. -/
theorem bitUnpack_bound (v : List Byte) (a b i : ℕ) (hi : i < 256) :
    (b : ℤ) - 2 ^ bitlen (a + b) < (bitUnpack v a b)[i]! ∧ (bitUnpack v a b)[i]! ≤ b := by
  rw [getElem!_pos _ i hi]
  simp only [bitUnpack, Vector.getElem_ofFn]
  have := bitsToInteger_lt ((List.range (bitlen (a + b))).map fun j =>
    (bytesToBits v).getD (i * bitlen (a + b) + j) false)
  rw [List.length_map, List.length_range] at this
  have h2 : ((bitsToInteger ((List.range (bitlen (a + b))).map fun j =>
      (bytesToBits v).getD (i * bitlen (a + b) + j) false) : ℕ) : ℤ) < 2 ^ bitlen (a + b) := by
    exact_mod_cast this
  constructor <;> omega

/-- `ŷ = NTT(y)`. -/
def yHatOf (yv : List IPoly) : List Poly := yv.map fun yi => ntt (toRq yi)

/-- `w1Encode(w₁)`, row by row. -/
def w1Bytes (γ Bw K : ℕ) (Ahat : List (List Poly)) (yHat : List Poly) : List Byte :=
  (List.range K).flatMap fun i => simpleBitPack (w1Vec γ (wRow (Ahat[i]!) yHat)) Bw

/-- The hint `MakeHint(-c t₀, w - c s₂ + c t₀)` for coefficient `j` of row `i`. -/
def hintOf (γ : ℕ) (Ahat : List (List Poly)) (yHat : List Poly) (cHat : Poly) (s2Hat t0Hat : List Poly)
    (i j : ℕ) : Bool :=
  makeHint γ (-(csRow cHat (t0Hat[i]!))[j]!)
    ((wRow (Ahat[i]!) yHat)[j]! - (csRow cHat (s2Hat[i]!))[j]! + (csRow cHat (t0Hat[i]!))[j]!)

theorem public_slice_eq {T : Type} (s : Slice T) : low.ct.public_slice s = ok s := rfl

/-- Overwriting the signature's first `CT` bytes with `c̃` after packing `z` and the hints. -/
theorem sig_bytes (sig sig1 sig2 ct : List U8) (CT LZ : ℕ) (Z Hs : List Byte)
    (hct : ct.length = CT) (hsl : CT ≤ sig.length) (h2l : CT + LZ ≤ sig2.length)
    (hsig1 : bv sig1 = bv (sig.take CT) ++ Z ++ bv (sig.drop (CT + LZ))) (hZ : Z.length = LZ)
    (h2t : sig2.take (CT + LZ) = sig1.take (CT + LZ)) (h2h : bv (sig2.drop (CT + LZ)) = Hs) :
    bv (sig2.setSlice! 0 ct) = bv ct ++ Z ++ Hs := by
  rw [setSlice!_split _ _ _ (by omega), List.take_zero, List.nil_append, Nat.zero_add, hct]
  have hd : sig2.drop CT = (sig2.take (CT + LZ)).drop CT ++ sig2.drop (CT + LZ) := by
    conv_lhs => rw [← List.take_append_drop (CT + LZ) sig2]
    rw [List.drop_append_of_le_length (by simp; omega)]
  have hA : (bv (sig.take CT)).length = CT := by simp [bv]; omega
  have hz : bv ((sig1.take (CT + LZ)).drop CT) = Z := by
    have e : bv ((sig1.take (CT + LZ)).drop CT) = ((bv sig1).take (CT + LZ)).drop CT := by
      simp only [bv, List.map_drop, List.map_take]
    rw [e, hsig1, List.append_assoc, List.take_append, List.take_of_length_le (by omega), hA,
      Nat.add_sub_cancel_left, List.take_left' hZ, List.drop_left' hA]
  have hb : ∀ l₁ l₂ : List U8, bv (l₁ ++ l₂) = bv l₁ ++ bv l₂ := fun l₁ l₂ => List.map_append
  rw [hd, h2t, hb, hb, hz, h2h, List.append_assoc]

set_option maxHeartbeats 8000000 in
/-- One attempt: the checks pass just if `z`'s, `r₀`'s, and `c t₀`'s norms and
the hints' count are in bounds, and then the signature is `c̃`, `z` packed,
and the hints packed. -/
theorem attempt_rust_spec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 G B : I32) (bits : U32)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG2 : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B) (hbits : P.GAMMA1_BITS = ok bits)
    (γ Bw η : ℕ) (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ Bw = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ Bw = 15))
    (hbv : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1))
    (hGv : G.val = 2 ^ bits.val) (hBη : B.val = TAU.val * η) (hBv : B.val ≤ 1000)
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256) (hOv : OM.val ≤ 100)
    (p : Params) (hpl : p.ℓ = L.val) (hpγ1 : p.γ₁ = 2 ^ bits.val)
    (expanded : Slice Coeffs) (hel : K.val * L.val + L.val + K.val + K.val ≤ expanded.length)
    (Ahat : List (List Poly)) (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val)
    (hA : ∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((expanded.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ))
    (s1Hat s2Hat t0Hat : List Poly) (s2 : List IPoly)
    (hS1 : ∀ m < L.val, nttPoly (expanded.val[K.val * L.val + m]!) = s1Hat[m]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + m]!).val[j]!).val| ≤ 75423752)
    (hS2 : ∀ i < K.val, nttPoly (expanded.val[K.val * L.val + L.val + i]!) = s2Hat[i]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + L.val + i]!).val[j]!).val| ≤ 75423752)
    (hs2 : ∀ i < K.val, s2Hat[i]! = ntt (toRq (s2[i]!)) ∧ ∀ j < 256, |(s2[i]!)[j]!| ≤ (η : ℤ))
    (hT0 : ∀ i < K.val, nttPoly (expanded.val[K.val * L.val + L.val + K.val + i]!) = t0Hat[i]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + L.val + K.val + i]!).val[j]!).val| ≤ 75423752)
    (mu rho : Std.Array U8 64#usize) (kappa : U16) (hk : kappa.val + L.val ≤ 2 ^ 16)
    (scratch : Slice Coeffs) (hsc : scratch.length = 2 * L.val + 2 * K.val)
    (sig : Slice U8) (hsig : sig.length = CT.val + L.val * ZP.val + OM.val + K.val)
    (bound : ℕ) (c : IPoly)
    (hc : sampleInBall TAU.val bound (shake256 (bv mu.val ++
      w1Bytes γ Bw K.val Ahat (yHatOf (expandMask p (bv rho.val) kappa.val))) CT.val) = some c) :
    mid.mldsa.attempt P expanded mu rho kappa scratch sig ⦃ r =>
      r.2.1.length = scratch.length ∧ r.2.2.length = sig.length ∧
      (r.1 = true ↔
        (∀ m < L.val, ∀ j < 256, (normZq ((zRow (ntt (toRq c)) (s1Hat[m]!)
          ((expandMask p (bv rho.val) kappa.val)[m]!))[j]!) : ℤ) < G.val - B.val) ∧
        (∀ i < K.val, ∀ j < 256, |lowBits γ ((wRow (Ahat[i]!) (yHatOf (expandMask p (bv rho.val) kappa.val)))[j]! -
          (csRow (ntt (toRq c)) (s2Hat[i]!))[j]!)| < (γ : ℤ) - B.val) ∧
        (∀ i < K.val, ∀ j < 256, (normZq ((csRow (ntt (toRq c)) (t0Hat[i]!))[j]!) : ℤ) < γ) ∧
        ((hintVecs (hintOf γ Ahat (yHatOf (expandMask p (bv rho.val) kappa.val)) (ntt (toRq c)) s2Hat t0Hat)
          K.val).map fun hi => (hi.toList.filter id).length).sum ≤ OM.val) ∧
      (r.1 = true → bv r.2.2.val = shake256 (bv mu.val ++
          w1Bytes γ Bw K.val Ahat (yHatOf (expandMask p (bv rho.val) kappa.val))) CT.val ++
        (List.range L.val).flatMap (zBytes (ntt (toRq c)) s1Hat (expandMask p (bv rho.val) kappa.val) bits.val) ++
        hintBitPack OM.val K.val (hintVecs (hintOf γ Ahat (yHatOf (expandMask p (bv rho.val) kappa.val))
          (ntt (toRq c)) s2Hat t0Hat) K.val)) ⦄ := by
  set yv := expandMask p (bv rho.val) kappa.val with hyv
  set yHat := yHatOf yv with hyHat
  have hγ' : γ = 95232 ∨ γ = 261888 := hγv.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hL7 : L.val ≤ 7 := by omega
  have hscl : scratch.val.length = scratch.length := rfl
  unfold mid.mldsa.attempt
  simp only [hK, hL, bind_ok]
  step as ⟨kl, hkl⟩
  step as ⟨s, back, hs, hsl, hback⟩
  have hyl : yv.length = L.val := by rw [hyv]; simp [expandMask, hpl]
  step with expand_mask_spec havx h P L bits ZP hL ⟨by omega, hL7⟩ hbits hbv hZ hZP rho kappa hk s hsl p hpl hpγ1
    as ⟨y', hy'l, hy'⟩
  have hb1 : (back y').val = y'.val ++ scratch.val.drop L.val := by
    rw [hback, setSlice!_split _ _ _ (by rw [show y'.val.length = y'.length from rfl, hy'l, hscl, hsc]; omega),
      List.take_zero, List.nil_append, Nat.zero_add, show y'.val.length = y'.length from rfl, hy'l]
  have hb1l : (back y').length = scratch.length := by
    rw [show (back y').length = (back y').val.length from rfl, hb1, List.length_append, List.length_drop,
      show y'.val.length = y'.length from rfl, hy'l, hscl, hsc]
    omega
  have hb1get : ∀ m < L.val, (back y').val[m]! = y'.val[m]! := fun m hm => by
    rw [hb1, append_get_left _ _ _ (by rw [show y'.val.length = y'.length from rfl, hy'l]; exact hm)]
  have hyb : ∀ m < L.val, ∀ j < 256, |(yv[m]!)[j]!| ≤ 2 ^ bits.val := fun m hm j hj => by
    rw [hyv, expandMask, list_map_get _ _ _ (by simp [hpl]; exact hm)]
    rw [getElem!_pos (List.range p.ℓ) m (by simp [hpl]; exact hm), List.getElem_range]
    have hb := bitUnpack_bound (H (bv rho.val ++ integerToBytes (kappa.val + m) 2)
      (32 * (1 + bitlen (p.γ₁ - 1)))) (p.γ₁ - 1) p.γ₁ j hj
    rw [hpγ1] at hb ⊢
    have hbl : bitlen (2 ^ bits.val - 1 + 2 ^ bits.val) = bits.val + 1 := by
      rcases hbv with h | h <;> rw [h] <;> decide
    rw [hbl] at hb
    have : (2 : ℤ) ^ (bits.val + 1) = 2 * 2 ^ bits.val := by ring
    rw [abs_le]
    push_cast at hb
    constructor <;> omega
  have hy2 : ∀ m < L.val, ∀ j < 256, (((back y').val[m]!).val[j]!).val = (yv[m]!)[j]! := fun m hm j hj => by
    rw [hb1get m hm, hy' m hm j hj]
  have hp19 : (2 : ℤ) ^ bits.val ≤ 2 ^ 19 := pow_le_pow_right₀ (by norm_num) (by omega)
  step with ntt_y_spec havx L (back y') (by rw [hb1l, hsc]; omega) (fun m hm j hj => by
      rw [hy2 m hm j hj]; exact le_trans (hyb m hm j hj) (le_trans hp19 (by norm_num))) as
    ⟨sc2, hsc2l, hsc2lo, hsc2hi⟩
  step as ⟨i2L, hi2L⟩
  step with core.slice.Slice.split_at_mut.spec sc2 i2L (by rw [hsc2l, hb1l, hsc, hi2L]; omega)
    as ⟨y, w, sback, hyl', hwl, hyv', hwv, hsback⟩
  step with core.slice.Slice.split_at_mut.spec w K (by rw [hwl, hsc2l, hb1l, hsc, hi2L]; omega)
    as ⟨w0, w1, wback, hw0l, hw1l, hw0v, hw1v, hwback⟩
  have hyHl : yHat.length = L.val := by simp [hyHat, yHatOf, hyl]
  have hyHget : ∀ m < L.val, yHat[m]! = ntt (toRq (yv[m]!)) := fun m hm => by
    rw [hyHat, yHatOf, list_map_get _ _ _ (by rw [hyl]; exact hm)]
  have hyget : ∀ m < 2 * L.val, y.val[m]! = sc2.val[m]! := fun m hm => by
    rw [hyv', hi2L, take_get _ _ _ (by omega)]
  have hyhat : ∀ m < L.val, nttPoly (y.val[L.val + m]!) = yHat[m]! ∧
      ∀ j < 256, |((y.val[L.val + m]!).val[j]!).val| ≤ 75423752 := fun m hm => by
    rw [hyget _ (by omega), (hsc2hi m hm).1, hyHget m hm, toPoly_toRq _ _ (hy2 m hm)]
    exact ⟨rfl, (hsc2hi m hm).2⟩
  have hylo : ∀ m < L.val, ∀ j < 256, ((y.val[m]!).val[j]!).val = (yv[m]!)[j]! ∧ |(yv[m]!)[j]!| ≤ 2 ^ 19 :=
    fun m hm j hj => by
      rw [hyget _ (by omega), hsc2lo m hm, hy2 m hm j hj]
      exact ⟨rfl, le_trans (hyb m hm j hj) hp19⟩
  have hwK : w.length = 2 * K.val := by rw [hwl, hsc2l, hb1l, hsc, hi2L]; omega
  step with w_rows_spec havx P K L W1P G2 γ Bw hW1P hG2 hγ hγv hLv hKv hKW expanded (by omega) Ahat hAl hA
    y (by rw [hyl', hi2L]) yHat hyHl hyhat w0 w1 hw0l (by rw [hw1l, hwK]; omega) _
    as ⟨w01, w11, wp1, hw01l, hw11l, hwrow, hwp⟩
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  simp only [lift, bind_ok]
  step with sponge_absorb_spec h (by decide) sp [] hsp mu.to_slice as ⟨sp1, hsp1⟩
  simp only [hW1P, bind_ok]
  have hUm : 4096 ≤ Usize.max := by scalar_tac
  have hKWm : K.val * W1P.val ≤ Usize.max := le_trans hKW (by omega)
  step as ⟨i2, hi2⟩
  have hwpl : i2.val ≤ wp1.to_slice.length := by rw [hi2]; simp; omega
  step as ⟨s3, hs3, hs3l⟩
  step with sponge_absorb_spec h (by decide) sp1 _ hsp1 s3 as ⟨sp2, hsp2⟩
  step with shake_new_spec (by decide) sp2 _ hsp2 as ⟨xof, hxof⟩
  simp only [hCT, bind_ok]
  step as ⟨s5, back5, hs5, hs5l, hback5⟩
  step with shake_read_spec h (by decide) xof _ 0 hxof s5 as ⟨xof1, s6, hs6l, hs6, hxof1⟩
  simp only [public_slice_eq, bind_ok, Std.Array.to_slice_mut]
  have hs6v : s6.val.length = CT.val := by rw [show s6.val.length = s6.length from rfl, hs6l, hs5l]
  have hb5 : (back5 s6).val.take CT.val = s6.val := by
    have e := take_setSlice! (Array.repeat 64#usize 0#u8).val s6.val 0 (by simp; omega)
    rw [Nat.zero_add, hs6v] at e
    rw [hback5, e]
    simp
  have hfs : ((back5 s6).from_slice (back5 s6).to_slice).val = (back5 s6).val := by
    rw [Std.Array.from_slice_val _ _ (by simp), Std.Array.val_to_slice]
  have hfsl : CT.val ≤ ((back5 s6).from_slice (back5 s6).to_slice).to_slice.length := by
    simp; omega
  step as ⟨s9, hs9, hs9l⟩
  have hs9v : s9.val = s6.val := by
    rw [hs9, Std.Array.val_to_slice, hfs, List.slice, List.drop_zero, Nat.sub_zero, hb5]
  have hct : bv s9.val = shake256 (bv mu.val ++ w1Bytes γ Bw K.val Ahat yHat) CT.val := by
    have hs3v : bv s3.val = bv (wp1.val.take (K.val * W1P.val)) := by
      rw [hs3, Std.Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero, hi2]
    rw [hs9v, hs6, List.drop_zero, Nat.zero_add, hs5l, List.nil_append, hs3v, hwp, Std.Array.val_to_slice]
    rfl
  step with sample_in_ball_spec h P TAU hT hTv s9 bound c (by rw [hct]; exact hc) as ⟨cr, hcr⟩
  have hcb := sampleInBall_bound _ _ _ c hc
  step with mldsa_ntt_spec havx cr (fun k hk => by rw [hcr k hk]; exact le_trans (hcb k hk) (by norm_num))
    as ⟨a1, ha1, ha1b⟩
  rw [toPoly_toRq cr c hcr] at ha1
  have hB0 : 0 ≤ B.val := by rw [hBη]; positivity
  have hkl' : kl.val = K.val * L.val := hkl
  have hKL56 : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv hL7 |>.trans (by norm_num)
  have hsigZ : CT.val + ZP.val * L.val ≤ sig.length := by rw [hsig, Nat.mul_comm]; omega
  step with z_rows_spec havx P CT kl L ZP G B bits hZ hG hB hbits hbv hZP hGv ⟨hB0, hBv⟩ expanded
    (by rw [hkl']; omega) (by rw [hkl']; omega) s1Hat (by rw [hkl']; exact hS1) y (by rw [hyl', hi2L]; omega) yv
    hylo a1 (ntt (toRq c)) ha1 ha1b sig hsigZ low.generic.mldsa_poly.MldsaPoly.ZERO
    as ⟨sig1, tmp, acc, hsig1l, hacc, hsig1⟩
  have hscr : ∀ wa : Slice Coeffs, wa.length = K.val →
      (sback (y, wback (wa, w11))).length = scratch.length := fun wa hwa => by
    have h1 := (hwback wa w11 hwa (by rw [hw11l, hwK]; omega)).2
    rw [(hsback y (wback (wa, w11)) hyl' (by rw [h1, hwl])).2, hsc2l, hb1l]
  split
  · rename_i hacct
    subst hacct
    have hβ : ((TAU.val * η : ℕ) : ℤ) = B.val := by rw [hBη]; push_cast; ring
    have hβv : TAU.val * η ≤ 1000 := by have := hBv; rw [hBη] at this; exact_mod_cast this
    have hcs : ∀ i < K.val, ∀ j < 256, ∃ e : ℤ, (csRow (ntt (toRq c)) (s2Hat[i]!))[j]! = ofInt e ∧
        |e| ≤ ((TAU.val * η : ℕ) : ℤ) := fun i hi j hj => by
      obtain ⟨h1, h2⟩ := cs_bound TAU.val bound hTv _ c (s2[i]!) η hc (hs2 i hi).2 j hj
      exact ⟨negmul c (s2[i]!) j, by rw [csRow, (hs2 i hi).1]; exact h1, by push_cast; exact h2⟩
    step with r_rows_spec havx P K L kl G2 B γ (TAU.val * η) hG2 hB hγ hβ hγ' hβv expanded (by rw [hkl']; omega)
      (by rw [hkl']; omega) s2Hat t0Hat (by rw [hkl']; exact hS2) (by rw [hkl']; exact hT0) a1 (ntt (toRq c))
      ha1 ha1b hcs (fun i => wRow (Ahat[i]!) yHat) w01 hw01l (fun i hi j hj => (hwrow i hi j hj).1) tmp
      as ⟨w02, acc1, hw02l, hacc1, hhint⟩
    split
    · rename_i hacc1t
      have hH := hhint hacc1t
      have hZPv : ZP.val ≤ 640 := by omega
      have hLZ := Nat.mul_le_mul hL7 hZPv
      step with pack_hints_spec P K L ZP CT OM G2 γ hK hL hZ hCT hO hG2 hγ hKv (by omega) sig1
        (by rw [hsig1l, hsig]) w02 w11 (le_of_eq hw02l.symm) (le_of_eq hw11l.symm)
        (hintOf γ Ahat yHat (ntt (toRq c)) s2Hat t0Hat)
        (fun i hi j hj => (hH i hi j hj).trans (by rw [(hwrow i hi j hj).2]))
        as ⟨b, sig2, hb, hsig2l, hsig2t, hsig2h⟩
      split
      · rename_i hbt
        have hsig2l' : CT.val ≤ sig2.length := by rw [hsig2l, hsig1l, hsig]; omega
        step as ⟨s10, back10, hs10, hs10l, hback10⟩
        step as ⟨s11, hs11, hs11l⟩
        have hlen : s10.length = s11.length := by rw [hs10l, hs11l]
        step as ⟨s12, hs12⟩
        have hs11v : s11.val = s6.val := by
          rw [hs11, Std.Array.val_to_slice, hfs, List.slice, List.drop_zero, Nat.sub_zero, hb5]
        have hZl : ∀ m, (zBytes (ntt (toRq c)) s1Hat yv bits.val m).length = ZP.val := fun m => by
          rw [zBytes, rind.spec.mldsa.bitPack_length, hZP]
          rcases hbv with h | h <;> rw [h] <;> decide
        have hbytes := sig_bytes sig.val sig1.val sig2.val s11.val CT.val (L.val * ZP.val) _ _
          (by rw [show s11.val.length = s11.length from rfl, hs11l])
          (by rw [show sig.val.length = sig.length from rfl, hsig]; omega)
          (by rw [show sig2.val.length = sig2.length from rfl, hsig2l, hsig1l, hsig]; omega)
          (by rw [Nat.mul_comm L.val ZP.val]; exact hsig1 rfl)
          (by rw [length_flatMap_range _ ZP.val L.val (fun j _ => hZl j), Nat.mul_comm]) hsig2t (hsig2h hbt)
        have hlo := (hacc1.mp hacc1t).1
        rw [hβ] at hlo
        refine ⟨hscr w02 hw02l, ?_, iff_of_true trivial ⟨hacc.mp rfl, hlo, (hacc1.mp hacc1t).2,
          hb.mp hbt⟩, fun _ => ?_⟩
        · rw [show (back10 s12).length = (back10 s12).val.length from rfl, hback10, List.length_setSlice!,
            show sig2.val.length = sig2.length from rfl, hsig2l, hsig1l]
        · rw [hback10, hs12, hbytes, hs11v, ← hs9v, hct]
      · rename_i hbt
        simp only [WP.spec_ok]
        exact ⟨hscr w02 hw02l, hsig2l.trans hsig1l,
          ⟨fun h => absurd h (by simp), fun h => absurd (hb.mpr h.2.2.2) hbt⟩, fun h => absurd h (by simp)⟩
    · rename_i hacc1t
      simp only [WP.spec_ok]
      exact ⟨hscr w02 hw02l, hsig1l,
        ⟨fun h => absurd h (by simp), fun h => absurd (hacc1.mpr ⟨by rw [hβ]; exact h.2.1, h.2.2.1⟩) hacc1t⟩, fun h => absurd h (by simp)⟩
  · rename_i hacct
    simp only [WP.spec_ok]
    exact ⟨hscr w01 hw01l, hsig1l,
      ⟨fun h => absurd h (by simp), fun h => absurd (hacc.mpr h.1) hacct⟩, fun h => absurd h (by simp)⟩

set_option maxHeartbeats 8000000 in
/-- One attempt does not return when its `SampleInBall` finishes within no
bound. -/
theorem attempt_diverges (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 : I32) (bits : U32)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hW1P : P.W1_PACKED = ok W1P) (hG2 : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hbits : P.GAMMA1_BITS = ok bits) (γ Bw : ℕ) (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ Bw = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ Bw = 15))
    (hbv : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1))
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256)
    (p : Params) (hpl : p.ℓ = L.val) (hpγ1 : p.γ₁ = 2 ^ bits.val)
    (expanded : Slice Coeffs) (hel : K.val * L.val + L.val + K.val + K.val ≤ expanded.length)
    (Ahat : List (List Poly)) (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val)
    (hA : ∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((expanded.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ))
    (mu rho : Std.Array U8 64#usize) (kappa : U16) (hk : kappa.val + L.val ≤ 2 ^ 16)
    (scratch : Slice Coeffs) (hsc : scratch.length = 2 * L.val + 2 * K.val)
    (sig : Slice U8) (hsig : sig.length = CT.val + L.val * ZP.val + OM.val + K.val)
    (hno : ∀ bound c, sampleInBall TAU.val bound (shake256 (bv mu.val ++
      w1Bytes γ Bw K.val Ahat (yHatOf (expandMask p (bv rho.val) kappa.val))) CT.val) ≠ some c) :
    mid.mldsa.attempt P expanded mu rho kappa scratch sig ⦃ _ => False ⦄div := by
  set yv := expandMask p (bv rho.val) kappa.val with hyv
  set yHat := yHatOf yv with hyHat
  have hγ' : γ = 95232 ∨ γ = 261888 := hγv.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hL7 : L.val ≤ 7 := by omega
  have hscl : scratch.val.length = scratch.length := rfl
  unfold mid.mldsa.attempt
  simp only [hK, hL, bind_ok]
  step as ⟨kl, hkl⟩
  step as ⟨s, back, hs, hsl, hback⟩
  have hyl : yv.length = L.val := by rw [hyv]; simp [expandMask, hpl]
  step with expand_mask_spec havx h P L bits ZP hL ⟨by omega, hL7⟩ hbits hbv hZ hZP rho kappa hk s hsl p hpl hpγ1
    as ⟨y', hy'l, hy'⟩
  have hb1 : (back y').val = y'.val ++ scratch.val.drop L.val := by
    rw [hback, setSlice!_split _ _ _ (by rw [show y'.val.length = y'.length from rfl, hy'l, hscl, hsc]; omega),
      List.take_zero, List.nil_append, Nat.zero_add, show y'.val.length = y'.length from rfl, hy'l]
  have hb1l : (back y').length = scratch.length := by
    rw [show (back y').length = (back y').val.length from rfl, hb1, List.length_append, List.length_drop,
      show y'.val.length = y'.length from rfl, hy'l, hscl, hsc]
    omega
  have hb1get : ∀ m < L.val, (back y').val[m]! = y'.val[m]! := fun m hm => by
    rw [hb1, append_get_left _ _ _ (by rw [show y'.val.length = y'.length from rfl, hy'l]; exact hm)]
  have hyb : ∀ m < L.val, ∀ j < 256, |(yv[m]!)[j]!| ≤ 2 ^ bits.val := fun m hm j hj => by
    rw [hyv, expandMask, list_map_get _ _ _ (by simp [hpl]; exact hm)]
    rw [getElem!_pos (List.range p.ℓ) m (by simp [hpl]; exact hm), List.getElem_range]
    have hb := bitUnpack_bound (H (bv rho.val ++ integerToBytes (kappa.val + m) 2)
      (32 * (1 + bitlen (p.γ₁ - 1)))) (p.γ₁ - 1) p.γ₁ j hj
    rw [hpγ1] at hb ⊢
    have hbl : bitlen (2 ^ bits.val - 1 + 2 ^ bits.val) = bits.val + 1 := by
      rcases hbv with h | h <;> rw [h] <;> decide
    rw [hbl] at hb
    have : (2 : ℤ) ^ (bits.val + 1) = 2 * 2 ^ bits.val := by ring
    rw [abs_le]
    push_cast at hb
    constructor <;> omega
  have hy2 : ∀ m < L.val, ∀ j < 256, (((back y').val[m]!).val[j]!).val = (yv[m]!)[j]! := fun m hm j hj => by
    rw [hb1get m hm, hy' m hm j hj]
  have hp19 : (2 : ℤ) ^ bits.val ≤ 2 ^ 19 := pow_le_pow_right₀ (by norm_num) (by omega)
  step with ntt_y_spec havx L (back y') (by rw [hb1l, hsc]; omega) (fun m hm j hj => by
      rw [hy2 m hm j hj]; exact le_trans (hyb m hm j hj) (le_trans hp19 (by norm_num))) as
    ⟨sc2, hsc2l, hsc2lo, hsc2hi⟩
  step as ⟨i2L, hi2L⟩
  step with core.slice.Slice.split_at_mut.spec sc2 i2L (by rw [hsc2l, hb1l, hsc, hi2L]; omega)
    as ⟨y, w, sback, hyl', hwl, hyv', hwv, hsback⟩
  step with core.slice.Slice.split_at_mut.spec w K (by rw [hwl, hsc2l, hb1l, hsc, hi2L]; omega)
    as ⟨w0, w1, wback, hw0l, hw1l, hw0v, hw1v, hwback⟩
  have hyHl : yHat.length = L.val := by simp [hyHat, yHatOf, hyl]
  have hyHget : ∀ m < L.val, yHat[m]! = ntt (toRq (yv[m]!)) := fun m hm => by
    rw [hyHat, yHatOf, list_map_get _ _ _ (by rw [hyl]; exact hm)]
  have hyget : ∀ m < 2 * L.val, y.val[m]! = sc2.val[m]! := fun m hm => by
    rw [hyv', hi2L, take_get _ _ _ (by omega)]
  have hyhat : ∀ m < L.val, nttPoly (y.val[L.val + m]!) = yHat[m]! ∧
      ∀ j < 256, |((y.val[L.val + m]!).val[j]!).val| ≤ 75423752 := fun m hm => by
    rw [hyget _ (by omega), (hsc2hi m hm).1, hyHget m hm, toPoly_toRq _ _ (hy2 m hm)]
    exact ⟨rfl, (hsc2hi m hm).2⟩
  have hylo : ∀ m < L.val, ∀ j < 256, ((y.val[m]!).val[j]!).val = (yv[m]!)[j]! ∧ |(yv[m]!)[j]!| ≤ 2 ^ 19 :=
    fun m hm j hj => by
      rw [hyget _ (by omega), hsc2lo m hm, hy2 m hm j hj]
      exact ⟨rfl, le_trans (hyb m hm j hj) hp19⟩
  have hwK : w.length = 2 * K.val := by rw [hwl, hsc2l, hb1l, hsc, hi2L]; omega
  step with w_rows_spec havx P K L W1P G2 γ Bw hW1P hG2 hγ hγv hLv hKv hKW expanded (by omega) Ahat hAl hA
    y (by rw [hyl', hi2L]) yHat hyHl hyhat w0 w1 hw0l (by rw [hw1l, hwK]; omega) _
    as ⟨w01, w11, wp1, hw01l, hw11l, hwrow, hwp⟩
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  simp only [lift, bind_ok]
  step with sponge_absorb_spec h (by decide) sp [] hsp mu.to_slice as ⟨sp1, hsp1⟩
  simp only [hW1P, bind_ok]
  have hUm : 4096 ≤ Usize.max := by scalar_tac
  have hKWm : K.val * W1P.val ≤ Usize.max := le_trans hKW (by omega)
  step as ⟨i2, hi2⟩
  have hwpl : i2.val ≤ wp1.to_slice.length := by rw [hi2]; simp; omega
  step as ⟨s3, hs3, hs3l⟩
  step with sponge_absorb_spec h (by decide) sp1 _ hsp1 s3 as ⟨sp2, hsp2⟩
  step with shake_new_spec (by decide) sp2 _ hsp2 as ⟨xof, hxof⟩
  simp only [hCT, bind_ok]
  step as ⟨s5, back5, hs5, hs5l, hback5⟩
  step with shake_read_spec h (by decide) xof _ 0 hxof s5 as ⟨xof1, s6, hs6l, hs6, hxof1⟩
  simp only [public_slice_eq, bind_ok, Std.Array.to_slice_mut]
  have hs6v : s6.val.length = CT.val := by rw [show s6.val.length = s6.length from rfl, hs6l, hs5l]
  have hb5 : (back5 s6).val.take CT.val = s6.val := by
    have e := take_setSlice! (Array.repeat 64#usize 0#u8).val s6.val 0 (by simp; omega)
    rw [Nat.zero_add, hs6v] at e
    rw [hback5, e]
    simp
  have hfs : ((back5 s6).from_slice (back5 s6).to_slice).val = (back5 s6).val := by
    rw [Std.Array.from_slice_val _ _ (by simp), Std.Array.val_to_slice]
  have hfsl : CT.val ≤ ((back5 s6).from_slice (back5 s6).to_slice).to_slice.length := by
    simp; omega
  step as ⟨s9, hs9, hs9l⟩
  have hs9v : s9.val = s6.val := by
    rw [hs9, Std.Array.val_to_slice, hfs, List.slice, List.drop_zero, Nat.sub_zero, hb5]
  have hct : bv s9.val = shake256 (bv mu.val ++ w1Bytes γ Bw K.val Ahat yHat) CT.val := by
    have hs3v : bv s3.val = bv (wp1.val.take (K.val * W1P.val)) := by
      rw [hs3, Std.Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero, hi2]
    rw [hs9v, hs6, List.drop_zero, Nat.zero_add, hs5l, List.nil_append, hs3v, hwp, Std.Array.val_to_slice]
    rfl
  refine WP.dspec_bind (sample_in_ball_dspec h P TAU hT hTv s9) fun cr hcr => ?_
  obtain ⟨bound, c, hc, -⟩ := hcr
  exact absurd (by rw [← hct]; exact hc) (hno bound c)

end MlDsaSign

end rind.x86_64
