module
public import Rind.X86_64.MlDsaKeyPack
@[expose] public section

/-!
# ML-DSA's `t = NTT⁻¹(Â ŝ₁) + s₂`, rounded and packed, on x86_64

`compute_t_spec`: `mid::mldsa::compute_t` writes each row of FIPS 204's
`t = NTT⁻¹(Â ∘ ŝ₁) + s₂` (Algorithm 6, lines 5 and 6), split by `Power2Round`,
as `t₁`'s packed rows (`t1Bytes`), `t₀`'s packed rows (`t0Bytes`), and `t₀`'s
coefficients, which signing's secret key keeps in the NTT domain.
-/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaComputeT

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaW1 MlDsaVerify MlDsaKeyPack
open Fin.CommRing rind.spec.s2n.mldsa

theorem setSlice!_split {α : Type} (s s' : List α) (i : Nat) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_length]

theorem length_flatMap_range {β : Type} (G : ℕ → List β) (len : ℕ) :
    ∀ i, (∀ j < i, (G j).length = len) → ((List.range i).flatMap G).length = len * i
  | 0, _ => by simp
  | i + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      length_flatMap_range G len i (fun j hj => h j (by omega))]
    simp [h i (by omega), Nat.mul_succ]

/-- Writing chunk `i` of `len` elements, after the first `i` chunks, extends
them by one. -/
theorem chunk_step {α β : Type} (f : α → β) (L L0 X : List α) (G : ℕ → List β) (len i : ℕ)
    (hL : L.map f = (List.range i).flatMap G ++ (L0.drop (len * i)).map f)
    (hG : ∀ j < i, (G j).length = len) (hX : X.map f = G i) (hXl : X.length = len)
    (h : len * (i + 1) ≤ L0.length) (hLl : L.length = L0.length) :
    (L.setSlice! (len * i) X).map f = (List.range (i + 1)).flatMap G ++ (L0.drop (len * (i + 1))).map f := by
  have hA := length_flatMap_range G len i hG
  rw [Nat.mul_succ] at h
  rw [setSlice!_split _ _ _ (by rw [hXl, hLl]; exact h), List.map_append, List.map_append, List.map_take,
    List.map_drop, hL, List.take_left' hA, show len * i + X.length = ((List.range i).flatMap G).length + X.length by
      rw [hA], List.drop_append, ← List.map_drop, List.drop_drop, hX, List.range_succ, List.flatMap_append, hXl]
  simp [Nat.mul_succ, Nat.add_comm]

/-- Row `i` of `t = NTT⁻¹(Â ŝ₁) + s₂`, from row `i` of `Â`, `ŝ₁`, and `s₂[i]`. -/
def tRow (Arow s1Hat : List Poly) (s2i : IPoly) : Poly :=
  add (nttInv ((List.zipWith multiplyNTT Arow s1Hat).foldl add zero)) (toRq s2i)

theorem accRow_get (Arow zHat : List Poly) (hl : Arow.length = zHat.length) (j : ℕ) (hj : j < 256) :
    ((List.zipWith multiplyNTT Arow zHat).foldl add zero)[j]! =
      ∑ m ∈ Finset.range Arow.length, ((Arow[m]!)[j]! : Zq) * (zHat[m]!)[j]! := by
  rw [foldl_add_get j hj, zero_get j hj, zero_add, List.map_zipWith]
  simp only [multiplyNTT]
  rw [sum_zipWith_range _ _ _ hl]
  exact Finset.sum_congr rfl fun m _ => zipWith_get _ _ _ j hj

/-- One row of `t`, after `caddq`, as the routines' Montgomery factors cancel. -/
theorem t_row_eq (s s1 : Slice Coeffs) (s2 a2 a5 t1 a6 a7 : Coeffs) (Arow s1Hat : List Poly) (s2i : IPoly)
    (hl : Arow.length = s.length) (hsl : s1Hat.length = s.length)
    (hA : ∀ m < s.length, ∀ j < 256, (nttPoly (s.val[m]!))[j]! = (Arow[m]!)[j]!)
    (hS : ∀ m < s.length, ∀ j < 256, (nttPoly (s1.val[m]!))[j]! = (s1Hat[m]!)[j]!)
    (h2 : ∀ j < 256, (a2.val[j]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range s.length,
      ((s.val[k]!).val[j]!).val * ((s1.val[k]!).val[j]!).val [ZMOD 8380417])
    (h5 : ∀ j < 256, (toPoly a5)[j]! = (2 : Zq) ^ 32 * (nttInv (nttPoly a2))[j]!)
    (ht : ∀ j < 256, (t1.val[j]!).val = (a5.val[j]!).val + (s2.val[j]!).val)
    (hs2 : ∀ j < 256, (s2.val[j]!).val = s2i[j]!)
    (h6 : ∀ j < 256, (a6.val[j]!).val ≡ (t1.val[j]!).val [ZMOD 8380417])
    (h7 : ∀ j < 256, (a7.val[j]!).val = (a6.val[j]!).val % 8380417) :
    ∀ j < 256, (toPoly a7)[j]! = (tRow Arow s1Hat s2i)[j]! := by
  intro j hj
  have e7 : (toPoly a7)[j]! = (toPoly t1)[j]! := by
    rw [toPoly_get _ _ hj, toPoly_get _ _ hj, h7 j hj]
    exact ofInt_of_modEq ((Int.mod_modEq _ _).trans (h6 j hj))
  have et : (toPoly t1)[j]! = (toPoly a5)[j]! + ofInt (s2i[j]!) := by
    rw [toPoly_get _ _ hj, toPoly_get _ _ hj, ht j hj, hs2 j hj, ofInt_eq_cast, ofInt_eq_cast, ofInt_eq_cast]
    push_cast
    rfl
  rw [e7, et, h5 j hj, tRow, add, zipWith_get _ _ _ j hj, toRq, map_get _ _ _ hj]
  congr 1
  apply nttInv_scale _ _ _ j hj
  intro i hi
  simp only [Nat.cast_ofNat]
  rw [accRow_get _ _ (by rw [hl, hsl]) i hi, acc_zq _ _ _ i hi (h2 _ (layout_lt i hi)), hl]
  exact Finset.sum_congr rfl fun k hk => by
    rw [hA k (Finset.mem_range.1 hk) i hi, hS k (Finset.mem_range.1 hk) i hi]

/-- A coefficient in `[0, q)` is its residue's value. -/
theorem val_of_canonical (x : ℤ) (z : Zq) (h0 : 0 ≤ x) (hq : x < 8380417) (h : ofInt x = z) :
    x = (z.val : ℤ) := by
  subst h
  simp only [ofInt, Fin.val_ofNat]
  have hq' : ((q : ℕ) : ℤ) = 8380417 := rfl
  rw [Int.emod_eq_of_lt h0 (by rw [hq']; exact hq)]
  have : x.toNat < q := by have : q = 8380417 := rfl; omega
  rw [Nat.mod_eq_of_lt this]
  omega

theorem power2Round_bounds (z : Zq) : 0 ≤ (power2Round z).1 ∧ (power2Round z).1 < 1024 ∧
    -4095 ≤ (power2Round z).2 ∧ (power2Round z).2 ≤ 4096 := by
  rw [← power2Round_eq]
  have := z.isLt
  have hq : q = 8380417 := rfl
  dsimp only
  omega

/-- The packed rows of `t₁` and `t₀`, for `t`'s rows `T`. -/
def t1Bytes (T : ℕ → Poly) (k : ℕ) : List Byte :=
  (List.range k).flatMap fun i => simpleBitPack ((T i).map fun c => (power2Round c).1.toNat) t1Max

def t0Bytes (T : ℕ → Poly) (k : ℕ) : List Byte :=
  (List.range k).flatMap fun i => bitPack ((T i).map fun c => (power2Round c).2) (2 ^ (d - 1) - 1) (2 ^ (d - 1))

set_option maxHeartbeats 1000000 in
theorem compute_t_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7)
    (polys : Slice Coeffs) (hpl : polys.length = K.val * L.val + L.val + K.val)
    (Ahat : List (List Poly)) (s1Hat : List Poly) (s2 : List IPoly)
    (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val) (hs1l : s1Hat.length = L.val)
    (hA : ∀ i < K.val, ∀ j < L.val, ∀ c < 256, (nttPoly (polys.val[i * L.val + j]!))[c]! = ((Ahat[i]!)[j]!)[c]! ∧
      |((polys.val[i * L.val + j]!).val[c]!).val| ≤ 8380416)
    (hS1 : ∀ j < L.val, ∀ c < 256, (nttPoly (polys.val[K.val * L.val + j]!))[c]! = (s1Hat[j]!)[c]! ∧
      |((polys.val[K.val * L.val + j]!).val[c]!).val| ≤ 75423752)
    (hS2 : ∀ i < K.val, ∀ c < 256, ((polys.val[K.val * L.val + L.val + i]!).val[c]!).val = (s2[i]!)[c]! ∧
      |(s2[i]!)[c]!| ≤ 15)
    (t1p : Slice U8) (ht1p : t1p.length = 320 * K.val) (t0 : Slice Coeffs) (ht0 : t0.length = K.val)
    (t0p : Slice U8) (ht0p : t0p.length = 416 * K.val) :
    mid.mldsa.compute_t P polys t1p t0 t0p ⦃ r =>
      bv r.1.val = t1Bytes (fun i => tRow (Ahat[i]!) s1Hat (s2[i]!)) K.val ∧
      bv r.2.2.val = t0Bytes (fun i => tRow (Ahat[i]!) s1Hat (s2[i]!)) K.val ∧
      r.2.1.length = K.val ∧ ∀ i < K.val, ∀ c < 256,
        ((r.2.1.val[i]!).val[c]!).val = (power2Round ((tRow (Ahat[i]!) s1Hat (s2[i]!))[c]!)).2 ⦄ := by
  set T : ℕ → Poly := fun i => tRow (Ahat[i]!) s1Hat (s2[i]!) with hT
  unfold mid.mldsa.compute_t mid.mldsa.compute_t_loop
  simp only [hK, hL, bind_ok]
  step as ⟨kl, hkl⟩
  step as ⟨kl1, hkl1⟩
  step as ⟨s1h, hs1h, hs1hl⟩
  have hpl' : polys.val.length = K.val * L.val + L.val + K.val := hpl
  set F1 : ℕ → List Byte := fun i => simpleBitPack ((T i).map fun c => (power2Round c).1.toNat) t1Max with hF1
  set F0 : ℕ → List Byte := fun i =>
    bitPack ((T i).map fun c => (power2Round c).2) (2 ^ (d - 1) - 1) (2 ^ (d - 1)) with hF0
  apply WP.spec_mono (range_loop' (σ := Slice U8 × Slice Coeffs × Slice U8) K.val
    (fun n g => g.1.length = 320 * K.val ∧ bv g.1.val = (List.range n).flatMap F1 ++ bv (t1p.val.drop (320 * n)) ∧
      g.2.2.length = 416 * K.val ∧ bv g.2.2.val = (List.range n).flatMap F0 ++ bv (t0p.val.drop (416 * n)) ∧
      g.2.1.length = K.val ∧ ∀ i < n, ∀ c < 256, ((g.2.1.val[i]!).val[c]!).val = (power2Round ((T i)[c]!)).2)
    (fun g => g.1.length = 320 * K.val ∧ bv g.1.val = (List.range K.val).flatMap F1 ++ bv (t1p.val.drop (320 * K.val)) ∧
      g.2.2.length = 416 * K.val ∧ bv g.2.2.val = (List.range K.val).flatMap F0 ++ bv (t0p.val.drop (416 * K.val)) ∧
      g.2.1.length = K.val ∧ ∀ i < K.val, ∀ c < 256, ((g.2.1.val[i]!).val[c]!).val = (power2Round ((T i)[c]!)).2)
    _ ?_ { start := 0#usize, «end» := K } (t1p, t0, t0p) rfl (by simp)
    ⟨ht1p, by simp, ht0p, by simp, ht0, fun i hi => by simp at hi⟩)
  · rintro ⟨r1, r2, r3⟩ ⟨h1l, h1, h3l, h3, h2l, h2⟩
    have e1 : t1p.val.drop (320 * K.val) = [] := List.drop_of_length_le (by rw [show t1p.val.length = t1p.length from rfl, ht1p])
    have e3 : t0p.val.drop (416 * K.val) = [] := List.drop_of_length_le (by rw [show t0p.val.length = t0p.length from rfl, ht0p])
    rw [e1] at h1
    rw [e3] at h3
    simp only [bv, List.map_nil, List.append_nil] at h1 h3
    exact ⟨by simp only [bv]; rw [h1]; rfl, by simp only [bv]; rw [h3]; rfl, h2l, h2⟩
  rintro it ⟨g1, g2, g3⟩ he' hs' ⟨h1l, h1, h3l, h3, h2l, h2⟩
  unfold mid.mldsa.compute_t_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < K.val := by omega
    have hg2 : g2.val.length = K.val := h2l
    have hLb : L.val ≤ 7 := by omega
    have hiL : it.start.val * L.val ≤ 56 := Nat.mul_le_mul (show it.start.val ≤ 8 by omega) hLb
    have hiL1 : (it.start.val + 1) * L.val ≤ K.val * L.val := Nat.mul_le_mul_right _ (by omega)
    have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv hLb |>.trans (by norm_num)
    step as ⟨t, back, ht, hback⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s, hs, hsl⟩
    have hsl' : s.length = L.val := by
      rw [hsl, hi3, hi2, hi1, Nat.add_mul, Nat.one_mul]; omega
    have hs1hl' : s1h.length = L.val := by rw [hs1hl, hkl1, hkl]; omega
    have hsget : ∀ m < L.val, s.val[m]! = polys.val[it.start.val * L.val + m]! := by
      intro m hm
      rw [hs, List.getElem!_slice _ _ _ _ ⟨by rw [hpl', hi3, hi2]; nlinarith, by
        rw [hi1, hi3, hi2, Nat.add_mul, Nat.one_mul]; omega⟩, hi1]
    have hs1get : ∀ m < L.val, s1h.val[m]! = polys.val[K.val * L.val + m]! := by
      intro m hm
      rw [hs1h, List.getElem!_slice _ _ _ _ ⟨by rw [hpl', hkl1, hkl]; omega, by rw [hkl1, hkl]; omega⟩, hkl]
    step with pointwiseAcc_spec havx t s s1h (by rw [hsl', hs1hl']) (by rw [hsl']; exact hLv)
      (fun k hk j hj => by rw [hsl'] at hk; rw [hsget k hk]; exact (hA _ hi k hk j hj).2)
      (fun k hk j hj => by rw [hs1hl'] at hk; rw [hs1get k hk]; exact (hS1 k hk j hj).2) as ⟨a, ha⟩
    step with mldsa_intt_spec havx a (fun j hj => (ha j hj).2) as ⟨a1, ha1, ha1b⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨mp, hmp⟩
    have hmpv : mp = polys.val[K.val * L.val + L.val + it.start.val]! := by
      rw [hmp, ← getElem!_pos polys.val _ (by rw [hpl', hi6, hi5, hi4]; omega), hi6, hi5, hi4]
    have hmpb : ∀ j < 256, (mp.val[j]!).val = (s2[it.start.val]!)[j]! ∧ |(s2[it.start.val]!)[j]!| ≤ 15 := by
      intro j hj; rw [hmpv]; exact hS2 _ hi j hj
    step with add_spec a1 mp (fun j hj => ha1b j hj)
      (fun j hj => by rw [(hmpb j hj).1]; exact le_trans (hmpb j hj).2 (by norm_num)) as ⟨t1, ht1⟩
    step with mldsa_reduce_spec havx t1 (fun j hj => by
      rw [ht1 j hj, show ((2 : ℤ) ^ 24) = 16777216 by norm_num]
      have h1 := abs_le.mp (ha1b j hj)
      have h2 := abs_le.mp (hmpb j hj).2
      have h3 := (hmpb j hj).1
      exact abs_le.mpr ⟨by omega, by omega⟩) as ⟨a2, ha2⟩
    step with mldsa_caddq_spec havx a2 (fun j hj => lt_of_le_of_lt (ha2 j hj).2 (by norm_num)) as ⟨a3, ha3⟩
    have hrow := t_row_eq s s1h mp a a1 t1 a2 a3 (Ahat[it.start.val]!) s1Hat (s2[it.start.val]!)
      (by rw [hsl', hAl _ hi]) (by rw [hsl', hs1l])
      (fun m hm j hj => by rw [hsl'] at hm; rw [hsget m hm]; exact (hA _ hi m hm j hj).1)
      (fun m hm j hj => by rw [hsl'] at hm; rw [← hs1hl'] at hm; rw [hs1get m (by omega)]; exact (hS1 m (by omega) j hj).1)
      (fun j hj => (ha j hj).1) ha1 ht1 (fun j hj => (hmpb j hj).1) (fun j hj => (ha2 j hj).1) ha3
    have hx : ∀ c < 256, (a3.val[c]!).val = (((T it.start.val)[c]!).val : ℤ) := by
      intro c hc
      have h0 : 0 ≤ (a3.val[c]!).val := by rw [ha3 c hc]; omega
      have hq : (a3.val[c]!).val < 8380417 := by rw [ha3 c hc]; omega
      exact val_of_canonical _ _ h0 hq (by rw [← toPoly_get _ _ hc, hrow c hc])
    step with power2round_spec a3 (fun c hc => by rw [hx c hc]; exact ⟨by omega, by
      have := ((T it.start.val)[c]!).isLt; have hq : q = 8380417 := rfl; omega⟩) as ⟨t11, t2, hp2⟩
    have hp1 : ∀ c < 256, (t11.val[c]!).val = (power2Round ((T it.start.val)[c]!)).1 := by
      intro c hc
      rw [(hp2 c hc).1, hx c hc, ← power2Round_eq]
    have hp0 : ∀ c < 256, (t2.val[c]!).val = (power2Round ((T it.start.val)[c]!)).2 := by
      intro c hc
      rw [(hp2 c hc).2, hx c hc, ← power2Round_eq]
    have t1p_eq : mid.mldsa.T1_PACKED = 320#usize := by unfold mid.mldsa.T1_PACKED; rfl
    have t0p_eq : mid.mldsa.T0_PACKED = 416#usize := by unfold mid.mldsa.T0_PACKED; rfl
    simp only [t1p_eq, t0p_eq]
    have hg1 : g1.val.length = 320 * K.val := h1l
    have hg3 : g3.val.length = 416 * K.val := h3l
    have ht1pl : t1p.val.length = 320 * K.val := ht1p
    have ht0pl : t0p.val.length = 416 * K.val := ht0p
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨s1, back1, hs1v, hs1l, hback1⟩
    set W1 : Vector ℕ 256 := (T it.start.val).map fun c => (power2Round c).1.toNat with hW1
    have hH1 : Holds t11 W1 10 := by
      intro j hj
      have hv := hp1 j hj
      have hb := power2Round_bounds ((T it.start.val)[j]!)
      refine ⟨?_, by rw [hW1, map_get _ _ _ hj]; omega⟩
      rw [i32_bv_of_nonneg _ (by rw [hv]; exact hb.1), hv, hW1, map_get _ _ _ hj]
    step with pack_t1_spec t11 W1 hH1 as ⟨a4, ha4⟩
    simp only [lift, bind_ok]
    step with core.slice.Slice.copy_from_slice.step_spec _ s1 a4.to_slice
      (by rw [hs1l, hi7, hi8, hi2]; simp [Slice.length]; omega) as ⟨s3, hs3⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨s4, back2, hs4v, hs4l, hback2⟩
    set W0 : Vector ℕ 256 := ((T it.start.val).map fun c => (power2Round c).2).map
      fun wi => (((2 ^ (d - 1) : ℕ) : ℤ) - wi).toNat with hW0
    have hH0 : ∀ j < 256, (t2.val[j]!).val = 4096 - ((W0[j]! : ℕ) : ℤ) ∧ W0[j]! < 2 ^ 13 := by
      intro j hj
      have hv := hp0 j hj
      have hb := power2Round_bounds ((T it.start.val)[j]!)
      rw [hW0, map_get _ _ _ hj, map_get _ _ _ hj, hv]
      have e : ((2 ^ (d - 1) : ℕ) : ℤ) = 4096 := rfl
      rw [e]
      omega
    step with pack_t0_spec t2 W0 hH0 as ⟨a5, ha5⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s4 a5.to_slice
      (by rw [hs4l, hi9, hi10, hi2]; simp [Slice.length]; omega) as ⟨s6, hs6⟩
    have hF1l : ∀ j, (F1 j).length = 320 := fun j => by
      rw [hF1]; simp only; rw [simpleBitPack_length, bitlen_t1Max]
    have hF0l : ∀ j, (F0 j).length = 416 := fun j => by
      rw [hF0]; simp only; rw [bitPack_eq, simpleBitPack_length]; decide +kernel
    have hX1 : s3.val.map (·.bv) = F1 it.start.val := by
      rw [hs3, Std.Array.val_to_slice, ha4]
    have hX0 : s6.val.map (·.bv) = F0 it.start.val := by
      rw [hs6, Std.Array.val_to_slice, ha5, hF0]
      simp only
      rw [bitPack_eq]
      rfl
    have hi7' : i7.val = 320 * it.start.val := by rw [hi7]; ring
    have hi9' : i9.val = 416 * it.start.val := by rw [hi9]; ring
    refine ⟨by rw [he1]; exact he', hst, hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hback1]; simp [Slice.length, Slice.setSlice!_length]; exact hg1
    · simp only [bv] at h1 ⊢
      rw [hback1, Slice.setSlice!_val, hi7', hst]
      exact chunk_step _ _ _ _ F1 320 it.start.val h1 (fun j _ => hF1l j) hX1
        (by rw [hs3, Std.Array.val_to_slice]; simp) (by rw [ht1pl]; nlinarith) (by rw [hg1, ht1pl])
    · rw [hback2]; simp [Slice.length, Slice.setSlice!_length]; exact hg3
    · simp only [bv] at h3 ⊢
      rw [hback2, Slice.setSlice!_val, hi9', hst]
      exact chunk_step _ _ _ _ F0 416 it.start.val h3 (fun j _ => hF0l j) hX0
        (by rw [hs6, Std.Array.val_to_slice]; simp) (by rw [ht0pl]; nlinarith) (by rw [hg3, ht0pl])
    · rw [hback]; simp [Slice.length]; exact hg2
    · intro i' hi' c hc
      rw [hst] at hi'
      rw [hback, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega)]
      by_cases hie : it.start.val = i'
      · subst hie
        rw [ite_eq_left rfl]
        exact hp0 c hc
      · rw [ite_eq_right hie]
        exact h2 i' (by omega) c hc
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = K.val := by omega
    rw [this] at h1 h3 h2
    exact ⟨h1l, h1, h3l, h3, h2l, h2⟩

end MlDsaComputeT

end rind.x86_64
