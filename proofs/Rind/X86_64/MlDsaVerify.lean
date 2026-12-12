module
public import Rind.X86_64.MlDsaExpand
public import Rind.X86_64.MlDsaHints
public import Rind.X86_64.MlDsaW1
public import Rind.X86_64.CtEqual
@[expose] public section

/-!
# ML-DSA's verification on x86_64

`verify_expanded` against FIPS 204's `ML-DSA.Verify_internal` (Algorithm 8)
from `μ` on: each row of `w'_Approx = NTT⁻¹(Â ẑ - ĉ t̂₁)`, through the
routines' Montgomery factors, which cancel, `UseHint`, `w1Encode`, and the
hash `c̃'` it compares with `c̃`.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaVerify

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaBall MlDsaExpand MlDsaHints MlDsaW1
open rind.spec.s2n.mldsa Fin.CommRing

/-! ## `sub` -/

/-- `sub` subtracts coefficientwise, for coefficients at most `q - 1` in
magnitude. -/
theorem sub_spec (a b : Coeffs) (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416)
    (hb : ∀ i < 256, |(b.val[i]!).val| ≤ 8380416) :
    mid.mldsa.sub a b ⦃ r => ∀ i < 256, (r.val[i]!).val = (a.val[i]!).val - (b.val[i]!).val ⦄ := by
  unfold mid.mldsa.sub mid.mldsa.sub_loop
  simp only [mid.mldsa.N]
  apply range_loop' (σ := Coeffs × Coeffs) 256
    (fun t (g : Coeffs × Coeffs) => g.2 = b ∧
      (∀ i < t, (g.1.val[i]!).val = (a.val[i]!).val - (b.val[i]!).val) ∧
      ∀ i, t ≤ i → g.1.val[i]! = a.val[i]!) _ _ _
    { start := 0#usize, «end» := 256#usize } (a, b) rfl (by simp)
    ⟨rfl, fun i hi => by simp at hi, fun _ _ => rfl⟩
  rintro it ⟨g, b'⟩ he' hs' ⟨rfl, hinv, hrest⟩
  simp only at hb hinv hrest
  unfold mid.mldsa.sub_loop.body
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
        rw [ite_eq_left rfl, i2_post, core.num.I32.wrapping_sub_val_eq, i_post, i1_post,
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

/-- A value of `i32`'s range, reduced as `i32` arithmetic wraps. -/
theorem bmod32 (v : ℤ) (h1 : -2147483648 ≤ v) (h2 : v < 2147483648) : v.bmod (2 ^ 32) = v :=
  Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

/-! ## A row of `w'_Approx`, in `R_q` -/

/-- Row `i` of `NTT⁻¹(Â ẑ - ĉ t̂₁)`, from row `i` of `Â`, `ẑ`, `ĉ`, and
`t̂₁[i]`. -/
def wApprox (Arow zHat : List Poly) (cHat t1i : Poly) : Poly :=
  nttInv (sub ((List.zipWith multiplyNTT Arow zHat).foldl add zero) (multiplyNTT cHat t1i))

theorem zipWith_get (f : Zq → Zq → Zq) (a b : Poly) (j : ℕ) (hj : j < 256) :
    (Vector.zipWith f a b)[j]! = f a[j]! b[j]! := by
  rw [getElem!_pos _ j hj, getElem!_pos a j hj, getElem!_pos b j hj]
  simp

theorem foldl_add_get (j : ℕ) (hj : j < 256) :
    ∀ (ps : List Poly) (acc : Poly), (ps.foldl add acc)[j]! = acc[j]! + (ps.map (·[j]!)).sum
  | [], acc => by simp
  | p :: ps, acc => by
    rw [List.foldl_cons, foldl_add_get j hj ps, add, zipWith_get _ _ _ j hj]
    simp [add_assoc]

theorem sum_zipWith_range {α β : Type} [Inhabited α] [Inhabited β] (f : α → β → Zq) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (List.zipWith f l1 l2).sum = ∑ m ∈ Finset.range l1.length, f l1[m]! l2[m]!
  | [], [], _ => by simp
  | x :: l1, y :: l2, h => by
    rw [List.zipWith_cons_cons, List.sum_cons, sum_zipWith_range f l1 l2 (by simpa using h),
      List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem zero_get (j : ℕ) (hj : j < 256) : zero[j]! = 0 := by
  rw [getElem!_pos _ j hj]
  simp [zero]

/-- Coefficient `j` of row `i` of `Â ẑ - ĉ t̂₁`. -/
theorem wHat_get (Arow zHat : List Poly) (cHat t1i : Poly) (hl : Arow.length = zHat.length)
    (j : ℕ) (hj : j < 256) :
    (sub ((List.zipWith multiplyNTT Arow zHat).foldl add zero) (multiplyNTT cHat t1i))[j]! =
      (∑ m ∈ Finset.range Arow.length, ((Arow[m]!)[j]! : Zq) * (zHat[m]!)[j]!) - cHat[j]! * t1i[j]! := by
  rw [sub, zipWith_get _ _ _ j hj, foldl_add_get j hj, zero_get j hj, zero_add, multiplyNTT,
    zipWith_get _ _ _ j hj, List.map_zipWith]
  simp only [multiplyNTT]
  rw [sum_zipWith_range _ _ _ hl]
  refine congrArg (· - _) (Finset.sum_congr rfl fun m _ => ?_)
  exact zipWith_get _ _ _ j hj

/-- `NTT⁻¹` of a polynomial `2 ^ -32` times another, times `2 ^ 32`, is
`NTT⁻¹` of the other. -/
theorem nttInv_scale (g w : Poly) (h : ∀ i < 256, (g[i]! : Zq) * 2 ^ 32 = w[i]!) (j : ℕ) (hj : j < 256) :
    (2 : Zq) ^ 32 * (nttInv g)[j]! = (nttInv w)[j]! := by
  rw [nttInv_get g j hj, nttInv_get w j hj, ← mul_assoc, mul_comm ((2 : Zq) ^ 32) 8347681, mul_assoc,
    Finset.mul_sum]
  refine congrArg (8347681 * ·) (Finset.sum_congr rfl fun i hi => ?_)
  rw [← h i (Finset.mem_range.1 hi)]
  ring

/-- The accumulated products, in `R_q`. -/
theorem acc_zq (out : Coeffs) (A Z : Slice Coeffs) (i : ℕ) (hi : i < 256)
    (h : (out.val[layout i]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range A.length,
      ((A.val[k]!).val[layout i]!).val * ((Z.val[k]!).val[layout i]!).val [ZMOD 8380417]) :
    (nttPoly out)[i]! * 2 ^ 32 =
      ∑ k ∈ Finset.range A.length, (nttPoly (A.val[k]!))[i]! * (nttPoly (Z.val[k]!))[i]! := by
  have := ofInt_of_modEq h
  rw [ofInt_eq_cast, ofInt_eq_cast] at this
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sum, Int.cast_ofNat] at this
  rw [nttPoly_get _ _ hi, ofInt_eq_cast, this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nttPoly_get _ _ hi, nttPoly_get _ _ hi, ofInt_eq_cast, ofInt_eq_cast]

/-- A difference of coefficients, in `R_q`. -/
theorem sub_zq (r a b : Coeffs) (i : ℕ) (hi : i < 256)
    (h : (r.val[layout i]!).val = (a.val[layout i]!).val - (b.val[layout i]!).val) :
    (nttPoly r)[i]! = (nttPoly a)[i]! - (nttPoly b)[i]! := by
  rw [nttPoly_get _ _ hi, nttPoly_get _ _ hi, nttPoly_get _ _ hi, h, ofInt_eq_cast, ofInt_eq_cast,
    ofInt_eq_cast]
  push_cast
  rfl

/-- A nonnegative `i32`'s bits, as a number. -/
theorem i32_nonneg (x : I32) (h : 0 ≤ x.val) : (x.bv.toNat : ℤ) = x.val := by
  have e : x.val = x.bv.toInt := rfl
  have hlt := x.bv.isLt
  rw [e, BitVec.toInt_eq_toNat_cond] at h ⊢
  split_ifs at h ⊢ with hc
  · rfl
  · push_cast at h hlt
    omega

/-- A coefficient in `[0, q)` is its own representative. -/
theorem coeff_of_nonneg (a : Coeffs) (ha : Canonical a) (j : Fin 256) (h0 : 0 ≤ (a.val[j.val]!).val) :
    coeff a ha j = (toPoly a)[j.val]! := by
  rw [toPoly_get _ _ j.isLt, ← i32_nonneg _ h0]
  apply Fin.ext
  have hlt : unsigned a j < q := ha j
  unfold unsigned at hlt
  simp only [coeff, unsigned, ofInt, Fin.val_ofNat]
  have hq : (q : ℤ) = 8380417 := rfl
  have : (((a.val[j.val]!).bv.toNat : ℤ) % (q : ℤ)) = (a.val[j.val]!).bv.toNat :=
    Int.emod_eq_of_lt (by omega) (by rw [hq]; have : q = 8380417 := rfl; omega)
  rw [this, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]

/-- One row after `caddq`: `w'_Approx[i]`, as the routines' Montgomery factors
cancel. -/
theorem row_eq (s s1 : Slice Coeffs) (t1 a1 a2 a3 w11 a4 a5 a6 : Coeffs)
    (Arow zHat : List Poly) (cHat t1i : Poly)
    (hl : Arow.length = s.length) (hzl : zHat.length = s.length)
    (hA : ∀ m < s.length, ∀ j < 256, (nttPoly (s.val[m]!))[j]! = (Arow[m]!)[j]!)
    (hZ : ∀ m < s.length, ∀ j < 256, (nttPoly (s1.val[m]!))[j]! = (zHat[m]!)[j]!)
    (ht1 : nttPoly t1 = t1i) (ha1 : nttPoly a1 = cHat)
    (h2 : ∀ j < 256, (a2.val[j]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range s.length,
      ((s.val[k]!).val[j]!).val * ((s1.val[k]!).val[j]!).val [ZMOD 8380417])
    (h3 : ∀ j < 256, (nttPoly a3)[j]! * (2 : Zq) ^ 32 = (nttPoly t1)[j]! * (nttPoly a1)[j]!)
    (h11 : ∀ j < 256, (w11.val[j]!).val = (a2.val[j]!).val - (a3.val[j]!).val)
    (h4 : ∀ j < 256, (a4.val[j]!).val ≡ (w11.val[j]!).val [ZMOD 8380417])
    (h5 : ∀ j < 256, (toPoly a5)[j]! = (2 : Zq) ^ 32 * (nttInv (nttPoly a4))[j]!)
    (h6 : ∀ j < 256, (a6.val[j]!).val = (a5.val[j]!).val % 8380417) :
    ∀ j < 256, (toPoly a6)[j]! = (wApprox Arow zHat cHat t1i)[j]! := by
  intro j hj
  have e6 : (toPoly a6)[j]! = (toPoly a5)[j]! := by
    rw [toPoly_get _ _ hj, toPoly_get _ _ hj, h6 j hj]
    exact ofInt_of_modEq (Int.mod_modEq _ _)
  rw [e6, h5 j hj, wApprox]
  apply nttInv_scale _ _ _ j hj
  intro i hi
  have hli := layout_lt i hi
  have e4 : (nttPoly a4)[i]! = (nttPoly w11)[i]! := by
    rw [nttPoly_get _ _ hi, nttPoly_get _ _ hi]
    exact ofInt_of_modEq (h4 _ hli)
  have hsum : ∑ k ∈ Finset.range s.length, (nttPoly (s.val[k]!))[i]! * (nttPoly (s1.val[k]!))[i]! =
      ∑ m ∈ Finset.range Arow.length, ((Arow[m]!)[i]! : Zq) * (zHat[m]!)[i]! := by
    rw [hl]
    exact Finset.sum_congr rfl fun k hk => by
      rw [hA k (Finset.mem_range.1 hk) i hi, hZ k (Finset.mem_range.1 hk) i hi]
  rw [wHat_get _ _ _ _ (by rw [hl, hzl]) i hi, e4, sub_zq _ _ _ i hi (h11 _ hli), sub_mul]
  simp only [Nat.cast_ofNat]
  rw [acc_zq _ _ _ i hi (h2 _ hli), h3 i hi, hsum, ht1, ha1]
  ring

/-- `t̂₁` modulo nothing: the coefficient of a canonical `Zq`, through `ℤ`. -/
theorem zq_cast (x : Zq) : (((x.val : ℕ) : ℤ) : Zq) = x := by
  rw [Int.cast_natCast]
  exact Fin.cast_val_eq_self x

/-! ## The rows -/

/-- Row `i` of `w'₁`: `UseHint` of each hint bit and coefficient. -/
def w1Row (γ : ℕ) (h : Vector Bool n) (w : Poly) : Vector ℕ n :=
  Vector.zipWith (fun hj wj => (useHint γ hj wj).toNat) h w

/-- `UseHint` of each coefficient, as `use_hint` states it, is the row of
`w'₁`. -/
theorem w1Row_eq (γ : ℕ) (h : Vector Bool n) (w : Poly) (b : Fin 256 → Bool) (c : Fin 256 → Zq)
    (hb : ∀ j : Fin 256, b j = h[j.val]!) (hc : ∀ j : Fin 256, c j = w[j.val]!) :
    (Vector.ofFn fun j => (useHint γ (b j) (c j)).toNat) = w1Row γ h w := by
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn, w1Row, Vector.getElem_zipWith, hb ⟨j, hj⟩, hc ⟨j, hj⟩,
    getElem!_pos h j hj, getElem!_pos w j hj]

/-- `t̂₁[i] = NTT(t₁[i] · 2^d)`, from row `i` of the public key's `t₁`. -/
def t1Row (pk : List U8) (i : ℕ) : Poly :=
  ntt ((simpleBitUnpack (bv ((pk.drop (32 + 320 * i)).take 320)) t1Max).map fun c => ofInt (c * 2 ^ d : ℕ))

/-- Where `verify_expanded` reads `t̂₁[i]`: unpacked from the public key, or
from a cached expansion. -/
def T1Source (pk : Slice U8) (kept : Option (Slice Coeffs)) (K : ℕ) (t1Hat : List Poly) : Prop :=
  match kept with
  | none => 32 + 320 * K ≤ pk.length ∧ ∀ i < K, t1Hat[i]! = t1Row pk.val i
  | some s => K ≤ s.length ∧ ∀ i < K, nttPoly (s.val[i]!) = t1Hat[i]! ∧
      ∀ j < 256, |((s.val[i]!).val[j]!).val| ≤ 75423752

/-- Row `i` of `t̂₁`, from either source. -/
theorem t1_row_spec (havx : MlDsaRoutines.HasAvx2) (pk : Slice U8) (kept : Option (Slice Coeffs)) (K : ℕ) (t1Hat : List Poly)
    (ht1 : T1Source pk kept K t1Hat) (hK : K ≤ 8) (i i2 : Usize) (hi : i.val < K)
    (hi2 : i2.val = i.val + 1) :
    (match kept with
      | none => do
        let i4 ← i * mid.mldsa.T1_PACKED
        let i5 ← mid.mldsa.SEED_LEN + i4
        let i6 ← i2 * mid.mldsa.T1_PACKED
        let i7 ← mid.mldsa.SEED_LEN + i6
        let s2 ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := i5, «end» := i7 } pk
        mid.mldsa.t1_hat s2
      | some kept => kept.index_usize i) ⦃ t1 =>
      nttPoly t1 = t1Hat[i.val]! ∧ ∀ j < 256, |(t1.val[j]!).val| ≤ 75423752 ⦄ := by
  cases kept with
  | none =>
    obtain ⟨hpk, ht⟩ := ht1
    simp only [mid.mldsa.T1_PACKED, mid.mldsa.SEED_LEN]
    have hb : 32 + 320 * (i.val + 1) ≤ pk.length := le_trans (by omega) hpk
    step*
    have hs : s2.val = (pk.val.drop (32 + 320 * i.val)).take 320 := by
      rw [s2_post, List.slice, i5_post, i7_post, i4_post, i6_post, hi2,
        show 32 + (i.val + 1) * 320 - (32 + i.val * 320) = 320 by omega,
        show 32 + i.val * 320 = 32 + 320 * i.val by omega]
    apply WP.spec_mono (t1_hat_spec havx s2 (by rw [s2_post1, i7_post, i6_post, hi2, i5_post, i4_post]; omega))
    rintro r ⟨hr1, hr2⟩
    exact ⟨by rw [hr1, ht i.val hi, hs, t1Row], hr2⟩
  | some kept =>
    obtain ⟨hl, ht⟩ := ht1
    step*
    rw [t1_post, ← getElem!_pos kept.val i.val (by have : kept.val.length = kept.length := rfl; omega)]
    exact ht i.val hi

/-- `verify_expanded`'s loop writes each row of `w'₁`, packed. -/
theorem rows_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L OM W1P : Usize) (G2 : I32) (γ B : ℕ)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG : P.GAMMA2 = ok G2) (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ B = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ B = 15))
    (hL : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hK : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (pk : Slice U8) (a : Slice Coeffs) (ha : K.val * L.val ≤ a.length)
    (Ahat : List (List Poly)) (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val)
    (hA : ∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((a.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ))
    (kept : Option (Slice Coeffs)) (t1Hat : List Poly) (ht1 : T1Source pk kept K.val t1Hat)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, nttPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752)
    (a1 : Coeffs) (cHat : Poly) (ha1 : nttPoly a1 = cHat) (ha1b : ∀ j < 256, |(a1.val[j]!).val| ≤ 75423752)
    (hints : Slice U8) (hhl : hints.length = OM.val + K.val) (hh : HintsOk (bv hints.val) OM.val K.val)
    (w1_packed : Std.Array U8 1024#usize) (w1 ct1 : Coeffs) :
    mid.mldsa.verify_expanded_loop P { start := 0#usize, «end» := K } pk a kept z L hints a1 w1_packed w1 ct1
      ⦃ r => bv (r.val.take (K.val * W1P.val)) = (List.range K.val).flatMap fun i =>
        simpleBitPack (w1Row γ (hintVec (bv hints.val) OM.val i) (wApprox (Ahat[i]!) zHat cHat (t1Hat[i]!))) B ⦄ := by
  unfold mid.mldsa.verify_expanded_loop
  apply range_loop' (σ := Std.Array U8 1024#usize × Coeffs × Coeffs) K.val
    (fun t (g : Std.Array U8 1024#usize × Coeffs × Coeffs) => bv (g.1.val.take (t * W1P.val)) =
      (List.range t).flatMap fun i =>
        simpleBitPack (w1Row γ (hintVec (bv hints.val) OM.val i) (wApprox (Ahat[i]!) zHat cHat (t1Hat[i]!))) B)
    _ _ _ { start := 0#usize, «end» := K } (w1_packed, w1, ct1) rfl (by simp) (by simp [bv])
  rintro it ⟨wp, w1', ct1'⟩ he' hs' hinv
  simp only at hinv
  unfold mid.mldsa.verify_expanded_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < K.val := by omega
    have hKL : K.val * L.val ≤ 56 := by rcases hL with h | h | h <;> rw [h] <;> omega
    have hrow : (it.start.val + 1) * L.val ≤ K.val * L.val := Nat.mul_le_mul_right _ (by omega)
    have hm1 : it.start.val * L.val ≤ (it.start.val + 1) * L.val := Nat.mul_le_mul_right _ (by omega)
    have hm1' : it.start.val * L.val ≤ 56 := le_trans hm1 (le_trans hrow hKL)
    have hzl7 : z.to_slice.length = 7 := by simp
    have hLz : L.val ≤ 7 := by omega
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi3b : i2.val * L.val ≤ 56 := by rw [hi2]; exact le_trans hrow hKL
    step as ⟨i3, hi3⟩
    have h13 : i1.val ≤ i3.val := by rw [hi1, hi3, hi2]; exact hm1
    have h3a : i3.val ≤ a.length := by rw [hi3, hi2]; exact le_trans hrow ha
    step as ⟨s, hs, hsl⟩
    step as ⟨s1, hs1, hs1l⟩
    have hsL : s.length = L.val := by rw [hsl, hi3, hi1, hi2, Nat.add_mul, one_mul]; omega
    have hsA : ∀ m < L.val, s.val[m]! = a.val[it.start.val * L.val + m]! := by
      intro m hm
      rw [hs, List.getElem!_slice _ _ _ _ ⟨h3a, by rw [hi1, hi3, hi2, Nat.add_mul, one_mul]; omega⟩, hi1]
    have hs1Z : ∀ m < L.val, s1.val[m]! = z.val[m]! := by
      intro m hm
      rw [hs1, Std.Array.val_to_slice, List.getElem!_slice _ _ _ _ ⟨by simp; omega, by omega⟩, Nat.zero_add]
    have hq : q = 8380417 := rfl
    step with pointwiseAcc_spec havx w1' s s1 (by rw [hsL, hs1l]) (by rw [hsL]; exact hL)
      (fun m hm j hj => by
        rw [hsL] at hm
        obtain ⟨p, hp, rfl⟩ := layout_surj j hj
        rw [hsA m hm, hA it.start.val hi m hm p hp]
        have := (((Ahat[it.start.val]!)[m]!)[p]!).isLt
        exact abs_le.mpr ⟨by omega, by omega⟩)
      (fun m hm j hj => by
        rw [hs1l] at hm
        rw [hs1Z m hm]
        exact (hz m hm).2 j hj)
      as ⟨a2, ha2⟩
    step with t1_row_spec havx pk kept K.val t1Hat ht1 hK it.start i2 hi hi2 as ⟨t1, ht1e, ht1b⟩
    step with mldsa_pointwise_spec havx ct1' t1 a1 ht1b ha1b as ⟨a3, ha3, ha3b⟩
    step with sub_spec a2 a3 (fun j hj => (ha2 j hj).2) ha3b as ⟨w11, hw11⟩
    step with mldsa_reduce_spec havx w11 (fun j hj => by
        have h1 := abs_le.mp (ha2 j hj).2
        have h2 := abs_le.mp (ha3b j hj)
        rw [hw11 j hj, show (2 : ℤ) ^ 24 = 16777216 by norm_num]
        exact abs_le.mpr ⟨by omega, by omega⟩) as ⟨a4, ha4⟩
    step with mldsa_intt_spec havx a4 (fun j hj => le_trans (ha4 j hj).2 (by norm_num)) as ⟨a5, ha5, ha5b⟩
    step with mldsa_caddq_spec havx a5 (fun j hj => lt_of_le_of_lt (ha5b j hj) (by norm_num)) as ⟨a6, ha6⟩
    have hc : CountsOk (bv hints.val) OM.val it.start.val := (hh.1 it.start.val hi).1
    step with unpack_hints_spec P OM hO hints K.val hhl it.start hi hc as ⟨mp, hmp⟩
    have h6n : ∀ j < 256, 0 ≤ (a6.val[j]!).val ∧ (a6.val[j]!).val < 8380417 := fun j hj => by
      rw [ha6 j hj]
      omega
    have hcan : Canonical a6 := fun j => by
      have h0 := h6n j.val j.isLt
      have e := i32_nonneg _ h0.1
      unfold unsigned
      omega
    step with use_hint_spec havx P G2 hG γ hγ (hγv.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) a6 mp hcan
      (fun j => (hintVec (bv hints.val) OM.val it.start.val)[j.val]!) hmp as ⟨w12, hw12⟩
    have hrowEq := row_eq s s1 t1 a1 a2 a3 w11 a4 a5 a6 (Ahat[it.start.val]!) zHat cHat (t1Hat[it.start.val]!)
      (by rw [hAl _ hi, hsL]) (by rw [hzl, hsL])
      (fun m hm j hj => by
        rw [hsL] at hm
        rw [nttPoly_get _ _ hj, hsA m hm, hA it.start.val hi m hm j hj, ofInt_eq_cast, zq_cast])
      (fun m hm j hj => by
        rw [hsL] at hm
        rw [hs1Z m hm, (hz m hm).1])
      ht1e ha1 (fun j hj => (ha2 j hj).1) ha3 hw11 (fun j hj => (ha4 j hj).1) ha5 ha6
    have hw1 := w1Row_eq γ (hintVec (bv hints.val) OM.val it.start.val)
      (wApprox (Ahat[it.start.val]!) zHat cHat (t1Hat[it.start.val]!))
      (fun j => (hintVec (bv hints.val) OM.val it.start.val)[j.val]!) (coeff a6 hcan) (fun _ => rfl)
      (fun j => by rw [coeff_of_nonneg a6 hcan j (h6n j.val j.isLt).1, hrowEq j.val j.isLt])
    rw [hw1] at hw12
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
    step with pack_w1_spec P W1P hW1P s2 hs2l' w12 (w1Row γ (hintVec (bv hints.val) OM.val it.start.val)
        (wApprox (Ahat[it.start.val]!) zHat cHat (t1Hat[it.start.val]!))) B (by
        rcases hγv with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
        · exact Or.inl ⟨h1, h2, by simpa using hw12⟩
        · exact Or.inr ⟨h1, h2, by simpa using hw12⟩) as ⟨s3, hs3⟩
    have hs3l : s3.val.length = W1P.val := by
      have := congrArg List.length hs3
      rw [List.length_map, simpleBitPack_length] at this
      rw [this]
      rcases hγv with ⟨_, h1, rfl⟩ | ⟨_, h1, rfl⟩ <;> rw [h1] <;> decide
    refine ⟨by rw [he1]; exact he', hst, hi, ?_⟩
    have hwl : wp.val.length = 1024 := by simp
    rw [hback, hst, Nat.add_mul, one_mul, hi5.symm.trans rfl, ← hs3l,
      take_setSlice! _ _ _ (by rw [hs3l, hwl]; omega)]
    have e : bv (wp.val.take i5.val ++ s3.val) = bv (wp.val.take i5.val) ++ bv s3.val := List.map_append ..
    rw [e, hi5, hinv, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact congrArg _ hs3
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = K.val := by omega
    rw [this] at hinv
    exact hinv

/-! ## `c`, the hash, and the comparison -/

theorem set!_get (v : Vector ℤ 256) (i : ℕ) (x : ℤ) (k : ℕ) (hk : k < 256) :
    (v.set! i x)[k]! = if i = k then x else v[k]! := by
  rw [getElem!_pos _ k hk, getElem!_pos v k hk]
  simp only [Vector.set!, Vector.getElem_mk, Array.set!_eq_setIfInBounds]
  rw [Array.getElem_setIfInBounds (by simp; omega)]
  rfl

/-- `SampleInBall`'s coefficients are `-1`, `0`, or `1`. -/
theorem ballLoop_bound (τ : ℕ) (hb : Array Bool) : ∀ (out : List Byte) (c : IPoly) (i : ℕ) (r : IPoly),
    (∀ k < 256, |c[k]!| ≤ 1) → ballLoop τ hb c i out = some r → ∀ k < 256, |r[k]!| ≤ 1
  | [], c, i, r, hc, h => by
    simp only [ballLoop] at h
    split_ifs at h
    cases h
    exact hc
  | j :: out, c, i, r, hc, h => by
    simp only [ballLoop] at h
    split_ifs at h with h1 h2
    · cases h
      exact hc
    · exact ballLoop_bound τ hb out c i r hc h
    all_goals
      refine ballLoop_bound τ hb out _ _ r ?_ h
      intro k hk
      simp only [n] at h1
      rw [set!_get _ _ _ k hk, set!_get _ _ _ k hk]
      split_ifs
      · simp
      · exact hc _ (by omega)
      · exact hc k hk

theorem sampleInBall_bound (τ bound : ℕ) (ρ : List Byte) (c : IPoly) (h : sampleInBall τ bound ρ = some c) :
    ∀ k < 256, |c[k]!| ≤ 1 := by
  unfold sampleInBall at h
  dsimp only at h
  split_ifs at h
  refine ballLoop_bound τ _ _ _ _ c (fun k hk => ?_) h
  rw [getElem!_pos _ k hk]
  simp

theorem toPoly_toRq (r : Coeffs) (c : IPoly) (h : ∀ k < 256, (r.val[k]!).val = c[k]!) :
    toPoly r = toRq c := by
  apply Vector.ext
  intro k hk
  rw [← getElem!_pos (toPoly r) k hk, toPoly_get r k hk, h k hk, getElem!_pos c k hk]
  simp [toRq]

theorem bytes_inj (l l' : List U8) : bv l = bv l' ↔ l = l' := by
  constructor
  · exact fun e => List.map_injective_iff.mpr (fun a b hab => by cases a; cases b; simp_all) e
  · intro e; rw [e]

/-- `verify_expanded`: whether `c̃` is SHAKE256 of `μ ‖ w1Encode(w'₁)`, for
`c` sampled from `c̃` within any bound `SampleInBall` finishes in. -/
theorem verify_expanded_spec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 : I32) (γ B : ℕ)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ B = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ B = 15))
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256)
    (pk : Slice U8) (a : Slice Coeffs) (ha : K.val * L.val ≤ a.length)
    (Ahat : List (List Poly)) (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val)
    (hA : ∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((a.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ))
    (kept : Option (Slice Coeffs)) (t1Hat : List Poly) (ht1 : T1Source pk kept K.val t1Hat)
    (mu : Std.Array U8 64#usize) (sig : Slice U8)
    (hsig : sig.length = CT.val + L.val * ZP.val + OM.val + K.val)
    (hh : HintsOk (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val K.val)
    (bound : ℕ) (c : IPoly) (hc : sampleInBall TAU.val bound (bv (sig.val.take CT.val)) = some c)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, nttPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752) :
    mid.mldsa.verify_expanded P pk a kept mu sig z ⦃ r =>
      r = if bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
          simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
            (wApprox (Ahat[i]!) zHat (ntt (toRq c)) (t1Hat[i]!))) B) CT.val
        then .Ok () else .Err .BadSignature ⦄ := by
  unfold mid.mldsa.verify_expanded
  simp only [hK, hL, hZ, hCT, bind_ok]
  have hLZ : L.val * ZP.val ≤ sig.length := by omega
  step*
  have hsv : s.val = sig.val.take CT.val := by rw [s_post, List.slice, List.drop_zero, Nat.sub_zero]
  have hhv : hints.val = sig.val.drop (CT.val + L.val * ZP.val) := by rw [hints_post, i3_post, i1_post]
  have hhl : hints.length = OM.val + K.val := by rw [hints_post1, i3_post, i1_post]; omega
  step with sample_in_ball_spec h P TAU hT hTv s bound c (by rw [hsv]; exact hc) as ⟨cr, hcr⟩
  have hcb := sampleInBall_bound _ _ _ c hc
  step with mldsa_ntt_spec havx cr (fun k hk => by rw [hcr k hk]; exact le_trans (hcb k hk) (by norm_num))
    as ⟨a1, ha1, ha1b⟩
  rw [toPoly_toRq cr c hcr] at ha1
  step with rows_spec havx P K L OM W1P G2 γ B hO hW1P hG hγ hγv hLv hKv hKW pk a ha Ahat hAl hA kept t1Hat ht1
    z zHat hzl hz a1 (ntt (toRq c)) ha1 ha1b hints hhl (by rw [hhv]; exact hh) _ _ _ as ⟨w1p, hw1p⟩
  rw [hhv] at hw1p
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  simp only [lift, bind_ok]
  step with sponge_absorb_spec h (by decide) sp [] hsp mu.to_slice as ⟨sp1, hsp1⟩
  simp only [hW1P, bind_ok]
  step*
  step with sponge_absorb_spec h (by decide) sp1 _ hsp1 s2 as ⟨sp2, hsp2⟩
  step with shake_new_spec (by decide) sp2 _ hsp2 as ⟨xof, hxof⟩
  step as ⟨s4, back, hs4, hs4l, hback⟩
  step with shake_read_spec h (by decide) xof _ 0 hxof s4 as ⟨xof1, s5, hs5l, hs5, hxof1⟩
  step*
  have h6 : s6.val = sig.val.take CT.val := by rw [s6_post, List.slice, List.drop_zero, Nat.sub_zero]
  have hs5v : s5.val.length = CT.val := by rw [show s5.val.length = s5.length from rfl, hs5l, hs4l]
  have h7 : s7.val = s5.val := by
    have e := take_setSlice! (Array.repeat 64#usize 0#u8).val s5.val 0 (by simp; omega)
    rw [Nat.zero_add] at e
    rw [s7_post, Std.Array.val_to_slice, hback, List.slice, List.drop_zero, Nat.sub_zero, ← hs5v, e]
    simp
  have hm : bv s7.val = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
      simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
        (wApprox (Ahat[i]!) zHat (ntt (toRq c)) (t1Hat[i]!))) B) CT.val := by
    have hs2v : bv s2.val = bv (w1p.val.take (K.val * W1P.val)) := by
      rw [s2_post, Std.Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero, i5_post]
    rw [h7, hs5, List.drop_zero, Nat.zero_add, hs4l, List.nil_append, hs2v, hw1p, Std.Array.val_to_slice]
    rfl
  rw [← h6, ← hm]
  step with ct_equal_spec h.2.1 s6 s7 as ⟨b, hb⟩
  subst hb
  simp only [bytes_inj]
  by_cases hc : s6.val = s7.val <;> simp [hc]

/-! ## `verify_internal` -/

/-- `expand_public`'s loop writes each `t̂₁[i]` after `Â`. -/
theorem expand_public_loop_spec (havx : MlDsaRoutines.HasAvx2) (K : Usize) (hKv : K.val ≤ 8) (pk : Slice U8)
    (hpk : 32 + 320 * K.val ≤ pk.length) (kl : Usize) (hkl : kl.val ≤ 64) (e : Slice Coeffs)
    (he : e.length = kl.val + K.val) :
    mid.mldsa.expand_public_loop { start := 0#usize, «end» := K } pk kl e ⦃ r =>
      r.length = e.length ∧ (∀ i < kl.val, r.val[i]! = e.val[i]!) ∧
      ∀ i < K.val, nttPoly (r.val[kl.val + i]!) = t1Row pk.val i ∧
        ∀ j < 256, |((r.val[kl.val + i]!).val[j]!).val| ≤ 75423752 ⦄ := by
  unfold mid.mldsa.expand_public_loop
  apply range_loop' (σ := Slice Coeffs) K.val
    (fun t (g : Slice Coeffs) => g.length = e.length ∧ (∀ i < kl.val, g.val[i]! = e.val[i]!) ∧
      ∀ i < t, nttPoly (g.val[kl.val + i]!) = t1Row pk.val i ∧
        ∀ j < 256, |((g.val[kl.val + i]!).val[j]!).val| ≤ 75423752)
    _ _ _ { start := 0#usize, «end» := K } e rfl (by simp) ⟨rfl, fun _ _ => rfl, fun i hi => by simp at hi⟩
  rintro it g he' hs' ⟨hgl, hpre, hrows⟩
  unfold mid.mldsa.expand_public_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < K.val := by omega
    simp only [mid.mldsa.T1_PACKED, mid.mldsa.SEED_LEN]
    step*
    have hs : s.val = (pk.val.drop (32 + 320 * it.start.val)).take 320 := by
      rw [s_post, List.slice, i2_post, i5_post, i1_post, i4_post, i3_post,
        show 32 + (it.start.val + 1) * 320 - (32 + it.start.val * 320) = 320 by omega,
        show 32 + it.start.val * 320 = 32 + 320 * it.start.val by omega]
    step with t1_hat_spec havx s (by rw [s_post1, i5_post, i4_post, i3_post, i2_post, i1_post]; omega)
      as ⟨mp, hmp, hmpb⟩
    step as ⟨i6, hi6⟩
    have hgl' : g.val.length = kl.val + K.val := by rw [show g.val.length = g.length from rfl, hgl, he]
    step as ⟨s1, hs1⟩
    have hget : ∀ j, s1.val[j]! = if i6.val = j then mp else g.val[j]! := fun j => by
      rw [hs1, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega)]
    refine ⟨by rw [he1]; exact he', hst, hi, ?_, fun i hi' => ?_, fun i hi' => ?_⟩
    · rw [hs1, ← hgl]
      simp
    · rw [hget, ite_eq_right (by omega)]
      exact hpre i hi'
    · rw [hget]
      by_cases hie : i = it.start.val
      · subst hie
        rw [ite_eq_left (by omega), hmp, hs, t1Row]
        exact ⟨rfl, hmpb⟩
      · rw [ite_eq_right (by omega)]
        exact hrows i (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = K.val := by omega
    rw [this] at hrows
    exact ⟨hgl, hpre, hrows⟩

/-- `expand_public`: `Â`, then each `t̂₁[i]` after it. -/
theorem expand_public_spec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L : Usize) (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (pk : Slice U8) (hpk : 32 + 320 * K.val ≤ pk.length)
    (p : Params) (b : Bounds) (hpk' : p.k = K.val) (hpl : p.ℓ = L.val) (Ahat : List (List Poly))
    (hA : expandA p b (bv (pk.val.take 32)) = some Ahat) :
    mid.mldsa.expand_public P pk ⦃ s => s.length = K.val * L.val + K.val ∧
      (∀ i < K.val, ∀ m < L.val, ∀ j < 256,
        ((s.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ)) ∧
      ∀ i < K.val, nttPoly (s.val[K.val * L.val + i]!) = t1Row pk.val i ∧
        ∀ j < 256, |((s.val[K.val * L.val + i]!).val[j]!).val| ≤ 75423752 ⦄ := by
  unfold mid.mldsa.expand_public mid.mldsa.public_expansion_len
  simp only [hK, hL, bind_ok]
  have hclone : low.generic.mldsa_poly.MldsaPoly.Insts.CoreCloneClone.clone
      low.generic.mldsa_poly.MldsaPoly.ZERO = ok low.generic.mldsa_poly.MldsaPoly.ZERO := rfl
  have hKL : K.val * L.val ≤ 64 := Nat.mul_le_mul hKv hLv.2
  step*
  simp only [alloc.vec.Vec.into_boxed_slice, lift, bind_ok, mid.mldsa.SEED_LEN, Std.Array.to_slice_mut]
  step as ⟨s1, hs1, hs1l⟩
  step as ⟨s2, hs2⟩
  have hvd : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  have hvl : v.deref.length = K.val * L.val + K.val := by
    rw [show v.deref.length = v.deref.val.length from rfl, hvd, v_post, List.length_replicate, i3_post, x_post]
  step as ⟨s3, back, hs3, hs3l, hback⟩
  have hrho : bv ((Array.repeat 32#usize 0#u8).from_slice s2).val = bv (pk.val.take 32) := by
    rw [Std.Array.from_slice_val _ _ (by rw [hs2]; exact hs1l), hs2, hs1, List.slice, List.drop_zero,
      Nat.sub_zero]
  step with expand_a_spec havx h P K L hK hL hKv hLv _ s3 (by rw [hs3l, i2_post]) p b hpk' hpl Ahat
    (by rw [hrho]; exact hA) as ⟨s4, hs4l, hs4⟩
  have hbl : (back s4).length = K.val * L.val + K.val := by
    rw [show (back s4).length = (back s4).val.length from rfl, hback, List.length_setSlice!, ← hvl]
  apply WP.spec_mono (expand_public_loop_spec havx K hKv pk hpk i2 (by omega) (back s4) (by rw [hbl, i2_post]))
  rintro r ⟨hrl, hpre, hrows⟩
  rw [i2_post] at hpre hrows
  refine ⟨by rw [hrl, hbl], fun i hi m hm j hj => ?_, hrows⟩
  have hidx : i * L.val + m < K.val * L.val := by
    have := Nat.mul_le_mul_right L.val (show i + 1 ≤ K.val by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  rw [hpre _ hidx, hback, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by
    rw [Nat.sub_zero, show s4.val.length = s4.length from rfl, hs4l, hs3l, i2_post]; exact hidx, by
    rw [show v.deref.val.length = v.deref.length from rfl, hvl]; omega⟩, Nat.sub_zero]
  exact hs4 i hi m hm j hj

/-- `Rind.ReuseCache`'s invariant for a verifying key's expansion: its cache
owns what its one build, `Some(expand_public(pk))` of the key's own encoding
`pk`, which never changes after the key is made, returns. -/
def Owned {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs))) (pk : Slice U8) : Prop :=
  rind.reuseCache.Owns expanded
    (mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
      P pk ())

/-- `ReuseCache::new` of a verifying key's expansion returns a cache that
owns every build. -/
theorem expansion_cache_new : ∃ c, low.generic.reuse_cache.ReuseCache.new
    (core.option.Option.Insts.CoreDefaultDefault (Slice low.generic.mldsa_poly.MldsaPoly)) = ok c ∧
    ∀ b, rind.reuseCache.Owns c b :=
  rind.reuseCache.new_exists _ none rfl

/-- A verifying key's kept expansion: `get_or_build` returns nothing, or
what its one build returned, so whatever every such build's value satisfies,
its value does. -/
def Kept {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs))) (pk : Slice U8) : Prop :=
  ∀ Q : Option (Slice Coeffs) → Prop,
    mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
      P pk () ⦃ Q ⦄ →
    low.generic.reuse_cache.ReuseCache.get_or_build
      (core.option.Option.Insts.CoreDefaultDefault (Slice Coeffs))
      (mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly P)
      expanded pk ⦃ r => r = none ∨ ∃ m, r = some m ∧ Q m ⦄

/-- `Kept` for builds that may diverge, as where no bounds let ExpandA
finish. -/
def KeptDiv {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs))) (pk : Slice U8) : Prop :=
  ∀ Q : Option (Slice Coeffs) → Prop,
    mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
      P pk () ⦃ Q ⦄div →
    low.generic.reuse_cache.ReuseCache.get_or_build
      (core.option.Option.Insts.CoreDefaultDefault (Slice Coeffs))
      (mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly P)
      expanded pk ⦃ r => r = none ∨ ∃ m, r = some m ∧ Q m ⦄div

/-- A key whose expansion's cache owns its build keeps it. -/
theorem kept_of_owned {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs))) (pk : Slice U8)
    (h : Owned P expanded pk) : Kept P expanded pk :=
  fun Q hq => rind.reuseCache.get_or_build_spec _ expanded pk _ h Q hq hq

/-- `kept_of_owned` for builds that may diverge. -/
theorem kept_div_of_owned {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs))) (pk : Slice U8)
    (h : Owned P expanded pk) : KeptDiv P expanded pk :=
  fun Q hq => rind.reuseCache.get_or_build_dspec _ expanded pk _ h Q hq hq

/-- `Ok` if `c` holds, else `BadSignature`. -/
def Verdict (c : Prop) (r : core.result.Result Unit error.Error) : Prop :=
  (c → r = .Ok ()) ∧ (¬c → r = .Err .BadSignature)

/-- `ẑ`, the NTT of `z` as `sigDecode` reads it. -/
def zHatOf (sig : List U8) (ct zp bits L : ℕ) : List Poly :=
  (List.range L).map fun k => ntt (rind.spec.s2n.mldsa.poly (zInts sig ct zp bits k))

theorem len_bne {α : Type} (s : Slice α) (n : Usize) :
    (Slice.len s != n) = true ↔ s.length ≠ n.val := by
  rw [bne_iff_ne, ne_eq, ne_eq, ← Slice.len_val]
  constructor
  · intro h e
    exact h (UScalar.eq_of_val_eq e)
  · intro h e
    exact h (by rw [e])

theorem flatMap_range_congr {β : Type} (f g : ℕ → List β) :
    ∀ K : ℕ, (∀ i < K, f i = g i) → (List.range K).flatMap f = (List.range K).flatMap g
  | 0, _ => rfl
  | k + 1, h => by
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      flatMap_range_congr f g k (fun i hi => h i (by omega)), h k (by omega)]

theorem expandA_shape (p : Params) (b : Bounds) (ρ : List Byte) (Ahat : List (List Poly))
    (h : expandA p b ρ = some Ahat) : Ahat.length = p.k ∧ ∀ i < p.k, (Ahat[i]!).length = p.ℓ := by
  unfold expandA at h
  obtain ⟨hl, hrow⟩ := mapM_range_some _ _ _ h
  exact ⟨hl, fun i hi => (mapM_range_some _ _ _ (hrow i hi)).1⟩

theorem verdict_if {a b c d E : Prop} [Decidable E] (r : core.result.Result Unit error.Error)
    (ha : a) (hb : b) (hc : c) (hd : d) (hr : r = if E then .Ok () else .Err .BadSignature) :
    Verdict (a ∧ b ∧ c ∧ d ∧ E) r := by
  subst hr
  exact ⟨fun h => by simp [h.2.2.2.2], fun h => by simp [show ¬E from fun e => h ⟨ha, hb, hc, hd, e⟩]⟩

/-- `verify_internal`'s expansion of `Â` when it keeps none. -/
theorem fresh_spec (havx : MlDsaRoutines.HasAvx2) {β : Type} (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L : Usize) (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (pk : Slice U8) (hpk : 32 ≤ pk.length)
    (p : Params) (b : Bounds) (hpk' : p.k = K.val) (hpl : p.ℓ = L.val) (Ahat : List (List Poly))
    (hA : expandA p b (bv (pk.val.take 32)) = some Ahat) (i10 : Usize) (hi10 : i10.val = K.val * L.val)
    (cont : Slice Coeffs → Result β) (Post : β → Prop)
    (hcont : ∀ a : Slice Coeffs, a.length = K.val * L.val → (∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((a.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ)) → cont a ⦃ Post ⦄) :
    (do
      let (s3, to_slice_mut_back) ← lift (Array.repeat 32#usize 0#u8).to_slice_mut
      let s4 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 32#usize } pk
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let a ← alloc.vec.from_elem_global low.generic.mldsa_poly.MldsaPoly.Insts.CoreCloneClone
        low.generic.mldsa_poly.MldsaPoly.ZERO i10
      let (s6, deref_mut_back) ← lift a.deref_mut
      let s7 ← mid.mldsa.expand_a P (to_slice_mut_back s5) s6
      cont (deref_mut_back s7).deref) ⦃ Post ⦄ := by
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  have hclone : low.generic.mldsa_poly.MldsaPoly.Insts.CoreCloneClone.clone
      low.generic.mldsa_poly.MldsaPoly.ZERO = ok low.generic.mldsa_poly.MldsaPoly.ZERO := rfl
  step as ⟨s4, hs4, hs4l⟩
  step as ⟨s5, hs5⟩
  step as ⟨v, hv, hvl⟩
  simp only [alloc.vec.Vec.deref_mut]
  have hrho : bv ((Array.repeat 32#usize 0#u8).from_slice s5).val = bv (pk.val.take 32) := by
    rw [Std.Array.from_slice_val _ _ (by rw [hs5]; exact hs4l), hs5, hs4, List.slice, List.drop_zero,
      Nat.sub_zero]
  step with expand_a_spec havx h P K L hK hL hKv hLv _ v.slice (by rw [← hi10, ← hvl]; rfl) p b hpk' hpl Ahat
    (by rw [hrho]; exact hA) as ⟨s7, hs7l, hs7⟩
  have hdv : (alloc.vec.Vec.deref ({ slice := s7 } : alloc.vec.Vec Coeffs)).val = s7.val := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  apply hcont
  · rw [show (alloc.vec.Vec.deref ({ slice := s7 } : alloc.vec.Vec Coeffs)).length =
      (alloc.vec.Vec.deref ({ slice := s7 } : alloc.vec.Vec Coeffs)).val.length from rfl, hdv,
      show s7.val.length = s7.length from rfl, hs7l, ← hi10, ← hvl]
    rfl
  · rw [hdv]
    exact hs7

/-- `verify_internal`: lengths, then `z`'s norm, then the hints' encoding,
then `c̃` against the hash of `μ ‖ w1Encode(w'₁)`, for `Â` and `c` sampled
within any bounds that finish. `Mcdt::enter`, Intel's MXCSR mitigation where the
target has it and nothing otherwise (`mcdt_none.rs`), is opaque in the translation. -/
theorem verify_internal_spec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 G B : I32) (bits : U32) (γ Bw : ℕ)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG2 : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B) (hbits : P.GAMMA1_BITS = ok bits)
    (hbv : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1))
    (hGv : G.val = 2 ^ bits.val) (hBv : 0 ≤ B.val ∧ B.val < G.val)
    (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ Bw = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ Bw = 15))
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256) (hOv : OM.val ≤ 100)
    (pk : Slice U8) (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs)))
    (hown : Owned P expanded pk) (mu : Std.Array U8 64#usize) (sig : Slice U8)
    (p : Params) (b : Bounds) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (Ahat : List (List Poly))
    (c : IPoly)
    (hs : sig.length = CT.val + L.val * ZP.val + OM.val + K.val →
      (∀ k < L.val, ∀ i < 256, |zInts sig.val CT.val ZP.val bits.val k i| < G.val - B.val) →
      HintsOk (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val K.val → expandA p b (bv (pk.val.take 32)) = some Ahat ∧
      sampleInBall TAU.val b.ball (bv (sig.val.take CT.val)) = some c) :
    mid.mldsa.verify_internal P pk expanded mu sig ⦃ r => Verdict
      (pk.length = 32 + 320 * K.val ∧ sig.length = CT.val + L.val * ZP.val + OM.val + K.val ∧
        (∀ k < L.val, ∀ i < 256, |zInts sig.val CT.val ZP.val bits.val k i| < G.val - B.val) ∧
        HintsOk (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val K.val ∧
        bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
          simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
            (wApprox (Ahat[i]!) (zHatOf sig.val CT.val ZP.val bits.val L.val) (ntt (toRq c))
              (t1Row pk.val i))) Bw) CT.val) r ⦄ := by
  unfold mid.mldsa.verify_internal
  obtain ⟨g, hg⟩ := hmcdt
  simp only [hg, bind_ok, mid.mldsa.public_key_len, mid.mldsa.signature_len, hK, hL, hZ, hCT, hO,
    mid.mldsa.T1_PACKED, mid.mldsa.SEED_LEN]
  have hZPv : ZP.val ≤ 640 := by omega
  have hL7 : L.val ≤ 7 := by omega
  have hLZ : L.val * ZP.val ≤ 4480 := Nat.mul_le_mul hL7 hZPv
  step as ⟨x1, hx1⟩
  step as ⟨i1, hi1⟩
  split
  · rename_i hne
    rw [len_bne] at hne
    simp only [WP.spec_ok]
    exact ⟨fun hc => absurd hc.1 (by omega), fun _ => rfl⟩
  rename_i hne
  rw [len_bne, not_not] at hne
  have hpkl : pk.length = 32 + 320 * K.val := by omega
  step as ⟨x2, hx2⟩
  step as ⟨x3, hx3⟩
  step as ⟨x4, hx4⟩
  step as ⟨i3, hi3⟩
  split
  · rename_i hne2
    rw [len_bne] at hne2
    simp only [WP.spec_ok]
    exact ⟨fun hc => absurd hc.2.1 (by omega), fun _ => rfl⟩
  rename_i hne2
  rw [len_bne, not_not] at hne2
  have hsigl : sig.length = CT.val + L.val * ZP.val + OM.val + K.val := by omega
  step as ⟨s, zback, hsz, hsl, hzback⟩
  step with unpack_signature_z_spec havx P L ZP CT G B bits hL hZ hCT hG hB hbits hbv hZP hGv hBv sig
    (by omega) s hsl as ⟨bz, s1, hbz, hz1⟩
  split
  swap
  · rename_i hbf
    simp only [WP.spec_ok]
    refine ⟨fun hc => absurd (hbz.2 hc.2.2.1) (by simp [hbf]), fun _ => rfl⟩
  rename_i hbt
  obtain ⟨hs1l, hs1⟩ := hz1 hbt
  have hzn := hbz.1 hbt
  step as ⟨i6, hi6⟩
  step as ⟨i8, hi8⟩
  step as ⟨s2, hs2, hs2l⟩
  have hs2v : s2.val = sig.val.drop (CT.val + L.val * ZP.val) := by rw [hs2, hi8, hi6]
  step with hints_valid_spec P K OM hK hO s2 (by rw [hs2l, hi8, hi6]; omega) as ⟨b1, hb1⟩
  rw [hs2v] at hb1
  split
  swap
  · rename_i hbf
    simp only [WP.spec_ok]
    refine ⟨fun hc => absurd (hb1.2 hc.2.2.2.1) (by simp [hbf]), fun _ => rfl⟩
  rename_i hbt1
  have hh := hb1.1 hbt1
  obtain ⟨hA, hc⟩ := hs hsigl hzn hh
  obtain ⟨hAk, hAl⟩ := expandA_shape p b _ Ahat hA
  rw [hpk, hpl] at hAl
  have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv hL7
  step as ⟨i10, hi10⟩
  -- What the cache keeps, if anything.
  let ExpOk : Slice Coeffs → Prop := fun e => e.length = K.val * L.val + K.val ∧
    (∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((e.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ)) ∧
    ∀ i < K.val, nttPoly (e.val[K.val * L.val + i]!) = t1Row pk.val i ∧
      ∀ j < 256, |((e.val[K.val * L.val + i]!).val[j]!).val| ≤ 75423752
  have hcl : mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
      P pk () ⦃ fun m => ∀ e, m = some e → ExpOk e ⦄ := by
    unfold mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
    step with expand_public_spec havx h P K L hK hL hKv ⟨by omega, by omega⟩ pk (by omega) p b hpk hpl Ahat hA
      as ⟨e, he1, he2, he3⟩
    intro e' he'
    cases he'
    exact ⟨he1, he2, he3⟩
  step with kept_of_owned P expanded pk hown _ hcl as ⟨o, ho⟩
  -- `z`, and the rest of `verify_expanded`'s arguments.
  have hz : ∀ m < L.val, nttPoly ((zback s1).val[m]!) = (zHatOf sig.val CT.val ZP.val bits.val L.val)[m]! ∧
      ∀ j < 256, |(((zback s1).val[m]!).val[j]!).val| ≤ 75423752 := by
    intro m hm
    have e : (zback s1).val[m]! = s1.val[m]! := by
      rw [hzback, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega,
        by rw [Nat.sub_zero, show s1.val.length = s1.length from rfl, hs1l]; exact hm, by simp; omega⟩,
        Nat.sub_zero]
    have hzget : (zHatOf sig.val CT.val ZP.val bits.val L.val)[m]! =
        ntt (rind.spec.s2n.mldsa.poly (zInts sig.val CT.val ZP.val bits.val m)) := by
      unfold zHatOf
      rw [getElem!_pos _ m (by simp; omega)]
      simp
    rw [e, hzget]
    exact hs1 m hm
  have hzl : (zHatOf sig.val CT.val ZP.val bits.val L.val).length = L.val := by simp [zHatOf]
  let t1Hat := (List.range K.val).map (t1Row pk.val)
  have ht1get : ∀ i < K.val, t1Hat[i]! = t1Row pk.val i := fun i hi => by
    rw [getElem!_pos _ i (by simp [t1Hat]; omega)]
    simp [t1Hat]
  have hflat : (List.range K.val).flatMap (fun i =>
        simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
          (wApprox (Ahat[i]!) (zHatOf sig.val CT.val ZP.val bits.val L.val) (ntt (toRq c))
            (t1Row pk.val i))) Bw) =
      (List.range K.val).flatMap (fun i =>
        simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
          (wApprox (Ahat[i]!) (zHatOf sig.val CT.val ZP.val bits.val L.val) (ntt (toRq c))
            (t1Hat[i]!))) Bw) :=
    flatMap_range_congr _ _ K.val fun i hi => by rw [ht1get i hi]
  rw [hflat]
  have hfresh : (do
      let (s3, to_slice_mut_back) ← lift (Array.repeat 32#usize 0#u8).to_slice_mut
      let s4 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 32#usize } pk
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let a ← alloc.vec.from_elem_global low.generic.mldsa_poly.MldsaPoly.Insts.CoreCloneClone
        low.generic.mldsa_poly.MldsaPoly.ZERO i10
      let (s6, deref_mut_back) ← lift a.deref_mut
      let s7 ← mid.mldsa.expand_a P (to_slice_mut_back s5) s6
      mid.mldsa.verify_expanded P pk (deref_mut_back s7).deref none mu sig (zback s1)) ⦃ r => Verdict
        (pk.length = 32 + 320 * K.val ∧ sig.length = CT.val + L.val * ZP.val + OM.val + K.val ∧
          (∀ k < L.val, ∀ i < 256, |zInts sig.val CT.val ZP.val bits.val k i| < G.val - B.val) ∧
          HintsOk (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val K.val ∧
          bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
            simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
              (wApprox (Ahat[i]!) (zHatOf sig.val CT.val ZP.val bits.val L.val) (ntt (toRq c))
                (t1Hat[i]!))) Bw) CT.val) r ⦄ := by
    refine fresh_spec havx h P K L hK hL hKv ⟨by omega, by omega⟩ pk (by omega) p b hpk hpl Ahat hA i10 hi10
      (fun a => mid.mldsa.verify_expanded P pk a none mu sig (zback s1)) _ ?_
    intro a ha hAa
    apply WP.spec_mono (verify_expanded_spec havx h P K L ZP CT OM W1P TAU G2 γ Bw hK hL hZ hCT hO hW1P hG2 hT
      hγ hγv hLv hKv hKW hCTv hTv pk a (by omega) Ahat hAl hAa none t1Hat ⟨by omega, ht1get⟩ mu sig hsigl hh
      b.ball c hc (zback s1) _ hzl hz)
    intro r hr
    exact verdict_if r hpkl hsigl hzn hh hr
  rcases ho with rfl | ⟨m, rfl, hm⟩
  · exact hfresh
  cases m with
  | none => exact hfresh
  | some kept =>
    obtain ⟨hkl, hkA, hkT⟩ := hm kept rfl
    simp only
    step as ⟨s3, hs3, hs3l⟩
    step as ⟨s4, hs4, hs4l⟩
    have hs3A : ∀ i < K.val, ∀ m < L.val, ∀ j < 256,
        ((s3.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ) := by
      intro i hi m hm j hj
      have hidx : i * L.val + m < K.val * L.val := by
        have := Nat.mul_le_mul_right L.val (show i + 1 ≤ K.val by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      rw [hs3, List.getElem!_slice _ _ _ _ ⟨by rw [hi10, show kept.val.length = kept.length from rfl]; omega,
        by rw [hi10]; omega⟩, Nat.zero_add]
      exact hkA i hi m hm j hj
    have ht1 : T1Source pk (some s4) K.val t1Hat := by
      refine ⟨by rw [hs4l, hi10]; omega, fun i hi => ?_⟩
      have e : s4.val[i]! = kept.val[K.val * L.val + i]! := by
        rw [hs4, List.getElem!_drop, hi10]
      rw [e, ht1get i hi]
      exact hkT i hi
    apply WP.spec_mono (verify_expanded_spec havx h P K L ZP CT OM W1P TAU G2 γ Bw hK hL hZ hCT hO hW1P hG2 hT
      hγ hγv hLv hKv hKW hCTv hTv pk s3 (by rw [hs3l, hi10]) Ahat hAl hs3A (some s4) t1Hat ht1 mu sig hsigl
      hh b.ball c hc (zback s1) _ hzl hz)
    intro r hr
    exact verdict_if r hpkl hsigl hzn hh hr

/-! ## `verify_internal`, without termination

The theorems above assume bounds within which `ExpandA` and `SampleInBall`
finish. Those below assume none: whenever `verify_internal` returns after its
samplers, some bounds make them finish and it returns their verdict. -/

/-- `verify_expanded`, whenever it returns: `verify_expanded_spec`'s verdict,
for the `c` that `SampleInBall` returns within some bound. -/
theorem verify_expanded_dspec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 : I32) (γ B : ℕ)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ B = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ B = 15))
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256)
    (pk : Slice U8) (a : Slice Coeffs) (ha : K.val * L.val ≤ a.length)
    (Ahat : List (List Poly)) (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val)
    (hA : ∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((a.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ))
    (kept : Option (Slice Coeffs)) (t1Hat : List Poly) (ht1 : T1Source pk kept K.val t1Hat)
    (mu : Std.Array U8 64#usize) (sig : Slice U8)
    (hsig : sig.length = CT.val + L.val * ZP.val + OM.val + K.val)
    (hh : HintsOk (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val K.val)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, nttPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752) :
    mid.mldsa.verify_expanded P pk a kept mu sig z ⦃ r => ∃ bound c,
      sampleInBall TAU.val bound (bv (sig.val.take CT.val)) = some c ∧
      r = if bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
          simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
            (wApprox (Ahat[i]!) zHat (ntt (toRq c)) (t1Hat[i]!))) B) CT.val
        then .Ok () else .Err .BadSignature ⦄div := by
  rcases Classical.em (∃ bound c, sampleInBall TAU.val bound (bv (sig.val.take CT.val)) = some c) with hex | hex
  · obtain ⟨bound, c, hc⟩ := hex
    exact WP.dspec_mono (WP.spec_dspec _ _ _ (verify_expanded_spec havx h P K L ZP CT OM W1P TAU G2 γ B hK hL hZ
      hCT hO hW1P hG hT hγ hγv hLv hKv hKW hCTv hTv pk a ha Ahat hAl hA kept t1Hat ht1 mu sig hsig hh bound c hc
      z zHat hzl hz)) fun r hr => ⟨bound, c, hc, hr⟩
  unfold mid.mldsa.verify_expanded
  simp only [hK, hL, hZ, hCT, bind_ok]
  have hLZ : L.val * ZP.val ≤ sig.length := by omega
  step*
  have hsv : s.val = sig.val.take CT.val := by rw [s_post, List.slice, List.drop_zero, Nat.sub_zero]
  refine WP.dspec_bind (sample_in_ball_dspec h P TAU hT hTv s) fun cr hcr => ?_
  obtain ⟨bound, c, hc, -⟩ := hcr
  exact absurd ⟨bound, c, by rw [← hsv]; exact hc⟩ hex

/-- `ExpandA` finishes within some bounds on `ρ` when rind's sampler saw 256
candidates in each entry's first `B` bytes. -/
theorem expandA_of_dspec (p : Params) (K L : Usize) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hL : 0 < L.val)
    (rho : List Byte) (B : ℕ)
    (hB : ∀ idx < K.val * L.val, 256 ≤ (accB (rind.spec.shake128 (seed rho L.val idx) B)).length) :
    ∃ (b : Bounds) (Ahat : List (List Poly)), expandA p b rho = some Ahat := by
  obtain ⟨Ahat, hA⟩ := MlDsaExpand.expandA_of_full p { sign := 0, rejBounded := 0, rejNTT := B, ball := 0 } rho
    (by omega) fun idx hidx => by
      rw [hpl]
      exact hB idx (by rw [← hpk, ← hpl]; exact hidx)
  exact ⟨_, Ahat, hA⟩

/-- `expand_public`, whenever it returns: `expand_public_spec`'s expansion, of
the `Â` that `ExpandA` returns within some bounds. -/
theorem expand_public_dspec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig)
    (K L : Usize) (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (pk : Slice U8) (hpk : 32 + 320 * K.val ≤ pk.length) (p : Params) (hpk' : p.k = K.val) (hpl : p.ℓ = L.val) :
    mid.mldsa.expand_public P pk ⦃ s => ∃ (b : Bounds) (Ahat : List (List Poly)), expandA p b (bv (pk.val.take 32)) = some Ahat ∧
      s.length = K.val * L.val + K.val ∧
      (∀ i < K.val, ∀ m < L.val, ∀ j < 256,
        ((s.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ)) ∧
      ∀ i < K.val, nttPoly (s.val[K.val * L.val + i]!) = t1Row pk.val i ∧
        ∀ j < 256, |((s.val[K.val * L.val + i]!).val[j]!).val| ≤ 75423752 ⦄div := by
  rcases Classical.em (∃ (b : Bounds) (Ahat : List (List Poly)), expandA p b (bv (pk.val.take 32)) = some Ahat)
    with hex | hex
  · obtain ⟨b, Ahat, hA⟩ := hex
    exact WP.dspec_mono (WP.spec_dspec _ _ _ (expand_public_spec havx h P K L hK hL hKv hLv pk hpk p b hpk' hpl
      Ahat hA)) fun s hs => ⟨b, Ahat, hA, hs⟩
  unfold mid.mldsa.expand_public mid.mldsa.public_expansion_len
  simp only [hK, hL, bind_ok]
  have hclone : low.generic.mldsa_poly.MldsaPoly.Insts.CoreCloneClone.clone
      low.generic.mldsa_poly.MldsaPoly.ZERO = ok low.generic.mldsa_poly.MldsaPoly.ZERO := rfl
  have hKL : K.val * L.val ≤ 64 := Nat.mul_le_mul hKv hLv.2
  step*
  simp only [alloc.vec.Vec.into_boxed_slice, lift, bind_ok, mid.mldsa.SEED_LEN, Std.Array.to_slice_mut]
  step as ⟨s1, hs1, hs1l⟩
  step as ⟨s2, hs2⟩
  have hvd : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  have hvl : v.deref.length = K.val * L.val + K.val := by
    rw [show v.deref.length = v.deref.val.length from rfl, hvd, v_post, List.length_replicate, i3_post, x_post]
  step as ⟨s3, back, hs3, hs3l, hback⟩
  have hrho : bv ((Array.repeat 32#usize 0#u8).from_slice s2).val = bv (pk.val.take 32) := by
    rw [Std.Array.from_slice_val _ _ (by rw [hs2]; exact hs1l), hs2, hs1, List.slice, List.drop_zero,
      Nat.sub_zero]
  refine WP.dspec_bind (expand_a_dspec havx h P K L hK hL hKv hLv _ s3 (by rw [hs3l, i2_post])) fun s4 hs4 => ?_
  obtain ⟨-, Bn, hB⟩ := hs4
  rw [hrho] at hB
  exact absurd (expandA_of_dspec p K L hpk' hpl hLv.1 _ Bn hB) hex

/-- `verify_internal`'s expansion of `Â` when it keeps none, whenever it
returns: of the `Â` that `ExpandA` returns within some bounds. -/
theorem fresh_dspec (havx : MlDsaRoutines.HasAvx2) {β : Type} (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig)
    (K L : Usize) (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (pk : Slice U8) (hpk : 32 ≤ pk.length)
    (p : Params) (hpk' : p.k = K.val) (hpl : p.ℓ = L.val) (i10 : Usize) (hi10 : i10.val = K.val * L.val)
    (cont : Slice Coeffs → Result β) (Post : β → Prop)
    (hcont : ∀ (b : Bounds) (Ahat : List (List Poly)) (a : Slice Coeffs),
      expandA p b (bv (pk.val.take 32)) = some Ahat → a.length = K.val * L.val →
      (∀ i < K.val, ∀ m < L.val, ∀ j < 256,
        ((a.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ)) → cont a ⦃ Post ⦄div) :
    (do
      let (s3, to_slice_mut_back) ← lift (Array.repeat 32#usize 0#u8).to_slice_mut
      let s4 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 32#usize } pk
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let a ← alloc.vec.from_elem_global low.generic.mldsa_poly.MldsaPoly.Insts.CoreCloneClone
        low.generic.mldsa_poly.MldsaPoly.ZERO i10
      let (s6, deref_mut_back) ← lift a.deref_mut
      let s7 ← mid.mldsa.expand_a P (to_slice_mut_back s5) s6
      cont (deref_mut_back s7).deref) ⦃ Post ⦄div := by
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  have hclone : low.generic.mldsa_poly.MldsaPoly.Insts.CoreCloneClone.clone
      low.generic.mldsa_poly.MldsaPoly.ZERO = ok low.generic.mldsa_poly.MldsaPoly.ZERO := rfl
  step as ⟨s4, hs4, hs4l⟩
  step as ⟨s5, hs5⟩
  step as ⟨v, hv, hvl⟩
  simp only [alloc.vec.Vec.deref_mut]
  have hrho : bv ((Array.repeat 32#usize 0#u8).from_slice s5).val = bv (pk.val.take 32) := by
    rw [Std.Array.from_slice_val _ _ (by rw [hs5]; exact hs4l), hs5, hs4, List.slice, List.drop_zero,
      Nat.sub_zero]
  rcases Classical.em (∃ (b : Bounds) (Ahat : List (List Poly)), expandA p b (bv (pk.val.take 32)) = some Ahat)
    with hex | hex
  · obtain ⟨b, Ahat, hA⟩ := hex
    step with expand_a_spec havx h P K L hK hL hKv hLv _ v.slice (by rw [← hi10, ← hvl]; rfl) p b hpk' hpl Ahat
      (by rw [hrho]; exact hA) as ⟨s7, hs7l, hs7⟩
    have hdv : (alloc.vec.Vec.deref ({ slice := s7 } : alloc.vec.Vec Coeffs)).val = s7.val := by
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
    apply hcont b Ahat _ hA
    · rw [show (alloc.vec.Vec.deref ({ slice := s7 } : alloc.vec.Vec Coeffs)).length =
        (alloc.vec.Vec.deref ({ slice := s7 } : alloc.vec.Vec Coeffs)).val.length from rfl, hdv,
        show s7.val.length = s7.length from rfl, hs7l, ← hi10, ← hvl]
      rfl
    · rw [hdv]
      exact hs7
  refine WP.dspec_bind (expand_a_dspec havx h P K L hK hL hKv hLv _ v.slice (by rw [← hi10, ← hvl]; rfl))
    fun s7 hs7 => ?_
  obtain ⟨-, Bn, hB⟩ := hs7
  rw [hrho] at hB
  exact absurd (expandA_of_dspec p K L hpk' hpl hLv.1 _ Bn hB) hex

/-- What `verify_internal` checks before it samples: the lengths, `z`'s norm,
and the hints' encoding. -/
def Checks (pk sig : Slice U8) (K L ZP CT OM bits : ℕ) (N : ℤ) : Prop :=
  pk.length = 32 + 320 * K ∧ sig.length = CT + L * ZP + OM + K ∧
    (∀ k < L, ∀ i < 256, |zInts sig.val CT ZP bits k i| < N) ∧ HintsOk (bv (sig.val.drop (CT + L * ZP))) OM K

/-- `verify_internal`, whenever it returns: it refuses what fails its checks
before sampling (`Checks`), and otherwise returns `verify_internal_spec`'s
verdict for the `Â` and `c` that `ExpandA` and `SampleInBall` return within
some bounds. It assumes no bounds. -/
theorem verify_internal_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 G B : I32) (bits : U32) (γ Bw : ℕ)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG2 : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B) (hbits : P.GAMMA1_BITS = ok bits)
    (hbv : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1))
    (hGv : G.val = 2 ^ bits.val) (hBv : 0 ≤ B.val ∧ B.val < G.val)
    (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ Bw = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ Bw = 15))
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256) (hOv : OM.val ≤ 100)
    (pk : Slice U8) (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs)))
    (hown : Owned P expanded pk) (mu : Std.Array U8 64#usize) (sig : Slice U8)
    (p : Params) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) :
    mid.mldsa.verify_internal P pk expanded mu sig ⦃ r =>
      (¬Checks pk sig K.val L.val ZP.val CT.val OM.val bits.val (G.val - B.val) → r = .Err .BadSignature) ∧
      (Checks pk sig K.val L.val ZP.val CT.val OM.val bits.val (G.val - B.val) →
        ∃ (b : Bounds) (Ahat : List (List Poly)) (c : IPoly), expandA p b (bv (pk.val.take 32)) = some Ahat ∧
          sampleInBall TAU.val b.ball (bv (sig.val.take CT.val)) = some c ∧
          r = if bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
            simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
              (wApprox (Ahat[i]!) (zHatOf sig.val CT.val ZP.val bits.val L.val) (ntt (toRq c))
                (t1Row pk.val i))) Bw) CT.val then .Ok () else .Err .BadSignature) ⦄div := by
  unfold mid.mldsa.verify_internal
  obtain ⟨g, hg⟩ := hmcdt
  simp only [hg, bind_ok, mid.mldsa.public_key_len, mid.mldsa.signature_len, hK, hL, hZ, hCT, hO,
    mid.mldsa.T1_PACKED, mid.mldsa.SEED_LEN]
  have hZPv : ZP.val ≤ 640 := by omega
  have hL7 : L.val ≤ 7 := by omega
  have hLZ : L.val * ZP.val ≤ 4480 := Nat.mul_le_mul hL7 hZPv
  step as ⟨x1, hx1⟩
  step as ⟨i1, hi1⟩
  split
  · rename_i hne
    rw [len_bne] at hne
    exact (WP.dspec_ok _).mpr ⟨fun _ => rfl, fun hc => absurd hc.1 (by omega)⟩
  rename_i hne
  rw [len_bne, not_not] at hne
  have hpkl : pk.length = 32 + 320 * K.val := by omega
  step as ⟨x2, hx2⟩
  step as ⟨x3, hx3⟩
  step as ⟨x4, hx4⟩
  step as ⟨i3, hi3⟩
  split
  · rename_i hne2
    rw [len_bne] at hne2
    exact (WP.dspec_ok _).mpr ⟨fun _ => rfl, fun hc => absurd hc.2.1 (by omega)⟩
  rename_i hne2
  rw [len_bne, not_not] at hne2
  have hsigl : sig.length = CT.val + L.val * ZP.val + OM.val + K.val := by omega
  step as ⟨s, zback, hsz, hsl, hzback⟩
  step with unpack_signature_z_spec havx P L ZP CT G B bits hL hZ hCT hG hB hbits hbv hZP hGv hBv sig
    (by omega) s hsl as ⟨bz, s1, hbz, hz1⟩
  split
  swap
  · rename_i hbf
    exact (WP.dspec_ok _).mpr ⟨fun _ => rfl, fun hc => absurd (hbz.2 hc.2.2.1) (by simp [hbf])⟩
  rename_i hbt
  obtain ⟨hs1l, hs1⟩ := hz1 hbt
  have hzn := hbz.1 hbt
  step as ⟨i6, hi6⟩
  step as ⟨i8, hi8⟩
  step as ⟨s2, hs2, hs2l⟩
  have hs2v : s2.val = sig.val.drop (CT.val + L.val * ZP.val) := by rw [hs2, hi8, hi6]
  step with hints_valid_spec P K OM hK hO s2 (by rw [hs2l, hi8, hi6]; omega) as ⟨b1, hb1⟩
  rw [hs2v] at hb1
  split
  swap
  · rename_i hbf
    exact (WP.dspec_ok _).mpr ⟨fun _ => rfl, fun hc => absurd (hb1.2 hc.2.2.2) (by simp [hbf])⟩
  rename_i hbt1
  have hh := hb1.1 hbt1
  have hpre : Checks pk sig K.val L.val ZP.val CT.val OM.val bits.val (G.val - B.val) := ⟨hpkl, hsigl, hzn, hh⟩
  have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv hL7
  step as ⟨i10, hi10⟩
  -- What the cache keeps, if anything.
  let ExpOk : Slice Coeffs → Prop := fun e => ∃ (b : Bounds) (Ahat : List (List Poly)), expandA p b (bv (pk.val.take 32)) = some Ahat ∧
    e.length = K.val * L.val + K.val ∧
    (∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((e.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ)) ∧
    ∀ i < K.val, nttPoly (e.val[K.val * L.val + i]!) = t1Row pk.val i ∧
      ∀ j < 256, |((e.val[K.val * L.val + i]!).val[j]!).val| ≤ 75423752
  have hcl : mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
      P pk () ⦃ fun m => ∀ e, m = some e → ExpOk e ⦄div := by
    unfold mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
    step with expand_public_dspec havx h P K L hK hL hKv ⟨by omega, by omega⟩ pk (by omega) p hpk hpl
      as ⟨e, b, Ahat, hA, he1, he2, he3⟩
    refine (WP.dspec_ok _).mpr fun e' he' => ?_
    cases he'
    exact ⟨b, Ahat, hA, he1, he2, he3⟩
  step with kept_div_of_owned P expanded pk hown _ hcl as ⟨o, ho⟩
  -- `z`, and the rest of `verify_expanded`'s arguments.
  have hz : ∀ m < L.val, nttPoly ((zback s1).val[m]!) = (zHatOf sig.val CT.val ZP.val bits.val L.val)[m]! ∧
      ∀ j < 256, |(((zback s1).val[m]!).val[j]!).val| ≤ 75423752 := by
    intro m hm
    have e : (zback s1).val[m]! = s1.val[m]! := by
      rw [hzback, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega,
        by rw [Nat.sub_zero, show s1.val.length = s1.length from rfl, hs1l]; exact hm, by simp; omega⟩,
        Nat.sub_zero]
    have hzget : (zHatOf sig.val CT.val ZP.val bits.val L.val)[m]! =
        ntt (rind.spec.s2n.mldsa.poly (zInts sig.val CT.val ZP.val bits.val m)) := by
      unfold zHatOf
      rw [getElem!_pos _ m (by simp; omega)]
      simp
    rw [e, hzget]
    exact hs1 m hm
  have hzl : (zHatOf sig.val CT.val ZP.val bits.val L.val).length = L.val := by simp [zHatOf]
  let t1Hat := (List.range K.val).map (t1Row pk.val)
  have ht1get : ∀ i < K.val, t1Hat[i]! = t1Row pk.val i := fun i hi => by
    rw [getElem!_pos _ i (by simp [t1Hat]; omega)]
    simp [t1Hat]
  -- Each path ends in `verify_expanded`'s verdict for some `Â` and `c`.
  have fin : ∀ (b : Bounds) Ahat, expandA p b (bv (pk.val.take 32)) = some Ahat →
      ∀ bound c (r : core.result.Result Unit error.Error),
      sampleInBall TAU.val bound (bv (sig.val.take CT.val)) = some c →
      (r = if bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
          simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
            (wApprox (Ahat[i]!) (zHatOf sig.val CT.val ZP.val bits.val L.val) (ntt (toRq c)) (t1Hat[i]!))) Bw)
          CT.val then .Ok () else .Err .BadSignature) →
      (¬Checks pk sig K.val L.val ZP.val CT.val OM.val bits.val (G.val - B.val) → r = .Err .BadSignature) ∧
      (Checks pk sig K.val L.val ZP.val CT.val OM.val bits.val (G.val - B.val) →
        ∃ (b : Bounds) (Ahat : List (List Poly)) (c : IPoly), expandA p b (bv (pk.val.take 32)) = some Ahat ∧
          sampleInBall TAU.val b.ball (bv (sig.val.take CT.val)) = some c ∧
          r = if bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
            simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
              (wApprox (Ahat[i]!) (zHatOf sig.val CT.val ZP.val bits.val L.val) (ntt (toRq c))
                (t1Row pk.val i))) Bw) CT.val then .Ok () else .Err .BadSignature) := by
    intro b Ahat hA bound c r hc hr
    refine ⟨fun hn => absurd hpre hn, fun _ => ⟨{ b with ball := bound }, Ahat, c, hA, hc, ?_⟩⟩
    rw [hr, flatMap_range_congr _ _ K.val fun i hi => by rw [ht1get i hi]]
  have hshape : ∀ (b : Bounds) Ahat, expandA p b (bv (pk.val.take 32)) = some Ahat →
      ∀ i < K.val, (Ahat[i]!).length = L.val := fun b Ahat hA => by
    obtain ⟨-, hAl⟩ := expandA_shape p b _ Ahat hA
    rw [hpk, hpl] at hAl
    exact hAl
  have hfresh := fresh_dspec havx h P K L hK hL hKv ⟨by omega, by omega⟩ pk (by omega) p hpk hpl i10 hi10
    (fun a => mid.mldsa.verify_expanded P pk a none mu sig (zback s1)) _ fun b Ahat a hA ha hAa =>
      WP.dspec_mono (verify_expanded_dspec havx h P K L ZP CT OM W1P TAU G2 γ Bw hK hL hZ hCT hO hW1P hG2 hT
        hγ hγv hLv hKv hKW hCTv hTv pk a (by omega) Ahat (hshape b Ahat hA) hAa none t1Hat ⟨by omega, ht1get⟩
        mu sig hsigl hh (zback s1) _ hzl hz) fun r ⟨bound, c, hc, hr⟩ => fin b Ahat hA bound c r hc hr
  rcases ho with rfl | ⟨m, rfl, hm⟩
  · exact hfresh
  cases m with
  | none => exact hfresh
  | some kept =>
    obtain ⟨b, Ahat, hA, hkl, hkA, hkT⟩ := hm kept rfl
    simp only
    step as ⟨s3, hs3, hs3l⟩
    step as ⟨s4, hs4, hs4l⟩
    have hs3A : ∀ i < K.val, ∀ m < L.val, ∀ j < 256,
        ((s3.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ) := by
      intro i hi m hm j hj
      have hidx : i * L.val + m < K.val * L.val := by
        have := Nat.mul_le_mul_right L.val (show i + 1 ≤ K.val by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      rw [hs3, List.getElem!_slice _ _ _ _ ⟨by rw [hi10, show kept.val.length = kept.length from rfl]; omega,
        by rw [hi10]; omega⟩, Nat.zero_add]
      exact hkA i hi m hm j hj
    have ht1 : T1Source pk (some s4) K.val t1Hat := by
      refine ⟨by rw [hs4l, hi10]; omega, fun i hi => ?_⟩
      have e : s4.val[i]! = kept.val[K.val * L.val + i]! := by
        rw [hs4, List.getElem!_drop, hi10]
      rw [e, ht1get i hi]
      exact hkT i hi
    exact WP.dspec_mono (verify_expanded_dspec havx h P K L ZP CT OM W1P TAU G2 γ Bw hK hL hZ hCT hO hW1P hG2 hT
      hγ hγv hLv hKv hKW hCTv hTv pk s3 (by rw [hs3l, hi10]) Ahat (hshape b Ahat hA) hs3A (some s4) t1Hat ht1 mu
      sig hsigl hh (zback s1) _ hzl hz) fun r ⟨bound, c, hc, hr⟩ => fin b Ahat hA bound c r hc hr

end MlDsaVerify
