module
public import Rind.X86_64.MlKemPortableNtt
public import Rind.S2nMlKem
public import Rind.X86_64.MlKemRoutines
@[expose] public section

open Aeneas Aeneas.Std Result Spec.MLKEM rind.spec.mlkem rind.spec.s2n rind.x86_64.mlkem

/-!
# The portable mulcache and base multiplication

`low::generic::mlkem_poly`'s mulcache and base multiplication, which x86_64
runs without AVX2, keep a polynomial in the NTT domain in FIPS 203's order.

* `mlkem_mulcache_compute_spec`: entry `i` of the mulcache is coefficient
  `2 * i + 1` times the root `MultiplyNTTs` multiplies pair `i` by
  (`CacheHolds`).
* `mlkem_basemul_k2_spec`, `mlkem_basemul_k3_spec`, `mlkem_basemul_k4_spec`:
  the scalar product of two, three, or four pairs, `MultiplyNTTs` summed,
  times `2 ^ -16`, each first factor's coefficients at most `2 ^ 12` in
  magnitude and each second factor's mulcache beside it. One loop runs all
  three (`basemul_loop_spec`): each of its two sums, of at most eight
  products below `2 ^ 27` in magnitude, stays inside `i32`.
-/

namespace rind.x86_64.MlKemPortable

open mlkem.low.generic.mlkem_poly MlKemCoding
open low.generic.mlkem (MlkemPoly MlkemMulCache)

/-- `t` is `F`'s mulcache in FIPS 203's order: entry `i` is coefficient
`2 * i + 1` times the root `MultiplyNTTs` multiplies pair `i` by. -/
def CacheHolds (t : List I16) (F : Polynomial) : Prop :=
  ∀ i < 128, ((t[i]!).val : Zq) = F[2 * i + 1]! * ζ ^ (2 * bitRev 7 i + 1)

/-- The mulcache's roots: the table's last 64 entries' roots, and their
negations, are `MultiplyNTTs`'s roots for even and odd pairs. -/
theorem mulcache_roots : ∀ i < 64, ζ ^ bitRev 7 (64 + i) = ζ ^ (2 * bitRev 7 (2 * i) + 1) ∧
    -ζ ^ bitRev 7 (64 + i) = ζ ^ (2 * bitRev 7 (2 * i + 1) + 1) := by
  decide +kernel

theorem zetas_neg : ∀ k < 128, (⟨-(ZETAS.val[k]!).bv⟩ : I16).val = -(ZETAS.val[k]!).val := by
  unfold ZETAS
  decide +kernel

theorem cast_set_get (x : MlkemMulCache) (i : Usize) (v : I16) (p : ℕ) (hi : i.val < 128) :
    (x.set i v).val[p]! = if p = i.val then v else x.val[p]! := by
  rw [Array.set_val_eq]
  split_ifs with h
  · subst h; exact getElem!_set_self _ _ _ (by simpa using hi)
  · exact getElem!_set_ne _ _ _ _ (Ne.symm h)

theorem mulcache_loop_spec (a : MlkemPoly) (F : Polynomial) (h : ∀ p < 256, ((a.val[p]!).val : Zq) = F[p]!)
    (iter : core.ops.range.Range Usize) (x : MlkemMulCache) (he : iter.end.val = 64) (hs : iter.start.val = 0) :
    mlkem_mulcache_compute_loop iter x a ⦃ r => CacheHolds r.val F ⦄ := by
  unfold mlkem_mulcache_compute_loop
  apply range_loop' 64 (fun i (s : MlkemMulCache × MlkemPoly) => s.2 = a ∧
      ∀ q < 2 * i, ((s.1.val[q]!).val : Zq) = F[2 * q + 1]! * ζ ^ (2 * bitRev 7 q + 1))
    (fun r => CacheHolds r.val F) (fun (iter1, x1, a1) => mlkem_mulcache_compute_loop.body iter1 x1 a1) ?_
    iter (x, a) he (by omega) ⟨rfl, by rw [hs]; intro q hq; omega⟩
  rintro it ⟨x, a'⟩ he hle ⟨rfl, hinv⟩
  unfold mlkem_mulcache_compute_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only
    set i := it.start.val with hidef
    step as ⟨i1, hi1⟩
    step as ⟨zeta, hzeta⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨c1, hc1⟩
    step with fqmul_spec' as ⟨v1, _, hv1⟩
    step as ⟨i6, hi6⟩
    step as ⟨x1, hx1⟩
    step as ⟨i7, hi7⟩
    step as ⟨c3, hc3⟩
    unfold core.num.I16.wrapping_neg
    simp only [bind_ok]
    step with fqmul_spec' as ⟨v2, _, hv2⟩
    step as ⟨i11, hi11⟩
    step as ⟨x2, hx2⟩
    have hz : zeta = ZETAS.val[64 + i]! := by
      rw [hzeta, ← getElem!_pos, hi1]
    obtain ⟨hr0, hr1⟩ := mulcache_roots i (by omega)
    have hc1v : c1 = a'.val[4 * i + 1]! := by rw [hc1, ← getElem!_pos, hi3, hi2]
    have hc3v : c3 = a'.val[4 * i + 3]! := by rw [hc3, ← getElem!_pos, hi7, hi2]
    have he1v : ((v1.val : ℤ) : Zq) = F[2 * (2 * i) + 1]! * ζ ^ (2 * bitRev 7 (2 * i) + 1) := by
      rw [fqmul_zeta (by omega) hz hv1, hc1v, h _ (by omega), ← hr0]
      ring_nf
    have he2v : ((v2.val : ℤ) : Zq) = F[2 * (2 * i + 1) + 1]! * ζ ^ (2 * bitRev 7 (2 * i + 1) + 1) := by
      apply unit_65536.mul_left_cancel
      rw [hv2, hc3v, h _ (by omega)]
      rw [show (⟨-zeta.bv⟩ : I16).val = -zeta.val by rw [hz]; exact zetas_neg _ (by omega)]
      push_cast
      rw [hz, zetas_mont _ (by omega), ← hr1, show (65536 : Zq) = 2285 by decide]
      ring_nf
    refine ⟨by rw [he1]; exact he, hst, by omega, fun q hq => ?_⟩
    rw [hst] at hq
    have hget : x2.val[q]! = if q = 2 * i + 1 then v2 else if q = 2 * i then v1 else x.val[q]! := by
      rw [hx2, cast_set_get _ _ _ _ (by omega), hx1, cast_set_get _ _ _ _ (by omega), hi11, hi6]
    rw [hget]
    split_ifs with h1 h2
    · subst h1; exact he2v
    · subst h2; exact he1v
    · exact hinv q (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    intro q hq
    exact hinv q (by omega)

/-- `mlkem_mulcache_compute` is the mulcache of a polynomial in FIPS 203's order. -/
theorem mlkem_mulcache_compute_spec (x : MlkemMulCache) (a : MlkemPoly) (F : Polynomial)
    (h : ∀ p < 256, ((a.val[p]!).val : Zq) = F[p]!) :
    mlkem_mulcache_compute x a ⦃ r => CacheHolds r.val F ⦄ := by
  unfold mlkem_mulcache_compute
  exact mulcache_loop_spec a F h _ x rfl rfl

/-! ## Base multiplication -/

/-- Pair `i`'s even term of polynomial `k`'s product: `a₁ * bt + a₀ * b₀`. -/
def termE {K : Usize} (a b : Std.Array MlkemPoly K) (bt : Std.Array MlkemMulCache K) (i k : ℕ) : ℤ :=
  ((a.val[k]!).val[2 * i + 1]!).val * ((bt.val[k]!).val[i]!).val +
    ((a.val[k]!).val[2 * i]!).val * ((b.val[k]!).val[2 * i]!).val

/-- Pair `i`'s odd term of polynomial `k`'s product: `a₀ * b₁ + a₁ * b₀`. -/
def termO {K : Usize} (a b : Std.Array MlkemPoly K) (i k : ℕ) : ℤ :=
  ((a.val[k]!).val[2 * i]!).val * ((b.val[k]!).val[2 * i + 1]!).val +
    ((a.val[k]!).val[2 * i + 1]!).val * ((b.val[k]!).val[2 * i]!).val

theorem i32_cast_val (x : I16) (y : I32) (h : y = IScalar.cast .I32 x) : y.val = x.val := by
  simp [h]

theorem term_bound (x y : I16) (hx : |x.val| ≤ 4096) : |x.val * y.val| ≤ 134217728 := by
  have hy := i16_bounds y
  rw [abs_mul]
  exact mul_le_mul hx (abs_le.mpr ⟨hy.1, by omega⟩) (abs_nonneg _) (by norm_num)

theorem basemul_inner_spec {K : Usize} (hK : K.val ≤ 4) (a b : Std.Array MlkemPoly K)
    (bt : Std.Array MlkemMulCache K) (ha : ∀ k < K.val, ∀ p < 256, |((a.val[k]!).val[p]!).val| ≤ 4096)
    (iu : Usize) (i : ℕ) (hi : iu.val = i) (hi128 : i < 128)
    (iter : core.ops.range.Range Usize) (t0 t1 : I32) (he : iter.end = K) (hs : iter.start.val = 0)
    (h0 : t0.val = 0) (h1 : t1.val = 0) :
    basemul_loop0_loop0 iter a b bt iu t0 t1 ⦃ res =>
      |res.1.val| ≤ 1073741824 ∧ |res.2.val| ≤ 1073741824 ∧
      res.1.val = ∑ k ∈ Finset.range K.val, termE a b bt i k ∧
        res.2.val = ∑ k ∈ Finset.range K.val, termO a b i k ⦄ := by
  unfold basemul_loop0_loop0
  apply range_loop' K.val (fun k (s : I32 × I32) => k ≤ 4 ∧
      |s.1.val| ≤ (k : ℤ) * 268435456 ∧ |s.2.val| ≤ (k : ℤ) * 268435456 ∧
      s.1.val = ∑ k' ∈ Finset.range k, termE a b bt i k' ∧ s.2.val = ∑ k' ∈ Finset.range k, termO a b i k')
    (fun res => |res.1.val| ≤ 1073741824 ∧ |res.2.val| ≤ 1073741824 ∧
        res.1.val = ∑ k ∈ Finset.range K.val, termE a b bt i k ∧
        res.2.val = ∑ k ∈ Finset.range K.val, termO a b i k)
    (fun (iter1, t01, t11) => basemul_loop0_loop0.body a b bt iu iter1 t01 t11) ?_
    iter (t0, t1) (by rw [he]) (by omega)
    ⟨by omega, by rw [hs]; simp [h0], by rw [hs]; simp [h1], by rw [hs]; simpa using h0, by rw [hs]; simpa using h1⟩
  rintro it ⟨u0, u1⟩ he' hle ⟨hk4, hb0, hb1, hu0, hu1⟩
  simp only at hu0 hu1 hb0 hb1
  unfold basemul_loop0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only
    set k := it.start.val with hkdef
    have hkK : k < K.val := by omega
    have hak := ha k hkK
    step*
    have hmp' : mp = a.val[k]! := by rw [mp_post]; exact (getElem!_pos _ _ _).symm
    have hmp1' : mp1 = b.val[k]! := by rw [mp1_post]; exact (getElem!_pos _ _ _).symm
    have hmmc' : mmc = bt.val[k]! := by rw [mmc_post]; exact (getElem!_pos _ _ _).symm
    have e2 : i2 = (a.val[k]!).val[2 * i]! := by rw [i2_post, ← getElem!_pos, i1_post, hi, hmp']
    have e4 : i4 = (a.val[k]!).val[2 * i + 1]! := by rw [i4_post, ← getElem!_pos, i3_post, i1_post, hi, hmp']
    have e5 : i5 = (b.val[k]!).val[2 * i]! := by rw [i5_post, ← getElem!_pos, i1_post, hi, hmp1']
    have e7 : i7 = (b.val[k]!).val[2 * i + 1]! := by rw [i7_post, ← getElem!_pos, i6_post, i1_post, hi, hmp1']
    have e8 : i8 = (bt.val[k]!).val[i]! := by rw [i8_post, ← getElem!_pos, hi, hmmc']
    have hA0 : |i2.val| ≤ 4096 := by rw [e2]; exact hak _ (by omega)
    have hA1 : |i4.val| ≤ 4096 := by rw [e4]; exact hak _ (by omega)
    have va0 := i32_cast_val _ _ a0_post
    have va1 := i32_cast_val _ _ a1_post
    have vb0 := i32_cast_val _ _ b0_post
    have vb1 := i32_cast_val _ _ b1_post
    have vc := i32_cast_val _ _ i9_post
    have m1 := abs_le.mp (term_bound i4 i8 hA1)
    have m2 := abs_le.mp (term_bound i2 i5 hA0)
    have m3 := abs_le.mp (term_bound i2 i7 hA0)
    have m4 := abs_le.mp (term_bound i4 i5 hA1)
    have hb0' := abs_le.mp hb0
    have hb1' := abs_le.mp hb1
    have hk3 : (k : ℤ) ≤ 3 := by omega
    have v10 : i10.val = i4.val * i8.val := by
      rw [i10_post, core.num.I32.wrapping_mul_val_eq, va1, vc]; exact bmod32_eq (by omega) (by omega)
    have v12 : i12.val = i2.val * i5.val := by
      rw [i12_post, core.num.I32.wrapping_mul_val_eq, va0, vb0]; exact bmod32_eq (by omega) (by omega)
    have v13 : i13.val = i2.val * i7.val := by
      rw [i13_post, core.num.I32.wrapping_mul_val_eq, va0, vb1]; exact bmod32_eq (by omega) (by omega)
    have v15 : i15.val = i4.val * i5.val := by
      rw [i15_post, core.num.I32.wrapping_mul_val_eq, va1, vb0]; exact bmod32_eq (by omega) (by omega)
    have v11 : i11.val = u0.val + i10.val := by
      rw [i11_post, core.num.I32.wrapping_add_val_eq]; rw [v10]; exact bmod32_eq (by linarith) (by linarith)
    have v14 : i14.val = u1.val + i13.val := by
      rw [i14_post, core.num.I32.wrapping_add_val_eq]; rw [v13]; exact bmod32_eq (by linarith) (by linarith)
    have vt0 : t01.val = i11.val + i12.val := by
      rw [t01_post, core.num.I32.wrapping_add_val_eq]; rw [v11, v10, v12]; exact bmod32_eq (by linarith) (by linarith)
    have vt1 : t11.val = i14.val + i15.val := by
      rw [t11_post, core.num.I32.wrapping_add_val_eq]; rw [v14, v13, v15]; exact bmod32_eq (by linarith) (by linarith)
    refine ⟨by rw [he1]; exact he', hst, hkK, ?_⟩
    rw [hst]
    refine ⟨by omega, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · push_cast; rw [vt0, v11, v10, v12]; linarith
    · push_cast; rw [vt0, v11, v10, v12]; linarith
    · push_cast; rw [vt1, v14, v13, v15]; linarith
    · push_cast; rw [vt1, v14, v13, v15]; linarith
    · rw [Finset.sum_range_succ, ← hu0, vt0, v11, v10, v12, termE, ← e2, ← e4, ← e5, ← e8]; ring
    · rw [Finset.sum_range_succ, ← hu1, vt1, v14, v13, v15, termO, ← e2, ← e4, ← e5, ← e7]; ring
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = K.val := by omega
    rw [this] at hu0 hu1 hb0 hb1
    have hK' : (K.val : ℤ) ≤ 4 := by omega
    exact ⟨le_trans hb0 (by nlinarith), le_trans hb1 (by nlinarith), hu0, hu1⟩

/-- Coefficient `p` of the first `K` pairs' NTT products, summed. -/
def sumAt (K : ℕ) (X Y : ℕ → Polynomial) (p : ℕ) : Zq :=
  ∑ k ∈ Finset.range K, (MultiplyNTTs (X k) (Y k))[p]!

theorem basemul_loop_spec {K : Usize} (hK : K.val ≤ 4) (a b : Std.Array MlkemPoly K)
    (bt : Std.Array MlkemMulCache K)
    (X Y : ℕ → Polynomial) (ha : ∀ k < K.val, ∀ p < 256, |((a.val[k]!).val[p]!).val| ≤ 4096)
    (hX : ∀ k < K.val, ∀ p < 256, ((((a.val[k]!).val[p]!).val : ℤ) : Zq) = (X k)[p]!)
    (hY : ∀ k < K.val, ∀ p < 256, ((((b.val[k]!).val[p]!).val : ℤ) : Zq) = (Y k)[p]!)
    (hT : ∀ k < K.val, CacheHolds (bt.val[k]!).val (Y k))
    (iter : core.ops.range.Range Usize) (r : MlkemPoly) (he : iter.end.val = 128) (hs : iter.start.val = 0) :
    basemul_loop0 iter r a b bt ⦃ r' =>
      ∀ p < 256, (2 : Zq) ^ 16 * (((r'.val[p]!).val : ℤ) : Zq) = sumAt K.val X Y p ⦄ := by
  unfold basemul_loop0
  apply range_loop' 128 (fun i (r : MlkemPoly) =>
      ∀ q < 2 * i, (2 : Zq) ^ 16 * (((r.val[q]!).val : ℤ) : Zq) = sumAt K.val X Y q)
    (fun r' => ∀ p < 256, (2 : Zq) ^ 16 * (((r'.val[p]!).val : ℤ) : Zq) = sumAt K.val X Y p)
    (fun (iter1, r1) => basemul_loop0.body a b bt iter1 r1) ?_
    iter r he (by omega) (by rw [hs]; intro q hq; omega)
  intro it r he hle hinv
  unfold basemul_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only
    set i := it.start.val with hidef
    step with basemul_inner_spec (K := K) hK a b bt ha it.start i rfl (by omega)
      { start := 0#usize, «end» := K } 0#i32 0#i32 rfl (by simp) (by simp) (by simp)
      as ⟨t0, t1, hb0, hb1, ht0, ht1⟩
    step with montgomery_reduce_spec' t0 (le_trans hb0 (by norm_num)) as ⟨m0, _, hm0⟩
    step as ⟨i2, hi2⟩
    step as ⟨a1, ha1⟩
    step with montgomery_reduce_spec' t1 (le_trans hb1 (by norm_num)) as ⟨m1, _, hm1⟩
    step as ⟨i4, hi4⟩
    step as ⟨a2, ha2⟩
    have h16 : (2 : Zq) ^ 16 = 65536 := by decide
    rw [← hidef] at ht0 ht1
    have hE : (2 : Zq) ^ 16 * ((m0.val : ℤ) : Zq) = sumAt K.val X Y (2 * i) := by
      rw [h16, hm0, ht0, sumAt]
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [multiplyNTTs_even _ _ i (by omega), termE]
      push_cast
      simp only [hX k hk' (2 * i) (by omega), hX k hk' (2 * i + 1) (by omega), hY k hk' (2 * i) (by omega),
        hT k hk' i (by omega)]
      ring
    have hO : (2 : Zq) ^ 16 * ((m1.val : ℤ) : Zq) = sumAt K.val X Y (2 * i + 1) := by
      rw [h16, hm1, ht1, sumAt]
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [multiplyNTTs_odd _ _ i (by omega), termO]
      push_cast
      simp only [hX k hk' (2 * i) (by omega), hX k hk' (2 * i + 1) (by omega), hY k hk' (2 * i) (by omega),
        hY k hk' (2 * i + 1) (by omega)]
    refine ⟨by rw [he1]; exact he, hst, by omega, fun q hq => ?_⟩
    rw [hst] at hq
    have hget : a2.val[q]! = if q = 2 * i + 1 then m1 else if q = 2 * i then m0 else r.val[q]! := by
      rw [ha2, array_set_get _ _ _ _ (by omega), ha1, array_set_get _ _ _ _ (by omega), hi4, hi2]
    rw [hget]
    split_ifs with h1 h2
    · subst h1; exact hO
    · subst h2; exact hE
    · exact hinv q (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    intro q hq
    exact hinv q (by omega)

/-- `mlkem_basemul_k2` is the scalar product of two pairs of polynomials in
FIPS 203's order, `MultiplyNTTs` summed, times `2 ^ -16`: each first factor's
coefficients at most `2 ^ 12` in magnitude, and each second factor's mulcache
beside it. -/
theorem mlkem_basemul_k2_spec (r : MlkemPoly) (a b : Std.Array MlkemPoly 2#usize)
    (bt : Std.Array MlkemMulCache 2#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 2, ∀ p < 256, |((a.val[k]!).val[p]!).val| ≤ 4096)
    (hX : ∀ k < 2, ∀ p < 256, ((((a.val[k]!).val[p]!).val : ℤ) : Zq) = (X k)[p]!)
    (hY : ∀ k < 2, ∀ p < 256, ((((b.val[k]!).val[p]!).val : ℤ) : Zq) = (Y k)[p]!)
    (hT : ∀ k < 2, CacheHolds (bt.val[k]!).val (Y k)) :
    mlkem_basemul_k2 r a b bt ⦃ r' => ∀ p < 256, (2 : Zq) ^ 16 * (((r'.val[p]!).val : ℤ) : Zq) =
      (MultiplyNTTs (X 0) (Y 0) + MultiplyNTTs (X 1) (Y 1))[p]! ⦄ := by
  unfold mlkem_basemul_k2 basemul
  refine WP.spec_mono (basemul_loop_spec (by simp) a b bt X Y ha hX hY hT _ r rfl rfl) fun r' hr p hp => ?_
  rw [hr p hp, MlKemRoutines.add_get _ _ _ hp]
  simp [sumAt, Finset.sum_range_succ]

/-- `mlkem_basemul_k3`, of three pairs, as `mlkem_basemul_k2_spec` states. -/
theorem mlkem_basemul_k3_spec (r : MlkemPoly) (a b : Std.Array MlkemPoly 3#usize)
    (bt : Std.Array MlkemMulCache 3#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 3, ∀ p < 256, |((a.val[k]!).val[p]!).val| ≤ 4096)
    (hX : ∀ k < 3, ∀ p < 256, ((((a.val[k]!).val[p]!).val : ℤ) : Zq) = (X k)[p]!)
    (hY : ∀ k < 3, ∀ p < 256, ((((b.val[k]!).val[p]!).val : ℤ) : Zq) = (Y k)[p]!)
    (hT : ∀ k < 3, CacheHolds (bt.val[k]!).val (Y k)) :
    mlkem_basemul_k3 r a b bt ⦃ r' => ∀ p < 256, (2 : Zq) ^ 16 * (((r'.val[p]!).val : ℤ) : Zq) =
      (MultiplyNTTs (X 0) (Y 0) + MultiplyNTTs (X 1) (Y 1) + MultiplyNTTs (X 2) (Y 2))[p]! ⦄ := by
  unfold mlkem_basemul_k3 basemul
  refine WP.spec_mono (basemul_loop_spec (by simp) a b bt X Y ha hX hY hT _ r rfl rfl) fun r' hr p hp => ?_
  rw [hr p hp, MlKemRoutines.add_get _ _ _ hp, MlKemRoutines.add_get _ _ _ hp]
  simp [sumAt, Finset.sum_range_succ]

/-- `mlkem_basemul_k4`, of four pairs, as `mlkem_basemul_k2_spec` states. -/
theorem mlkem_basemul_k4_spec (r : MlkemPoly) (a b : Std.Array MlkemPoly 4#usize)
    (bt : Std.Array MlkemMulCache 4#usize)
    (X Y : ℕ → Polynomial) (ha : ∀ k < 4, ∀ p < 256, |((a.val[k]!).val[p]!).val| ≤ 4096)
    (hX : ∀ k < 4, ∀ p < 256, ((((a.val[k]!).val[p]!).val : ℤ) : Zq) = (X k)[p]!)
    (hY : ∀ k < 4, ∀ p < 256, ((((b.val[k]!).val[p]!).val : ℤ) : Zq) = (Y k)[p]!)
    (hT : ∀ k < 4, CacheHolds (bt.val[k]!).val (Y k)) :
    mlkem_basemul_k4 r a b bt ⦃ r' => ∀ p < 256, (2 : Zq) ^ 16 * (((r'.val[p]!).val : ℤ) : Zq) =
      (MultiplyNTTs (X 0) (Y 0) + MultiplyNTTs (X 1) (Y 1) + MultiplyNTTs (X 2) (Y 2) +
        MultiplyNTTs (X 3) (Y 3))[p]! ⦄ := by
  unfold mlkem_basemul_k4 basemul
  refine WP.spec_mono (basemul_loop_spec (by simp) a b bt X Y ha hX hY hT _ r rfl rfl) fun r' hr p hp => ?_
  rw [hr p hp, MlKemRoutines.add_get _ _ _ hp, MlKemRoutines.add_get _ _ _ hp,
    MlKemRoutines.add_get _ _ _ hp]
  simp [sumAt, Finset.sum_range_succ]

end rind.x86_64.MlKemPortable
