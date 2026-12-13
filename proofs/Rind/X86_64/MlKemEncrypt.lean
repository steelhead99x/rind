module
public import Rind.X86_64.MlKemPke
public import Rind.X86_64.MlKemCbd
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n rind.x86_64.mlkem

/-!
# K-PKE's encryption on x86_64

`Decoded::kpke_encrypt` for each parameter set, over `MlKemPoly`'s vector specs and
`MlKemCbd`'s noise: given a decoded encapsulation key whose `t̂` and
transposed matrix are FIPS 203's, it is `K-PKE.Encrypt`.
-/

namespace rind.x86_64

namespace MlKemEncrypt

open MlKemCoding MlKemLayout MlKemPoly MlKemPke
open MlKemCbd (cbd cbd2 get2 sample_poly_cbd_spec try_from_mut_spec unwrap_mut_spec toVec_toList)
open low.generic.mlkem (MlkemMulCache)

/-! ## The matrix-vector product -/

theorem rank_eq (ps : ParameterSet) : mid.mlkem.rank (kkU ps) = ok (kU ps) := by
  cases ps <;> rfl

theorem kU_le (ps : ParameterSet) : (kU ps).val ≤ 4 := by cases ps <;> decide

theorem mul_and_inverse_ntt_loop_spec (hv : Simd) (ps : ParameterSet) {Enc : Type}
    (vec : mid.mlkem.Vector (Vec ps) (Cache ps) Enc)
    (h1 : IsArray vec.FixedArraySelfMlkemPolyInst) (h2 : IsArray vec.FixedArraySelf_MulCacheMlkemMulCacheInst)
    (mat : mid.mlkem.FixedArray (Mat ps) Poly)
    (a : Slice Poly) (ha : a.length = (k ps : ℕ) * k ps) (y : Vec ps)
    (yc : Cache ps) (A : ℕ → ℕ → Polynomial) (Y : ℕ → Polynomial)
    (hA : ∀ i < (k ps : ℕ), ∀ j < (k ps : ℕ), NHolds (-4096) 4096 (a.val[(k ps : ℕ) * i + j]!).val (A i j))
    (hy : ∀ j < (k ps : ℕ), NCongr (y.val[j]!).val (Y j)) (hc : ∀ j < (k ps : ℕ), CacheHolds (yc.val[j]!).val (Y j))
    (rows : Slice Poly) (hl : rows.length = k ps)
    (it : core.ops.range.Range Usize) (hs : it.start.val = 0) (he : it.end.val = k ps) :
    mid.mlkem.CoeffsMNtt.mul_and_inverse_ntt_loop mat vec it (y, ()) (yc, ()) a (kU ps) rows ⦃ r =>
      r.length = k ps ∧ ∀ i < (k ps : ℕ), NMont (r.val[i]!).val (dot (k ps) (A i) Y) ⦄ := by
  unfold mid.mlkem.CoeffsMNtt.mul_and_inverse_ntt_loop
  have hkU : (kU ps).val = k ps := kU_val ps
  have hk4 := kU_le ps
  apply WP.spec_mono (slice_loop (α := Poly) (k ps) (fun _ _ _ => True)
    (fun i _ b => NMont b.val (dot (k ps) (A i) Y)) _ ?_ rows hl (fun _ _ => trivial) it hs he)
  · intro r hr
    exact hr
  · intro it s he hs hl _
    simp only
    unfold mid.mlkem.CoeffsMNtt.mul_and_inverse_ntt_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only [h1.as_ref, h2.as_ref]
      step as ⟨r0, back, hr0, hback⟩
      subst hback
      have hbound := mul_succ_le (k ps) it.start.val (k ps) (by omega)
      have hmul : it.start.val * (kU ps).val ≤ 12 := by
        rw [hkU]
        have := Nat.mul_le_mul (show it.start.val ≤ 3 by omega) (show (k ps : ℕ) ≤ 4 by omega)
        omega
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = (k ps : ℕ) * it.start.val := by rw [hi1, hkU, Nat.mul_comm]
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = (k ps : ℕ) * it.start.val + k ps := by rw [hi2, hi1v, hkU]
      step as ⟨s, hs1, hs2⟩
      step as ⟨s1, hs1'⟩
      step as ⟨s2, hs2'⟩
      have hsl : s.length = k ps := by rw [hs2, hi2v, hi1v]; omega
      have hsv : ∀ j < (k ps : ℕ), s.val[j]! = a.val[(k ps : ℕ) * it.start.val + j]! := by
        intro j hj
        have ha' : a.val.length = (k ps : ℕ) * k ps := ha
        rw [hs1, List.getElem!_slice _ _ _ _ ⟨by rw [hi2v]; omega, by rw [hi1v, hi2v]; omega⟩, hi1v]
      step with basemul_spec hv (k ps) (rank_k ps) r0 s s1 s2 (A it.start.val) Y hsl
          (by rw [array_length s1 y hs1', kU_val]) (by rw [array_length s2 yc hs2', kU_val])
          (fun j hj => by rw [hsv j hj]; exact hA _ (by omega) j hj)
          (fun j hj p hp => by rw [hs1']; exact hy j hj p hp) (by rw [hs2']; exact hc) as ⟨a2, ha2⟩
      refine ⟨by rw [he1]; exact he, hst, by omega, by rw [set_length]; exact hl,
        by rw [set_getElem!_self _ _ _ (by omega)]; exact ha2, fun j hj => set_getElem!_ne _ _ _ _ hj⟩
    · obtain ⟨rfl, hst⟩ := ho
      apply (WP.spec_ok _).2
      exact ⟨by omega, rfl⟩

/-- `Coeffs::mul_and_inverse_ntt`: row `i`'s `NTTInv` of the scalar product of
the matrix's row `i` and `y`, given `y`'s mulcache. -/
theorem mul_and_inverse_ntt_spec (hv : Simd) (ps : ParameterSet) {Enc : Type}
    (vec : mid.mlkem.Vector (Vec ps) (Cache ps) Enc)
    (h1 : IsArray vec.FixedArraySelfMlkemPolyInst) (h2 : IsArray vec.FixedArraySelf_MulCacheMlkemMulCacheInst)
    (mat : mid.mlkem.FixedArray (Mat ps) Poly) (hm : IsArray mat)
    (a : Mat ps) (y : Vec ps)
    (yc : Cache ps) (A : ℕ → ℕ → Polynomial) (Y : ℕ → Polynomial)
    (hA : ∀ i < (k ps : ℕ), ∀ j < (k ps : ℕ), NHolds (-4096) 4096 (a.val[(k ps : ℕ) * i + j]!).val (A i j))
    (hy : ∀ j < (k ps : ℕ), NCongr (y.val[j]!).val (Y j)) (hc : ∀ j < (k ps : ℕ), CacheHolds (yc.val[j]!).val (Y j)) :
    mid.mlkem.CoeffsMNtt.mul_and_inverse_ntt mat vec (a, ()) (y, ()) (yc, ()) ⦃ r =>
      VHolds (-26631) 26631 (k ps) r.1.val (fun i => NTTInv (dot (k ps) (A i) Y)) ⦄ := by
  unfold mid.mlkem.CoeffsMNtt.mul_and_inverse_ntt
  simp only [zero_eq _ h1, hm.as_ref, h1.as_mut]
  apply spec_bind_ok
  step as ⟨sl, has⟩
  have hal : sl.length = (k ps : ℕ) * k ps := by rw [array_length sl a has, kkU_val]
  have hk : mid.mlkem.rank (Slice.len sl) = ok (kU ps) := by
    have : Slice.len sl = kkU ps := UScalar.eq_of_val_eq (by rw [Slice.len_val, hal, kkU_val])
    rw [this, rank_eq]
  rw [hk]
  apply spec_bind_ok
  step as ⟨rows, back, hrv, hrl, hback⟩
  have hrl' : rows.length = k ps := by rw [hrl, kU_val]
  step with mul_and_inverse_ntt_loop_spec hv ps vec h1 h2 mat sl hal y yc A Y (by rw [has]; exact hA) hy hc rows
      hrl' { start := 0#usize, «end» := kU ps } rfl (kU_val ps) as ⟨rows1, hl1, hq1⟩
  apply WP.spec_mono (inverse_ntt_spec hv vec h1 (back rows1) (fun i => dot (k ps) (A i) Y)
    (fun i hi => by rw [hback _ (by rw [hl1, kU_val])]; exact hq1 i (by rw [← kU_val]; exact hi)))
  intro r hr i hi
  exact hr i (by rw [kU_val]; exact hi)

/-! ## Vector sums -/

theorem vadd_inner_spec (polys terms : Slice Poly) (i : Usize) (hi : i.val < polys.length)
    (ht : i.val < terms.length)
    (hb : ∀ p < 256, -32768 ≤ ((polys.val[i.val]!).val[p]!).val + ((terms.val[i.val]!).val[p]!).val ∧
      ((polys.val[i.val]!).val[p]!).val + ((terms.val[i.val]!).val[p]!).val ≤ 32767)
    (it : core.ops.range.Range Usize) (hs : it.start.val = 0) (he : it.end.val = 256) :
    mid.mlkem.CoeffsVNormal.add_loop0_loop0 it polys terms i ⦃ r =>
      r.length = polys.length ∧ (∀ j, j ≠ i.val → r.val[j]! = polys.val[j]!) ∧
      ∀ p < 256, ((r.val[i.val]!).val[p]!).val =
        ((polys.val[i.val]!).val[p]!).val + ((terms.val[i.val]!).val[p]!).val ⦄ := by
  unfold mid.mlkem.CoeffsVNormal.add_loop0_loop0
  apply WP.spec_mono (range_loop 256 (fun c (s : Slice Poly) =>
    s.length = polys.length ∧ (∀ j, j ≠ i.val → s.val[j]! = polys.val[j]!) ∧
    ∀ p < 256, ((s.val[i.val]!).val[p]!).val = if p < c then
      ((polys.val[i.val]!).val[p]!).val + ((terms.val[i.val]!).val[p]!).val
      else ((polys.val[i.val]!).val[p]!).val) _ ?_ it polys he (by omega)
    ⟨rfl, fun _ _ => rfl, fun p hp => by simp [hs]⟩)
  · intro r ⟨hl, hne, hr⟩
    exact ⟨hl, hne, fun p hp => by rw [hr p hp, ite_eq_left hp]⟩
  · intro it s he hs' ⟨hl, hne, hinv⟩
    simp only
    unfold mid.mlkem.CoeffsVNormal.add_loop0_loop0.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨x, hx⟩
      step as ⟨x1, hx1⟩
      step as ⟨y, hy⟩
      step as ⟨y1, hy1⟩
      step as ⟨z, hz⟩
      step as ⟨a2, back, ha2, hback⟩
      step as ⟨a3, ha3⟩
      subst hback
      have hxs : x = s.val[i.val]! := by rw [hx, ← getElem!_pos]
      have ha2s : a2 = s.val[i.val]! := by rw [ha2, ← getElem!_pos]
      refine ⟨by rw [he1]; exact he, hst, by omega, by rw [set_length]; exact hl,
        fun j hj => by rw [set_getElem!_ne _ _ _ _ hj]; exact hne j hj, fun p hp => ?_⟩
      rw [set_getElem!_self _ _ _ (by omega), ha3, MlKemPoly.array_set_getElem! _ _ _ _ (by omega)]
      split_ifs with h1 h2 h2
      · subst h1
        rw [hz, core.num.I16.wrapping_add_val_eq, hx1, hy1, ← getElem!_pos, ← getElem!_pos, hxs, hy,
          ← getElem!_pos]
        have := hinv it.start.val hp
        rw [ite_eq_right (by omega)] at this
        rw [this]
        exact bmod16 _ (hb _ hp).1 (hb _ hp).2
      · omega
      · rw [ha2s, hinv p hp, ite_eq_left (by omega)]
      · rw [ha2s, hinv p hp, ite_eq_right (by omega)]
    · obtain ⟨rfl, hst⟩ := ho
      apply (WP.spec_ok _).2
      have : it.start.val = 256 := by omega
      rw [this] at hinv
      exact ⟨hl, hne, hinv⟩

theorem vadd_loop_spec (n : ℕ) (polys terms : Slice Poly) (hl : polys.length = n) (ht : terms.length = n)
    (hb : ∀ j < n, ∀ p < 256, -32768 ≤ ((polys.val[j]!).val[p]!).val + ((terms.val[j]!).val[p]!).val ∧
      ((polys.val[j]!).val[p]!).val + ((terms.val[j]!).val[p]!).val ≤ 32767)
    (it : core.ops.range.Range Usize) (hs : it.start.val = 0) (he : it.end.val = n) :
    mid.mlkem.CoeffsVNormal.add_loop0 it polys terms ⦃ r => r.length = n ∧ ∀ j < n, ∀ p < 256,
      ((r.val[j]!).val[p]!).val = ((polys.val[j]!).val[p]!).val + ((terms.val[j]!).val[p]!).val ⦄ := by
  unfold mid.mlkem.CoeffsVNormal.add_loop0
  apply WP.spec_mono (slice_loop (α := Poly) n
    (fun j a _ => ∀ p < 256, -32768 ≤ (a.val[p]!).val + ((terms.val[j]!).val[p]!).val ∧
      (a.val[p]!).val + ((terms.val[j]!).val[p]!).val ≤ 32767)
    (fun j a b => ∀ p < 256, (b.val[p]!).val = (a.val[p]!).val + ((terms.val[j]!).val[p]!).val)
    _ ?_ polys hl hb it hs he)
  · intro r hr
    exact hr
  · intro it s he hs' hl' hpre
    simp only
    unfold mid.mlkem.CoeffsVNormal.add_loop0.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      rw [N_eq]
      step with vadd_inner_spec s terms it.start (by omega) (by omega) (hpre (by omega))
          { start := 0#usize, «end» := 256#usize } rfl rfl as ⟨s1, hl1, hne1, hv1⟩
      exact ⟨by rw [he1]; exact he, hst, by omega, by rw [hl1]; exact hl', hv1, hne1⟩
    · obtain ⟨rfl, hst⟩ := ho
      apply (WP.spec_ok _).2
      exact ⟨by omega, rfl⟩

/-- `Coeffs::add`: each coefficient's sum, of vectors whose coefficients' sums
fit an `i16`. -/
theorem vadd_spec {n : Usize} (inst : mid.mlkem.FixedArray (Std.Array Poly n) Poly) (hi : IsArray inst)
    (u e : Std.Array Poly n)
    (hb : ∀ j < n.val, ∀ p < 256, -32768 ≤ ((u.val[j]!).val[p]!).val + ((e.val[j]!).val[p]!).val ∧
      ((u.val[j]!).val[p]!).val + ((e.val[j]!).val[p]!).val ≤ 32767) :
    mid.mlkem.CoeffsVNormal.add inst (u, ()) (e, ()) ⦃ r => ∀ j < n.val, ∀ p < 256,
      ((r.1.val[j]!).val[p]!).val = ((u.val[j]!).val[p]!).val + ((e.val[j]!).val[p]!).val ⦄ := by
  unfold mid.mlkem.CoeffsVNormal.add
  simp only [hi.as_mut, hi.as_ref]
  step as ⟨polys, back, hpv, hpl, hback⟩
  step as ⟨terms, htv⟩
  step with vadd_loop_spec n.val polys terms hpl (array_length terms e htv)
      (fun j hj => by rw [hpv, htv]; exact hb j hj)
      { start := 0#usize, «end» := Slice.len polys } rfl (by rw [Slice.len_val]; exact hpl)
    as ⟨polys1, hl1, hq1⟩
  apply (WP.spec_ok _).2
  intro j hj p hp
  rw [hback _ hl1, hq1 j hj p hp, hpv, htv]

/-! ## The ciphertext's compression -/

theorem sub_setSlice!_self (l X : List U8) (off len : ℕ) (hX : X.length = len) (h : off + len ≤ l.length) :
    sub (l.setSlice! off X) off len = X := by
  subst hX
  apply List.ext_getElem (by rw [sub_length _ _ _ (by simp; omega)])
  intro k h1 h2
  rw [← getElem!_pos _ k h1, ← getElem!_pos _ k h2, sub_getElem! _ _ _ _ h2,
    List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem sub_setSlice!_prefix (l X : List U8) (off off' len : ℕ) (h : off' + len ≤ off)
    (h2 : off' + len ≤ l.length) : sub (l.setSlice! off X) off' len = sub l off' len := by
  apply List.ext_getElem (by rw [sub_length _ _ _ (by simp; omega), sub_length _ _ _ h2])
  intro k h1 h3
  have hk : k < len := by rw [sub_length _ _ _ h2] at h3; exact h3
  rw [← getElem!_pos _ k h1, ← getElem!_pos _ k h3, sub_getElem! _ _ _ _ hk, sub_getElem! _ _ _ _ hk,
    List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]

/-- A list of `n` runs of `L` bytes is their concatenation. -/
theorem split_sub (L : ℕ) : ∀ (n : ℕ) (l : List U8), l.length = L * n →
    l = (List.range n).flatMap (fun j => sub l (L * j) L)
  | 0, l, h => by simp at h ⊢; exact h
  | n + 1, l, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hn : L * n ≤ l.length := by rw [h, Nat.mul_succ]; omega
    have ih := split_sub L n (l.take (L * n)) (by rw [List.length_take]; omega)
    conv_lhs => rw [← List.take_append_drop (L * n) l]
    congr 1
    · rw [ih]
      apply List.flatMap_congr
      intro j hj
      have hj' := mul_succ_le L j n (List.mem_range.mp hj)
      simp only [sub, List.drop_take, List.take_take]
      congr 1
      omega
    · simp only [sub]
      rw [List.take_of_length_le (by rw [List.length_drop, h, Nat.mul_succ]; omega)]

/-- `len` bytes of `l` from `off` are `B`'s. -/
def BytesAt (l : List U8) (off len : ℕ) (B : 𝔹 len) : Prop := bv (sub l off len) = B.toList

theorem bytesAt_cast {l : List U8} {off L D : ℕ} {B : 𝔹 (32 * D)} (h : 32 * D = L)
    (hb : BytesAt l off L (B.cast h)) : bv (sub l off (32 * D)) = B.toList := by
  subst h
  unfold BytesAt at hb
  rw [Vector.toList_cast] at hb
  exact hb

/-- `compress_d10_vector`'s and `compress_d11_vector`'s loop body, over the
`L`-byte encoder `f` of one polynomial. -/
def compressBody (L : Usize) (f : Std.Array U8 L → Poly → Result (Std.Array U8 L)) (polys : Slice Poly)
    (iter : core.ops.range.Range Usize) (out : Slice U8) :
    Result (ControlFlow ((core.ops.range.Range Usize) × (Slice U8)) (Slice U8)) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (ControlFlow.done out)
  | some i =>
    let i1 ← L * i
    let i2 ← i1 + L
    let (s, index_mut_back) ← core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) out { start := i1, «end» := i2 }
    let (r, try_from_back) ← core.array.TryFromMutArraySlice.try_from L s
    let (out1, unwrap_back) ← core.result.Result.unwrap.mut core.fmt.DebugTryFromSliceError r
    let mp ← Slice.index_usize polys i
    let out2 ← f out1 mp
    let r1 := unwrap_back out2
    let s1 := try_from_back r1
    let s2 := index_mut_back s1
    ok (ControlFlow.cont (iter1, s2))

/-- Compressing `n` polynomials with an `L = 32 D`-byte encoder writes each's
`ByteEncode_D(Compress_D)` in turn. -/
theorem compress_vector_spec (D : ℕ) (hD : 1 ≤ D ∧ D < 12) (L : Usize) (hL : L.val = 32 * D)
    (f : Std.Array U8 L → Poly → Result (Std.Array U8 L))
    (hf : ∀ (r : Std.Array U8 L) (a : Poly) (F : Polynomial), Holds 0 3328 256 a.val F →
      f r a ⦃ r' => toVec (32 * D) r'.val (by rw [r'.property, hL]) =
        ByteEncode D (Polynomial.Compress D F hD) (by omega) ⦄)
    (n : ℕ) (hn : n ≤ 4) (out : Slice U8) (hl : out.length = L.val * n) (polys : Slice Poly)
    (hp : polys.length = n) (F : ℕ → Polynomial) (h : VHolds 0 3328 n polys.val F) :
    loop (fun (x : core.ops.range.Range Usize × Slice U8) => compressBody L f polys x.1 x.2)
      ({ start := 0#usize, «end» := Slice.len polys }, out) ⦃ r => r.length = L.val * n ∧
      ∀ j < n, BytesAt r.val (L.val * j) L.val
        ((ByteEncode D (Polynomial.Compress D (F j) hD) (by omega)).cast (by rw [hL])) ⦄ := by
  have hL352 : L.val ≤ 352 := by omega
  apply WP.spec_mono (range_loop n (fun i (s : Slice U8) => s.length = L.val * n ∧
    ∀ j < i, BytesAt s.val (L.val * j) L.val
      ((ByteEncode D (Polynomial.Compress D (F j) hD) (by omega)).cast (by rw [hL]))) _ ?_
    { start := 0#usize, «end» := Slice.len polys } out (by rw [Slice.len_val]; exact hp) (by simp)
    ⟨hl, fun j hj => absurd hj (by simp)⟩)
  · intro r hr
    exact hr
  · intro it s he hs ⟨hsl, hinv⟩
    simp only
    unfold compressBody
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      have hjl := mul_succ_le L.val it.start.val n (by omega)
      have hmul : L.val * it.start.val ≤ 352 * 3 := Nat.mul_le_mul hL352 (by omega)
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = L.val * it.start.val + L.val := by rw [hi2, hi1]
      step as ⟨s1, back, hs1, hs1l, hback⟩
      step with try_from_mut_spec L s1 (by rw [hs1l, hi2v, hi1]; omega) as ⟨r1, tback, hr1, htback⟩
      subst hr1
      step with unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨a1, uback, ha1, huback⟩
      subst ha1
      step as ⟨a, ha⟩
      step with hf _ a (F it.start.val) (by rw [ha, ← getElem!_pos]; exact h _ (by omega)) as ⟨out2, hout2⟩
      refine ⟨by rw [he1]; exact he, hst, by omega, ?_, fun j hj => ?_⟩
      · rw [hback, Slice.setSlice!_length]; exact hsl
      · have hv : (tback (uback out2)).val = out2.val := by rw [huback]; exact htback out2
        unfold BytesAt
        rw [hback, Slice.setSlice!_val, hv, hi1]
        have hsl' : s.val.length = L.val * n := hsl
        by_cases hjt : j = it.start.val
        · subst hjt
          rw [sub_setSlice!_self _ _ _ L.val out2.property (by omega)]
          rw [Vector.toList_cast, ← toVec_toList (32 * D) out2.val (by rw [out2.property, hL]), hout2]
        · have hj1 := mul_succ_le L.val j it.start.val (by omega)
          have hj2 := mul_succ_le L.val j n (by omega)
          rw [sub_setSlice!_prefix _ _ _ _ _ (by omega) (by omega)]
          exact hinv j (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      apply (WP.spec_ok _).2
      have : it.start.val = n := by omega
      rw [this] at hinv
      exact ⟨hsl, hinv⟩

theorem compress_d10_vector_spec (hv : Simd) (n : ℕ) (hn : n ≤ 4) (out : Slice U8) (hl : out.length = 320 * n)
    (polys : Slice Poly) (hp : polys.length = n) (F : ℕ → Polynomial) (h : VHolds 0 3328 n polys.val F) :
    mid.mlkem.compress_d10_vector out polys ⦃ r => r.length = 320 * n ∧
      ∀ j < n, BytesAt r.val (320 * j) 320 ((ByteEncode 10 (Polynomial.Compress 10 (F j))).cast rfl) ⦄ :=
  compress_vector_spec 10 (by decide) 320#usize rfl _ (fun r a F h => poly_compress_d10_spec hv r a F h)
    n hn out hl polys hp F h

theorem compress_d11_vector_spec (hv : Simd) (n : ℕ) (hn : n ≤ 4) (out : Slice U8) (hl : out.length = 352 * n)
    (polys : Slice Poly) (hp : polys.length = n) (F : ℕ → Polynomial) (h : VHolds 0 3328 n polys.val F) :
    mid.mlkem.compress_d11_vector out polys ⦃ r => r.length = 352 * n ∧
      ∀ j < n, BytesAt r.val (352 * j) 352 ((ByteEncode 11 (Polynomial.Compress 11 (F j))).cast rfl) ⦄ :=
  compress_vector_spec 11 (by decide) 352#usize rfl _ (fun r a F h => poly_compress_d11_spec hv r a F h)
    n hn out hl polys hp F h

/-! ## `K-PKE.Encrypt` -/

theorem du_ok (ps : ParameterSet) : 1 ≤ dᵤ ps ∧ dᵤ ps < 12 := by cases ps <;> decide
theorem dv_ok (ps : ParameterSet) : 1 ≤ dᵥ ps ∧ dᵥ ps < 12 := by cases ps <;> decide

/-- The decoded encapsulation key holds `t̂`'s polynomials `T` and the
transposed matrix's `A`, row by row, each coefficient in `[0, q)`. -/
structure DecodedHolds (ps : ParameterSet) {X : Type} (d : Decoded ps X)
    (T : ℕ → Polynomial) (A : ℕ → ℕ → Polynomial) : Prop where
  t_hat : NVHolds 0 3328 (k ps) d.t_hat_coeffs.1.val T
  mat : ∀ i < (k ps : ℕ), ∀ j < (k ps : ℕ), NHolds 0 3328 (d.transpose_a_hat.1.val[(k ps : ℕ) * i + j]!).val (A i j)

/-- A K-PKE ciphertext: `ByteEncode_{d_u}(Compress_{d_u}(u_j))` for each `j`,
then `ByteEncode_{d_v}(Compress_{d_v}(v))`. -/
def ctBytes (ps : ParameterSet) (U : ℕ → Polynomial) (V : Polynomial) : List Byte :=
  (List.range (k ps)).flatMap (fun j =>
    (ByteEncode (dᵤ ps) (Polynomial.Compress (dᵤ ps) (U j) (du_ok ps)) (by have := du_ok ps; omega)).toList) ++
    (ByteEncode (dᵥ ps) (Polynomial.Compress (dᵥ ps) V (dv_ok ps)) (by have := dv_ok ps; omega)).toList

/-- `K-PKE.Encrypt`'s `u` and `v`, as rind computes them, from `t̂`'s polynomials
`T`, the transposed matrix's `A`, the message `m`, and the randomness `r`. -/
def encU (ps : ParameterSet) (A : ℕ → ℕ → Polynomial) (r : Std.Array U8 32#usize) (i : ℕ) : Polynomial :=
  NTTInv (dot (k ps) (A i) (fun j => NTT (cbd (η₁ ps) r j))) + cbd2 r (k ps + i)

def encV (ps : ParameterSet) (T : ℕ → Polynomial) (m r : Std.Array U8 32#usize) : Polynomial :=
  NTTInv (dot (k ps) T (fun j => NTT (cbd (η₁ ps) r j))) + cbd2 r (k ps + k ps) +
    Polynomial.Decompress 1 (ByteDecode (toVec (32 * 1) m.val m.property))

theorem ETA2_eq : mid.mlkem.ETA2 = 2#usize := by unfold mid.mlkem.ETA2; rfl

/-- `kpke_encrypt` writes the ciphertext of rind's `u` and `v`. -/
theorem kpke_encrypt_spec (hv : Simd) (h : RunsSha3) (ps : ParameterSet) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (d : Decoded ps X) (T : ℕ → Polynomial)
    (A : ℕ → ℕ → Polynomial) (hd : DecodedHolds ps d T A) (m : mid.mlkem.Message)
    (r : mid.mlkem.KpkeRandomness) :
    mid.mlkem.Decoded.kpke_encrypt P d m r ⦃ c => bv c.val = ctBytes ps (encU ps A r) (encV ps T m r) ⦄ := by
  unfold mid.mlkem.Decoded.kpke_encrypt
  simp only [zero_eq _ hP.vec, hP.vec.as_mut, hP.vec.as_ref, hP.ct.filled, hP.ct.as_mut, hP.ETA1, hP.K, hP.DU,
    hP.DV, ETA2_eq]
  have h0 : (0#u8).val = 0 := rfl
  have hk := k_bounds ps
  have hkU : (kU ps).val = k ps := kU_val ps
  have hη := Η.val_le (η₁ ps)
  generalize Std.Array.repeat (kU ps) (Std.Array.repeat 256#usize 0#i16) = z
  apply spec_bind_ok
  -- `y`'s noise, polynomials `0` to `k - 1`.
  step as ⟨s, back, hsv, hsl, hback⟩
  step as ⟨s1, back1, hs1v, hback1⟩
  have hs1l : s1.length = 0 := by simp [Slice.length, hs1v, Std.Array.empty]
  refine WP.spec_bind (sample_poly_cbd_spec h (eta1U ps) (η₁ ps) (η₁ ps).val (eta1U_val ps) rfl r 0#u8 s s1
    (by rw [hsl, hs1l, hkU, h0]; omega)) ?_
  rintro ⟨s2, s2'⟩ ⟨hl2, -, hq2⟩
  -- `e_1` and `e_2`'s, polynomials `k` to `2k`.
  step as ⟨i2, hi2⟩
  have hi2v : i2.val = k ps := by
    rw [hi2, UScalar.cast_val_eq, hkU]
    exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨s3, back3, hs3v, hs3l, hback3⟩
  step as ⟨s4, back4, hs4v, hback4⟩
  have hs4l : s4.length = 1 := by simp [Slice.length, hs4v]
  refine WP.spec_bind (sample_poly_cbd_spec h 2#usize η₂ 2 rfl rfl r i2 s3 s4
    (by rw [hs3l, hs4l, hi2v, hkU]; omega)) ?_
  rintro ⟨s5, s6⟩ ⟨hl5, hl6, hq5⟩
  have hy : VHolds (-3) 3 (k ps) (back s2).val (cbd (η₁ ps) r) := by
    intro j hj
    rw [hback s2 (by rw [hl2, hsl])]
    have := hq2 j (by rw [hsl, hs1l, hkU]; omega)
    unfold get2 at this
    rw [ite_eq_left (by rw [hl2, hsl, hkU]; exact hj), h0, Nat.zero_add] at this
    exact Holds.mono this (by omega) (by omega)
  have he1 : VHolds (-2) 2 (k ps) (back3 s5).val (fun j => cbd2 r (k ps + j)) := by
    intro j hj
    rw [hback3 s5 (by rw [hl5, hs3l])]
    have := hq5 j (by rw [hs3l, hs4l, hkU]; omega)
    unfold get2 at this
    rw [ite_eq_left (by rw [hl5, hs3l, hkU]; exact hj), hi2v] at this
    exact this
  have he2 : Holds (-2) 2 256 ((back4 s6).val[0]!).val (cbd2 r (k ps + k ps)) := by
    have hl6' : s6.val.length = (1#usize).val := by
      show s6.length = _
      rw [hl6, hs4l]
      rfl
    rw [hback4, Std.Array.from_slice_val _ _ hl6']
    have := hq5 (k ps) (by rw [hs3l, hs4l, hkU]; omega)
    unfold get2 at this
    rw [ite_eq_right (by rw [hl5, hs3l, hkU]; omega), hl5, hs3l, hi2v, hkU, Nat.sub_self] at this
    exact this
  -- `ŷ` and its mulcache.
  refine WP.spec_bind (ntt_spec hv _ hP.vec (back s2) (cbd (η₁ ps) r)
    (fun j hj => Holds.mono (hy j (by rw [← hkU]; exact hj)) (by norm_num) (by norm_num))) ?_
  rintro ⟨yh, pdy⟩ hyh
  refine WP.spec_bind (mul_cache_spec hv P.VectorInst hP.vec hP.cache yh _ (fun j hj => (hyh j hj).ncongr)) ?_
  rintro ⟨yc, pdc⟩ hyc
  -- `u`.
  refine WP.spec_bind (mul_and_inverse_ntt_spec hv ps P.VectorInst hP.vec hP.cache P.FixedArraySelf_MatrixMlkemPolyInst
    hP.mat d.transpose_a_hat.1 yh yc A _ (fun i hi j hj => (hd.mat i hi j hj).mono (by norm_num) (by norm_num))
    (fun j hj => (hyh j (by rw [hkU]; exact hj)).ncongr) (fun j hj => hyc j (by rw [hkU]; exact hj))) ?_
  rintro ⟨cu, pdcu⟩ hcu
  dsimp only at hcu
  refine WP.spec_bind (vadd_spec _ hP.vec cu (back3 s5) (fun j hj p hp => by
    obtain ⟨a1, a2, -⟩ := hcu j (by rw [← hkU]; exact hj) p hp
    obtain ⟨b1, b2, -⟩ := he1 j (by rw [← hkU]; exact hj) p hp
    constructor <;> omega)) ?_
  rintro ⟨u, pdu⟩ hu
  dsimp only at hu
  refine WP.spec_bind (reduce_in_place_spec hv _ hP.vec _ u (encU ps A r) (fun j hj p hp => by
    rw [hu j hj p hp, encU, add_get _ _ p hp, ← (hcu j (by rw [← hkU]; exact hj) p hp).2.2,
      ← (he1 j (by rw [← hkU]; exact hj) p hp).2.2]
    push_cast
    rfl)) ?_
  rintro ⟨u1, pdu1⟩ hu1
  dsimp only at hu1
  -- `v`.
  refine WP.spec_bind (from_message_bits_spec m) ?_
  rintro ⟨mu, pdm⟩ hmu
  dsimp only at hmu
  refine WP.spec_bind (dot_and_inverse_ntt_spec hv (by rw [hkU]; exact rank_k ps) P.VectorInst hP.vec hP.cache
    d.t_hat_coeffs.1 yh yc T _
    (fun j hj => (hd.t_hat j (by rw [← hkU]; exact hj)).mono (by norm_num) (by norm_num))
    (fun j hj => (hyh j hj).ncongr) hyc) ?_
  rintro ⟨cv, pdcv⟩ hcv
  dsimp only at hcv
  rw [hkU] at hcv
  step as ⟨a1, ha1⟩
  have ha1' : a1 = (back4 s6).val[0]! := by rw [ha1, getElem!_pos]
  rw [← ha1'] at he2
  refine WP.spec_bind (add1_spec cv a1 (fun p hp => by
    obtain ⟨x1, x2, -⟩ := hcv p hp
    obtain ⟨y1, y2, -⟩ := he2 p hp
    constructor <;> omega)) ?_
  rintro ⟨c2, pdc2⟩ hc2
  dsimp only at hc2
  refine WP.spec_bind (add1_spec c2 mu (fun p hp => by
    obtain ⟨x1, x2, -⟩ := hcv p hp
    obtain ⟨y1, y2, -⟩ := he2 p hp
    obtain ⟨z1, z2, -⟩ := hmu p hp
    rw [hc2 p hp]
    constructor <;> omega)) ?_
  rintro ⟨v, pdv⟩ hvv
  dsimp only at hvv
  refine WP.spec_bind (WP.spec_mono (poly_reduce_spec hv v) fun _ hr =>
    reduce_holds (F := encV ps T m r) hr (fun p hp => by
      rw [hvv p hp, hc2 p hp, encV, add_get _ _ p hp, add_get _ _ p hp, ← (hcv p hp).2.2, ← (he2 p hp).2.2,
        ← (hmu p hp).2.2]
      push_cast
      rfl)) ?_
  intro a4 ha4
  -- The ciphertext.
  have hdu := du_bounds ps
  have hduU : (duU ps).val ≤ 11 := by rw [duU_val]; omega
  step as ⟨s7, back7, hs7v, hs7l, hback7⟩
  step as ⟨i4, hi4⟩
  have hb5 : i4.val * (kU ps).val ≤ 1408 := by
    rw [hi4, duU_val, kU_val]
    clear * -
    cases ps <;> decide
  step as ⟨i5, hi5⟩
  have hi5v : i5.val = 32 * dᵤ ps * k ps := by rw [hi5, hi4, duU_val, kU_val]
  have hs7l' : s7.length = 32 * (dᵤ ps * k ps + dᵥ ps) := by rw [hs7l, ctU_val]
  have hct : 32 * (dᵤ ps * k ps + dᵥ ps) = 32 * dᵤ ps * k ps + 32 * dᵥ ps := by ring
  step as ⟨c_1, c_2, sback, hr1, hr2, hr3, hr4, hr5⟩
  have hc1l : c_1.length = 32 * dᵤ ps * k ps := by rw [hr1, hi5v]
  have hc2l : c_2.length = 32 * dᵥ ps := by rw [hr2, hs7l', hi5v]; omega
  refine WP.spec_bind (Pₘ := fun c_11 : Slice U8 => c_11.length = 32 * dᵤ ps * k ps ∧
    ∀ j < (k ps : ℕ), bv (sub c_11.val (32 * dᵤ ps * j) (32 * dᵤ ps)) =
      (ByteEncode (dᵤ ps) (Polynomial.Compress (dᵤ ps) (encU ps A r j) (du_ok ps))
        (by have := du_ok ps; omega)).toList) ?_ ?_
  · have key : ∀ f : Slice U8 → Slice Poly → Result (Slice U8),
        (∀ (out : Slice U8) (polys : Slice Poly), out.length = 32 * dᵤ ps * k ps → polys.length = k ps →
          VHolds 0 3328 (k ps) polys.val (encU ps A r) → f out polys ⦃ c_11 =>
            c_11.length = 32 * dᵤ ps * k ps ∧ ∀ j < (k ps : ℕ), bv (sub c_11.val (32 * dᵤ ps * j) (32 * dᵤ ps)) =
              (ByteEncode (dᵤ ps) (Polynomial.Compress (dᵤ ps) (encU ps A r j) (du_ok ps))
                (by have := du_ok ps; omega)).toList ⦄) →
        (do
          let s8 ← Array.Insts.CoreConvertAsRefSlice.as_ref u1
          f c_1 s8) ⦃ c_11 => c_11.length = 32 * dᵤ ps * k ps ∧
            ∀ j < (k ps : ℕ), bv (sub c_11.val (32 * dᵤ ps * j) (32 * dᵤ ps)) =
              (ByteEncode (dᵤ ps) (Polynomial.Compress (dᵤ ps) (encU ps A r j) (du_ok ps))
                (by have := du_ok ps; omega)).toList ⦄ := by
      intro f hf
      step as ⟨s8, hs8⟩
      exact hf c_1 s8 hc1l (by rw [array_length s8 u1 hs8, kU_val]) (by rw [hs8]; rw [hkU] at hu1; exact hu1)
    have h10 : (10#usize).val = 10 := rfl
    have h11 : (11#usize).val = 11 := rfl
    rcases ps <;> simp only [duU, h10, h11]
    · exact key _ fun out polys hl hp hh => WP.spec_mono (compress_d10_vector_spec hv 2 (by decide) out hl polys hp
        _ hh) fun c ⟨hl', hb⟩ => ⟨hl', fun j hj => bytesAt_cast rfl (hb j hj)⟩
    · exact key _ fun out polys hl hp hh => WP.spec_mono (compress_d10_vector_spec hv 3 (by decide) out hl polys hp
        _ hh) fun c ⟨hl', hb⟩ => ⟨hl', fun j hj => bytesAt_cast rfl (hb j hj)⟩
    · exact key _ fun out polys hl hp hh => WP.spec_mono (compress_d11_vector_spec hv 4 (by decide) out hl polys hp
        _ hh) fun c ⟨hl', hb⟩ => ⟨hl', fun j hj => bytesAt_cast rfl (hb j hj)⟩
  rintro c_11 ⟨hc11l, hc11⟩
  have key : ∀ (D : ℕ) (L : Usize) (hD : 1 ≤ D ∧ D < 12) (hL : L.val = 32 * D), D = dᵥ ps →
      ∀ f : Std.Array U8 L → Poly → Result (Std.Array U8 L),
      (∀ a, f a a4 ⦃ r' => toVec (32 * D) r'.val (by rw [r'.property, hL]) =
        ByteEncode D (Polynomial.Compress D (encV ps T m r) hD) (by omega) ⦄) →
      (do
        let (r1, try_from_back) ← core.array.TryFromMutArraySlice.try_from L c_2
        let (a, unwrap_back) ← core.result.Result.unwrap.mut core.fmt.DebugTryFromSliceError r1
        let a1 ← f a a4
        ok (back7 (sback (c_11, try_from_back (unwrap_back a1))))) ⦃ c =>
        bv c.val = ctBytes ps (encU ps A r) (encV ps T m r) ⦄ := by
    intro D L hD hL hDv f hf
    subst hDv
    have hc2L : c_2.length = L.val := by rw [hc2l, hL]
    step with try_from_mut_spec L c_2 hc2L as ⟨r1, tback, hr1, htback⟩
    subst hr1
    step with unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨a5, uback, ha5, huback⟩
    subst ha5
    refine WP.spec_bind (hf _) ?_
    intro c4 hc4
    apply (WP.spec_ok _).2
    rw [huback]
    have hl' : (tback (.Ok c4)).length = L.val := by
      show (tback (.Ok c4)).val.length = _
      rw [htback c4, c4.property]
    obtain ⟨hcv1, hcl⟩ := hr5 c_11 (tback (.Ok c4)) (by rw [hc11l, hi5v]) (by rw [hl', hs7l', hi5v, hL]; omega)
    have hcl' : (sback (c_11, tback (.Ok c4))).length = (ctU ps).val := by rw [hcl, hs7l]
    rw [hback7 _ hcl', hcv1, htback c4]
    have hc11l' : c_11.val.length = 32 * dᵤ ps * k ps := hc11l
    unfold ctBytes
    rw [split_sub (32 * dᵤ ps) (k ps) c_11.val hc11l']
    simp only [bv, List.map_append, List.map_flatMap]
    congr 1
    · apply List.flatMap_congr
      intro j hj
      exact hc11 j (List.mem_range.mp hj)
    · rw [← hc4, toVec_toList]
      rfl
  have h4 : (4#usize).val = 4 := rfl
  have h5 : (5#usize).val = 5 := rfl
  rcases ps <;> simp only [dvU, h4, h5]
  · exact key 4 128#usize (by decide) rfl rfl _ fun a => poly_compress_d4_spec hv a a4 _ ha4
  · exact key 4 128#usize (by decide) rfl rfl _ fun a => poly_compress_d4_spec hv a a4 _ ha4
  · exact key 5 160#usize (by decide) rfl rfl _ fun a => poly_compress_d5_spec hv a a4 _ ha4

/-! ## FIPS 203's `K-PKE.Encrypt`

`K-PKE.Encrypt` for each set, unrolled to `ctBytes`. Its loops' bounds
proofs and `update`'s index proofs mention the loop state, so they are
rewritten to proof-free forms (`upd`, `setIfInBounds`) before the loops
unroll, and each `getElem` is rewritten whole rather than under its bound. -/

open scoped Spec.Notations

theorem toList2 {α : Type} (v : Vector α 2) : v.toList = [v[0], v[1]] := by
  obtain ⟨⟨l⟩, hl⟩ := v
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hl
  rfl

theorem toList3 {α : Type} (v : Vector α 3) : v.toList = [v[0], v[1], v[2]] := by
  obtain ⟨⟨l⟩, hl⟩ := v
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp at hl
  rfl

theorem toList4 {α : Type} (v : Vector α 4) : v.toList = [v[0], v[1], v[2], v[3]] := by
  obtain ⟨⟨l⟩, hl⟩ := v
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at hl
  rfl

theorem encode_compress2 (d : ℕ) (u : PolyVector q (k .ML_KEM_512)) (h1 : 1 ≤ d ∧ d < 12)
    (hd : 1 ≤ d ∧ d ≤ 12) :
    (PolyVector.ByteEncode d (PolyVector.Compress d u h1) hd).toList =
      (ByteEncode d (Polynomial.Compress d u[0] h1) hd).toList ++
        (ByteEncode d (Polynomial.Compress d u[1] h1) hd).toList := by
  have h := toList2 ((PolyVector.Compress d u h1).map (fun x => ByteEncode d x hd))
  unfold PolyVector.ByteEncode
  simp only [Vector.toList, Vector.flatten, Array.toList_flatten, Array.toList_map, List.map_map] at h ⊢
  rw [h]
  simp [PolyVector.Compress, Vector.getElem_map]

theorem encode_compress3 (d : ℕ) (u : PolyVector q (k .ML_KEM_768)) (h1 : 1 ≤ d ∧ d < 12)
    (hd : 1 ≤ d ∧ d ≤ 12) :
    (PolyVector.ByteEncode d (PolyVector.Compress d u h1) hd).toList =
      (ByteEncode d (Polynomial.Compress d u[0] h1) hd).toList ++
        (ByteEncode d (Polynomial.Compress d u[1] h1) hd).toList ++
        (ByteEncode d (Polynomial.Compress d u[2] h1) hd).toList := by
  have h := toList3 ((PolyVector.Compress d u h1).map (fun x => ByteEncode d x hd))
  unfold PolyVector.ByteEncode
  simp only [Vector.toList, Vector.flatten, Array.toList_flatten, Array.toList_map, List.map_map] at h ⊢
  rw [h]
  simp [PolyVector.Compress, Vector.getElem_map]

theorem encode_compress4 (d : ℕ) (u : PolyVector q (k .ML_KEM_1024)) (h1 : 1 ≤ d ∧ d < 12)
    (hd : 1 ≤ d ∧ d ≤ 12) :
    (PolyVector.ByteEncode d (PolyVector.Compress d u h1) hd).toList =
      (ByteEncode d (Polynomial.Compress d u[0] h1) hd).toList ++
        (ByteEncode d (Polynomial.Compress d u[1] h1) hd).toList ++
        (ByteEncode d (Polynomial.Compress d u[2] h1) hd).toList ++
        (ByteEncode d (Polynomial.Compress d u[3] h1) hd).toList := by
  have h := toList4 ((PolyVector.Compress d u h1).map (fun x => ByteEncode d x hd))
  unfold PolyVector.ByteEncode
  simp only [Vector.toList, Vector.flatten, Array.toList_flatten, Array.toList_map, List.map_map] at h ⊢
  rw [h]
  simp [PolyVector.Compress, Vector.getElem_map]

theorem hmul_eq {kk : K} (M : PolyMatrix q kk) (v : PolyVector q kk) :
    @HMul.hMul _ _ _ (@instHMulPolyMatrixQPolyVector kk) M v = PolyMatrix.MulVectorNTT M v := rfl

theorem mulVec2 (M : PolyMatrix q (k .ML_KEM_512)) (v : PolyVector q (k .ML_KEM_512)) (i : ℕ) (hi : i < 2) :
    (PolyMatrix.MulVectorNTT M v)[i] = MultiplyNTTs (M ⟨i, hi⟩ 0) v[0] + MultiplyNTTs (M ⟨i, hi⟩ 1) v[1] := by
  unfold PolyMatrix.MulVectorNTT
  simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, k, List.range'_succ,
    List.range'_zero, List.forIn'_cons, List.forIn'_nil, pure_bind, Nat.zero_add, Nat.reduceAdd, Id.run_pure]
  interval_cases i <;> simp [PolyVector.set, PolyVector.zero, Polynomial.zero_add]

theorem mulVec3 (M : PolyMatrix q (k .ML_KEM_768)) (v : PolyVector q (k .ML_KEM_768)) (i : ℕ) (hi : i < 3) :
    (PolyMatrix.MulVectorNTT M v)[i] =
      MultiplyNTTs (M ⟨i, hi⟩ 0) v[0] + MultiplyNTTs (M ⟨i, hi⟩ 1) v[1] + MultiplyNTTs (M ⟨i, hi⟩ 2) v[2] := by
  unfold PolyMatrix.MulVectorNTT
  simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, k, List.range'_succ,
    List.range'_zero, List.forIn'_cons, List.forIn'_nil, pure_bind, Nat.zero_add, Nat.reduceAdd, Id.run_pure]
  interval_cases i <;> simp [PolyVector.set, PolyVector.zero, Polynomial.zero_add]

theorem mulVec4 (M : PolyMatrix q (k .ML_KEM_1024)) (v : PolyVector q (k .ML_KEM_1024)) (i : ℕ) (hi : i < 4) :
    (PolyMatrix.MulVectorNTT M v)[i] =
      MultiplyNTTs (M ⟨i, hi⟩ 0) v[0] + MultiplyNTTs (M ⟨i, hi⟩ 1) v[1] + MultiplyNTTs (M ⟨i, hi⟩ 2) v[2] +
        MultiplyNTTs (M ⟨i, hi⟩ 3) v[3] := by
  unfold PolyMatrix.MulVectorNTT
  simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, k, List.range'_succ,
    List.range'_zero, List.forIn'_cons, List.forIn'_nil, pure_bind, Nat.zero_add, Nat.reduceAdd, Id.run_pure]
  interval_cases i <;> simp [PolyVector.set, PolyVector.zero, Polynomial.zero_add]

theorem add_getElem {kk : K} (v w : PolyVector q kk) (i : ℕ) (hi : i < kk) : (v + w)[i] = v[i] + w[i] := by
  show (Vector.ofFn fun i => v[i] + w[i])[i] = _
  simp

theorem nttinv_getElem {kk : K} (v : PolyVector q kk) (i : ℕ) (hi : i < kk) :
    (PolyVector.NTTInv v)[i] = NTTInv v[i] := Vector.getElem_map _ _

theorem ntt_getElem {kk : K} (v : PolyVector q kk) (i : ℕ) (hi : i < kk) :
    (PolyVector.NTT v)[i] = NTT v[i] := Vector.getElem_map _ _

/-- `M` with entry `(i, j)` set to `val`, without `update`'s bounds proofs. -/
def upd {kk : K} {mm : ℕ} (M : PolyMatrix mm kk) (i j : ℕ) (val : Polynomial mm) : PolyMatrix mm kk :=
  fun a b => if a.val = i ∧ b.val = j then val else M a b

theorem upd_same {kk : K} {mm : ℕ} (M : PolyMatrix mm kk) (i j : ℕ) (val : Polynomial mm) (a b : Fin kk)
    (h : a.val = i ∧ b.val = j) : upd M i j val a b = val := by
  unfold upd; rw [ite_eq_left h]

theorem upd_ne {kk : K} {mm : ℕ} (M : PolyMatrix mm kk) (i j : ℕ) (val : Polynomial mm) (a b : Fin kk)
    (h : ¬(a.val = i ∧ b.val = j)) : upd M i j val a b = M a b := by
  unfold upd; rw [ite_eq_right h]

theorem update_eq {kk : K} {mm : ℕ} (M : PolyMatrix mm kk) (i j : ℕ) (val : Polynomial mm) (hi : i < kk)
    (hj : j < kk) : M.update i j val hi hj = upd M i j val := by
  funext a b
  unfold PolyMatrix.update upd
  simp only [Matrix.updateRow_apply]
  by_cases ha : a = ⟨i, hi⟩
  · subst ha
    by_cases hb : b.val = j <;> simp [hb]
  · have : a.val ≠ i := fun h => ha (Fin.ext h)
    simp [ha, this]

theorem set_eq {kk : K} {mm : ℕ} (v : PolyVector mm kk) (i : ℕ) (f : Polynomial mm) (h : i < kk) :
    v.set i f h = v.setIfInBounds i f := by
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_setIfInBounds hj]
  simp only [PolyVector.set, Vector.getElem_set]

/-- The size of the spec's `[0:k]`: unfolding `k` itself would rewrite it in
types too, which leaves terms `simp` cannot check. -/
theorem size512 : (((k .ML_KEM_512 : K) : ℕ) - 0 + 1 - 1) / 1 = 2 := rfl
theorem size768 : (((k .ML_KEM_768 : K) : ℕ) - 0 + 1 - 1) / 1 = 3 := rfl
theorem size1024 : (((k .ML_KEM_1024 : K) : ℕ) - 0 + 1 - 1) / 1 = 4 := rfl

theorem vget! {α : Type} [Inhabited α] {n : ℕ} (v : Vector α n) (i : ℕ) (h : i < n) : v[i]! = v[i] :=
  getElem!_pos v i h

theorem append_eq {α : Type} {m n : ℕ} (a : Vector α m) (b : Vector α n) : Vector.append a b = a ++ b := rfl

theorem flatMap_range2 {α : Type} (f : ℕ → List α) : (List.range 2).flatMap f = f 0 ++ f 1 := by
  simp [List.range_succ]

theorem flatMap_range3 {α : Type} (f : ℕ → List α) : (List.range 3).flatMap f = f 0 ++ f 1 ++ f 2 := by
  simp [List.range_succ]

theorem flatMap_range4 {α : Type} (f : ℕ → List α) :
    (List.range 4).flatMap f = f 0 ++ f 1 ++ f 2 ++ f 3 := by
  simp [List.range_succ]

/-- `K-PKE.Encrypt`'s `u`, from `ek`'s seed and the randomness `r`. -/
def specU (ps : ParameterSet) (ek : 𝔹 (384 * k ps + 32)) (r : 𝔹 32) (i : ℕ) : Polynomial :=
  NTTInv (dot (k ps) (fun j => SampleNTT (slice ek (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]))
    (fun j => NTT (SamplePolyCBD (PRF (η₁ ps) r (j : Byte))))) + SamplePolyCBD (PRF η₂ r ((k ps + i : ℕ) : Byte))

/-- `K-PKE.Encrypt`'s `v`, from `ek`, the message `m`, and the randomness `r`. -/
def specV (ps : ParameterSet) (ek : 𝔹 (384 * k ps + 32)) (m r : 𝔹 32) : Polynomial :=
  NTTInv (dot (k ps) (fun j => (PolyVector.ByteDecode (k := k ps) 12 (slice ek 0 (384 * k ps)))[j]!)
      (fun j => NTT (SamplePolyCBD (PRF (η₁ ps) r (j : Byte))))) +
    SamplePolyCBD (PRF η₂ r ((k ps + k ps : ℕ) : Byte)) + Polynomial.Decompress 1 (ByteDecode (m.cast (by omega)))

/-- `K-PKE.Encrypt`, with `t̂` and `Â` read from `ek`. -/
theorem encrypt_eq (ps : ParameterSet) (ek : 𝔹 (384 * k ps + 32)) (m r : 𝔹 32) :
    (K_PKE.Encrypt ps ek m r).toList = ctBytes ps (specU ps ek r) (specV ps ek m r) := by
  unfold K_PKE.Encrypt
  rcases ps
  · simp only [update_eq, set_eq, innerProductNTT_512]
    simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, size512, List.range'_succ,
      List.range'_zero, List.forIn'_cons, List.forIn'_nil, pure_bind, Nat.zero_add, Nat.reduceAdd]
    simp only [Id.run, Vector.toList_cast, append_eq, Vector.toList_append, encode_compress2]
    simp (disch := decide) only [add_getElem, nttinv_getElem, ntt_getElem]
    rw [hmul_eq (kk := k .ML_KEM_512), mulVec2 _ _ 0 (by decide), mulVec2 _ _ 1 (by decide)]
    simp (disch := decide) only [ntt_getElem]
    simp only [Matrix.transpose_apply]
    simp (disch := decide) only [upd_same, upd_ne, Vector.getElem_setIfInBounds]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    unfold ctBytes specU specV
    simp only [flatMap_range2, dot]
    simp (disch := decide) only [vget!]
    rfl
  · simp only [update_eq, set_eq, innerProductNTT_768]
    simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, size768, List.range'_succ,
      List.range'_zero, List.forIn'_cons, List.forIn'_nil, pure_bind, Nat.zero_add, Nat.reduceAdd]
    simp only [Id.run, Vector.toList_cast, append_eq, Vector.toList_append, encode_compress3]
    simp (disch := decide) only [add_getElem, nttinv_getElem, ntt_getElem]
    rw [hmul_eq (kk := k .ML_KEM_768), mulVec3 _ _ 0 (by decide), mulVec3 _ _ 1 (by decide), mulVec3 _ _ 2 (by decide)]
    simp (disch := decide) only [ntt_getElem]
    simp only [Matrix.transpose_apply]
    simp (disch := decide) only [upd_same, upd_ne, Vector.getElem_setIfInBounds]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    unfold ctBytes specU specV
    simp only [flatMap_range3, dot]
    simp (disch := decide) only [vget!]
    rfl
  · simp only [update_eq, set_eq, innerProductNTT_1024]
    simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, size1024, List.range'_succ,
      List.range'_zero, List.forIn'_cons, List.forIn'_nil, pure_bind, Nat.zero_add, Nat.reduceAdd]
    simp only [Id.run, Vector.toList_cast, append_eq, Vector.toList_append, encode_compress4]
    simp (disch := decide) only [add_getElem, nttinv_getElem, ntt_getElem]
    rw [hmul_eq (kk := k .ML_KEM_1024), mulVec4 _ _ 0 (by decide), mulVec4 _ _ 1 (by decide), mulVec4 _ _ 2 (by decide),
      mulVec4 _ _ 3 (by decide)]
    simp (disch := decide) only [ntt_getElem]
    simp only [Matrix.transpose_apply]
    simp (disch := decide) only [upd_same, upd_ne, Vector.getElem_setIfInBounds]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    unfold ctBytes specU specV
    simp only [flatMap_range4, dot]
    simp (disch := decide) only [vget!]
    rfl

/-- `kpke_encrypt` is FIPS 203's `K-PKE.Encrypt`, given a decoded key whose
`t̂` and transposed matrix are those `ek` encodes. -/
theorem kpke_encrypt_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (d : Decoded ps X) (ek : 𝔹 (384 * k ps + 32))
    (hd : DecodedHolds ps d (fun j => (PolyVector.ByteDecode (k := k ps) 12 (slice ek 0 (384 * k ps)))[j]!)
      (fun i j => SampleNTT (slice ek (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)])))
    (m : mid.mlkem.Message) (r : mid.mlkem.KpkeRandomness) :
    mid.mlkem.Decoded.kpke_encrypt P d m r ⦃ c =>
      toVec _ c.val (ct_length ps c) =
        K_PKE.Encrypt ps ek (toVec 32 m.val m.property) (toVec 32 r.val r.property) ⦄ := by
  apply WP.spec_mono (kpke_encrypt_spec hv h ps P hP d _ _ hd m r)
  intro c hc
  apply Vector.toList_inj.mp
  rw [toVec_toList, hc, encrypt_eq]
  rfl

end MlKemEncrypt

end rind.x86_64
