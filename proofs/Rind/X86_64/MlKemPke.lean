module
public import Rind.X86_64.MlKemPoly
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n rind.x86_64.mlkem

/-!
# K-PKE on x86_64

`mid::mlkem`'s K-PKE for each parameter set `ps`, over `MlKemPoly`'s vector
specs. The translation takes the set's `Params` impl as a parameter, since
Aeneas does not translate it: `IsSet ps` states what the set's impl is.
-/

namespace rind.x86_64

namespace MlKemPke

open MlKemCoding MlKemLayout MlKemPoly
open low.generic.mlkem (MlkemPoly MlkemMulCache)

/-! ## The parameter sets

Each set's `Params` impl holds `[Poly; k]` vectors, `[Poly; k * k]`
matrices, and byte arrays of FIPS 203's lengths: `384k + 32` for the
encapsulation key, `32(d_u k + d_v)` for the ciphertext, and `768k + 96` for
the decapsulation key. -/

/-- `ps`'s `k`, as a `usize`. -/
def kU : ParameterSet → Usize
  | .ML_KEM_512 => 2#usize
  | .ML_KEM_768 => 3#usize
  | .ML_KEM_1024 => 4#usize

/-- `ps`'s `k * k`, a matrix's polynomials. -/
def kkU : ParameterSet → Usize
  | .ML_KEM_512 => 4#usize
  | .ML_KEM_768 => 9#usize
  | .ML_KEM_1024 => 16#usize

/-- `ps`'s `η₁`, `d_u`, and `d_v`, as `usize`s. -/
def eta1U : ParameterSet → Usize
  | .ML_KEM_512 => 3#usize
  | .ML_KEM_768 => 2#usize
  | .ML_KEM_1024 => 2#usize

def duU : ParameterSet → Usize
  | .ML_KEM_512 => 10#usize
  | .ML_KEM_768 => 10#usize
  | .ML_KEM_1024 => 11#usize

def dvU : ParameterSet → Usize
  | .ML_KEM_512 => 4#usize
  | .ML_KEM_768 => 4#usize
  | .ML_KEM_1024 => 5#usize

/-- The encapsulation key's, ciphertext's, and decapsulation key's lengths. -/
def ekU : ParameterSet → Usize
  | .ML_KEM_512 => 800#usize
  | .ML_KEM_768 => 1184#usize
  | .ML_KEM_1024 => 1568#usize

def ctU : ParameterSet → Usize
  | .ML_KEM_512 => 768#usize
  | .ML_KEM_768 => 1088#usize
  | .ML_KEM_1024 => 1568#usize

def dkU : ParameterSet → Usize
  | .ML_KEM_512 => 1632#usize
  | .ML_KEM_768 => 2400#usize
  | .ML_KEM_1024 => 3168#usize

@[simp] theorem kU_val (ps : ParameterSet) : (kU ps).val = k ps := by cases ps <;> rfl
@[simp] theorem kkU_val (ps : ParameterSet) : (kkU ps).val = k ps * k ps := by cases ps <;> rfl
@[simp] theorem eta1U_val (ps : ParameterSet) : (eta1U ps).val = η₁ ps := by cases ps <;> rfl
@[simp] theorem duU_val (ps : ParameterSet) : (duU ps).val = dᵤ ps := by cases ps <;> rfl
@[simp] theorem dvU_val (ps : ParameterSet) : (dvU ps).val = dᵥ ps := by cases ps <;> rfl
@[simp] theorem ekU_val (ps : ParameterSet) : (ekU ps).val = 384 * k ps + 32 := by cases ps <;> rfl
@[simp] theorem ctU_val (ps : ParameterSet) : (ctU ps).val = 32 * (dᵤ ps * k ps + dᵥ ps) := by
  cases ps <;> rfl
@[simp] theorem dkU_val (ps : ParameterSet) : (dkU ps).val = 768 * k ps + 96 := by cases ps <;> rfl

theorem rank_k (ps : ParameterSet) : Rank (k ps) := by cases ps <;> simp [Rank]

abbrev Vec (ps : ParameterSet) := Std.Array Poly (kU ps)
abbrev Mat (ps : ParameterSet) := Std.Array Poly (kkU ps)
abbrev Cache (ps : ParameterSet) := Std.Array MlkemMulCache (kU ps)
abbrev Enc (ps : ParameterSet) := Std.Array (Std.Array U8 384#usize) (kU ps)
abbrev EkBytes (ps : ParameterSet) := Std.Array U8 (ekU ps)
abbrev CtBytes (ps : ParameterSet) := Std.Array U8 (ctU ps)
abbrev DkBytes (ps : ParameterSet) := Std.Array U8 (dkU ps)

/-- A `Params` impl over `ps`'s types. -/
abbrev Params (ps : ParameterSet) (X : Type) :=
  mid.mlkem.Params X (Vec ps) (Mat ps) (EkBytes ps) (CtBytes ps) (DkBytes ps) (Cache ps) (Enc ps)

/-- A decapsulation key, encapsulation key, and decoded encapsulation key over `ps`'s types. -/
abbrev DecapKey (ps : ParameterSet) (X : Type) :=
  mid.mlkem.DecapKey X (Vec ps) (Mat ps) (EkBytes ps) (CtBytes ps) (DkBytes ps) (Cache ps) (Enc ps)
abbrev EncapKey (ps : ParameterSet) (X : Type) :=
  mid.mlkem.EncapKey X (Vec ps) (Mat ps) (EkBytes ps) (CtBytes ps) (DkBytes ps) (Cache ps) (Enc ps)
abbrev Decoded (ps : ParameterSet) (X : Type) :=
  mid.mlkem.Decoded X (Vec ps) (Mat ps) (EkBytes ps) (CtBytes ps) (DkBytes ps) (Cache ps) (Enc ps)

/-- `P` is `ps`'s `Params` impl: its constants, and its types' `FixedArray`
impls those of arrays. -/
structure IsSet (ps : ParameterSet) {X : Type} (P : Params ps X) : Prop where
  K : P.K = ok (kU ps)
  ETA1 : P.ETA1 = ok (eta1U ps)
  DU : P.DU = ok (duU ps)
  DV : P.DV = ok (dvU ps)
  vec : IsArray P.VectorInst.FixedArraySelfMlkemPolyInst
  cache : IsArray P.VectorInst.FixedArraySelf_MulCacheMlkemMulCacheInst
  enc : IsArray P.VectorInst.FixedArraySelf_EncodedArrayU8384Inst
  mat : IsArray P.FixedArraySelf_MatrixMlkemPolyInst
  ek : IsArray P.FixedArraySelf_EncapKeyBytesU8Inst
  ct : IsArray P.FixedArraySelf_CiphertextBytesU8Inst
  dk : IsArray P.FixedArraySelf_DecapKeyBytesU8Inst

theorem Holds.mono {lo hi lo' hi' : ℤ} {n : ℕ} {a : List I16} {F : Polynomial} (h : Holds lo hi n a F)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : Holds lo' hi' n a F :=
  fun p hp => ⟨le_trans h1 (h p hp).1, le_trans (h p hp).2.1 h2, (h p hp).2.2⟩

/-- `len` bytes of `l` from `off`. -/
abbrev sub (l : List U8) (off len : ℕ) : List U8 := (l.drop off).take len

theorem sub_length (l : List U8) (off len : ℕ) (h : off + len ≤ l.length) : (sub l off len).length = len := by
  simp only [sub, List.length_take, List.length_drop]
  omega

theorem mul_succ_le (a j n : ℕ) (h : j < n) : a * j + a ≤ a * n := by
  have := Nat.mul_le_mul_left a (show j + 1 ≤ n by omega)
  rw [Nat.mul_succ] at this
  exact this

theorem du_bounds (ps : ParameterSet) : 10 ≤ dᵤ ps ∧ dᵤ ps ≤ 11 := by cases ps <;> decide
theorem dv_bounds (ps : ParameterSet) : 4 ≤ dᵥ ps ∧ dᵥ ps ≤ 5 := by cases ps <;> decide
theorem k_bounds (ps : ParameterSet) : 2 ≤ (k ps : ℕ) ∧ (k ps : ℕ) ≤ 4 := by cases ps <;> decide

/-- A ciphertext's `c_1` is its first `32 d_u k` bytes, and `c_2` the `32 d_v` after. -/
theorem ct_c1 (ps : ParameterSet) (c : List U8) (hc : c.length = 32 * (dᵤ ps * k ps + dᵥ ps)) :
    32 * dᵤ ps * k ps ≤ c.length := by
  rw [hc]; cases ps <;> decide

theorem ct_c2 (ps : ParameterSet) (c : List U8) (hc : c.length = 32 * (dᵤ ps * k ps + dᵥ ps)) :
    32 * dᵤ ps * k ps + 32 * dᵥ ps ≤ c.length := by
  rw [hc]; cases ps <;> decide

/-- `Decompress_D(ByteDecode_D)` of polynomial `j` of `u`'s first `n`
polynomials of `32 * D` bytes each. -/
def decompU (D n : ℕ) (u : List U8) (hu : 32 * D * n ≤ u.length) (j : ℕ) : Polynomial :=
  if hj : j < n ∧ 1 ≤ D ∧ D ≤ 11 then
    Polynomial.Decompress D (ByteDecode (toVec (32 * D) (sub u (32 * D * j) (32 * D))
      (sub_length _ _ _ (le_trans (mul_succ_le _ _ _ hj.1) hu))) (by omega)) (by omega)
  else 0

/-- `Decompress_D(ByteDecode_D)` of `c`'s `32 * D` bytes from `off`. -/
def decompV (D off : ℕ) (c : List U8) (hc : off + 32 * D ≤ c.length) : Polynomial :=
  if hD : 1 ≤ D ∧ D ≤ 11 then
    Polynomial.Decompress D (ByteDecode (toVec (32 * D) (sub c off (32 * D)) (sub_length _ _ _ hc)) (by omega))
      (by omega)
  else 0

theorem decompU_congr {D D' n : ℕ} (h : D = D') (u : List U8) (hu : 32 * D * n ≤ u.length)
    (hu' : 32 * D' * n ≤ u.length) (j : ℕ) : decompU D n u hu j = decompU D' n u hu' j := by
  subst h; rfl

theorem decompV_congr {D D' off : ℕ} (h : D = D') (c : List U8) (hc : off + 32 * D ≤ c.length)
    (hc' : off + 32 * D' ≤ c.length) : decompV D off c hc = decompV D' off c hc' := by
  subst h; rfl

/-- `K-PKE.Decrypt`'s `w`, as rind computes it. -/
def decrypt (ps : ParameterSet) (dk : Enc ps) (c : List U8) (hc : c.length = 32 * (dᵤ ps * k ps + dᵥ ps)) :
    Polynomial :=
  decompV (dᵥ ps) (32 * dᵤ ps * k ps) c (ct_c2 ps c hc) -
    NTTInv (dot (k ps) (fun j => decode12 (dk.val[j]!))
      (fun j => NTT (decompU (dᵤ ps) (k ps) c (ct_c1 ps c hc) j)))

theorem decompress_vector_loop_spec (D L : Usize) (hD : 1 ≤ D.val ∧ D.val ≤ 11) (hL : L.val = 32 * D.val)
    (n : ℕ) (hn : n ≤ 4) (bytes : Slice U8) (hb : 32 * D.val * n ≤ bytes.val.length) (polys : Slice Poly)
    (hl : polys.length = n) (it : core.ops.range.Range Usize) (hs : it.start.val = 0) (he : it.end.val = n) :
    mid.mlkem.decompress_vector_loop D L it bytes polys ⦃ y => y.length = n ∧
      ∀ j < n, Holds 0 3328 256 (y.val[j]!).val (decompU D.val n bytes.val hb j) ⦄ := by
  unfold mid.mlkem.decompress_vector_loop
  apply WP.spec_mono (slice_loop (α := Poly) n (fun _ _ _ => True)
    (fun j _ b => Holds 0 3328 256 b.val (decompU D.val n bytes.val hb j)) _ ?_ polys hl (fun _ _ => trivial) it hs he)
  · intro y hy
    exact hy
  · intro it s he hs hl _
    simp only
    unfold mid.mlkem.decompress_vector_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      have hjl := mul_succ_le (32 * D.val) it.start.val n (by omega)
      have hLb : L.val ≤ 352 := by omega
      have hiL : L.val * it.start.val ≤ 352 * 4 := Nat.mul_le_mul hLb (by omega)
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hi1v : i1.val = 32 * D.val * it.start.val := by rw [hi1, hL, Nat.mul_comm]
      have hi2v : i2.val = 32 * D.val * it.start.val + 32 * D.val := by rw [hi2, hi1v, hL]
      step as ⟨s1, hs1, hsl⟩
      have hs1l : s1.val.length = L.val := by
        show s1.length = _
        rw [hsl, hi2v, hi1v, hL]
        omega
      rw [try_from_ok L s1 hs1l]
      simp only [core.result.Result.unwrap]
      step as ⟨a, back', ha, hb'⟩
      subst hb'
      step with decompress_spec D (L := L) hD hL (Std.Array.from (n := L) s1.val hs1l) a
        as ⟨a2, ha2⟩
      refine ⟨by rw [he1]; exact he, hst, by omega, by rw [set_length]; exact hl, ?_,
        fun j hj => set_getElem!_ne _ _ _ _ hj⟩
      rw [set_getElem!_self _ _ _ (by omega)]
      have hv : s1.val = sub bytes.val (32 * D.val * it.start.val) (32 * D.val) := by
        rw [hs1, hi1v, hi2v]
        simp only [sub, List.slice]
        congr 1
        omega
      unfold decompU
      rw [dite_true' ⟨by omega, hD⟩]
      convert ha2 using 4
      rw [Std.Array.from_val, hv]
    · obtain ⟨rfl, hst⟩ := ho
      apply (WP.spec_ok _).2
      exact ⟨by omega, rfl⟩

theorem ct_length (ps : ParameterSet) (c : CtBytes ps) : c.val.length = 32 * (dᵤ ps * k ps + dᵥ ps) := by
  rw [c.property, ctU_val]

theorem kpke_decrypt_spec (hv : Simd) (ps : ParameterSet) {X : Type} (P : Params ps X) (hP : IsSet ps P)
    (key : DecapKey ps X) (c : CtBytes ps) :
    mid.mlkem.DecapKey.kpke_decrypt P key c ⦃ m =>
      toVec (32 * 1) m.val m.property =
        ByteEncode 1 (Polynomial.Compress 1 (decrypt ps key.dk_pke c.val (ct_length ps c))) ⦄ := by
  unfold mid.mlkem.DecapKey.kpke_decrypt
  simp only [hP.ct.as_ref, hP.DU, hP.K, hP.DV, zero_eq _ hP.vec, zero1_eq, hP.vec.as_mut]
  have hcl : c.val.length = 32 * (dᵤ ps * k ps + dᵥ ps) := by rw [c.property, ctU_val]
  have hdu := du_bounds ps
  have hdv := dv_bounds ps
  have hk := k_bounds ps
  have hc1c := ct_c1 ps c.val hcl
  have hc2c := ct_c2 ps c.val hcl
  have hduU : (duU ps).val ≤ 11 := by rw [duU_val]; omega
  step as ⟨s, hs⟩
  step as ⟨i1, hi1⟩
  have hb3 : i1.val * (kU ps).val ≤ 1408 := by
    rw [hi1, duU_val, kU_val]
    clear * -
    cases ps <;> decide
  step as ⟨i3, hi3⟩
  have hsl : s.length = 32 * (dᵤ ps * k ps + dᵥ ps) := by show s.val.length = _; rw [hs]; exact hcl
  have hi3v : i3.val = 32 * dᵤ ps * k ps := by rw [hi3, hi1, duU_val, kU_val]
  step as ⟨c_1, c_2, hl1, hl2, hv1, hv2⟩
  have hc1 : 32 * dᵤ ps * k ps ≤ c_1.val.length := by
    show _ ≤ c_1.length
    omega
  apply spec_bind_ok
  refine WP.spec_bind (Pₘ := fun (r : mid.mlkem.Coeffs (Vec ps) mid.mlkem.Normal) =>
    VHolds 0 3328 (k ps) r.1.val (decompU (dᵤ ps) (k ps) c_1.val hc1)) ?_ ?_
  · generalize Std.Array.repeat (kU ps) (Std.Array.repeat 256#usize 0#i16) = z0
    have key : ∀ (D L : Usize), 1 ≤ D.val ∧ D.val ≤ 11 → L.val = 32 * D.val → D.val = dᵤ ps →
        (do
          let (s1, as_mut_back) ← Array.Insts.CoreConvertAsMutSlice.as_mut z0
          let s2 ← mid.mlkem.decompress_vector D L c_1 s1
          ok ((as_mut_back s2, ()) : mid.mlkem.Coeffs (Vec ps) mid.mlkem.Normal)) ⦃ r =>
          VHolds 0 3328 (k ps) r.1.val (decompU (dᵤ ps) (k ps) c_1.val hc1) ⦄ := by
      intro D L hD hL hDu
      simp only [Array.Insts.CoreConvertAsMutSlice.as_mut]
      unfold mid.mlkem.decompress_vector
      apply spec_bind_ok
      refine WP.spec_bind (decompress_vector_loop_spec D L hD hL (k ps) hk.2 c_1 (by rw [hDu]; exact hc1)
        _ ?_ _ ?_ ?_) ?_
      · simp [Slice.length]
      · rfl
      · show (Slice.len _).val = _
        rw [Slice.len_val]
        simp [Slice.length]
      intro s2 ⟨hl2', hq2⟩
      apply (WP.spec_ok _).2
      have hl2'' : s2.length = (kU ps).val := by rw [kU_val]; exact hl2'
      beta_reduce
      rw [dite_true' hl2'']
      intro j hj
      rw [Std.Array.from_val, ← decompU_congr hDu]
      exact hq2 j hj
    have h10 : (10#usize).val = 10 := rfl
    have h11 : (11#usize).val = 11 := rfl
    rcases ps <;> simp only [duU, h10, h11]
    · exact key 10#usize 320#usize (by decide) rfl rfl
    · exact key 10#usize 320#usize (by decide) rfl rfl
    · exact key 11#usize 352#usize (by decide) rfl rfl
  intro u hu
  obtain ⟨u, upd⟩ := u
  generalize Std.Array.repeat 256#usize 0#i16 = z1
  have hct : 32 * (dᵤ ps * k ps + dᵥ ps) = 32 * dᵤ ps * k ps + 32 * dᵥ ps := by ring
  have hsl' : s.val.length = 32 * (dᵤ ps * k ps + dᵥ ps) := hsl
  have hc2l : c_2.val.length = 32 * dᵥ ps := by
    show c_2.length = _
    rw [hl2, hsl, hi3v]
    omega
  have hc2v : c_2.val = sub c.val (32 * dᵤ ps * k ps) (32 * dᵥ ps) := by
    rw [hv2, hi3v, hs]
    simp only [sub]
    rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
  apply spec_bind_ok
  refine WP.spec_bind (Pₘ := fun (r : mid.mlkem.Coeffs MlkemPoly mid.mlkem.Normal) =>
    Holds 0 3328 256 r.1.val (decompV (dᵥ ps) (32 * dᵤ ps * k ps) c.val hc2c)) ?_ ?_
  · have key : ∀ (D L : Usize), 1 ≤ D.val ∧ D.val ≤ 11 → L.val = 32 * D.val → D.val = dᵥ ps →
        (do
          let r ← core.array.TryFromSharedArraySlice.try_from L c_2
          let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
          let mp2 ← mid.mlkem.decompress D a z1
          ok ((mp2, ()) : mid.mlkem.Coeffs MlkemPoly mid.mlkem.Normal)) ⦃ r =>
          Holds 0 3328 256 r.1.val (decompV (dᵥ ps) (32 * dᵤ ps * k ps) c.val hc2c) ⦄ := by
      intro D L hD hL hDv
      have hc2L : c_2.val.length = L.val := by rw [hc2l, hL, hDv]
      rw [try_from_ok L c_2 hc2L]
      simp only [core.result.Result.unwrap, bind_ok]
      apply WP.spec_bind (decompress_spec D (L := L) hD hL (Std.Array.from c_2.val hc2L) z1)
      intro a3 ha3
      apply (WP.spec_ok _).2
      rw [← decompV_congr hDv _ (by rw [hDv]; exact hc2c)]
      unfold decompV
      rw [dite_true' hD]
      convert ha3 using 4
      rw [Std.Array.from_val, hc2v, hDv]
    have h4 : (4#usize).val = 4 := rfl
    have h5 : (5#usize).val = 5 := rfl
    rcases ps <;> simp only [dvU, h4, h5]
    · exact key 4#usize 128#usize (by decide) rfl rfl
    · exact key 4#usize 128#usize (by decide) rfl rfl
    · exact key 5#usize 160#usize (by decide) rfl rfl
  intro a ha
  obtain ⟨a, pda⟩ := a
  apply WP.spec_bind (from_bytes_spec hv P.VectorInst hP.vec hP.enc key.dk_pke)
  intro sh hsh
  obtain ⟨sh, pds⟩ := sh
  apply WP.spec_bind (ntt_spec hv _ hP.vec u (decompU (dᵤ ps) (k ps) c_1.val hc1)
    (fun j hj => Holds.mono (hu j (by rw [← kU_val]; exact hj)) (by norm_num) (by norm_num)))
  intro uh huh
  obtain ⟨uh, pdu⟩ := uh
  apply WP.spec_bind (mul_cache_spec hv P.VectorInst hP.vec hP.cache uh _ (fun j hj => (huh j hj).ncongr))
  intro uc huc
  obtain ⟨uc, pdc⟩ := uc
  apply WP.spec_bind (dot_and_inverse_ntt_spec hv (by rw [kU_val]; exact rank_k ps) P.VectorInst hP.vec hP.cache
    sh uh uc _ _ (fun j hj => (hsh j hj).mono (by norm_num) (by norm_num)) (fun j hj => (huh j hj).ncongr) huc)
  intro t ht
  obtain ⟨t, pdt⟩ := t
  apply WP.spec_bind (sub_spec hv a t _ _ (Holds.congr ha) (Holds.congr ht) (fun p hp => by
    have h1 := ha p hp
    have h2 := ht p hp
    dsimp only at h1 h2
    constructor <;> omega))
  intro w hw
  apply WP.spec_mono (to_message_bits_spec w _ hw)
  intro m hm
  rw [hm]
  have hU : decompU (dᵤ ps) (k ps) c_1.val hc1 = decompU (dᵤ ps) (k ps) c.val hc1c := by
    funext j
    unfold decompU
    split_ifs with hj
    · congr 3
      have hjl := mul_succ_le (32 * dᵤ ps) j (k ps) hj.1
      rw [hv1, hi3v, hs]
      simp only [sub, List.drop_take, List.take_take]
      congr 1
      omega
    · rfl
  unfold decrypt
  simp only [hU, kU_val]

/-! ## FIPS 203's `K-PKE.Decrypt` -/

theorem sub_getElem! (l : List U8) (off len i : ℕ) (hi : i < len) : (sub l off len)[i]! = l[off + i]! := by
  simp only [sub, List.getElem!_eq_getElem?_getD, List.getElem?_take, hi, ite_true, List.getElem?_drop]

theorem toVec_getElem (n : ℕ) (l : List U8) (h : l.length = n) (i : ℕ) (hi : i < n) :
    (toVec n l h)[i] = (l[i]!).bv := by
  simp only [toVec, bv, Vector.getElem_mk, List.getElem_toArray, List.getElem_map]
  rw [getElem!_pos l i (by omega)]

theorem slice_toVec {n : ℕ} (l : List U8) (h : l.length = n) (off len : ℕ) (h' : off + len ≤ n) :
    slice (toVec n l h) off len h' = toVec len (sub l off len) (sub_length _ _ _ (by omega)) := by
  apply Vector.ext
  intro i hi
  simp only [slice, Vector.getElem_ofFn, toVec_getElem, sub_getElem! _ _ _ _ hi]

theorem innerProductNTT_512 (v w : PolyVector q (k .ML_KEM_512)) :
    PolyVector.innerProductNTT v w = MultiplyNTTs v[0] w[0] + MultiplyNTTs v[1] w[1] := by
  unfold PolyVector.innerProductNTT
  simp [Id.run, Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, k, List.range'_succ, Polynomial.zero_add]
  rfl

theorem innerProductNTT_768 (v w : PolyVector q (k .ML_KEM_768)) :
    PolyVector.innerProductNTT v w = MultiplyNTTs v[0] w[0] + MultiplyNTTs v[1] w[1] + MultiplyNTTs v[2] w[2] := by
  unfold PolyVector.innerProductNTT
  simp [Id.run, Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, k, List.range'_succ, Polynomial.zero_add]
  rfl

theorem innerProductNTT_1024 (v w : PolyVector q (k .ML_KEM_1024)) :
    PolyVector.innerProductNTT v w =
      MultiplyNTTs v[0] w[0] + MultiplyNTTs v[1] w[1] + MultiplyNTTs v[2] w[2] + MultiplyNTTs v[3] w[3] := by
  unfold PolyVector.innerProductNTT
  simp [Id.run, Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, k, List.range'_succ, Polynomial.zero_add]
  rfl

theorem enc_flat_length (ps : ParameterSet) (dk : Enc ps) : (dk.val.flatMap (·.val)).length = 384 * k ps := by
  rw [flat_length, dk.property, kU_val]
  exact Nat.mul_comm _ _

/-- `dk`'s `k` encoded polynomials as `K-PKE`'s decryption key. -/
def dkPke (ps : ParameterSet) (dk : Enc ps) : 𝔹 (384 * k ps) :=
  toVec (384 * k ps) (dk.val.flatMap (·.val)) (enc_flat_length ps dk)

theorem sub_flat (ps : ParameterSet) (dk : Enc ps) (j off len : ℕ) (hj : j < k ps) (ho : off = 384 * j)
    (hl : len = 384) : sub (dk.val.flatMap (·.val)) off len = (dk.val[j]!).val := by
  subst ho hl
  have hl := enc_flat_length ps dk
  have hd : dk.val.length = k ps := by rw [dk.property, kU_val]
  have hjl := mul_succ_le 384 j (k ps) hj
  apply List.ext_getElem
  · rw [sub_length _ _ _ (by omega), (dk.val[j]!).property]; rfl
  · intro p h1 h2
    have hp : p < 384 := by rw [sub_length _ _ _ (by omega)] at h1; exact h1
    rw [← getElem!_pos (sub _ _ _) p h1, ← getElem!_pos _ p h2, sub_getElem! _ _ _ _ hp]
    exact flat_getElem! dk.val j p (by omega) hp

theorem slice_cast {n n' : ℕ} (v : 𝔹 n) (h : n = n') (off len : ℕ) (h1 : off + len ≤ n') :
    slice (v.cast h) off len h1 = slice v off len (by omega) := by
  apply Vector.ext
  intro i hi
  simp [slice]

theorem sub_sub0 (l : List U8) (a off len : ℕ) (h : off + len ≤ a) : sub (sub l 0 a) off len = sub l off len := by
  simp only [sub, List.drop_zero, List.drop_take, List.take_take]
  congr 1
  omega

/-- `decrypt` is `K-PKE.Decrypt`'s `w`. -/
theorem decrypt_fips (ps : ParameterSet) (dk : Enc ps) (c : CtBytes ps) :
    ByteEncode 1 (Polynomial.Compress 1 (decrypt ps dk c.val (ct_length ps c))) =
      K_PKE.Decrypt ps (dkPke ps dk) (toVec _ c.val (ct_length ps c)) := by
  unfold K_PKE.Decrypt
  rcases ps <;>
  simp only [innerProductNTT_512, innerProductNTT_768, innerProductNTT_1024, PolyVector.NTT,
    PolyVector.Decompress, PolyVector.ByteDecode, Vector.getElem_map, Vector.getElem_ofFn, slice_cast, slice_toVec,
    dkPke] <;>
  simp (disch := decide) only [sub_sub0]
  · simp only [sub_flat .ML_KEM_512 dk 0 (32 * 12 * 0) (32 * 12) (by decide) rfl rfl,
      sub_flat .ML_KEM_512 dk 1 (32 * 12 * 1) (32 * 12) (by decide) rfl rfl]
    rfl
  · simp only [sub_flat .ML_KEM_768 dk 0 (32 * 12 * 0) (32 * 12) (by decide) rfl rfl,
      sub_flat .ML_KEM_768 dk 1 (32 * 12 * 1) (32 * 12) (by decide) rfl rfl,
      sub_flat .ML_KEM_768 dk 2 (32 * 12 * 2) (32 * 12) (by decide) rfl rfl]
    rfl
  · simp only [sub_flat .ML_KEM_1024 dk 0 (32 * 12 * 0) (32 * 12) (by decide) rfl rfl,
      sub_flat .ML_KEM_1024 dk 1 (32 * 12 * 1) (32 * 12) (by decide) rfl rfl,
      sub_flat .ML_KEM_1024 dk 2 (32 * 12 * 2) (32 * 12) (by decide) rfl rfl,
      sub_flat .ML_KEM_1024 dk 3 (32 * 12 * 3) (32 * 12) (by decide) rfl rfl]
    rfl

/-- `kpke_decrypt` is FIPS 203's `K-PKE.Decrypt`. -/
theorem kpke_decrypt_fips (hv : Simd) (ps : ParameterSet) {X : Type} (P : Params ps X) (hP : IsSet ps P)
    (key : DecapKey ps X) (c : CtBytes ps) :
    mid.mlkem.DecapKey.kpke_decrypt P key c ⦃ m =>
      toVec 32 m.val m.property = K_PKE.Decrypt ps (dkPke ps key.dk_pke) (toVec _ c.val (ct_length ps c)) ⦄ := by
  apply WP.spec_mono (kpke_decrypt_spec hv ps P hP key c)
  intro m hm
  rw [← decrypt_fips]
  exact hm

end MlKemPke

end rind.x86_64
