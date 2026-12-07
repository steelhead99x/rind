module
public import Rind.X86_64.MlDsaComputeT
public import Rind.X86_64.MlDsaExpandS
public import Rind.X86_64.MlDsaVerifyFips
public import Rind.MlDsaSigning
@[expose] public section

/-!
# ML-DSA's key generation on x86_64

`keygen` is FIPS 204's `ML-DSA.KeyGen_internal` (Algorithm 6) whenever its
`ExpandA` and `ExpandS` finish within the bytes a bound allows: it derives
`ρ`, `ρ'` and `K` from `H(ξ ‖ k ‖ ℓ, 128)`, samples `s₁` and `s₂`
(`Rind.X86_64.MlDsaExpandS`), packs them into the private key, moves `s₁`
into the NTT domain, expands `Â` (`Rind.X86_64.MlDsaExpand`), computes and
packs `t₁` and `t₀` (`Rind.X86_64.MlDsaComputeT`), and hashes the public key
into `tr`. `keygen_44`, `keygen_65` and `keygen_87` state it for each
parameter set's `Params` impl.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64
open MlKemCoding MlDsaRoutines MlDsaPack MlDsaW1 MlDsaVerify MlDsaKeyPack MlDsaComputeT MlDsaExpand MlDsaExpandS
open MlDsaBall MlDsaVerifyFips
open Fin.CommRing rind.spec.s2n.mldsa

namespace MlDsaKeygen

/-- Writing chunk `i` of `len` elements, after `o` and the first `i` chunks,
extends them by one. -/
theorem chunk_step_off {α β : Type} (f : α → β) (L L0 X : List α) (G : ℕ → List β) (o len i : ℕ)
    (hL : L.map f = (L0.take o).map f ++ (List.range i).flatMap G ++ (L0.drop (o + len * i)).map f)
    (hG : ∀ j < i, (G j).length = len) (hX : X.map f = G i) (hXl : X.length = len)
    (h : o + len * (i + 1) ≤ L0.length) (hLl : L.length = L0.length) :
    (L.setSlice! (o + len * i) X).map f =
      (L0.take o).map f ++ (List.range (i + 1)).flatMap G ++ (L0.drop (o + len * (i + 1))).map f := by
  have hA := length_flatMap_range G len i hG
  have hT : ((L0.take o).map f).length = o := by simp; omega
  rw [Nat.mul_succ] at h
  rw [setSlice!_split _ _ _ (by rw [hXl, hLl]; omega), List.map_append, List.map_append, List.map_take,
    List.map_drop, hL,
    show o + len * i = ((L0.take o).map f ++ (List.range i).flatMap G).length by
      rw [List.length_append, hT, hA],
    List.take_left' rfl, List.drop_append, ← List.map_drop, List.drop_drop, hX, List.range_succ,
    List.flatMap_append, hXl, List.length_append, hT, hA]
  simp [Nat.mul_succ, Nat.add_comm]
  rw [List.drop_eq_nil_of_le (by simp [hA]; omega), List.nil_append,
    show len + (o + len * i) = o + (len + len * i) by omega]

/-- A list's `flatMap`, by index. -/
theorem flatMap_by_index {α β : Type} [Inhabited α] (l : List α) (f : α → List β) :
    l.flatMap f = (List.range l.length).flatMap fun i => f l[i]! := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.flatMap_append, List.length_append, List.length_singleton, List.range_succ,
      List.flatMap_append, ih]
    congr 1
    · apply List.flatMap_congr
      intro i hi
      rw [List.mem_range] at hi
      rw [getElem!_pos (l ++ [a]) i (by simp; omega), getElem!_pos l i hi, List.getElem_append_left]
    · simp

theorem expandA_lengths (p : Params) (b : Bounds) (ρ : List Byte) (Ahat : List (List Poly))
    (h : expandA p b ρ = some Ahat) : Ahat.length = p.k ∧ ∀ i < p.k, (Ahat[i]!).length = p.ℓ := by
  unfold expandA at h
  have hr := mapM_range_some _ _ _ h
  exact ⟨hr.1, fun i hi => (mapM_range_some _ _ _ (hr.2 i hi)).1⟩

theorem expandS_facts (p : Params) (b : Bounds) (hη : p.η = 2 ∨ p.η = 4) (ρ : List Byte)
    (s1 s2 : List IPoly) (h : expandS p b ρ = some (s1, s2)) :
    s1.length = p.ℓ ∧ s2.length = p.k ∧
      (∀ j < p.ℓ, ∀ k < 256, -(p.η : ℤ) ≤ (s1[j]!)[k]! ∧ (s1[j]!)[k]! ≤ (p.η : ℤ)) ∧
      (∀ j < p.k, ∀ k < 256, -(p.η : ℤ) ≤ (s2[j]!)[k]! ∧ (s2[j]!)[k]! ≤ (p.η : ℤ)) := by
  unfold expandS at h
  cases h1 : (List.range p.ℓ).mapM (fun r =>
      rejBoundedPoly p.η b.rejBounded (ρ ++ integerToBytes r 2)) with
  | none => simp [h1] at h
  | some s1' =>
    cases h2 : (List.range p.k).mapM (fun r =>
        rejBoundedPoly p.η b.rejBounded (ρ ++ integerToBytes (r + p.ℓ) 2)) with
    | none => simp [h1, h2] at h
    | some s2' =>
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hr1 := mapM_range_some _ _ _ h1
      have hr2 := mapM_range_some _ _ _ h2
      exact ⟨hr1.1, hr2.1, fun j hj => rejBoundedPoly_bound _ _ hη _ _ (hr1.2 j hj),
        fun j hj => rejBoundedPoly_bound _ _ hη _ _ (hr2.2 j hj)⟩

/-- `H(ξ ‖ k ‖ ℓ, 128)`, the seeds `ρ`, `ρ'` and `K` (Algorithm 6, line 1). -/
def seedH (p : Params) (ξ : List Byte) : List Byte :=
  H (ξ ++ integerToBytes p.k 1 ++ integerToBytes p.ℓ 1) 128

/-- `t = NTT⁻¹(Â ∘ NTT(s₁)) + s₂` (Algorithm 6, line 5). -/
def tVec (Ahat : List (List Poly)) (s1 s2 : List IPoly) : List Poly :=
  addVec ((matrixVectorNTT Ahat (s1.map fun s => ntt (toRq s))).map nttInv) (s2.map toRq)

theorem keyGenInternal_some (p : Params) (b : Bounds) (ξ pkS skS : List Byte)
    (h : keyGenInternal p b ξ = some (pkS, skS)) :
    ∃ Ahat s1 s2, expandA p b ((seedH p ξ).take 32) = some Ahat ∧
      expandS p b (((seedH p ξ).drop 32).take 64) = some (s1, s2) ∧
      pkS = pkEncode ((seedH p ξ).take 32)
        ((tVec Ahat s1 s2).map fun ti => ti.map fun c => (power2Round c).1.toNat) ∧
      skS = skEncode p ((seedH p ξ).take 32) (((seedH p ξ).drop 96).take 32) (H pkS 64) s1 s2
        ((tVec Ahat s1 s2).map fun ti => ti.map fun c => (power2Round c).2) := by
  unfold keyGenInternal at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨Ahat, hA, ⟨s1, s2⟩, hS, h1, h2⟩ := h
  refine ⟨Ahat, s1, s2, hA, hS, h1.symm, ?_⟩
  rw [← h2, ← h1]
  rfl

theorem sk_s_spec : mid.mldsa.SK_S ⦃ x => x.val = 128 ⦄ := by
  unfold mid.mldsa.SK_S mid.mldsa.SEED_LEN mid.mldsa.TR_LEN
  step*

theorem bitPack_length (c : IPoly) (η : ℕ) : (bitPack c η η).length = 32 * bitlen (2 * η) := by
  rw [bitPack_eq, simpleBitPack_length, two_mul]

/-- The packing loop writes each of `s₁` and `s₂` into the private key, after
`ρ`, `K`, and `tr`. -/
theorem keygen_loop_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (E : I32 × Usize)
    (hE : P.ETA = ok E.1) (hEv : E.1.val = 2 ∨ E.1.val = 4) (hEP : P.ETA_PACKED = ok E.2)
    (hEPv : E.2.val = 32 * bitlen (2 * E.1.val.toNat))
    (expanded : Slice Coeffs) (kl n : Usize) (S : ℕ → IPoly)
    (hS : ∀ i < n.val, ∀ k < 256, ((expanded.val[kl.val + i]!).val[k]!).val = (S i)[k]! ∧
      -E.1.val ≤ (S i)[k]! ∧ (S i)[k]! ≤ E.1.val)
    (hkl : kl.val + n.val ≤ expanded.length) (sk : Slice U8) (hsk : 128 + E.2.val * n.val ≤ sk.length) :
    mid.mldsa.keygen_loop P { start := 0#usize, «end» := n } sk expanded kl ⦃ r => r.length = sk.length ∧
      bv r.val = bv (sk.val.take 128) ++ (List.range n.val).flatMap (fun i => bitPack (S i) E.1.val.toNat E.1.val.toNat) ++
        bv (sk.val.drop (128 + E.2.val * n.val)) ⦄ := by
  unfold mid.mldsa.keygen_loop
  have hskl : sk.val.length = sk.length := rfl
  set G : ℕ → List Byte := fun i => bitPack (S i) E.1.val.toNat E.1.val.toNat with hG
  have hGl : ∀ j, (G j).length = E.2.val := fun j => by rw [hG, bitPack_length, hEPv]
  apply range_loop' (σ := Slice U8) n.val
    (fun t (g : Slice U8) => g.length = sk.length ∧
      bv g.val = bv (sk.val.take 128) ++ (List.range t).flatMap G ++ bv (sk.val.drop (128 + E.2.val * t))) _ _ _
    { start := 0#usize, «end» := n } sk rfl (by simp) ⟨rfl, by simp [bv]⟩
  rintro it g he' hs' ⟨hgl, hinv⟩
  unfold mid.mldsa.keygen_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl' : g.val.length = sk.length := hgl
    rw [hEP]
    simp only [bind_ok]
    have hmul : it.start.val * E.2.val + E.2.val ≤ E.2.val * n.val := by
      rw [Nat.mul_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have hmul' : E.2.val * it.start.val + E.2.val ≤ E.2.val * n.val := by rw [Nat.mul_comm E.2.val]; exact hmul
    have hel : expanded.val.length = expanded.length := rfl
    step as ⟨i2, hi2⟩
    step with sk_s_spec as ⟨i3, hi3⟩
    step as ⟨at', hat⟩
    step as ⟨i4, hi4⟩
    step as ⟨sl, back, hsl, hsll, hback⟩
    step as ⟨i5, hi5⟩
    step as ⟨mp, hmp⟩
    have hmp' : mp = expanded.val[kl.val + it.start.val]! := by
      rw [getElem!_pos expanded.val _ (by omega)]; simp only [hmp, hi5]
    step with pack_eta_spec P E.1 hE hEv sl (by rw [hsll, ← hEPv]; omega) mp (S it.start.val)
      (fun j hj => by rw [hmp']; exact hS _ (by omega) j hj) as ⟨s1, hs1⟩
    have hs1l : s1.val.length = E.2.val := by
      have := congrArg List.length hs1
      rw [List.length_map, bitPack_length, ← hEPv] at this
      exact this
    refine ⟨by rw [he1]; exact he', hst, by omega, ?_, ?_⟩
    · rw [hback]; simp [Slice.length, hgl']
    · rw [hback, Slice.setSlice!_val, hat, hi3, hi2, hst, Nat.mul_comm it.start.val E.2.val]
      have hinv' : g.val.map (fun x : U8 => x.bv) = (sk.val.take 128).map (fun x : U8 => x.bv) ++
          (List.range it.start.val).flatMap G ++ (sk.val.drop (128 + E.2.val * it.start.val)).map (fun x : U8 => x.bv) :=
        hinv
      exact chunk_step_off (fun x : U8 => x.bv) g.val sk.val s1.val G 128 E.2.val it.start.val hinv'
        (fun j _ => hGl j) hs1 hs1l (by rw [Nat.mul_succ]; omega) (by rw [hgl', hskl])
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = n.val := by omega
    rw [this] at hinv
    exact ⟨hgl, hinv⟩

/-- Overwriting the middle part `B` of a list with `X`, as long as `B`. -/
theorem map_setSlice_mid {α β : Type} (f : α → β) (L X : List α) (A B C : List β)
    (h : L.map f = A ++ B ++ C) (hX : X.length = B.length) :
    (L.setSlice! A.length X).map f = A ++ X.map f ++ C := by
  have hL : L.length = A.length + B.length + C.length := by
    have := congrArg List.length h
    simp at this
    omega
  rw [setSlice!_split _ _ _ (by omega), List.map_append, List.map_append, List.map_take, List.map_drop, h,
    hX, List.drop_left' (l₁ := A ++ B) (by simp), List.append_assoc A B C, List.take_left' rfl]

theorem tVec_get (Ahat : List (List Poly)) (s1 s2 : List IPoly) (i : ℕ) (hi : i < Ahat.length)
    (hi2 : i < s2.length) :
    (tVec Ahat s1 s2)[i]! = tRow (Ahat[i]!) (s1.map fun s => ntt (toRq s)) (s2[i]!) := by
  simp [tVec, addVec, matrixVectorNTT, tRow, getElem!_pos, hi, hi2]

theorem tVec_length (Ahat : List (List Poly)) (s1 s2 : List IPoly) (k : ℕ) (hA : Ahat.length = k)
    (hs2 : s2.length = k) : (tVec Ahat s1 s2).length = k := by
  simp [tVec, addVec, matrixVectorNTT, hA, hs2]

theorem sk_t0_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K L EP : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hEP : P.ETA_PACKED = ok EP) (hKv : K.val ≤ 8) (hLv : L.val ≤ 7)
    (hEPv : EP.val ≤ 128) :
    mid.mldsa.sk_t0 P ⦃ x => x.val = 128 + EP.val * (L.val + K.val) ⦄ := by
  unfold mid.mldsa.sk_t0
  simp only [hK, hL, hEP, bind_ok]
  have : (L.val + K.val) * EP.val ≤ 15 * 128 := Nat.mul_le_mul (by omega) hEPv
  step as ⟨i2, hi2⟩
  step as ⟨i4, hi4⟩
  step with sk_s_spec as ⟨i5, hi5⟩
  step as ⟨r, hr⟩
  rw [hr, hi5, hi4, hi2, Nat.mul_comm]

theorem slice_get {α : Type} [Inhabited α] (l : List α) (a b j : ℕ) (h : a + j < b) (hb : b ≤ l.length) :
    (l.slice a b)[j]! = l[a + j]! := by
  rw [List.slice, getElem!_pos _ j (by simp; omega), getElem!_pos l (a + j) (by omega)]
  simp [List.getElem_take, List.getElem_drop]

theorem take_get {α : Type} [Inhabited α] (l : List α) (n j : ℕ) (h : j < n) : (l.take n)[j]! = l[j]! := by
  simp [getElem!_def, h]

theorem list_map_get {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (l : List α) (j : ℕ)
    (h : j < l.length) : (l.map f)[j]! = f l[j]! := by
  rw [getElem!_pos _ j (by simpa using h), getElem!_pos l j h, List.getElem_map]

theorem map_setSlice_at {α β : Type} (f : α → β) (L X : List α) (A B C : List β) (o : ℕ) (hA : A.length = o)
    (h : L.map f = A ++ B ++ C) (hX : X.length = B.length) :
    (L.setSlice! o X).map f = A ++ X.map f ++ C := by
  subst hA
  exact map_setSlice_mid f L X A B C h hX

theorem drop_get {α : Type} [Inhabited α] (l : List α) (n j : ℕ) : (l.drop n)[j]! = l[n + j]! := by
  simp [getElem!_def, List.getElem?_drop]

theorem append_get_left {α : Type} [Inhabited α] (a b : List α) (j : ℕ) (h : j < a.length) :
    (a ++ b)[j]! = a[j]! := by
  simp [getElem!_def, List.getElem?_append_left h]

theorem append_get_right {α : Type} [Inhabited α] (a b : List α) (j : ℕ) (h : a.length ≤ j) :
    (a ++ b)[j]! = b[j - a.length]! := by
  simp [getElem!_def, List.getElem?_append_right h]

theorem take128 {α : Type} (l : List α) :
    l.take 128 = l.take 32 ++ (l.drop 32).take 32 ++ (l.drop 64).take 64 := by
  rw [show (128 : ℕ) = 32 + (32 + 64) from rfl, List.take_add, List.take_add, List.drop_drop,
    List.append_assoc]

theorem bv_setSlice (L X : List U8) (A B C : List Byte) (o : ℕ) (hA : A.length = o)
    (h : bv L = A ++ B ++ C) (hX : X.length = B.length) : bv (L.setSlice! o X) = A ++ bv X ++ C :=
  map_setSlice_at (fun x : U8 => x.bv) L X A B C o hA h hX

theorem t1Bytes_length (T : ℕ → Poly) (k : ℕ) : (t1Bytes T k).length = 320 * k := by
  unfold t1Bytes
  rw [length_flatMap_range _ 320 k (fun j _ => by rw [simpleBitPack_length]; rfl)]

theorem t0Bytes_length (T : ℕ → Poly) (k : ℕ) : (t0Bytes T k).length = 416 * k := by
  unfold t0Bytes
  rw [length_flatMap_range _ 416 k (fun j _ => by rw [bitPack_eq, simpleBitPack_length]; rfl)]

theorem t1_bytes_eq (Ahat : List (List Poly)) (s1 s2 : List IPoly) (k : ℕ) (hA : Ahat.length = k)
    (hs2 : s2.length = k) :
    ((tVec Ahat s1 s2).map fun ti => ti.map fun c => (power2Round c).1.toNat).flatMap
        (fun t => simpleBitPack t t1Max) =
      t1Bytes (fun i => tRow (Ahat[i]!) (s1.map fun s => ntt (toRq s)) (s2[i]!)) k := by
  rw [flatMap_by_index, List.length_map, tVec_length _ _ _ k hA hs2, t1Bytes]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [list_map_get _ _ _ (by rw [tVec_length _ _ _ k hA hs2]; exact hi),
    tVec_get _ _ _ _ (by rw [hA]; exact hi) (by rw [hs2]; exact hi)]

theorem t0_bytes_eq (Ahat : List (List Poly)) (s1 s2 : List IPoly) (k : ℕ) (hA : Ahat.length = k)
    (hs2 : s2.length = k) :
    ((tVec Ahat s1 s2).map fun ti => ti.map fun c => (power2Round c).2).flatMap
        (fun t => bitPack t (2 ^ (d - 1) - 1) (2 ^ (d - 1))) =
      t0Bytes (fun i => tRow (Ahat[i]!) (s1.map fun s => ntt (toRq s)) (s2[i]!)) k := by
  rw [flatMap_by_index, List.length_map, tVec_length _ _ _ k hA hs2, t0Bytes]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [list_map_get _ _ _ (by rw [tVec_length _ _ _ k hA hs2]; exact hi),
    tVec_get _ _ _ _ (by rw [hA]; exact hi) (by rw [hs2]; exact hi)]

theorem packs_eq (s1 s2 : List IPoly) (l k η : ℕ) (h1 : s1.length = l) (h2 : s2.length = k) :
    (List.range (l + k)).flatMap (fun i => bitPack (if i < l then s1[i]! else s2[i - l]!) η η) =
      s1.flatMap (bitPack · η η) ++ s2.flatMap (bitPack · η η) := by
  have e1 : (List.range l).flatMap (fun i => bitPack (if i < l then s1[i]! else s2[i - l]!) η η) =
      (List.range l).flatMap (fun i => bitPack s1[i]! η η) :=
    List.flatMap_congr (fun i hi => by rw [List.mem_range] at hi; rw [ite_eq_left hi])
  have e2 : ((List.range k).map (l + ·)).flatMap (fun i => bitPack (if i < l then s1[i]! else s2[i - l]!) η η) =
      (List.range k).flatMap (fun i => bitPack s2[i]! η η) := by
    rw [List.flatMap_map]
    exact List.flatMap_congr (fun i _ => by
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left])
  rw [List.range_add, List.flatMap_append, e1, e2, flatMap_by_index s1, flatMap_by_index s2, h1, h2]

theorem public_slice_ok {T : Type} (s : Slice T) : low.ct.public_slice s = ok s := by
  simp [low.ct.public_slice]

/-- `expanded` holds what `sign_internal` reads of private key `sk`: `Â = ExpandA(ρ)`,
and `NTT(s₁)`, `NTT(s₂)` and `NTT(t₀)` in rind's reduced form, all in the routines'
coefficient order (`layout`), for `skDecode(sk)`'s `ρ`, `s₁`, `s₂` and `t₀`, with `s₂`
within `η`. -/
def Holds (p : Params) (b : Bounds) (sk : List Byte) (expanded : Slice Coeffs) : Prop :=
  ∀ ρ Kb tr s1 s2 t0, skDecode p sk = (ρ, Kb, tr, s1, s2, t0) →
  ∀ Ahat, expandA p b ρ = some Ahat →
    p.k * p.ℓ + p.ℓ + p.k + p.k ≤ expanded.length ∧
    (∀ i < p.k, ∀ m < p.ℓ, ∀ j < 256,
      ((expanded.val[i * p.ℓ + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ)) ∧
    (∀ m < p.ℓ, nttPoly (expanded.val[p.k * p.ℓ + m]!) = ntt (toRq (s1[m]!)) ∧
      ∀ j < 256, |((expanded.val[p.k * p.ℓ + m]!).val[j]!).val| ≤ 75423752) ∧
    (∀ i < p.k, nttPoly (expanded.val[p.k * p.ℓ + p.ℓ + i]!) = ntt (toRq (s2[i]!)) ∧
      ∀ j < 256, |((expanded.val[p.k * p.ℓ + p.ℓ + i]!).val[j]!).val| ≤ 75423752) ∧
    (∀ i < p.k, ∀ j < 256, |(s2[i]!)[j]!| ≤ (p.η : ℤ)) ∧
    (∀ i < p.k, nttPoly (expanded.val[p.k * p.ℓ + p.ℓ + p.k + i]!) = ntt (toRq (t0[i]!)) ∧
      ∀ j < 256, |((expanded.val[p.k * p.ℓ + p.ℓ + p.k + i]!).val[j]!).val| ≤ 75423752)

set_option maxHeartbeats 1000000 in
/-- `keygen` writes FIPS 204's `ML-DSA.KeyGen_internal(ξ)` public and private
keys over the buffers it takes, for any bounds within which its `ExpandA` and
`ExpandS` finish. Each
`omega` first clears all but the facts it needs: the whole context makes some
take minutes and gigabytes. -/
theorem keygen_spec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K L EP : Usize) (E : I32)
    (hK : P.K = ok K) (hL : P.L = ok L) (hE : P.ETA = ok E) (hEP : P.ETA_PACKED = ok EP)
    (hKv : K.val ≤ 8) (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hEv : E.val = 2 ∨ E.val = 4)
    (hEPv : EP.val = 32 * bitlen (2 * E.val.toNat))
    (seed : Std.Array U8 32#usize) (pk sk : Slice U8) (expanded : Slice Coeffs)
    (hpkl : pk.length = 32 + 320 * K.val)
    (hskl : sk.length = 128 + EP.val * (L.val + K.val) + 416 * K.val)
    (hel : expanded.length = K.val * L.val + L.val + K.val + K.val)
    (p : Params) (b : Bounds) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpη : p.η = E.val.toNat)
    (pkS skS : List Byte) (hgen : keyGenInternal p b (bv seed.val) = some (pkS, skS)) :
    mid.mldsa.keygen P seed pk sk expanded ⦃ r =>
      bv r.1.val = pkS ∧ bv r.2.1.val = skS ∧ r.1.length = pk.length ∧ r.2.1.length = sk.length ∧
        Holds p b skS r.2.2 ⦄ := by
  obtain ⟨Ahat, s1, s2, hA, hS, hpkS, hskS⟩ := keyGenInternal_some p b _ pkS skS hgen
  obtain ⟨hAl, hArow⟩ := expandA_lengths p b _ Ahat hA
  obtain ⟨hs1l, hs2l, hs1b, hs2b⟩ := expandS_facts p b (by omega) _ s1 s2 hS
  set Hs := seedH p (bv seed.val) with hHs
  have hL7 : L.val ≤ 7 := by omega
  have hL4 : 4 ≤ L.val := by omega
  have hE4 : E.val ≤ 4 := by omega
  have hηE : (p.η : ℤ) = E.val := by rw [hpη]; omega
  have hEP8 : EP.val ≤ 128 := by
    rw [hEPv]; rcases hEv with h2 | h2 <;> rw [h2] <;> decide
  have hct := compute_t_spec havx P K L hK hL hKv hLv
  have hkls := keygen_loop_spec P (E, EP) hE hEv hEP hEPv
  have hexs := fun rho s hs => expand_s_spec havx h P K L E hK hL hE hKv hL7 hEv rho s hs p b hpk hpl hpη s1 s2
  clear hLv hEv hpη hgen
  unfold mid.mldsa.keygen
  obtain ⟨g, hg⟩ := hmcdt
  simp only [hg, hK, hL, bind_ok, lift]
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step with sponge_absorb_spec h (by decide) sp [] hsp _ as ⟨sp1, hsp1⟩
  step with sponge_absorb_spec h (by decide) sp1 _ hsp1 _ as ⟨sp2, hsp2⟩
  step with shake_new_spec (by decide) sp2 _ hsp2 as ⟨xof, hxof⟩
  simp only [Std.Array.to_slice_mut]
  step with shake_read_spec h (by decide) xof _ 0 hxof as ⟨xof1, s4, hs4l, hs4, _⟩
  have hkl : bv (Std.Array.make 2#usize [UScalar.cast .U8 K, UScalar.cast .U8 L] (by simp)).to_slice.val =
      integerToBytes K.val 1 ++ integerToBytes L.val 1 := by
    simp [bv, Std.Array.to_slice, Std.Array.make, integerToBytes]
  have hl128 : (Std.Array.repeat 128#usize 0#u8).to_slice.length = 128 := by
    simp [Slice.length, Std.Array.to_slice]
  have hseeds : bv ((Std.Array.repeat 128#usize 0#u8).from_slice s4).val = seedH p (bv seed.val) := by
    rw [Std.Array.from_slice_val _ _ (by rw [show s4.val.length = s4.length from rfl, hs4l, hl128]; rfl), hs4,
      hl128, List.drop_zero, Nat.zero_add, seedH, H, vgSha3.shake256_eq_vg, hkl, hpk, hpl, List.nil_append,
      Std.Array.val_to_slice, ← List.append_assoc]
    rfl
  have hsl128 : ((Std.Array.repeat 128#usize 0#u8).from_slice s4).val.length = 128 := by
    rw [Std.Array.from_slice_val _ _ (by rw [show s4.val.length = s4.length from rfl, hs4l, hl128]; rfl)]
    rw [show s4.val.length = s4.length from rfl, hs4l, hl128]
  simp only [mid.mldsa.SEED_LEN]
  step*
  subst s7
  have hr1 : ((Std.Array.repeat 32#usize 0#u8).from_slice s6).val = s6.val :=
    Std.Array.from_slice_val _ _ s6_post1
  simp only [public_slice_ok, bind_ok]
  have hr2 : (((Std.Array.repeat 32#usize 0#u8).from_slice s6).from_slice
      ((Std.Array.repeat 32#usize 0#u8).from_slice s6).to_slice).val = s6.val := by
    rw [Std.Array.from_slice_val _ _ (by rw [Std.Array.val_to_slice, hr1]; exact s6_post1),
      Std.Array.val_to_slice, hr1]
  have hrho : bv s6.val = Hs.take 32 := by
    rw [s6_post, List.slice, List.drop_zero, Nat.sub_zero, Std.Array.val_to_slice, bv, List.map_take]
    exact congrArg (List.take 32) hseeds
  step as ⟨i4, hi4⟩
  step as ⟨s11, hs11, hs11l⟩
  replace hs11l : s11.length = 64 := by rw [hs11l, hi4]
  step as ⟨s12, hs12⟩
  subst s12
  have hrp : bv ((Std.Array.repeat 64#usize 0#u8).from_slice s11).val = (Hs.drop 32).take 64 := by
    rw [Std.Array.from_slice_val _ _ (by rw [show s11.val.length = s11.length from rfl, hs11l]; rfl),
      hs11, List.slice, Std.Array.val_to_slice, hi4, bv, List.map_take, List.map_drop]
    exact congrArg (fun l => (l.drop 32).take (32 + 64 - 32)) hseeds
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv hL7
  have hexl : expanded.val.length = expanded.length := rfl
  step as ⟨s13, back13, hs13, hs13l, hback13⟩
  replace hs13l : s13.length = L.val + K.val := by rw [hs13l, hi7, hi6]; clear * -; omega
  step with hexs _ s13 (by rw [hs13l, Nat.add_comm]) (by rw [hrp]; exact hS) as ⟨s14, hs14l, hs14a, hs14b⟩
  have hs14l' : s14.val.length = L.val + K.val := by
    rw [show s14.val.length = s14.length from rfl, hs14l, hs13l]
  step as ⟨i8, hi8⟩
  have hexp1 : ∀ i < L.val + K.val, (back13 s14).val[i5.val + i]! = s14.val[i]! := by
    intro i hi
    rw [hback13, Slice.setSlice!_val, List.getElem!_setSlice!_middle _ _ _ _ ⟨by clear * -; omega,
      by clear * - hi hs14l'; omega, by clear * - hi hexl hel hi5; omega⟩, Nat.add_sub_cancel_left]
  have hS' : ∀ i < i8.val, ∀ k < 256, (((back13 s14).val[i5.val + i]!).val[k]!).val =
      (if i < L.val then s1[i]! else s2[i - L.val]!)[k]! ∧
      -E.val ≤ (if i < L.val then s1[i]! else s2[i - L.val]!)[k]! ∧
      (if i < L.val then s1[i]! else s2[i - L.val]!)[k]! ≤ E.val := by
    intro i hi k hk
    rw [hexp1 i (by clear * - hi hi8; omega)]
    by_cases hiL : i < L.val
    · rw [ite_eq_left hiL, hs14a i hiL k hk]
      have := hs1b i (by rw [hpl]; exact hiL) k hk
      exact ⟨rfl, by clear * - this hηE; omega, by clear * - this hηE; omega⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = L.val + j := ⟨i - L.val, by clear * - hiL; omega⟩
      rw [ite_eq_right hiL, Nat.add_sub_cancel_left, hs14b j (by clear * - hi hi8; omega) k hk]
      have := hs2b j (by clear * - hi hi8 hpk; omega) k hk
      exact ⟨rfl, by clear * - this hηE; omega, by clear * - this hηE; omega⟩
  have hb13l : (back13 s14).val.length = expanded.length := by
    rw [hback13, Slice.setSlice!_val, List.length_setSlice!]
  step with hkls (back13 s14) i5 i8 _ hS'
    (by rw [show (back13 s14).length = (back13 s14).val.length from rfl, hb13l]; clear * - hi5 hi8 hel; omega) sk
    (by show 128 + EP.val * i8.val ≤ sk.length; rw [hskl, hi8]; clear * -; omega) as ⟨sk1, hsk1l, hsk1⟩
  step as ⟨i9, hi9⟩
  step as ⟨s15, back15, hs15, hs15l, hback15⟩
  replace hs15l : s15.length = L.val := by rw [hs15l, hi9]; clear * -; omega
  have hs15g : ∀ j < L.val, s15.val[j]! = s14.val[j]! := by
    intro j hj
    rw [hs15, slice_get _ _ _ _ (by clear * - hj hi9; omega) (by clear * - hb13l hel hi9 hi5; omega),
      hexp1 j (by clear * - hj; omega)]
  step with ntt_all_spec havx s15 (fun j hj c hc => by
      have hj' : j < L.val := by rw [hs15l] at hj; exact hj
      rw [hs15g j hj', hs14a j hj' c hc]
      have := hs1b j (by rw [hpl]; exact hj') c hc
      rw [abs_le]; clear * - this hηE hE4; omega) as ⟨s16, hs16l, hs16⟩
  have hpkl' : pk.val.length = pk.length := rfl
  step as ⟨s17, back17, hs17, hs17l, hback17⟩
  step as ⟨s19, hs19⟩
  subst s19
  set rho2 : Std.Array U8 32#usize := ((Std.Array.repeat 32#usize 0#u8).from_slice s6).from_slice
    ((Std.Array.repeat 32#usize 0#u8).from_slice s6).to_slice with hrho2d
  have hb15l : (back15 s16).length = expanded.length := by
    rw [hback15, Slice.setSlice!_length, show (back13 s14).length = (back13 s14).val.length from rfl, hb13l]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i5 } (back15 s16) (by show i5.val ≤ (back15 s16).length; rw [hb15l, hel, hi5]; clear * -; omega)
    as ⟨s20, back20, hs20, hs20l, hback20⟩
  step with expand_a_spec havx h P K L hK hL hKv ⟨by clear * - hL4; omega, by clear * - hL7; omega⟩ _ s20 (by rw [hs20l, hi5]) p b hpk hpl Ahat
    (by rw [hr2, hrho]; exact hA) as ⟨s21, hs21l, hs21⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  have hb20l : (back20 s21).length = expanded.length := by
    rw [show (back20 s21).length = (back20 s21).val.length from rfl, hback20, List.length_setSlice!,
      show (back15 s16).val.length = (back15 s16).length from rfl, hb15l]
  step with core.slice.Slice.split_at_mut.spec (back20 s21) i11 (by rw [hb20l, hi11, hi10, hi5, hel]; clear * -; omega)
    as ⟨s22, t0, sback, hs22l, ht0l, hs22, ht0, hsback⟩
  replace ht0l : t0.length = K.val := by rw [ht0l, hb20l, hi11, hi10, hi5, hel]; clear * -; omega
  have hb17l : (back17 rho2.to_slice).length = pk.length := by
    rw [show (back17 rho2.to_slice).length = (back17 rho2.to_slice).val.length from rfl, hback17,
      List.length_setSlice!, hpkl']
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := 32#usize }
    (back17 rho2.to_slice) (by show 32 ≤ (back17 rho2.to_slice).length; rw [hb17l, hpkl]; clear * -; omega)
    as ⟨s23, back23, hs23, hs23l, hback23⟩
  replace hs23l : s23.length = 320 * K.val := by rw [hs23l, hb17l, hpkl]; clear * -; omega
  step with sk_t0_spec P K L EP hK hL hEP hKv hL7 hEP8 as ⟨i12, hi12⟩
  have hsk1l' : sk1.val.length = sk.length := hsk1l
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := i12 } sk1
    (by show i12.val ≤ sk1.length; rw [hi12, hsk1l, hskl]; clear * -; omega)
    as ⟨s24, back24, hs24, hs24l, hback24⟩
  replace hs24l : s24.length = 416 * K.val := by rw [hs24l, hsk1l, hskl, hi12]; clear * -; omega
  have hb20 : ∀ j, s21.length ≤ j → (back20 s21).val[j]! = (back15 s16).val[j]! := by
    intro j hj
    rw [hback20, List.getElem!_setSlice!_suffix _ _ _ _ (by simp only [Nat.zero_add]; exact hj)]
  have hb15 : ∀ j < L.val, (back15 s16).val[i5.val + j]! = s16.val[j]! := by
    intro j hj
    have : s16.val.length = L.val := by
      rw [show s16.val.length = s16.length from rfl, hs16l, hs15l]
    rw [hback15, Slice.setSlice!_val, List.getElem!_setSlice!_middle _ _ _ _ ⟨by clear * -; omega,
      by clear * - this hj; omega, by clear * - hb13l hel hi5 hj; omega⟩, Nat.add_sub_cancel_left]
  have hb15' : ∀ j < K.val, (back15 s16).val[i5.val + L.val + j]! = s14.val[L.val + j]! := by
    intro j hj
    have : s16.val.length = L.val := by
      rw [show s16.val.length = s16.length from rfl, hs16l, hs15l]
    rw [hback15, Slice.setSlice!_val, List.getElem!_setSlice!_suffix _ _ _ _ (by clear * - this; omega),
      Nat.add_assoc, hexp1 _ (by clear * - hj; omega)]
  set s1Hat : List Poly := s1.map fun s => ntt (toRq s) with hs1Hat
  have hs21l' : s21.length = K.val * L.val := by rw [hs21l, hs20l, hi5]
  have hs22l' : s22.length = K.val * L.val + L.val + K.val := by rw [hs22l, hi11, hi10, hi5]
  have hArowK : ∀ i < K.val, (Ahat[i]!).length = L.val := fun i hi => by rw [hArow i (by rw [hpk]; exact hi), hpl]
  have hs1Hatl : s1Hat.length = L.val := by rw [hs1Hat, List.length_map, hs1l, hpl]
  have hs22g : ∀ j < K.val * L.val + L.val + K.val, s22.val[j]! = (back20 s21).val[j]! := fun j hj => by
    rw [hs22, take_get _ _ _ (by rw [hi11, hi10, hi5]; clear * - hj; omega)]
  have hAx : ∀ i < K.val, ∀ j < L.val, ∀ c < 256,
      (nttPoly (s22.val[i * L.val + j]!))[c]! = ((Ahat[i]!)[j]!)[c]! ∧
        |((s22.val[i * L.val + j]!).val[c]!).val| ≤ 8380416 := by
    intro i hi j hj c hc
    have hidx : i * L.val + j < K.val * L.val := by
      have := Nat.mul_le_mul_right L.val (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this
      clear * - this hj
      omega
    have hs21v : s21.val.length = K.val * L.val := hs21l'
    have hb15v : (back15 s16).val.length = expanded.length := hb15l
    have hval : ∀ c < 256, ((s22.val[i * L.val + j]!).val[layout c]!).val = ((((Ahat[i]!)[j]!)[c]!).val : ℤ) :=
      fun c hc => by
        rw [hs22g _ (by clear * - hidx; omega), hback20,
          List.getElem!_setSlice!_middle _ _ _ _ ⟨Nat.zero_le _, by rw [Nat.sub_zero, hs21v]; exact hidx, by
            rw [hb15v, hel]; clear * - hidx; omega⟩, Nat.sub_zero, hs21 i hi j hj c hc]
    refine ⟨by rw [nttPoly_get _ _ hc, hval c hc, ofInt_eq_cast, zq_cast], ?_⟩
    obtain ⟨c, hc', rfl⟩ := layout_surj c hc
    rw [hval c hc']
    have hlt := (((Ahat[i]!)[j]!)[c]!).isLt
    have hq : q = 8380417 := rfl
    rw [abs_of_nonneg (by positivity)]
    clear * - hlt hq
    omega
  have hS1x : ∀ j < L.val, ∀ c < 256, (nttPoly (s22.val[K.val * L.val + j]!))[c]! = (s1Hat[j]!)[c]! ∧
      |((s22.val[K.val * L.val + j]!).val[c]!).val| ≤ 75423752 := by
    intro j hj c hc
    rw [hs22g _ (by clear * - hj; omega), hb20 _ (by rw [hs21l']; clear * -; omega), ← hi5, hb15 j hj]
    have hj' : j < s15.length := by rw [hs15l]; exact hj
    obtain ⟨hn, hnb⟩ := hs16 j hj'
    rw [hn, toPoly_toRq _ (s1[j]!) (fun k hk => by rw [hs15g j hj, hs14a j hj k hk]), hs1Hat,
      list_map_get _ _ _ (by rw [hs1l, hpl]; exact hj)]
    exact ⟨rfl, hnb c hc⟩
  have hS2x : ∀ i < K.val, ∀ c < 256, ((s22.val[K.val * L.val + L.val + i]!).val[c]!).val = (s2[i]!)[c]! ∧
      |(s2[i]!)[c]!| ≤ 15 := by
    intro i hi c hc
    rw [hs22g _ (by clear * - hi; omega), hb20 _ (by rw [hs21l']; clear * -; omega), ← hi5, hb15' i hi,
      hs14b i hi c hc]
    have := hs2b i (by rw [hpk]; exact hi) c hc
    refine ⟨rfl, ?_⟩
    rw [abs_le]
    clear * - this hηE hE4
    omega
  step with hct s22 hs22l' Ahat s1Hat s2 hArowK hs1Hatl hAx hS1x hS2x s23 hs23l t0 ht0l s24 hs24l
    as ⟨s25, t01, s26, hct1, hct2, hct3, hct4⟩
  have hb24l : (back24 s26).length = sk.length := by
    rw [show (back24 s26).length = (back24 s26).val.length from rfl, hback24, List.length_setSlice!, hsk1l']
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 32#usize } (back24 s26)
    (by show 32 ≤ (back24 s26).length; rw [hb24l, hskl]; clear * -; omega) as ⟨s27, back27, hs27, hs27l, hback27⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s27 rho2.to_slice (by rw [hs27l]; simp)
    as ⟨s29, hs29⟩
  subst s29
  step as ⟨i13, hi13⟩
  have hb27l : (back27 rho2.to_slice).length = sk.length := by
    rw [show (back27 rho2.to_slice).length = (back27 rho2.to_slice).val.length from rfl, hback27,
      List.length_setSlice!, show (back24 s26).val.length = (back24 s26).length from rfl, hb24l]
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := 32#usize, «end» := i13 }
    (back27 rho2.to_slice) (by show 32 ≤ i13.val; clear * - hi13; omega)
    (by show i13.val ≤ (back27 rho2.to_slice).length; rw [hb27l, hskl]; clear * - hi13; omega)
    as ⟨s30, back30, hs30, hs30l, hback30⟩
  replace hs30l : s30.length = 32 := by rw [hs30l]; clear * - hi13; omega
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := i4 }
    ((Std.Array.repeat 128#usize 0#u8).from_slice s4).to_slice (by show i4.val ≤ _; rw [Std.Array.length_to_slice]; simp; clear * - hi4; omega)
    as ⟨s31, hs31, hs31l⟩
  replace hs31l : s31.length = 32 := by rw [hs31l, Std.Array.length_to_slice]; simp; clear * - hi4; omega
  step with core.slice.Slice.copy_from_slice.step_spec _ s30 s31
    (by rw [hs30l, hs31l]) as ⟨s32, hs32⟩
  subst s32
  step with sponge_absorb_spec h (by decide) sp [] hsp _ as ⟨sp3, hsp3⟩
  step with shake_new_spec (by decide) sp3 _ hsp3 as ⟨xof2, hxof2⟩
  step with sk_s_spec as ⟨i14, hi14⟩
  have hb30l : (back30 s31).length = sk.length := by
    rw [hback30, Slice.setSlice!_length, hb27l]
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := i13, «end» := i14 }
    (back30 s31) (by show i13.val ≤ i14.val; clear * - hi13 hi14; omega)
    (by show i14.val ≤ (back30 s31).length; rw [hb30l, hskl]; clear * - hi14; omega)
    as ⟨s34, back34, hs34, hs34l, hback34⟩
  replace hs34l : s34.length = 64 := by rw [hs34l]; clear * - hi13 hi14; omega
  step with shake_read_spec h (by decide) xof2 _ 0 hxof2 s34 as ⟨xof3, s35, hs35l, hs35, _⟩
  step as ⟨i15, hi15⟩
  have hsb := hsback s22 t01 hs22l (by rw [hct3, hb20l, hi11, hi10, hi5, hel]; clear * -; omega)
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := i15 }
    (sback (s22, t01)) (by show i15.val ≤ (sback (s22, t01)).length; rw [hsb.2, hb20l, hi15, hi5, hel]; clear * -; omega)
    as ⟨s36, back36, hs36, hs36l, hback36⟩
  replace hs36l : s36.length = K.val + K.val := by rw [hs36l, hsb.2, hb20l, hi15, hi5, hel]; clear * -; omega
  have hHsl : Hs.length = 128 := by rw [hHs, ← hseeds, bv, List.length_map, hsl128]
  have hskl' : sk.val.length = sk.length := rfl
  have hrho2l : rho2.val.length = 32 := by rw [hr2]; exact s6_post1
  have hrho2v : bv rho2.val = Hs.take 32 := by rw [hr2, hrho]
  have hpkl0 : (bv (pk.val.take 32)).length = 32 := by
    rw [bv, List.length_map, List.length_take, hpkl']; clear * - hpkl; omega
  have hpk1 : bv (back17 rho2.to_slice).val = Hs.take 32 ++ bv (pk.val.drop 32) := by
    rw [hback17, Std.Array.val_to_slice]
    have := bv_setSlice pk.val rho2.val [] (bv (pk.val.take 32)) (bv (pk.val.drop 32)) 0 rfl
      (by rw [List.nil_append]; simp only [bv]; rw [← List.map_append, List.take_append_drop]) (by rw [hrho2l, hpkl0])
    rw [this, List.nil_append, hrho2v]
  have hs25l : s25.val.length = 320 * K.val := by
    have := congrArg List.length hct1
    rw [bv, List.length_map, t1Bytes_length] at this
    exact this
  have hpkv : bv (back23 s25).val = pkS := by
    rw [hback23]
    have := bv_setSlice _ s25.val (Hs.take 32) (bv (pk.val.drop 32)) [] 32 (by rw [List.length_take, hHsl]; rfl)
      (by rw [hpk1, List.append_nil]) (by rw [hs25l, bv, List.length_map, List.length_drop, hpkl']; clear * - hpkl; omega)
    rw [this, List.append_nil, hct1, hpkS, pkEncode, t1_bytes_eq _ _ _ K.val (by rw [hAl, hpk]) (by rw [hs2l, hpk])]
  have hs26l : s26.val.length = 416 * K.val := by
    have := congrArg List.length hct2
    rw [bv, List.length_map, t0Bytes_length] at this
    exact this
  set Pk := (List.range i8.val).flatMap (fun i => bitPack (if i < L.val then s1[i]! else s2[i - L.val]!)
    E.val.toNat E.val.toNat) with hPk
  have hPkl : Pk.length = EP.val * (L.val + K.val) := by
    rw [hPk, length_flatMap_range _ EP.val i8.val (fun j _ => by rw [bitPack_length, hEPv]), hi8]
  have hsk1' : bv sk1.val = bv (sk.val.take 128) ++ Pk ++ bv (sk.val.drop (128 + EP.val * (L.val + K.val))) := by
    rw [hsk1, hi8]
  have hT0 : (bv (sk.val.take 128)).length = 128 := by
    rw [bv, List.length_map, List.length_take, hskl']; clear * - hskl; omega
  have hR : (bv (sk.val.drop (128 + EP.val * (L.val + K.val)))).length = 416 * K.val := by
    rw [bv, List.length_map, List.length_drop, hskl']; clear * - hskl; omega
  set t0B := t0Bytes (fun i => tRow Ahat[i]! (List.map (fun s => ntt (toRq s)) s1) s2[i]!) K.val with ht0B
  have hsk2 : bv (back24 s26).val = bv (sk.val.take 128) ++ Pk ++ t0B := by
    rw [hback24]
    have := bv_setSlice sk1.val s26.val (bv (sk.val.take 128) ++ Pk) (bv (sk.val.drop (128 + EP.val * (L.val + K.val))))
      [] i12.val (by rw [List.length_append, hT0, hPkl, hi12]) (by rw [hsk1', List.append_nil])
      (by rw [hs26l, hR])
    rw [this, List.append_nil, hct2]
  set T0a := bv (sk.val.take 32) with hT0a
  set T0b := bv ((sk.val.drop 32).take 32) with hT0b
  set T0c := bv ((sk.val.drop 64).take 64) with hT0c
  have hT0al : T0a.length = 32 := by
    rw [hT0a, bv, List.length_map, List.length_take, hskl']; clear * - hskl; omega
  have hT0bl : T0b.length = 32 := by
    rw [hT0b, bv, List.length_map, List.length_take, List.length_drop, hskl']; clear * - hskl; omega
  have hT0cl : T0c.length = 64 := by
    rw [hT0c, bv, List.length_map, List.length_take, List.length_drop, hskl']; clear * - hskl; omega
  have hsk2' : bv (back24 s26).val = T0a ++ T0b ++ T0c ++ Pk ++ t0B := by
    rw [hsk2, take128, bv, List.map_append, List.map_append]
    rfl
  have hsk3 : bv (back27 rho2.to_slice).val = Hs.take 32 ++ (T0b ++ T0c ++ Pk ++ t0B) := by
    rw [hback27, Std.Array.val_to_slice]
    have := bv_setSlice _ rho2.val [] T0a (T0b ++ T0c ++ Pk ++ t0B) 0 rfl
      (by rw [hsk2', List.nil_append]; simp only [List.append_assoc]) (by rw [hrho2l, hT0al])
    rw [this, List.nil_append, hrho2v, List.append_assoc]
  have hsk4 : bv (back30 s31).val = Hs.take 32 ++ bv s31.val ++ (T0c ++ Pk ++ t0B) := by
    rw [hback30, Slice.setSlice!_val]
    exact bv_setSlice _ s31.val (Hs.take 32) T0b (T0c ++ Pk ++ t0B) 32 (by rw [List.length_take, hHsl]; rfl)
      (by rw [hsk3]; simp only [List.append_assoc]) (by rw [show s31.val.length = s31.length from rfl, hs31l, hT0bl])
  have hs35v : bv s35.val = H pkS 64 := by
    rw [hs35, List.drop_zero, Nat.zero_add, hs34l, List.nil_append, hpkv, H, vgSha3.shake256_eq_vg]
    rfl
  have hsk5 : bv (back34 s35).val = Hs.take 32 ++ bv s31.val ++ H pkS 64 ++ (Pk ++ t0B) := by
    rw [hback34, Slice.setSlice!_val]
    have := bv_setSlice _ s35.val (Hs.take 32 ++ bv s31.val) T0c (Pk ++ t0B) i13.val
      (by rw [List.length_append, List.length_take, hHsl, bv, List.length_map,
        show s31.val.length = s31.length from rfl, hs31l, hi13]; rfl)
      (by rw [hsk4]; simp only [List.append_assoc]) (by rw [show s35.val.length = s35.length from rfl, hs35l, hs34l, hT0cl])
    rw [this, hs35v]
  have hi4' : i4.val = 96 := by rw [hi4]
  have hs31v : bv s31.val = (Hs.drop 96).take 32 := by
    have hl : (Hs.drop 96).length = 32 := by rw [List.length_drop, hHsl]
    rw [hs31, Std.Array.val_to_slice, hi4', bv, List.map_drop, ← bv, hseeds,
      List.take_of_length_le (le_of_eq hl)]
  have hskv : bv (back34 s35).val = skS := by
    rw [hsk5, hs31v, hskS, skEncode, hPk, hi8, packs_eq s1 s2 L.val K.val _ (by rw [hs1l, hpl]) (by rw [hs2l, hpk]),
      ht0B, ← t0_bytes_eq _ _ _ K.val (by rw [hAl, hpk]) (by rw [hs2l, hpk]),
      show p.η = E.val.toNat by clear * - hηE; omega]
    simp only [List.append_assoc]
  have hs36g : ∀ k < s36.length, ∀ c < 256, |((s36.val[k]!).val[c]!).val| ≤ 8380416 := by
    intro k hk c hc
    rw [hs36l] at hk
    have hs22v : s22.val.length = K.val * L.val + L.val + K.val := hs22l'
    rw [hs36, drop_get, hsb.1]
    by_cases hkK : k < K.val
    · rw [append_get_left _ _ _ (by rw [hs22v, hi15, hi5]; clear * - hkK; omega),
        show i15.val + k = K.val * L.val + L.val + k by rw [hi15, hi5]]
      obtain ⟨h1, h2⟩ := hS2x k hkK c hc
      rw [h1]
      clear * - h2
      rw [abs_le] at h2 ⊢
      omega
    · rw [append_get_right _ _ _ (by rw [hs22v, hi15, hi5]; clear * - hkK; omega),
        show i15.val + k - s22.val.length = k - K.val by rw [hs22v, hi15, hi5]; clear * - hkK; omega,
        hct4 (k - K.val) (by clear * - hk hkK; omega) c hc]
      have := power2Round_bounds ((tRow Ahat[k - K.val]! (List.map (fun s => ntt (toRq s)) s1) s2[k - K.val]!)[c]!)
      clear * - this
      rw [abs_le]
      omega
  step with ntt_all_spec havx s36 hs36g as ⟨s37, hs37l, hs37⟩
  -- The expanded key `sign_internal` reads: `skDecode` gives back what `keygen` packed.
  set t0v : List IPoly := (tVec Ahat s1 s2).map fun ti => ti.map fun c => (power2Round c).2 with ht0v
  have hHl : (H pkS 64).length = 64 := by rw [H, vgSha3.shake256_eq_vg, MlDsaExpandS.length_shake256]
  have hdec : skDecode p skS = (Hs.take 32, (Hs.drop 96).take 32, H pkS 64, s1, s2, t0v) := by
    rw [hskS]
    refine skDecode_skEncode p _ _ _ s1 s2 t0v (by rw [List.length_take, hHsl]; rfl)
      (by rw [List.length_take, List.length_drop, hHsl]; rfl) hHl hs1l hs2l
      (by rw [ht0v, List.length_map, tVec_length Ahat s1 s2 p.k hAl hs2l]) ?_ ?_ ?_
    · intro s hs i hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      have := hs1b j (by rw [← hs1l]; exact hj) i hi
      rwa [getElem!_pos s1 j hj] at this
    · intro s hs i hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      have := hs2b j (by rw [← hs2l]; exact hj) i hi
      rwa [getElem!_pos s2 j hj] at this
    · intro t ht i hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
      rw [List.getElem_map, getElem!_pos _ i hi, Vector.getElem_map]
      have := power2Round_bounds ((tVec Ahat s1 s2)[j]'(by simpa [ht0v] using hj))[i]
      have hd : (2 : ℤ) ^ (d - 1) = 4096 := by decide
      rw [hd]
      clear * - this
      omega
  have hs22v : s22.val.length = K.val * L.val + L.val + K.val := hs22l'
  have hsbl : (sback (s22, t01)).val.length = expanded.length := by
    rw [show (sback (s22, t01)).val.length = (sback (s22, t01)).length from rfl, hsb.2, hb20l]
  have hs37v : s37.val.length = K.val + K.val := by
    rw [show s37.val.length = s37.length from rfl, hs37l, hs36l]
  have hi15v : i15.val = K.val * L.val + L.val := by rw [hi15, hi5]
  have hfa : ∀ x < K.val * L.val + L.val, (back36 s37).val[x]! = s22.val[x]! := fun x hx => by
    rw [hback36, List.getElem!_setSlice!_prefix _ _ _ _ (by rw [hi15v]; exact hx), hsb.1,
      append_get_left _ _ _ (by rw [hs22v]; clear * - hx; omega)]
  have hfb : ∀ y < K.val + K.val, (back36 s37).val[K.val * L.val + L.val + y]! = s37.val[y]! := fun y hy => by
    rw [hback36, ← hi15v, List.getElem!_setSlice!_middle _ _ _ _ ⟨by clear * -; omega,
      by rw [hs37v]; clear * - hy; omega, by rw [hsbl, hel, hi15v]; clear * - hy; omega⟩, Nat.add_sub_cancel_left]
  have hs36g' : ∀ y < K.val + K.val, s36.val[y]! = (s22.val ++ t01.val)[K.val * L.val + L.val + y]! :=
    fun y hy => by rw [hs36, drop_get, hsb.1, hi15v]
  refine ⟨hpkv, hskv, ?_, ?_, ?_⟩
  · rw [show (back23 s25).length = (back23 s25).val.length from rfl, hback23, List.length_setSlice!,
      show (back17 rho2.to_slice).val.length = (back17 rho2.to_slice).length from rfl, hb17l]
  · rw [hback34, Slice.setSlice!_length, hb30l]
  · intro ρ' Kb' tr' s1' s2' t0' hd Ahat' hA'
    rw [hdec] at hd
    simp only [Prod.mk.injEq] at hd
    obtain ⟨rfl, -, -, rfl, rfl, rfl⟩ := hd
    obtain rfl : Ahat = Ahat' := Option.some.inj (hA.symm.trans hA')
    rw [hpk, hpl]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show (back36 s37).length = (back36 s37).val.length from rfl, hback36, List.length_setSlice!, hsbl, hel]
    · intro i hi m hm c hc
      have hidx : i * L.val + m < K.val * L.val := by
        have := Nat.mul_le_mul_right L.val (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this
        clear * - this hm
        omega
      have hs21v : s21.val.length = K.val * L.val := hs21l'
      have hb15v : (back15 s16).val.length = expanded.length := hb15l
      rw [hfa _ (by clear * - hidx; omega), hs22g _ (by clear * - hidx; omega), hback20,
        List.getElem!_setSlice!_middle _ _ _ _ ⟨Nat.zero_le _, by rw [Nat.sub_zero, hs21v]; exact hidx, by
          rw [hb15v, hel]; clear * - hidx; omega⟩, Nat.sub_zero, hs21 i hi m hm c hc]
    · intro j hj
      have hj' : j < s15.length := by rw [hs15l]; exact hj
      obtain ⟨hn, hnb⟩ := hs16 j hj'
      rw [hfa _ (by clear * - hj; omega), hs22g _ (by clear * - hj; omega),
        hb20 _ (by rw [hs21l']; clear * -; omega), ← hi5, hb15 j hj]
      rw [hn, toPoly_toRq _ (s1[j]!) (fun k hk => by rw [hs15g j hj, hs14a j hj k hk])]
      exact ⟨rfl, hnb⟩
    · intro i hi
      have hi' : i < s36.length := by rw [hs36l]; clear * - hi; omega
      obtain ⟨hn, hnb⟩ := hs37 i hi'
      have hc : toPoly (s36.val[i]!) = toRq (s2[i]!) := toPoly_toRq _ _ fun c hc => by
        rw [hs36g' i (by clear * - hi; omega), append_get_left _ _ _ (by rw [hs22v]; clear * - hi; omega)]
        exact (hS2x i hi c hc).1
      rw [hfb i (by clear * - hi; omega), hn, hc]
      exact ⟨rfl, hnb⟩
    · intro i hi c hc
      have := hs2b i (by rw [hpk]; exact hi) c hc
      rw [abs_le]
      exact this
    · intro i hi
      have hi' : K.val + i < s36.length := by rw [hs36l]; clear * - hi; omega
      obtain ⟨hn, hnb⟩ := hs37 (K.val + i) hi'
      have htl : (tVec Ahat s1 s2).length = K.val := tVec_length Ahat s1 s2 K.val (by rw [hAl, hpk])
        (by rw [hs2l, hpk])
      have hsub : K.val * L.val + L.val + (K.val + i) - s22.val.length = i := by
        rw [hs22v]; clear * -; omega
      have hc : toPoly (s36.val[K.val + i]!) = toRq (t0v[i]!) := toPoly_toRq _ _ fun c hc => by
        have hvm : ∀ v : Poly, (v.map fun c => (power2Round c).2)[c]! = (power2Round v[c]!).2 := fun v => by
          rw [getElem!_pos _ c hc, Vector.getElem_map, getElem!_pos v c hc]
        rw [hs36g' (K.val + i) (by clear * - hi; omega), append_get_right _ _ _ (by rw [hs22v]; clear * -; omega),
          hsub, hct4 i hi c hc, ht0v, list_map_get _ _ _ (by rw [htl]; exact hi),
          tVec_get Ahat s1 s2 i (by rw [hAl, hpk]; exact hi) (by rw [hs2l, hpk]; exact hi), hvm]
      rw [show K.val * L.val + L.val + K.val + i = K.val * L.val + L.val + (K.val + i) by clear * -; omega,
        hfb (K.val + i) (by clear * - hi; omega), hn, hc]
      exact ⟨rfl, hnb⟩

/-- `ML-DSA.KeyGen_internal` finishes within bounds under which its `ExpandA`
and `ExpandS` do. -/
theorem keyGenInternal_of (p : Params) (b : Bounds) (ξ : List Byte) (Ahat : List (List Poly))
    (s1 s2 : List IPoly) (hA : expandA p b ((seedH p ξ).take 32) = some Ahat)
    (hS : expandS p b (((seedH p ξ).drop 32).take 64) = some (s1, s2)) :
    ∃ pkS skS, keyGenInternal p b ξ = some (pkS, skS) := by
  unfold keyGenInternal
  simp only [seedH] at hA hS
  simp only [Option.bind_eq_bind, hA, Option.bind_some, hS, Option.pure_def]
  exact ⟨_, _, rfl⟩

set_option maxHeartbeats 1000000 in
/-- If `keygen` returns, `ExpandA` and `ExpandS` finish within some bounds:
when no bounds let `ML-DSA.KeyGen_internal(ξ)` finish, it does not return. -/
theorem keygen_diverges (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K L EP : Usize) (E : I32)
    (hK : P.K = ok K) (hL : P.L = ok L) (hE : P.ETA = ok E) (hEP : P.ETA_PACKED = ok EP)
    (hKv : K.val ≤ 8) (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hEv : E.val = 2 ∨ E.val = 4)
    (hEPv : EP.val = 32 * bitlen (2 * E.val.toNat))
    (seed : Std.Array U8 32#usize) (pk sk : Slice U8) (expanded : Slice Coeffs)
    (hpkl : pk.length = 32 + 320 * K.val)
    (hskl : sk.length = 128 + EP.val * (L.val + K.val) + 416 * K.val)
    (hel : expanded.length = K.val * L.val + L.val + K.val + K.val)
    (p : Params) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpη : p.η = E.val.toNat)
    (hno : ∀ b pkS skS, keyGenInternal p b (bv seed.val) ≠ some (pkS, skS)) :
    mid.mldsa.keygen P seed pk sk expanded ⦃ _ => False ⦄div := by
  set Hs := seedH p (bv seed.val) with hHs
  have hL7 : L.val ≤ 7 := by omega
  have hL4 : 4 ≤ L.val := by omega
  have hE4 : E.val ≤ 4 := by omega
  have hηE : (p.η : ℤ) = E.val := by rw [hpη]; omega
  have hEP8 : EP.val ≤ 128 := by
    rw [hEPv]; rcases hEv with h2 | h2 <;> rw [h2] <;> decide
  have hkls := keygen_loop_spec P (E, EP) hE hEv hEP hEPv
  clear hLv
  unfold mid.mldsa.keygen
  obtain ⟨g, hg⟩ := hmcdt
  simp only [hg, hK, hL, bind_ok, lift]
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step with sponge_absorb_spec h (by decide) sp [] hsp _ as ⟨sp1, hsp1⟩
  step with sponge_absorb_spec h (by decide) sp1 _ hsp1 _ as ⟨sp2, hsp2⟩
  step with shake_new_spec (by decide) sp2 _ hsp2 as ⟨xof, hxof⟩
  simp only [Std.Array.to_slice_mut]
  step with shake_read_spec h (by decide) xof _ 0 hxof as ⟨xof1, s4, hs4l, hs4, _⟩
  have hkl : bv (Std.Array.make 2#usize [UScalar.cast .U8 K, UScalar.cast .U8 L] (by simp)).to_slice.val =
      integerToBytes K.val 1 ++ integerToBytes L.val 1 := by
    simp [bv, Std.Array.to_slice, Std.Array.make, integerToBytes]
  have hl128 : (Std.Array.repeat 128#usize 0#u8).to_slice.length = 128 := by
    simp [Slice.length, Std.Array.to_slice]
  have hseeds : bv ((Std.Array.repeat 128#usize 0#u8).from_slice s4).val = seedH p (bv seed.val) := by
    rw [Std.Array.from_slice_val _ _ (by rw [show s4.val.length = s4.length from rfl, hs4l, hl128]; rfl), hs4,
      hl128, List.drop_zero, Nat.zero_add, seedH, H, vgSha3.shake256_eq_vg, hkl, hpk, hpl, List.nil_append,
      Std.Array.val_to_slice, ← List.append_assoc]
    rfl
  have hsl128 : ((Std.Array.repeat 128#usize 0#u8).from_slice s4).val.length = 128 := by
    rw [Std.Array.from_slice_val _ _ (by rw [show s4.val.length = s4.length from rfl, hs4l, hl128]; rfl)]
    rw [show s4.val.length = s4.length from rfl, hs4l, hl128]
  simp only [mid.mldsa.SEED_LEN]
  step*
  subst s7
  have hr1 : ((Std.Array.repeat 32#usize 0#u8).from_slice s6).val = s6.val :=
    Std.Array.from_slice_val _ _ s6_post1
  simp only [public_slice_ok, bind_ok]
  have hr2 : (((Std.Array.repeat 32#usize 0#u8).from_slice s6).from_slice
      ((Std.Array.repeat 32#usize 0#u8).from_slice s6).to_slice).val = s6.val := by
    rw [Std.Array.from_slice_val _ _ (by rw [Std.Array.val_to_slice, hr1]; exact s6_post1),
      Std.Array.val_to_slice, hr1]
  have hrho : bv s6.val = Hs.take 32 := by
    rw [s6_post, List.slice, List.drop_zero, Nat.sub_zero, Std.Array.val_to_slice, bv, List.map_take]
    exact congrArg (List.take 32) hseeds
  step as ⟨i4, hi4⟩
  step as ⟨s11, hs11, hs11l⟩
  replace hs11l : s11.length = 64 := by rw [hs11l, hi4]
  step as ⟨s12, hs12⟩
  subst s12
  have hrp : bv ((Std.Array.repeat 64#usize 0#u8).from_slice s11).val = (Hs.drop 32).take 64 := by
    rw [Std.Array.from_slice_val _ _ (by rw [show s11.val.length = s11.length from rfl, hs11l]; rfl),
      hs11, List.slice, Std.Array.val_to_slice, hi4, bv, List.map_take, List.map_drop]
    exact congrArg (fun l => (l.drop 32).take (32 + 64 - 32)) hseeds
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv hL7
  have hexl : expanded.val.length = expanded.length := rfl
  step as ⟨s13, back13, hs13, hs13l, hback13⟩
  replace hs13l : s13.length = L.val + K.val := by rw [hs13l, hi7, hi6]; clear * -; omega
  by_cases hSx : ∃ bS s1 s2, expandS p bS ((Hs.drop 32).take 64) = some (s1, s2)
  swap
  · step with expand_s_dspec havx h P K L E hK hL hE hKv hL7 hEv _ s13 (by rw [hs13l, Nat.add_comm])
      as ⟨s14, hs14l, BS, hBS⟩
    obtain ⟨s1, s2, hS⟩ := expandS_of_full p { sign := 0, rejBounded := BS, rejNTT := 0, ball := 0 }
      ((Hs.drop 32).take 64) fun idx hidx => by
        have := hBS idx (by rw [hpk, hpl] at hidx; clear * - hidx; omega)
        rwa [hrp, ← hpη] at this
    exact absurd ⟨_, s1, s2, hS⟩ hSx
  obtain ⟨bS, s1, s2, hS⟩ := hSx
  obtain ⟨hs1l, hs2l, hs1b, hs2b⟩ := expandS_facts p bS (by omega) _ s1 s2 hS
  step with expand_s_spec havx h P K L E hK hL hE hKv hL7 hEv _ s13 (by rw [hs13l, Nat.add_comm]) p bS hpk hpl
    hpη s1 s2 (by rw [hrp]; exact hS) as ⟨s14, hs14l, hs14a, hs14b⟩
  have hs14l' : s14.val.length = L.val + K.val := by
    rw [show s14.val.length = s14.length from rfl, hs14l, hs13l]
  step as ⟨i8, hi8⟩
  have hexp1 : ∀ i < L.val + K.val, (back13 s14).val[i5.val + i]! = s14.val[i]! := by
    intro i hi
    rw [hback13, Slice.setSlice!_val, List.getElem!_setSlice!_middle _ _ _ _ ⟨by clear * -; omega,
      by clear * - hi hs14l'; omega, by clear * - hi hexl hel hi5; omega⟩, Nat.add_sub_cancel_left]
  have hS' : ∀ i < i8.val, ∀ k < 256, (((back13 s14).val[i5.val + i]!).val[k]!).val =
      (if i < L.val then s1[i]! else s2[i - L.val]!)[k]! ∧
      -E.val ≤ (if i < L.val then s1[i]! else s2[i - L.val]!)[k]! ∧
      (if i < L.val then s1[i]! else s2[i - L.val]!)[k]! ≤ E.val := by
    intro i hi k hk
    rw [hexp1 i (by clear * - hi hi8; omega)]
    by_cases hiL : i < L.val
    · rw [ite_eq_left hiL, hs14a i hiL k hk]
      have := hs1b i (by rw [hpl]; exact hiL) k hk
      exact ⟨rfl, by clear * - this hηE; omega, by clear * - this hηE; omega⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = L.val + j := ⟨i - L.val, by clear * - hiL; omega⟩
      rw [ite_eq_right hiL, Nat.add_sub_cancel_left, hs14b j (by clear * - hi hi8; omega) k hk]
      have := hs2b j (by clear * - hi hi8 hpk; omega) k hk
      exact ⟨rfl, by clear * - this hηE; omega, by clear * - this hηE; omega⟩
  have hb13l : (back13 s14).val.length = expanded.length := by
    rw [hback13, Slice.setSlice!_val, List.length_setSlice!]
  step with hkls (back13 s14) i5 i8 _ hS'
    (by rw [show (back13 s14).length = (back13 s14).val.length from rfl, hb13l]; clear * - hi5 hi8 hel; omega) sk
    (by show 128 + EP.val * i8.val ≤ sk.length; rw [hskl, hi8]; clear * -; omega) as ⟨sk1, hsk1l, hsk1⟩
  step as ⟨i9, hi9⟩
  step as ⟨s15, back15, hs15, hs15l, hback15⟩
  replace hs15l : s15.length = L.val := by rw [hs15l, hi9]; clear * -; omega
  have hs15g : ∀ j < L.val, s15.val[j]! = s14.val[j]! := by
    intro j hj
    rw [hs15, slice_get _ _ _ _ (by clear * - hj hi9; omega) (by clear * - hb13l hel hi9 hi5; omega),
      hexp1 j (by clear * - hj; omega)]
  step with ntt_all_spec havx s15 (fun j hj c hc => by
      have hj' : j < L.val := by rw [hs15l] at hj; exact hj
      rw [hs15g j hj', hs14a j hj' c hc]
      have := hs1b j (by rw [hpl]; exact hj') c hc
      rw [abs_le]; clear * - this hηE hE4; omega) as ⟨s16, hs16l, hs16⟩
  have hpkl' : pk.val.length = pk.length := rfl
  step as ⟨s17, back17, hs17, hs17l, hback17⟩
  step as ⟨s19, hs19⟩
  subst s19
  set rho2 : Std.Array U8 32#usize := ((Std.Array.repeat 32#usize 0#u8).from_slice s6).from_slice
    ((Std.Array.repeat 32#usize 0#u8).from_slice s6).to_slice with hrho2d
  have hb15l : (back15 s16).length = expanded.length := by
    rw [hback15, Slice.setSlice!_length, show (back13 s14).length = (back13 s14).val.length from rfl, hb13l]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i5 } (back15 s16) (by show i5.val ≤ (back15 s16).length; rw [hb15l, hel, hi5]; clear * -; omega)
    as ⟨s20, back20, hs20, hs20l, hback20⟩
  step with expand_a_dspec havx h P K L hK hL hKv ⟨by clear * - hL4; omega, by clear * - hL7; omega⟩ _ s20
    (by rw [hs20l, hi5]) as ⟨s21, hs21l, BA, hBA⟩
  obtain ⟨Ahat, hA⟩ := expandA_of_full p { bS with rejNTT := BA } (Hs.take 32) (by rw [hpl]; clear * - hL4; omega)
    fun idx hidx => by
      have := hBA idx (by rw [hpk, hpl] at hidx; exact hidx)
      rwa [hr2, hrho, ← hpl] at this
  obtain ⟨pkS, skS, hgen⟩ := keyGenInternal_of p { bS with rejNTT := BA } (bv seed.val) Ahat s1 s2 hA hS
  exact absurd hgen (hno _ pkS skS)

/-- `ETA_PACKED`'s default: `32 · bitlen(2η)` bytes, 96 for `η = 2` and 128
for `η = 4`. -/
theorem eta_packed_default {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (E : I32)
    (h : P.ETA = ok E) (hv : E.val = 2 ∨ E.val = 4) :
    mid.mldsa.Params.ETA_PACKED.default P ⦃ r => r.val = 32 * bitlen (2 * E.val.toNat) ⦄ := by
  unfold mid.mldsa.Params.ETA_PACKED.default
  rw [h, bind_ok]
  rcases hv with hv | hv
  · rw [ite_eq_left (IScalar.eq_of_val_eq (by rw [hv]; rfl)), hv]
    step as ⟨r, hr⟩
    rw [hr]
    rfl
  · rw [ite_eq_right (fun hE => by rw [hE] at hv; exact absurd hv (by decide)), hv]
    step as ⟨r, hr⟩
    rw [hr]
    rfl

/-- `keygen_spec` from a parameter set's constants. -/
theorem keygen_set (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L TAU OM CT : Usize) (ETA G2 : I32) (bits : U32) (hP : IsSet P K L TAU OM CT ETA G2 bits)
    (hKv : K.val ≤ 8) (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hEv : ETA.val = 2 ∨ ETA.val = 4)
    (seed : Std.Array U8 32#usize) (pk sk : Slice U8) (expanded : Slice Coeffs)
    (hpkl : pk.length = 32 + 320 * K.val)
    (hskl : sk.length = 128 + 32 * bitlen (2 * ETA.val.toNat) * (L.val + K.val) + 416 * K.val)
    (hel : expanded.length = K.val * L.val + L.val + K.val + K.val)
    (p : Params) (b : Bounds) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpη : p.η = ETA.val.toNat)
    (pkS skS : List Byte) (hgen : keyGenInternal p b (bv seed.val) = some (pkS, skS)) :
    mid.mldsa.keygen P seed pk sk expanded ⦃ r =>
      bv r.1.val = pkS ∧ bv r.2.1.val = skS ∧ r.1.length = pk.length ∧ r.2.1.length = sk.length ∧
        Holds p b skS r.2.2 ⦄ := by
  obtain ⟨EP, hEPd, hEPv⟩ := eq_ok_of_spec (eta_packed_default P ETA hP.ETA hEv)
  exact keygen_spec havx h hmcdt P K L EP ETA hP.K hP.L hP.ETA (hP.ETA_PACKED.trans hEPd) hKv hLv hEv hEPv
    seed pk sk expanded hpkl (by rw [hskl, hEPv]) hel p b hpk hpl hpη pkS skS hgen

/-- `keygen_diverges` from a parameter set's constants. -/
theorem keygen_set_diverges (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L TAU OM CT : Usize) (ETA G2 : I32) (bits : U32) (hP : IsSet P K L TAU OM CT ETA G2 bits)
    (hKv : K.val ≤ 8) (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hEv : ETA.val = 2 ∨ ETA.val = 4)
    (seed : Std.Array U8 32#usize) (pk sk : Slice U8) (expanded : Slice Coeffs)
    (hpkl : pk.length = 32 + 320 * K.val)
    (hskl : sk.length = 128 + 32 * bitlen (2 * ETA.val.toNat) * (L.val + K.val) + 416 * K.val)
    (hel : expanded.length = K.val * L.val + L.val + K.val + K.val)
    (p : Params) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpη : p.η = ETA.val.toNat)
    (hno : ∀ b pkS skS, keyGenInternal p b (bv seed.val) ≠ some (pkS, skS)) :
    mid.mldsa.keygen P seed pk sk expanded ⦃ _ => False ⦄div := by
  obtain ⟨EP, hEPd, hEPv⟩ := eq_ok_of_spec (eta_packed_default P ETA hP.ETA hEv)
  exact keygen_diverges havx h hmcdt P K L EP ETA hP.K hP.L hP.ETA (hP.ETA_PACKED.trans hEPd) hKv hLv hEv hEPv
    seed pk sk expanded hpkl (by rw [hskl, hEPv]) hel p hpk hpl hpη hno

/-- The `Â` that `keyGenInternal` expands is that of the `ρ` its private key
starts with. -/
theorem keyGen_expandA (p : Params) (b : Bounds) (ξ pkS skS : List Byte)
    (hgen : keyGenInternal p b ξ = some (pkS, skS)) : ∃ Ahat, expandA p b (skS.take 32) = some Ahat := by
  obtain ⟨Ahat, s1, s2, hA, -, -, hsk⟩ := keyGenInternal_some p b ξ pkS skS hgen
  have hHl : ((seedH p ξ).take 32).length = 32 := by
    rw [List.length_take, seedH, H, vgSha3.shake256_eq_vg, MlDsaExpandS.length_shake256]
    rfl
  refine ⟨Ahat, ?_⟩
  rw [hsk, skEncode]
  simp only [List.append_assoc]
  rw [List.take_left' hHl]
  exact hA

/-- ML-DSA-44's `keygen` is FIPS 204's `ML-DSA.KeyGen_internal` (Algorithm 6), and leaves in
`expanded` what `sign_internal` reads of the private key. -/
theorem keygen_44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is44 P)
    (seed : Std.Array U8 32#usize) (pk sk : Slice U8) (expanded : Slice Coeffs)
    (hpkl : pk.length = 1312) (hskl : sk.length = 2560) (hel : expanded.length = 28)
    (b : Bounds) (pkS skS : List Byte) (hgen : keyGenInternal mlDsa44 b (bv seed.val) = some (pkS, skS)) :
    mid.mldsa.keygen P seed pk sk expanded ⦃ r =>
      bv r.1.val = pkS ∧ bv r.2.1.val = skS ∧ r.1.length = pk.length ∧ r.2.1.length = sk.length ∧
        Holds mlDsa44 b skS r.2.2 ⦄ :=
  keygen_set havx h hmcdt P _ _ _ _ _ _ _ _ hP (by decide) (by decide) (by decide) seed pk sk expanded
    hpkl (by rw [hskl]; decide) hel mlDsa44 b rfl rfl (by decide) pkS skS hgen

/-- ML-DSA-65's `keygen` is FIPS 204's `ML-DSA.KeyGen_internal` (Algorithm 6). -/
theorem keygen_65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is65 P)
    (seed : Std.Array U8 32#usize) (pk sk : Slice U8) (expanded : Slice Coeffs)
    (hpkl : pk.length = 1952) (hskl : sk.length = 4032) (hel : expanded.length = 47)
    (b : Bounds) (pkS skS : List Byte) (hgen : keyGenInternal mlDsa65 b (bv seed.val) = some (pkS, skS)) :
    mid.mldsa.keygen P seed pk sk expanded ⦃ r =>
      bv r.1.val = pkS ∧ bv r.2.1.val = skS ∧ r.1.length = pk.length ∧ r.2.1.length = sk.length ∧
        Holds mlDsa65 b skS r.2.2 ⦄ :=
  keygen_set havx h hmcdt P _ _ _ _ _ _ _ _ hP (by decide) (by decide) (by decide) seed pk sk expanded
    hpkl (by rw [hskl]; decide) hel mlDsa65 b rfl rfl (by decide) pkS skS hgen

/-- ML-DSA-87's `keygen` is FIPS 204's `ML-DSA.KeyGen_internal` (Algorithm 6). -/
theorem keygen_87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is87 P)
    (seed : Std.Array U8 32#usize) (pk sk : Slice U8) (expanded : Slice Coeffs)
    (hpkl : pk.length = 2592) (hskl : sk.length = 4896) (hel : expanded.length = 79)
    (b : Bounds) (pkS skS : List Byte) (hgen : keyGenInternal mlDsa87 b (bv seed.val) = some (pkS, skS)) :
    mid.mldsa.keygen P seed pk sk expanded ⦃ r =>
      bv r.1.val = pkS ∧ bv r.2.1.val = skS ∧ r.1.length = pk.length ∧ r.2.1.length = sk.length ∧
        Holds mlDsa87 b skS r.2.2 ⦄ :=
  keygen_set havx h hmcdt P _ _ _ _ _ _ _ _ hP (by decide) (by decide) (by decide) seed pk sk expanded
    hpkl (by rw [hskl]; decide) hel mlDsa87 b rfl rfl (by decide) pkS skS hgen

end MlDsaKeygen

end rind.x86_64
