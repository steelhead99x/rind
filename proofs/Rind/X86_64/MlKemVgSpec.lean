module
public import Rind.VgMlKem
public import Rind.X86_64.MlKemKem
@[expose] public section
open Spec Spec.MLKEM rind.spec rind.spec.mlkem rind.spec.vgMlKem

/-!
# pyca/verified-garbage's ML-KEM-768 is FIPS 203's as SymCrypt states it

`Rind/<Arch>/VgMlKem.lean`'s axioms state what VG's routines return over
VG's FIPS 203 spec, as `VG.Spec.MlKem.Outcome`: the output of
`keyGenInternal`, `encapsInternal`, or `decapsInternal` for some bound on
`SampleNTT`'s loop. This composes `Rind/VgMlKem.lean`'s bridges into
SymCrypt's `KeyGen_internal`, `Encaps_internal`, and `Decaps_internal` for
ML-KEM-768: whenever VG's algorithm returns, for any bound, it returns
SymCrypt's output (`keyGenInternal_vg`, `encapsInternal_vg`,
`decapsInternal_vg`), and key generation's matrix sampling then finishes
(`Halts`) on each of its nine inputs, which rind's arithmetic needs if a
later routine reaches VG's bound. Its encapsulation key check is
`Encaps.KeyCheck` (`ekCheck_vg`). The proofs go through the forms
`Rind.X86_64.MlKemKeygen.keygen_eq` and `Rind.X86_64.MlKemEncrypt.encrypt_eq`
unroll SymCrypt's loops to.
-/

namespace rind.x86_64

namespace MlKemVgSpec

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemSample MlKemKeygen MlKemKem
open scoped Spec.Notations

/-! ## Lists of results -/

/-- A `mapM` into `Option` that returns gives the function's results, if each
call that returns gives `g`'s result and satisfies `P`. -/
theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) (P : α → Prop)
    (hf : ∀ a b, f a = some b → b = g a ∧ P a) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r = l.map g ∧ ∀ a ∈ l, P a
  | [], r, h => by simp at h; subst h; simp
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, rs, hrs, rfl⟩ := h
    obtain ⟨rfl, hP⟩ := hf a b hb
    obtain ⟨rfl, hl⟩ := mapM_some f g P hf l rs hrs
    exact ⟨rfl, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hP, hl⟩⟩

theorem byte_ofNat (n : ℕ) : BitVec.ofNat 8 n = (n : Byte) := rfl

theorem matrix_input (ρ : 𝔹 32) (i j : ℕ) :
    ρ.toList ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i] = (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList := by
  simp only [vappend_toList', List.append_assoc]
  rfl

/-- VG's matrix, sampled from `ρ`, is SymCrypt's whenever every `SampleNTT`
finishes within the bound, and then SymCrypt's loop finishes on each input. -/
theorem sampleMatrix_vg (iters : ℕ) (ρ : 𝔹 32) (A : List (List VG.Spec.MlKem.Poly))
    (h : VG.Spec.MlKem.sampleMatrix 3 iters ρ.toList = some A) :
    A = (List.range 3).map (fun (i : ℕ) => (List.range 3).map fun (j : ℕ) =>
        ofSpec (SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]))) ∧
      ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList := by
  unfold VG.Spec.MlKem.sampleMatrix at h
  obtain ⟨hA, hP⟩ := mapM_some
    (fun (i : ℕ) => (List.range 3).mapM fun (j : ℕ) =>
      VG.Spec.MlKem.sampleNTT iters (ρ.toList ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i]))
    (fun (i : ℕ) => (List.range 3).map fun (j : ℕ) => ofSpec (SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])))
    (fun (i : ℕ) => ∀ j : ℕ, j < 3 → Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList)
    (fun i row hrow => by
      obtain ⟨hr, hr'⟩ := mapM_some
        (fun (j : ℕ) => VG.Spec.MlKem.sampleNTT iters (ρ.toList ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i]))
        (fun (j : ℕ) => ofSpec (SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])))
        (fun (j : ℕ) => Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList)
        (fun j f hf => by
          simp only [matrix_input] at hf
          obtain ⟨hh, rfl⟩ := sampleNTT_vg iters _ f hf
          exact ⟨rfl, hh⟩) _ row hrow
      exact ⟨hr, fun j hj => hr' j (List.mem_range.mpr hj)⟩) _ A h
  exact ⟨hA, fun i hi => hP i (List.mem_range.mpr hi)⟩

/-! ## Polynomial arithmetic -/

theorem toSpec_add (f g : VG.Spec.MlKem.Poly) : toSpec (VG.Spec.MlKem.add f g) = toSpec f + toSpec g := rfl

theorem toSpec_sub (f g : VG.Spec.MlKem.Poly) : toSpec (VG.Spec.MlKem.sub f g) = toSpec f - toSpec g := rfl

theorem toSpec_ofSpec (f : Polynomial) : toSpec (ofSpec f) = f := rfl

theorem dot_vg (a0 a1 a2 b0 b1 b2 : VG.Spec.MlKem.Poly) :
    toSpec (VG.Spec.MlKem.dot [a0, a1, a2] [b0, b1, b2]) =
      MultiplyNTTs (toSpec a0) (toSpec b0) + MultiplyNTTs (toSpec a1) (toSpec b1) +
        MultiplyNTTs (toSpec a2) (toSpec b2) := by
  simp only [VG.Spec.MlKem.dot, List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons,
    List.foldl_nil, toSpec_add, multiplyNTTs_vg]
  rw [show toSpec VG.Spec.MlKem.zero = Polynomial.zero from rfl, Polynomial.zero_add]

/-- VG's noise polynomial `SamplePolyCBD_2(PRF_2(s, b))`. -/
theorem cbd_vg (s : 𝔹 32) (b : Byte) :
    toSpec (VG.Spec.MlKem.samplePolyCBD 2 (VG.Spec.MlKem.prf 2 s.toList b)) =
      SamplePolyCBD (PRF (η₁ .ML_KEM_768) s b) := by
  have := prf_vg (η₁ .ML_KEM_768) s b
  erw [this]
  exact congrArg toSpec (samplePolyCBD_vg (η₁ .ML_KEM_768) _)

theorem encode12_vg' (f : VG.Spec.MlKem.Poly) (F : Polynomial) (h : toSpec f = F) :
    VG.Spec.MlKem.encode12 f = (ByteEncode 12 F (by omega)).toList := by
  rw [encode12_vg]; subst h; rfl

theorem range3 : List.range 3 = [0, 1, 2] := rfl

/-- `enc12` of three polynomials, ML-KEM-768's. -/
theorem enc12_three (F : ℕ → Polynomial) :
    enc12 3 F =
      (ByteEncode 12 (F 0)).toList ++ (ByteEncode 12 (F 1)).toList ++ (ByteEncode 12 (F 2)).toList := by
  simp only [enc12, range3, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem enc12_768 (F : ℕ → Polynomial) :
    enc12 (k .ML_KEM_768) F =
      (ByteEncode 12 (F 0)).toList ++ (ByteEncode 12 (F 1)).toList ++ (ByteEncode 12 (F 2)).toList :=
  enc12_three F

/-! ## K-PKE.KeyGen and ML-KEM.KeyGen_internal -/

/-- VG's `K-PKE.KeyGen` for ML-KEM-768, whenever it returns, is SymCrypt's,
and SymCrypt's `SampleNTT` then finishes on each of the matrix's inputs. -/
theorem kpkeKeyGen_vg (iters : ℕ) (d : 𝔹 32) (r : List Byte × List Byte)
    (h : VG.Spec.MlKem.kpkeKeyGen VG.Spec.MlKem.mlKem768 iters d.toList = some r) :
    r = ((K_PKE.KeyGen .ML_KEM_768 d).1.toList, (K_PKE.KeyGen .ML_KEM_768 d).2.toList) ∧
      ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → Halts ((kgG .ML_KEM_768 d).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList := by
  obtain ⟨h1, h2⟩ := keygen_eq .ML_KEM_768 d
  have hG : VG.Spec.MlKem.G (d.toList ++ [BitVec.ofNat 8 3]) = ((kgG .ML_KEM_768 d).1.toList, (kgG .ML_KEM_768 d).2.toList) := by
    rw [show d.toList ++ [BitVec.ofNat 8 3] = (d ‖ #v[((k .ML_KEM_768 : ℕ) : Byte)]).toList by
      simp only [vappend_toList']; rfl]
    exact G_vg _
  unfold VG.Spec.MlKem.kpkeKeyGen at h
  simp only [VG.Spec.MlKem.mlKem768, hG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨rfl, hH⟩ := sampleMatrix_vg iters _ A hA
  refine ⟨?_, hH⟩
  rw [h1, h2]
  simp only [range3, List.map_cons, List.map_nil, VG.Spec.MlKem.sampleVec, VG.Spec.MlKem.addVec,
    VG.Spec.MlKem.mulMatVec, VG.Spec.MlKem.encodeVec, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, enc12_768, enc12_three, List.append_assoc]
  refine Prod.ext ?_ ?_
  · simp only
    rw [encode12_vg' _ (kgT .ML_KEM_768 (kgG .ML_KEM_768 d).1 (kgG .ML_KEM_768 d).2 0) (by
          simp only [toSpec_add, dot_vg, ntt_vg, cbd_vg, toSpec_ofSpec, kgT, kgS, dot, k]; rfl),
      encode12_vg' _ (kgT .ML_KEM_768 (kgG .ML_KEM_768 d).1 (kgG .ML_KEM_768 d).2 1) (by
          simp only [toSpec_add, dot_vg, ntt_vg, cbd_vg, toSpec_ofSpec, kgT, kgS, dot, k]; rfl),
      encode12_vg' _ (kgT .ML_KEM_768 (kgG .ML_KEM_768 d).1 (kgG .ML_KEM_768 d).2 2) (by
          simp only [toSpec_add, dot_vg, ntt_vg, cbd_vg, toSpec_ofSpec, kgT, kgS, dot, k]; rfl)]
  · simp only
    rw [encode12_vg' _ (kgS .ML_KEM_768 (kgG .ML_KEM_768 d).2 0) (by simp only [ntt_vg, cbd_vg, kgS]; rfl),
      encode12_vg' _ (kgS .ML_KEM_768 (kgG .ML_KEM_768 d).2 1) (by simp only [ntt_vg, cbd_vg, kgS]; rfl),
      encode12_vg' _ (kgS .ML_KEM_768 (kgG .ML_KEM_768 d).2 2) (by simp only [ntt_vg, cbd_vg, kgS]; rfl)]

/-- VG's `ML-KEM.KeyGen_internal` for ML-KEM-768, whenever it returns, is
SymCrypt's, and SymCrypt's `SampleNTT` then finishes on each of the matrix's
inputs. -/
theorem keyGenInternal_vg (iters : ℕ) (d z : 𝔹 32) (r : List Byte × List Byte)
    (h : VG.Spec.MlKem.keyGenInternal VG.Spec.MlKem.mlKem768 iters d.toList z.toList = some r) :
    r = ((KeyGen_internal .ML_KEM_768 d z).1.toList, (KeyGen_internal .ML_KEM_768 d z).2.toList) ∧
      ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → Halts ((kgG .ML_KEM_768 d).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList := by
  unfold VG.Spec.MlKem.keyGenInternal at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨ek, dkp⟩, hk, rfl⟩ := h
  obtain ⟨he, hH⟩ := kpkeKeyGen_vg iters d _ hk
  rw [he]
  refine ⟨?_, hH⟩
  have hfst : (KeyGen_internal .ML_KEM_768 d z).1 = (K_PKE.KeyGen .ML_KEM_768 d).1 := rfl
  rw [Prod.mk.injEq, hfst, keygen_internal_snd, H_vg]
  generalize K_PKE.KeyGen .ML_KEM_768 d = kp
  exact ⟨rfl, rfl⟩

/-! ## K-PKE.Encrypt and ML-KEM.Encaps_internal -/

theorem toList_inj' {n : ℕ} (B B' : 𝔹 n) (h : B.toList = B'.toList) : B = B' := Vector.toList_inj.mp h

theorem decode12_vg' (L : List Byte) (B : 𝔹 (32 * 12)) (hL : L = B.toList) :
    toSpec (VG.Spec.MlKem.decode12 L) = ByteDecode B (by omega) := by
  subst hL; exact congrArg toSpec (decode12_vg B)

theorem decodeDecompress_vg' (d : ℕ) (hd : 1 ≤ d ∧ d < 12) (L : List Byte) (B : 𝔹 (32 * d)) (hL : L = B.toList) :
    toSpec (VG.Spec.MlKem.decodeDecompress d L) = Polynomial.Decompress d (ByteDecode B (by omega)) hd := by
  subst hL; exact congrArg toSpec (decodeDecompress_vg d hd B)

theorem compressEncode_vg' (d : ℕ) (hd : 1 ≤ d ∧ d < 12) (f : VG.Spec.MlKem.Poly) (F : Polynomial)
    (h : toSpec f = F) :
    VG.Spec.MlKem.compressEncode d f = (ByteEncode d (Polynomial.Compress d F hd) (by omega)).toList := by
  rw [compressEncode_vg d hd]; subst h; rfl

theorem cbd_vg₂ (s : 𝔹 32) (b : Byte) :
    toSpec (VG.Spec.MlKem.samplePolyCBD 2 (VG.Spec.MlKem.prf 2 s.toList b)) = SamplePolyCBD (PRF η₂ s b) :=
  cbd_vg s b

theorem polyDecode12_getElem! (X : 𝔹 1152) (j : ℕ) (hj : j < 3) :
    (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 X (by omega))[j]! =
      ByteDecode (slice X (384 * j) 384 (by omega)) (by omega) := by
  rw [getElem!_pos _ j hj]
  simp only [PolyVector.ByteDecode, Vector.getElem_ofFn]

/-- VG's `K-PKE.Encrypt` for ML-KEM-768, whenever it returns, is SymCrypt's. -/
theorem kpkeEncrypt_vg (iters : ℕ) (E : 𝔹 1184) (M R : 𝔹 32) (c : List Byte)
    (h : VG.Spec.MlKem.kpkeEncrypt VG.Spec.MlKem.mlKem768 iters E.toList M.toList R.toList = some c) :
    c = (K_PKE.Encrypt .ML_KEM_768 E M R).toList := by
  have hρ : (E.toList.drop 1152).take 32 = (slice E 1152 32).toList := (slice_toList E 1152 32 (by omega)).symm
  unfold VG.Spec.MlKem.kpkeEncrypt at h
  simp only [VG.Spec.MlKem.mlKem768, Nat.reduceMul, hρ, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨rfl, -⟩ := sampleMatrix_vg iters _ A hA
  rw [encrypt_eq .ML_KEM_768]
  unfold ctBytes
  have hT : ∀ j : ℕ, j < 3 → toSpec (VG.Spec.MlKem.decode12 (((E.toList.take 1152).drop (384 * j)).take 384)) =
      (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 (slice E 0 1152) (by omega))[j]! := by
    intro j hj
    rw [polyDecode12_getElem! _ j hj]
    refine decode12_vg' _ _ ?_
    rw [slice_toList, slice_toList]
    simp only [List.drop_take, List.take_take, List.drop_zero]
  have hμ : M.toList = (M.cast (by omega : 32 = 32 * 1)).toList := (Vector.toList_cast _).symm
  simp only [range3, List.map_cons, List.map_nil, VG.Spec.MlKem.sampleVec, VG.Spec.MlKem.addVec,
    VG.Spec.MlKem.mulMatTVec, VG.Spec.MlKem.decodeVec, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.getD_cons_zero,
    List.getD_cons_succ]
  rw [compressEncode_vg' 10 (by omega) _ _ (by
        simp only [toSpec_add, nttInv_vg, dot_vg, ntt_vg, cbd_vg₂, toSpec_ofSpec]; rfl),
    compressEncode_vg' 10 (by omega) _ _ (by
        simp only [toSpec_add, nttInv_vg, dot_vg, ntt_vg, cbd_vg₂, toSpec_ofSpec]; rfl),
    compressEncode_vg' 10 (by omega) _ _ (by
        simp only [toSpec_add, nttInv_vg, dot_vg, ntt_vg, cbd_vg₂, toSpec_ofSpec]; rfl),
    compressEncode_vg' 4 (by omega) _ _ (by
        simp only [toSpec_add, nttInv_vg, dot_vg, ntt_vg, cbd_vg₂,
          hT 0 (by omega), hT 1 (by omega), hT 2 (by omega), Nat.mul_zero, Nat.mul_one]
        rw [hμ, decodeDecompress_vg' 1 (by omega) _ _ rfl])]
  simp only [dot, k]
  rfl

/-- VG's `ML-KEM.Encaps_internal` for ML-KEM-768, whenever it returns, is
SymCrypt's. -/
theorem encapsInternal_vg (iters : ℕ) (E : 𝔹 1184) (M : 𝔹 32) (r : List Byte × List Byte)
    (h : VG.Spec.MlKem.encapsInternal VG.Spec.MlKem.mlKem768 iters E.toList M.toList = some r) :
    r = ((Encaps_internal .ML_KEM_768 E M).1.toList, (Encaps_internal .ML_KEM_768 E M).2.toList) := by
  have hG : VG.Spec.MlKem.G (M.toList ++ VG.Spec.MlKem.H E.toList) =
      ((G (M ‖ H E)).1.toList, (G (M ‖ H E)).2.toList) := by
    rw [H_vg, ← vappend_toList']; exact G_vg _
  unfold VG.Spec.MlKem.encapsInternal at h
  simp only [hG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨c, hc, rfl⟩ := h
  rw [kpkeEncrypt_vg iters E M _ c hc]
  rfl

/-! ## K-PKE.Decrypt and ML-KEM.Decaps_internal -/

/-- VG's `K-PKE.Decrypt` for ML-KEM-768 is SymCrypt's. -/
theorem kpkeDecrypt_vg (D : 𝔹 1152) (C : 𝔹 1088) :
    VG.Spec.MlKem.kpkeDecrypt VG.Spec.MlKem.mlKem768 D.toList C.toList = (K_PKE.Decrypt .ML_KEM_768 D C).toList := by
  have hU : ∀ j : ℕ, (hj : j < 3) →
      toSpec (VG.Spec.MlKem.decodeDecompress 10 (List.take 320 (List.drop (320 * j) (List.take 960 C.toList)))) =
        Polynomial.Decompress (dᵤ .ML_KEM_768) (ByteDecode (slice (slice C 0 (32 * dᵤ .ML_KEM_768 * 3) (by decide))
          (32 * dᵤ .ML_KEM_768 * j) (32 * dᵤ .ML_KEM_768) (by simp only [dᵤ]; omega)) (by decide)) (by decide) := by
    intro j hj
    refine decodeDecompress_vg' 10 (by omega) _ _ ?_
    simp only [slice_toList, List.drop_zero, List.drop_take, List.take_take, dᵤ]
  have hV : toSpec (VG.Spec.MlKem.decodeDecompress 4 (List.take 128 (List.drop 960 C.toList))) =
      Polynomial.Decompress (dᵥ .ML_KEM_768) (ByteDecode (slice C (32 * dᵤ .ML_KEM_768 * 3)
        (32 * dᵥ .ML_KEM_768) (by decide)) (by decide)) (by decide) :=
    decodeDecompress_vg' 4 (by omega) _ _ (by rw [slice_toList]; rfl)
  have hS : ∀ j : ℕ, (hj : j < 3) →
      toSpec (VG.Spec.MlKem.decode12 (List.take 384 (List.drop (384 * j) D.toList))) =
        ByteDecode (slice (D.cast (by decide : 1152 = 32 * 12 * (k .ML_KEM_768 : ℕ))) (32 * 12 * j) (32 * 12)
          (by simp only; omega)) (by decide) := by
    intro j hj
    refine decode12_vg' _ _ ?_
    simp only [slice_toList, Vector.toList_cast]
  unfold K_PKE.Decrypt
  simp only [innerProductNTT_768, PolyVector.NTT, PolyVector.Decompress, PolyVector.ByteDecode,
    Vector.getElem_map, Vector.getElem_ofFn, Vector.toList_cast]
  unfold VG.Spec.MlKem.kpkeDecrypt
  simp only [VG.Spec.MlKem.mlKem768, Nat.reduceMul, range3, List.map_cons, List.map_nil, VG.Spec.MlKem.decodeVec]
  rw [compressEncode_vg' 1 (by omega) _ ?F ?hF]
  case hF =>
    have hU0 := hU 0 (by omega)
    have hU1 := hU 1 (by omega)
    have hU2 := hU 2 (by omega)
    have hS0 := hS 0 (by omega)
    have hS1 := hS 1 (by omega)
    have hS2 := hS 2 (by omega)
    simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at hU0 hU1 hU2 hS0 hS1 hS2 ⊢
    simp only [toSpec_sub, nttInv_vg, dot_vg, ntt_vg, hV, hU0, hU1, hU2, hS0, hS1, hS2]


/-- VG's `ML-KEM.Decaps_internal` for ML-KEM-768, whenever it returns, is
SymCrypt's. -/
theorem decapsInternal_vg (iters : ℕ) (D : 𝔹 2400) (C : 𝔹 1088) (K : List Byte)
    (h : VG.Spec.MlKem.decapsInternal VG.Spec.MlKem.mlKem768 iters D.toList C.toList = some K) :
    K = (Decaps_internal .ML_KEM_768 D C).toList := by
  have h0 : D.toList.take 1152 = (slice D 0 1152 (by omega)).toList := by
    rw [slice_toList, List.drop_zero]
  have h1 : (D.toList.drop 1152).take 1184 = (slice D 1152 1184 (by omega)).toList := (slice_toList ..).symm
  have h2 : (D.toList.drop 2336).take 32 = (slice D 2336 32 (by omega)).toList := (slice_toList ..).symm
  have h3 : (D.toList.drop 2368).take 32 = (slice D 2368 32 (by omega)).toList := (slice_toList ..).symm
  have hk : VG.Spec.MlKem.mlKem768.k = 3 := rfl
  unfold VG.Spec.MlKem.decapsInternal at h
  simp only [hk, Nat.reduceMul, Nat.reduceAdd, h0, h1, h2, h3, kpkeDecrypt_vg] at h
  have hG : VG.Spec.MlKem.G ((K_PKE.Decrypt .ML_KEM_768 (slice D 0 1152 (by omega)) C).toList ++
      (slice D 2336 32 (by omega)).toList) =
      ((G (K_PKE.Decrypt .ML_KEM_768 (slice D 0 1152 (by omega)) C ‖ slice D 2336 32 (by omega))).1.toList,
        (G (K_PKE.Decrypt .ML_KEM_768 (slice D 0 1152 (by omega)) C ‖ slice D 2336 32 (by omega))).2.toList) := by
    rw [← vappend_toList']; exact G_vg _
  have hJ : VG.Spec.MlKem.J ((slice D 2368 32 (by omega)).toList ++ C.toList) =
      (J (slice D 2368 32 (by omega) ‖ C)).toList := by
    rw [← vappend_toList']; exact J_vg _
  simp only [hG, hJ, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨c', hc', rfl⟩ := h
  rw [kpkeEncrypt_vg iters (slice D 1152 1184 (by omega)) _ _ c' hc']
  unfold Decaps_internal
  dsimp only [k, Nat.reduceMul, Nat.reduceAdd]
  generalize K_PKE.Decrypt .ML_KEM_768 (slice D 0 1152 (by omega)) C = m
  by_cases hc : C = K_PKE.Encrypt .ML_KEM_768 (slice D 1152 1184 (by omega)) m
      (G (m ‖ slice D 2336 32 (by omega))).2
  · simp only [hc, ne_eq, not_true_eq_false, ite_false]
  · have hl : ¬ C.toList = (K_PKE.Encrypt .ML_KEM_768 (slice D 1152 1184 (by omega)) m
        (G (m ‖ slice D 2336 32 (by omega))).2).toList := fun h => hc (Vector.toList_inj.mp h)
    simp only [hl, hc, ne_eq, not_false_eq_true, ite_true]

/-- VG's encapsulation key check for ML-KEM-768 is SymCrypt's. -/
theorem ekCheck_vg (E : 𝔹 1184) : VG.Spec.MlKem.ekCheck VG.Spec.MlKem.mlKem768 E.toList = Encaps.KeyCheck .ML_KEM_768 E := by
  have hT : ∀ j : ℕ, j < 3 → toSpec (VG.Spec.MlKem.decode12 (((E.toList.take 1152).drop (384 * j)).take 384)) =
      (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 (slice E 0 1152) (by omega))[j]! := by
    intro j hj
    rw [polyDecode12_getElem! _ j hj]
    refine decode12_vg' _ _ ?_
    rw [slice_toList, slice_toList]
    simp only [List.drop_take, List.take_take, List.drop_zero]
  have hT0 := hT 0 (by omega)
  have hT1 := hT 1 (by omega)
  have hT2 := hT 2 (by omega)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at hT0 hT1 hT2
  have hs : E.toList.take 1152 = (slice E 0 1152 (by omega)).toList := by rw [slice_toList, List.drop_zero]
  apply Bool.eq_iff_iff.mpr
  rw [keycheck_iff]
  unfold VG.Spec.MlKem.ekCheck
  simp only [VG.Spec.MlKem.mlKem768, VG.Spec.MlKem.Params.ekLen, Nat.reduceMul, Nat.reduceAdd,
    Vector.length_toList, decide_true, Bool.true_and, beq_iff_eq, VG.Spec.MlKem.decodeVec, range3,
    List.map_cons, List.map_nil, VG.Spec.MlKem.encodeVec, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [encode12_vg' _ _ hT0, encode12_vg' _ _ hT1, encode12_vg' _ _ hT2, hs]
  rw [enc12_768]
  simp only [List.append_assoc]

end MlKemVgSpec

end rind.x86_64
