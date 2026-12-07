module
public import Rind.VgSha3
public import Rind.MlKem
public import Rind.MlKemCoding
public import Rind.MlKemSample
public import VerifiedGarbage.Spec.MlKem
@[expose] public section

/-!
# pyca/verified-garbage's FIPS 203 spec is SymCrypt's

VG's contracts for its ML-KEM-768 routines (`Rind/<Arch>/VgMlKem.lean`) state
their outputs over VG's own transcription of FIPS 203, `Spec/MlKem.lean`,
which `admin/import-vg-models` vendors, while rind's ML-KEM theorems state
SymCrypt's (`Rind/SymCrypt/MlKem.lean`). This proves VG's building blocks
SymCrypt's: its SHA-3 hashes rind's sponge (as `Rind/VgSha3.lean` does its
SHAKE), its bounded `SampleNTT`, whenever it finishes, SymCrypt's, whose loop
then finishes too (`sampleNTT_vg`, over `Halts`), and its `SamplePolyCBD`,
encodings, compression, NTT, inverse NTT, and `MultiplyNTTs` SymCrypt's
(`samplePolyCBD_vg`, `encode12_vg`, `compressEncode_vg`, `decode12_vg`,
`decodeDecompress_vg`, `ntt_vg`, `nttInv_vg`, `multiplyNTTs_vg`).
`Rind/X86_64/MlKemVgSpec.lean` composes them into FIPS 203's internal
functions for ML-KEM-768. VG's polynomials are SymCrypt's by definition, since
`ZMod q` is `Fin q`; `toSpec` and `ofSpec` only change the type's name, so
that each side's arithmetic elaborates with its own instances.
-/

open Spec Spec.MLKEM rind.spec rind.spec.mlkem Symcrust.Properties.MLKEM.Ntt

open scoped Spec.Notations

namespace rind.spec.vgMlKem

/-- A VG polynomial as SymCrypt's, which it is by definition: `ZMod q` is
`Fin q`. -/
def toSpec (f : VG.Spec.MlKem.Poly) : Polynomial := f

/-- A SymCrypt polynomial as VG's. -/
def ofSpec (f : Polynomial) : VG.Spec.MlKem.Poly := f

/-! ## Bits -/

theorem length_flatMap_const {α β : Type} (L : List α) (f : α → List β) (c : ℕ) (hf : ∀ a, (f a).length = c) :
    (L.flatMap f).length = c * L.length := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; ring

theorem getElem_flatMap_const {α β : Type} (L : List α) (f : α → List β) (c : ℕ) (hf : ∀ a, (f a).length = c)
    (m : Nat) (hm : m < (L.flatMap f).length) :
    (L.flatMap f)[m] =
      (f (L[m / c]'(by
        rw [length_flatMap_const L f c hf] at hm
        exact Nat.div_lt_of_lt_mul hm)))[m % c]'(by
          rw [hf]; apply Nat.mod_lt
          rw [length_flatMap_const L f c hf] at hm
          rcases Nat.eq_zero_or_pos c with h | h
          · subst h; simp at hm
          · exact h) := by
  induction L generalizing m with
  | nil => simp at hm
  | cons a L ih =>
    have hm' := hm
    rw [length_flatMap_const _ f c hf, List.length_cons] at hm'
    have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h; simp at hm'
      · exact h
    simp only [List.flatMap_cons]
    by_cases h : m < c
    · rw [List.getElem_append_left (by rw [hf]; omega)]
      have e1 : m / c = 0 := Nat.div_eq_of_lt h
      have e2 : m % c = m := Nat.mod_eq_of_lt h
      simp only [e1, e2, List.getElem_cons_zero]
    · rw [List.getElem_append_right (by rw [hf]; omega)]
      simp only [hf]
      rw [ih _ (by rw [length_flatMap_const _ f c hf]; rw [Nat.mul_add] at hm'; omega)]
      have hmc : m = (m - c) + c := by omega
      have e1 : m / c = (m - c) / c + 1 := by
        conv_lhs => rw [hmc]
        rw [Nat.add_div_right _ hc]
      have e2 : (m - c) % c = m % c := by
        conv_rhs => rw [hmc]
        rw [Nat.add_mod_right]
      simp only [e1, e2, List.getElem_cons_succ]

theorem testBit_div (x i : ℕ) : x.testBit i = decide (x / 2 ^ i % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;>
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h]

/-- VG's `BytesToBits`. -/
theorem bytesToBits_getD (B : List Byte) (k : ℕ) (hk : k < 8 * B.length) :
    (VG.Spec.MlKem.bytesToBits B).getD k false = (B[k / 8]!).toNat.testBit (k % 8) := by
  have hl : (B.flatMap fun c => (List.range 8).map fun j => decide (c.toNat / 2 ^ j % 2 = 1)).length =
      8 * B.length := length_flatMap_const _ _ 8 (by simp)
  unfold VG.Spec.MlKem.bytesToBits
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp only [List.size_toArray, hl]; omega),
    Option.getD_some, List.getElem_toArray, getElem_flatMap_const _ _ 8 (by simp) k (by rw [hl]; omega)]
  simp only [List.getElem_map, List.getElem_range]
  rw [getElem!_pos B (k / 8) (by omega), testBit_div]

theorem bit_toList {n : ℕ} (B : 𝔹 n) (k : ℕ) : bit B k = (B.toList[k / 8]!).toNat.testBit (k % 8) := by
  unfold bit
  by_cases h : k / 8 < n
  · rw [getElem!_pos B _ h, getElem!_pos B.toList _ (by simpa using h), Vector.getElem_toList]
  · rw [getElem!_neg B _ h, getElem!_neg B.toList _ (by simpa using h)]

theorem ofNat_eq (x : ℕ) : VG.Spec.MlKem.ofNat x = (x : Zq) := by
  apply Fin.ext
  show (VG.Spec.MlKem.ofNat x).val = (x : ZMod 3329).val
  rw [ZMod.val_natCast]
  simp [VG.Spec.MlKem.ofNat]

theorem sum_range_fin (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ## SamplePolyCBD -/

theorem bound_cbd (p j e : ℕ) (hp : p < 256) (hj : j < e) : 2 * p * e + j < 8 * (64 * e) := by nlinarith

theorem bound_cbd' (p j e : ℕ) (hp : p < 256) (hj : j < e) : 2 * p * e + e + j < 8 * (64 * e) := by nlinarith

theorem samplePolyCBD_vg (η : Η) (B : 𝔹 (64 * η)) :
    VG.Spec.MlKem.samplePolyCBD η.val B.toList = ofSpec (SamplePolyCBD B) := by
  apply Vector.ext
  intro p hp
  have hp' : p < 256 := hp
  have hη := Η.val_le η
  have e := SamplePolyCBD_get B p hp'
  rw [getElem!_pos _ p hp'] at e
  refine Eq.trans ?_ e.symm
  unfold VG.Spec.MlKem.samplePolyCBD
  rw [Vector.getElem_ofFn]
  simp only [ofNat_eq]
  have h1 : ((List.range η.val).map fun j =>
      ((VG.Spec.MlKem.bytesToBits B.toList).getD (2 * p * η.val + j) false).toNat).sum =
      ∑ j : Fin η, (bit B (2 * p * η + j)).toNat := by
    rw [sum_range_fin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bytesToBits_getD _ _ (by rw [Vector.length_toList]; exact bound_cbd p j η hp' j.isLt), ← bit_toList]
  have h2 : ((List.range η.val).map fun j =>
      ((VG.Spec.MlKem.bytesToBits B.toList).getD (2 * p * η.val + η.val + j) false).toNat).sum =
      ∑ j : Fin η, (bit B (2 * p * η + η + j)).toNat := by
    rw [sum_range_fin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bytesToBits_getD _ _ (by rw [Vector.length_toList]; exact bound_cbd' p j η hp' j.isLt), ← bit_toList]
  rw [h1, h2]
  rfl

/-! ## ByteEncode -/

theorem testBit_bits8 (g : ℕ → Bool) (t : ℕ) (ht : t < 8) :
    (BitVec.ofNat 8 ((List.range 8).map fun j => (g j).toNat * 2 ^ j).sum).toNat.testBit t = g t := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  interval_cases t <;>
  · generalize g 0 = b0, g 1 = b1, g 2 = b2, g 3 = b3, g 4 = b4, g 5 = b5, g 6 = b6, g 7 = b7
    revert b0 b1 b2 b3 b4 b5 b6 b7
    decide

theorem length_bitsToBytes (b : Array Bool) : (VG.Spec.MlKem.bitsToBytes b).length = b.size / 8 := by
  simp [VG.Spec.MlKem.bitsToBytes]

theorem testBit_bitsToBytes (b : Array Bool) (i t : ℕ) (hi : i < b.size / 8) (ht : t < 8) :
    ((VG.Spec.MlKem.bitsToBytes b)[i]'(by rw [length_bitsToBytes]; exact hi)).toNat.testBit t =
      b.getD (8 * i + t) false := by
  simp only [VG.Spec.MlKem.bitsToBytes, List.getElem_map, List.getElem_range]
  exact testBit_bits8 (fun j => b.getD (8 * i + j) false) t ht

/-- VG's `ByteEncode_d` of naturals is SymCrypt's of their residues. -/
theorem byteEncode_vg (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 12) (F : Vector ℕ 256) (G : Polynomial (m d))
    (hFG : ∀ i < 256, F[i]! = (G[i]!).val) :
    VG.Spec.MlKem.byteEncode d F = (ByteEncode d G hd).toList := by
  have hbl : (F.toList.flatMap fun a => (List.range d).map fun j => decide (a / 2 ^ j % 2 = 1)).length =
      256 * d := by
    rw [length_flatMap_const _ _ d (by simp)]; simp; ring
  unfold VG.Spec.MlKem.byteEncode
  apply List.ext_getElem
  · rw [length_bitsToBytes]; simp only [List.size_toArray, hbl, Vector.length_toList]; omega
  intro i h1 h2
  have hi : i < 32 * d := by simpa using h2
  apply Byte.ext_testBit
  intro t ht
  rw [testBit_bitsToBytes _ _ _ (by simp only [List.size_toArray, hbl]; omega) ht]
  have hb := ByteEncode_bit G hd (8 * i + t) (by omega)
  unfold bit at hb
  rw [show (8 * i + t) / 8 = i by omega, show (8 * i + t) % 8 = t by omega,
    getElem!_pos _ i hi] at hb
  rw [Vector.getElem_toList, hb, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by simp only [List.size_toArray, hbl]; omega), Option.getD_some,
    List.getElem_toArray, getElem_flatMap_const _ _ d (by simp) _ (by rw [hbl]; omega)]
  simp only [List.getElem_map, List.getElem_range]
  rw [← testBit_div, ← hFG _ (by
    have : (8 * i + t) / d < 256 := Nat.div_lt_of_lt_mul (by nlinarith)
    exact this), getElem!_pos F _ (Nat.div_lt_of_lt_mul (by nlinarith)), Vector.getElem_toList]

theorem natCast_val (x : VG.Spec.MlKem.Zq) : ((x.val : ℕ) : Zq) = x := ZMod.natCast_zmod_val (n := 3329) x

theorem getElem!_map_vec {α β : Type} [Inhabited α] [Inhabited β] (g : α → β) (v : Vector α 256) (i : ℕ)
    (hi : i < 256) : (v.map g)[i]! = g v[i]! := by
  rw [getElem!_pos _ i hi, getElem!_pos _ i hi, Vector.getElem_map]

/-- VG's `ByteEncode_12`. -/
theorem encode12_vg (f : VG.Spec.MlKem.Poly) :
    VG.Spec.MlKem.encode12 f = (ByteEncode 12 (toSpec f) (by omega)).toList :=
  byteEncode_vg 12 (by omega) _ _ fun i hi => getElem!_map_vec _ f i hi

/-- VG's `ByteEncode_d ∘ Compress_d`. -/
theorem compressEncode_vg (d : ℕ) (hd : 1 ≤ d ∧ d < 12) (f : VG.Spec.MlKem.Poly) :
    VG.Spec.MlKem.compressEncode d f =
      (ByteEncode d (Polynomial.Compress d (toSpec f) hd) (by omega)).toList := by
  refine byteEncode_vg d (by omega) _ _ fun i hi => ?_
  unfold Polynomial.Compress
  rw [getElem!_map_vec _ (toSpec f) i hi, getElem!_map_vec _ f i hi, Compress_val, ZMod.val_natCast]
  simp only [VG.Spec.MlKem.compress, VG.Spec.MlKem.roundDiv, m, show d < 12 from hd.2, ite_true]
  rfl

/-- VG's `ByteDecode_d`, coefficient by coefficient. -/
theorem byteDecode_vg (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 12) (B : 𝔹 (32 * d)) (i : ℕ) (hi : i < 256) :
    (VG.Spec.MlKem.byteDecode d B.toList)[i]! = ((ByteDecode B hd)[i]!).val := by
  rw [ByteDecode_get B hd i hi, ZMod.val_natCast]
  unfold VG.Spec.MlKem.byteDecode
  rw [getElem!_pos _ i hi, Vector.getElem_ofFn, sum_range_fin]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [bytesToBits_getD _ _ (by rw [Vector.length_toList]; have := j.isLt; nlinarith), ← bit_toList]

set_option maxRecDepth 10000 in
/-- VG's `ByteDecode_12`. -/
theorem decode12_vg (B : 𝔹 (32 * 12)) :
    VG.Spec.MlKem.decode12 B.toList = ofSpec (ByteDecode B (by omega)) := by
  apply Vector.ext
  intro p hp
  have hp' : p < 256 := hp
  unfold VG.Spec.MlKem.decode12
  rw [Vector.getElem_map, ← getElem!_pos _ p hp', byteDecode_vg 12 (by omega) B p hp', ofNat_eq]
  refine Eq.trans (natCast_val _) ?_
  exact getElem!_pos (ByteDecode B (by omega) : Polynomial) p hp'

theorem roundDiv_eq (d x : ℕ) (hd : 1 ≤ d) :
    VG.Spec.MlKem.roundDiv x (2 ^ d) = (x + 2 ^ (d - 1)) / 2 ^ d := by
  unfold VG.Spec.MlKem.roundDiv
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ, show 2 * x + 2 ^ c * 2 = 2 * (x + 2 ^ c) by ring,
    Nat.mul_div_mul_left _ _ (by norm_num)]

/-- VG's `Decompress_d ∘ ByteDecode_d`. -/
theorem decodeDecompress_vg (d : ℕ) (hd : 1 ≤ d ∧ d < 12) (B : 𝔹 (32 * d)) :
    VG.Spec.MlKem.decodeDecompress d B.toList =
      ofSpec (Polynomial.Decompress d (ByteDecode B (by omega)) hd) := by
  apply Vector.ext
  intro p hp
  have hp' : p < 256 := hp
  unfold VG.Spec.MlKem.decodeDecompress Polynomial.Decompress
  rw [Vector.getElem_map, ← getElem!_pos _ p hp', byteDecode_vg d (by omega) B p hp']
  have e := getElem!_map_vec (Decompress d · hd) (ByteDecode B (by omega)) p hp'
  rw [getElem!_pos _ p hp', Decompress_val] at e
  refine Eq.trans ?_ e.symm
  simp only [VG.Spec.MlKem.decompress, ofNat_eq, roundDiv_eq d _ hd.1]
  rfl

/-! ## SHA-3 and SampleNTT -/

theorem sha3_256_eq_vg (M : List Byte) : VG.Spec.Sha3.sha3_256 M = rind.spec.sha3_256 M :=
  vgSha3.sponge_eq 136 (by decide) (by decide) _ M 32

theorem sha3_512_eq_vg (M : List Byte) : VG.Spec.Sha3.sha3_512 M = rind.spec.sha3_512 M :=
  vgSha3.sponge_eq 72 (by decide) (by decide) _ M 64


theorem val_ofNat (d : ℕ) (h : d < 3329) : (VG.Spec.MlKem.ofNat d).val = d := by
  simp [VG.Spec.MlKem.ofNat, Nat.mod_eq_of_lt h]

theorem getD_prefix (L t R R' : List ℕ) (p : ℕ) (hp : p < L.length) :
    (L ++ R).getD p 0 = (L ++ t ++ R').getD p 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hp]

/-- `VG.Spec.MlKem.sampleLoop` keeps the first 256 candidates below `q`. -/
theorem sampleLoop_spec : ∀ (n : ℕ) (out : List Byte) (a r : List VG.Spec.MlKem.Zq), out.length ≤ n →
    a.length ≤ 256 → VG.Spec.MlKem.sampleLoop a out = some r →
    256 ≤ a.length + (accepted out).length ∧
      ∀ p < 256, (r.getD p 0).val = (a.map Fin.val ++ accepted out).getD p 0 := by
  intro n
  induction n with
  | zero =>
    intro out a r hn ha h
    have : out = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    unfold VG.Spec.MlKem.sampleLoop at h
    split_ifs at h with hl
    · cases h
      simp only [VG.Spec.MlKem.n] at hl
      refine ⟨by simp [hl], fun p hp => ?_⟩
      simp only [accepted, List.append_nil, List.getD_eq_getElem?_getD, List.getElem?_map]
      rcases a[p]? with _ | x <;> rfl
  | succ n ih =>
    intro out a r hn ha h
    unfold VG.Spec.MlKem.sampleLoop at h
    split_ifs at h with hl
    · cases h
      simp only [VG.Spec.MlKem.n] at hl
      refine ⟨by omega, fun p hp => ?_⟩
      rw [List.getD_append _ _ _ _ (by simpa [hl] using hp)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      rcases a[p]? with _ | x <;> rfl
    · simp only [VG.Spec.MlKem.n] at hl
      rcases out with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩ <;> simp only [reduceCtorEq] at h
      simp only [List.length_cons] at hn
      have hacc : accepted (c0 :: c1 :: c2 :: rest) = keep c0 c1 c2 ++ accepted rest := rfl
      rw [hacc]
      generalize hd1 : c0.toNat + 256 * (c1.toNat % 16) = d1 at h
      generalize hd2 : c1.toNat / 16 + 16 * c2.toNat = d2 at h
      have hk : keep c0 c1 c2 = (if d1 < 3329 then [d1] else []) ++ (if d2 < 3329 then [d2] else []) := by
        simp only [keep, Byte.val, hd1, hd2]
      rw [hk]
      simp only [VG.Spec.MlKem.q, VG.Spec.MlKem.n] at h
      by_cases h1 : d1 < 3329 <;> by_cases h2 : d2 < 3329 <;> simp only [h1, h2, ite_true, ite_false, false_and, true_and] at h ⊢
      · by_cases h3 : (a ++ [VG.Spec.MlKem.ofNat d1]).length < 256
        · simp only [h3, ite_true] at h
          obtain ⟨hl', hr⟩ := ih rest _ r (by omega) (by simp at h3 ⊢; omega) h
          simp only [List.length_append, List.length_cons, List.length_nil] at hl' h3
          refine ⟨by simp; omega, fun p hp => ?_⟩
          rw [hr p hp]
          simp [List.map_append, val_ofNat d1 h1, val_ofNat d2 h2]
        · simp only [h3, ite_false] at h
          obtain ⟨hl', hr⟩ := ih rest _ r (by omega) (by simp at h3 ⊢; omega) h
          simp only [List.length_append, List.length_cons, List.length_nil] at hl' h3
          refine ⟨by simp; omega, fun p hp => ?_⟩
          rw [hr p hp, getD_prefix ((a ++ [VG.Spec.MlKem.ofNat d1]).map Fin.val) [d2] (accepted rest)
            (accepted rest) p (by simp; omega)]
          simp [val_ofNat d1 h1]
      · obtain ⟨hl', hr⟩ := ih rest _ r (by omega) (by simp; omega) h
        simp only [List.length_append, List.length_cons, List.length_nil] at hl'
        refine ⟨by simp; omega, fun p hp => ?_⟩
        rw [hr p hp]
        simp [val_ofNat d1 h1]
      · have h3 : a.length < 256 := by omega
        simp only [h3, ite_true] at h
        obtain ⟨hl', hr⟩ := ih rest _ r (by omega) (by simp; omega) h
        simp only [List.length_append, List.length_cons, List.length_nil] at hl'
        refine ⟨by simp; omega, fun p hp => ?_⟩
        rw [hr p hp]
        simp [val_ofNat d2 h2]
      · obtain ⟨hl', hr⟩ := ih rest _ r (by omega) (by omega) h
        exact ⟨by simpa using hl', fun p hp => by rw [hr p hp]; simp⟩

/-- VG's `SampleNTT`, bounded by `iters`, is SymCrypt's when it finishes, and
then SymCrypt's loop finishes too. -/
theorem sampleNTT_vg (iters : ℕ) (B : 𝔹 34) (f : VG.Spec.MlKem.Poly)
    (h : VG.Spec.MlKem.sampleNTT iters B.toList = some f) :
    Halts B.toList ∧ f = ofSpec (SampleNTT B) := by
  unfold VG.Spec.MlKem.sampleNTT at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [VG.Spec.MlKem.xof, vgSha3.shake128_eq_vg] at ha
  obtain ⟨hl, hr⟩ := sampleLoop_spec _ _ [] a le_rfl (by simp) ha
  simp only [List.length_nil, Nat.zero_add, List.map_nil, List.nil_append] at hl hr
  refine ⟨⟨iters, hl⟩, ?_⟩
  apply Vector.ext
  intro p hp
  have hp : p < 256 := hp
  refine Eq.trans ?_ (sampleNTT_eq B iters hl p hp).symm
  rw [Vector.getElem_ofFn, ← natCast_val (a.getD p 0), hr p hp, List.getD_eq_getElem?_getD, getElem!_pos _ p (by simp only [acc]; omega),
    List.getElem?_eq_getElem (by omega)]
  rfl

theorem slice_toList {α : Type} {n : ℕ} (v : Vector α n) (off len : ℕ) (h : off + len ≤ n) :
    (slice v off len h).toList = (v.toList.drop off).take len := by
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp [slice, Vector.getElem_toList]

theorem sha3_256_congr' {n n' : ℕ} (B : 𝔹 n) (C : 𝔹 n') (h : B.toList = C.toList) :
    Spec.SHA3.sha3_256 B = Spec.SHA3.sha3_256 C := by
  have hn : n = n' := by rw [← B.length_toList, ← C.length_toList, h]
  subst hn
  rw [Vector.toList_inj.mp h]

theorem sha3_512_congr' {n n' : ℕ} (B : 𝔹 n) (C : 𝔹 n') (h : B.toList = C.toList) :
    Spec.SHA3.sha3_512 B = Spec.SHA3.sha3_512 C := by
  have hn : n = n' := by rw [← B.length_toList, ← C.length_toList, h]
  subst hn
  rw [Vector.toList_inj.mp h]

theorem shake256_congr' {n n' : ℕ} (B : 𝔹 n) (C : 𝔹 n') (h : B.toList = C.toList) (d : ℕ) :
    Spec.SHA3.shake256 B d = Spec.SHA3.shake256 C d := by
  have hn : n = n' := by rw [← B.length_toList, ← C.length_toList, h]
  subst hn
  rw [Vector.toList_inj.mp h]

theorem vappend_toList' {α : Type} {m n : ℕ} (a : Vector α m) (b : Vector α n) :
    (Vector.append a b).toList = a.toList ++ b.toList :=
  Vector.toList_append

/-- VG's `H` is FIPS 203's. -/
theorem H_vg {n : ℕ} (B : 𝔹 n) : VG.Spec.MlKem.H B.toList = (H B).toList := by
  rw [VG.Spec.MlKem.H, sha3_256_eq_vg, sha3_256_eq, H, sha3_256_congr' _ B (by simp [toB])]

/-- VG's `G` is FIPS 203's. -/
theorem G_vg {n : ℕ} (B : 𝔹 n) :
    VG.Spec.MlKem.G B.toList = ((G B).1.toList, (G B).2.toList) := by
  rw [VG.Spec.MlKem.G, sha3_512_eq_vg, sha3_512_eq, sha3_512_congr' _ B (by simp [toB]), G]
  generalize Spec.SHA3.sha3_512 B = o
  simp only [slice_toList, List.drop_zero]
  rw [List.take_of_length_le (l := o.toList.drop 32) (by simp)]

/-- VG's `J` is FIPS 203's. -/
theorem J_vg {n : ℕ} (B : 𝔹 n) : VG.Spec.MlKem.J B.toList = (J B).toList := by
  rw [VG.Spec.MlKem.J, vgSha3.shake256_eq_vg, shake256_eq, J, shake256_congr' _ B (by simp [toB])]

/-- VG's `PRF_η` is FIPS 203's. -/
theorem prf_vg (η : Η) (s : 𝔹 32) (b : Byte) :
    VG.Spec.MlKem.prf η.val s.toList b = (PRF η s b).toList := by
  rw [VG.Spec.MlKem.prf, vgSha3.shake256_eq_vg, shake256_eq, PRF,
    shake256_congr' _ (s ‖ #v[b]) (by rw [vappend_toList']; simp [toB])]

/-! ## The NTT -/

theorem zeta_eq : ∀ i < 128, VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 i = ζ ^ bitRev 7 i := by
  decide +kernel

theorem zeta_odd_eq : ∀ i < 128,
    VG.Spec.MlKem.ζ ^ (2 * VG.Spec.MlKem.bitRev7 i + 1) = ζ ^ (2 * bitRev 7 i + 1) := by
  decide +kernel

/-! ## The forward NTT -/

theorem ntt_inner (i len start j : ℕ) (hi : i < 128) (hlen : 0 < len) (hj : j ≤ len) (f : VG.Spec.MlKem.Poly) :
    forIn (m := Id) (List.range' (start + j) (len - j)) f (fun j (g : VG.Spec.MlKem.Poly) =>
      pure (ForInStep.yield
        ((Vector.set! g (j + len) (g[j]! - VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 i * g[j + len]!)).set! j
          ((Vector.set! g (j + len) (g[j]! - VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 i * g[j + len]!))[j]! +
            VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 i * g[j + len]!)))) =
      pure (ofSpec (nttLayerInner (toSpec f) i len start j)) := by
  rw [nttLayerInner_unfold]
  by_cases hlt : j < len
  · simp only [hlt, ite_true]
    rw [show len - j = (len - (j + 1)) + 1 by omega, List.range'_succ, List.forIn_cons]
    simp only [pure_bind]
    rw [show start + j + 1 = start + (j + 1) by omega,
      ntt_inner i len start (j + 1) hi hlen (by omega)]
    have hb : toSpec ((Vector.set! f (start + j + len) (f[start + j]! - VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 i *
        f[start + j + len]!)).set! (start + j) ((Vector.set! f (start + j + len) (f[start + j]! -
        VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 i * f[start + j + len]!))[start + j]! +
        VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 i * f[start + j + len]!)) =
        nttBangButterfly (ζ ^ bitRev 7 i) (toSpec f) (start + j) len := by
      rw [zeta_eq i hi]
      exact specForm_bang_eq_nttBangButterfly (ζ ^ bitRev 7 i) (toSpec f) (start + j) len hlen
    rw [hb]
    rfl
  · simp only [hlt, ite_false]
    rw [show len - j = 0 by omega]
    rfl
termination_by len - j

theorem ntt_layer (len : ℕ) (hlen : 0 < len) (K start i : ℕ) (hK : K * (2 * len) = 256 - start)
    (hs : start ≤ 256) (hi : i + K ≤ 128) (f : VG.Spec.MlKem.Poly) :
    forIn (m := Id) (List.range' start K (2 * len)) (f, i) (fun start (s : VG.Spec.MlKem.Poly × ℕ) => do
      let g ← forIn (List.range' start len) s.1 fun j (g : VG.Spec.MlKem.Poly) =>
        pure (ForInStep.yield
          ((Vector.set! g (j + len) (g[j]! - VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 s.2 * g[j + len]!)).set! j
            ((Vector.set! g (j + len) (g[j]! - VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 s.2 * g[j + len]!))[j]! +
              VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 s.2 * g[j + len]!)))
      pure (ForInStep.yield (g, s.2 + 1))) =
      pure (ofSpec (nttLayer (toSpec f) i len start hlen), i + K) := by
  induction K generalizing start i f with
  | zero =>
    rw [nttLayer_unfold]
    have : ¬ start < 256 := by simp at hK; omega
    simp [this]
    rfl
  | succ K ih =>
    rw [nttLayer_unfold]
    have h1 : start < 256 := by rw [Nat.add_mul] at hK; omega
    simp only [h1, ite_true]
    rw [List.range'_succ, List.forIn_cons]
    have hin := ntt_inner i len start 0 (by omega) hlen (Nat.zero_le _) f
    simp only [Nat.add_zero, Nat.sub_zero] at hin
    simp only [hin, pure_bind]
    rw [ih (start + 2 * len) (i + 1) (by rw [Nat.add_mul] at hK; omega) (by rw [Nat.add_mul] at hK; omega)
      (by omega)]
    rw [show i + 1 + K = i + (K + 1) by omega]
    rfl

/-! ## The inverse NTT -/

theorem intt_inner (i len start j : ℕ) (hi : i < 128) (hlen : 0 < len) (hj : j ≤ len) (f : VG.Spec.MlKem.Poly) :
    forIn (m := Id) (List.range' (start + j) (len - j)) f (fun j (g : VG.Spec.MlKem.Poly) =>
      pure (ForInStep.yield
        ((Vector.set! g j (g[j]! + g[j + len]!)).set! (j + len)
          (VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 i * ((Vector.set! g j (g[j]! + g[j + len]!))[j + len]! -
            g[j]!))))) =
      pure (ofSpec (invNttLayerInner (toSpec f) i len start j)) := by
  rw [invNttLayerInner_unfold]
  by_cases hlt : j < len
  · simp only [hlt, ite_true]
    rw [show len - j = (len - (j + 1)) + 1 by omega, List.range'_succ, List.forIn_cons]
    simp only [pure_bind]
    rw [show start + j + 1 = start + (j + 1) by omega,
      intt_inner i len start (j + 1) hi hlen (by omega)]
    have hb : toSpec ((Vector.set! f (start + j) (f[start + j]! + f[start + j + len]!)).set! (start + j + len)
        (VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 i * ((Vector.set! f (start + j)
          (f[start + j]! + f[start + j + len]!))[start + j + len]! - f[start + j]!))) =
        invNttBangButterfly (ζ ^ bitRev 7 i) (toSpec f) (start + j) len := by
      rw [zeta_eq i hi]
      exact specForm_bang_eq_invNttBangButterfly (ζ ^ bitRev 7 i) (toSpec f) (start + j) len hlen
    rw [hb]
    rfl
  · simp only [hlt, ite_false]
    rw [show len - j = 0 by omega]
    rfl
termination_by len - j

theorem intt_layer (len : ℕ) (hlen : 0 < len) (K start i : ℕ) (hK : K * (2 * len) = 256 - start)
    (hs : start ≤ 256) (hi : i < 128) (f : VG.Spec.MlKem.Poly) :
    forIn (m := Id) (List.range' start K (2 * len)) (f, i) (fun start (s : VG.Spec.MlKem.Poly × ℕ) => do
      let g ← forIn (List.range' start len) s.1 fun j (g : VG.Spec.MlKem.Poly) =>
        pure (ForInStep.yield
          ((Vector.set! g j (g[j]! + g[j + len]!)).set! (j + len)
            (VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 s.2 * ((Vector.set! g j (g[j]! + g[j + len]!))[j + len]! -
              g[j]!))))
      pure (ForInStep.yield (g, s.2 - 1))) =
      pure (ofSpec (invNttLayer (toSpec f) i len start hlen), i - K) := by
  induction K generalizing start i f with
  | zero =>
    rw [invNttLayer_unfold]
    have : ¬ start < 256 := by simp at hK; omega
    simp [this]
    rfl
  | succ K ih =>
    rw [invNttLayer_unfold]
    have h1 : start < 256 := by rw [Nat.add_mul] at hK; omega
    simp only [h1, ite_true]
    rw [List.range'_succ, List.forIn_cons]
    have hin := intt_inner i len start 0 hi hlen (Nat.zero_le _) f
    simp only [Nat.add_zero, Nat.sub_zero] at hin
    simp only [hin, pure_bind]
    rw [ih (start + 2 * len) (i - 1) (by rw [Nat.add_mul] at hK; omega) (by rw [Nat.add_mul] at hK; omega)
      (by omega)]
    rw [show i - 1 - K = i - (K + 1) by omega]
    rfl

/-! ## The whole transforms -/

/-- VG's NTT is SymCrypt's. -/
theorem ntt_vg (f : VG.Spec.MlKem.Poly) : toSpec (VG.Spec.MlKem.ntt f) = NTT (toSpec f) := by
  rw [← ntt_eq]
  unfold VG.Spec.MlKem.ntt
  simp only [Id.run, List.forIn_cons, List.forIn_nil, VG.Spec.MlKem.n]
  rw [ntt_layer 128 (by decide) (256 / (2 * 128)) 0 1 (by decide) (by decide) (by decide) f]
  simp only [pure_bind]
  rw [ntt_layer 64 (by decide) (256 / (2 * 64)) 0 (1 + 256 / (2 * 128)) (by decide) (by decide) (by decide) _]
  simp only [pure_bind]
  rw [ntt_layer 32 (by decide) (256 / (2 * 32)) 0 (1 + 256 / (2 * 128) + 256 / (2 * 64)) (by decide) (by decide)
    (by decide) _]
  simp only [pure_bind]
  rw [ntt_layer 16 (by decide) (256 / (2 * 16)) 0 (1 + 256 / (2 * 128) + 256 / (2 * 64) + 256 / (2 * 32))
    (by decide) (by decide) (by decide) _]
  simp only [pure_bind]
  rw [ntt_layer 8 (by decide) (256 / (2 * 8)) 0
    (1 + 256 / (2 * 128) + 256 / (2 * 64) + 256 / (2 * 32) + 256 / (2 * 16)) (by decide) (by decide) (by decide) _]
  simp only [pure_bind]
  rw [ntt_layer 4 (by decide) (256 / (2 * 4)) 0
    (1 + 256 / (2 * 128) + 256 / (2 * 64) + 256 / (2 * 32) + 256 / (2 * 16) + 256 / (2 * 8)) (by decide)
    (by decide) (by decide) _]
  simp only [pure_bind]
  rw [ntt_layer 2 (by decide) (256 / (2 * 2)) 0
    (1 + 256 / (2 * 128) + 256 / (2 * 64) + 256 / (2 * 32) + 256 / (2 * 16) + 256 / (2 * 8) + 256 / (2 * 4))
    (by decide) (by decide) (by decide) _]
  simp only [pure_bind]
  rfl

/-- VG's inverse NTT is SymCrypt's. -/
theorem nttInv_vg (f : VG.Spec.MlKem.Poly) : toSpec (VG.Spec.MlKem.nttInv f) = NTTInv (toSpec f) := by
  rw [invNtt_eq_ntt_inv]
  unfold VG.Spec.MlKem.nttInv
  simp only [Id.run, List.forIn_cons, List.forIn_nil, VG.Spec.MlKem.n]
  rw [intt_layer 2 (by decide) (256 / (2 * 2)) 0 127 (by decide) (by decide) (by decide) f]
  simp only [pure_bind]
  rw [intt_layer 4 (by decide) (256 / (2 * 4)) 0 (127 - 256 / (2 * 2)) (by decide) (by decide) (by decide) _]
  simp only [pure_bind]
  rw [intt_layer 8 (by decide) (256 / (2 * 8)) 0 (127 - 256 / (2 * 2) - 256 / (2 * 4)) (by decide) (by decide)
    (by decide) _]
  simp only [pure_bind]
  rw [intt_layer 16 (by decide) (256 / (2 * 16)) 0 (127 - 256 / (2 * 2) - 256 / (2 * 4) - 256 / (2 * 8))
    (by decide) (by decide) (by decide) _]
  simp only [pure_bind]
  rw [intt_layer 32 (by decide) (256 / (2 * 32)) 0
    (127 - 256 / (2 * 2) - 256 / (2 * 4) - 256 / (2 * 8) - 256 / (2 * 16)) (by decide) (by decide) (by decide) _]
  simp only [pure_bind]
  rw [intt_layer 64 (by decide) (256 / (2 * 64)) 0
    (127 - 256 / (2 * 2) - 256 / (2 * 4) - 256 / (2 * 8) - 256 / (2 * 16) - 256 / (2 * 32)) (by decide)
    (by decide) (by decide) _]
  simp only [pure_bind]
  rw [intt_layer 128 (by decide) (256 / (2 * 128)) 0
    (127 - 256 / (2 * 2) - 256 / (2 * 4) - 256 / (2 * 8) - 256 / (2 * 16) - 256 / (2 * 32) - 256 / (2 * 64))
    (by decide) (by decide) (by decide) _]
  simp only [pure_bind]
  rfl

/-- VG's `MultiplyNTTs` is SymCrypt's. -/
theorem multiplyNTTs_vg (f g : VG.Spec.MlKem.Poly) :
    toSpec (VG.Spec.MlKem.multiplyNTTs f g) = MultiplyNTTs (toSpec f) (toSpec g) := by
  rw [MultiplyNTTs_eq_ofFn]
  apply Vector.ext
  intro h hh
  show (VG.Spec.MlKem.multiplyNTTs f g)[h] = _
  unfold VG.Spec.MlKem.multiplyNTTs
  simp only [Vector.getElem_ofFn, VG.Spec.MlKem.baseCaseMultiply]
  rw [zeta_odd_eq (h / 2) (by omega)]
  unfold baseCaseMultiply0 baseCaseMultiply1
  split <;> rfl

end rind.spec.vgMlKem
