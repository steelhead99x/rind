module
public import Rind.MlKem
public import Rind.MlKemCoding
public import Rind.MlKemSample
public import Rind.VgSha3
public import VerifiedGarbage.Spec.MlKem
@[expose] public section

/-!
# pyca/verified-garbage's FIPS 203 is SymCrypt's

`Rind/<Arch>/VgMlKem.lean` restates VG's ML-KEM-768 contracts over VG's own
transcription of FIPS 203 (`Spec/MlKem.lean`, which `admin/import-vg-models`
vendors), and rind's ML-KEM theorems state SymCrypt's (`Rind.SymCrypt.MlKem`).
This proves VG's building blocks SymCrypt's, each on the bytes or
coefficients both read:

* the hashes and XOFs, `H`, `G`, `J`, `PRF`, and `XOF`, through rind's sponge
  (`Rind.Sha3`, `Rind.VgSha3`);
* `ByteEncode`, `ByteDecode`, `Compress`, and `Decompress`, bit by bit
  (`Rind.MlKemCoding`);
* `SamplePolyCBD`, coefficient by coefficient (`Rind.MlKemCoding`);
* `SampleNTT`: where VG's bounded loop finishes within `iters` iterations,
  it samples SymCrypt's polynomial, which reads the same candidates from
  SHAKE128 (`Rind.MlKemSample`);
* `NTT`, `NTT⁻¹`, and `MultiplyNTTs`, through the closed forms of
  `Rind.MlKem` and `Rind.SymCrypt.MlKemNtt`.

A VG polynomial is a `Vector (Fin 3329) 256` and SymCrypt's a
`Vector (ZMod 3329) 256`, the same type, whose arithmetic is the same.

At ML-KEM-768 it composes them into the algorithms: where VG's K-PKE and
internal algorithms finish, they compute SymCrypt's `K_PKE.KeyGen`,
`K_PKE.Encrypt`, `K_PKE.Decrypt`, `KeyGen_internal`, `Encaps_internal`, and
`Decaps_internal` (`kpkeKeyGen_eq` through `decapsInternal_eq`). Success also
witnesses that all nine unbounded samples finish, so if any diverges, VG
must report its bound and rind must take the fallback.
-/

namespace rind.spec.vgMlKem

open Spec Spec.MLKEM rind.spec rind.spec.mlkem
open scoped Spec.Notations

/-! ## Byte strings -/

theorem toB_apply {β : Type} (f : ∀ {n : ℕ}, 𝔹 n → β) {n : ℕ} (B : 𝔹 n) : f (toB B.toList) = f B := by
  obtain ⟨a, rfl⟩ := B
  rfl

theorem slice_toList {α : Type} {n : ℕ} (v : Vector α n) (off len : ℕ) (h : off + len ≤ n) :
    (slice v off len h).toList = (v.toList.drop off).take len := by
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_take, List.length_drop]; omega
  intro i h1 h2
  simp only [slice, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_take, List.getElem_drop]

theorem append_toList {α : Type} {n n' : ℕ} (v : Vector α n) (w : Vector α n') :
    (v ‖ w).toList = v.toList ++ w.toList := by
  obtain ⟨a, rfl⟩ := v
  obtain ⟨b, rfl⟩ := w
  simp [Vector.append]

theorem cast_toList {α : Type} {n n' : ℕ} (v : Vector α n) (h : n = n') :
    (v.cast h).toList = v.toList := by
  subst h; rfl

/-! ## The hashes and XOFs (§4.1) -/

theorem sha3_256_vec {n : ℕ} (s : 𝔹 n) : (SHA3.sha3_256 s).toList = sha3_256 s.toList := by
  rw [sha3_256_eq, toB_apply (fun B => (SHA3.sha3_256 B).toList) s]

theorem sha3_512_vec {n : ℕ} (s : 𝔹 n) : (SHA3.sha3_512 s).toList = sha3_512 s.toList := by
  rw [sha3_512_eq, toB_apply (fun B => (SHA3.sha3_512 B).toList) s]

theorem shake256_vec {n : ℕ} (s : 𝔹 n) (d : ℕ) : (SHA3.shake256 s d).toList = shake256 s.toList d := by
  rw [shake256_eq, toB_apply (fun B => (SHA3.shake256 B d).toList) s]

theorem vg_sha3_256 (M : List Byte) : VG.Spec.Sha3.sha3_256 M = sha3_256 M :=
  vgSha3.sponge_eq 136 (by decide) (by decide) _ M 32

theorem vg_sha3_512 (M : List Byte) : VG.Spec.Sha3.sha3_512 M = sha3_512 M :=
  vgSha3.sponge_eq 72 (by decide) (by decide) _ M 64

/-- `H`. -/
theorem H_eq {n : ℕ} (s : 𝔹 n) : VG.Spec.MlKem.H s.toList = (H s).toList := by
  rw [VG.Spec.MlKem.H, vg_sha3_256, H, sha3_256_vec]

/-- `J`. -/
theorem J_eq {n : ℕ} (s : 𝔹 n) : VG.Spec.MlKem.J s.toList = (J s).toList := by
  rw [VG.Spec.MlKem.J, vgSha3.shake256_eq_vg, J, shake256_vec]

/-- `G`, as its two halves. -/
theorem G_eq {n : ℕ} (s : 𝔹 n) :
    VG.Spec.MlKem.G s.toList = ((G s).1.toList, (G s).2.toList) := by
  have hl : (sha3_512 s.toList).length = 64 := by
    rw [← sha3_512_vec]; simp
  simp only [VG.Spec.MlKem.G, vg_sha3_512, G, slice_toList, ← sha3_512_vec]
  simp

/-- `PRF_η`. -/
theorem prf_eq (η : Η) (s : 𝔹 32) (b : Byte) :
    VG.Spec.MlKem.prf η s.toList b = (PRF η s b).toList := by
  rw [VG.Spec.MlKem.prf, vgSha3.shake256_eq_vg, PRF, shake256_vec, append_toList]
  rfl

/-- `XOF`'s first `ℓ` bytes. -/
theorem xof_eq (B : List Byte) (ℓ : ℕ) : VG.Spec.MlKem.xof B ℓ = shake128 B ℓ :=
  vgSha3.shake128_eq_vg B ℓ

/-! ## Bits (Algorithms 3 and 4) -/

/-- Bit `k` of a list of bytes, in FIPS 203's `BytesToBits` order. -/
def bitOf (v : List Byte) (k : ℕ) : Bool := (v.getD (k / 8) 0).toNat.testBit (k % 8)

theorem bitOf_toList {n : ℕ} (B : 𝔹 n) (k : ℕ) : bitOf B.toList k = bit B k := by
  unfold bitOf bit
  by_cases h : k / 8 < n
  · rw [List.getD_eq_getElem _ _ (by simpa using h), getElem!_pos B _ h, Vector.getElem_toList]
  · rw [List.getD_eq_default _ _ (by simpa using h), getElem!_neg B _ h]
    rfl

theorem bytesToBits_getD (v : List Byte) (k : ℕ) :
    (VG.Spec.MlKem.bytesToBits v).getD k false = bitOf v k := by
  unfold VG.Spec.MlKem.bytesToBits bitOf
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  induction v generalizing k with
  | nil => simp
  | cons c v ih =>
    rw [List.flatMap_cons]
    by_cases hk : k < 8
    · rw [List.getElem?_append_left (by simpa using hk)]
      simp [hk, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.one_and_eq_mod_two, Bool.beq_eq_decide_eq]
    · rw [List.getElem?_append_right (by simpa using hk)]
      simp only [List.length_map, List.length_range]
      rw [ih (k - 8)]
      have h1 : k / 8 = (k - 8) / 8 + 1 := by omega
      have h2 : k % 8 = (k - 8) % 8 := by omega
      rw [h1, h2]
      simp

theorem sum_bits_lt (b : ℕ → Bool) (m : ℕ) :
    ((List.range m).map fun j => (b j).toNat * 2 ^ j).sum < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, pow_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    cases b m <;> simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul] <;> omega

theorem testBit_sum_bits (b : ℕ → Bool) (m t : ℕ) :
    (((List.range m).map fun j => (b j).toNat * 2 ^ j).sum).testBit t = (decide (t < m) && b t) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hl := sum_bits_lt b m
    rw [add_comm, show (b m).toNat * 2 ^ m = 2 ^ m * (b m).toNat by ring,
      Nat.testBit_two_pow_mul_add _ hl]
    split_ifs with h
    · rw [ih t]; simp [h, show t < m + 1 by omega]
    · by_cases hm' : t = m
      · subst hm'; cases b t <;> simp
      · obtain ⟨s, hs⟩ : ∃ s, t - m = s + 1 := ⟨t - m - 1, by omega⟩
        rw [hs]
        cases b m <;> simp [Nat.testBit_succ, show ¬ t < m + 1 by omega]

theorem sum_bits_eq (b : ℕ → Bool) (m : ℕ) :
    ((List.range m).map fun j => (b j).toNat * 2 ^ j).sum = ∑ j : Fin m, (b j).toNat * 2 ^ j.val := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (b j).toNat * 2 ^ j)]
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem length_bitsToBytes (y : Array Bool) : (VG.Spec.MlKem.bitsToBytes y).length = y.size / 8 := by
  simp [VG.Spec.MlKem.bitsToBytes]

/-- Bit `k` of `BitsToBytes(y)` is `y`'s bit `k`, for `y` of whole bytes. -/
theorem bitsToBytes_bitOf (y : Array Bool) (k : ℕ) (hk : k < 8 * (y.size / 8)) :
    bitOf (VG.Spec.MlKem.bitsToBytes y) k = y.getD k false := by
  unfold bitOf VG.Spec.MlKem.bitsToBytes
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sum_bits_lt (fun j => y.getD (8 * (k / 8) + j) false) 8),
    testBit_sum_bits (fun j => y.getD (8 * (k / 8) + j) false) 8 (k % 8)]
  simp [Nat.mod_lt k (by norm_num : 0 < 8), show 8 * (k / 8) + k % 8 = k by omega]

/-- Byte strings with the same bits are equal. -/
theorem eq_of_bitOf (u v : List Byte) (hl : u.length = v.length)
    (h : ∀ k < 8 * u.length, bitOf u k = bitOf v k) : u = v := by
  apply List.ext_getElem hl
  intro i hu hv
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have := h (8 * i + t) (by omega)
  simp only [bitOf, show (8 * i + t) / 8 = i by omega, show (8 * i + t) % 8 = t by omega,
    List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv, BitVec.testBit_toNat] at this
  exact this

/-- VG's `x mod q` is the cast. -/
theorem ofNat_eq (x : ℕ) : VG.Spec.MlKem.ofNat x = (x : Zq) := by
  simp only [VG.Spec.MlKem.ofNat]
  rfl

/-! ## `ByteEncode`, `ByteDecode`, `Compress`, and `Decompress` (§4.2.1) -/

theorem flatMap_bits_getD (ws : List ℕ) (c k : ℕ) (hc : 0 < c) :
    (ws.flatMap fun a => (List.range c).map fun j => decide (a / 2 ^ j % 2 = 1)).getD k false =
      (decide (k / c < ws.length) && (ws.getD (k / c) 0).testBit (k % c)) := by
  induction ws generalizing k with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons]
    have hlen : ((List.range c).map fun j => decide (w / 2 ^ j % 2 = 1)).length = c := by simp
    by_cases hk : k < c
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; exact hk)]
      simp [hk, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.one_and_eq_mod_two, Bool.beq_eq_decide_eq]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen,
        ← List.getD_eq_getElem?_getD, ih (k - c)]
      have h1 : k / c = (k - c) / c + 1 := by
        rw [← Nat.add_div_right _ hc, Nat.sub_add_cancel (by omega)]
      have h2 : k % c = (k - c) % c := by
        rw [← Nat.add_mod_right (k - c) c, Nat.sub_add_cancel (by omega)]
      rw [h1, h2]
      simp

theorem length_byteEncode (d : ℕ) (F : Vector ℕ 256) :
    (VG.Spec.MlKem.byteEncode d F).length = 32 * d := by
  rw [VG.Spec.MlKem.byteEncode, length_bitsToBytes, List.size_toArray, List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
    Vector.length_toList, smul_eq_mul, VG.Spec.MlKem.n]
  omega

/-- Bit `k` of VG's `ByteEncode_d(F)` is bit `k % d` of coefficient `k / d`. -/
theorem byteEncode_bitOf (d : ℕ) (hd : 0 < d) (F : Vector ℕ 256) (k : ℕ) (hk : k < 256 * d) :
    bitOf (VG.Spec.MlKem.byteEncode d F) k = (F[k / d]!).testBit (k % d) := by
  have hkc : k / d < 256 := by rw [Nat.div_lt_iff_lt_mul hd]; linarith
  unfold VG.Spec.MlKem.byteEncode
  rw [bitsToBytes_bitOf _ _ (by
      rw [List.size_toArray, List.length_flatMap]
      simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
        Vector.length_toList, smul_eq_mul, VG.Spec.MlKem.n]
      omega),
    Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
    flatMap_bits_getD _ _ _ hd]
  simp only [Vector.length_toList, hkc, decide_true, Bool.true_and]
  rw [List.getD_eq_getElem _ _ (by simpa using hkc), Vector.getElem_toList, getElem!_pos F _ hkc]

/-- VG's `ByteEncode_d` of the values of `F'`'s coefficients is SymCrypt's of `F'`. -/
theorem byteEncode_eq (d : ℕ) (h : 1 ≤ d ∧ d ≤ 12) (F' : Polynomial (m d)) (F : Vector ℕ 256)
    (hF : ∀ i < 256, F[i]! = (F'[i]!).val) :
    VG.Spec.MlKem.byteEncode d F = (ByteEncode d F' h).toList := by
  apply eq_of_bitOf _ _ (by rw [length_byteEncode]; simp)
  intro k hk
  rw [length_byteEncode] at hk
  have hkc : k / d < 256 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
  rw [byteEncode_bitOf d (by omega) F k (by omega), bitOf_toList, ByteEncode_bit F' h k (by omega),
    hF _ hkc]

theorem byteDecode_getElem (d : ℕ) (B : List Byte) (i : ℕ) (hi : i < 256) :
    (VG.Spec.MlKem.byteDecode d B)[i] =
      (∑ j : Fin d, (bitOf B (i * d + j)).toNat * 2 ^ j.val) % (if d < 12 then 2 ^ d else q) := by
  simp only [VG.Spec.MlKem.byteDecode, Vector.getElem_ofFn, bytesToBits_getD]
  rw [sum_bits_eq (fun j => bitOf B (i * d + j)) d]

/-- `ByteDecode₁₂`. -/
theorem decode12_eq (B : 𝔹 384) :
    VG.Spec.MlKem.decode12 B.toList = ByteDecode (d := 12) B := by
  apply Vector.ext
  intro i hi
  have h := ByteDecode_get (d := 12) B (by decide) i hi
  rw [getElem!_pos _ i hi] at h
  refine Eq.trans ?_ h.symm
  simp only [VG.Spec.MlKem.decode12, Vector.getElem_map, byteDecode_getElem 12 _ i hi, bitOf_toList,
    ofNat_eq]
  change (((∑ j : Fin 12, (bit B (i * 12 + j)).toNat * 2 ^ j.val) % 3329 : ℕ) : ZMod 3329) =
    ((∑ j : Fin 12, (bit B (i * 12 + j)).toNat * 2 ^ j.val : ℕ) : ZMod 3329)
  rw [ZMod.natCast_mod]

theorem m_of_lt {d : ℕ} (h : d < 12) : m d = 2 ^ d := ite_eq_left_iff.mpr fun h' => absurd h h'

/-- `ByteEncode_d(Compress_d(f))`, for `d < 12`. -/
theorem compressEncode_eq (d : ℕ) (h : 1 ≤ d ∧ d < 12) (f : Polynomial) :
    VG.Spec.MlKem.compressEncode d f = (ByteEncode d (Polynomial.Compress d f h) (by omega)).toList := by
  apply byteEncode_eq
  intro i hi
  rw [getElem!_pos _ i hi, getElem!_pos _ i hi]
  simp only [Vector.getElem_map, Polynomial.Compress, Compress_val d _ h, ZMod.val_natCast, m_of_lt h.2]
  exact Vector.getElem_map (VG.Spec.MlKem.compress d) hi

/-- `Decompress_d(ByteDecode_d(B))`, for `d < 12`. -/
theorem decodeDecompress_eq (d : ℕ) (h : 1 ≤ d ∧ d < 12) (B : 𝔹 (32 * d)) :
    VG.Spec.MlKem.decodeDecompress d B.toList = Polynomial.Decompress d (ByteDecode B (by omega)) h := by
  apply Vector.ext
  intro i hi
  have hb := ByteDecode_get B (by omega) i hi
  rw [getElem!_pos _ i hi] at hb
  unfold VG.Spec.MlKem.decodeDecompress Polynomial.Decompress
  refine (Vector.getElem_map (VG.Spec.MlKem.decompress d) hi).trans
    (Eq.trans ?_ (Vector.getElem_map (fun y => Decompress d y h) hi).symm)
  refine Eq.trans ?_ (congrArg (fun y => Decompress d y h) hb).symm
  rw [byteDecode_getElem d _ i hi, ite_eq_left_iff.mpr (fun h' => absurd h.2 h')]
  simp only [bitOf_toList, VG.Spec.MlKem.decompress, VG.Spec.MlKem.roundDiv, ofNat_eq,
    Decompress_val d _ h, ZMod.val_natCast, m_of_lt h.2]
  generalize (∑ j : Fin d, (bit B (i * d + j)).toNat * 2 ^ j.val) % 2 ^ d = y
  have key : (2 * (q * y) + 2 ^ d) / (2 * 2 ^ d) = (q * y + 2 ^ (d - 1)) / 2 ^ d := by
    obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ,
      show 2 * (q * y) + 2 ^ c * 2 = 2 * (q * y + 2 ^ c) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  exact congrArg (fun x : ℕ => (x : Zq)) key

/-- `ByteEncode₁₂`. -/
theorem encode12_eq (f : Polynomial) : VG.Spec.MlKem.encode12 f = (ByteEncode 12 f (by omega)).toList := by
  apply byteEncode_eq
  intro i hi
  rw [getElem!_pos _ i hi, getElem!_pos _ i hi]
  exact Vector.getElem_map Fin.val hi

/-! ## `SamplePolyCBD` (§4.2.2) -/

theorem sum_range_eq_fin (b : ℕ → ℕ) (m : ℕ) : ((List.range m).map b).sum = ∑ j : Fin m, b j := by
  rw [Fin.sum_univ_eq_sum_range b]
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- `SamplePolyCBD_η`. -/
theorem samplePolyCBD_eq (η : Η) (B : 𝔹 (64 * η)) :
    VG.Spec.MlKem.samplePolyCBD η B.toList = SamplePolyCBD B := by
  apply Vector.ext
  intro i hi
  have hb := SamplePolyCBD_get B i hi
  rw [getElem!_pos _ i hi] at hb
  refine Eq.trans ?_ hb.symm
  simp only [VG.Spec.MlKem.samplePolyCBD, Vector.getElem_ofFn, bytesToBits_getD, bitOf_toList, ofNat_eq,
    sum_range_eq_fin]
  rfl

/-! ## The NTT's base multiplication (§4.3.1) -/

theorem bitRev7_eq : ∀ i < 128, VG.Spec.MlKem.bitRev7 i = bitRev 7 i := by decide

/-- A VG polynomial and a SymCrypt one with the same coefficients are equal,
each read at its own type. -/
theorem poly_ext (a : VG.Spec.MlKem.Poly) (b : Polynomial)
    (h : ∀ i (hi : i < 256), (a[i]'hi : Fin 3329).val = (b[i]'hi : ZMod 3329).val) : a = b := by
  apply Vector.ext
  intro i hi
  exact Fin.ext (h i hi)

theorem vg_getElem! (a : VG.Spec.MlKem.Poly) (i : ℕ) (hi : i < 256) : a[i]! = a[i] :=
  getElem!_pos a i hi

theorem val_congr {x : Fin 3329} {y : ZMod 3329} (h : x = y) : x.val = y.val := by
  subst h; rfl

/-- `MultiplyNTTs`. -/
theorem multiplyNTTs_eq (f g : Polynomial) : VG.Spec.MlKem.multiplyNTTs f g = MultiplyNTTs f g := by
  rw [Symcrust.Properties.MLKEM.Ntt.MultiplyNTTs_eq_ofFn]
  apply poly_ext
  intro h hh
  simp only [VG.Spec.MlKem.multiplyNTTs, Vector.getElem_ofFn, VG.Spec.MlKem.baseCaseMultiply,
    Symcrust.Properties.MLKEM.Ntt.baseCaseMultiply0, Symcrust.Properties.MLKEM.Ntt.baseCaseMultiply1,
    bitRev7_eq (h / 2) (by omega)]
  have h1 : 2 * (h / 2) < 256 := by omega
  have h2 : 2 * (h / 2) + 1 < 256 := by omega
  simp only [getElem!_pos f (2 * (h / 2)) h1, getElem!_pos g (2 * (h / 2)) h1,
    getElem!_pos f (2 * (h / 2) + 1) h2, getElem!_pos g (2 * (h / 2) + 1) h2,
    vg_getElem! f _ h1, vg_getElem! g _ h1, vg_getElem! f _ h2, vg_getElem! g _ h2]
  apply val_congr
  split <;> rfl

/-- Coordinate-wise addition. -/
theorem add_eq (f g : Polynomial) : VG.Spec.MlKem.add f g = f + g := rfl

/-- Coordinate-wise subtraction. -/
theorem sub_eq (f g : Polynomial) : VG.Spec.MlKem.sub f g = f - g := rfl

/-! ## The NTT (§4.3)

VG's Algorithm 9 is three nested loops over lists, with the twiddle index
`i` in the loop's state; `Symcrust.Properties.MLKEM.Ntt.ntt` is the same
layers as recursions, which `ntt_eq` proves SymCrypt's `NTT`. Each of VG's
butterflies writes `f[j + len]` before `f[j]`, the recursion the other way,
at distinct indices. -/

section Ntt

open Symcrust.Properties.MLKEM.Ntt

/-- VG's butterfly at `j`, with twiddle factor `z`. -/
def bflyVG (z : Zq) (len : ℕ) (b : Polynomial) (j : ℕ) : Polynomial :=
  (Vector.set! b (j + len) (b[j]! - z * b[j + len]!)).set! j
    ((Vector.set! b (j + len) (b[j]! - z * b[j + len]!))[j]! + z * b[j + len]!)

/-- VG's loop over one block's butterflies. -/
def innerVG (z : Zq) (len start : ℕ) (f : Polynomial) : Polynomial :=
  (List.range' start len).foldl (bflyVG z len) f

/-- VG's loop over one layer's blocks, with the twiddle index. -/
def layerVG (len : ℕ) (b : Polynomial × ℕ) : Polynomial × ℕ :=
  let L := (List.range' 0 (VG.Spec.MlKem.n / (2 * len)) (2 * len)).foldl
    (fun b s => (innerVG (VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 b.2) len s b.1, b.2 + 1)) (b.1, b.2)
  (L.1, L.2)

theorem bflyVG_eq (z : Zq) (len s : ℕ) (f : Polynomial) (hlen : 0 < len) (hs : s + len < 256) :
    bflyVG z len f s = (f.set! s (f[s]! + f[s + len]! * z)).set! (s + len) (f[s]! - f[s + len]! * z) := by
  unfold bflyVG
  rw [get_set! _ _ _ _ (by omega), if_neg (show ¬ _ by omega), Vector.set!_comm _ _ _ _ _ (by omega)]
  rw [mul_comm z]

theorem innerVG_eq (i len start : ℕ) (hlen : 0 < len) (hs : start + 2 * len ≤ 256) :
    ∀ n j (f : Polynomial), len - j = n → j ≤ len →
      (List.range' (start + j) (len - j)).foldl (bflyVG (ζ ^ bitRev 7 i) len) f =
        nttLayerInner f i len start j := by
  intro n
  induction n with
  | zero =>
    intro j f hn _
    rw [hn, nttLayerInner, if_neg (show ¬ _ by omega)]
    rfl
  | succ n ih =>
    intro j f hn hj
    rw [hn, List.range'_succ, List.foldl_cons, nttLayerInner, if_pos (by omega)]
    simp only
    rw [bflyVG_eq _ _ _ _ hlen (by omega), show start + j + 1 = start + (j + 1) by omega]
    have := ih (j + 1) ((f.set! (start + j) (f[start + j]! + f[start + j + len]! * ζ ^ bitRev 7 i)).set!
      (start + j + len) (f[start + j]! - f[start + j + len]! * ζ ^ bitRev 7 i)) (by omega) (by omega)
    rwa [show len - (j + 1) = n by omega] at this

theorem layerVG_fold (len i : ℕ) (hlen : 0 < len) (M : ℕ) (hM : 2 * len * M = 256) (hi : i + M ≤ 128) :
    ∀ c k (f : Polynomial), M - k = c → k ≤ M →
      (List.range' (2 * len * k) (M - k) (2 * len)).foldl
        (fun b s => (innerVG (VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 b.2) len s b.1, b.2 + 1))
        (f, i + k) = (nttLayer f (i + k) len (2 * len * k) hlen, i + M) := by
  intro c
  induction c with
  | zero =>
    intro k f hc hk
    rw [hc, nttLayer, if_neg (by
      have : M ≤ k := by omega
      have := Nat.mul_le_mul_left (2 * len) this
      omega)]
    simp only [List.range'_zero, List.foldl_nil]
    congr 1; omega
  | succ c ih =>
    intro k f hc hk
    rw [hc, List.range'_succ, List.foldl_cons, nttLayer, if_pos (by
      have : k + 1 ≤ M := by omega
      have := Nat.mul_le_mul_left (2 * len) this
      rw [Nat.mul_add] at this
      omega)]
    simp only
    have hb : VG.Spec.MlKem.bitRev7 (i + k) = bitRev 7 (i + k) := bitRev7_eq _ (by omega)
    rw [hb]
    have hin : innerVG (ζ ^ bitRev 7 (i + k)) len (2 * len * k) f =
        nttLayerInner f (i + k) len (2 * len * k) 0 := by
      have := innerVG_eq (i + k) len (2 * len * k) hlen (by
        have : k + 1 ≤ M := by omega
        have := Nat.mul_le_mul_left (2 * len) this
        rw [Nat.mul_add] at this
        omega) len 0 f (by omega) (by omega)
      unfold innerVG
      simpa using this
    have e : (ζ ^ bitRev 7 (i + k) : Zq) = VG.Spec.MlKem.ζ ^ bitRev 7 (i + k) := rfl
    rw [← e, hin, show i + k + 1 = i + (k + 1) by omega,
      show 2 * len * k + 2 * len = 2 * len * (k + 1) by ring]
    have := ih (k + 1) (nttLayerInner f (i + k) len (2 * len * k) 0) (by omega) (by omega)
    rwa [show M - (k + 1) = c by omega] at this

theorem layerVG_eq (len i : ℕ) (hlen : 0 < len) (M : ℕ) (hM : 2 * len * M = 256) (hi : i + M ≤ 128)
    (f : Polynomial) : layerVG len (f, i) = (nttLayer f i len 0 hlen, i + M) := by
  unfold layerVG
  have hM' : VG.Spec.MlKem.n / (2 * len) = M := by
    show 256 / (2 * len) = M
    rw [← hM, Nat.mul_div_cancel_left _ (by omega)]
  have := layerVG_fold len i hlen M hM hi M 0 f (by omega) (by omega)
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero] at this
  simp only [hM', this]

/-- `NTT`. -/
theorem ntt_eq (f : Polynomial) : VG.Spec.MlKem.ntt f = NTT f := by
  rw [← Symcrust.Properties.MLKEM.Ntt.ntt_eq]
  unfold VG.Spec.MlKem.ntt
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind, bind_pure]
  show (List.foldl (fun b a => layerVG a b) (f, 1) [128, 64, 32, 16, 8, 4, 2]).1 = _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [layerVG_eq 128 1 (by omega) 1 (by omega) (by omega), layerVG_eq 64 2 (by omega) 2 (by omega) (by omega),
    layerVG_eq 32 4 (by omega) 4 (by omega) (by omega), layerVG_eq 16 8 (by omega) 8 (by omega) (by omega),
    layerVG_eq 8 16 (by omega) 16 (by omega) (by omega), layerVG_eq 4 32 (by omega) 32 (by omega) (by omega),
    layerVG_eq 2 64 (by omega) 64 (by omega) (by omega)]
  rfl

/-- VG's inverse butterfly at `j`, with twiddle factor `z`. -/
def ibflyVG (z : Zq) (len : ℕ) (b : Polynomial) (j : ℕ) : Polynomial :=
  (Vector.set! b j (b[j]! + b[j + len]!)).set! (j + len)
    (z * ((Vector.set! b j (b[j]! + b[j + len]!))[j + len]! - b[j]!))

/-- VG's loop over one block's inverse butterflies. -/
def iinnerVG (z : Zq) (len start : ℕ) (f : Polynomial) : Polynomial :=
  (List.range' start len).foldl (ibflyVG z len) f

/-- VG's loop over one inverse layer's blocks, with the twiddle index. -/
def ilayerVG (len : ℕ) (b : Polynomial × ℕ) : Polynomial × ℕ :=
  let L := (List.range' 0 (VG.Spec.MlKem.n / (2 * len)) (2 * len)).foldl
    (fun b s => (iinnerVG (VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 b.2) len s b.1, b.2 - 1)) (b.1, b.2)
  (L.1, L.2)

theorem ibflyVG_eq (z : Zq) (len s : ℕ) (f : Polynomial) (hlen : 0 < len) (hs : s + len < 256) :
    ibflyVG z len f s = (f.set! s (f[s]! + f[s + len]!)).set! (s + len) (z * (f[s + len]! - f[s]!)) := by
  unfold ibflyVG
  rw [get_set! _ _ _ _ (by omega), if_neg (show ¬ _ by omega)]

theorem iinnerVG_eq (i len start : ℕ) (hlen : 0 < len) (hs : start + 2 * len ≤ 256) :
    ∀ n j (f : Polynomial), len - j = n → j ≤ len →
      (List.range' (start + j) (len - j)).foldl (ibflyVG (ζ ^ bitRev 7 i) len) f =
        invNttLayerInner f i len start j := by
  intro n
  induction n with
  | zero =>
    intro j f hn _
    rw [hn, invNttLayerInner, if_neg (show ¬ _ by omega)]
    rfl
  | succ n ih =>
    intro j f hn hj
    rw [hn, List.range'_succ, List.foldl_cons, invNttLayerInner, if_pos (by omega)]
    simp only
    rw [ibflyVG_eq _ _ _ _ hlen (by omega), show start + j + 1 = start + (j + 1) by omega]
    have := ih (j + 1) ((f.set! (start + j) (f[start + j]! + f[start + j + len]!)).set!
      (start + j + len) (ζ ^ bitRev 7 i * (f[start + j + len]! - f[start + j]!))) (by omega) (by omega)
    rwa [show len - (j + 1) = n by omega] at this

theorem ilayerVG_fold (len i : ℕ) (hlen : 0 < len) (M : ℕ) (hM : 2 * len * M = 256) (hi : i < 128)
    (hiM : M ≤ i + 1) :
    ∀ c k (f : Polynomial), M - k = c → k ≤ M →
      (List.range' (2 * len * k) (M - k) (2 * len)).foldl
        (fun b s => (iinnerVG (VG.Spec.MlKem.ζ ^ VG.Spec.MlKem.bitRev7 b.2) len s b.1, b.2 - 1))
        (f, i - k) = (invNttLayer f (i - k) len (2 * len * k) hlen, i - M) := by
  intro c
  induction c with
  | zero =>
    intro k f hc hk
    rw [hc, invNttLayer, if_neg (show ¬ _ by
      have : M ≤ k := by omega
      have := Nat.mul_le_mul_left (2 * len) this
      omega)]
    simp only [List.range'_zero, List.foldl_nil]
    congr 1; omega
  | succ c ih =>
    intro k f hc hk
    rw [hc, List.range'_succ, List.foldl_cons, invNttLayer, if_pos (by
      have : k + 1 ≤ M := by omega
      have := Nat.mul_le_mul_left (2 * len) this
      rw [Nat.mul_add] at this
      omega)]
    simp only
    have hb : VG.Spec.MlKem.bitRev7 (i - k) = bitRev 7 (i - k) := bitRev7_eq _ (by omega)
    rw [hb]
    have hin : iinnerVG (ζ ^ bitRev 7 (i - k)) len (2 * len * k) f =
        invNttLayerInner f (i - k) len (2 * len * k) 0 := by
      have := iinnerVG_eq (i - k) len (2 * len * k) hlen (by
        have : k + 1 ≤ M := by omega
        have := Nat.mul_le_mul_left (2 * len) this
        rw [Nat.mul_add] at this
        omega) len 0 f (by omega) (by omega)
      unfold iinnerVG
      simpa using this
    have e : (ζ ^ bitRev 7 (i - k) : Zq) = VG.Spec.MlKem.ζ ^ bitRev 7 (i - k) := rfl
    rw [← e, hin, show i - k - 1 = i - (k + 1) by omega,
      show 2 * len * k + 2 * len = 2 * len * (k + 1) by ring]
    have := ih (k + 1) (invNttLayerInner f (i - k) len (2 * len * k) 0) (by omega) (by omega)
    rwa [show M - (k + 1) = c by omega] at this

theorem ilayerVG_eq (len i : ℕ) (hlen : 0 < len) (M : ℕ) (hM : 2 * len * M = 256) (hi : i < 128)
    (hiM : M ≤ i + 1) (f : Polynomial) : ilayerVG len (f, i) = (invNttLayer f i len 0 hlen, i - M) := by
  unfold ilayerVG
  have hM' : VG.Spec.MlKem.n / (2 * len) = M := by
    show 256 / (2 * len) = M
    rw [← hM, Nat.mul_div_cancel_left _ (by omega)]
  have := ilayerVG_fold len i hlen M hM hi hiM M 0 f (by omega) (by omega)
  simp only [Nat.mul_zero, Nat.sub_zero] at this
  simp only [hM', this]

/-- `NTT⁻¹`. -/
theorem nttInv_eq (f : Polynomial) : VG.Spec.MlKem.nttInv f = NTTInv f := by
  rw [invNtt_eq_ntt_inv]
  unfold VG.Spec.MlKem.nttInv
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind, bind_pure]
  show Vector.map (fun x : Zq => x * (3303 : Zq))
    (List.foldl (fun b a => ilayerVG a b) (f, 127) [2, 4, 8, 16, 32, 64, 128]).1 = _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [ilayerVG_eq 2 127 (by omega) 64 (by omega) (by omega) (by omega),
    ilayerVG_eq 4 63 (by omega) 32 (by omega) (by omega) (by omega),
    ilayerVG_eq 8 31 (by omega) 16 (by omega) (by omega) (by omega),
    ilayerVG_eq 16 15 (by omega) 8 (by omega) (by omega) (by omega),
    ilayerVG_eq 32 7 (by omega) 4 (by omega) (by omega) (by omega),
    ilayerVG_eq 64 3 (by omega) 2 (by omega) (by omega) (by omega),
    ilayerVG_eq 128 1 (by omega) 1 (by omega) (by omega) (by omega)]
  rfl

end Ntt

/-! ## `SampleNTT` (§4.2.2)

VG's loop takes the candidates below `q` from each three bytes of the XOF's
output in turn, as `Rind.MlKemSample`'s `accepted` lists them, until it has
256. -/

theorem keep_eq (c0 c1 c2 : Byte) :
    keep c0 c1 c2 =
      (if c0.toNat + 256 * (c1.toNat % 16) < q then [c0.toNat + 256 * (c1.toNat % 16)] else []) ++
        (if c1.toNat / 16 + 16 * c2.toNat < q then [c1.toNat / 16 + 16 * c2.toNat] else []) := rfl

theorem sampleLoop_spec : ∀ (out : List Byte) (a r : List VG.Spec.MlKem.Zq), a.length ≤ 256 →
    VG.Spec.MlKem.sampleLoop a out = some r →
      r = (a ++ (accepted out).map VG.Spec.MlKem.ofNat).take 256 ∧ 256 ≤ a.length + (accepted out).length
  | out, a, r, ha, h => by
    by_cases hl : a.length = 256
    · rw [VG.Spec.MlKem.sampleLoop.eq_def] at h
      rw [if_pos hl] at h
      cases h
      refine ⟨?_, by omega⟩
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · match out with
      | [] | [_] | [_, _] =>
        rw [VG.Spec.MlKem.sampleLoop.eq_def] at h
        rw [if_neg hl] at h
        simp at h
      | c0 :: c1 :: c2 :: out =>
        rw [VG.Spec.MlKem.sampleLoop.eq_def] at h
        rw [if_neg hl] at h
        simp only [accepted, keep_eq, List.map_append, List.length_append]
        simp only [VG.Spec.MlKem.q, VG.Spec.MlKem.n] at h ⊢
        generalize BitVec.toNat c0 + 256 * (BitVec.toNat c1 % 16) = x1 at h ⊢
        generalize BitVec.toNat c1 / 16 + 16 * BitVec.toNat c2 = x2 at h ⊢
        by_cases h1 : x1 < 3329 <;> by_cases h2 : x2 < 3329
        · by_cases h3 : a.length + 1 < 256
          · simp only [h1, h2, h3, if_true, and_self, List.length_append, List.length_cons,
              List.length_nil] at h ⊢
            obtain ⟨ih1, ih2⟩ := sampleLoop_spec out _ r (by simp; omega) h
            simp only [List.length_append, List.length_cons, List.length_nil] at ih2
            refine ⟨?_, by omega⟩
            rw [ih1]; simp
          · simp only [h1, h2, h3, if_true, and_false, if_false, List.length_append, List.length_cons,
              List.length_nil] at h ⊢
            obtain ⟨ih1, ih2⟩ := sampleLoop_spec out _ r (by simp; omega) h
            simp only [List.length_append, List.length_cons, List.length_nil] at ih2
            refine ⟨?_, by omega⟩
            rw [ih1, List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]
            rw [show a ++ (List.map VG.Spec.MlKem.ofNat [x1] ++ List.map VG.Spec.MlKem.ofNat [x2] ++
                List.map VG.Spec.MlKem.ofNat (accepted out)) =
                (a ++ [VG.Spec.MlKem.ofNat x1]) ++ (VG.Spec.MlKem.ofNat x2 :: List.map VG.Spec.MlKem.ofNat (accepted out))
                by simp, List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]
        · simp only [h1, h2, if_true, false_and, if_false, List.length_append, List.length_cons,
            List.length_nil] at h ⊢
          obtain ⟨ih1, ih2⟩ := sampleLoop_spec out _ r (by simp; omega) h
          simp only [List.length_append, List.length_cons, List.length_nil] at ih2
          refine ⟨?_, by omega⟩
          rw [ih1]; simp
        · simp only [h1, h2, if_true, if_false, true_and, List.length_append, List.length_cons,
            List.length_nil] at h ⊢
          rw [if_pos (by omega)] at h
          obtain ⟨ih1, ih2⟩ := sampleLoop_spec out _ r (by simp; omega) h
          simp only [List.length_append, List.length_cons, List.length_nil] at ih2
          refine ⟨?_, by omega⟩
          rw [ih1]; simp
        · simp only [h1, h2, if_false, false_and, List.length_append, List.length_nil] at h ⊢
          obtain ⟨ih1, ih2⟩ := sampleLoop_spec out _ r (by omega) h
          exact ⟨by rw [ih1]; simp, by omega⟩

/-- A successful bounded sample witnesses termination of the unbounded one. -/
theorem sampleNTT_halts {iters : ℕ} {B : List Byte} {a : VG.Spec.MlKem.Poly}
    (h : VG.Spec.MlKem.sampleNTT iters B = some a) : Halts B := by
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp h
  rw [xof_eq] at hr
  exact ⟨iters, by simpa only [List.length_nil, Nat.zero_add] using
    (sampleLoop_spec _ [] r (by simp) hr).2⟩

/-- `SampleNTT`: where VG's loop finishes within `iters` iterations, it
samples SymCrypt's polynomial. -/
theorem sampleNTT_eq (iters : ℕ) (B : 𝔹 34) (a : VG.Spec.MlKem.Poly)
    (h : VG.Spec.MlKem.sampleNTT iters B.toList = some a) : SampleNTT B = a := by
  unfold VG.Spec.MlKem.sampleNTT at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  rw [xof_eq] at hr
  obtain ⟨h1, h2⟩ := sampleLoop_spec _ [] r (by simp) hr
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at h1 h2
  refine (poly_ext _ (SampleNTT B) fun p hp => ?_).symm
  rw [rind.spec.mlkem.sampleNTT_eq B iters h2 p hp]
  simp only [Vector.getElem_ofFn, h1, acc]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, List.getElem_map,
    getElem!_pos _ p (by omega), ofNat_eq]
  rfl

/-! ## SymCrypt's loops at `k = 3`

As `Rind/<Arch>/MlKemEncrypt.lean` unrolls them: `update`'s and `set`'s
bounds proofs mention the loop state, so they become proof-free forms
before the loops unroll. -/

section Loops

theorem toList3 {α : Type} (v : Vector α 3) : v.toList = [v[0], v[1], v[2]] := by
  obtain ⟨⟨l⟩, hl⟩ := v
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp at hl
  rfl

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

theorem size768 : (((k .ML_KEM_768 : K) : ℕ) - 0 + 1 - 1) / 1 = 3 := rfl

theorem hmul_eq {kk : K} (M : PolyMatrix q kk) (v : PolyVector q kk) :
    @HMul.hMul _ _ _ (@instHMulPolyMatrixQPolyVector kk) M v = PolyMatrix.MulVectorNTT M v := rfl

theorem mulVec3 (M : PolyMatrix q (k .ML_KEM_768)) (v : PolyVector q (k .ML_KEM_768)) (i : ℕ) (hi : i < 3) :
    (PolyMatrix.MulVectorNTT M v)[i] =
      MultiplyNTTs (M ⟨i, hi⟩ 0) v[0] + MultiplyNTTs (M ⟨i, hi⟩ 1) v[1] + MultiplyNTTs (M ⟨i, hi⟩ 2) v[2] := by
  unfold PolyMatrix.MulVectorNTT
  simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, k, List.range'_succ,
    List.range'_zero, List.forIn'_cons, List.forIn'_nil, pure_bind, Nat.zero_add, Nat.reduceAdd, Id.run_pure]
  interval_cases i <;> simp [PolyVector.set, PolyVector.zero, Polynomial.zero_add]

theorem innerProductNTT_768 (v w : PolyVector q (k .ML_KEM_768)) :
    PolyVector.innerProductNTT v w = MultiplyNTTs v[0] w[0] + MultiplyNTTs v[1] w[1] + MultiplyNTTs v[2] w[2] := by
  unfold PolyVector.innerProductNTT
  simp [Id.run, Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, k, List.range'_succ, Polynomial.zero_add]
  rfl

theorem add_getElem {kk : K} (v w : PolyVector q kk) (i : ℕ) (hi : i < kk) : (v + w)[i] = v[i] + w[i] := by
  show (Vector.ofFn fun i => v[i] + w[i])[i] = _
  simp

theorem ntt_getElem {kk : K} (v : PolyVector q kk) (i : ℕ) (hi : i < kk) :
    (PolyVector.NTT v)[i] = NTT v[i] := Vector.getElem_map _ _

theorem nttinv_getElem {kk : K} (v : PolyVector q kk) (i : ℕ) (hi : i < kk) :
    (PolyVector.NTTInv v)[i] = NTTInv v[i] := Vector.getElem_map _ _

theorem append_eq {α : Type} {m n : ℕ} (a : Vector α m) (b : Vector α n) : Vector.append a b = a ++ b := rfl

theorem encode12_3 (v : PolyVector q (k .ML_KEM_768)) :
    (PolyVector.ByteEncode 12 v (by omega)).toList =
      (ByteEncode 12 v[0] (by omega)).toList ++ (ByteEncode 12 v[1] (by omega)).toList ++
        (ByteEncode 12 v[2] (by omega)).toList := by
  have h := toList3 (v.map (fun x => ByteEncode 12 x (by omega)))
  unfold PolyVector.ByteEncode
  simp only [Vector.toList, Vector.flatten, Array.toList_flatten, Array.toList_map, List.map_map] at h ⊢
  rw [h]
  simp [Vector.getElem_map]

end Loops

/-! ## K-PKE at ML-KEM-768 (§5) -/

theorem mapM_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact List.Forall₂.nil
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact List.Forall₂.cons hb (mapM_some f l bs hbs)

/-! SymCrypt's polynomials inside VG's lists: `vg f` is `f` at VG's type,
so that a list of them is well typed for `simp`, whose unifier does not
unfold `ZMod 3329` to `Fin 3329`. -/

/-- A SymCrypt polynomial, at VG's type. -/
def vg (f : Polynomial) : VG.Spec.MlKem.Poly := f

theorem ntt_vg (f : Polynomial) : VG.Spec.MlKem.ntt (vg f) = vg (NTT f) := ntt_eq f
theorem nttInv_vg (f : Polynomial) : VG.Spec.MlKem.nttInv (vg f) = vg (NTTInv f) := nttInv_eq f
theorem multiplyNTTs_vg (f g : Polynomial) :
    VG.Spec.MlKem.multiplyNTTs (vg f) (vg g) = vg (MultiplyNTTs f g) := multiplyNTTs_eq f g
theorem add_vg (f g : Polynomial) : VG.Spec.MlKem.add (vg f) (vg g) = vg (f + g) := rfl
theorem sub_vg (f g : Polynomial) : VG.Spec.MlKem.sub (vg f) (vg g) = vg (f - g) := rfl
theorem zero_vg : VG.Spec.MlKem.zero = vg Polynomial.zero := rfl
theorem encode12_vg (f : Polynomial) :
    VG.Spec.MlKem.encode12 (vg f) = (ByteEncode 12 f (by omega)).toList := encode12_eq f
theorem compressEncode_vg (d : ℕ) (h : 1 ≤ d ∧ d < 12) (f : Polynomial) :
    VG.Spec.MlKem.compressEncode d (vg f) = (ByteEncode d (Polynomial.Compress d f h) (by omega)).toList :=
  compressEncode_eq d h f

theorem sampleNTT_vg (iters : ℕ) (ρ : 𝔹 32) (i j : ℕ) (a : VG.Spec.MlKem.Poly)
    (h : VG.Spec.MlKem.sampleNTT iters (ρ.toList ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i]) = some a) :
    a = vg (SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])) := by
  refine (sampleNTT_eq iters _ a ?_).symm
  rw [append_toList, append_toList]
  simpa using h

theorem mapM3 {β : Type} (f : ℕ → Option β) (r : List β) (h : [0, 1, 2].mapM f = some r) :
    ∃ a b c, f 0 = some a ∧ f 1 = some b ∧ f 2 = some c ∧ r = [a, b, c] := by
  have hA := mapM_some _ _ _ h
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hA
  obtain ⟨a, u, ha, ⟨b, u', hb, ⟨c, u'', hc, rfl, rfl⟩, rfl⟩, rfl⟩ := hA
  exact ⟨a, b, c, ha, hb, hc, rfl⟩

/-- ML-KEM-768's matrix `Â`, entry `(i, j)` `SampleNTT(ρ ‖ j ‖ i)`. -/
abbrev mat (ρ : 𝔹 32) (i j : ℕ) : Polynomial := SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])

/-- ML-KEM-768's matrix, where VG samples it. -/
theorem sampleMatrix_768 (iters : ℕ) (ρ : 𝔹 32) (A : List (List VG.Spec.MlKem.Poly))
    (h : VG.Spec.MlKem.sampleMatrix 3 iters ρ.toList = some A) :
    A = [[vg (mat ρ 0 0), vg (mat ρ 0 1), vg (mat ρ 0 2)],
         [vg (mat ρ 1 0), vg (mat ρ 1 1), vg (mat ρ 1 2)],
         [vg (mat ρ 2 0), vg (mat ρ 2 1), vg (mat ρ 2 2)]] := by
  unfold VG.Spec.MlKem.sampleMatrix at h
  have h3 : List.range 3 = [0, 1, 2] := rfl
  rw [h3] at h
  obtain ⟨r0, r1, r2, h0, h1, h2, rfl⟩ := mapM3 _ _ h
  obtain ⟨a00, a01, a02, e00, e01, e02, rfl⟩ := mapM3 _ _ h0
  obtain ⟨a10, a11, a12, e10, e11, e12, rfl⟩ := mapM3 _ _ h1
  obtain ⟨a20, a21, a22, e20, e21, e22, rfl⟩ := mapM3 _ _ h2
  rw [sampleNTT_vg iters ρ 0 0 _ e00, sampleNTT_vg iters ρ 0 1 _ e01, sampleNTT_vg iters ρ 0 2 _ e02,
    sampleNTT_vg iters ρ 1 0 _ e10, sampleNTT_vg iters ρ 1 1 _ e11, sampleNTT_vg iters ρ 1 2 _ e12,
    sampleNTT_vg iters ρ 2 0 _ e20, sampleNTT_vg iters ρ 2 1 _ e21, sampleNTT_vg iters ρ 2 2 _ e22]

/-- `SamplePolyCBD_η(PRF_η(σ, N))`. -/
abbrev cbd (η : Η) (σ : 𝔹 32) (N : ℕ) : Polynomial := SamplePolyCBD (PRF η σ (N : Byte))

/-- `k` samples `SamplePolyCBD_η(PRF_η(σ, N))`, at `k = 3` and `η = 2`. -/
theorem sampleVec_768 (η : Η) (hη : (η : ℕ) = 2) (σ : 𝔹 32) (N₀ : ℕ) :
    VG.Spec.MlKem.sampleVec 3 2 σ.toList N₀ = [vg (cbd η σ N₀), vg (cbd η σ (N₀ + 1)), vg (cbd η σ (N₀ + 2))] := by
  unfold VG.Spec.MlKem.sampleVec
  have h3 : List.range 3 = [0, 1, 2] := rfl
  rw [h3]
  simp only [List.map_cons, List.map_nil, Nat.add_zero]
  obtain ⟨η, hη'⟩ := η
  simp only at hη
  subst hη
  simp only [prf_eq ⟨2, hη'⟩, samplePolyCBD_eq ⟨2, hη'⟩]
  rfl

/-- `û^⊺ ∘ v̂` at `k = 3`. -/
theorem dot_768 (a b c x y z : Polynomial) :
    VG.Spec.MlKem.dot [vg a, vg b, vg c] [vg x, vg y, vg z] =
      vg (MultiplyNTTs a x + MultiplyNTTs b y + MultiplyNTTs c z) := by
  simp only [VG.Spec.MlKem.dot, List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons,
    List.foldl_nil, multiplyNTTs_vg, zero_vg, add_vg, Polynomial.zero_add]

/-- `ByteEncode₁₂` of three polynomials, concatenated. -/
theorem encodeVec_768 (a b c : Polynomial) :
    VG.Spec.MlKem.encodeVec [vg a, vg b, vg c] =
      (ByteEncode 12 a (by omega)).toList ++ (ByteEncode 12 b (by omega)).toList ++
        (ByteEncode 12 c (by omega)).toList := by
  simp only [VG.Spec.MlKem.encodeVec, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc, encode12_vg]

theorem hashInput_768 (d : 𝔹 32) : d.toList ++ [BitVec.ofNat 8 3] = (d ‖ #v[((3 : ℕ) : Byte)]).toList := by
  rw [append_toList]; rfl

/-- `K-PKE.KeyGen` at ML-KEM-768: where VG's finishes, it computes SymCrypt's
keys. -/
theorem kpkeKeyGen_eq (iters : ℕ) (d : 𝔹 32) (ek dk : List Byte)
    (h : VG.Spec.MlKem.kpkeKeyGen VG.Spec.MlKem.mlKem768 iters d.toList = some (ek, dk)) :
    (K_PKE.KeyGen .ML_KEM_768 d).1.toList = ek ∧ (K_PKE.KeyGen .ML_KEM_768 d).2.toList = dk := by
  unfold VG.Spec.MlKem.kpkeKeyGen at h
  simp only [VG.Spec.MlKem.mlKem768, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  have e := G_eq (d ‖ #v[((3 : ℕ) : Byte)])
  rw [← hashInput_768] at e
  simp only [e] at h
  obtain ⟨A, hA, rfl, rfl⟩ := h
  rw [sampleMatrix_768 iters _ A hA]
  simp only [sampleVec_768 (η₁ .ML_KEM_768) rfl, List.map_cons, List.map_nil, ntt_vg,
    VG.Spec.MlKem.mulMatVec, VG.Spec.MlKem.addVec, List.zipWith_cons_cons, List.zipWith_nil_left,
    dot_768, add_vg, encodeVec_768]
  unfold K_PKE.KeyGen
  simp only [update_eq, set_eq]
  simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, size768, List.range'_succ,
    List.range'_zero, List.forIn'_cons, List.forIn'_nil, pure_bind, Nat.zero_add, Nat.reduceAdd]
  simp only [Id.run_pure]
  simp only [Vector.toList_cast, append_eq, Vector.toList_append, encode12_3]
  simp (disch := decide) only [add_getElem, ntt_getElem]
  rw [hmul_eq (kk := k .ML_KEM_768), mulVec3 _ _ 0 (by decide), mulVec3 _ _ 1 (by decide),
    mulVec3 _ _ 2 (by decide)]
  simp (disch := decide) only [upd_same, upd_ne, Vector.getElem_setIfInBounds, ntt_getElem]
  simp only [Nat.reduceEqDiff, ↓reduceIte, mat, cbd, Nat.reduceAdd, append_eq]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_add, BitVec.reduceAdd]
  exact ⟨rfl, rfl⟩

theorem cbd_vg (η : Η) (hη : (η : ℕ) = 2) (σ : 𝔹 32) (N : ℕ) :
    VG.Spec.MlKem.samplePolyCBD 2 (VG.Spec.MlKem.prf 2 σ.toList (BitVec.ofNat 8 N)) = vg (cbd η σ N) := by
  obtain ⟨η, hη'⟩ := η
  simp only at hη
  subst hη
  rw [prf_eq ⟨2, hη'⟩, samplePolyCBD_eq ⟨2, hη'⟩]
  rfl

theorem decodeEntry_768 (ek : 𝔹 (384 * k .ML_KEM_768 + 32)) (i : ℕ) (hi : i < 3) :
    VG.Spec.MlKem.decode12 (((ek.toList.take (384 * 3)).drop (384 * i)).take 384) =
      vg (ByteDecode (slice (slice ek 0 (384 * k .ML_KEM_768)) (32 * 12 * i) (32 * 12) (by
        show 32 * 12 * i + 32 * 12 ≤ 384 * 3; omega)) (by omega)) := by
  have hL : ((ek.toList.take (384 * 3)).drop (384 * i)).take 384 =
      (slice (slice ek 0 (384 * k .ML_KEM_768)) (32 * 12 * i) (32 * 12) (by
        show 32 * 12 * i + 32 * 12 ≤ 384 * 3; omega)).toList := by
    rw [slice_toList, slice_toList, List.drop_zero]
  rw [hL]
  exact decode12_eq _

theorem decodeVec_768 (ek : 𝔹 (384 * k .ML_KEM_768 + 32)) :
    VG.Spec.MlKem.decodeVec 3 (ek.toList.take (384 * 3)) =
      [vg (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 (slice ek 0 (384 * k .ML_KEM_768)))[0],
        vg (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 (slice ek 0 (384 * k .ML_KEM_768)))[1],
        vg (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 (slice ek 0 (384 * k .ML_KEM_768)))[2]] := by
  unfold VG.Spec.MlKem.decodeVec PolyVector.ByteDecode
  have h3 : List.range 3 = [0, 1, 2] := rfl
  rw [h3]
  simp only [List.map_cons, List.map_nil, Vector.getElem_ofFn]
  rw [decodeEntry_768 ek 0 (by omega), decodeEntry_768 ek 1 (by omega), decodeEntry_768 ek 2 (by omega)]

/-- `μ = Decompress₁(ByteDecode₁(m))`. -/
theorem mu_vg (m : 𝔹 32) :
    VG.Spec.MlKem.decodeDecompress 1 m.toList =
      vg (Polynomial.Decompress 1 (ByteDecode (d := 1) (m.cast (by omega)) (by omega)) (by omega)) := by
  rw [← decodeDecompress_eq 1 (by omega) (m.cast (by omega)), cast_toList]
  rfl

theorem encodeU_768 (a b c : Polynomial) :
    [vg a, vg b, vg c].flatMap (VG.Spec.MlKem.compressEncode 10) =
      (ByteEncode 10 (Polynomial.Compress 10 a (by omega)) (by omega)).toList ++
        (ByteEncode 10 (Polynomial.Compress 10 b (by omega)) (by omega)).toList ++
        (ByteEncode 10 (Polynomial.Compress 10 c (by omega)) (by omega)).toList := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
    compressEncode_vg 10 (by omega)]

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

theorem rho_768 (ek : 𝔹 (384 * k .ML_KEM_768 + 32)) :
    (ek.toList.drop (384 * 3)).take 32 = (slice ek (384 * k .ML_KEM_768) 32).toList := by
  rw [slice_toList]

private theorem mapM_range_some {α : Type} {f : ℕ → Option α} {n : ℕ} {xs : List α}
    (h : (List.range n).mapM f = some xs) (i : ℕ) (hi : i < n) : ∃ x, f i = some x := by
  have hs := mapM_some _ _ _ h
  have hi' : i < (List.range n).length := by simpa using hi
  have hi'' : i < xs.length := by rwa [← hs.length_eq]
  exact ⟨xs[i], by simpa using hs.get hi' hi''⟩

/-- Each entry of a matrix VG returned finished within the same bound. -/
theorem sampleMatrix_halts {n iters : ℕ} (ρ : 𝔹 32) {A : List (List VG.Spec.MlKem.Poly)}
    (h : VG.Spec.MlKem.sampleMatrix n iters ρ.toList = some A) :
    ∀ i : ℕ, i < n → ∀ j : ℕ, j < n → Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList := by
  intro i hi j hj
  unfold VG.Spec.MlKem.sampleMatrix at h
  obtain ⟨row, hrow⟩ := mapM_range_some h i hi
  obtain ⟨a, ha⟩ := mapM_range_some hrow j hj
  rw [append_toList, append_toList]
  simpa using sampleNTT_halts ha

/-- VG's key generation sampled the whole matrix from the first half of `G`. -/
theorem keyGenInternal_halts {iters : ℕ} (d : 𝔹 32) {z : List Byte} {keys : List Byte × List Byte}
    (h : VG.Spec.MlKem.keyGenInternal VG.Spec.MlKem.mlKem768 iters d.toList z = some keys) :
    ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts ((G (d ‖ #v[((3 : ℕ) : Byte)])).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList := by
  have e := G_eq (d ‖ #v[((3 : ℕ) : Byte)])
  rw [← hashInput_768] at e
  simp only [VG.Spec.MlKem.keyGenInternal, VG.Spec.MlKem.kpkeKeyGen, VG.Spec.MlKem.mlKem768,
    e, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, ⟨_, hA, -⟩, -⟩ := h
  exact sampleMatrix_halts _ hA

private theorem kpkeEncrypt_halts {iters : ℕ} (ek : 𝔹 (384 * k .ML_KEM_768 + 32)) {m r c : List Byte}
    (h : VG.Spec.MlKem.kpkeEncrypt VG.Spec.MlKem.mlKem768 iters ek.toList m r = some c) :
    ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice ek (384 * k .ML_KEM_768) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList := by
  simp only [VG.Spec.MlKem.kpkeEncrypt, VG.Spec.MlKem.mlKem768, rho_768,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hA, -⟩ := h
  exact fun i hi j hj => sampleMatrix_halts _ hA j hj i hi

/-- VG's encapsulation sampled the transpose from the encapsulation key. -/
theorem encapsInternal_halts {iters : ℕ} (ek : 𝔹 (384 * k .ML_KEM_768 + 32))
    {m : List Byte} {kc : List Byte × List Byte}
    (h : VG.Spec.MlKem.encapsInternal VG.Spec.MlKem.mlKem768 iters ek.toList m = some kc) :
    ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice ek (384 * k .ML_KEM_768) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList := by
  simp only [VG.Spec.MlKem.encapsInternal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hc, -⟩ := h
  exact kpkeEncrypt_halts ek hc

/-- VG's re-encryption sampled the transpose even on implicit rejection. -/
theorem decapsInternal_halts {iters : ℕ} (dk : 𝔹 (768 * k .ML_KEM_768 + 96)) {c K : List Byte}
    (h : VG.Spec.MlKem.decapsInternal VG.Spec.MlKem.mlKem768 iters dk.toList c = some K) :
    ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice (slice dk (384 * k .ML_KEM_768) (384 * k .ML_KEM_768 + 32) (by decide))
        (384 * k .ML_KEM_768) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList := by
  simp only [VG.Spec.MlKem.decapsInternal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hc, -⟩ := h
  have hek : (dk.toList.drop (384 * VG.Spec.MlKem.mlKem768.k)).take (384 * VG.Spec.MlKem.mlKem768.k + 32) =
      (slice dk (384 * k .ML_KEM_768) (384 * k .ML_KEM_768 + 32) (by decide)).toList := by
    rw [slice_toList]; rfl
  rw [hek] at hc
  exact kpkeEncrypt_halts _ hc

/-- `K-PKE.Encrypt` at ML-KEM-768: where VG's finishes, it computes SymCrypt's
ciphertext. -/
theorem kpkeEncrypt_eq (iters : ℕ) (ek : 𝔹 (384 * k .ML_KEM_768 + 32)) (m r : 𝔹 32) (c : List Byte)
    (h : VG.Spec.MlKem.kpkeEncrypt VG.Spec.MlKem.mlKem768 iters ek.toList m.toList r.toList = some c) :
    (K_PKE.Encrypt .ML_KEM_768 ek m r).toList = c := by
  unfold VG.Spec.MlKem.kpkeEncrypt at h
  simp only [VG.Spec.MlKem.mlKem768, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  rw [rho_768] at h
  obtain ⟨A, hA, rfl⟩ := h
  rw [sampleMatrix_768 iters _ A hA, sampleVec_768 η₂ rfl r 3]
  simp only [sampleVec_768 (η₁ .ML_KEM_768) rfl, List.map_cons, List.map_nil, ntt_vg,
    show 2 * 3 = 6 from rfl, cbd_vg η₂ rfl, decodeVec_768, mu_vg,
    VG.Spec.MlKem.mulMatTVec, VG.Spec.MlKem.addVec, List.zipWith_cons_cons, List.zipWith_nil_left,
    show List.range 3 = [0, 1, 2] from rfl, List.getD_cons_zero, List.getD_cons_succ,
    dot_768, add_vg, nttInv_vg, encodeU_768, compressEncode_vg 4 (by omega)]
  unfold K_PKE.Encrypt
  simp only [update_eq, set_eq, innerProductNTT_768]
  simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, size768, List.range'_succ,
    List.range'_zero, List.forIn'_cons, List.forIn'_nil, pure_bind, Nat.zero_add, Nat.reduceAdd]
  simp only [Id.run, Vector.toList_cast, append_eq, Vector.toList_append, encode_compress3]
  simp (disch := decide) only [add_getElem, nttinv_getElem, ntt_getElem]
  rw [hmul_eq (kk := k .ML_KEM_768), mulVec3 _ _ 0 (by decide), mulVec3 _ _ 1 (by decide),
    mulVec3 _ _ 2 (by decide)]
  simp (disch := decide) only [ntt_getElem]
  simp only [Matrix.transpose_apply]
  simp (disch := decide) only [upd_same, upd_ne, Vector.getElem_setIfInBounds]
  simp only [Nat.reduceEqDiff, ↓reduceIte, mat, cbd, Nat.reduceAdd, append_eq]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_add, BitVec.reduceAdd]
  rfl

/-- A ciphertext at ML-KEM-768. -/
abbrev Ct768 := 𝔹 (32 * (dᵤ .ML_KEM_768 * k .ML_KEM_768 + dᵥ .ML_KEM_768))

theorem uEntry_768 (c : Ct768) (i : ℕ) (hi : i < 3) :
    VG.Spec.MlKem.decodeDecompress 10 (((c.toList.take (32 * 10 * 3)).drop (32 * 10 * i)).take (32 * 10)) =
      vg (PolyVector.Decompress (k := k .ML_KEM_768) (dᵤ .ML_KEM_768)
        (PolyVector.ByteDecode (k := k .ML_KEM_768) (dᵤ .ML_KEM_768)
          (slice c 0 (32 * dᵤ .ML_KEM_768 * k .ML_KEM_768) (by decide))))[i] := by
  have hL : ((c.toList.take (32 * 10 * 3)).drop (32 * 10 * i)).take (32 * 10) =
      (slice (slice c 0 (32 * dᵤ .ML_KEM_768 * k .ML_KEM_768) (by decide)) (32 * 10 * i) (32 * 10) (by
        show 32 * 10 * i + 32 * 10 ≤ 32 * 10 * 3; omega)).toList := by
    rw [slice_toList, slice_toList, List.drop_zero]
  rw [hL, decodeDecompress_eq 10 (by omega)]
  simp only [PolyVector.Decompress, PolyVector.ByteDecode, Vector.getElem_map, Vector.getElem_ofFn]
  rfl

theorem vEntry_768 (c : Ct768) :
    VG.Spec.MlKem.decodeDecompress 4 ((c.toList.drop (32 * 10 * 3)).take (32 * 4)) =
      vg (Polynomial.Decompress (dᵥ .ML_KEM_768)
        (ByteDecode (slice c (32 * dᵤ .ML_KEM_768 * k .ML_KEM_768) (32 * dᵥ .ML_KEM_768) (by decide)))) := by
  have hL : (c.toList.drop (32 * 10 * 3)).take (32 * 4) =
      (slice c (32 * dᵤ .ML_KEM_768 * k .ML_KEM_768) (32 * dᵥ .ML_KEM_768) (by decide)).toList := by
    rw [slice_toList]
  rw [hL]
  exact decodeDecompress_eq 4 (by omega) _

theorem sEntry_768 (dk : 𝔹 (384 * k .ML_KEM_768)) (i : ℕ) (hi : i < 3) :
    VG.Spec.MlKem.decode12 ((dk.toList.drop (384 * i)).take 384) =
      vg (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 (dk.cast (by decide)))[i] := by
  have hL : (dk.toList.drop (384 * i)).take 384 =
      (slice (dk.cast (by decide) : 𝔹 (32 * 12 * k .ML_KEM_768)) (32 * 12 * i) (32 * 12) (by
        show 32 * 12 * i + 32 * 12 ≤ 32 * 12 * 3; omega)).toList := by
    rw [slice_toList, cast_toList]
  rw [hL, decode12_eq]
  simp only [PolyVector.ByteDecode, Vector.getElem_ofFn]
  rfl

/-- `K-PKE.Decrypt` at ML-KEM-768. -/
theorem kpkeDecrypt_eq (dk : 𝔹 (384 * k .ML_KEM_768)) (c : Ct768) :
    VG.Spec.MlKem.kpkeDecrypt VG.Spec.MlKem.mlKem768 dk.toList c.toList =
      (K_PKE.Decrypt .ML_KEM_768 dk c).toList := by
  unfold VG.Spec.MlKem.kpkeDecrypt VG.Spec.MlKem.decodeVec
  simp only [VG.Spec.MlKem.mlKem768]
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [uEntry_768 c 0 (by omega), uEntry_768 c 1 (by omega), uEntry_768 c 2 (by omega), vEntry_768 c,
    sEntry_768 dk 0 (by omega), sEntry_768 dk 1 (by omega), sEntry_768 dk 2 (by omega)]
  simp only [List.map_cons, List.map_nil, ntt_vg, dot_768, nttInv_vg, sub_vg, compressEncode_vg 1 (by omega)]
  unfold K_PKE.Decrypt
  simp only [cast_toList, innerProductNTT_768]
  simp (disch := decide) only [ntt_getElem]

/-- `ML-KEM.KeyGen_internal` at ML-KEM-768. -/
theorem keyGenInternal_eq (iters : ℕ) (d z : 𝔹 32) (ek dk : List Byte)
    (h : VG.Spec.MlKem.keyGenInternal VG.Spec.MlKem.mlKem768 iters d.toList z.toList = some (ek, dk)) :
    (KeyGen_internal .ML_KEM_768 d z).1.toList = ek ∧ (KeyGen_internal .ML_KEM_768 d z).2.toList = dk := by
  unfold VG.Spec.MlKem.keyGenInternal at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨ekP, dkP⟩, hk, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := kpkeKeyGen_eq iters d ekP dkP hk
  subst h1 h2
  unfold KeyGen_internal
  simp only [cast_toList, append_toList, H_eq]
  and_intros <;> first | trivial | rfl

/-- `ML-KEM.Encaps_internal` at ML-KEM-768. -/
theorem encapsInternal_eq (iters : ℕ) (ek : 𝔹 (384 * k .ML_KEM_768 + 32)) (m : 𝔹 32) (K c : List Byte)
    (h : VG.Spec.MlKem.encapsInternal VG.Spec.MlKem.mlKem768 iters ek.toList m.toList = some (K, c)) :
    (Encaps_internal .ML_KEM_768 ek m).1.toList = K ∧ (Encaps_internal .ML_KEM_768 ek m).2.toList = c := by
  unfold VG.Spec.MlKem.encapsInternal at h
  have e : VG.Spec.MlKem.G (m.toList ++ VG.Spec.MlKem.H ek.toList) =
      ((G (m ‖ H ek)).1.toList, (G (m ‖ H ek)).2.toList) := by
    rw [H_eq, ← append_toList]; exact G_eq _
  simp only [e, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨c', hc, rfl, rfl⟩ := h
  exact ⟨rfl, kpkeEncrypt_eq iters ek m _ c' hc⟩

/-- `ML-KEM.Decaps_internal` at ML-KEM-768, its `let`s and pattern inlined. -/
theorem decapsInternal_val (dk : 𝔹 (768 * k .ML_KEM_768 + 96)) (c : Ct768) :
    Decaps_internal .ML_KEM_768 dk c =
      if c ≠ K_PKE.Encrypt .ML_KEM_768 (slice dk (384 * k .ML_KEM_768) (384 * k .ML_KEM_768 + 32) (by decide))
          (K_PKE.Decrypt .ML_KEM_768 (slice dk 0 (384 * k .ML_KEM_768) (by decide)) c)
          (G (K_PKE.Decrypt .ML_KEM_768 (slice dk 0 (384 * k .ML_KEM_768) (by decide)) c ‖
            slice dk (768 * k .ML_KEM_768 + 32) 32 (by decide))).2
      then J (slice dk (768 * k .ML_KEM_768 + 64) 32 (by decide) ‖ c)
      else (G (K_PKE.Decrypt .ML_KEM_768 (slice dk 0 (384 * k .ML_KEM_768) (by decide)) c ‖
            slice dk (768 * k .ML_KEM_768 + 32) 32 (by decide))).1 := rfl

/-- `ML-KEM.Decaps_internal` at ML-KEM-768. -/
theorem decapsInternal_eq (iters : ℕ) (dk : 𝔹 (768 * k .ML_KEM_768 + 96)) (c : Ct768) (K : List Byte)
    (h : VG.Spec.MlKem.decapsInternal VG.Spec.MlKem.mlKem768 iters dk.toList c.toList = some K) :
    (Decaps_internal .ML_KEM_768 dk c).toList = K := by
  unfold VG.Spec.MlKem.decapsInternal at h
  have e1 : dk.toList.take (384 * VG.Spec.MlKem.mlKem768.k) = (slice dk 0 (384 * k .ML_KEM_768) (by decide)).toList := by
    rw [slice_toList, List.drop_zero]; rfl
  have e2 : (dk.toList.drop (384 * VG.Spec.MlKem.mlKem768.k)).take (384 * VG.Spec.MlKem.mlKem768.k + 32) =
      (slice dk (384 * k .ML_KEM_768) (384 * k .ML_KEM_768 + 32) (by decide)).toList := by
    rw [slice_toList]; rfl
  have e3 : (dk.toList.drop (768 * VG.Spec.MlKem.mlKem768.k + 32)).take 32 =
      (slice dk (768 * k .ML_KEM_768 + 32) 32 (by decide)).toList := by
    rw [slice_toList]; rfl
  have e4 : (dk.toList.drop (768 * VG.Spec.MlKem.mlKem768.k + 64)).take 32 =
      (slice dk (768 * k .ML_KEM_768 + 64) 32 (by decide)).toList := by
    rw [slice_toList]; rfl
  simp only [e1, e2, e3, e4] at h
  have eG : VG.Spec.MlKem.G (VG.Spec.MlKem.kpkeDecrypt VG.Spec.MlKem.mlKem768
        (slice dk 0 (384 * k .ML_KEM_768) (by decide)).toList c.toList ++
        (slice dk (768 * k .ML_KEM_768 + 32) 32 (by decide)).toList) =
      ((G (K_PKE.Decrypt .ML_KEM_768 (slice dk 0 (384 * k .ML_KEM_768) (by decide)) c ‖
          slice dk (768 * k .ML_KEM_768 + 32) 32 (by decide))).1.toList,
        (G (K_PKE.Decrypt .ML_KEM_768 (slice dk 0 (384 * k .ML_KEM_768) (by decide)) c ‖
          slice dk (768 * k .ML_KEM_768 + 32) 32 (by decide))).2.toList) := by
    rw [kpkeDecrypt_eq, ← append_toList]; exact G_eq _
  have eJ : VG.Spec.MlKem.J ((slice dk (768 * k .ML_KEM_768 + 64) 32 (by decide)).toList ++ c.toList) =
      (J (slice dk (768 * k .ML_KEM_768 + 64) 32 (by decide) ‖ c)).toList := by
    rw [← append_toList]; exact J_eq _
  simp only [eG, eJ] at h
  simp only [kpkeDecrypt_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨c', hc, rfl⟩ := h
  have hE := kpkeEncrypt_eq iters _ _ _ c' hc
  subst hE
  rw [decapsInternal_val]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Vector.toList_inj.mp (not_not.mp h2)) h1
  · exact absurd (congrArg Vector.toList (not_not.mp h1)) h2
  · rfl

/-! ## The encapsulation key check (§7.2) -/

/-- `Encaps.KeyCheck`'s body, for every parameter set: unfolding it at
ML-KEM-768's lengths makes the kernel recurse too deep. -/
theorem keyCheck_def (p : ParameterSet) (E : 𝔹 (384 * k p + 32)) :
    Encaps.KeyCheck p E = decide (PolyVector.ByteEncode 12 (PolyVector.ByteDecode (k := k p) 12
      (slice E 0 (384 * k p) (by omega)) (by omega)) (by omega) = (slice E 0 (384 * k p) (by omega)).cast (by
        cases p <;> rfl)) := rfl

/-- The modulus check, as the bytes it compares. -/
theorem keyCheck_iff (p : ParameterSet) (E : 𝔹 (384 * k p + 32)) :
    Encaps.KeyCheck p E = true ↔
      (PolyVector.ByteEncode 12 (PolyVector.ByteDecode (k := k p) 12 (slice E 0 (384 * k p) (by omega)) (by omega))
        (by omega)).toList = (slice E 0 (384 * k p) (by omega)).toList := by
  rw [keyCheck_def, decide_eq_true_iff, ← Vector.toList_inj, Vector.toList_cast]

/-- The encapsulation key check at ML-KEM-768: VG's type and modulus check
on `ek`'s bytes is SymCrypt's modulus check, the type check holding of every
`ek` of `384 k + 32` bytes. -/
theorem ekCheck_eq (ek : 𝔹 (384 * k .ML_KEM_768 + 32)) :
    VG.Spec.MlKem.ekCheck VG.Spec.MlKem.mlKem768 ek.toList = Encaps.KeyCheck .ML_KEM_768 ek := by
  have hlen : ek.toList.length = VG.Spec.MlKem.mlKem768.ekLen := by
    simp only [Vector.length_toList]; rfl
  have ht : ek.toList.take (384 * 3) = (slice ek 0 (384 * k .ML_KEM_768) (by decide)).toList := by
    rw [slice_toList, List.drop_zero]
  unfold VG.Spec.MlKem.ekCheck
  simp only [hlen, decide_true, Bool.true_and]
  change (VG.Spec.MlKem.encodeVec (VG.Spec.MlKem.decodeVec 3 (ek.toList.take (384 * 3))) ==
    ek.toList.take (384 * 3)) = _
  rw [decodeVec_768, encodeVec_768, ht,
    ← encode12_3 (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 (slice ek 0 (384 * k .ML_KEM_768) (by decide))
      (by omega)), Bool.eq_iff_iff, beq_iff_eq, keyCheck_iff]

end rind.spec.vgMlKem
