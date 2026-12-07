module
public import VerifiedGarbage.Spec.MlDsa
public import Rind.MlKemPacking
public import Rind.Spec
@[expose] public section

/-!
# FIPS 204's bit packings, bit by bit

FIPS 204 packs and unpacks polynomials through `BytesToBits` and
`BitsToBytes` (§7.1). These lemmas state each encoding by the bits of its
output, which is what a proof of code that shifts and masks words needs:

* `bytesToBits_getD`: bit `k` of `BytesToBits(v)` is bit `k % 8` of byte `k / 8`
  (`bitOf`);
* `simpleBitUnpack_testBit`, `bitUnpack_val`: coefficient `i` of
  `SimpleBitUnpack(v, b)` is the `bitlen b` bits of `v` from bit
  `i * bitlen b`, and `BitUnpack(v, a, b)`'s is `b` less those of width
  `bitlen (a + b)`;
* `simpleBitPack_bitOf`: bit `k` of `SimpleBitPack(w, b)` is bit
  `k % bitlen b` of coefficient `k / bitlen b`.

For rind's bytes, `bitOf_bv` reads them as the number they encode little-endian,
so `simpleBitUnpack_leNat` and `bitUnpack_leNat` state each coefficient as that
number's digits, and `bv_eq_simpleBitPack` a packing as its bits.
-/

open VG.Spec.MlDsa

namespace rind.spec.mldsa

/-- Bit `k` of a byte string, in FIPS 204's `BytesToBits` order. -/
def bitOf (v : List Byte) (k : ℕ) : Bool := (v.getD (k / 8) 0).toNat.testBit (k % 8)

theorem bytesToBits_getD (v : List Byte) (k : ℕ) : (bytesToBits v).getD k false = bitOf v k := by
  unfold bytesToBits bitOf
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

theorem bytesToBits_getElem? (v : List Byte) (k : ℕ) :
    (bytesToBits v)[k]?.getD false = bitOf v k := by
  rw [← Array.getD_eq_getD_getElem?, bytesToBits_getD]

theorem bitsToInteger_testBit (y : List Bool) (t : ℕ) :
    (bitsToInteger y).testBit t = y.getD t false := by
  induction y generalizing t with
  | nil => simp [bitsToInteger]
  | cons b y ih =>
    unfold bitsToInteger
    rw [List.foldr_cons]
    show (2 * bitsToInteger y + b.toNat).testBit t = _
    cases t with
    | zero => cases b <;> simp [Nat.testBit_zero]
    | succ t =>
      rw [Nat.testBit_succ, show (2 * bitsToInteger y + b.toNat) / 2 = bitsToInteger y by
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega, ih t]
      simp

/-- Coefficient `i` of `SimpleBitUnpack(v, b)` holds the `bitlen b` bits of
`v` from bit `i * bitlen b`. -/
theorem simpleBitUnpack_testBit (v : List Byte) (b i t : ℕ) (hi : i < n) :
    ((simpleBitUnpack v b : Vector ℕ n)[i]!).testBit t =
      (decide (t < bitlen b) && bitOf v (i * bitlen b + t)) := by
  rw [getElem!_pos (simpleBitUnpack v b : Vector ℕ n) i hi]
  simp only [simpleBitUnpack, Vector.getElem_ofFn]
  rw [bitsToInteger_testBit]
  by_cases ht : t < bitlen b
  · simp [ht, bytesToBits_getElem?]
  · simp [ht]

theorem bitsToInteger_lt (y : List Bool) : bitsToInteger y < 2 ^ y.length := by
  induction y with
  | nil => simp [bitsToInteger]
  | cons b y ih =>
    unfold bitsToInteger
    rw [List.foldr_cons]
    show 2 * bitsToInteger y + b.toNat < _
    rw [List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Coefficient `i` of `BitUnpack(v, a, b)` is `b` less the `bitlen (a + b)`
bits of `v` from bit `i * bitlen (a + b)`. -/
theorem bitUnpack_val (v : List Byte) (a b i : ℕ) (hi : i < 256) (x : ℕ)
    (hx : ∀ t, x.testBit t = (decide (t < bitlen (a + b)) && bitOf v (i * bitlen (a + b) + t))) :
    (bitUnpack v a b)[i]! = (b : ℤ) - x := by
  rw [getElem!_pos (bitUnpack v a b) i hi]
  simp only [bitUnpack, Vector.getElem_ofFn]
  congr 2
  apply Nat.eq_of_testBit_eq
  intro t
  rw [bitsToInteger_testBit, hx t]
  by_cases ht : t < bitlen (a + b)
  · simp [ht, bytesToBits_getElem?]
  · simp [ht]

/-- Bit `k` of `BitsToBytes(y)` is `y`'s bit `k`. -/
theorem bitsToBytes_bitOf (y : Array Bool) (k : ℕ) :
    bitOf (bitsToBytes y) k = y.getD k false := by
  unfold bitOf bitsToBytes
  by_cases hk : k / 8 < (y.size + 7) / 8
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
    rw [BitVec.toNat_ofNat]
    have hsum : ∀ (m : ℕ), m ≤ 8 → ((List.range m).map fun j =>
        (y.getD (8 * (k / 8) + j) false).toNat * 2 ^ j).sum < 2 ^ m := by
      intro m _
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, pow_succ]
        have := ih (by omega)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        cases y.getD (8 * (k / 8) + m) false <;>
          simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul] <;> omega
    have hlt := hsum 8 le_rfl
    rw [Nat.mod_eq_of_lt hlt]
    have htb : ∀ (m : ℕ), m ≤ 8 → ∀ t, (((List.range m).map fun j =>
        (y.getD (8 * (k / 8) + j) false).toNat * 2 ^ j).sum).testBit t =
          (decide (t < m) && y.getD (8 * (k / 8) + t) false) := by
      intro m hm
      induction m with
      | zero => intro t; simp
      | succ m ih =>
        intro t
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hl := hsum m (by omega)
        rw [add_comm, show (y.getD (8 * (k / 8) + m) false).toNat * 2 ^ m =
          2 ^ m * (y.getD (8 * (k / 8) + m) false).toNat by ring,
          Nat.testBit_two_pow_mul_add _ hl]
        split_ifs with h
        · rw [ih (by omega) t]; simp [h, show t < m + 1 by omega]
        · by_cases hm' : t = m
          · subst hm'; cases y.getD (8 * (k / 8) + t) false <;> simp
          · obtain ⟨s, hs⟩ : ∃ s, t - m = s + 1 := ⟨t - m - 1, by omega⟩
            rw [hs]
            cases y.getD (8 * (k / 8) + m) false <;>
              simp [Nat.testBit_succ, show ¬ t < m + 1 by omega]
    rw [htb 8 le_rfl (k % 8)]
    simp [Nat.mod_lt k (by norm_num : 0 < 8), show 8 * (k / 8) + k % 8 = k by omega]
  · rw [List.getD_eq_default _ _ (by simpa using hk), Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by omega)]
    simp

/-- Bit `k` of `IntegerToBits` strings, concatenated, of `c` bits each. -/
theorem flatMap_integerToBits_getD (ws : List ℕ) (c k : ℕ) (hc : 0 < c) :
    (ws.flatMap fun w => integerToBits w c).getD k false =
      (decide (k / c < ws.length) && (ws.getD (k / c) 0).testBit (k % c)) := by
  induction ws generalizing k with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons]
    have hlen : (integerToBits w c).length = c := by simp [integerToBits]
    by_cases hk : k < c
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; exact hk)]
      simp [integerToBits, hk, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.testBit,
        Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, Bool.beq_eq_decide_eq]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen,
        ← List.getD_eq_getElem?_getD, ih (k - c)]
      have h1 : k / c = (k - c) / c + 1 := by
        rw [← Nat.add_div_right _ hc, Nat.sub_add_cancel (by omega)]
      have h2 : k % c = (k - c) % c := by
        rw [← Nat.add_mod_right (k - c) c, Nat.sub_add_cancel (by omega)]
      rw [h1, h2]
      simp

/-- Bit `k` of `SimpleBitPack(w, b)` is bit `k % bitlen b` of coefficient
`k / bitlen b`. -/
theorem simpleBitPack_bitOf (w : Vector ℕ n) (b k : ℕ) (hk : k < n * bitlen b) :
    bitOf (simpleBitPack w b) k = (w[k / bitlen b]!).testBit (k % bitlen b) := by
  have hc : 0 < bitlen b := by unfold bitlen; omega
  have hkc : k / bitlen b < n := by
    rw [Nat.div_lt_iff_lt_mul hc]; linarith
  unfold simpleBitPack
  rw [bitsToBytes_bitOf, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD, flatMap_integerToBits_getD _ _ _ hc]
  simp only [Vector.length_toList, hkc, decide_true, Bool.true_and]
  rw [List.getD_eq_getElem _ _ (by simpa using hkc), Vector.getElem_toList,
    getElem!_pos w _ hkc]

theorem simpleBitPack_length (w : Vector ℕ 256) (b : ℕ) :
    (simpleBitPack w b).length = 32 * bitlen b := by
  have h : (w.toList.flatMap fun wi => integerToBits wi (bitlen b)).length = 256 * bitlen b := by
    rw [List.length_flatMap]
    simp only [integerToBits, List.length_map, List.length_range, List.map_const',
      List.sum_replicate, Vector.length_toList, smul_eq_mul]
  unfold simpleBitPack bitsToBytes
  rw [List.length_map, List.length_range, List.size_toArray, h]
  omega

/-! ## rind's bytes -/

open Aeneas Aeneas.Std rind.spec

/-- Bit `k` of rind's bytes in FIPS 204's order is bit `k` of the number
they encode little-endian. -/
theorem bitOf_bv (l : List U8) (k : ℕ) : bitOf (l.map (·.bv)) k = (leNat l).testBit k := by
  induction l generalizing k with
  | nil => simp [bitOf, leNat]
  | cons b l ih =>
    have e : leNat (b :: l) = 2 ^ 8 * leNat l + b.val := by
      simp only [leNat, List.map_cons, Nat.ofDigits_cons]
      ring
    have hb : b.val < 2 ^ 8 := b.hBounds
    rw [e, Nat.testBit_two_pow_mul_add _ hb]
    split_ifs with h
    · simp only [bitOf, List.map_cons, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, List.getD_cons_zero]
      rfl
    · obtain ⟨c, rfl⟩ : ∃ c, k = c + 8 := ⟨k - 8, by omega⟩
      rw [Nat.add_sub_cancel, ← ih c]
      simp only [bitOf, List.map_cons, Nat.add_div_right _ (by norm_num : 0 < 8), Nat.add_mod_right,
        List.getD_cons_succ]

/-- Coefficient `i` of `SimpleBitUnpack` of rind's bytes is the `bitlen b`
bits of the number they encode from bit `i * bitlen b`. -/
theorem simpleBitUnpack_leNat (l : List U8) (b i : ℕ) (hi : i < n) :
    (simpleBitUnpack (l.map (·.bv)) b : Vector ℕ n)[i]! =
      leNat l / 2 ^ (i * bitlen b) % 2 ^ bitlen b := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [simpleBitUnpack_testBit _ _ _ _ hi, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    bitOf_bv, Nat.add_comm t]

/-- Coefficient `i` of `BitUnpack(v, a, b)` of rind's bytes is `b` less the
`bitlen (a + b)` bits of the number they encode from bit `i * bitlen (a + b)`. -/
theorem bitUnpack_leNat (l : List U8) (a b i : ℕ) (hi : i < 256) :
    (bitUnpack (l.map (·.bv)) a b)[i]! =
      (b : ℤ) - (leNat l / 2 ^ (i * bitlen (a + b)) % 2 ^ bitlen (a + b) : ℕ) := by
  apply bitUnpack_val _ _ _ _ hi
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, bitOf_bv, Nat.add_comm t]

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

/-- rind's bytes, whose number has bit `k` that of `w`'s coefficient
`k / bitlen b`, are `SimpleBitPack(w, b)`. -/
theorem bv_eq_simpleBitPack (out : List U8) (w : Vector ℕ 256) (b : ℕ)
    (hlen : out.length = 32 * bitlen b)
    (hbits : ∀ k < 256 * bitlen b, (leNat out).testBit k = (w[k / bitlen b]!).testBit (k % bitlen b)) :
    out.map (·.bv) = simpleBitPack w b := by
  apply eq_of_bitOf _ _ (by rw [List.length_map, simpleBitPack_length, hlen])
  intro k hk
  rw [List.length_map, hlen] at hk
  rw [bitOf_bv, hbits k (by omega), simpleBitPack_bitOf w b k (by simp only [n]; omega)]

end rind.spec.mldsa
