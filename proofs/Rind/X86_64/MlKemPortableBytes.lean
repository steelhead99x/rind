module
public import Rind.X86_64.MlKemPortableMul
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n rind.x86_64.mlkem

/-!
# The portable 12-bit packing and rejection sampling

`low::generic::mlkem_poly`'s `mlkem_tobytes` and `mlkem_rej_uniform_vartime`,
which x86_64 runs without AVX2.

* `mlkem_tobytes_spec`: FIPS 203's `ByteEncode_12`, of coefficients in `[0, q)`.
* `mlkem_rej_uniform_vartime_spec`: of whole three-byte groups, the first 256
  12-bit candidates below `q`, as s2n-bignum's routine (`rejOut`).
-/

namespace rind.x86_64.MlKemPortable

open mlkem.low.generic.mlkem_poly MlKemCoding
open low.generic.mlkem (MlkemPoly)

/-- Two 12-bit words' bits are three bytes' bits, as `mlkem_tobytes` packs them. -/
theorem block_bits (c0 c1 : ℕ) (h0 : c0 < 4096) (k : ℕ) (hk : k < 24) :
    (if k / 8 = 0 then c0 % 256 else if k / 8 = 1 then (c0 / 256 ||| c1 * 16 % 65536) % 256
      else c1 / 16 % 256).testBit (k % 8) =
    (if k / 12 = 0 then c0 else c1).testBit (k % 12) := by
  have e0 : ∀ b, 12 ≤ b → c0.testBit b = false := fun b hb =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h0 (by
      calc 4096 = 2 ^ 12 := rfl
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb))
  have m256 : ∀ x b, (x % 256).testBit b = (decide (b < 8) && x.testBit b) := fun x b => by
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  have m65536 : ∀ x b, (x % 65536).testBit b = (decide (b < 16) && x.testBit b) := fun x b => by
    rw [show (65536 : ℕ) = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow]
  have d256 : ∀ x b, (x / 256).testBit b = x.testBit (8 + b) := fun x b => by
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_div_two_pow, add_comm]
  have d16 : ∀ x b, (x / 16).testBit b = x.testBit (4 + b) := fun x b => by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_div_two_pow, add_comm]
  have u16 : ∀ x b, (x * 16).testBit b = (decide (4 ≤ b) && x.testBit (b - 4)) := fun x b => by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mul_two_pow]
  interval_cases k <;> simp only [m256, m65536, d256, d16, u16, Nat.testBit_or, Nat.reduceDiv,
    Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false] <;>
    simp [e0, -Nat.testBit_zero]

theorem bytes_set_get (r : Std.Array U8 384#usize) (i : Usize) (v : U8) (p : ℕ) (hi : i.val < 384) :
    (r.set i v).val[p]! = if p = i.val then v else r.val[p]! := by
  rw [Array.set_val_eq]
  split_ifs with h
  · subst h; exact getElem!_set_self _ _ _ (by simpa using hi)
  · exact getElem!_set_ne _ _ _ _ (Ne.symm h)

/-- Block `j` of `r` packs coefficients `2 * j` and `2 * j + 1` of `a`. -/
def Packed (a : MlkemPoly) (r : Std.Array U8 384#usize) (j : ℕ) : Prop :=
  ∀ k < 24, ((r.val[3 * j + k / 8]!).val).testBit (k % 8) =
    ((a.val[2 * j + k / 12]!).val.toNat).testBit (k % 12)

theorem tobytes_loop_spec (a : MlkemPoly) (ha : ∀ p < 256, 0 ≤ (a.val[p]!).val ∧ (a.val[p]!).val < 4096)
    (iter : core.ops.range.Range Usize) (r : Std.Array U8 384#usize) (he : iter.end.val = 128)
    (hs : iter.start.val = 0) :
    mlkem_tobytes_loop iter r a ⦃ r' => ∀ j < 128, Packed a r' j ⦄ := by
  unfold mlkem_tobytes_loop
  apply range_loop' 128 (fun i (s : Std.Array U8 384#usize × MlkemPoly) => s.2 = a ∧ ∀ j < i, Packed a s.1 j)
    (fun r' => ∀ j < 128, Packed a r' j) (fun (iter1, r1, a1) => mlkem_tobytes_loop.body iter1 r1 a1) ?_
    iter (r, a) he (by omega) ⟨rfl, by rw [hs]; intro q hq; omega⟩
  rintro it ⟨r, a'⟩ he hle ⟨rfl, hinv⟩
  unfold mlkem_tobytes_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only
    set i := it.start.val with hidef
    step*
    simp only at ha
    have e2 : i2 = a'.val[2 * i]! := by rw [i2_post, ← getElem!_pos, i1_post]
    have e4 : i4 = a'.val[2 * i + 1]! := by rw [i4_post, ← getElem!_pos, i3_post, i1_post]
    obtain ⟨h0l, h0h⟩ := ha (2 * i) (by omega)
    obtain ⟨h1l, h1h⟩ := ha (2 * i + 1) (by omega)
    rw [← e2] at h0l h0h
    rw [← e4] at h1l h1h
    obtain ⟨c0, hc0⟩ : ∃ c, i2.val.toNat = c := ⟨_, rfl⟩
    obtain ⟨c1, hc1⟩ : ∃ c, i4.val.toNat = c := ⟨_, rfl⟩
    have hc0b : c0 < 4096 := by omega
    have vt0 : t0.val = c0 := by
      rw [t0_post, IScalar.hcast_val_eq, Int.emod_eq_of_lt h0l (by simp only [UScalarTy.numBits]; omega), hc0]
    have vt1 : t1.val = c1 := by
      rw [t1_post, IScalar.hcast_val_eq, Int.emod_eq_of_lt h1l (by simp only [UScalarTy.numBits]; omega), hc1]
    have vi6 : i6.val = c0 % 256 := by rw [i6_post, UScalar.cast_val_eq, vt0]; rfl
    have vi7 : i7.val = c0 / 256 := by rw [i7_post, vt0, Nat.shiftRight_eq_div_pow]
    have vi8 : i8.val = c1 * 16 % 65536 := by rw [i8_post, vt1, Nat.shiftLeft_eq]; simp [U16.size, U16.numBits]
    have vi9 : i9.val = i7.val ||| i8.val := by simp only [UScalar.val, i9_post1, BitVec.toNat_or]
    have vi11 : i11.val = (c0 / 256 ||| c1 * 16 % 65536) % 256 := by
      rw [i11_post, UScalar.cast_val_eq, vi9, vi7, vi8]; rfl
    have vi12 : i12.val = c1 / 16 := by rw [i12_post, vt1, Nat.shiftRight_eq_div_pow]
    have vi14 : i14.val = c1 / 16 % 256 := by rw [i14_post, UScalar.cast_val_eq, vi12]; rfl
    have hget : ∀ p, a1.val[p]! = if p = 3 * i + 2 then i14 else if p = 3 * i + 1 then i11
        else if p = 3 * i then i6 else r.val[p]! := fun p => by
      rw [a1_post, bytes_set_get _ _ _ _ (by omega), r2_post, bytes_set_get _ _ _ _ (by omega), r1_post,
        bytes_set_get _ _ _ _ (by omega), i13_post, i10_post, i5_post]
    refine ⟨by rw [he1]; exact he, hst, by omega, fun j hj => ?_⟩
    rw [hst] at hj
    by_cases hji : j < i
    · intro k hk
      rw [hget, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hinv j hji k hk
    · have : j = i := by omega
      subst this
      intro k hk
      have hL : (a1.val[3 * i + k / 8]!).val = (if k / 8 = 0 then c0 % 256 else if k / 8 = 1 then
          (c0 / 256 ||| c1 * 16 % 65536) % 256 else c1 / 16 % 256) := by
        rw [hget]
        rcases (by omega : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2) with h | h | h <;> simp [h, vi6, vi11, vi14]
      have hR : (a'.val[2 * i + k / 12]!).val.toNat = if k / 12 = 0 then c0 else c1 := by
        rcases (by omega : k / 12 = 0 ∨ k / 12 = 1) with h | h <;> simp [h, ← e2, ← e4, hc0, hc1]
      rw [hL, hR]
      exact block_bits c0 c1 hc0b k hk
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    intro q hq
    exact hinv q (by omega)

/-- `mlkem_tobytes` is FIPS 203's `ByteEncode_12`, of coefficients in `[0, q)`. -/
theorem mlkem_tobytes_spec (r : Std.Array U8 384#usize) (a : MlkemPoly) (F : Polynomial)
    (h : Holds 0 3328 256 a.val F) :
    mlkem_tobytes r a ⦃ r' => toVec (32 * 12) r'.val r'.property = ByteEncode 12 F ⦄ := by
  unfold mlkem_tobytes
  apply WP.spec_mono (tobytes_loop_spec a (fun p hp => ⟨(h p hp).1, by have := (h p hp).2.1; omega⟩) _ r rfl rfl)
  intro r' hr'
  have hl : ∀ p < 256, ((List.range 256).map fun p => (a.val[p]!).val.toNat)[p]! = (a.val[p]!).val.toNat :=
    fun p hp => by simp [hp]
  apply byteEncode12_of_words F ((List.range 256).map fun p => (a.val[p]!).val.toNat)
  · intro p hp
    obtain ⟨h0, h1, hF⟩ := h p hp
    rw [hl p hp, ← hF]
    have : ((a.val[p]!).val : Zq) = (((a.val[p]!).val.toNat : ℕ) : Zq) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (show _ < 3329 by omega)]
  · intro k hk
    rw [bit_toVec, numOfWords_testBit 12 (by norm_num), hl _ (by omega)]
    have := hr' (k / 24) (by omega) (k % 24) (by omega)
    rwa [show 3 * (k / 24) + k % 24 / 8 = k / 8 by omega, show k % 24 % 8 = k % 8 by omega,
      show 2 * (k / 24) + k % 24 / 12 = k / 12 by omega, show k % 24 % 12 = k % 12 by omega] at this

/-! ## Rejection sampling -/

/-- The first 12-bit candidate of a three-byte group, as the Rust's masks and
shifts compute it, bit by bit. -/
theorem word0_bits (x y : BitVec 8) :
    ((x.setWidth 16 ||| y.setWidth 16 <<< 8) &&& 4095#16).toNat = x.toNat + 256 * (y.toNat % 16) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, show x.toNat + 256 * (y.toNat % 16) = 2 ^ 8 * (y.toNat % 2 ^ 4) + x.toNat by ring_nf,
    Nat.testBit_two_pow_mul_add _ x.isLt, Nat.testBit_mod_two_pow]
  by_cases hi : i < 16
  · interval_cases i <;> simp [BitVec.testBit_toNat, -Nat.testBit_zero]
  · have h1 : ¬ i < 8 := by omega
    have h2 : ¬ i - 8 < 4 := by omega
    simp [hi, h1, h2]

/-- The second 12-bit candidate of a three-byte group, bit by bit. -/
theorem word1_bits (y z : BitVec 8) :
    (((y >>> 4).setWidth 16 ||| z.setWidth 16 <<< 4) &&& 4095#16).toNat = y.toNat / 16 + 16 * z.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hy : y.toNat / 16 < 2 ^ 4 := by have := y.isLt; omega
  rw [BitVec.testBit_toNat, show y.toNat / 16 + 16 * z.toNat = 2 ^ 4 * z.toNat + y.toNat / 16 by ring,
    Nat.testBit_two_pow_mul_add _ hy, show y.toNat / 16 = y.toNat / 2 ^ 4 from rfl, Nat.testBit_div_two_pow]
  by_cases hi : i < 16
  · interval_cases i <;> simp [BitVec.testBit_toNat, -Nat.testBit_zero]
  · have h1 : ¬ i < 4 := by omega
    have h2 : z.toNat.testBit (i - 4) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le z.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hi, h1, h2]
    intro h
    omega

theorem word0_val (b0 b1 : U8) (i4 i5 i6 i7 v0 : I16) (h4 : i4 = UScalar.hcast .I16 b0)
    (h5 : i5 = UScalar.hcast .I16 b1) (h6 : i6.bv = i5.bv <<< 8) (h7 : i7.bv = i4.bv ||| i6.bv)
    (hv : v0.bv = i7.bv &&& 4095#16) : v0.val = ((b0.val + 256 * (b1.val % 16) : ℕ) : ℤ) := by
  have e4 : i4.bv = b0.bv.setWidth 16 := by rw [h4]; exact UScalar.hcast_bv_eq _ _
  have e5 : i5.bv = b1.bv.setWidth 16 := by rw [h5]; exact UScalar.hcast_bv_eq _ _
  have hb0 : b0.val < 256 := b0.hBounds
  have hb1 : b1.val < 256 := b1.hBounds
  have hn : v0.bv.toNat = b0.val + 256 * (b1.val % 16) := by
    rw [hv, h7, h6, e4, e5]
    exact word0_bits b0.bv b1.bv
  show v0.bv.toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [hn]; omega), hn]

theorem word1_val (b1 b2 i8 : U8) (i9 i10 i11 i12 v1 : I16) (h8 : i8.bv = b1.bv >>> 4)
    (h9 : i9 = UScalar.hcast .I16 i8) (h10 : i10 = UScalar.hcast .I16 b2) (h11 : i11.bv = i10.bv <<< 4)
    (h12 : i12.bv = i9.bv ||| i11.bv) (hv : v1.bv = i12.bv &&& 4095#16) :
    v1.val = ((b1.val / 16 + 16 * b2.val : ℕ) : ℤ) := by
  have e9 : i9.bv = (b1.bv >>> 4).setWidth 16 := by rw [h9, ← h8]; exact UScalar.hcast_bv_eq _ _
  have e10 : i10.bv = b2.bv.setWidth 16 := by rw [h10]; exact UScalar.hcast_bv_eq _ _
  have hb1 : b1.val < 256 := b1.hBounds
  have hb2 : b2.val < 256 := b2.hBounds
  have hn : v1.bv.toNat = b1.val / 16 + 16 * b2.val := by
    rw [hv, h12, h11, e9, e10]
    exact word1_bits b1.bv b2.bv
  show v1.bv.toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [hn]; omega), hn]

/-- The 12-bit candidates of whole three-byte groups, as
`mlkem_rej_uniform_vartime` reads them. -/
def cand : List U8 → List ℕ
  | b0 :: b1 :: b2 :: rest => (b0.val + 256 * (b1.val % 16)) :: (b1.val / 16 + 16 * b2.val) :: cand rest
  | _ => []

theorem leNat_cons3' (b0 b1 b2 : U8) (rest : List U8) :
    leNat (b0 :: b1 :: b2 :: rest) = b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * leNat rest := by
  simp only [leNat, List.map_cons, Nat.ofDigits_cons]
  ring

theorem wordsOfNum_add2' (n x : ℕ) :
    wordsOfNum 12 (n + 2) x = x % 4096 :: x / 4096 % 4096 :: wordsOfNum 12 n (x / 16777216) := by
  unfold wordsOfNum
  rw [List.range_succ_eq_map, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, List.cons.injEq]
  refine ⟨by norm_num, by norm_num, List.map_congr_left fun i _ => ?_⟩
  rw [show 12 * (i + 1 + 1) = 24 + 12 * i by ring, pow_add, ← Nat.div_div_eq_div_mul]
  norm_num

/-- The 12-bit words of whole three-byte groups are `cand`'s. -/
theorem words_cand (T : ℕ) : ∀ (l : List U8), l.length = 3 * T → wordsOfNum 12 (2 * T) (leNat l) = cand l := by
  induction T with
  | zero =>
    intro l hl
    have : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst this
    simp [wordsOfNum, cand]
  | succ T ih =>
    intro l hl
    match l, hl with
    | b0 :: b1 :: b2 :: rest, hl =>
      have hr : rest.length = 3 * T := by simp at hl; omega
      have h0 : b0.val < 256 := b0.hBounds
      have h1 : b1.val < 256 := b1.hBounds
      have h2 : b2.val < 256 := b2.hBounds
      rw [show 2 * (T + 1) = 2 * T + 2 by ring, wordsOfNum_add2', leNat_cons3',
        show (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * leNat rest) % 4096 =
          b0.val + 256 * (b1.val % 16) by omega,
        show (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * leNat rest) / 4096 % 4096 =
          b1.val / 16 + 16 * b2.val by omega,
        show (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * leNat rest) / 16777216 = leNat rest by omega,
        ih rest hr, cand]

theorem cand_take : ∀ (j : ℕ) (l : List U8), 3 * j + 3 ≤ l.length →
    cand (l.take (3 * j + 3)) = cand (l.take (3 * j)) ++
      [l[3 * j]!.val + 256 * (l[3 * j + 1]!.val % 16), l[3 * j + 1]!.val / 16 + 16 * l[3 * j + 2]!.val]
  | 0, b0 :: b1 :: b2 :: rest, _ => by simp [cand]
  | j + 1, b0 :: b1 :: b2 :: rest, h => by
    have h' : 3 * j + 3 ≤ rest.length := by simp at h; omega
    rw [show 3 * (j + 1) + 3 = (3 * j + 3) + 3 by ring, show 3 * (j + 1) = 3 * j + 3 by ring]
    simp only [List.take_succ_cons, cand, cand_take j rest h', List.cons_append]
    simp [show 3 * j + 3 + 1 = (3 * j + 1) + 3 by ring, show 3 * j + 3 + 2 = (3 * j + 2) + 3 by ring]
  | 0, [], h | 0, [_], h | 0, [_, _], h | j + 1, [], h | j + 1, [_], h | j + 1, [_, _], h => by
    simp at h

theorem cand_append : ∀ (l1 l2 : List U8), l1.length % 3 = 0 → cand (l1 ++ l2) = cand l1 ++ cand l2
  | [], l2, _ => by simp [cand]
  | b0 :: b1 :: b2 :: rest, l2, h => by
    simp only [List.cons_append, cand, cand_append rest l2 (by simp at h; omega)]
  | [_], _, h | [_, _], _, h => by simp at h

/-- The candidates below `q`. -/
abbrev below (L : List ℕ) : List ℕ := L.filter (· < 3329)

/-- `r`'s first `ctr` coefficients are `L`'s first, as many as fit. -/
def Kept (L : List ℕ) (r : MlkemPoly) (ctr : Usize) : Prop :=
  ctr.val = min 256 L.length ∧ ∀ i < ctr.val, (r.val[i]!).val = ((L[i]! : ℕ) : ℤ)

theorem app_get (L M : List ℕ) (i : ℕ) (h : i < L.length) : (L ++ M)[i]! = L[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem keep_spec (L : List ℕ) (r : MlkemPoly) (ctr : Usize) (v : I16) (w : ℕ) (hw : v.val = w)
    (hk : Kept L r ctr) (hlt : ctr.val < 256) :
    (if v < Q then do
        let a ← Array.update r ctr v
        let ctr2 ← ctr + 1#usize
        ok (a, ctr2)
      else ok (r, ctr)) ⦃ res => Kept (L ++ if w < 3329 then [w] else []) res.1 res.2 ⦄ := by
  obtain ⟨hc, hr⟩ := hk
  have hL : L.length = ctr.val := by omega
  have hQ : Q.val = 3329 := by rw [Q]; rfl
  split_ifs with hq hw'
  · step as ⟨a, ha⟩
    step as ⟨c2, hc2⟩
    refine ⟨by simp [hc2]; omega, fun i hi => ?_⟩
    rw [hc2] at hi
    rw [ha, array_set_get _ _ _ _ (by omega)]
    split_ifs with hi'
    · rw [hi', ← hL]; simp [hw]
    · rw [app_get _ _ _ (by omega)]; exact hr i (by omega)
  · exfalso; have : v.val < Q.val := hq; omega
  · exfalso; have : ¬ v.val < Q.val := hq; omega
  · simp only [WP.spec_ok, List.append_nil]; exact ⟨hc, hr⟩

theorem keep_full (L M : List ℕ) (r : MlkemPoly) (ctr : Usize) (hk : Kept L r ctr) (h : 256 ≤ ctr.val) :
    Kept (L ++ M) r ctr := by
  obtain ⟨hc, hr⟩ := hk
  refine ⟨by simp; omega, fun i hi => ?_⟩
  rw [app_get _ _ _ (by omega)]; exact hr i hi

theorem rej_loop_spec (input : Slice U8) (hl : input.length % 3 = 0)
    (hsz : input.length + 3 ≤ Usize.max) (r : MlkemPoly) (ctr pos : Usize) (j : ℕ)
    (hp : pos.val = 3 * j) (hj : 3 * j ≤ input.length) (hk : Kept (below (cand (input.val.take (3 * j)))) r ctr) :
    mlkem_rej_uniform_vartime_loop r input ctr pos ⦃ res =>
      Kept (below (cand input.val)) res.1 res.2 ⦄ := by
  have hlen : input.val.length = input.length := rfl
  have hsplit : ∀ j, 3 * j ≤ input.length → below (cand input.val) =
      below (cand (input.val.take (3 * j))) ++ below (cand (input.val.drop (3 * j))) := fun j hj => by
    conv_lhs => rw [← List.take_append_drop (3 * j) input.val]
    rw [cand_append _ _ (by simp; omega)]
    simp only [below, List.filter_append]
  unfold mlkem_rej_uniform_vartime_loop
  apply loop.spec_decr_nat (fun x => input.length - x.2.2.val)
    (fun x => ∃ j, x.2.2.val = 3 * j ∧ 3 * j ≤ input.length ∧
      Kept (below (cand (input.val.take (3 * j)))) x.1 x.2.1)
  · rintro ⟨r, ctr, pos⟩ ⟨j, hp, hj, hk⟩
    simp only at hp hk ⊢
    unfold mlkem_rej_uniform_vartime_loop.body
    split_ifs with hc
    · have hc' : ctr.val < 256 := by scalar_tac
      have hpmax : pos.val + 3 ≤ Usize.max := by omega
      step as ⟨i, hi⟩
      split_ifs with hle
      · have hle' : 3 * j + 3 ≤ input.length := by scalar_tac
        step as ⟨b0, hb0⟩
        step as ⟨i2, hi2⟩
        step as ⟨b1, hb1⟩
        step as ⟨i3, hi3⟩
        step as ⟨b2, hb2⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨i6, _, hi6⟩
        step as ⟨i7, _, hi7⟩
        step as ⟨v0, _, hv0⟩
        step as ⟨i8, _, hi8⟩
        step as ⟨i9, hi9⟩
        step as ⟨i10, hi10⟩
        step as ⟨i11, _, hi11⟩
        step as ⟨i12, _, hi12⟩
        step as ⟨v1, _, hv1⟩
        have w0 := word0_val b0 b1 i4 i5 i6 i7 v0 hi4 hi5 hi6 hi7 hv0
        have w1 := word1_val b1 b2 i8 i9 i10 i11 i12 v1 hi8 hi9 hi10 hi11 hi12 hv1
        have hb0' : b0 = input.val[3 * j]! := by rw [hb0, ← getElem!_pos, hp]
        have hb1' : b1 = input.val[3 * j + 1]! := by rw [hb1, ← getElem!_pos, hi2, hp]
        have hb2' : b2 = input.val[3 * j + 2]! := by rw [hb2, ← getElem!_pos, hi3, hp]
        have fin : ∀ (r2 : MlkemPoly) (ctr2 : Usize),
            Kept ((below (cand (input.val.take (3 * j))) ++
              (if b0.val + 256 * (b1.val % 16) < 3329 then [b0.val + 256 * (b1.val % 16)] else [])) ++
              (if b1.val / 16 + 16 * b2.val < 3329 then [b1.val / 16 + 16 * b2.val] else [])) r2 ctr2 →
            Kept (below (cand (input.val.take (3 * (j + 1))))) r2 ctr2 := by
          intro r2 ctr2 hk2
          rw [show 3 * (j + 1) = 3 * j + 3 by ring, cand_take j input.val (by omega), ← hb0', ← hb1', ← hb2']
          convert hk2 using 1
          simp only [below, List.filter_append, List.filter_cons, List.filter_nil, List.append_assoc]
          congr 1
          by_cases h0 : b0.val + 256 * (b1.val % 16) < 3329 <;>
            by_cases h1 : b1.val / 16 + 16 * b2.val < 3329 <;> simp [h0, h1]
        step with keep_spec _ r ctr v0 _ w0 hk hc' as ⟨r1, ctr1, hk1⟩
        split
        · rename_i hc1
          step with keep_spec _ r1 ctr1 v1 _ w1 hk1 (by scalar_tac) as ⟨r2, ctr2, hk2⟩
          exact ⟨⟨j + 1, by rw [hi, hp]; ring, by omega, fin _ _ hk2⟩, by omega⟩
        · rename_i hc1
          have : 256 ≤ ctr1.val := by scalar_tac
          simp only [bind_ok]
          exact (WP.spec_ok _).2 ⟨⟨j + 1, by rw [hi, hp]; ring, by omega, fin _ _ (keep_full _ _ _ _ hk1 this)⟩,
            by dsimp only; omega⟩
      · have hj' : 3 * j = input.length := by
          have : ¬ (pos.val + 3 ≤ input.length) := by scalar_tac
          omega
        simp only [WP.spec_ok]
        rw [show 3 * j = input.val.length by omega, List.take_length] at hk
        exact hk
    · have hc' : 256 ≤ ctr.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hsplit j hj]
      exact keep_full _ _ _ _ hk hc'
  · exact ⟨j, hp, hj, hk⟩

/-- `mlkem_rej_uniform_vartime`, of a whole number of three-byte groups,
returns how many coefficients it kept, the first 256 candidates below `q`,
and writes them, for an input at least 3 bytes short of `usize::MAX`, past
which its position would overflow. -/
theorem mlkem_rej_uniform_vartime_spec (r : MlkemPoly) (input : Slice U8) (hlen : input.length % 3 = 0)
    (hsz : input.length + 3 ≤ Usize.max) :
    mlkem_rej_uniform_vartime r input ⦃ res =>
      res.1.val = (MlKemRoutines.rejOut input.val).length ∧
        ∀ i < (MlKemRoutines.rejOut input.val).length,
          (res.2.val[i]!).val = (((MlKemRoutines.rejOut input.val)[i]! : ℕ) : ℤ) ⦄ := by
  have hl : input.val.length = input.length := rfl
  have hro : MlKemRoutines.rejOut input.val = (below (cand input.val)).take 256 := by
    unfold MlKemRoutines.rejOut
    rw [show 2 * input.val.length / 3 = 2 * (input.val.length / 3) by omega, words_cand _ _ (by omega)]
  unfold mlkem_rej_uniform_vartime
  step with rej_loop_spec input hlen hsz r 0#usize 0#usize 0 rfl (by omega) ⟨by simp [cand], by simp⟩
    as ⟨r1, ctr, hc⟩
  obtain ⟨hc, hr⟩ := hc
  step as ⟨c, hcv⟩
  have hc' : c.val = ctr.val := by
    rw [hcv, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  rw [hro]
  refine ⟨by simp [hc', hc], fun i hi => ?_⟩
  simp only [List.length_take] at hi
  rw [hr i (by omega)]
  simp [List.getElem!_eq_getElem?_getD, show i < 256 by omega]

end rind.x86_64.MlKemPortable
