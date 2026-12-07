module
public import Rind.X86_64.MlDsaRoutines
public import Rind.X86_64.MlKemCoding
public import Rind.MlDsaCoding
@[expose] public section

/-!
# ML-DSA's packings on x86_64

The Rust that packs and unpacks ML-DSA's polynomials, against FIPS 204's
encodings (`Rind.MlDsaCoding`):

* `unpack_t1_spec`: `unpack_t1` reads each 10-bit field of `t1`'s encoding,
  `SimpleBitUnpack(·, 2^10 - 1)`'s coefficient, and `t1_hat_spec` states
  `t1_hat` as FIPS 204's `NTT` of those times `2 ^ d`.
* `unpack_z_spec`: `unpack_z` reads each coefficient of `z`, `BitUnpack`'s,
  through s2n-bignum's unpacking; `ntt_all_spec` transforms each polynomial.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaPack

open MlKemCoding MlDsaRoutines

/-! ## Coefficient order -/

/-- Every position holds some NTT-domain coefficient. -/
theorem layout_surj (j : ℕ) (hj : j < 256) : ∃ p < 256, layout p = j :=
  ⟨layout j, layout_lt j hj, layout_layout j hj⟩

/-! ## Bytes and fields -/

/-- Reading a list after a write. -/
theorem list_set_getElem! {α : Type} [Inhabited α] (l : List α) {i : Nat} (j : Nat) (x : α) (hi : i < l.length) :
    (l.set i x)[j]! = if i = j then x else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split <;> simp_all

/-- An `i32` whose bits, as a number, are below `2 ^ 31` holds that number. -/
theorem i32_val_of_lt (x : I32) (h : x.bv.toNat < 2 ^ 31) : x.val = x.bv.toNat := by
  show x.bv.toInt = _
  exact BitVec.toInt_eq_toNat_of_lt (by omega)

/-- `m` bytes of a little-endian number from byte `s` are the number those
bytes encode. -/
theorem leNat_chunk (l : List U8) (s m : ℕ) :
    leNat l / 2 ^ (8 * s) % 2 ^ (8 * m) = leNat ((l.drop s).take m) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, leNat_testBit, leNat_testBit]
  by_cases ht : t < 8 * m
  · simp only [ht, decide_true, Bool.true_and]
    rw [show (t + 8 * s) / 8 = s + t / 8 by omega, show (t + 8 * s) % 8 = t % 8 by omega,
      List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take,
      List.getElem?_drop, ite_eq_left (show t / 8 < m by omega)]
  · simp only [ht, decide_false, Bool.false_and]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_take, ite_eq_right (show ¬ t / 8 < m by omega),
      Option.getD_none]
    exact (Nat.zero_testBit _).symm

/-- A concatenation's number is the high part's, shifted past the low part,
plus the low part's. -/
theorem toNat_append {m n : ℕ} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- Five bytes, as the 40-bit number they encode little-endian. -/
theorem leNat_five (b0 b1 b2 b3 b4 : U8) :
    leNat [b0, b1, b2, b3, b4] = (b4.bv ++ b3.bv ++ b2.bv ++ b1.bv ++ b0.bv).toNat := by
  simp only [leNat, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, toNat_append]
  simp only [UScalar.val]
  ring

/-- A `w`-bit field from bit `s` of a `c`-bit chunk from bit `o`. -/
theorem field_chunk (x o s w c : ℕ) (h : s + w ≤ c) :
    x / 2 ^ o % 2 ^ c / 2 ^ s % 2 ^ w = x / 2 ^ (o + s) % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases ht : t < w
  · simp [ht, show t + s < c by omega, Nat.add_assoc, Nat.add_comm s o]
  · simp [ht]

/-- The `w`-bit field of a 40-bit chunk from bit `s`, widened to 32 bits. -/
theorem extract_toNat (x : BitVec 40) (s w : ℕ) (hw : w ≤ 31) :
    ((x.extractLsb' s w).setWidth 32).toNat = x.toNat / 2 ^ s % 2 ^ w := by
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ## `t1` -/

/-- `unpack_t1`'s four 10-bit fields of five bytes. -/
theorem t1_fields (b0 b1 b2 b3 b4 : BitVec 8) :
    ((b0.setWidth 32 ||| b1.setWidth 32 <<< 8) &&& 1023#32) =
        ((b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 10).setWidth 32 ∧
      (((b1.setWidth 32).sshiftRight 2 ||| b2.setWidth 32 <<< 6) &&& 1023#32) =
        ((b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 10 10).setWidth 32 ∧
      (((b2.setWidth 32).sshiftRight 4 ||| b3.setWidth 32 <<< 4) &&& 1023#32) =
        ((b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 20 10).setWidth 32 ∧
      (((b3.setWidth 32).sshiftRight 6 ||| b4.setWidth 32 <<< 2) &&& 1023#32) =
        ((b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 30 10).setWidth 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getElem_sshiftRight] <;>
  interval_cases i <;> simp

/-- Five bytes of `l` from byte `s`. -/
theorem take_five (l : List U8) (s : ℕ) (b0 b1 b2 b3 b4 : U8) (h : s + 5 ≤ l.length)
    (h0 : l[s]! = b0) (h1 : l[s + 1]! = b1) (h2 : l[s + 2]! = b2) (h3 : l[s + 3]! = b3)
    (h4 : l[s + 4]! = b4) : (l.drop s).take 5 = [b0, b1, b2, b3, b4] := by
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  have hj5 : j < 5 := by simp at hj; omega
  rw [List.getElem_take, List.getElem_drop, ← getElem!_pos l (s + j) (by omega)]
  interval_cases j <;> simp_all

/-- `unpack_t1`'s loop writes coefficient `p` as the 10 bits of `a`'s number
from bit `10 p`. -/
theorem unpack_t1_loop_spec (a : Slice U8) (ha : 320 ≤ a.length) (iter : core.ops.range.Range Usize)
    (r : low.generic.mldsa_poly.MldsaPoly) (he : iter.end.val = 64) (hs : iter.start.val = 0) :
    mid.mldsa.unpack_t1_loop iter a r ⦃ r' => ∀ p < 256,
      (r'.val[p]!).val = ((leNat a.val / 2 ^ (10 * p) % 2 ^ 10 : ℕ) : ℤ) ⦄ := by
  unfold mid.mldsa.unpack_t1_loop
  apply WP.spec_mono (range_loop 64 (fun i (r : low.generic.mldsa_poly.MldsaPoly) =>
    ∀ p < 4 * i, (r.val[p]!).val = ((leNat a.val / 2 ^ (10 * p) % 2 ^ 10 : ℕ) : ℤ)) _ _ iter r he
    (by omega) (by rw [hs]; intro p hp; omega))
  · intro r' hr' p hp
    exact hr' p (by omega)
  · intro it r he hs hinv
    unfold mid.mldsa.unpack_t1_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only [I32.Insts.CoreConvertFromU8.from, bind_ok]
      step*
      have hlen : a.val.length = a.length := rfl
      have hX : (i14.bv ++ i11.bv ++ i8.bv ++ i5.bv ++ i2.bv).toNat =
          leNat a.val / 2 ^ (40 * it.start.val) % 2 ^ 40 := by
        rw [← leNat_five, show 40 * it.start.val = 8 * (5 * it.start.val) by ring,
          show (2 : ℕ) ^ 40 = 2 ^ (8 * 5) by norm_num, leNat_chunk]
        refine congrArg leNat (take_five _ _ _ _ _ _ _ (by omega) ?_ ?_ ?_ ?_ ?_).symm
        · rw [i2_post, getElem!_pos a.val _ (by omega)]; simp [i1_post]
        · rw [i5_post, getElem!_pos a.val _ (by omega)]; simp [i4_post, i1_post]
        · rw [i8_post, getElem!_pos a.val _ (by omega)]; simp [i7_post, i1_post]
        · rw [i11_post, getElem!_pos a.val _ (by omega)]; simp [i10_post, i1_post]
        · rw [i14_post, getElem!_pos a.val _ (by omega)]; simp [i13_post, i1_post]
      obtain ⟨f0, f1, f2, f3⟩ := t1_fields i2.bv i5.bv i8.bv i11.bv i14.bv
      have field : ∀ (x : I32) (s : ℕ), s + 10 ≤ 40 →
          x.bv = ((i14.bv ++ i11.bv ++ i8.bv ++ i5.bv ++ i2.bv).extractLsb' s 10).setWidth 32 →
          x.val = ((leNat a.val / 2 ^ (10 * (4 * it.start.val) + s) % 2 ^ 10 : ℕ) : ℤ) := by
        intro x s hs hx
        have hn := extract_toNat (i14.bv ++ i11.bv ++ i8.bv ++ i5.bv ++ i2.bv) s 10 (by norm_num)
        rw [← hx] at hn
        rw [i32_val_of_lt x (by rw [hn]; exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)),
          hn, hX, field_chunk _ _ _ _ _ hs, show 10 * (4 * it.start.val) = 40 * it.start.val by ring]
      have v0 := field i21 0 (by norm_num) (by
        simp only [i21_post1, i19_post1, i18_post1, i16_post, i17_post]
        exact f0)
      have v1 := field i27 10 (by norm_num) (by
        simp only [i27_post1, i25_post1, i22_post1, i24_post1, i17_post, i23_post]
        exact f1)
      have v2 := field i33 20 (by norm_num) (by
        simp only [i33_post1, i31_post1, i28_post1, i30_post1, i23_post, i29_post]
        exact f2)
      have v3 := field i39 30 (by norm_num) (by
        simp only [i39_post1, i37_post1, i34_post1, i36_post1, i29_post, i35_post]
        exact f3)
      refine ⟨by rw [he1]; exact he, hst, by omega, fun p hp => ?_⟩
      rw [hst] at hp
      rw [a4_post, a3_post, a2_post, a1_post]
      simp only [Std.Array.set_val_eq]
      have hr : r.val.length = 256 := r.property
      have e20 : i20.val = 4 * it.start.val := i20_post
      have e26 : i26.val = 4 * it.start.val + 1 := by rw [i26_post, e20]
      have e32 : i32.val = 4 * it.start.val + 2 := by rw [i32_post, e20]
      have e38 : i38.val = 4 * it.start.val + 3 := by rw [i38_post, e20]
      rw [e20, e26, e32, e38]
      by_cases h3 : p = 4 * it.start.val + 3
      · subst h3
        rw [getElem!_set_self _ _ _ (by simp; omega), v3]
        congr 3
      rw [getElem!_set_ne _ _ _ _ (Ne.symm h3)]
      by_cases h2 : p = 4 * it.start.val + 2
      · subst h2
        rw [getElem!_set_self _ _ _ (by simp; omega), v2]
        congr 3
      rw [getElem!_set_ne _ _ _ _ (Ne.symm h2)]
      by_cases h1 : p = 4 * it.start.val + 1
      · subst h1
        rw [getElem!_set_self _ _ _ (by simp; omega), v1]
        congr 3
      rw [getElem!_set_ne _ _ _ _ (Ne.symm h1)]
      by_cases h0 : p = 4 * it.start.val
      · subst h0
        rw [getElem!_set_self _ _ _ (by simp; omega), v0, add_zero]
      rw [getElem!_set_ne _ _ _ _ (Ne.symm h0)]
      exact hinv p (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = 64 := by omega
      rw [this] at hinv
      exact hinv

theorem unpack_t1_spec (a : Slice U8) (ha : 320 ≤ a.length) :
    mid.mldsa.unpack_t1 a ⦃ r => ∀ p < 256,
      (r.val[p]!).val = ((leNat a.val / 2 ^ (10 * p) % 2 ^ 10 : ℕ) : ℤ) ⦄ := by
  unfold mid.mldsa.unpack_t1
  simp only [mid.mldsa.N]
  step*
  exact unpack_t1_loop_spec a ha _ _ (by simp [*]) rfl

/-- `t1_hat`'s loop scales each coefficient by `2 ^ d`. -/
theorem t1_hat_loop_spec (iter : core.ops.range.Range Usize) (t1 : low.generic.mldsa_poly.MldsaPoly)
    (he : iter.end.val = 256) (hs : iter.start.val = 0)
    (hb : ∀ p < 256, 0 ≤ (t1.val[p]!).val ∧ (t1.val[p]!).val < 2 ^ 10) :
    mid.mldsa.t1_hat_loop iter t1 ⦃ r => ∀ p < 256, (r.val[p]!).val = (t1.val[p]!).val * 2 ^ 13 ⦄ := by
  unfold mid.mldsa.t1_hat_loop
  apply WP.spec_mono (range_loop 256 (fun i (r : low.generic.mldsa_poly.MldsaPoly) =>
    (∀ p < i, (r.val[p]!).val = (t1.val[p]!).val * 2 ^ 13) ∧ ∀ p, i ≤ p → p < 256 → r.val[p]! = t1.val[p]!)
    _ _ iter t1 he (by omega) ⟨by rw [hs]; intro p hp; omega, fun p _ _ => rfl⟩)
  · intro r' hr' p hp
    exact hr'.1 p hp
  · intro it r he hs hinv
    unfold mid.mldsa.t1_hat_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only [mid.mldsa.D]
      have hlen : r.val.length = 256 := r.property
      have hrj : r.val[it.start.val]! = t1.val[it.start.val]! := hinv.2 _ le_rfl (by omega)
      step*
      have hi : i.val = (t1.val[it.start.val]!).val := by
        rw [i_post, ← getElem!_pos r.val _ (by omega), hrj]
      have hi1 : i1.val = (t1.val[it.start.val]!).val * 2 ^ 13 := by
        have := hb it.start.val (by omega)
        rw [i1_post, Int.shiftLeft_eq, hi, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits]]
        apply Int.bmod_eq_of_le <;> push_cast <;> omega
      refine ⟨by rw [he1]; exact he, hst, by omega, ?_, ?_⟩
      · intro p hp
        rw [hst] at hp
        rw [a_post, Std.Array.set_val_eq]
        by_cases hpj : p = it.start.val
        · subst hpj
          rw [getElem!_set_self _ _ _ (by omega), hi1]
        · rw [getElem!_set_ne _ _ _ _ (Ne.symm hpj)]
          exact hinv.1 p (by omega)
      · intro p hp hp'
        rw [hst] at hp
        rw [a_post, Std.Array.set_val_eq, getElem!_set_ne _ _ _ _ (by omega)]
        exact hinv.2 p (by omega) hp'
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = 256 := by omega
      rw [this] at hinv
      exact hinv

theorem bitlen_t1Max : bitlen t1Max = 10 := by decide +kernel

/-- `t1_hat` is FIPS 204's `NTT` of `t1 * 2 ^ d`, for `t1` the
`SimpleBitUnpack` of `packed` (Algorithm 23), and leaves its coefficients at
most `75423752` in magnitude. -/
theorem t1_hat_spec (havx : MlDsaRoutines.HasAvx2) (packed : Slice U8) (h : packed.length = 320) :
    mid.mldsa.t1_hat packed ⦃ r =>
      nttPoly r = ntt ((simpleBitUnpack (bv packed.val) t1Max).map fun c => ofInt (c * 2 ^ d : ℕ)) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 75423752 ⦄ := by
  unfold mid.mldsa.t1_hat
  step with unpack_t1_spec packed (by omega) as ⟨t1, ht1⟩
  have hb : ∀ p < 256, 0 ≤ (t1.val[p]!).val ∧ (t1.val[p]!).val < 2 ^ 10 := by
    intro p hp
    rw [ht1 p hp]
    exact ⟨by positivity, by exact_mod_cast Nat.mod_lt _ (by norm_num)⟩
  simp only [mid.mldsa.N]
  step with t1_hat_loop_spec { start := 0#usize, «end» := 256#usize } t1 rfl rfl hb as ⟨t11, ht11⟩
  have hb11 : ∀ i < 256, |(t11.val[i]!).val| ≤ 8380416 := by
    intro i hi
    have := hb i hi
    rw [ht11 i hi, abs_of_nonneg (by omega)]
    omega
  step with mldsa_ntt_spec havx t11 hb11 as ⟨r, hr, hbr⟩
  refine ⟨?_, hbr⟩
  rw [hr]
  refine congrArg ntt (Vector.ext fun i hi => ?_)
  rw [← getElem!_pos (toPoly t11) i hi, toPoly_get t11 i hi, ht11 i hi, ht1 i hi,
    ← getElem!_pos _ i hi, Vector.getElem!_map_eq _ _ _ hi, bv,
    simpleBitUnpack_leNat _ _ _ (by simpa using hi), bitlen_t1Max, Nat.mul_comm i 10]
  push_cast
  rfl

/-! ## `z` -/

/-- `<&[T; N]>::try_from(&[T])` of a slice of `N` elements. -/
theorem try_from_ok {T : Type} (N : Usize) (s : Slice T) (h : s.length = N.val) :
    core.array.TryFromSharedArraySlice.try_from N s = ok (.Ok (Std.Array.from s.val h)) := by
  unfold core.array.TryFromSharedArraySlice.try_from
  have hs : s.len = N := UScalar.eq_of_val_eq (by rw [Slice.len_val, h])
  simp [hs]

/-- `unpack_z` reads coefficient `i` as `2 ^ bits` less the `bits + 1` bits of
`a`'s number from bit `(bits + 1) i`, for `bits` the parameter set's
`GAMMA1_BITS`. -/
theorem unpack_z_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (bits : U32)
    (hbits : P.GAMMA1_BITS = ok bits) (hb : bits.val = 17 ∨ bits.val = 19)
    (r : low.generic.mldsa_poly.MldsaPoly) (a : Slice U8) (ha : a.length = 32 * (bits.val + 1)) :
    mid.mldsa.unpack_z P r a ⦃ r' => ∀ i < 256, (r'.val[i]!).val =
      2 ^ bits.val - ((leNat a.val / 2 ^ ((bits.val + 1) * i) % 2 ^ (bits.val + 1) : ℕ) : ℤ) ⦄ := by
  unfold mid.mldsa.unpack_z
  rcases hb with h | h
  · obtain rfl : bits = 17#u32 := UScalar.eq_of_val_eq h
    simp only [hbits, bind_ok]
    split
    · simp only [try_from_ok 576#usize a (by rw [ha]; rfl), bind_ok, core.result.Result.expect]
      step with mldsa_polyz_unpack_17_spec havx r _ as ⟨r', hr'⟩
      rename_i i hi
      rw [hr' i hi]
      simp [h, Std.Array.from_val]
    · rename_i hne
      exact absurd rfl hne
  · obtain rfl : bits = 19#u32 := UScalar.eq_of_val_eq h
    simp only [hbits, bind_ok]
    split
    · rename_i heq
      exact absurd heq (by decide)
    · simp only [try_from_ok 640#usize a (by rw [ha]; rfl), bind_ok, core.result.Result.expect]
      step with mldsa_polyz_unpack_19_spec havx r _ as ⟨r', hr'⟩
      rename_i i hi
      rw [hr' i hi]
      simp [h, Std.Array.from_val]

/-- `ntt_all` is FIPS 204's `NTT` of each polynomial, for coefficients at most
`q - 1` in magnitude, and leaves them at most `75423752`. -/
theorem ntt_all_spec (havx : MlDsaRoutines.HasAvx2) (polys : Slice low.generic.mldsa_poly.MldsaPoly)
    (hb : ∀ k < polys.length, ∀ i < 256, |((polys.val[k]!).val[i]!).val| ≤ 8380416) :
    mid.mldsa.ntt_all polys ⦃ r => r.length = polys.length ∧ ∀ k < polys.length,
      nttPoly (r.val[k]!) = ntt (toPoly (polys.val[k]!)) ∧
        ∀ i < 256, |((r.val[k]!).val[i]!).val| ≤ 75423752 ⦄ := by
  unfold mid.mldsa.ntt_all mid.mldsa.ntt_all_loop
  apply WP.spec_mono (range_loop polys.length (fun j (s : Slice low.generic.mldsa_poly.MldsaPoly) =>
    s.length = polys.length ∧ (∀ k < j, nttPoly (s.val[k]!) = ntt (toPoly (polys.val[k]!)) ∧
        ∀ i < 256, |((s.val[k]!).val[i]!).val| ≤ 75423752) ∧
      ∀ k, j ≤ k → s.val[k]! = polys.val[k]!) _ _ _ polys (by simp) (by simp)
    ⟨rfl, fun k hk => by simp at hk, fun k _ => rfl⟩)
  · intro r hr
    exact ⟨hr.1, hr.2.1⟩
  · intro it s he hs hinv
    unfold mid.mldsa.ntt_all_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      obtain ⟨hlen, hdone, hrest⟩ := hinv
      have e1 : s.length = s.val.length := rfl
      have e2 : polys.length = polys.val.length := rfl
      have hj : it.start.val < polys.val.length := by rw [he] at hlt; exact hlt
      step*
      have hmp : mp = polys.val[it.start.val]! := by
        rw [mp_post, ← getElem!_pos s.val _ (by omega), hrest _ le_rfl]
      step with mldsa_ntt_spec havx mp (by rw [hmp]; exact hb _ (by omega)) as ⟨a, ha, hba⟩
      refine ⟨by rw [he1]; exact he, hst, by omega, ?_, ?_, ?_⟩
      · rw [index_mut_back_post]; simp [hlen]
      · intro k hk
        rw [hst] at hk
        rw [index_mut_back_post, Slice.set_val_eq]
        by_cases hkj : k = it.start.val
        · subst hkj
          rw [getElem!_set_self _ _ _ (by omega), ha, hmp]
          exact ⟨rfl, hba⟩
        · rw [getElem!_set_ne _ _ _ _ (Ne.symm hkj)]
          exact hdone k (by omega)
      · intro k hk
        rw [hst] at hk
        rw [index_mut_back_post, Slice.set_val_eq, getElem!_set_ne _ _ _ _ (by omega)]
        exact hrest k (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = polys.length := by rw [he] at hlt; omega
      rw [this] at hinv
      exact hinv

/-- The integers `unpack_z` reads for polynomial `k` of a signature's `z`,
`ct` bytes in, each `zp` bytes of `bits + 1`-bit fields. -/
def zInts (sig : List U8) (ct zp bits k : ℕ) (i : ℕ) : ℤ :=
  2 ^ bits - ((leNat ((sig.drop (ct + k * zp)).take zp) / 2 ^ ((bits + 1) * i) % 2 ^ (bits + 1) : ℕ) : ℤ)

theorem zInts_abs (sig : List U8) (ct zp bits k i : ℕ) : |zInts sig ct zp bits k i| ≤ 2 ^ bits := by
  unfold zInts
  have : (leNat ((sig.drop (ct + k * zp)).take zp) / 2 ^ ((bits + 1) * i) % 2 ^ (bits + 1) : ℕ) <
      2 ^ (bits + 1) := Nat.mod_lt _ (by positivity)
  have h2 : ((2 : ℕ) ^ (bits + 1) : ℤ) = 2 * 2 ^ bits := by push_cast; ring
  rw [abs_le]
  constructor <;> push_cast at * <;> omega

/-- `unpack_signature_z`'s loop unpacks each of the first `L` polynomials of
`z`, and its flag is zero just if each coefficient's magnitude is below
`gamma1 - beta`. -/
theorem unpack_signature_z_loop_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (L ZP CT : Usize) (G B : I32) (bits : U32) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B) (hbits : P.GAMMA1_BITS = ok bits)
    (hb : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1)) (hGv : G.val = 2 ^ bits.val)
    (hBv : 0 ≤ B.val ∧ B.val < G.val) (sig : Slice U8) (hsig : CT.val + L.val * ZP.val ≤ sig.length)
    (iter : core.ops.range.Range Usize) (z : Slice low.generic.mldsa_poly.MldsaPoly)
    (hz : z.length = L.val) (he : iter.end = L) (hs : iter.start.val = 0) :
    mid.mldsa.unpack_signature_z_loop P iter sig z 0#u64 ⦃ r => r.1.length = L.val ∧
      (∀ k < L.val, ∀ i < 256, ((r.1.val[k]!).val[i]!).val = zInts sig.val CT.val ZP.val bits.val k i) ∧
      (r.2.val = 0 ↔ ∀ k < L.val, ∀ i < 256, |zInts sig.val CT.val ZP.val bits.val k i| < G.val - B.val) ⦄ := by
  unfold mid.mldsa.unpack_signature_z_loop
  have hloop := range_loop (σ := Slice low.generic.mldsa_poly.MldsaPoly × U64) L.val
    (fun j s => s.1.length = L.val ∧
      (∀ k < j, ∀ i < 256, ((s.1.val[k]!).val[i]!).val = zInts sig.val CT.val ZP.val bits.val k i) ∧
      (s.2.val = 0 ↔ ∀ k < j, ∀ i < 256, |zInts sig.val CT.val ZP.val bits.val k i| < G.val - B.val))
    (fun x => mid.mldsa.unpack_signature_z_loop.body P sig x.1 x.2.1 x.2.2) ?_ iter (z, 0#u64)
    (by rw [he]) (by omega) ⟨hz, by rw [hs]; intro k hk; omega, by rw [hs]; simp⟩
  · apply WP.spec_mono hloop
    intro r hr
    exact hr
  · rintro it ⟨zs, out⟩ he' hs' ⟨hlen, hdone, hout⟩
    simp only at hlen hdone hout ⊢
    unfold mid.mldsa.unpack_signature_z_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      have hj : it.start.val < L.val := by omega
      have hsl : zs.val.length = L.val := hlen
      have hsigmax : sig.length ≤ Usize.max := sig.property
      have hmul : it.start.val * ZP.val + ZP.val ≤ L.val * ZP.val := by nlinarith
      simp only [hZ, hCT, hG, hB, bind_ok]
      step*
      step with unpack_z_spec havx P bits hbits hb mp s (by rw [s_post1, i4_post]; omega) as ⟨mp1, hmp1⟩
      have hback : (index_mut_back mp1).val = zs.val.set it.start.val mp1 := by
        rw [index_mut_back_post, Slice.set_val_eq]
      have hs' : s.val = (sig.val.drop (CT.val + it.start.val * ZP.val)).take ZP.val := by
        rw [s_post, List.slice, at_post, i2_post, i4_post, at_post, i2_post]
        congr 1
        omega
      have hz : ∀ i < 256, (mp1.val[i]!).val = zInts sig.val CT.val ZP.val bits.val it.start.val i := by
        intro i hi
        rw [hmp1 i hi, hs']
        rfl
      step as ⟨mp2, hmp2⟩
      have hmp2' : mp2 = mp1 := by
        rw [hmp2]
        simp only [hback]
        rw [List.getElem_set_self]
      have hGB : 0 < G.val - B.val ∧ G.val - B.val ≤ 2 ^ 19 := by
        rcases hb with h | h <;> rw [h] at hGv <;> omega
      step as ⟨i7, hi7⟩
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by simp [U64.max, U64.numBits]
      step with IScalar.hcast_inBounds_spec UScalarTy.U64 i7 (by
        rw [hi7, hmax]; constructor <;> omega) as ⟨i8, hi8⟩
      have habs : ∀ i < 256, |(mp2.val[i]!).val| < 2 ^ 31 := by
        intro i hi
        rw [hmp2', hz i hi]
        have := zInts_abs sig.val CT.val ZP.val bits.val it.start.val i
        have : (2 : ℤ) ^ bits.val ≤ 2 ^ 19 :=
          pow_le_pow_right₀ (by norm_num) (by rcases hb with h | h <;> omega)
        omega
      have hi8lt : i8.val < 2 ^ 31 := by
        have : (i8.val : ℤ) < 2 ^ 31 := by rw [hi8, hi7]; omega
        exact_mod_cast this
      step with chknorm_spec havx mp2 i8 hi8lt habs as ⟨i9, hi9⟩
      step as ⟨out1, hout1⟩
      refine ⟨by rw [he1]; exact he', hst, hj, ?_, ?_, ?_⟩
      · simp [Slice.length, hback, hsl]
      · intro k hk i hi
        rw [hst] at hk
        rw [hback]
        by_cases hkj : k = it.start.val
        · subst hkj
          rw [getElem!_set_self _ _ _ (by omega), hz i hi]
        · rw [getElem!_set_ne _ _ _ _ (Ne.symm hkj)]
          exact hdone k (by omega) i hi
      · have h9 : i9.val = 0 ↔ ∀ i < 256, |zInts sig.val CT.val ZP.val bits.val it.start.val i| <
            G.val - B.val := by
          rw [hi9]
          have hb8 : ((i8.val : ℕ) : ℤ) = G.val - B.val := by rw [hi8, hi7]
          split_ifs with hex
          · simp only [false_iff, not_forall, not_lt]
            obtain ⟨i, hi, hle⟩ := hex
            refine ⟨i, hi, ?_⟩
            rw [← hz i hi, ← hmp2', ← hb8]
            exact hle
          · simp only [true_iff]
            intro i hi
            push Not at hex
            have := hex i hi
            rw [hmp2', hz i hi, hb8] at this
            exact this
        rw [hst, hout1, UScalar.val_or, Nat.or_eq_zero_iff, hout, h9]
        constructor
        · rintro ⟨h1, h2⟩ k hk i hi
          by_cases hkj : k = it.start.val
          · subst hkj; exact h2 i hi
          · exact h1 k (by omega) i hi
        · intro h
          exact ⟨fun k hk => h k (by omega), h it.start.val (by omega)⟩
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = L.val := by omega
      rw [this] at hdone hout
      exact ⟨hlen, hdone, hout⟩

/-- `toPoly` reads only the first 256 coefficients. -/
theorem toPoly_eq_poly (a : Coeffs) (f : ℕ → ℤ) (h : ∀ i < 256, (a.val[i]!).val = f i) :
    toPoly a = rind.spec.s2n.mldsa.poly f := by
  unfold toPoly rind.spec.s2n.mldsa.poly
  exact congrArg Vector.ofFn (funext fun i => by rw [ints, h i.val i.isLt])

/-- `unpack_signature_z` accepts just if each coefficient of `z`'s first `L`
polynomials is below `gamma1 - beta` in magnitude, and then leaves each in the
NTT domain. -/
theorem unpack_signature_z_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (L ZP CT : Usize) (G B : I32) (bits : U32) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP)
    (hCT : P.CTILDE_LEN = ok CT) (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B)
    (hbits : P.GAMMA1_BITS = ok bits) (hb : bits.val = 17 ∨ bits.val = 19)
    (hZP : ZP.val = 32 * (bits.val + 1)) (hGv : G.val = 2 ^ bits.val) (hBv : 0 ≤ B.val ∧ B.val < G.val)
    (sig : Slice U8) (hsig : CT.val + L.val * ZP.val ≤ sig.length)
    (z : Slice low.generic.mldsa_poly.MldsaPoly) (hz : z.length = L.val) :
    mid.mldsa.unpack_signature_z P sig z ⦃ r =>
      (r.1 = true ↔ ∀ k < L.val, ∀ i < 256, |zInts sig.val CT.val ZP.val bits.val k i| < G.val - B.val) ∧
      (r.1 = true → r.2.length = L.val ∧ ∀ k < L.val,
        nttPoly (r.2.val[k]!) = ntt (rind.spec.s2n.mldsa.poly (zInts sig.val CT.val ZP.val bits.val k)) ∧
          ∀ i < 256, |((r.2.val[k]!).val[i]!).val| ≤ 75423752) ⦄ := by
  unfold mid.mldsa.unpack_signature_z
  simp only [hL, bind_ok]
  step with unpack_signature_z_loop_spec havx P L ZP CT G B bits hZ hCT hG hB hbits hb hZP hGv hBv sig hsig
    { start := 0#usize, «end» := L } z hz rfl rfl as ⟨z1, out, hl, hd, ho⟩
  split_ifs with hne
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, false_imp_iff, and_true]
    intro h
    exact (by simpa using hne : out.val ≠ 0) (ho.2 h)
  · have hout : out.val = 0 := by simpa using hne
    have h2 : (2 : ℤ) ^ bits.val ≤ 2 ^ 19 :=
      pow_le_pow_right₀ (by norm_num) (by rcases hb with h | h <;> omega)
    step with ntt_all_spec havx z1 (fun k hk i hi => by
      rw [hd k (by rw [← hl]; exact hk) i hi]
      have := zInts_abs sig.val CT.val ZP.val bits.val k i
      omega) as ⟨z2, hz2l, hz2⟩
    refine ⟨by simpa using ho.1 hout, fun _ => ⟨by rw [hz2l, hl], fun k hk => ?_⟩⟩
    obtain ⟨hn, hbd⟩ := hz2 k (by rw [hl]; exact hk)
    refine ⟨?_, hbd⟩
    rw [hn, toPoly_eq_poly _ _ (hd k hk)]

end MlDsaPack

end rind.x86_64
