module
public import Rind.X86_64.MlDsaKeyPair
@[expose] public section

/-!
# ML-DSA's expanded private key loading on x86_64

`mldsa::KeyPair::from_secret_key` loads a private key without its seed,
checking it as mldsa-native's `mld_sign_pk_from_sk` does (`SkValid`): it
decodes `sk` (FIPS 204's `skDecode`, Algorithm 25), requires `s₁` and `s₂`
within `η`, recomputes `t = NTT⁻¹(Â ∘ NTT(s₁)) + s₂` with `Â = ExpandA(ρ)`
(Algorithm 6, line 5), and requires `sk`'s `t₀` and `tr` to be those `t`
and the public key `pkEncode(ρ, t₁)` give (lines 6 to 9). It refuses a key of
the wrong length or one that fails the checks, and otherwise keeps it with
the expanded polynomials `sign_internal` reads (`Holds`), so
`MlDsaSignApi`'s `sign_*` take it, and returns that public key.
`from_secret_key_44`, `from_secret_key_65` and `from_secret_key_87` state it
for each parameter set, for any bounds within which `ExpandA(ρ)` finishes,
and `from_secret_key_44_returns` through `from_secret_key_87_returns` for
whatever it returns, for some such bounds. `keyGen_loads` shows that every key
`ML-DSA.KeyGen_internal` writes passes the checks and gives back its public
key.

`unpack_eta` is `BitUnpack(·, η, η)` (Algorithm 19), which `skDecode` applies
to `s₁` and `s₂`. As in `MlDsaApi`, the parameter sets' `Params` impls are
hand models, whose quote check covers `public_key_from_secret` too: `IsLoad`
states it.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaKeygen MlDsaVerify MlDsaComputeT MlDsaExpand MlDsaVerifyFips
  MlDsaApi MlDsaKeyPair
open Fin.CommRing rind.spec.s2n.mldsa

namespace MlDsaLoad

/-- `4 - x` of a nibble, in `i32`'s wrapping subtraction. -/
theorem wrapping_sub_small (c : I32) (x : I32) (hc : 0 ≤ c.val ∧ c.val ≤ 4) (hx : 0 ≤ x.val ∧ x.val < 16) :
    (core.num.I32.wrapping_sub c x).val = c.val - x.val := by
  rw [core.num.I32.wrapping_sub_val_eq]
  simp only [Int.bmod_def]
  split_ifs <;> omega

/-- A byte, widened to `i32`. -/
theorem i32_of_u8 (u : U8) : ((BitVec.setWidth IScalarTy.I32.numBits u.bv)#iscalar : I32).val = (u.val : ℤ) := by
  have hu : u.val < 256 := u.hBounds
  rw [i32_val_of_lt _ (by simp [BitVec.toNat_setWidth]; omega)]
  simp [BitVec.toNat_setWidth]
  omega

/-- `unpack_eta4`'s loop writes coefficient `p` as `4` less the 4 bits of
`a`'s number from bit `4 p`. -/
theorem unpack_eta4_loop_spec (a : Slice U8) (ha : 128 ≤ a.length) (iter : core.ops.range.Range Usize)
    (r : low.generic.mldsa_poly.MldsaPoly) (he : iter.end.val = 128) (hs : iter.start.val = 0) :
    mid.mldsa.unpack_eta4_loop iter a r ⦃ r' => ∀ p < 256,
      (r'.val[p]!).val = 4 - ((leNat a.val / 2 ^ (4 * p) % 2 ^ 4 : ℕ) : ℤ) ⦄ := by
  unfold mid.mldsa.unpack_eta4_loop
  apply WP.spec_mono (range_loop 128 (fun i (r : low.generic.mldsa_poly.MldsaPoly) =>
    ∀ p < 2 * i, (r.val[p]!).val = 4 - ((leNat a.val / 2 ^ (4 * p) % 2 ^ 4 : ℕ) : ℤ)) _ _ iter r he
    (by omega) (by rw [hs]; intro p hp; omega))
  · intro r' hr' p hp
    exact hr' p (by omega)
  · intro it r he hs hinv
    unfold mid.mldsa.unpack_eta4_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only [I32.Insts.CoreConvertFromU8.from, bind_ok, lift]
      step*
      have hlen : a.val.length = a.length := rfl
      have hi1 : i1.val < 256 := i1.hBounds
      have hbyte : leNat a.val / 2 ^ (8 * it.start.val) % 2 ^ 8 = i1.val := by
        rw [show (2 : ℕ) ^ 8 = 2 ^ (8 * 1) by norm_num, leNat_chunk,
          List.take_one_drop_eq_of_lt_length (by omega), i1_post]
        simp [leNat]
      have hfield : ∀ s, s + 4 ≤ 8 →
          leNat a.val / 2 ^ (8 * it.start.val + s) % 2 ^ 4 = i1.val / 2 ^ s % 2 ^ 4 := by
        intro s hs
        rw [← field_chunk _ _ _ _ 8 hs, hbyte]
      have v0 : (core.num.I32.wrapping_sub 4#i32
          (BitVec.setWidth IScalarTy.I32.numBits (i1 &&& 15#u8).bv#iscalar)).val =
          4 - ((leNat a.val / 2 ^ (4 * (2 * it.start.val)) % 2 ^ 4 : ℕ) : ℤ) := by
        have ha15 : (i1 &&& 15#u8).val = i1.val % 16 := by
          rw [UScalar.val_and]
          exact Nat.and_two_pow_sub_one_eq_mod i1.val 4
        rw [wrapping_sub_small _ _ (by decide) (by rw [i32_of_u8, ha15]; omega), i32_of_u8, ha15,
          show 4 * (2 * it.start.val) = 8 * it.start.val + 0 by ring, hfield 0 (by norm_num)]
        simp
      have v1 : (core.num.I32.wrapping_sub 4#i32
          (BitVec.setWidth IScalarTy.I32.numBits i6.bv#iscalar)).val =
          4 - ((leNat a.val / 2 ^ (4 * (2 * it.start.val + 1)) % 2 ^ 4 : ℕ) : ℤ) := by
        have h6 : i6.val = i1.val / 16 := by rw [i6_post, Nat.shiftRight_eq_div_pow]
        rw [wrapping_sub_small _ _ (by decide) (by rw [i32_of_u8, h6]; omega), i32_of_u8, h6,
          show 4 * (2 * it.start.val + 1) = 8 * it.start.val + 4 by ring, hfield 4 (by norm_num)]
        congr 2
        omega
      refine ⟨by rw [he1]; exact he, hst, by omega, fun p hp => ?_⟩
      rw [hst] at hp
      rw [a2_post, a1_post]
      simp only [Std.Array.set_val_eq]
      have hr : r.val.length = 256 := r.property
      by_cases h1 : p = 2 * it.start.val + 1
      · subst h1
        rw [list_set_getElem! _ _ _ (by simp; omega), ite_eq_left (by rw [i9_post, i5_post]), v1]
      rw [list_set_getElem! _ _ _ (by simp; omega), ite_eq_right (by rw [i9_post, i5_post]; omega)]
      by_cases h0 : p = 2 * it.start.val
      · subst h0
        rw [list_set_getElem! _ _ _ (by omega), ite_eq_left (by rw [i5_post]), v0]
      rw [list_set_getElem! _ _ _ (by omega), ite_eq_right (by rw [i5_post]; omega)]
      exact hinv p (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = 128 := by omega
      rw [this] at hinv
      exact hinv

/-- `unpack_eta4` writes coefficient `p` as `4` less the 4 bits of `a`'s
number from bit `4 p`. -/
theorem unpack_eta4_spec (a : Slice U8) (ha : 128 ≤ a.length) :
    mid.mldsa.unpack_eta4 a ⦃ r' => ∀ p < 256,
      (r'.val[p]!).val = 4 - ((leNat a.val / 2 ^ (4 * p) % 2 ^ 4 : ℕ) : ℤ) ⦄ := by
  unfold mid.mldsa.unpack_eta4
  simp only [mid.mldsa.N]
  step*
  exact unpack_eta4_loop_spec a ha _ _ (by simp [*]) rfl

/-- `unpack_eta2`'s inner loop writes coefficients `8 i` to `8 i + 7` as `2`
less each field of `t`. -/
theorem unpack_eta2_inner_spec (i : Usize) (hi : i.val < 32) (t : Std.Array I32 8#usize)
    (ht : ∀ j < 8, 0 ≤ (t.val[j]!).val ∧ (t.val[j]!).val < 8) (iter : core.ops.range.Range Usize)
    (r : low.generic.mldsa_poly.MldsaPoly) (he : iter.end.val = 8) (hs : iter.start.val = 0) :
    mid.mldsa.unpack_eta2_loop0_loop0 iter r i t ⦃ r' =>
      (∀ j < 8, (r'.val[8 * i.val + j]!).val = 2 - (t.val[j]!).val) ∧
      ∀ p, (p < 8 * i.val ∨ 8 * i.val + 8 ≤ p) → r'.val[p]! = r.val[p]! ⦄ := by
  unfold mid.mldsa.unpack_eta2_loop0_loop0
  apply WP.spec_mono (range_loop 8 (fun j (r' : low.generic.mldsa_poly.MldsaPoly) =>
    (∀ j' < j, (r'.val[8 * i.val + j']!).val = 2 - (t.val[j']!).val) ∧
      ∀ p, (p < 8 * i.val ∨ 8 * i.val + j ≤ p) → r'.val[p]! = r.val[p]!) _ _ iter r he
    (by omega) ⟨by rw [hs]; intro j hj; omega, fun p _ => rfl⟩)
  · intro r' hr'
    exact hr'
  · intro it r1 he hs hinv
    unfold mid.mldsa.unpack_eta2_loop0_loop0.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only [lift, bind_ok]
      step*
      have hr : r1.val.length = 256 := r1.property
      have htv : i1 = t.val[it.start.val]! := by rw [i1_post, getElem!_pos t.val _ (by simp; omega)]
      have hv : (core.num.I32.wrapping_sub 2#i32 i1).val = 2 - (t.val[it.start.val]!).val := by
        rw [htv]
        have := ht it.start.val (by omega)
        rw [core.num.I32.wrapping_sub_val_eq]
        simp only [Int.bmod_def]
        have e2 : (2#i32 : I32).val = 2 := rfl
        rw [e2]
        split_ifs <;> omega
      have hi4 : i4.val = 8 * i.val + it.start.val := by rw [i4_post, i3_post]
      refine ⟨by rw [he1]; exact he, hst, by omega, fun j hj => ?_, fun p hp => ?_⟩
      · rw [a_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by rw [hi4]; omega)]
        by_cases hjs : j = it.start.val
        · subst hjs
          rw [ite_eq_left (by rw [hi4]), hv]
        · rw [ite_eq_right (by rw [hi4]; omega)]
          exact hinv.1 j (by omega)
      · rw [a_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by rw [hi4]; omega),
          ite_eq_right (by rw [hi4]; omega)]
        exact hinv.2 p (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = 8 := by omega
      rw [this] at hinv
      exact hinv

/-- Three bytes, as the 24-bit number they encode little-endian. -/
theorem leNat_three (b0 b1 b2 : U8) : leNat [b0, b1, b2] = (b2.bv ++ b1.bv ++ b0.bv).toNat := by
  simp only [leNat, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, toNat_append]
  simp only [UScalar.val]
  ring

/-- Three bytes of `l` from byte `s`. -/
theorem take_three (l : List U8) (s : ℕ) (b0 b1 b2 : U8) (h : s + 3 ≤ l.length)
    (h0 : l[s]! = b0) (h1 : l[s + 1]! = b1) (h2 : l[s + 2]! = b2) : (l.drop s).take 3 = [b0, b1, b2] := by
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  have hj3 : j < 3 := by simp at hj; omega
  rw [List.getElem_take, List.getElem_drop, ← getElem!_pos l (s + j) (by omega)]
  interval_cases j <;> simp_all

/-- The 3-bit field of a 24-bit chunk from bit `s`, widened to 32 bits. -/
theorem extract24_toNat (x : BitVec 24) (s : ℕ) :
    ((x.extractLsb' s 3).setWidth 32).toNat = x.toNat / 2 ^ s % 2 ^ 3 := by
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num))]

/-- `unpack_eta2`'s eight 3-bit fields of three bytes. -/
theorem eta2_fields (b0 b1 b2 : BitVec 8) :
    (b0.setWidth 32 &&& 7#32) = ((b2 ++ b1 ++ b0).extractLsb' 0 3).setWidth 32 ∧
      ((b0.setWidth 32).sshiftRight 3 &&& 7#32) = ((b2 ++ b1 ++ b0).extractLsb' 3 3).setWidth 32 ∧
      (((b0.setWidth 32).sshiftRight 6 ||| b1.setWidth 32 <<< 2) &&& 7#32) =
        ((b2 ++ b1 ++ b0).extractLsb' 6 3).setWidth 32 ∧
      ((b1.setWidth 32).sshiftRight 1 &&& 7#32) = ((b2 ++ b1 ++ b0).extractLsb' 9 3).setWidth 32 ∧
      ((b1.setWidth 32).sshiftRight 4 &&& 7#32) = ((b2 ++ b1 ++ b0).extractLsb' 12 3).setWidth 32 ∧
      (((b1.setWidth 32).sshiftRight 7 ||| b2.setWidth 32 <<< 1) &&& 7#32) =
        ((b2 ++ b1 ++ b0).extractLsb' 15 3).setWidth 32 ∧
      ((b2.setWidth 32).sshiftRight 2 &&& 7#32) = ((b2 ++ b1 ++ b0).extractLsb' 18 3).setWidth 32 ∧
      ((b2.setWidth 32).sshiftRight 5 &&& 7#32) = ((b2 ++ b1 ++ b0).extractLsb' 21 3).setWidth 32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getElem_sshiftRight] <;>
  interval_cases i <;> simp

/-- `unpack_eta2`'s loop writes coefficient `p` as `2` less the 3 bits of
`a`'s number from bit `3 p`. -/
theorem unpack_eta2_loop_spec (a : Slice U8) (ha : 96 ≤ a.length) (iter : core.ops.range.Range Usize)
    (r : low.generic.mldsa_poly.MldsaPoly) (he : iter.end.val = 32) (hs : iter.start.val = 0) :
    mid.mldsa.unpack_eta2_loop0 iter a r ⦃ r' => ∀ p < 256,
      (r'.val[p]!).val = 2 - ((leNat a.val / 2 ^ (3 * p) % 2 ^ 3 : ℕ) : ℤ) ⦄ := by
  unfold mid.mldsa.unpack_eta2_loop0
  apply WP.spec_mono (range_loop 32 (fun i (r : low.generic.mldsa_poly.MldsaPoly) =>
    ∀ p < 8 * i, (r.val[p]!).val = 2 - ((leNat a.val / 2 ^ (3 * p) % 2 ^ 3 : ℕ) : ℤ)) _ _ iter r he
    (by omega) (by rw [hs]; intro p hp; omega))
  · intro r' hr' p hp
    exact hr' p (by omega)
  · intro it r he hs hinv
    unfold mid.mldsa.unpack_eta2_loop0.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only [I32.Insts.CoreConvertFromU8.from, bind_ok, lift]
      step*
      have hlen : a.val.length = a.length := rfl
      have hi10 : i10.bv = BitVec.setWidth 32 i2.bv := by rw [i10_post]; rfl
      have hi15 : i15.bv = BitVec.setWidth 32 i5.bv := by rw [i15_post]; rfl
      have hi24 : i24.bv = BitVec.setWidth 32 i8.bv := by rw [i24_post]; rfl
      have hX : (i8.bv ++ i5.bv ++ i2.bv).toNat = leNat a.val / 2 ^ (24 * it.start.val) % 2 ^ 24 := by
        rw [← leNat_three, show 24 * it.start.val = 8 * (3 * it.start.val) by ring,
          show (2 : ℕ) ^ 24 = 2 ^ (8 * 3) by norm_num, leNat_chunk]
        refine congrArg leNat (take_three _ _ _ _ _ (by omega) ?_ ?_ ?_).symm
        · rw [i2_post, getElem!_pos a.val _ (by omega)]; simp [i1_post]
        · rw [i5_post, getElem!_pos a.val _ (by omega)]; simp [i4_post, i1_post]
        · rw [i8_post, getElem!_pos a.val _ (by omega)]; simp [i7_post, i1_post]
      obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := eta2_fields i2.bv i5.bv i8.bv
      have field : ∀ (x : I32) (s : ℕ), s + 3 ≤ 24 →
          x.bv = ((i8.bv ++ i5.bv ++ i2.bv).extractLsb' s 3).setWidth 32 →
          x.val = ((leNat a.val / 2 ^ (3 * (8 * it.start.val) + s) % 2 ^ 3 : ℕ) : ℤ) := by
        intro x s hs hx
        have hn := extract24_toNat (i8.bv ++ i5.bv ++ i2.bv) s
        rw [← hx] at hn
        rw [i32_val_of_lt x (by rw [hn]; exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)),
          hn, hX, field_chunk _ _ _ _ _ hs, show 3 * (8 * it.start.val) = 24 * it.start.val by ring]
      have v0 := field (i10 &&& 7#i32) 0 (by norm_num) (by
        show i10.bv &&& 7#32 = _; rw [hi10]; exact f0)
      have q12 : i12.bv = (BitVec.setWidth 32 i2.bv).sshiftRight 3 := by rw [← hi10]; exact i12_post1
      have q14 : i14.bv = (BitVec.setWidth 32 i2.bv).sshiftRight 6 := by rw [← hi10]; exact i14_post1
      have q16 : i16.bv = BitVec.setWidth 32 i5.bv <<< 2 := by rw [← hi15]; exact i16_post1
      have q19 : i19.bv = (BitVec.setWidth 32 i5.bv).sshiftRight 1 := by rw [← hi15]; exact i19_post1
      have q21 : i21.bv = (BitVec.setWidth 32 i5.bv).sshiftRight 4 := by rw [← hi15]; exact i21_post1
      have q23 : i23.bv = (BitVec.setWidth 32 i5.bv).sshiftRight 7 := by rw [← hi15]; exact i23_post1
      have q25 : i25.bv = BitVec.setWidth 32 i8.bv <<< 1 := by rw [← hi24]; exact i25_post1
      have q28 : i28.bv = (BitVec.setWidth 32 i8.bv).sshiftRight 2 := by rw [← hi24]; exact i28_post1
      have q30 : i30.bv = (BitVec.setWidth 32 i8.bv).sshiftRight 5 := by rw [← hi24]; exact i30_post1
      have v1 := field (i12 &&& 7#i32) 3 (by norm_num) (by
        show i12.bv &&& 7#32 = _; rw [q12]; exact f1)
      have v2 := field ((i14 ||| i16) &&& 7#i32) 6 (by norm_num) (by
        show (i14.bv ||| i16.bv) &&& 7#32 = _; rw [q14, q16]; exact f2)
      have v3 := field (i19 &&& 7#i32) 9 (by norm_num) (by
        show i19.bv &&& 7#32 = _; rw [q19]; exact f3)
      have v4 := field (i21 &&& 7#i32) 12 (by norm_num) (by
        show i21.bv &&& 7#32 = _; rw [q21]; exact f4)
      have v5 := field ((i23 ||| i25) &&& 7#i32) 15 (by norm_num) (by
        show (i23.bv ||| i25.bv) &&& 7#32 = _; rw [q23, q25]; exact f5)
      have v6 := field (i28 &&& 7#i32) 18 (by norm_num) (by
        show i28.bv &&& 7#32 = _; rw [q28]; exact f6)
      have v7 := field (i30 &&& 7#i32) 21 (by norm_num) (by
        show i30.bv &&& 7#32 = _; rw [q30]; exact f7)
      set t := Std.Array.make 8#usize [i10 &&& 7#i32, i12 &&& 7#i32, (i14 ||| i16) &&& 7#i32, i19 &&& 7#i32,
        i21 &&& 7#i32, (i23 ||| i25) &&& 7#i32, i28 &&& 7#i32, i30 &&& 7#i32] (by simp) with htdef
      have vals : ∀ j < 8, (t.val[j]!).val =
          ((leNat a.val / 2 ^ (3 * (8 * it.start.val) + 3 * j) % 2 ^ 3 : ℕ) : ℤ) := by
        intro j hj
        interval_cases j
        · exact v0
        · exact v1
        · exact v2
        · exact v3
        · exact v4
        · exact v5
        · exact v6
        · exact v7
      have ht : ∀ j < 8, 0 ≤ (t.val[j]!).val ∧ (t.val[j]!).val < 8 := by
        intro j hj
        rw [vals j hj]
        exact ⟨by positivity, by exact_mod_cast Nat.mod_lt _ (by norm_num)⟩
      refine WP.spec_bind (unpack_eta2_inner_spec it.start (by omega) t ht _ r rfl rfl) fun r1 hr1 => ?_
      simp only [WP.spec_ok]
      refine ⟨by rw [he1]; exact he, hst, by omega, fun p hp => ?_⟩
      rw [hst] at hp
      by_cases hpi : p < 8 * it.start.val
      · rw [hr1.2 p (Or.inl hpi)]
        exact hinv p hpi
      · obtain ⟨j, rfl⟩ : ∃ j, p = 8 * it.start.val + j := ⟨p - 8 * it.start.val, by omega⟩
        rw [hr1.1 j (by omega), vals j (by omega), show 3 * (8 * it.start.val + j) =
          3 * (8 * it.start.val) + 3 * j by ring]
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = 32 := by omega
      rw [this] at hinv
      exact hinv

/-- `unpack_eta2` writes coefficient `p` as `2` less the 3 bits of `a`'s
number from bit `3 p`. -/
theorem unpack_eta2_spec (a : Slice U8) (ha : 96 ≤ a.length) :
    mid.mldsa.unpack_eta2 a ⦃ r' => ∀ p < 256,
      (r'.val[p]!).val = 2 - ((leNat a.val / 2 ^ (3 * p) % 2 ^ 3 : ℕ) : ℤ) ⦄ := by
  unfold mid.mldsa.unpack_eta2
  simp only [mid.mldsa.N]
  step*
  exact unpack_eta2_loop_spec a ha _ _ (by simp [*]) rfl

/-- `unpack_eta` is `BitUnpack(a, η, η)` (Algorithm 19), for `η` the
parameter set's `ETA`. -/
theorem unpack_eta_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (E : I32)
    (hE : P.ETA = ok E) (hEv : E.val = 2 ∨ E.val = 4) (r : low.generic.mldsa_poly.MldsaPoly) (a : Slice U8)
    (ha : a.length = 32 * bitlen (2 * E.val.toNat)) :
    mid.mldsa.unpack_eta P r a ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = (bitUnpack (bv a.val) E.val.toNat E.val.toNat)[i]! ⦄ := by
  unfold mid.mldsa.unpack_eta
  simp only [hE, bind_ok]
  rcases hEv with h | h
  · obtain rfl : E = 2#i32 := IScalar.eq_of_val_eq h
    have hb : bitlen (2 + 2) = 3 := by decide
    simp only [show (2#i32 : I32).val.toNat = 2 from rfl] at ha ⊢
    refine WP.spec_mono (unpack_eta2_spec a (by rw [ha]; decide)) fun r' hr' i hi => ?_
    rw [hr' i hi, bv, bitUnpack_leNat _ _ _ _ hi, hb, mul_comm 3 i]
    rfl
  · obtain rfl : E = 4#i32 := IScalar.eq_of_val_eq h
    have hb : bitlen (4 + 4) = 4 := by decide
    simp only [show (4#i32 : I32).val.toNat = 4 from rfl] at ha ⊢
    split
    · rename_i heq
      exact absurd heq (by decide)
    · refine WP.spec_mono (unpack_eta4_spec a (by rw [ha]; decide)) fun r' hr' i hi => ?_
      rw [hr' i hi, bv, bitUnpack_leNat _ _ _ _ hi, hb, mul_comm 4 i]
      rfl

/-- A coefficient of `BitUnpack(v, η, η)` of rind's bytes lies within `15`,
for `η` of 2 or 4. -/
theorem unpack_bound (l : List U8) (η : ℕ) (hη : η = 2 ∨ η = 4) (c : ℕ) (hc : c < 256) :
    |(bitUnpack (bv l) η η)[c]!| ≤ 15 := by
  rw [bv, bitUnpack_leNat _ _ _ _ hc]
  have hb : bitlen (η + η) ≤ 4 := by rcases hη with rfl | rfl <;> decide
  have h2 : leNat l / 2 ^ (c * bitlen (η + η)) % 2 ^ bitlen (η + η) < 16 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hb)
  have hη4 : η ≤ 4 := by omega
  rw [abs_le]
  constructor <;> omega

/-- `sk`'s `i`th polynomial of `s₁ ‖ s₂`, unpacked: `BitUnpack` of the `EP`
bytes from byte `128 + EP i`. -/
def skEta (sk : List U8) (EP η i : ℕ) : IPoly :=
  bitUnpack (bv ((sk.drop (128 + EP * i)).take EP)) η η

/-- `public_key_from_secret`'s loop unpacks the `n` polynomials of `s₁ ‖ s₂`
into `expanded` from `kl`, and its flag is zero just if each coefficient lies
within `η`. -/
theorem pkfs_loop_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (EP : Usize) (E : I32)
    (hE : P.ETA = ok E) (hEP : P.ETA_PACKED = ok EP) (hEv : E.val = 2 ∨ E.val = 4)
    (hEPv : EP.val = 32 * bitlen (2 * E.val.toNat)) (n : ℕ) (hn : n ≤ 15) (sk : Slice U8)
    (hskl : 128 + EP.val * n ≤ sk.length) (kl : Usize) (expanded : Slice Coeffs)
    (hel : kl.val + n ≤ expanded.length) (iter : core.ops.range.Range Usize) (he : iter.end.val = n)
    (hs : iter.start.val = 0) :
    mid.mldsa.public_key_from_secret_loop P iter sk expanded kl 0#u64 ⦃ r =>
      r.1.length = expanded.length ∧
      (∀ i < n, ∀ c < 256, ((r.1.val[kl.val + i]!).val[c]!).val = (skEta sk.val EP.val E.val.toNat i)[c]!) ∧
      (∀ j, (j < kl.val ∨ kl.val + n ≤ j) → r.1.val[j]! = expanded.val[j]!) ∧
      (r.2.val = 0 ↔ ∀ i < n, ∀ c < 256, |(skEta sk.val EP.val E.val.toNat i)[c]!| ≤ E.val) ⦄ := by
  unfold mid.mldsa.public_key_from_secret_loop
  have hη : E.val.toNat = 2 ∨ E.val.toNat = 4 := by omega
  have hEP8 : EP.val ≤ 128 := by rw [hEPv]; rcases hη with h | h <;> rw [h] <;> decide
  have hloop := range_loop (σ := Slice Coeffs × U64) n
    (fun i st => st.1.length = expanded.length ∧
      (∀ i' < i, ∀ c < 256, ((st.1.val[kl.val + i']!).val[c]!).val = (skEta sk.val EP.val E.val.toNat i')[c]!) ∧
      (∀ j, (j < kl.val ∨ kl.val + i ≤ j) → st.1.val[j]! = expanded.val[j]!) ∧
      (st.2.val = 0 ↔ ∀ i' < i, ∀ c < 256, |(skEta sk.val EP.val E.val.toNat i')[c]!| ≤ E.val))
    (fun x => mid.mldsa.public_key_from_secret_loop.body P sk kl x.1 x.2.1 x.2.2) ?_ iter (expanded, 0#u64)
    he (by omega) ⟨rfl, by rw [hs]; intro i' hi'; omega, fun j _ => rfl, by rw [hs]; simp⟩
  · apply WP.spec_mono hloop
    intro r hr
    exact hr
  · rintro it ⟨ex, out⟩ he' hs' ⟨hlen, hdone, hrest, hout⟩
    simp only at hlen hdone hrest hout ⊢
    unfold mid.mldsa.public_key_from_secret_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      have hj : it.start.val < n := by omega
      have hexl : ex.val.length = expanded.length := hlen
      have hmul : it.start.val * EP.val + EP.val ≤ n * EP.val := by nlinarith
      have hskmax : sk.length ≤ Usize.max := sk.property
      have hexmax : expanded.length ≤ Usize.max := expanded.property
      simp only [hEP, hE, bind_ok, lift]
      step as ⟨i2, hi2⟩
      step with sk_s_spec as ⟨i3, hi3⟩
      step as ⟨at', hat⟩
      step as ⟨i4, hi4⟩
      step with Slice.index_mut_usize_spec ex i4 (by rw [hi4]; show _ < ex.length; omega)
        as ⟨mp, back, hmp, hback⟩
      step as ⟨i5, hi5⟩
      step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at', «end» := i5 } sk
        (by show at'.val ≤ i5.val; omega) (by show i5.val ≤ sk.length; rw [hi5, hat, hi3, hi2]; nlinarith)
        as ⟨s, hs1, hsl⟩
      step with unpack_eta_spec P E hE hEv mp s (by rw [hsl, ← hEPv]; show i5.val - at'.val = _; omega)
        as ⟨mp1, hmp1⟩
      have hs' : s.val = (sk.val.drop (128 + EP.val * it.start.val)).take EP.val := by
        rw [hs1, List.slice, hat, hi3, hi2, hi5, hat, hi3, hi2]
        congr 2 <;> ring_nf
        omega
      have hz : ∀ c < 256, (mp1.val[c]!).val = (skEta sk.val EP.val E.val.toNat it.start.val)[c]! := by
        intro c hc
        rw [hmp1 c hc, hs']
        rfl
      have hbk : (back mp1).val = ex.val.set i4.val mp1 := by rw [hback, Slice.set_val_eq]
      step with Slice.index_usize_spec (back mp1) i4 (by
        show _ < (back mp1).val.length; rw [hbk, List.length_set, hi4]; omega) as ⟨mp2, hmp2⟩
      have hmp2' : mp2 = mp1 := by rw [hmp2]; simp only [hbk]; rw [List.getElem_set_self]
      have hEb : E.val ≤ 4 := by omega
      step as ⟨i7, hi7⟩
      set i8 := IScalar.hcast UScalarTy.U64 i7 with hi8d
      have hi8 : (i8.val : ℤ) = E.val + 1 := by
        rw [hi8d, IScalar.hcast_val_eq, hi7]
        have h64 : ((2 : ℤ) ^ UScalarTy.U64.numBits) = 18446744073709551616 := by simp [UScalarTy.numBits]
        rw [h64, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      have habs : ∀ c < 256, |(mp2.val[c]!).val| < 2 ^ 31 := by
        intro c hc
        rw [hmp2', hz c hc]
        have := unpack_bound ((sk.val.drop (128 + EP.val * it.start.val)).take EP.val) _ hη c hc
        exact lt_of_le_of_lt this (by norm_num)
      have hi8lt : i8.val < 2 ^ 31 := by
        have : (i8.val : ℤ) < 2 ^ 31 := by rw [hi8]; omega
        exact_mod_cast this
      step with chknorm_spec havx mp2 i8 hi8lt habs as ⟨i9, hi9⟩
      refine ⟨by rw [he1]; exact he', hst, hj, ?_, ?_, ?_, ?_⟩
      · simp [Slice.length, hbk, hexl]
      · intro k hk c hc
        rw [hst] at hk
        rw [hbk, hi4]
        by_cases hkj : k = it.start.val
        · subst hkj
          rw [getElem!_set_self _ _ _ (by omega), hz c hc]
        · rw [getElem!_set_ne _ _ _ _ (by omega)]
          exact hdone k (by omega) c hc
      · intro j hj'
        rw [hst] at hj'
        rw [hbk, hi4, getElem!_set_ne _ _ _ _ (by omega)]
        exact hrest j (by omega)
      · have h9 : i9.val = 0 ↔ ∀ c < 256, |(skEta sk.val EP.val E.val.toNat it.start.val)[c]!| ≤ E.val := by
          rw [hi9]
          have hb8 : (((IScalar.hcast UScalarTy.U64 i7).val : ℕ) : ℤ) = E.val + 1 := hi8
          split_ifs with hex
          · simp only [false_iff, not_forall, not_le]
            obtain ⟨c, hc, hle⟩ := hex
            refine ⟨c, hc, ?_⟩
            rw [← hz c hc, ← hmp2']
            omega
          · simp only [true_iff]
            intro c hc
            push Not at hex
            have := hex c hc
            rw [hmp2', hz c hc, hb8] at this
            omega
        rw [hst, UScalar.val_or, Nat.or_eq_zero_iff, hout, h9]
        constructor
        · rintro ⟨h1, h2⟩ k hk c hc
          by_cases hkj : k = it.start.val
          · subst hkj; exact h2 c hc
          · exact h1 k (by omega) c hc
        · intro h
          exact ⟨fun k hk => h k (by omega), h it.start.val (by omega)⟩
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = n := by omega
      rw [this] at hdone hrest hout
      exact ⟨hlen, hdone, hrest, hout⟩

theorem bv_eq_iff (l l' : List U8) : bv l = bv l' ↔ l = l' := by
  constructor
  · exact fun e => List.map_injective_iff.mpr (fun a b hab => by cases a; cases b; simp_all) e
  · intro e; rw [e]

/-- `skDecode`'s `s₁` is `skEta`'s polynomials `0` to `ℓ`. -/
theorem skDecode_s1 (p : Params) (sk : List U8) :
    (skDecode p (bv sk)).2.2.2.1 = (List.range p.ℓ).map (skEta sk (32 * bitlen (2 * p.η)) p.η) := by
  simp only [skDecode, pieces, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [skEta, bv, List.map_take, List.map_drop]

/-- `skDecode`'s `s₂` is `skEta`'s polynomials `ℓ` to `ℓ + k`. -/
theorem skDecode_s2 (p : Params) (sk : List U8) :
    (skDecode p (bv sk)).2.2.2.2.1 =
      (List.range p.k).map (fun i => skEta sk (32 * bitlen (2 * p.η)) p.η (p.ℓ + i)) := by
  simp only [skDecode, pieces, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [skEta, bv, List.map_take, List.map_drop, Nat.mul_add, Nat.add_assoc]

/-- The public key `pkEncode(ρ, t₁)` that private key `sk`'s `ρ`, `s₁` and `s₂`
give, with `t = NTT⁻¹(Â ∘ NTT(s₁)) + s₂` (Algorithm 6, lines 5 to 8). -/
def pkOfSk (p : Params) (Ahat : List (List Poly)) (sk : List Byte) : List Byte :=
  let (ρ, _, _, s₁, s₂, _) := skDecode p sk
  pkEncode ρ ((tVec Ahat s₁ s₂).map fun ti => ti.map fun c => (power2Round c).1.toNat)

/-- Private key `sk` passes the checks mldsa-native's `mld_sign_pk_from_sk`
makes: its `s₁` and `s₂` lie within `η`, and its `t₀` and `tr` are those its
`ρ`, `s₁` and `s₂` give (Algorithm 6, lines 5 to 9). -/
def SkValid (p : Params) (Ahat : List (List Poly)) (sk : List Byte) : Prop :=
  let (_, _, tr, s₁, s₂, _) := skDecode p sk
  (∀ i < p.ℓ, ∀ c < 256, |(s₁[i]!)[c]!| ≤ (p.η : ℤ)) ∧ (∀ i < p.k, ∀ c < 256, |(s₂[i]!)[c]!| ≤ (p.η : ℤ)) ∧
    sk.drop (128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k)) =
      ((tVec Ahat s₁ s₂).map fun ti => ti.map fun c => (power2Round c).2).flatMap
        (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1))) ∧
    tr = H (pkOfSk p Ahat sk) 64

theorem pkOfSk_eq (p : Params) (Ahat : List (List Poly)) (sk : List Byte) :
    pkOfSk p Ahat sk = pkEncode (skDecode p sk).1 ((tVec Ahat (skDecode p sk).2.2.2.1
      (skDecode p sk).2.2.2.2.1).map fun ti => ti.map fun c => (power2Round c).1.toNat) := rfl

theorem skValid_eq (p : Params) (Ahat : List (List Poly)) (sk : List Byte) :
    SkValid p Ahat sk ↔
      (∀ i < p.ℓ, ∀ c < 256, |((skDecode p sk).2.2.2.1[i]!)[c]!| ≤ (p.η : ℤ)) ∧
      (∀ i < p.k, ∀ c < 256, |((skDecode p sk).2.2.2.2.1[i]!)[c]!| ≤ (p.η : ℤ)) ∧
      sk.drop (128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k)) =
        ((tVec Ahat (skDecode p sk).2.2.2.1 (skDecode p sk).2.2.2.2.1).map
          fun ti => ti.map fun c => (power2Round c).2).flatMap (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1))) ∧
      (skDecode p sk).2.2.1 = H (pkOfSk p Ahat sk) 64 := Iff.rfl

/-- `skDecode`'s `t₀` is the `t₀` whose packing follows `s₂`, when its
coefficients lie in `[-2^12 + 1, 2^12]`. -/
theorem skDecode_t0 (p : Params) (sk : List Byte) (t0 : List IPoly) (o : ℕ)
    (ho : o = 128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k)) (hl : o ≤ sk.length) (ht0l : t0.length = p.k)
    (hb : ∀ t ∈ t0, ∀ i < 256, -(2 ^ (d - 1) - 1 : ℤ) ≤ t[i]! ∧ t[i]! ≤ 2 ^ (d - 1))
    (h : sk.drop o = t0.flatMap (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1)))) :
    (skDecode p sk).2.2.2.2.2 = t0 := by
  have hT : ∀ t : IPoly, (bitPack t (2 ^ (d - 1) - 1) (2 ^ (d - 1))).length = 32 * d := fun t => by
    rw [rind.spec.mldsa.bitPack_length]; decide
  have e0 := pieces_flatMap (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1))) (32 * d) (sk.take o) [] t0
    (fun t _ => hT t)
  rw [List.append_nil, ← h, List.take_append_drop, List.length_take, min_eq_left hl, ht0l] at e0
  unfold skDecode
  dsimp only
  rw [show 128 + 32 * bitlen (2 * p.η) * p.ℓ + 32 * bitlen (2 * p.η) * p.k = o by rw [ho]; ring, e0,
    List.map_map]
  exact (List.map_congr_left fun t ht => bitUnpack_bitPack t _ _ (by
      intro i hi; have := hb t ht i hi
      simp only [show d = 13 from rfl] at this ⊢; norm_num at this ⊢; exact this)).trans (List.map_id' _)

set_option maxHeartbeats 1000000 in
/-- `public_key_from_secret` writes the public key private key `sk` gives, and
returns `true` just if `sk` passes mldsa-native's checks, leaving in `expanded`
what `sign_internal` reads of it. -/
theorem public_key_from_secret_spec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K L EP : Usize) (E : I32)
    (hK : P.K = ok K) (hL : P.L = ok L) (hE : P.ETA = ok E) (hEP : P.ETA_PACKED = ok EP)
    (hKv : K.val ≤ 8) (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hEv : E.val = 2 ∨ E.val = 4)
    (hEPv : EP.val = 32 * bitlen (2 * E.val.toNat))
    (sk pk : Slice U8) (expanded : Slice Coeffs)
    (hskl : sk.length = 128 + EP.val * (L.val + K.val) + 416 * K.val)
    (hpkl : pk.length = 32 + 320 * K.val)
    (hel : expanded.length = K.val * L.val + L.val + K.val + K.val)
    (p : Params) (b : Bounds) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpη : p.η = E.val.toNat)
    (Ahat : List (List Poly)) (hA : expandA p b ((bv sk.val).take 32) = some Ahat) :
    mid.mldsa.public_key_from_secret P sk pk expanded ⦃ r =>
      bv r.2.1.val = pkOfSk p Ahat (bv sk.val) ∧ r.2.1.length = pk.length ∧
      (r.1 = true ↔ SkValid p Ahat (bv sk.val)) ∧ (r.1 = true → Holds p b (bv sk.val) r.2.2) ⦄ := by
  obtain ⟨hAl, hArow⟩ := expandA_lengths p b _ Ahat hA
  have hL7 : L.val ≤ 7 := by omega
  have hL4 : 4 ≤ L.val := by omega
  have hE4 : E.val ≤ 4 := by omega
  have hηE : (p.η : ℤ) = E.val := by rw [hpη]; omega
  have hη : p.η = 2 ∨ p.η = 4 := by omega
  have hEP8 : EP.val ≤ 128 := by
    rw [hEPv]; rcases hEv with h2 | h2 <;> rw [h2] <;> decide
  have hEPp : EP.val = 32 * bitlen (2 * p.η) := by rw [hEPv, hpη]
  have hct := compute_t_spec havx P K L hK hL hKv hLv
  have hloop := pkfs_loop_spec havx P EP E hE hEP hEv hEPv
  unfold mid.mldsa.public_key_from_secret
  obtain ⟨g, hg⟩ := hmcdt
  simp only [hg, hK, hL, bind_ok, lift, Std.Array.to_slice_mut, mid.mldsa.SEED_LEN]
  have hskl' : sk.val.length = sk.length := rfl
  have hexl : expanded.val.length = expanded.length := rfl
  have hpkl' : pk.val.length = pk.length := rfl
  have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv hL7
  have hr32 : (Std.Array.repeat 32#usize 0#u8).to_slice.length = 32 := by
    simp [Slice.length, Std.Array.to_slice]
  step as ⟨sr, hsr, hsrl⟩
  replace hsrl : sr.length = 32 := by rw [hsrl]
  step with core.slice.Slice.copy_from_slice.step_spec _ (Std.Array.repeat 32#usize 0#u8).to_slice sr
    (by simp [hsrl, Std.Array.to_slice]) as ⟨s2, hs2⟩
  subst s2
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step with hloop i3.val (by rw [hi3]; omega) sk (by rw [hi3, hskl]; omega) i2 expanded
    (by rw [hi3, hi2, hel]; omega) { start := 0#usize, «end» := i3 } rfl (by simp) as ⟨ex1, oor, hex1l, hex1s, hex1r, hoor⟩
  have hη' : E.val.toNat = 2 ∨ E.val.toNat = 4 := by omega
  have hex1l' : ex1.val.length = expanded.length := hex1l
  step as ⟨i4, hi4⟩
  step as ⟨s3, back3, hs3, hs3l, hback3⟩
  replace hs3l : s3.length = L.val := by rw [hs3l, hi4, hi2]; clear * -; omega
  have hs3g : ∀ j < L.val, s3.val[j]! = ex1.val[i2.val + j]! := by
    intro j hj
    rw [hs3, slice_get _ _ _ _ (by clear * - hj hi4; omega) (by clear * - hex1l' hel hi4 hi2; omega)]
  have hs3e : ∀ j < L.val, ∀ c < 256, ((s3.val[j]!).val[c]!).val = (skEta sk.val EP.val E.val.toNat j)[c]! := by
    intro j hj c hc
    rw [hs3g j hj, hex1s j (by clear * - hj hi3; omega) c hc]
  step with ntt_all_spec havx s3 (fun j hj c hc => by
      have hj' : j < L.val := by rw [hs3l] at hj; exact hj
      rw [hs3e j hj' c hc]
      exact le_trans (unpack_bound _ _ hη' c hc) (by norm_num)) as ⟨s4, hs4l, hs4⟩
  step as ⟨s5, back5, hs5, hs5l, hback5⟩
  replace hs5l : s5.length = 32 := by rw [hs5l]
  have hrho : ((Std.Array.repeat 32#usize 0#u8).from_slice sr).val = sr.val := Std.Array.from_slice_val _ _ hsrl
  step with core.slice.Slice.copy_from_slice.step_spec _ s5 ((Std.Array.repeat 32#usize 0#u8).from_slice sr).to_slice
    (by rw [hs5l]; simp [Std.Array.to_slice]) as ⟨s7, hs7⟩
  subst s7
  have hb3l : (back3 s4).length = expanded.length := by
    rw [hback3, Slice.setSlice!_length, hex1l]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i2 } (back3 s4)
    (by show i2.val ≤ (back3 s4).length; rw [hb3l, hel, hi2]; clear * -; omega) as ⟨s8, back8, hs8, hs8l, hback8⟩
  have hrhov : bv ((Std.Array.repeat 32#usize 0#u8).from_slice sr).val = (bv sk.val).take 32 := by
    rw [hrho, hsr, List.slice, List.drop_zero, Nat.sub_zero, bv, List.map_take]
    rfl
  step with expand_a_spec havx h P K L hK hL hKv ⟨by clear * - hL4; omega, by clear * - hL7; omega⟩ _ s8
    (by rw [hs8l, hi2]) p b hpk hpl Ahat (by rw [hrhov]; exact hA) as ⟨s9, hs9l, hs9⟩
  have t0p_eq : mid.mldsa.T0_PACKED = 416#usize := by unfold mid.mldsa.T0_PACKED; rfl
  rw [t0p_eq]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have hb8l : (back8 s9).length = expanded.length := by
    rw [show (back8 s9).length = (back8 s9).val.length from rfl, hback8, List.length_setSlice!,
      show (back3 s4).val.length = (back3 s4).length from rfl, hb3l]
  step with core.slice.Slice.split_at_mut.spec (back8 s9) i7 (by rw [hb8l, hi7, hi6, hi2, hel]; clear * -; omega)
    as ⟨s10, t0, sback, hs10l, ht0l, hs10, ht0, hsback⟩
  replace ht0l : t0.length = K.val := by rw [ht0l, hb8l, hi7, hi6, hi2, hel]; clear * -; omega
  have hb5l : (back5 ((Std.Array.repeat 32#usize 0#u8).from_slice sr).to_slice).length = pk.length := by
    rw [show (back5 _).length = (back5 ((Std.Array.repeat 32#usize 0#u8).from_slice sr).to_slice).val.length from rfl,
      hback5, List.length_setSlice!, hpkl']
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := 32#usize }
    (back5 ((Std.Array.repeat 32#usize 0#u8).from_slice sr).to_slice)
    (by show 32 ≤ (back5 _).length; rw [hb5l, hpkl]; clear * -; omega)
    as ⟨s11, back11, hs11, hs11l, hback11⟩
  replace hs11l : s11.length = 320 * K.val := by rw [hs11l, hb5l, hpkl]; clear * -; omega
  step as ⟨s12, back12, hs12, hs12l, hback12⟩
  obtain ⟨s1, hs1d⟩ : ∃ x : List IPoly, x = (List.range L.val).map (skEta sk.val EP.val E.val.toNat) := ⟨_, rfl⟩
  obtain ⟨s2, hs2d⟩ : ∃ x : List IPoly,
    x = (List.range K.val).map (fun i => skEta sk.val EP.val E.val.toNat (L.val + i)) := ⟨_, rfl⟩
  obtain ⟨s1Hat, hs1Hat⟩ : ∃ x : List Poly, x = s1.map fun s => ntt (toRq s) := ⟨_, rfl⟩
  have hs1l : s1.length = L.val := by simp [hs1d]
  have hs2l : s2.length = K.val := by simp [hs2d]
  have hs1Hatl : s1Hat.length = L.val := by rw [hs1Hat, List.length_map, hs1l]
  have hs1g : ∀ j < L.val, s1[j]! = skEta sk.val EP.val E.val.toNat j := fun j hj => by
    simp [hs1d, getElem!_pos, hj]
  have hs2g : ∀ j < K.val, s2[j]! = skEta sk.val EP.val E.val.toNat (L.val + j) := fun j hj => by
    simp [hs2d, getElem!_pos, hj]
  have hArowK : ∀ i < K.val, (Ahat[i]!).length = L.val := fun i hi => by rw [hArow i (by rw [hpk]; exact hi), hpl]
  have hs10l' : s10.length = K.val * L.val + L.val + K.val := by rw [hs10l, hi7, hi6, hi2]
  have hs9l' : s9.length = K.val * L.val := by rw [hs9l, hs8l, hi2]
  have hs4v : s4.val.length = L.val := by rw [show s4.val.length = s4.length from rfl, hs4l, hs3l]
  have hs10g : ∀ j < K.val * L.val + L.val + K.val, s10.val[j]! = (back8 s9).val[j]! := fun j hj => by
    rw [hs10, take_get _ _ _ (by rw [hi7, hi6, hi2]; clear * - hj; omega)]
  have hb8 : ∀ j, s9.length ≤ j → (back8 s9).val[j]! = (back3 s4).val[j]! := by
    intro j hj
    rw [hback8, List.getElem!_setSlice!_suffix _ _ _ _ (by simp only [Nat.zero_add]; exact hj)]
  have hb3 : ∀ j < L.val, (back3 s4).val[i2.val + j]! = s4.val[j]! := by
    intro j hj
    rw [hback3, Slice.setSlice!_val, List.getElem!_setSlice!_middle _ _ _ _ ⟨by clear * -; omega,
      by clear * - hs4v hj; omega, by clear * - hex1l' hel hi2 hj; omega⟩, Nat.add_sub_cancel_left]
  have hb3' : ∀ j < K.val, (back3 s4).val[i2.val + L.val + j]! = ex1.val[i2.val + (L.val + j)]! := by
    intro j hj
    rw [hback3, Slice.setSlice!_val, List.getElem!_setSlice!_suffix _ _ _ _ (by clear * - hs4v; omega),
      Nat.add_assoc]
  have hAx : ∀ i < K.val, ∀ j < L.val, ∀ c < 256,
      (nttPoly (s10.val[i * L.val + j]!))[c]! = ((Ahat[i]!)[j]!)[c]! ∧
        |((s10.val[i * L.val + j]!).val[c]!).val| ≤ 8380416 := by
    intro i hi j hj c hc
    have hidx : i * L.val + j < K.val * L.val := by
      have := Nat.mul_le_mul_right L.val (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this
      clear * - this hj
      omega
    have hs9v : s9.val.length = K.val * L.val := hs9l'
    have hb3v : (back3 s4).val.length = expanded.length := hb3l
    have hval : ∀ c < 256, ((s10.val[i * L.val + j]!).val[layout c]!).val = ((((Ahat[i]!)[j]!)[c]!).val : ℤ) :=
      fun c hc => by
        rw [hs10g _ (by clear * - hidx; omega), hback8,
          List.getElem!_setSlice!_middle _ _ _ _ ⟨Nat.zero_le _, by rw [Nat.sub_zero, hs9v]; exact hidx, by
            rw [hb3v, hel]; clear * - hidx; omega⟩, Nat.sub_zero, hs9 i hi j hj c hc]
    refine ⟨by rw [nttPoly_get _ _ hc, hval c hc, ofInt_eq_cast, zq_cast], ?_⟩
    obtain ⟨c, hc', rfl⟩ := layout_surj c hc
    rw [hval c hc']
    have hlt := (((Ahat[i]!)[j]!)[c]!).isLt
    have hq : q = 8380417 := rfl
    rw [abs_of_nonneg (by positivity)]
    clear * - hlt hq
    omega
  have hS1x : ∀ j < L.val, ∀ c < 256, (nttPoly (s10.val[K.val * L.val + j]!))[c]! = (s1Hat[j]!)[c]! ∧
      |((s10.val[K.val * L.val + j]!).val[c]!).val| ≤ 75423752 := by
    intro j hj c hc
    rw [hs10g _ (by clear * - hj; omega), hb8 _ (by rw [hs9l']; clear * -; omega), ← hi2, hb3 j hj]
    have hj' : j < s3.length := by rw [hs3l]; exact hj
    obtain ⟨hn, hnb⟩ := hs4 j hj'
    rw [hn, toPoly_toRq _ (s1[j]!) (fun k hk => by rw [hs3e j hj k hk, hs1g j hj]), hs1Hat,
      list_map_get (fun s => ntt (toRq s)) s1 j (by rw [hs1l]; exact hj)]
    exact ⟨rfl, hnb c hc⟩
  have hS2x : ∀ i < K.val, ∀ c < 256, ((s10.val[K.val * L.val + L.val + i]!).val[c]!).val = (s2[i]!)[c]! ∧
      |(s2[i]!)[c]!| ≤ 15 := by
    intro i hi c hc
    rw [hs10g _ (by clear * - hi; omega), hb8 _ (by rw [hs9l']; clear * -; omega), ← hi2, hb3' i hi,
      hex1s (L.val + i) (by rw [hi3]; clear * - hi; omega) c hc, hs2g i hi]
    exact ⟨rfl, unpack_bound _ _ hη' c hc⟩
  step with hct s10 hs10l' Ahat s1Hat s2 hArowK hs1Hatl hAx hS1x hS2x s11 hs11l t0 ht0l s12
    (by rw [hs12l, hi5]; ring) as ⟨s13, t01, s14, hct1, hct2, hct3, hct4⟩
  have hs14l : s14.val.length = 416 * K.val := by
    have := congrArg List.length hct2
    rw [bv, List.length_map, t0Bytes_length] at this
    exact this
  have hs13l : s13.val.length = 320 * K.val := by
    have := congrArg List.length hct1
    rw [bv, List.length_map, t1Bytes_length] at this
    exact this
  have hb12l : (back12 s14).to_slice.length = 3328 := by simp [Std.Array.to_slice, Slice.length]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := i5 } (back12 s14).to_slice
    (by show i5.val ≤ _; rw [hb12l, hi5]; clear * - hKv; omega) as ⟨s15, hs15, hs15l⟩
  step with sk_t0_spec P K L EP hK hL hEP hKv hL7 hEP8 as ⟨i8, hi8⟩
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := i8 } sk
    (by show i8.val ≤ sk.length; rw [hi8, hskl]; clear * -; omega) as ⟨s16, hs16, hs16l⟩
  step with ct_equal_spec h.2.1 s15 s16 as ⟨t0m, ht0m⟩
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step with sponge_absorb_spec h (by decide) sp [] hsp _ as ⟨sp1, hsp1⟩
  step with shake_new_spec (by decide) sp1 _ hsp1 as ⟨xof, hxof⟩
  step with shake_read_spec h (by decide) xof _ 0 hxof as ⟨xof1, s19, hs19l, hs19, _⟩
  step as ⟨i9, hi9⟩
  step with sk_s_spec as ⟨i10, hi10⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := i9, «end» := i10 } sk
    (by show i9.val ≤ i10.val; rw [hi9, hi10]; decide)
    (by show i10.val ≤ sk.length; rw [hi10, hskl]; clear * -; omega) as ⟨s21, hs21, hs21l⟩
  step with ct_equal_spec h.2.1 _ s21 as ⟨trm, htrm⟩
  simp only [public_slice_ok, bind_ok]
  step as ⟨i11, hi11⟩
  have hsb := hsback s10 t01 hs10l (by rw [hct3, hb8l, hi7, hi6, hi2, hel]; clear * -; omega)
  have hi11v : i11.val = K.val * L.val + L.val := by rw [hi11, hi2]
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := i11 }
    (sback (s10, t01)) (by show i11.val ≤ (sback (s10, t01)).length; rw [hsb.2, hb8l, hi11v, hel]; clear * -; omega)
    as ⟨s22, back22, hs22, hs22l, hback22⟩
  replace hs22l : s22.length = K.val + K.val := by rw [hs22l, hsb.2, hb8l, hi11v, hel]; clear * -; omega
  have hs10v : s10.val.length = K.val * L.val + L.val + K.val := hs10l'
  have hs22g' : ∀ y < K.val + K.val, s22.val[y]! = (s10.val ++ t01.val)[K.val * L.val + L.val + y]! :=
    fun y hy => by rw [hs22, drop_get, hsb.1, hi11v]
  have hs22a : ∀ i < K.val, ∀ c < 256, ((s22.val[i]!).val[c]!).val = (s2[i]!)[c]! := by
    intro i hi c hc
    rw [hs22g' i (by clear * - hi; omega), append_get_left _ _ _ (by rw [hs10v]; clear * - hi; omega)]
    exact (hS2x i hi c hc).1
  have hs22b : ∀ i < K.val, ∀ c < 256, ((s22.val[K.val + i]!).val[c]!).val =
      (power2Round ((tRow (Ahat[i]!) s1Hat (s2[i]!))[c]!)).2 := by
    intro i hi c hc
    rw [hs22g' (K.val + i) (by clear * - hi; omega), append_get_right _ _ _ (by rw [hs10v]; clear * -; omega),
      show K.val * L.val + L.val + (K.val + i) - s10.val.length = i by rw [hs10v]; clear * -; omega,
      hct4 i hi c hc]
  have hs22bd : ∀ k < s22.length, ∀ c < 256, |((s22.val[k]!).val[c]!).val| ≤ 8380416 := by
    intro k hk c hc
    rw [hs22l] at hk
    by_cases hkK : k < K.val
    · rw [hs22a k hkK c hc]
      have := (hS2x k hkK c hc).2
      clear * - this
      rw [abs_le] at this ⊢
      omega
    · obtain ⟨i, rfl⟩ : ∃ i, k = K.val + i := ⟨k - K.val, by clear * - hkK; omega⟩
      rw [hs22b i (by clear * - hk; omega) c hc]
      have := power2Round_bounds ((tRow (Ahat[i]!) s1Hat (s2[i]!))[c]!)
      clear * - this
      rw [abs_le]
      omega
  step with ntt_all_spec havx s22 hs22bd as ⟨s23, hs23l, hs23⟩
  simp only [low.ct.into_public, bind_ok, WP.spec_ok]
  -- What `skDecode` gives of `sk`
  have hdec1 : (skDecode p (bv sk.val)).2.2.2.1 = s1 := by rw [skDecode_s1, ← hEPp, hpl, hpη, hs1d]
  have hdec2 : (skDecode p (bv sk.val)).2.2.2.2.1 = s2 := by rw [skDecode_s2, ← hEPp, hpl, hpk, hpη, hs2d]
  have hdec0 : (skDecode p (bv sk.val)).1 = (bv sk.val).take 32 := rfl
  have hdectr : (skDecode p (bv sk.val)).2.2.1 = ((bv sk.val).drop 64).take 64 := rfl
  have hbskl : (bv sk.val).length = sk.length := by rw [bv, List.length_map, hskl']
  -- The public key
  have hrhol : ((Std.Array.repeat 32#usize 0#u8).from_slice sr).val.length = 32 := by rw [hrho]; exact hsrl
  have hpkl0 : (bv (pk.val.take 32)).length = 32 := by
    rw [bv, List.length_map, List.length_take, hpkl']; clear * - hpkl; omega
  have hpk1 : bv (back5 ((Std.Array.repeat 32#usize 0#u8).from_slice sr).to_slice).val =
      (bv sk.val).take 32 ++ bv (pk.val.drop 32) := by
    rw [hback5, Std.Array.val_to_slice]
    have := bv_setSlice pk.val ((Std.Array.repeat 32#usize 0#u8).from_slice sr).val [] (bv (pk.val.take 32))
      (bv (pk.val.drop 32)) 0 rfl
      (by rw [List.nil_append]; simp only [bv]; rw [← List.map_append, List.take_append_drop]) (by rw [hrhol, hpkl0])
    rw [this, List.nil_append, hrhov]
  have hbsk32 : ((bv sk.val).take 32).length = 32 := by
    rw [List.length_take, hbskl]; clear * - hskl; omega
  have hpkv : bv (back11 s13).val = pkOfSk p Ahat (bv sk.val) := by
    rw [hback11]
    have := bv_setSlice _ s13.val ((bv sk.val).take 32) (bv (pk.val.drop 32)) [] 32 hbsk32
      (by rw [hpk1, List.append_nil])
      (by rw [hs13l, bv, List.length_map, List.length_drop, hpkl']; clear * - hpkl; omega)
    rw [this, List.append_nil, hct1, pkOfSk_eq, hdec0, hdec1, hdec2, pkEncode,
      t1_bytes_eq _ _ _ K.val (by rw [hAl, hpk]) hs2l, ← hs1Hat]
  -- The checks
  have hoorv : decide (oor = 0#u64) = true ↔ (∀ i < p.ℓ, ∀ c < 256, |(s1[i]!)[c]!| ≤ (p.η : ℤ)) ∧
      (∀ i < p.k, ∀ c < 256, |(s2[i]!)[c]!| ≤ (p.η : ℤ)) := by
    rw [decide_eq_true_iff, show oor = 0#u64 ↔ oor.val = 0 from
      ⟨fun h => by simp [h], fun h => UScalar.eq_of_val_eq (by simp [h])⟩, hoor, hi3, hpl, hpk, hηE]
    constructor
    · intro hall
      refine ⟨fun i hi c hc => ?_, fun i hi c hc => ?_⟩
      · rw [hs1g i hi]; exact hall i (by clear * - hi; omega) c hc
      · rw [hs2g i hi]; exact hall (L.val + i) (by clear * - hi; omega) c hc
    · rintro ⟨h1, h2⟩ i hi c hc
      by_cases hiL : i < L.val
      · have := h1 i hiL c hc
        rwa [hs1g i hiL] at this
      · obtain ⟨j, rfl⟩ : ∃ j, i = L.val + j := ⟨i - L.val, by clear * - hiL; omega⟩
        have := h2 j (by clear * - hi; omega) c hc
        rwa [hs2g j (by clear * - hi; omega)] at this
  have hs15v : s15.val = s14.val := by
    have hrl : ∀ a : Std.Array U8 3328#usize, a.val.length = 3328 := fun a => by simp
    rw [hs15, Std.Array.val_to_slice, hback12, setSlice!_split _ _ _ (by
        rw [Nat.zero_add, hs14l, hrl]; clear * - hKv; omega),
      List.slice, List.take_zero, List.nil_append, List.drop_zero, Nat.sub_zero, hi5,
      List.take_left' (by rw [hs14l, Nat.mul_comm])]
  have ht0v : t0m = true ↔ (bv sk.val).drop (128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k)) =
      ((tVec Ahat s1 s2).map fun ti => ti.map fun c => (power2Round c).2).flatMap
        (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1))) := by
    rw [ht0m, decide_eq_true_iff, ← bv_eq_iff, hs15v, hct2, hs16, hi8, bv, List.map_drop, ← bv, ← hEPp, hpl, hpk,
      t0_bytes_eq _ _ _ K.val (by rw [hAl, hpk]) hs2l, ← hs1Hat, eq_comm]
  have hs19v : ((Std.Array.repeat 64#usize 0#u8).from_slice s19).to_slice.val = s19.val := by
    rw [Std.Array.val_to_slice, Std.Array.from_slice_val _ _ (by
      rw [show s19.val.length = s19.length from rfl, hs19l]; simp [Std.Array.to_slice, Slice.length])]
  have htrv : trm = true ↔ (skDecode p (bv sk.val)).2.2.1 = H (pkOfSk p Ahat (bv sk.val)) 64 := by
    have hl64 : (Std.Array.repeat 64#usize 0#u8).to_slice.length = 64 := by
      simp [Std.Array.to_slice, Slice.length]
    have hs21v : bv s21.val = ((bv sk.val).drop 64).take 64 := by
      rw [hs21, hi9, hi10, List.slice]
      simp [bv, List.map_take, List.map_drop]
    rw [htrm, decide_eq_true_iff, hs19v, ← bv_eq_iff, hs19, List.drop_zero, Nat.zero_add, hl64, List.nil_append,
      hpkv, hs21v, hdectr, H, vgSha3.shake256_eq_vg, eq_comm]
    rfl
  have hvalid : (decide (oor = 0#u64) && t0m && trm) = true ↔ SkValid p Ahat (bv sk.val) := by
    rw [Bool.and_eq_true, Bool.and_eq_true, hoorv, ht0v, htrv, skValid_eq, hdec1, hdec2, and_assoc, and_assoc]
  refine ⟨hpkv, ?_, hvalid, ?_⟩
  · rw [show (back11 s13).length = (back11 s13).val.length from rfl, hback11, List.length_setSlice!,
      show (back5 ((Std.Array.repeat 32#usize 0#u8).from_slice sr).to_slice).val.length =
        (back5 ((Std.Array.repeat 32#usize 0#u8).from_slice sr).to_slice).length from rfl, hb5l]
  -- A key that passes the checks: the expanded key `sign_internal` reads.
  intro hb
  have hval := (skValid_eq _ _ _).1 (hvalid.1 hb)
  rw [hdec1, hdec2] at hval
  obtain ⟨-, hv2, hv0, -⟩ := hval
  obtain ⟨t0v, ht0v⟩ : ∃ x : List IPoly, x = (tVec Ahat s1 s2).map fun ti => ti.map fun c => (power2Round c).2 :=
    ⟨_, rfl⟩
  have htl : (tVec Ahat s1 s2).length = K.val := tVec_length Ahat s1 s2 K.val (by rw [hAl, hpk]) hs2l
  have hvm : ∀ (v : Poly) (c : ℕ), c < 256 → (v.map fun c => (power2Round c).2)[c]! = (power2Round v[c]!).2 :=
    fun v c hc => by rw [getElem!_pos _ c hc, Vector.getElem_map, getElem!_pos v c hc]
  have ht0g : ∀ i < K.val, ∀ c < 256, (t0v[i]!)[c]! = (power2Round ((tRow (Ahat[i]!) s1Hat (s2[i]!))[c]!)).2 := by
    intro i hi c hc
    rw [ht0v, list_map_get _ _ _ (by rw [htl]; exact hi),
      tVec_get Ahat s1 s2 i (by rw [hAl, hpk]; exact hi) (by rw [hs2l]; exact hi), hvm _ c hc, ← hs1Hat]
  have hdect0 : (skDecode p (bv sk.val)).2.2.2.2.2 = t0v := by
    refine skDecode_t0 p (bv sk.val) t0v _ rfl (by rw [hbskl, hskl, hEPp, hpl, hpk]; clear * -; omega)
      (by rw [ht0v, List.length_map, htl, hpk]) ?_ (by rw [hv0, ht0v])
    intro t ht i hi
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have hj' : j < K.val := by rw [ht0v, List.length_map, htl] at hj; exact hj
    rw [← getElem!_pos t0v j hj, ht0g j hj' i hi]
    have := power2Round_bounds ((tRow (Ahat[j]!) s1Hat (s2[j]!))[i]!)
    have hd : (2 : ℤ) ^ (d - 1) = 4096 := by decide
    rw [hd]
    clear * - this
    omega
  have hb8v : (back8 s9).val.length = expanded.length := hb8l
  have hsbl : (sback (s10, t01)).val.length = expanded.length := by
    rw [show (sback (s10, t01)).val.length = (sback (s10, t01)).length from rfl, hsb.2, hb8l]
  have hs23v : s23.val.length = K.val + K.val := by
    rw [show s23.val.length = s23.length from rfl, hs23l, hs22l]
  have hfa : ∀ x < K.val * L.val + L.val, (back22 s23).val[x]! = s10.val[x]! := fun x hx => by
    rw [hback22, List.getElem!_setSlice!_prefix _ _ _ _ (by rw [hi11v]; exact hx), hsb.1,
      append_get_left _ _ _ (by rw [hs10v]; clear * - hx; omega)]
  have hfb : ∀ y < K.val + K.val, (back22 s23).val[K.val * L.val + L.val + y]! = s23.val[y]! := fun y hy => by
    rw [hback22, ← hi11v, List.getElem!_setSlice!_middle _ _ _ _ ⟨by clear * -; omega,
      by rw [hs23v]; clear * - hy; omega, by rw [hsbl, hel, hi11v]; clear * - hy; omega⟩, Nat.add_sub_cancel_left]
  intro ρ' Kb' tr' s1' s2' t0' hd Ahat' hA'
  have e0 : ρ' = (bv sk.val).take 32 := by rw [← hdec0, hd]
  have e1 : s1' = s1 := by rw [← hdec1, hd]
  have e2 : s2' = s2 := by rw [← hdec2, hd]
  have e3 : t0' = t0v := by rw [← hdect0, hd]
  have e4 : Ahat' = Ahat := Option.some.inj (hA'.symm.trans (e0 ▸ hA))
  subst ρ' s1' s2' t0' Ahat'
  rw [hpk, hpl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (back22 s23).length = (back22 s23).val.length from rfl, hback22, List.length_setSlice!, hsbl, hel]
  · intro i hi m hm c hc
    have hidx : i * L.val + m < K.val * L.val := by
      have := Nat.mul_le_mul_right L.val (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this
      clear * - this hm
      omega
    have hs9v : s9.val.length = K.val * L.val := hs9l'
    have hb3v : (back3 s4).val.length = expanded.length := hb3l
    rw [hfa _ (by clear * - hidx; omega), hs10g _ (by clear * - hidx; omega), hback8,
      List.getElem!_setSlice!_middle _ _ _ _ ⟨Nat.zero_le _, by rw [Nat.sub_zero, hs9v]; exact hidx, by
        rw [hb3v, hel]; clear * - hidx; omega⟩, Nat.sub_zero, hs9 i hi m hm c hc]
  · intro j hj
    have hj' : j < s3.length := by rw [hs3l]; exact hj
    obtain ⟨hn, hnb⟩ := hs4 j hj'
    rw [hfa _ (by clear * - hj; omega), hs10g _ (by clear * - hj; omega),
      hb8 _ (by rw [hs9l']; clear * -; omega), ← hi2, hb3 j hj, hn,
      toPoly_toRq _ (s1[j]!) (fun k hk => by rw [hs3e j hj k hk, hs1g j hj])]
    exact ⟨rfl, hnb⟩
  · intro i hi
    have hi' : i < s22.length := by rw [hs22l]; clear * - hi; omega
    obtain ⟨hn, hnb⟩ := hs23 i hi'
    rw [hfb i (by clear * - hi; omega), hn, toPoly_toRq _ (s2[i]!) (fun c hc => hs22a i hi c hc)]
    exact ⟨rfl, hnb⟩
  · intro i hi c hc
    exact hv2 i (by rw [hpk]; exact hi) c hc
  · intro i hi
    have hi' : K.val + i < s22.length := by rw [hs22l]; clear * - hi; omega
    obtain ⟨hn, hnb⟩ := hs23 (K.val + i) hi'
    rw [show K.val * L.val + L.val + K.val + i = K.val * L.val + L.val + (K.val + i) by clear * -; omega,
      hfb (K.val + i) (by clear * - hi; omega), hn,
      toPoly_toRq _ (t0v[i]!) (fun c hc => by rw [hs22b i hi c hc, ht0g i hi c hc])]
    exact ⟨rfl, hnb⟩

/-! ## Loading a key pair -/

/-- `P`'s `public_key_from_secret` is `public_key_from_secret` over the key's
polynomials, as `params!` writes it. -/
structure IsLoad {X Sig : Type} {n m : Usize}
    (P : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) Sig) : Prop where
  load : ∀ sk pk polys, P.public_key_from_secret () sk pk polys = do
    let (s, back) ← mid.mldsa.Polys.polys_mut polys
    let (b, pk1, s1) ← mid.mldsa.public_key_from_secret P sk pk s
    ok (b, pk1, back s1)

/-- `secret_key_len`: `ρ`, `K` and `tr`, then `s₁ ‖ s₂` and `t₀` packed. -/
theorem secret_key_len_set {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K L EP : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hEP : P.ETA_PACKED = ok EP) (hKv : K.val ≤ 8) (hLv : L.val ≤ 7)
    (hEPv : EP.val ≤ 128) :
    mid.mldsa.secret_key_len P ⦃ x => x.val = 128 + EP.val * (L.val + K.val) + 416 * K.val ⦄ := by
  unfold mid.mldsa.secret_key_len mid.mldsa.SEED_LEN mid.mldsa.TR_LEN
  have t0p_eq : mid.mldsa.T0_PACKED = 416#usize := by unfold mid.mldsa.T0_PACKED; rfl
  simp only [hK, hL, hEP, t0p_eq, bind_ok]
  have : (K.val + L.val) * EP.val ≤ 15 * 128 := Nat.mul_le_mul (by omega) hEPv
  step*

/-- What `KeyPair::from_secret_key` returns of `sk`: `WrongLength` unless it is
`m` bytes; then, if it passes the checks `V`, a key pair without a seed that
holds `sk` and expanded polynomials satisfying `Q`, whose public key holds
`pk` and the `tr` `sk` stores, and otherwise `MlDsaSecretKey`. -/
def Loaded {X Sig : Type} {n m : Usize} (sk : Slice U8) (pkS : List Byte) (V : Prop) (Q : Slice Coeffs → Prop)
    (res : core.result.Result (mid.mldsa.KeyPair X (Std.Array U8 n) (Std.Array U8 m) Sig ×
      mid.mldsa.PublicKey X (Std.Array U8 n) (Std.Array U8 m) Sig) error.Error) : Prop :=
  (sk.length = m.val →
    (V → ∃ kp pub, res = .Ok (kp, pub) ∧ kp.seed = none ∧ bv kp.secret_key.val = bv sk.val ∧
      bv pub.bytes.val = pkS ∧ bv pub.key.tr.val = ((bv sk.val).drop 64).take 64 ∧
      ∃ s, kp.expanded = some s ∧ Q s) ∧
    (¬V → res = .Err (.KeyRejected .MlDsaSecretKey))) ∧
  (sk.length ≠ m.val → res = .Err (.KeyRejected .WrongLength))

/-- `KeyPair::from_secret_key` refuses a private key of the wrong length, and
otherwise keeps it with the polynomials and public key
`public_key_from_secret` writes, refusing it if its checks fail. -/
theorem from_secret_key_spec (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (hrc : ∃ c, low.generic.reuse_cache.ReuseCache.new
      (core.option.Option.Insts.CoreDefaultDefault (Slice low.generic.mldsa_poly.MldsaPoly)) = ok c)
    {X Sig : Type} {n m : Usize} (P : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P) (hm : 128 ≤ m.val)
    (hS : mid.mldsa.secret_key_len P = ok m) (E : Usize) (hE : mid.mldsa.secret_expansion_len P = ok E)
    (sk : Slice U8) (pkS : List Byte) (V : Prop) (Q : Slice Coeffs → Prop)
    (hld : sk.length = m.val → ∀ (sk' pk : Slice U8) (expanded : Slice Coeffs), sk'.val = sk.val → pk.length = n.val →
      expanded.length = E.val → mid.mldsa.public_key_from_secret P sk' pk expanded ⦃ r =>
        bv r.2.1.val = pkS ∧ r.2.1.length = pk.length ∧ (r.1 = true ↔ V) ∧ (r.1 = true → Q r.2.2) ⦄) :
    mid.mldsa.KeyPair.from_secret_key P sk ⦃ res => Loaded sk pkS V Q res ⦄ := by
  obtain ⟨e, he⟩ := hent
  obtain ⟨c, hc⟩ := hrc
  unfold mid.mldsa.KeyPair.from_secret_key
  simp only [he, hS, bind_ok]
  by_cases hl : sk.length = m.val
  · have hne : (Slice.len sk != m) = false := by
      rw [bne_eq_false_iff_eq]
      exact UScalar.eq_of_val_eq (by rw [Slice.len_val, hl])
    rw [hne, ite_eq_right (by simp)]
    simp only [utilByteArrayInst_secretKey, utilByteArrayInst_publicKey, hI.sk.zeroed, hpk.zeroed, hE, bind_ok]
    refine WP.spec_bind (polys_new_spec E) fun p hp => ?_
    obtain ⟨s, hps, hsl⟩ := hp
    subst hps
    simp only [core.mem.manually_drop.ManuallyDrop.new, hpk.as_mut, hI.sk.as_mut, hI.sk.as_ref,
      Array.Insts.CoreConvertAsMutSlice, Array.Insts.CoreConvertAsMutSlice.as_mut,
      Array.Insts.CoreConvertAsRefSlice, Array.Insts.CoreConvertAsRefSlice.as_ref,
      core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDerefMut.deref_mut, hL.load,
      polys_mut_some, low.ct.secret_slice, uncurry_apply_pair, bind_ok, Std.bind_assoc]
    step as ⟨s1, hs1⟩
    subst s1
    have hl' : ∀ h1 h2, (Slice.from (Std.Array.from (n := m) sk.val h1).val h2).length = m.val := fun h1 h2 => by
      simp [Slice.length]; exact hl
    simp only [dite_eq_left hl, dite_eq_left (hl' _ _)]
    refine WP.spec_bind (hld hl _ _ s (by simp) (by simp [Slice.length]) hsl) fun r hr => ?_
    obtain ⟨valid, pk1, s1⟩ := r
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hr
    simp only [uncurry_apply_pair, bind_ok] at hr1 hr2 hr3 hr4 ⊢
    have hpk1 : pk1.length = n.val := by rw [hr2]; simp [Slice.length]
    simp only [dite_eq_left hpk1, key_pair_tr P hI]
    have hskv : sk.val.length = m.val := hl
    refine WP.spec_bind (tr_of_spec _ ?_) fun a ha => ?_
    · simp [Slice.length, hskv]; omega
    simp only [low.ct.into_public, mid.mldsa.PublicKey.with_tr, mid.mldsa.VerifyingKey.new, hc, bind_ok]
    by_cases hv : valid = true
    · rw [ite_eq_left hv, WP.spec_ok]
      refine ⟨fun _ => ⟨fun _ => ⟨_, _, rfl, rfl, ?_, ?_, ?_, _, rfl, hr4 hv⟩, fun h' => absurd (hr3.1 hv) h'⟩,
        fun h' => absurd hl h'⟩
      · simp
      · rw [Std.Array.from_val, hr1]
      · rw [ha]
        simp [bv, List.map_take, List.map_drop]
    · rw [ite_eq_right hv]
      simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok]
      exact ⟨fun _ => ⟨fun hV => absurd (hr3.2 hV) hv, fun _ => rfl⟩, fun h' => absurd hl h'⟩
  · have hne : (Slice.len sk != m) = true := by
      rw [bne_iff_ne]
      intro h'
      exact hl (by rw [← Slice.len_val, h'])
    rw [ite_eq_left hne]
    simp only [core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok,
      WP.spec_ok, Loaded]
    exact ⟨fun h' => absurd h' hl, fun _ => trivial⟩

/-- `from_secret_key_spec` from a parameter set's constants. -/
theorem load_set (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (hrc : ∃ c, low.generic.reuse_cache.ReuseCache.new
      (core.option.Option.Insts.CoreDefaultDefault (Slice low.generic.mldsa_poly.MldsaPoly)) = ok c)
    {X Sig : Type} {n m : Usize} (P : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (K L TAU OM CT : Usize) (ETA G2 : I32) (bits : U32) (hP : IsSet P K L TAU OM CT ETA G2 bits)
    (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (hKv : K.val ≤ 8) (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hEv : ETA.val = 2 ∨ ETA.val = 4)
    (hn : n.val = 32 + 320 * K.val)
    (hm : m.val = 128 + 32 * bitlen (2 * ETA.val.toNat) * (L.val + K.val) + 416 * K.val)
    (p : Params) (b : Bounds) (hpk' : p.k = K.val) (hpl : p.ℓ = L.val) (hpη : p.η = ETA.val.toNat)
    (sk : Slice U8) (Ahat : List (List Poly)) (hA : expandA p b ((bv sk.val).take 32) = some Ahat) :
    mid.mldsa.KeyPair.from_secret_key P sk ⦃ res =>
      Loaded sk (pkOfSk p Ahat (bv sk.val)) (SkValid p Ahat (bv sk.val)) (Holds p b (bv sk.val)) res ⦄ := by
  obtain ⟨EP, hEPd, hEPv⟩ := eq_ok_of_spec (eta_packed_default P ETA hP.ETA hEv)
  have hEP := hP.ETA_PACKED.trans hEPd
  have hEP8 : EP.val ≤ 128 := by
    rw [hEPv]; rcases hEv with h2 | h2 <;> rw [h2] <;> decide
  obtain ⟨E, hE, hEv'⟩ := eq_ok_of_spec (secret_expansion_len_set P _ _ hP.K hP.L hKv (by omega))
  obtain ⟨M, hM, hMv⟩ := eq_ok_of_spec (secret_key_len_set P K L EP hP.K hP.L hEP hKv (by omega) hEP8)
  obtain rfl : M = m := UScalar.eq_of_val_eq (by rw [hMv, hm, hEPv])
  have hm128 : 128 ≤ M.val := by omega
  refine from_secret_key_spec hent hrc P hpk hI hL hm128 hM E hE sk _ _ _ fun hsl sk' pk ex hsk' hpkl hel => ?_
  have hspec := public_key_from_secret_spec havx h hmcdt P K L EP ETA hP.K hP.L hP.ETA hEP hKv hLv hEv hEPv sk' pk ex
    (by rw [show sk'.length = sk.length by simp [Slice.length, hsk'], hsl, hMv])
    (by rw [hpkl, hn]) (by rw [hel, hEv']; ring) p b hpk' hpl hpη Ahat (by rw [hsk']; exact hA)
  rw [hsk'] at hspec
  exact hspec

/-- ML-DSA-87's `mldsa::KeyPair::from_secret_key` refuses a private key `sk`
of other than 4896 bytes, and one that fails mldsa-native's checks
(`SkValid`); it keeps any other with the polynomials `sign_internal` reads,
and its public key `pkEncode(ρ, t₁)` with the `tr` that `sk` stores, for any
bounds within which `ExpandA(ρ)` finishes. -/
theorem from_secret_key_87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (hrc : ∃ c, low.generic.reuse_cache.ReuseCache.new
      (core.option.Option.Insts.CoreDefaultDefault (Slice low.generic.mldsa_poly.MldsaPoly)) = ok c)
    {X Sig : Type} (P : mid.mldsa.Params X (Std.Array U8 2592#usize) (Std.Array U8 4896#usize) Sig)
    (hP : Is87 P) (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (sk : Slice U8) (b : Bounds) (Ahat : List (List Poly))
    (hA : expandA mlDsa87 b ((bv sk.val).take 32) = some Ahat) :
    mid.mldsa.KeyPair.from_secret_key P sk ⦃ res => Loaded sk (pkOfSk mlDsa87 Ahat (bv sk.val))
      (SkValid mlDsa87 Ahat (bv sk.val)) (Holds mlDsa87 b (bv sk.val)) res ⦄ :=
  load_set havx h hmcdt hent hrc P _ _ _ _ _ _ _ _ hP hpk hI hL (by decide) (by decide) (by decide) (by decide)
    (by decide) mlDsa87 b rfl rfl (by decide) sk Ahat hA

/-- ML-DSA-65's, as `from_secret_key_87`, of 4032 bytes. -/
theorem from_secret_key_65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (hrc : ∃ c, low.generic.reuse_cache.ReuseCache.new
      (core.option.Option.Insts.CoreDefaultDefault (Slice low.generic.mldsa_poly.MldsaPoly)) = ok c)
    {X Sig : Type} (P : mid.mldsa.Params X (Std.Array U8 1952#usize) (Std.Array U8 4032#usize) Sig)
    (hP : Is65 P) (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (sk : Slice U8) (b : Bounds) (Ahat : List (List Poly))
    (hA : expandA mlDsa65 b ((bv sk.val).take 32) = some Ahat) :
    mid.mldsa.KeyPair.from_secret_key P sk ⦃ res => Loaded sk (pkOfSk mlDsa65 Ahat (bv sk.val))
      (SkValid mlDsa65 Ahat (bv sk.val)) (Holds mlDsa65 b (bv sk.val)) res ⦄ :=
  load_set havx h hmcdt hent hrc P _ _ _ _ _ _ _ _ hP hpk hI hL (by decide) (by decide) (by decide) (by decide)
    (by decide) mlDsa65 b rfl rfl (by decide) sk Ahat hA

/-- ML-DSA-44's, as `from_secret_key_87`, of 2560 bytes. -/
theorem from_secret_key_44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (hrc : ∃ c, low.generic.reuse_cache.ReuseCache.new
      (core.option.Option.Insts.CoreDefaultDefault (Slice low.generic.mldsa_poly.MldsaPoly)) = ok c)
    {X Sig : Type} (P : mid.mldsa.Params X (Std.Array U8 1312#usize) (Std.Array U8 2560#usize) Sig)
    (hP : Is44 P) (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (sk : Slice U8) (b : Bounds) (Ahat : List (List Poly))
    (hA : expandA mlDsa44 b ((bv sk.val).take 32) = some Ahat) :
    mid.mldsa.KeyPair.from_secret_key P sk ⦃ res => Loaded sk (pkOfSk mlDsa44 Ahat (bv sk.val))
      (SkValid mlDsa44 Ahat (bv sk.val)) (Holds mlDsa44 b (bv sk.val)) res ⦄ :=
  load_set havx h hmcdt hent hrc P _ _ _ _ _ _ _ _ hP hpk hI hL (by decide) (by decide) (by decide) (by decide)
    (by decide) mlDsa44 b rfl rfl (by decide) sk Ahat hA

/-- The private key `ML-DSA.KeyGen_internal(ξ)` writes passes the checks, and
gives back the public key it writes. -/
theorem keyGen_loads (p : Params) (b : Bounds) (hη : p.η = 2 ∨ p.η = 4) (ξ pkS skS : List Byte)
    (hgen : keyGenInternal p b ξ = some (pkS, skS)) :
    ∃ Ahat, expandA p b (skS.take 32) = some Ahat ∧ pkOfSk p Ahat skS = pkS ∧ SkValid p Ahat skS := by
  obtain ⟨Ahat, s1, s2, hA, hS, hpkS, hskS⟩ := keyGenInternal_some p b _ pkS skS hgen
  obtain ⟨hAl, -⟩ := expandA_lengths p b _ Ahat hA
  obtain ⟨hs1l, hs2l, hs1b, hs2b⟩ := expandS_facts p b hη _ s1 s2 hS
  have hHsl : (seedH p ξ).length = 128 := by
    rw [seedH, H, vgSha3.shake256_eq_vg, MlDsaExpandS.length_shake256]
  have hHl : (H pkS 64).length = 64 := by rw [H, vgSha3.shake256_eq_vg, MlDsaExpandS.length_shake256]
  obtain ⟨t0v, ht0v⟩ : ∃ x : List IPoly, x = (tVec Ahat s1 s2).map fun ti => ti.map fun c => (power2Round c).2 :=
    ⟨_, rfl⟩
  rw [← ht0v] at hskS
  have hdec : skDecode p skS = ((seedH p ξ).take 32, ((seedH p ξ).drop 96).take 32, H pkS 64, s1, s2, t0v) := by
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
      have hj' : j < (tVec Ahat s1 s2).length := by rw [ht0v, List.length_map] at hj; exact hj
      simp only [ht0v, List.getElem_map]
      rw [getElem!_pos _ i hi, Vector.getElem_map]
      have := power2Round_bounds ((tVec Ahat s1 s2)[j]'hj')[i]
      have hd : (2 : ℤ) ^ (d - 1) = 4096 := by decide
      rw [hd]
      clear * - this
      omega
  have hρ : skS.take 32 = (seedH p ξ).take 32 := congrArg Prod.fst hdec
  have hpk : pkOfSk p Ahat skS = pkS := by
    rw [pkOfSk_eq, hdec, hpkS]
  refine ⟨Ahat, by rw [hρ]; exact hA, hpk, ?_⟩
  rw [skValid_eq, hdec, hpk]
  refine ⟨fun i hi c hc => abs_le.2 (hs1b i hi c hc), fun i hi c hc => abs_le.2 (hs2b i hi c hc), ?_, rfl⟩
  have hS : ∀ s : IPoly, (bitPack s p.η p.η).length = 32 * bitlen (2 * p.η) := fun s => by
    rw [rind.spec.mldsa.bitPack_length, two_mul]
  have hP1 : (s1.flatMap (bitPack · p.η p.η)).length = 32 * bitlen (2 * p.η) * p.ℓ := by
    rw [List.length_flatMap, ← hs1l]; simp [hS, mul_comm]
  have hP2 : (s2.flatMap (bitPack · p.η p.η)).length = 32 * bitlen (2 * p.η) * p.k := by
    rw [List.length_flatMap, ← hs2l]; simp [hS, mul_comm]
  have hlen : (List.take 32 (seedH p ξ) ++ List.take 32 (List.drop 96 (seedH p ξ)) ++ H pkS 64 ++
      s1.flatMap (bitPack · p.η p.η) ++ s2.flatMap (bitPack · p.η p.η)).length =
      128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k) := by
    simp only [List.length_append, List.length_take, List.length_drop, hHsl, hHl, hP1, hP2]
    norm_num
    ring
  rw [hskS, skEncode, List.drop_left' hlen, ht0v]

/-! ## What a loaded key pair holds, without termination

The theorems above assume bounds within which `ExpandA(ρ)` finishes on the
private key's `ρ`. Those below assume none: whenever `from_secret_key` returns,
some bounds give what it returned. -/

set_option maxHeartbeats 1000000 in
/-- `public_key_from_secret` does not return when no bounds let `ExpandA(ρ)`
finish on the private key's `ρ`. -/
theorem public_key_from_secret_diverges (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K L EP : Usize) (E : I32)
    (hK : P.K = ok K) (hL : P.L = ok L) (hE : P.ETA = ok E) (hEP : P.ETA_PACKED = ok EP)
    (hKv : K.val ≤ 8) (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hEv : E.val = 2 ∨ E.val = 4)
    (hEPv : EP.val = 32 * bitlen (2 * E.val.toNat))
    (sk pk : Slice U8) (expanded : Slice Coeffs)
    (hskl : sk.length = 128 + EP.val * (L.val + K.val) + 416 * K.val)
    (hpkl : pk.length = 32 + 320 * K.val)
    (hel : expanded.length = K.val * L.val + L.val + K.val + K.val)
    (p : Params) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpη : p.η = E.val.toNat)
    (hno : ∀ b Ahat, expandA p b ((bv sk.val).take 32) ≠ some Ahat) :
    mid.mldsa.public_key_from_secret P sk pk expanded ⦃ _ => False ⦄div := by
  have hL7 : L.val ≤ 7 := by omega
  have hL4 : 4 ≤ L.val := by omega
  have hE4 : E.val ≤ 4 := by omega
  have hηE : (p.η : ℤ) = E.val := by rw [hpη]; omega
  have hη : p.η = 2 ∨ p.η = 4 := by omega
  have hEP8 : EP.val ≤ 128 := by
    rw [hEPv]; rcases hEv with h2 | h2 <;> rw [h2] <;> decide
  have hEPp : EP.val = 32 * bitlen (2 * p.η) := by rw [hEPv, hpη]
  have hct := compute_t_spec havx P K L hK hL hKv hLv
  have hloop := pkfs_loop_spec havx P EP E hE hEP hEv hEPv
  unfold mid.mldsa.public_key_from_secret
  obtain ⟨g, hg⟩ := hmcdt
  simp only [hg, hK, hL, bind_ok, lift, Std.Array.to_slice_mut, mid.mldsa.SEED_LEN]
  have hskl' : sk.val.length = sk.length := rfl
  have hexl : expanded.val.length = expanded.length := rfl
  have hpkl' : pk.val.length = pk.length := rfl
  have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv hL7
  have hr32 : (Std.Array.repeat 32#usize 0#u8).to_slice.length = 32 := by
    simp [Slice.length, Std.Array.to_slice]
  step as ⟨sr, hsr, hsrl⟩
  replace hsrl : sr.length = 32 := by rw [hsrl]
  step with core.slice.Slice.copy_from_slice.step_spec _ (Std.Array.repeat 32#usize 0#u8).to_slice sr
    (by simp [hsrl, Std.Array.to_slice]) as ⟨s2, hs2⟩
  subst s2
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step with hloop i3.val (by rw [hi3]; omega) sk (by rw [hi3, hskl]; omega) i2 expanded
    (by rw [hi3, hi2, hel]; omega) { start := 0#usize, «end» := i3 } rfl (by simp) as ⟨ex1, oor, hex1l, hex1s, hex1r, hoor⟩
  have hη' : E.val.toNat = 2 ∨ E.val.toNat = 4 := by omega
  have hex1l' : ex1.val.length = expanded.length := hex1l
  step as ⟨i4, hi4⟩
  step as ⟨s3, back3, hs3, hs3l, hback3⟩
  replace hs3l : s3.length = L.val := by rw [hs3l, hi4, hi2]; clear * -; omega
  have hs3g : ∀ j < L.val, s3.val[j]! = ex1.val[i2.val + j]! := by
    intro j hj
    rw [hs3, slice_get _ _ _ _ (by clear * - hj hi4; omega) (by clear * - hex1l' hel hi4 hi2; omega)]
  have hs3e : ∀ j < L.val, ∀ c < 256, ((s3.val[j]!).val[c]!).val = (skEta sk.val EP.val E.val.toNat j)[c]! := by
    intro j hj c hc
    rw [hs3g j hj, hex1s j (by clear * - hj hi3; omega) c hc]
  step with ntt_all_spec havx s3 (fun j hj c hc => by
      have hj' : j < L.val := by rw [hs3l] at hj; exact hj
      rw [hs3e j hj' c hc]
      exact le_trans (unpack_bound _ _ hη' c hc) (by norm_num)) as ⟨s4, hs4l, hs4⟩
  step as ⟨s5, back5, hs5, hs5l, hback5⟩
  replace hs5l : s5.length = 32 := by rw [hs5l]
  have hrho : ((Std.Array.repeat 32#usize 0#u8).from_slice sr).val = sr.val := Std.Array.from_slice_val _ _ hsrl
  step with core.slice.Slice.copy_from_slice.step_spec _ s5 ((Std.Array.repeat 32#usize 0#u8).from_slice sr).to_slice
    (by rw [hs5l]; simp [Std.Array.to_slice]) as ⟨s7, hs7⟩
  subst s7
  have hb3l : (back3 s4).length = expanded.length := by
    rw [hback3, Slice.setSlice!_length, hex1l]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i2 } (back3 s4)
    (by show i2.val ≤ (back3 s4).length; rw [hb3l, hel, hi2]; clear * -; omega) as ⟨s8, back8, hs8, hs8l, hback8⟩
  have hrhov : bv ((Std.Array.repeat 32#usize 0#u8).from_slice sr).val = (bv sk.val).take 32 := by
    rw [hrho, hsr, List.slice, List.drop_zero, Nat.sub_zero, bv, List.map_take]
    rfl
  step with expand_a_dspec havx h P K L hK hL hKv ⟨by clear * - hL4; omega, by clear * - hL7; omega⟩ _ s8
    (by rw [hs8l, hi2]) as ⟨s9, hs9l, BA, hBA⟩
  obtain ⟨Ahat, hA⟩ := expandA_of_full p { sign := 0, rejBounded := 0, rejNTT := BA, ball := 0 }
    ((bv sk.val).take 32) (by rw [hpl]; clear * - hL4; omega) fun idx hidx => by
      have := hBA idx (by rw [hpk, hpl] at hidx; exact hidx)
      rwa [hrhov, ← hpl] at this
  exact absurd hA (hno _ Ahat)

/-- `KeyPair::from_secret_key` does not return on a private key of the right
length when `public_key_from_secret` does not return on it. -/
theorem from_secret_key_diverges (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X Sig : Type} {n m : Usize} (P : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (hS : mid.mldsa.secret_key_len P = ok m) (E : Usize) (hE : mid.mldsa.secret_expansion_len P = ok E)
    (sk : Slice U8) (hl : sk.length = m.val)
    (hdiv : ∀ (sk' pk : Slice U8) (expanded : Slice Coeffs), sk'.val = sk.val → pk.length = n.val →
      expanded.length = E.val → mid.mldsa.public_key_from_secret P sk' pk expanded ⦃ _ => False ⦄div) :
    mid.mldsa.KeyPair.from_secret_key P sk ⦃ _ => False ⦄div := by
  obtain ⟨e, he⟩ := hent
  unfold mid.mldsa.KeyPair.from_secret_key
  simp only [he, hS, bind_ok]
  have hne : (Slice.len sk != m) = false := by
    rw [bne_eq_false_iff_eq]
    exact UScalar.eq_of_val_eq (by rw [Slice.len_val, hl])
  rw [hne, ite_eq_right (by simp)]
  simp only [utilByteArrayInst_secretKey, utilByteArrayInst_publicKey, hI.sk.zeroed, hpk.zeroed, hE, bind_ok]
  refine WP.dspec_bind (WP.spec_dspec _ _ _ (polys_new_spec E)) fun p hp => ?_
  obtain ⟨s, hps, hsl⟩ := hp
  subst hps
  simp only [core.mem.manually_drop.ManuallyDrop.new, hpk.as_mut, hI.sk.as_mut, hI.sk.as_ref,
    Array.Insts.CoreConvertAsMutSlice, Array.Insts.CoreConvertAsMutSlice.as_mut,
    Array.Insts.CoreConvertAsRefSlice, Array.Insts.CoreConvertAsRefSlice.as_ref,
    core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDerefMut.deref_mut, hL.load,
    polys_mut_some, low.ct.secret_slice, uncurry_apply_pair, bind_ok, Std.bind_assoc]
  step as ⟨s1, hs1⟩
  subst s1
  have hl' : ∀ h1 h2, (Slice.from (Std.Array.from (n := m) sk.val h1).val h2).length = m.val := fun h1 h2 => by
    simp [Slice.length]; exact hl
  simp only [dite_eq_left hl, dite_eq_left (hl' _ _)]
  exact WP.dspec_bind (hdiv _ _ s (by simp) (by simp [Slice.length]) hsl) fun _ hr => hr.elim

/-- What `KeyPair::from_secret_key` returns, without termination: `WrongLength`
unless `sk` is `m` bytes, and otherwise what `load_set` says for some bounds
within which `ExpandA(ρ)` finishes. -/
theorem load_set_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (hrc : ∃ c, low.generic.reuse_cache.ReuseCache.new
      (core.option.Option.Insts.CoreDefaultDefault (Slice low.generic.mldsa_poly.MldsaPoly)) = ok c)
    {X Sig : Type} {n m : Usize} (P : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (K L TAU OM CT : Usize) (ETA G2 : I32) (bits : U32) (hP : IsSet P K L TAU OM CT ETA G2 bits)
    (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (hKv : K.val ≤ 8) (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hEv : ETA.val = 2 ∨ ETA.val = 4)
    (hn : n.val = 32 + 320 * K.val)
    (hm : m.val = 128 + 32 * bitlen (2 * ETA.val.toNat) * (L.val + K.val) + 416 * K.val)
    (p : Params) (hpk' : p.k = K.val) (hpl : p.ℓ = L.val) (hpη : p.η = ETA.val.toNat) (sk : Slice U8) :
    mid.mldsa.KeyPair.from_secret_key P sk ⦃ res =>
      (sk.length = m.val → ∃ b Ahat, expandA p b ((bv sk.val).take 32) = some Ahat ∧
        Loaded sk (pkOfSk p Ahat (bv sk.val)) (SkValid p Ahat (bv sk.val)) (Holds p b (bv sk.val)) res) ∧
      (sk.length ≠ m.val → res = .Err (.KeyRejected .WrongLength)) ⦄div := by
  by_cases hex : ∃ b Ahat, expandA p b ((bv sk.val).take 32) = some Ahat
  · obtain ⟨b, Ahat, hA⟩ := hex
    exact WP.dspec_mono (WP.spec_dspec _ _ _ (load_set havx h hmcdt hent hrc P K L TAU OM CT ETA G2 bits hP hpk hI hL
      hKv hLv hEv hn hm p b hpk' hpl hpη sk Ahat hA)) fun _ hres => ⟨fun _ => ⟨b, Ahat, hA, hres⟩, hres.2⟩
  push Not at hex
  obtain ⟨EP, hEPd, hEPv⟩ := eq_ok_of_spec (eta_packed_default P ETA hP.ETA hEv)
  have hEP := hP.ETA_PACKED.trans hEPd
  have hEP8 : EP.val ≤ 128 := by
    rw [hEPv]; rcases hEv with h2 | h2 <;> rw [h2] <;> decide
  obtain ⟨E, hE, hEv'⟩ := eq_ok_of_spec (secret_expansion_len_set P _ _ hP.K hP.L hKv (by omega))
  obtain ⟨M, hM, hMv⟩ := eq_ok_of_spec (secret_key_len_set P K L EP hP.K hP.L hEP hKv (by omega) hEP8)
  obtain rfl : M = m := UScalar.eq_of_val_eq (by rw [hMv, hm, hEPv])
  by_cases hl : sk.length = M.val
  · refine WP.dspec_mono (from_secret_key_diverges hent P hpk hI hL hM E hE sk hl
      fun sk' pk ex hsk' hpkl hel => ?_) fun _ hf => hf.elim
    refine public_key_from_secret_diverges havx h hmcdt P K L EP ETA hP.K hP.L hP.ETA hEP hKv hLv hEv hEPv sk' pk ex
      (by rw [show sk'.length = sk.length by simp [Slice.length, hsk'], hl, hMv])
      (by rw [hpkl, hn]) (by rw [hel, hEv']; ring) p hpk' hpl hpη ?_
    rw [hsk']
    exact hex
  · exact WP.dspec_mono (WP.spec_dspec _ _ _ (from_secret_key_spec hent hrc P hpk hI hL (by omega) hM E hE sk []
      False (fun _ => False) fun h' => absurd h' hl)) fun _ hres => ⟨fun h' => absurd h' hl, hres.2⟩

/-- ML-DSA-87's `mldsa::KeyPair::from_secret_key`, whenever it returns, refuses
a private key `sk` of other than 4896 bytes, and otherwise does what
`from_secret_key_87` says for some bounds within which `ExpandA(ρ)` finishes:
it assumes no bounds. -/
theorem from_secret_key_87_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (hrc : ∃ c, low.generic.reuse_cache.ReuseCache.new
      (core.option.Option.Insts.CoreDefaultDefault (Slice low.generic.mldsa_poly.MldsaPoly)) = ok c)
    {X Sig : Type} (P : mid.mldsa.Params X (Std.Array U8 2592#usize) (Std.Array U8 4896#usize) Sig)
    (hP : Is87 P) (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (sk : Slice U8) :
    mid.mldsa.KeyPair.from_secret_key P sk ⦃ res =>
      (sk.length = 4896 → ∃ b Ahat, expandA mlDsa87 b ((bv sk.val).take 32) = some Ahat ∧
        Loaded sk (pkOfSk mlDsa87 Ahat (bv sk.val)) (SkValid mlDsa87 Ahat (bv sk.val))
          (Holds mlDsa87 b (bv sk.val)) res) ∧
      (sk.length ≠ 4896 → res = .Err (.KeyRejected .WrongLength)) ⦄div :=
  load_set_returns havx h hmcdt hent hrc P _ _ _ _ _ _ _ _ hP hpk hI hL (by decide) (by decide) (by decide)
    (by decide) (by decide) mlDsa87 rfl rfl (by decide) sk

/-- ML-DSA-65's, as `from_secret_key_87_returns`, of 4032 bytes. -/
theorem from_secret_key_65_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (hrc : ∃ c, low.generic.reuse_cache.ReuseCache.new
      (core.option.Option.Insts.CoreDefaultDefault (Slice low.generic.mldsa_poly.MldsaPoly)) = ok c)
    {X Sig : Type} (P : mid.mldsa.Params X (Std.Array U8 1952#usize) (Std.Array U8 4032#usize) Sig)
    (hP : Is65 P) (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (sk : Slice U8) :
    mid.mldsa.KeyPair.from_secret_key P sk ⦃ res =>
      (sk.length = 4032 → ∃ b Ahat, expandA mlDsa65 b ((bv sk.val).take 32) = some Ahat ∧
        Loaded sk (pkOfSk mlDsa65 Ahat (bv sk.val)) (SkValid mlDsa65 Ahat (bv sk.val))
          (Holds mlDsa65 b (bv sk.val)) res) ∧
      (sk.length ≠ 4032 → res = .Err (.KeyRejected .WrongLength)) ⦄div :=
  load_set_returns havx h hmcdt hent hrc P _ _ _ _ _ _ _ _ hP hpk hI hL (by decide) (by decide) (by decide)
    (by decide) (by decide) mlDsa65 rfl rfl (by decide) sk

/-- ML-DSA-44's, as `from_secret_key_87_returns`, of 2560 bytes. -/
theorem from_secret_key_44_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (hrc : ∃ c, low.generic.reuse_cache.ReuseCache.new
      (core.option.Option.Insts.CoreDefaultDefault (Slice low.generic.mldsa_poly.MldsaPoly)) = ok c)
    {X Sig : Type} (P : mid.mldsa.Params X (Std.Array U8 1312#usize) (Std.Array U8 2560#usize) Sig)
    (hP : Is44 P) (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (sk : Slice U8) :
    mid.mldsa.KeyPair.from_secret_key P sk ⦃ res =>
      (sk.length = 2560 → ∃ b Ahat, expandA mlDsa44 b ((bv sk.val).take 32) = some Ahat ∧
        Loaded sk (pkOfSk mlDsa44 Ahat (bv sk.val)) (SkValid mlDsa44 Ahat (bv sk.val))
          (Holds mlDsa44 b (bv sk.val)) res) ∧
      (sk.length ≠ 2560 → res = .Err (.KeyRejected .WrongLength)) ⦄div :=
  load_set_returns havx h hmcdt hent hrc P _ _ _ _ _ _ _ _ hP hpk hI hL (by decide) (by decide) (by decide)
    (by decide) (by decide) mlDsa44 rfl rfl (by decide) sk

end MlDsaLoad

end rind.x86_64
