module
public import Rind.X86_64.Rng
public import Rind.X86_64.P384
public import Rind.X86_64.Naf
public import Rind.P384Comb
public import Rind.X86_64.P384Table
public import Rind.X86_64.P384Select
public import Rind.X86_64.VgP384
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.comb384 rind.x86_64.nist

/-!
# P-384 scalar parsing and public-key derivation

rind computes k·G with `JacobianMontPoint::base_multiply`, the comb whose
arithmetic `Rind.P384Comb` proves, over the tables `Rind.X86_64.P384Table`
checks, adding with `p384_montjmixadd` and doubling with
`p384_montjdouble`. Their contracts need the points they add to differ,
which `comb_ne` proves for a scalar below n.

-- BEGIN vg
The table lookup is rind's AVX2, SSE2, or NEON select, which
`Rind.X86_64.P384Select` states from its proof.
Where pyca/verified-garbage's `d·G` runs, as it does on every x86_64 and
aarch64 CPU, key generation takes it instead, whose contract
`Rind.X86_64.VgP384` states; each theorem assumes only `RunsP384`, so covers
both.
-- END vg
`admin/prove` replays the comb proof on aarch64 and on ARMv7's 32-bit backend.
-/

set_option exponentiation.threshold 400

namespace rind.x86_64

/-! ## What the theorems state -/

-- BEGIN vg
-- BEGIN x86_64
/-- pyca/verified-garbage's P-384 checks return, whatever they find: they read
no input. Where `MulBase::check` passes, key generation and ECDSA signing take
VG's `d·G`, and where `Verify::check` does, verification takes VG's, whose
contracts `Rind.X86_64.VgP384` states; otherwise rind's own run. The theorems
cover both. -/
def RunsP384 : Prop :=
  (∃ t, low.x86_64.p384_vg.MulBase.check = ok t) ∧ ∃ t, low.x86_64.p384_vg.Verify.check = ok t
-- END x86_64
/- BEGIN aarch64
/-- pyca/verified-garbage's P-384 checks return, whatever they find: they read
no input. -/
def P384Checks : Prop :=
  (∃ t, low.x86_64.p384_vg.MulBase.check = ok t) ∧ ∃ t, low.x86_64.p384_vg.Verify.check = ok t

/-- rind's calls into VG's P-384 routines compute rind's spec, as
`vg_public_key_spec` and `vg_verify_spec` state. `Rind.Aarch64.VgCurveAudit`
proves this from VG's proofs, carried to Arm's Sail model. -/
structure RunsP384Vg : Prop where
  public_key (h : Runs) (vg : low.x86_64.p384_vg.MulBase) (k : mid.p384.PrivateKey)
      (hk : wordsNat k.scalar.val < n384) (x y : Nat)
      (hq : p384Pow p384G (wordsNat k.scalar.val) = some (x, y)) (hc : p384OnCurve (some (x, y))) :
    mid.p384.PrivateKey.vg_public_key k vg ⦃ b =>
      b.val.head? = some 4#u8 ∧ p384Coords b.val = (x, y) ⦄
  verify (h : Runs) (vg : low.x86_64.p384_vg.Verify) (key : mid.p384.VerifyingKey)
      (Q : nist.Point) (hQ : p384OnCurve Q) (hpt : p384Represents2 Q (pairNat6 key.point.xy.val))
      (r s e : mid.p384.Scalar) :
    mid.p384.VerifyingKey.vg_ecdsa_verify key vg r s e ⦃ res =>
      (ecdsaP384Verifies Q (wordsNat e.val) (wordsNat r.val) (wordsNat s.val) ∧
          res = core.result.Result.Ok ()) ∨
        (¬ ecdsaP384Verifies Q (wordsNat e.val) (wordsNat r.val) (wordsNat s.val) ∧
          res = core.result.Result.Err error.Error.BadSignature) ⦄

/-- Where `MulBase::check` passes, key generation and ECDSA signing take
VG's `d·G`, and where `Verify::check` does, verification takes VG's;
otherwise rind's own run. The theorems cover both. -/
def RunsP384 : Prop := P384Checks ∧ RunsP384Vg
END aarch64 -/

-- END vg
/-- `b` is X9.62's uncompressed encoding of `d` times the generator. -/
def p384PublicKey (d : Nat) (b : List U8) : Prop :=
  b.length = 97 ∧ b.head? = some 4#u8 ∧ p384Pow p384G d = some (p384Coords b)

namespace P384

/-! ## Limbs -/

theorem wordsNat_inj : ∀ (a b : List U64), a.length = b.length → wordsNat a = wordsNat b → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [wordsNat, List.map_cons, Nat.ofDigits_cons] at h
    have hx := x.hBounds
    have hy := y.hBounds
    simp only [UScalarTy.numBits] at hx hy
    have e : x.val = y.val := by omega
    have e' : wordsNat xs = wordsNat ys := by simp only [wordsNat]; omega
    rw [UScalar.eq_of_val_eq e, wordsNat_inj xs ys (by simpa using hl) e']

/-! ## Selects and negation -/

/-- Indexing an array with `..`, as `&a[..]` and `&mut a[..]` do. -/
theorem full_index {T : Type} {N : Usize} (a : Std.Array T N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () =
        ok a.to_slice ∧
      core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () =
        ok (a.to_slice, fun s => Std.Array.from_slice a s) := by
  simp [core.array.Array.index, core.array.Array.index_mut, core.ops.index.IndexSlice,
    core.ops.index.IndexMutSlice, core.slice.index.Slice.index, core.slice.index.Slice.index_mut]

/-- A slice `bignum_mux` filled, written back over an array, is the array whose
limbs it holds. -/
theorem from_slice_of_wordsNat {N : Usize} (a q : Std.Array U64 N) (r : Slice U64) (hl : r.length = N.val)
    (h : wordsNat r.val = wordsNat q.val) : a.from_slice r = q := by
  have hl' : r.val.length = N.val := by simpa [Slice.length] using hl
  apply Std.Array.ext
  rw [Array.from_slice_val _ _ (by simp [hl']), wordsNat_inj r.val q.val (by rw [hl', q.property]) h]

@[step]
theorem jac_select_spec (p0 p1 : mid.p384.JacobianMontPoint) (s : U8) :
    mid.p384.JacobianMontPoint.select p0 p1 s ⦃ r => r = if s.val = 0 then p0 else p1 ⦄ := by
  unfold mid.p384.JacobianMontPoint.select mid.p384.JacobianMontPoint.zero
  simp only [full_index]
  step as ⟨sel, hsel⟩
  step with bignum_mux_spec sel (Array.repeat 18#usize 0#u64).to_slice p1.xyz.to_slice p0.xyz.to_slice
    (by simp) (by simp) as ⟨r, hrl, hrv⟩
  have hs : sel.val = s.val := by rw [hsel, UScalar.cast_val_eq]; scalar_tac
  have hl : r.length = (18#usize).val := by simpa using hrl
  rw [hs] at hrv
  by_cases h0 : s.val = 0
  · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, Array.val_to_slice] at hrv ⊢
    rw [from_slice_of_wordsNat _ p0.xyz r hl hrv]
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, Array.val_to_slice] at hrv ⊢
    rw [from_slice_of_wordsNat _ p1.xyz r hl hrv]

@[step]
theorem fe_select_spec (p0 p1 : mid.p384.FieldElement) (s : U8) :
    mid.p384.FieldElement.select p0 p1 s ⦃ r => r = if s.val = 0 then p0 else p1 ⦄ := by
  unfold mid.p384.FieldElement.select mid.p384.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  simp only [full_index, bind_ok]
  step as ⟨sel, hsel⟩
  step with bignum_mux_spec sel (Array.repeat 6#usize core.default.DefaultU64.default).to_slice
    p1.to_slice p0.to_slice (by simp) (by simp) as ⟨r, hrl, hrv⟩
  have hs : sel.val = s.val := by rw [hsel, UScalar.cast_val_eq]; scalar_tac
  have hl : r.length = (6#usize).val := by simpa using hrl
  rw [hs] at hrv
  by_cases h0 : s.val = 0
  · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, Array.val_to_slice] at hrv ⊢
    exact from_slice_of_wordsNat _ p0 r hl hrv
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, Array.val_to_slice] at hrv ⊢
    exact from_slice_of_wordsNat _ p1 r hl hrv

@[step]
theorem fe_negate_spec (a : mid.p384.FieldElement) (ha : feNat a ≤ p384) :
    mid.p384.FieldElement.negate_mod_p a ⦃ r => feNat r = (p384 - feNat a) % p384 ⦄ := by
  unfold mid.p384.FieldElement.negate_mod_p mid.p384.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*

/-- `maybe_negate_y` keeps x and negates y mod p when `sign` is nonzero. -/
@[step]
theorem maybe_negate_y_spec (pt : mid.p384.AffineMontPoint) (sign : U8) (hy : (pairNat6 pt.xy.val).2 ≤ p384) :
    mid.p384.AffineMontPoint.maybe_negate_y pt sign ⦃ r =>
      pairNat6 r.xy.val = ((pairNat6 pt.xy.val).1,
        if sign.val = 0 then (pairNat6 pt.xy.val).2 else (p384 - (pairNat6 pt.xy.val).2) % p384) ⦄ := by
  unfold mid.p384.AffineMontPoint.maybe_negate_y
  have hl : (pt.xy.val).length = 12 := pt.xy.property
  step as ⟨fy, hfy⟩
  step with fe_negate_spec fy (by rw [hfy]; exact hy) as ⟨ny, hny⟩
  step as ⟨sel, hsel⟩
  step*
  · simp [mid.p384.AffineMontPoint.Y]
  · simp [mid.p384.AffineMontPoint.Y]
  · simp [s_post1, s1_post, mid.p384.AffineMontPoint.Y]
  · have hsl : sel.val.length = 6 := sel.property
    have hv : (index_mut_back s2).val = pt.xy.val.take 6 ++ sel.val := by
      rw [s_post2, s2_post, s1_post, Array.val_to_slice]
      simp only [mid.p384.AffineMontPoint.Y]
      generalize pt.xy.val = l at hl ⊢
      match l, hl with
      | [a, b, c, d, e, f, g, h', i, j, k, m], _ =>
        generalize sel.val = q at hsl ⊢
        match q, hsl with
        | [a', b', c', d', e', f'], _ => simp [List.setSlice!]
    rw [hv, pairNat6_append _ _ (by simp [hl]) hsl]
    simp only [pairNat6, Prod.mk.injEq, true_and]
    rw [hsel]
    split_ifs
    · exact hfy
    · exact hny.trans (by rw [hfy]; rfl)

@[step]
theorem lookup_comb_spec (h : Runs) (table : Std.Array U64 192#usize) (index : U8) :
    mid.p384.AffineMontPoint.lookup_comb table index ⦃ r =>
      r.xy.val = if 1 ≤ index.val ∧ index.val ≤ 16 then (table.val.drop (12 * (index.val - 1))).take 12
        else List.replicate 12 0#u64 ⦄ := by
  unfold mid.p384.AffineMontPoint.lookup_comb mid.p384.AffineMontPoint.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  simp only [lift, bind_ok]
  step with p384_aff_select h _ table.to_slice index (by simp) as ⟨r, hr⟩
  simpa using hr

/-! ## Points -/

/-- `pt` holds `P` in Jacobian Montgomery form. -/
def jrep (P : nist.Point) (pt : mid.p384.JacobianMontPoint) : Prop :=
  p384Represents P (tripleNat6 pt.xyz.val)

@[step]
theorem infinity_spec : mid.p384.JacobianMontPoint.infinity ⦃ pt => jrep none pt ⦄ := by
  unfold mid.p384.JacobianMontPoint.infinity
  simp only [WP.spec_ok, jrep, p384Represents, tripleNat6, Array.make]
  refine ⟨by simp [wordsNat, Nat.ofDigits, p384], by simp [wordsNat, Nat.ofDigits, p384],
    by simp [wordsNat, Nat.ofDigits, p384], ?_⟩
  simp [wordsNat, Nat.ofDigits, nist.ofJacobian]

/-- `add_inplace_affine` keeps the point for a zero digit, and otherwise adds
the affine point, which must differ from it. -/
@[step]
theorem add_inplace_affine_spec (_h : Runs) (pt : mid.p384.JacobianMontPoint) (p : mid.p384.AffineMontPoint)
    (digit : U8) {P1 P2 : nist.Point} (h1 : jrep P1 pt) (h2 : p384Represents2 P2 (pairNat6 p.xy.val)) :
    mid.p384.JacobianMontPoint.add_inplace_affine pt p digit ⦃ r =>
      (digit.val = 0 → r = pt) ∧
        (digit.val ≠ 0 → P1 ≠ P2 →
          jrep (p384Add P1 P2) r) ⦄ := by
  unfold mid.p384.JacobianMontPoint.add_inplace_affine
  step as ⟨inf, hinf⟩
-- BEGIN assembly
  step as ⟨a, ha'⟩
  have ha := (ha' P1 P2 h1 h2).1
-- END assembly
  -- armv7: step with nist.P384.p384_montjmixadd_spec inf.xyz pt.xyz p.xy h1 h2 as ⟨a, ha, _⟩
  step as ⟨r, hr⟩
  rw [hr]
  refine ⟨fun h0 => by simp [h0], fun h0 hne => ?_⟩
  simp only [h0, ↓reduceIte, jrep]
  exact ha hne

theorem double_inplace_n_spec (_h : Runs) (iter : core.ops.range.Range Usize) (pt : mid.p384.JacobianMontPoint)
    (P : nist.Point) (hP : jrep P pt) (hle : iter.start.val ≤ iter.end.val) :
    mid.p384.JacobianMontPoint.double_inplace_n_loop iter pt ⦃ r =>
      jrep (Nat.iterate (fun Q => p384Add Q Q) (iter.end.val - iter.start.val) P) r ⦄ := by
  unfold mid.p384.JacobianMontPoint.double_inplace_n_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => iter.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧ x.1.end.val = iter.end.val ∧
      jrep (Nat.iterate (fun Q => p384Add Q Q) (x.1.start.val - iter.start.val) P) x.2)
  · rintro ⟨it, q⟩ ⟨hs0, hs, he, hq⟩
    simp only at hs0 hs he hq ⊢
    unfold mid.p384.JacobianMontPoint.double_inplace_n_loop.body
    step as ⟨o, iter1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
-- BEGIN assembly
      step as ⟨a, ha'⟩
      have ha := ha' _ hq
-- END assembly
      -- armv7: step with nist.P384.p384_montjdouble_spec q.xyz q.xyz hq as ⟨a, ha⟩
      have he1' : iter1.end.val = it.end.val := by rw [he1]
      refine ⟨by omega, by omega, by rw [he1, he], ?_, by omega⟩
      rw [show iter1.start.val - iter.start.val = (it.start.val - iter.start.val) + 1 by omega,
        Function.iterate_succ_apply']
      exact ha
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      rwa [show iter.end.val = it.start.val by omega]
  · exact ⟨le_rfl, hle, rfl, by simpa using hP⟩

/-! ## Booth recoding -/

theorem bv_window_hi (a b : BitVec 64) (s : Nat) (hs1 : 58 < s) (hs : s < 64) :
    ((a >>> s ||| b <<< (64 - s)) &&& 63#64).toNat = (a.toNat + 2 ^ 64 * b.toNat) / 2 ^ s % 64 := by
  have h : (a >>> s ||| b <<< (64 - s)) &&& 63#64 = ((b ++ a) >>> s).setWidth 64 &&& 63#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h63 : (63#64).getLsbD i = decide (i < 6) := by
      rw [show (63#64) = BitVec.ofNat 64 (2 ^ 6 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      simp [hi]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append, h63]
    by_cases h6 : i < 6
    · simp only [h6, decide_true, Bool.and_true, hi]
      by_cases ht : i < 64 - s
      · have : s + i < 64 := by omega
        simp [ht, this]
      · simp only [ht, show ¬ s + i < 64 by omega, decide_false, Bool.not_false, Bool.true_and]
        simp [BitVec.getLsbD_of_ge a (s + i) (by omega), show i - (64 - s) = s + i - 64 by omega]
    · simp [h6]
  rw [h, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt a.isLt, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 6 ∣ 2 ^ 64)]
  ring_nf

theorem bv_window_lo (a : BitVec 64) (s : Nat) :
    ((a >>> s) &&& 63#64).toNat = a.toNat / 2 ^ s % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem wordsNat_chunk (l : List U64) (hl : l.length = 6) (i : Nat) (hi : i < 6) :
    wordsNat l / 2 ^ (64 * i) % 2 ^ 128 =
      (l[i]!).val + 2 ^ 64 * (if i + 1 < 6 then (l[i + 1]!).val else 0) := by
  match l, hl with
  | [a0, a1, a2, a3, a4, a5], _ =>
    have h0 := a0.hBounds; have h1 := a1.hBounds; have h2 := a2.hBounds
    have h3 := a3.hBounds; have h4 := a4.hBounds; have h5 := a5.hBounds
    simp only [UScalarTy.numBits] at h0 h1 h2 h3 h4 h5
    simp only [wordsNat, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil]
    interval_cases i <;> simp <;> omega


theorem window_bits (k w A B : Nat) (hAB : k / 2 ^ (64 * ((5 * w - 1) / 64)) % 2 ^ 128 = A + 2 ^ 64 * B) :
    k / 2 ^ (5 * w - 1) % 64 = (A + 2 ^ 64 * B) / 2 ^ ((5 * w - 1) % 64) % 64 := by
  set bit := 5 * w - 1
  have hs : bit % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hb : 2 ^ bit = 2 ^ (64 * (bit / 64)) * 2 ^ (bit % 64) := by
    rw [← pow_add, Nat.div_add_mod]
  have hd : 2 ^ (bit % 64) * 64 ∣ 2 ^ 128 := by
    rw [show (64 : Nat) = 2 ^ 6 by norm_num, ← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  rw [hb, ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd _ hd, hAB,
    Nat.mod_mul_right_div_self]

theorem window_lo (A B s : Nat) (hs : s ≤ 58) : (A + 2 ^ 64 * B) / 2 ^ s % 64 = A / 2 ^ s % 64 := by
  have hd : 2 ^ s * 64 ∣ 2 ^ 64 := by
    rw [show (64 : Nat) = 2 ^ 6 by norm_num, ← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self A, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd B), add_zero, Nat.mod_mod]

def recodeD (x : BitVec 8) : BitVec 8 :=
  let sign := ~~~((x >>> 5) - 1)
  let d := ((1#16 <<< 6) - x.setWidth 16 - 1).setWidth 8
  let d1 := (d &&& sign) ||| (x &&& ~~~sign)
  (d1 >>> 1) + (d1 &&& 1)

def recodeS (x : BitVec 8) : BitVec 8 := ~~~((x >>> 5) - 1) &&& 1

theorem recode_ok : ∀ x : BitVec 8, x.toNat < 64 →
    (recodeD x).toNat = boothD x.toNat ∧ (recodeS x).toNat = boothS x.toNat := by
  decide

theorem booth_recode_w5_spec (v : U8) (hv : v.val < 64) :
    mid.p384.booth_recode_w5 v ⦃ d s => d.val = boothD v.val ∧ s.val = boothS v.val ⦄ := by
  unfold mid.p384.booth_recode_w5
  step*
  -- `sign` passes through `black_box`, the value itself.
  simp only [core.hint.black_box, bind_ok]
  step*
  have hd : d2.bv = recodeD v.bv := by
    simp [d2_post, i11_post1, i10_post1, d1_post1, i9_post1, i8_post, i7_post1, d_post, i6_post, i3_post1,
      i5_post, i4_post, i2_post, i1_post, i_post1, recodeD, UScalar.cast_bv_eq]
  have hs : i12.bv = recodeS v.bv := by
    simp [i12_post1, i2_post, i1_post, i_post1, recodeS]
  have h := recode_ok v.bv (by simpa using hv)
  simp only [UScalar.val, hd, hs]
  exact h


/-- The first `n` of `windows` hold `k`'s Booth digits and signs. -/
def WindowsOk (k : Nat) (windows : Std.Array (U8 × U8) 77#usize) (n : Nat) : Prop :=
  ∀ i < n, ((windows.val[i]!).1).val = boothD (window k i) ∧ ((windows.val[i]!).2).val = boothS (window k i)

theorem window_lt (k w : Nat) : window k w < 64 := by
  unfold window; split <;> exact Nat.mod_lt _ (by norm_num)

theorem windowsOk_update (k : Nat) (windows : Std.Array (U8 × U8) 77#usize) (n : Nat) (hn : n < 77)
    (h : WindowsOk k windows n) (p : U8 × U8) (hp1 : p.1.val = boothD (window k n))
    (hp2 : p.2.val = boothS (window k n)) (idx : Usize) (hidx : idx.val = n) (w : Std.Array (U8 × U8) 77#usize)
    (hw : w = windows.set idx p) :
    WindowsOk k w (n + 1) := by
  have hl : windows.val.length = 77 := windows.property
  intro i hi
  rw [hw, Std.Array.set_val_eq, hidx]
  by_cases hin : i = n
  · subst hin
    simp_lists [hp1, hp2]
  · have h' := h i (by omega)
    simp_lists
    rwa [getElem!_pos _ _ (by omega)] at h'

theorem booth_w5_loop_spec (a : Std.Array U64 6#usize) (iter : core.ops.range.Range Usize)
    (windows : Std.Array (U8 × U8) 77#usize) (hs1 : 1 ≤ iter.start.val) (hs : iter.start.val ≤ 77)
    (he : iter.end.val = 77) (hw : WindowsOk (wordsNat a.val) windows iter.start.val) :
    mid.p384.Scalar.booth_w5_loop iter a windows ⦃ r => WindowsOk (wordsNat a.val) r 77 ⦄ := by
  unfold mid.p384.Scalar.booth_w5_loop
  apply loop.spec_decr_nat (fun x => 77 - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ 77 ∧ x.1.end.val = 77 ∧
      WindowsOk (wordsNat a.val) x.2 x.1.start.val)
  · rintro ⟨it, ws⟩ ⟨hs1, hs, he, hw⟩
    simp only at hs1 hs he hw ⊢
    unfold mid.p384.Scalar.booth_w5_loop.body
    step as ⟨o, iter1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      have he1' : iter1.end.val = it.end.val := by rw [he1]
      step as ⟨i, hi⟩
      step as ⟨bit, hbit, hbit1⟩
      step as ⟨word, hword⟩
      step as ⟨shift, hshift⟩
      step as ⟨i1, hi1⟩
      step as ⟨value, hvalue0, hvalue⟩
      have hl : a.val.length = 6 := a.property
      have hwd : word.val < 6 := by omega
      have hchunk := wordsNat_chunk a.val hl word.val hwd
      have hwv : word.val = (5 * it.start.val - 1) / 64 := by omega
      have hsv : shift.val = (5 * it.start.val - 1) % 64 := by omega
      have hbits := window_bits (wordsNat a.val) it.start.val _ _ (by rw [← hwv]; exact hchunk)
      have hwin : window (wordsNat a.val) it.start.val = wordsNat a.val / 2 ^ (5 * it.start.val - 1) % 64 := by
        unfold window; simp [show it.start.val ≠ 0 by omega]
      have hA : i1 = a.val[word.val]! := by rw [hi1]; exact (getElem!_pos _ _ (by omega)).symm
      apply WP.spec_bind (Pₘ := fun x : core.ops.range.Range Usize × U64 =>
        x.1 = iter1 ∧ (x.2 &&& 63#u64).val = window (wordsNat a.val) it.start.val)
      · rw [hwin, hbits, ← hsv, ← hA]
        split
        · rename_i h58
          have h58' : 58 < shift.val := by scalar_tac
          split
          · rename_i h5
            have h5' : word.val < 5 := by scalar_tac
            step as ⟨w1, hw1⟩
            step as ⟨b1, hb1⟩
            step as ⟨t, ht, ht1⟩
            step as ⟨y, hy, hy1⟩
            simp only [show word.val + 1 < 6 by omega, ↓reduceIte]
            have hb : b1 = a.val[word.val + 1]! := by
              rw [hb1, getElem!_pos _ _ (by omega)]; simp only [hw1]
            show ((value ||| y) &&& 63#u64).bv.toNat = _
            rw [UScalar.bv_and, UScalar.bv_or, hvalue, hy1, ht, ← hb]
            exact bv_window_hi i1.bv b1.bv shift.val h58' (by omega)
          · rename_i h5
            have h5' : word.val = 5 := by scalar_tac
            simp only [bind_ok, WP.spec_ok, true_and]
            simp only [show ¬ (word.val + 1 < 6) by omega, ↓reduceIte, mul_zero, add_zero]
            show (value &&& 63#u64).bv.toNat = _
            rw [UScalar.bv_and, hvalue]
            exact bv_window_lo i1.bv shift.val
        · rename_i h58
          have h58' : shift.val ≤ 58 := by scalar_tac
          simp only [WP.spec_ok, true_and]
          rw [window_lo _ _ _ h58']
          show (value &&& 63#u64).bv.toNat = _
          rw [UScalar.bv_and, hvalue]
          exact bv_window_lo i1.bv shift.val
      · rintro ⟨iter2, value1⟩ ⟨hit, hv1⟩
        simp only at hit hv1 ⊢
        subst hit
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        have hi3v : i3.val = window (wordsNat a.val) it.start.val := by
          rw [hi3, UScalar.cast_val_eq, hi2, hv1]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le (window_lt _ _) (by decide))
        step with booth_recode_w5_spec i3 (by rw [hi3v]; exact window_lt _ _) as ⟨p, hd, hsg⟩
        step as ⟨a1, ha1⟩
        refine ⟨by omega, by omega, by rw [he1', he], ?_, by omega⟩
        rw [hst]
        exact windowsOk_update _ ws _ (by omega) hw p (by rw [hd, hi3v]) (by rw [hsg, hi3v]) _ rfl a1 ha1
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      rwa [show (77 : Nat) = it.start.val by omega]
  · exact ⟨hs1, hs, he, hw⟩

theorem booth_w5_spec (k : mid.p384.Scalar) :
    mid.p384.Scalar.booth_w5 k ⦃ r => WindowsOk (wordsNat k.val) r 77 ⦄ := by
  unfold mid.p384.Scalar.booth_w5
  have hl : k.val.length = 6 := k.property
  step as ⟨i, hi⟩
  step as ⟨i1, hi1, hi1'⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hW : wordsNat k.val % 2 ^ 64 = i.val := by
    have h := wordsNat_chunk k.val hl 0 (by norm_num)
    rw [hi, ← getElem!_pos _ _ (by omega)]
    simp only [mul_zero, pow_zero, Nat.div_one, zero_add, show 1 < 6 by norm_num, ↓reduceIte] at h
    have hb := (k.val[0]!).hBounds
    simp only [UScalarTy.numBits] at hb
    omega
  have hi3v : i3.val = window (wordsNat k.val) 0 := by
    rw [hi3, UScalar.cast_val_eq, hi2, UScalar.val_and, hi1,
      show (63#u64).val = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    simp only [window, ↓reduceIte, pow_one]
    rw [U64.size_def]; simp only [U64.numBits, UScalarTy.numBits]
    omega
  step with booth_recode_w5_spec i3 (by rw [hi3v]; exact window_lt _ _) as ⟨p, hd, hsg⟩
  step as ⟨a, ha⟩
  apply booth_w5_loop_spec k _ a (by simp) (by simp) (by simp)
  have := windowsOk_update (wordsNat k.val) (Array.repeat 77#usize (0#u8, 0#u8)) 0 (by norm_num)
    (fun i hi => absurd hi (Nat.not_lt_zero _)) p (by rw [hd, hi3v]) (by rw [hsg, hi3v]) _ rfl a ha
  simpa using this

/-! ## The comb -/

theorem pairNat6_take12 (l : List U64) : pairNat6 (l.take 12) = pairNat6 l := by
  simp [pairNat6, List.take_take, List.drop_take]

theorem boothD_le (v : Nat) (hv : v < 64) : boothD v ≤ 16 := by
  unfold boothD; split <;> omega

/-- A number's value as a field element in Montgomery form: it times 2⁻³⁸⁴. -/
abbrev dec (x : Nat) : ZMod p384 := (p384RInv : ZMod p384) * x

theorem val_dec (x : Nat) : p384RInv * x % p384 = (dec x).val := by
  rw [dec, ← Nat.cast_mul, ZMod.val_natCast]

theorem ofJacobian_dec (x y z : Nat) :
    nist.ofJacobian p384 (p384RInv * x % p384) (p384RInv * y % p384) (p384RInv * z % p384) =
      if dec z = 0 then none
      else some ((dec x * (dec z ^ 2)⁻¹).val, (dec y * (dec z ^ 3)⁻¹).val) := by
  unfold nist.ofJacobian
  simp only [val_dec, ZMod.natCast_val, ZMod.cast_id', id, ZMod.val_eq_zero]

theorem neg_val (v : ZMod p384) : (p384 - v.val % p384) % p384 = (-v).val := by
  have h := nist.natCast_neg_mod (p := p384) v.val
  rw [ZMod.natCast_val, ZMod.cast_id', id] at h
  rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ p384_pos)]

theorem dec_neg (y : Nat) (hy : y < p384) : dec ((p384 - y) % p384) = -(dec y) := by
  have := nist.natCast_neg_mod (p := p384) y
  rw [Nat.mod_eq_of_lt hy] at this
  simp only [dec]; rw [this]; ring

theorem rep2_neg (P : nist.Point) (x y : Nat) (h : p384Represents2 P (x, y)) :
    p384Represents2 (p384Neg P) (x, (p384 - y) % p384) := by
  obtain ⟨hx, hy, rfl⟩ := h
  refine ⟨hx, Nat.mod_lt _ p384_pos, ?_⟩
  simp only [p384Neg, nist.neg, val_dec, dec_neg y hy, neg_val]

theorem fromM_inj (X Y : p384Curve.Point) (h : nist.fromM X = nist.fromM Y) : X = Y := by
  cases X <;> cases Y <;> simp [nist.fromM] at h ⊢
  exact ⟨ZMod.val_injective _ h.1, ZMod.val_injective _ h.2⟩

/-- The point `a·X`. -/
abbrev gpt (X : p384Curve.Point) (a : Int) : nist.Point := nist.fromM (a • X)

theorem entry_point (X : p384Curve.Point) (hX : nist.fromM X = p384G) (j d s : Nat) :
    (if s = 0 then p384Pow p384G (d * 2 ^ (20 * j)) else p384Neg (p384Pow p384G (d * 2 ^ (20 * j)))) =
      gpt X (signed d s * 32 ^ (4 * j)) := by
  rw [← hX, p384Pow, nist.pow_fromM, ← natCast_zsmul]
  have h32 : ((d * 2 ^ (20 * j) : Nat) : Int) = (d : Int) * 32 ^ (4 * j) := by
    push_cast; congr 1; rw [show (32 : Int) = 2 ^ 5 by norm_num, ← pow_mul]; congr 1; omega
  unfold signed
  split_ifs
  · rw [h32]
  · rw [p384Neg, nist.neg_fromM, ← neg_zsmul, h32, neg_mul]

theorem gpt_ne (X : p384Curve.Point) (hord : addOrderOf X = n384) (a b : Int) (h : ¬ a ≡ b [ZMOD n384]) :
    gpt X a ≠ gpt X b := by
  intro he
  apply h
  have := fromM_inj _ _ he
  rw [zsmul_eq_zsmul_iff_modEq, hord] at this
  exact this

theorem comb_inner_spec (h : Runs) (X : p384Curve.Point) (hX : nist.fromM X = p384G) (hord : addOrderOf X = n384)
    (htab : CombTabulated mid.p384.precomp.CURVE_GENERATOR_PRECOMP_COMB)
    (k : Nat) (hk : k < n384) (windows : Std.Array (U8 × U8) 77#usize) (hw : WindowsOk k windows 77)
    (tooth : Usize) (ht : tooth.val < 4) (iter : core.ops.range.Range Usize) (hs : iter.start.val ≤ 20)
    (he : iter.end.val = 20) (result : mid.p384.JacobianMontPoint)
    (hres : jrep (gpt X (combAcc (digit k) tooth.val iter.start.val)) result) :
    mid.p384.JacobianMontPoint.base_multiply_loop0_loop0 iter windows result tooth ⦃ r =>
      jrep (gpt X (combAcc (digit k) tooth.val 20)) r ⦄ := by
  unfold mid.p384.JacobianMontPoint.base_multiply_loop0_loop0
  have hk384 : k < 2 ^ 384 := lt_trans hk (by simp [n384])
  apply loop.spec_decr_nat (fun x => 20 - x.1.start.val)
    (fun x => x.1.start.val ≤ 20 ∧ x.1.end.val = 20 ∧
      jrep (gpt X (combAcc (digit k) tooth.val x.1.start.val)) x.2)
  · rintro ⟨it, res⟩ ⟨hs, he, hres⟩
    simp only at hs he hres ⊢
    unfold mid.p384.JacobianMontPoint.base_multiply_loop0_loop0.body
    step as ⟨o, iter1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      have he1' : iter1.end.val = it.end.val := by rw [he1]
      have hj : it.start.val < 20 := by omega
      have hacc := combAcc_succ (digit k) _ _ ht hj
      rw [← hst] at hacc
      step as ⟨i, hi⟩
      step as ⟨w, hwv⟩
      split
      · rename_i hw77
        have hw77' : 4 * it.start.val + tooth.val < 77 := by scalar_tac
        simp only [hw77', ↓reduceIte] at hacc
        have hwn : w.val = 4 * it.start.val + tooth.val := by scalar_tac
        step as ⟨pr, hpr⟩
        obtain ⟨dg, sg⟩ := pr
        step as ⟨tbl, htbl⟩
        step as ⟨tmp, htmp⟩
        set j := it.start.val with hjdef
        set t := tooth.val with htdef
        have hwk := hw (4 * j + t) hw77'
        have hpr' : windows.val[w.val]! = (dg, sg) := by
          rw [getElem!_pos _ _ (by rw [windows.property]; scalar_tac)]; exact hpr.symm
        have hpr'' : windows.val[4 * j + t]! = (dg, sg) := by rw [← hwn]; exact hpr'
        rw [hpr''] at hwk
        obtain ⟨hdg, hsg⟩ := hwk
        simp only at hdg hsg
        have hdig : digit k (4 * j + t) = signed dg.val sg.val := by rw [digit, hdg, hsg]
        have hd16 : dg.val ≤ 16 := by rw [hdg]; exact boothD_le _ (window_lt _ _)
        have htbl' : tbl.val = (mid.p384.precomp.CURVE_GENERATOR_PRECOMP_COMB.val[j]!).val := by
          rw [htbl, getElem!_pos _ _ (by rw [Std.Array.property]; scalar_tac)]
        by_cases hd0 : dg.val = 0
        · have hz : pairNat6 tmp.xy.val = (0, 0) := by
            rw [htmp]; simp [hd0, pairNat6, wordsNat, Nat.ofDigits]
          step with maybe_negate_y_spec tmp sg (by rw [hz]; exact Nat.zero_le _) as ⟨tmp1, htmp1⟩
          have hP2 : p384Represents2 (some (0, 0)) (pairNat6 tmp1.xy.val) := by
            rw [htmp1, hz]
            simp [p384Represents2, p384_pos]
          step with add_inplace_affine_spec h _ _ _ hres hP2 as ⟨r1, hr0, hr1⟩
          refine ⟨by omega, by rw [he1', he], ?_, by omega⟩
          rw [hacc, hdig, hd0, hr0 hd0]
          simpa [signed] using hres
        · have hentry := htab j hj dg.val (by omega) hd16
          rw [ite_eq_left ⟨by omega, hd16⟩] at htmp
          rw [← htbl', ← pairNat6_take12, ← htmp] at hentry
          have hy := hentry.2.1
          step with maybe_negate_y_spec tmp sg (le_of_lt hy) as ⟨tmp1, htmp1⟩
          have hP2 : p384Represents2 (gpt X (digit k (4 * j + t) * 32 ^ (4 * j))) (pairNat6 tmp1.xy.val) := by
            rw [hdig, ← entry_point X hX j dg.val sg.val, htmp1]
            split_ifs with hs0
            · exact hentry
            · exact rep2_neg _ _ _ hentry
          have hne : digit k (4 * j + t) ≠ 0 := by
            rw [hdig]; unfold signed; split <;> omega
          have hne' := gpt_ne X hord _ _ (comb_ne (digit k) (fun w _ => digit_abs k w) (digit_76 k hk384) k
            (booth_sum k hk384) hk t j ht hj hw77' hne)
          step with add_inplace_affine_spec h _ _ _ hres hP2 as ⟨r1, hr0, hr1⟩
          refine ⟨by omega, by rw [he1', he], ?_, by omega⟩
          rw [hacc, gpt, add_zsmul, ← nist.fromM_add]
          exact hr1 hd0 hne'
      · rename_i hw77
        have hw77' : ¬ 4 * it.start.val + tooth.val < 77 := by scalar_tac
        simp only [hw77', ↓reduceIte, add_zero] at hacc
        simp only [WP.spec_ok]
        exact ⟨by omega, by rw [he1', he], by rw [hacc]; exact hres, by omega⟩
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      rwa [show (20 : Nat) = it.start.val by omega]
  · exact ⟨hs, he, hres⟩


theorem iterate_double (X : p384Curve.Point) (n : Nat) (a : Int) :
    (fun Q => p384Add Q Q)^[n] (gpt X a) = gpt X (2 ^ n * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, gpt, p384Add, nist.fromM_add, ← add_zsmul, pow_succ]
    ring_nf

/-- The accumulator once tooth `m`'s pass finishes, before the pass of
tooth `m - 1`: none yet for `m` = 4. -/
def toothAcc (k m : Nat) : Int := if m = 4 then 0 else combAcc (digit k) m 20

theorem comb_outer_spec (h : Runs) (X : p384Curve.Point) (hX : nist.fromM X = p384G) (hord : addOrderOf X = n384)
    (htab : CombTabulated mid.p384.precomp.CURVE_GENERATOR_PRECOMP_COMB)
    (k : Nat) (hk : k < n384) (windows : Std.Array (U8 × U8) 77#usize) (hw : WindowsOk k windows 77)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hs : iter.iter.start.val = 0)
    (he : iter.iter.end.val ≤ 4) (result : mid.p384.JacobianMontPoint)
    (hres : jrep (gpt X (toothAcc k iter.iter.end.val)) result) :
    mid.p384.JacobianMontPoint.base_multiply_loop0 iter windows result ⦃ r =>
      jrep (gpt X (combAcc (digit k) 0 20)) r ⦄ := by
  unfold mid.p384.JacobianMontPoint.base_multiply_loop0
  apply loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start.val = 0 ∧ x.1.iter.end.val ≤ 4 ∧ jrep (gpt X (toothAcc k x.1.iter.end.val)) x.2)
  · rintro ⟨it, res⟩ ⟨hs, he, hres⟩
    simp only at hs he hres ⊢
    unfold mid.p384.JacobianMontPoint.base_multiply_loop0.body
    step as ⟨o, it1, hst, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he1⟩ := ho
      simp only
      have hst' : it1.iter.start.val = 0 := by rw [hst]; exact hs
      set t := it1.iter.end.val with htdef
      have ht : t < 4 := by omega
      apply WP.spec_bind (Pₘ := fun r1 => jrep (gpt X (combAcc (digit k) t 0)) r1)
      · split
        · rename_i h3
          have h3' : t ≠ 3 := by
            intro e
            have : it1.iter.end = 3#usize := UScalar.eq_of_val_eq (by simp [← htdef, e])
            simp [this] at h3
          step with double_inplace_n_spec h { start := 0#usize, «end» := 5#usize } res _ hres (by simp) as ⟨r1, hr1⟩
          rw [iterate_double] at hr1
          have hm : it.iter.end.val = t + 1 := by omega
          rw [hm, toothAcc, ite_eq_right (by omega)] at hr1
          rw [combAcc_tooth _ _ (by omega)]
          simpa using hr1
        · rename_i h3
          have h3' : t = 3 := by simpa using h3
          simp only [WP.spec_ok]
          have hm : it.iter.end.val = 4 := by omega
          rw [hm, toothAcc, ite_eq_left rfl] at hres
          rw [h3', combAcc_start]
          exact hres
      · intro r1 hr1
        step with comb_inner_spec h X hX hord htab k hk windows hw it1.iter.end (by omega)
          { start := 0#usize, «end» := 20#usize } (by simp) (by simp) r1 (by simpa using hr1) as ⟨r2, hr2⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [toothAcc, ite_eq_right (by omega)]
        exact hr2
    · obtain ⟨rfl⟩ := ho
      simp only [WP.spec_ok]
      have h0 : it.iter.end.val = 0 := by omega
      rw [h0, toothAcc, ite_eq_right (by norm_num)] at hres
      exact hres
  · exact ⟨hs, he, hres⟩

@[step]
theorem base_multiply_spec (h : Runs) (htab : CombTabulated mid.p384.precomp.CURVE_GENERATOR_PRECOMP_COMB)
    (k : mid.p384.Scalar) (hk : wordsNat k.val < n384) :
    mid.p384.JacobianMontPoint.base_multiply k ⦃ r => jrep (p384Pow p384G (wordsNat k.val)) r ⦄ := by
  obtain ⟨X, hX, hX0, hn⟩ := p384_fromM_G
  have hord : addOrderOf X = n384 := addOrderOf_eq_prime hn hX0
  have hk384 : wordsNat k.val < 2 ^ 384 := lt_trans hk (by simp [n384])
  unfold mid.p384.JacobianMontPoint.base_multiply
  step with booth_w5_spec k as ⟨windows, hw⟩
  step with infinity_spec as ⟨inf, hinf⟩
  step as ⟨iter, hiter⟩
  apply WP.spec_mono (comb_outer_spec h X hX hord htab _ hk windows hw iter (by rw [hiter]; rfl) (by rw [hiter]; decide) inf
    (by rw [hiter]; show jrep (nist.fromM ((if 4 = 4 then 0 else _ : Int) • X)) inf; rw [ite_eq_left rfl, zero_zsmul]; exact hinf))
  intro r hr
  rw [combAcc_end, booth_sum _ hk384] at hr
  rw [← hX, p384Pow, nist.pow_fromM, ← natCast_zsmul]
  exact hr


/-! ## Key generation -/

@[step]
theorem private_eq_spec (a b : mid.p384.Scalar) :
    mid.p384.Scalar.private_eq a b ⦃ r => r = decide (wordsNat a.val = wordsNat b.val) ⦄ := by
  unfold mid.p384.Scalar.private_eq
  step*

@[step]
theorem reduce_mod_n_spec (a : mid.p384.Scalar) :
    mid.p384.Scalar.reduce_mod_n a ⦃ r => wordsNat r.val = wordsNat a.val % n384 ⦄ := by
  unfold mid.p384.Scalar.reduce_mod_n mid.p384.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*

theorem into_range_check_spec (sc : mid.p384.Scalar) :
    mid.p384.Scalar.into_range_check sc ⦃ r =>
      if 0 < wordsNat sc.val ∧ wordsNat sc.val < n384 then r = .Ok sc
      else r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  unfold mid.p384.Scalar.into_range_check mid.p384.Scalar.is_zero
    mid.p384.Scalar.Insts.CoreDefaultDefault.default core.default.DefaultArray.default low.ct.into_public
  simp only [core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from, lift,
    bind_ok, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]
  step as ⟨red, hred⟩
  step as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  have hn : 0 < n384 := by simp [n384]
  have hbv : b = decide (wordsNat sc.val < n384) := by
    rw [hb, hred]; exact decide_eq_decide.mpr (Nat.mod_eq_iff_lt (by omega))
  have hb1v : b1 = decide (wordsNat sc.val = 0) := by
    rw [hb1]; congr 2
  -- The verdict is a word, 1 exactly when `b` holds and `b1` does not.
  have hword : core.convert.num.FromU64Bool.from b &&& (core.convert.num.FromU64Bool.from b1 ^^^ 1#u64) =
      if b && !b1 then 1#u64 else 0#u64 := by
    cases b <;> cases b1 <;> decide
  rw [hword]
  subst hbv hb1v
  by_cases hr : 0 < wordsNat sc.val ∧ wordsNat sc.val < n384
  · have h0 : wordsNat sc.val ≠ 0 := by omega
    simp only [hr, h0, decide_true, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte]
    split
    · simp
    · contradiction
  · simp only [hr, ↓reduceIte]
    have hv : (decide (wordsNat sc.val < n384) && !decide (wordsNat sc.val = 0)) = false := by
      by_cases h0 : wordsNat sc.val = 0
      · simp [h0]
      · have : ¬ wordsNat sc.val < n384 := fun h => hr ⟨by omega, h⟩
        simp [this]
    simp only [hv, Bool.false_eq_true, ↓reduceIte]
    split
    · contradiction
    · simp

theorem be_any_size_48_spec (s : Slice U8) (h : s.length = 48) :
    mid.util.big_endian_slice_any_size_to_u64x6 s ⦃ o =>
      ∃ w, o = some w ∧ wordsNat w.val = beNat s.val ⦄ := by
  unfold mid.util.big_endian_slice_any_size_to_u64x6
  have hl : s.len = 48#usize := by
    apply UScalar.eq_of_val_eq; simpa [Slice.len, Slice.length] using h
  simp only [core.array.TryFromSharedArraySlice.try_from, hl, ↓reduceDIte]
  step as ⟨w, hw⟩
  simp [hw]

theorem add_leading_zeroes_6_spec (s : Slice U8) (h : s.length < 48) :
    mid.util.big_endian_slice_any_size_to_u64x6.add_leading_zeroes s ⦃ w =>
      wordsNat w.val = beNat s.val ⦄ := by
  unfold mid.util.big_endian_slice_any_size_to_u64x6.add_leading_zeroes
  have hsl : s.len.val = s.length := rfl
  step as ⟨i, hi⟩
  step as ⟨i2, hi2⟩
  step with index_mut_from_spec (Array.repeat 48#usize 0#u8) i2 (by scalar_tac) as ⟨d, back, hdl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 d s
      (by simp only [Slice.length] at hdl hsl h ⊢; omega)
    as ⟨d1, hd1⟩
  step as ⟨w, hw⟩
  rw [hw, hback d1 (by subst hd1; simp only [Slice.length] at hdl hsl h ⊢; omega), hd1, Array.repeat_val,
    List.take_replicate]
  exact beNat_zeros _ _

theorem remove_leading_zeroes_6_spec (s : Slice U8) (h : 48 < s.length) :
    mid.util.big_endian_slice_any_size_to_u64x6.remove_leading_zeroes_loop s ⦃ o =>
      if beNat s.val < 2 ^ 384 then ∃ w, o = some w ∧ wordsNat w.val = beNat s.val
      else o = none ⦄ := by
  unfold mid.util.big_endian_slice_any_size_to_u64x6.remove_leading_zeroes_loop
  apply loop.spec_decr_nat (fun x : Slice U8 => x.length)
    (fun x => 48 < x.length ∧ beNat x.val = beNat s.val)
  · rintro x ⟨hx, hv⟩
    unfold mid.util.big_endian_slice_any_size_to_u64x6.remove_leading_zeroes_loop.body
    rcases hxv : x.val with _ | ⟨b, t⟩
    · simp [Slice.length, hxv] at hx
    obtain ⟨r, hr, hrv⟩ : ∃ r : Slice U8,
        core.slice.Slice.split_first x = ok (some (b, r)) ∧ r.val = t := by
      unfold core.slice.Slice.split_first; split <;> rename_i h' <;> simp_all
    have hxl : x.length = t.length + 1 := by simp [Slice.length, hxv]
    have hrl : r.length = t.length := by simp [Slice.length, hrv]
    rw [hr]
    simp only [bind_ok]
    show (if b = 0#u8 then _ else _) ⦃ _ ⦄
    by_cases hb : b = 0#u8
    · have hrz : beNat r.val = beNat s.val := by
        rw [← hv, hxv, hrv, hb]; exact (beNat_zeros 1 t).symm
      simp only [hb, ↓reduceIte]
      by_cases hr32 : r.length = 48
      · have hl : r.len = 48#usize :=
          UScalar.eq_of_val_eq (by simpa [Slice.len, Slice.length] using hr32)
        have hlt : beNat s.val < 2 ^ 384 := by
          rw [← hrz]; have := beNat_lt r.val; rwa [show r.val.length = 48 from hr32] at this
        simp only [core.array.TryFromSharedArraySlice.try_from, hl, ↓reduceDIte, bind_ok]
        step as ⟨w, hw⟩
        simp only [hlt, ↓reduceIte]
        exact ⟨w, rfl, by rw [hw, ← hrz]; simp⟩
      · have hl : ¬ r.len = 48#usize := by
          intro h'; apply hr32; simpa [Slice.len, Slice.length] using congrArg UScalar.val h'
        simp only [core.array.TryFromSharedArraySlice.try_from, hl, ↓reduceDIte, bind_ok,
          WP.spec_ok]
        exact ⟨⟨by omega, hrz⟩, by omega⟩
    · simp only [hb, ↓reduceIte, WP.spec_ok]
      have hge : 2 ^ 384 ≤ beNat s.val := by
        rw [← hv, hxv]
        calc 2 ^ 384 = 256 ^ 48 := by norm_num
          _ ≤ 256 ^ t.length := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ beNat (b :: t) := beNat_ge_of_head hb
      simp only [show ¬ beNat s.val < 2 ^ 384 by omega, ↓reduceIte]
  · exact ⟨h, rfl⟩

/-- `big_endian_slice_any_size_to_u64x6` of bytes of any length: their
big-endian value, if it fits 384 bits. -/
theorem be_any_size_6_spec (s : Slice U8) :
    mid.util.big_endian_slice_any_size_to_u64x6 s ⦃ o =>
      if beNat s.val < 2 ^ 384 then ∃ w, o = some w ∧ wordsNat w.val = beNat s.val
      else o = none ⦄ := by
  by_cases h32 : s.length = 48
  · have hlt : beNat s.val < 2 ^ 384 := by
      have := beNat_lt s.val; rwa [show s.val.length = 48 from h32] at this
    simp only [hlt, ↓reduceIte]
    exact be_any_size_48_spec s h32
  unfold mid.util.big_endian_slice_any_size_to_u64x6
  have hl : ¬ s.len = 48#usize := by
    intro h; apply h32; simpa [Slice.len, Slice.length] using congrArg UScalar.val h
  have hsl : s.len.val = s.length := rfl
  simp only [core.array.TryFromSharedArraySlice.try_from, hl, ↓reduceDIte, bind_ok]
  step as ⟨i1, hi1⟩
  split
  · rename_i hlt
    have hs : s.length < 48 := by scalar_tac
    step with add_leading_zeroes_6_spec s hs as ⟨w, hw⟩
    have hb : beNat s.val < 2 ^ 384 :=
      lt_of_lt_of_le (beNat_lt s.val)
        (by rw [show (2 : Nat) ^ 384 = 256 ^ 48 by norm_num]
            exact Nat.pow_le_pow_right (by norm_num) (by simp [Slice.length] at hs; omega))
    simp only [hb, ↓reduceIte]
    exact ⟨w, rfl, hw⟩
  · rename_i hge
    exact remove_leading_zeroes_6_spec s (by scalar_tac)

/-- `Scalar::from_bytes_checked` of big-endian bytes of any length: their
value, if it is in [1, n). -/
theorem from_bytes_checked_spec (bytes : Slice U8) :
    mid.p384.Scalar.from_bytes_checked bytes ⦃ r =>
      if 0 < beNat bytes.val ∧ beNat bytes.val < n384 then
        ∃ sc, r = .Ok sc ∧ wordsNat sc.val = beNat bytes.val
      else r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  unfold mid.p384.Scalar.from_bytes_checked
  step with be_any_size_6_spec bytes as ⟨o, ho⟩
  by_cases hfit : beNat bytes.val < 2 ^ 384
  · simp only [hfit, ↓reduceIte] at ho
    obtain ⟨w, rfl, hw⟩ := ho
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (into_range_check_spec w)
    intro r hr
    rw [hw] at hr
    split_ifs at hr ⊢
    · exact ⟨w, hr, hw⟩
    · exact hr
  · simp only [hfit, ↓reduceIte] at ho
    subst ho
    have hn : n384 < 2 ^ 384 := by unfold n384; decide
    have hout : ¬ (0 < beNat bytes.val ∧ beNat bytes.val < n384) := fun h => hfit (by omega)
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error.Error.Insts.CoreConvertFromKeyFormatError.from, hout]

theorem from_bytes_spec (bytes : Slice U8) :
    mid.p384.PrivateKey.from_bytes bytes ⦃ r =>
      if 0 < beNat bytes.val ∧ beNat bytes.val < n384 then
        ∃ k, r = .Ok k ∧ wordsNat k.scalar.val = beNat bytes.val
      else r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  unfold mid.p384.PrivateKey.from_bytes
  step with from_bytes_checked_spec bytes as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨sc, rfl, hsc⟩ := hr
    simp [core.result.Result.map,
      mid.p384.PrivateKey.from_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleScalarPrivateKey.call_once,
      low.ct.into_secret, hsc]
  · subst hr
    simp [core.result.Result.map]

theorem public_point_spec (h : Runs) (k : mid.p384.PrivateKey) (x y : Nat) (hk : wordsNat k.scalar.val < n384)
    (hq : p384Pow p384G (wordsNat k.scalar.val) = some (x, y)) (hc : p384OnCurve (some (x, y))) :
    mid.p384.PrivateKey.public_point k ⦃ pt =>
      (pairNat6 pt.xy.val).1 < p384 ∧ (pairNat6 pt.xy.val).2 < p384 ∧
        (p384RInv * (pairNat6 pt.xy.val).1 % p384, p384RInv * (pairNat6 pt.xy.val).2 % p384) = (x, y) ⦄ := by
  unfold mid.p384.PrivateKey.public_point low.ct.into_public
  step with base_multiply_spec h tabulated k.scalar hk as ⟨j, hj⟩
  step with as_affine_spec h j _ hj as ⟨q, hqx, hqy, hq'⟩
  rw [hq] at hq'
  simp only [Option.getD_some] at hq'
  step with on_curve_spec h q hqx hqy as ⟨b, hb⟩
  rw [hq'] at hb
  have hbt : b = true := hb.mpr hc
  subst hbt
  step
  exact ⟨hqx, hqy, Prod.mk.inj hq'⟩


theorem as_bytes_uncompressed_spec (h : Runs) (pt : mid.p384.AffineMontPoint) (hx : (pairNat6 pt.xy.val).1 < p384)
    (hy : (pairNat6 pt.xy.val).2 < p384) :
    mid.p384.AffineMontPoint.as_bytes_uncompressed pt ⦃ b =>
      b.val.head? = some 4#u8 ∧
        p384Coords b.val = (p384RInv * (pairNat6 pt.xy.val).1 % p384, p384RInv * (pairNat6 pt.xy.val).2 % p384) ⦄ := by
  have hl : (pt.xy.val).length = 12 := pt.xy.property
  unfold mid.p384.AffineMontPoint.as_bytes_uncompressed
  simp only [mid.p384.FieldElement.BYTES]
  have h97 : (Array.repeat 97#usize 0#u8).val.length = 97 := by simp [Array.repeat]
  step*
  · have hsl : s.length = 97 := by simp [Slice.length, s_post, Array.repeat]
    rw [indicator_post1, hsl]; simp
  · simp [x_post, s1_post]
  · have hsl : s.length = 97 := by simp [Slice.length, s_post, Array.repeat]
    simp [x_post1, indicator_post1, hsl, s2_post]
  · have hsl : s.length = 97 := by simp [Slice.length, s_post, Array.repeat]
    have hxyl : xy.length = 96 := by rw [indicator_post1, hsl]
    have ha48 : (a.val).length = 48 := a.property
    have ha148 : (a1.val).length = 48 := a1.property
    obtain ⟨hxy, hxyl'⟩ := x_post4 x1 y1 (by simp [x1_post, s1_post])
      (by simp [y1_post, s2_post, hxyl])
    obtain ⟨hall, hall'⟩ := indicator_post4 indicator1 (split_at_mut_back1 (x1, y1))
      (by simp [indicator1_post, indicator_post]) (by rw [hxyl', hxyl, hsl])
    have hind : indicator1.val = [4#u8] := by
      rw [indicator1_post, Slice.set_val_eq, indicator_post2, s_post]
      simp [Array.repeat]
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [← Slice.length, hall', hsl]; rfl), hall, hind,
      hxy, x1_post, y1_post, s1_post, s2_post, Array.val_to_slice, Array.val_to_slice]
    refine ⟨rfl, ?_⟩
    simp only [p384Coords]
    have h1 : ([4#u8] ++ (a.val ++ a1.val)).slice 1 49 = a.val := by
      simp [List.slice, List.take_left' ha48]
    have h2 : ([4#u8] ++ (a.val ++ a1.val)).slice 49 97 = a1.val := by
      simp [List.slice, List.drop_left' ha48, List.take_of_length_le, ha148]
    rw [h1, h2, a_post, a1_post]
    simp only [feNat] at fe_post fe1_post fe2_post fe3_post
    rw [fe1_post, fe3_post, fe_post, fe2_post]

-- BEGIN vg
/-- `PrivateKey::vg_public_key`: pyca/verified-garbage's public key of a
scalar below n, which rind checks is on the curve. -/
-- BEGIN x86_64
theorem vg_public_key_spec (h : Runs) (vg : low.x86_64.p384_vg.MulBase) (k : mid.p384.PrivateKey)
-- END x86_64
/- BEGIN aarch64
theorem vg_public_key_spec (h : Runs) (run : vg_p384_public_key_exec) (vg : low.x86_64.p384_vg.MulBase)
    (k : mid.p384.PrivateKey)
END aarch64 -/
    (hk : wordsNat k.scalar.val < n384) (x y : Nat)
    (hq : p384Pow p384G (wordsNat k.scalar.val) = some (x, y)) (hc : p384OnCurve (some (x, y))) :
    mid.p384.PrivateKey.vg_public_key k vg ⦃ b =>
      b.val.head? = some 4#u8 ∧ p384Coords b.val = (x, y) ⦄ := by
  have hk0 : 0 < wordsNat k.scalar.val := by
    rcases Nat.eq_zero_or_pos (wordsNat k.scalar.val) with h0 | h0
    · rw [h0] at hq; simp [p384Pow, nist.pow] at hq
    · exact h0
  obtain ⟨x', y', hpk, hpow⟩ := vgNist.publicKey_eq vgP384.curve_matches _ hk0 hk
  change p384Pow p384G _ = _ at hpow
  rw [hq, Option.some.injEq, Prod.mk.injEq] at hpow
  obtain ⟨rfl, rfl⟩ := hpow
  unfold mid.p384.PrivateKey.vg_public_key mid.p384.Scalar.as_bytes low.ct.into_public
  step with u64x6_to_be_spec k.scalar as ⟨a, ha⟩
-- BEGIN x86_64
  step with vg_p384_public_key_spec vg a as ⟨o, ho⟩
-- END x86_64
  -- aarch64: step with vg_p384_public_key_spec run vg a as ⟨o, ho⟩
  simp only [vgBytes, vgNist.ofBytes_bv, ha, hpk] at ho
  obtain ⟨out, rfl, hout⟩ := ho
  obtain ⟨h4, hx, hy⟩ := vgNist.encode_affine vgP384.curve_matches x' y' out.val hout
  have hxy : p384Coords out.val = (x'.val, y'.val) := Prod.ext hx hy
  step as ⟨s, hs⟩
  step with from_x962_spec h s as ⟨r, hr⟩
  have hsl : s.length = 97 := by simp [hs]
  have hsv : s.val = out.val := by simp [hs]
  simp only [hsv, h4, ↓reduceIte, hsl, hxy, hc] at hr
  obtain ⟨pt, rfl, -⟩ := hr
  simp only [WP.spec_ok]
  exact ⟨h4, hxy⟩

-- END vg
theorem public_key_uncompressed_spec (h : Runs) (hvg : RunsP384) (k : mid.p384.PrivateKey) (x y : Nat)
    (hk : wordsNat k.scalar.val < n384)
    (hq : p384Pow p384G (wordsNat k.scalar.val) = some (x, y)) (hc : p384OnCurve (some (x, y))) :
    mid.p384.PrivateKey.public_key_uncompressed k ⦃ b =>
      b.val.head? = some 4#u8 ∧ p384Coords b.val = (x, y) ⦄ := by
  unfold mid.p384.PrivateKey.public_key_uncompressed
  step
-- BEGIN vg
  -- aarch64: obtain ⟨hvg, hv⟩ := hvg
  obtain ⟨⟨t, ht⟩, -⟩ := hvg
  simp only [ht, bind_ok]
  rcases t with _ | vg
  swap
-- BEGIN x86_64
  · exact vg_public_key_spec h vg k hk x y hq hc
-- END x86_64
  -- aarch64: · exact hv.public_key h vg k hk x y hq hc
  simp only
-- END vg
  -- armv7: simp only [low.generic.p384_vg.MulBase.check, bind_ok]
  step with public_point_spec h k x y hk hq hc as ⟨pt, hx, hy, hpx, hpy⟩
  step with as_bytes_uncompressed_spec h pt hx hy as ⟨b, hb4, hbc⟩
  exact ⟨hb4, hbc.trans (Prod.ext hpx hpy)⟩

/-- Whether a draw's scalar is in [1, n). -/
def ValidDraw (a : Std.Array U8 48#usize) : Prop := 0 < beNat a.val ∧ beNat a.val < n384

/-- A key's scalar is the draw's. -/
def OfDraw (a : Std.Array U8 48#usize) (k : mid.p384.PrivateKey) : Prop := wordsNat k.scalar.val = beNat a.val

/-- `PrivateKey::generate`'s loop is `drawKey`. -/
theorem generate_loop_eq {T : Type} (inst : mid.rng.RandomSource T) (rng : T) :
    mid.p384.PrivateKey.generate_loop inst { start := 0#i32, «end» := 64#i32 } rng =
      drawKey inst 48#usize (fun a => mid.p384.PrivateKey.from_bytes a.to_slice) 64 rng := by
  unfold mid.p384.PrivateKey.generate_loop
  refine loop_eq_drawKey inst 48#usize _ _ ?_ 64 _ (by simp) rng
  intro iter rng
  simp only [mid.p384.PrivateKey.generate_loop.body, Array.to_slice_mut, lift, low.ct.secret_slice, bind_ok]
  congr 1
  funext ⟨o, iter'⟩
  rcases o with _ | _
  · rfl
  refine congrArg (Std.bind _) (funext fun ⟨r, rng', s⟩ => ?_)
  rcases r with _ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, bind_ok, from_slice_twice]
    refine congrArg (Std.bind _) (funext fun k => ?_)
    rcases k <;> rfl
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem read_draw_spec (a : Std.Array U8 48#usize) :
    mid.p384.PrivateKey.from_bytes a.to_slice ⦃ r =>
      (ValidDraw a ∧ ∃ k, r = .Ok k ∧ OfDraw a k) ∨ (¬ ValidDraw a ∧ ∃ e, r = .Err e) ⦄ := by
  apply WP.spec_mono (from_bytes_spec a.to_slice)
  intro r hr
  split_ifs at hr with hv
  · exact .inl ⟨by simpa [ValidDraw] using hv, by simpa [OfDraw] using hr⟩
  · exact .inr ⟨by simpa [ValidDraw] using hv, _, hr⟩

/-- `PrivateKey::new_random`, which key agreement draws its keys with. -/
theorem new_random_spec (h : Runs) {r : core.result.Result Unit getrandom.error.Error} {out : Slice U8}
    (hf : getrandom.fill (Array.repeat 48#usize 0#u8).to_slice = ok (r, out)) :
    mid.p384.PrivateKey.new_random ⦃ key =>
      SystemKey ValidDraw OfDraw r ((Array.repeat 48#usize 0#u8).from_slice out) key ⦄ := by
  unfold mid.p384.PrivateKey.new_random mid.p384.PrivateKey.generate
  step with new_secret_spec h
  rw [generate_loop_eq]
  step with drawKey_system (read_draw_spec) hf 63 as ⟨res, hres⟩
  exact hres

end P384

end rind.x86_64
