module
public import Rind.X86_64.P521Msm
public import Rind.X86_64.NistBytes
public import Rind.X86_64.Dispatch
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# P-521 ECDH, proven from rind's agreement to s2n-bignum's contracts

`p521_agree` states what the agreement API returns for `ECDH_P521`, in terms
of `p521Pow`, HOL Light's `group_pow p521_group`. rind keeps P-521's points
in reduced coordinates, rather than Montgomery forms, and runs s2n-bignum's
`p521_jscalarmul` on Jacobian coordinates, which `Swu.as_affine_spec`
converts back. `admin/prove` writes the aarch64 proof from this file by
renaming the target.
-/

set_option exponentiation.threshold 576

namespace rind.x86_64

/-! ## What the theorems state -/

/-- The coordinates an encoded P-521 point names, read big-endian after its
tag byte. -/
def p521Coords (bytes : List U8) : Nat × Nat :=
  (beNat (bytes.slice 1 67), beNat (bytes.slice 67 133))

/-- P-521 ECDH's outcome, for scalar `k` and the peer's encoded key: refused
unless it is an X9.62 uncompressed point on the curve, with coordinates below
`p521`, and otherwise the x-coordinate of `k` times that point, or a fault
unless that is a finite point on the curve. -/
def p521Agreement (k : Nat) (peer : List U8) (r : core.result.Result high.agreement.Secret error.Error) :
    Prop :=
  match peer.head? with
  | none => r = .Err (.KeyRejected .WrongLength)
  | some b0 =>
    if b0 = 4#u8 then
      if peer.length = 133 then
        if p521OnCurve (some (p521Coords peer)) then
          match p521Pow (some (p521Coords peer)) k with
          | some (x, y) =>
            if p521OnCurve (some (x, y)) then ∃ s, r = .Ok (.P521 s) ∧ beNat s.val = x
            else r = .Err .Fault
          | none => r = .Err .Fault
        else r = .Err (.KeyRejected .NotOnCurve)
      else r = .Err (.KeyRejected .WrongLength)
    else r = .Err (.KeyRejected .Compressed)

namespace P521

/-! ## Encoding, `mid::util` -/

/-- The bytes `u64::to_be_bytes` writes. -/
def beBytes (w : U64) : List U8 := w.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)

theorem length_beBytes (w : U64) : (beBytes w).length = 8 := by
  simp [beBytes]

theorem beNat_beBytes (w : U64) : beNat (beBytes w) = w.val := beNat_toBEBytes w

theorem u64x9_to_be_loop_spec (v : Std.Array U64 9#usize) (iter : core.ops.range.Range Std.Usize)
    (r : Std.Array U8 72#usize)
    (hs : iter.start.val ≤ 9) (he : iter.end.val = 9)
    (hr : r.val = List.replicate (8 * (9 - iter.start.val)) 0#u8 ++
      ((v.val.take iter.start.val).reverse.flatMap beBytes)) :
    mid.util.u64x9_to_big_endian_loop iter v r ⦃ r' =>
      r'.val = v.val.reverse.flatMap beBytes ⦄ := by
  unfold mid.util.u64x9_to_big_endian_loop
  apply loop.spec_decr_nat (fun x => 9 - x.1.start.val)
    (fun x => x.1.start.val ≤ 9 ∧ x.1.end.val = 9 ∧
      x.2.val = List.replicate (8 * (9 - x.1.start.val)) 0#u8 ++
        ((v.val.take x.1.start.val).reverse.flatMap beBytes))
  · rintro ⟨it, r⟩ ⟨hs, he, hr⟩
    simp only at hs he hr ⊢
    unfold mid.util.u64x9_to_big_endian_loop.body
    step as ⟨o, iter1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      have hv : (v.val).length = 9 := v.property
      step*
      · rw [s_post1, s1_post]
        simp [i4_post, i3_post, i2_post, i1_post, i_post]
        omega
      · refine ⟨by omega, by simp [he1, he], ?_, by omega⟩
        have hs1 : s1.val = beBytes (v.val[it.start.val]) := by
          rw [s1_post, Array.val_to_slice, a_post, i5_post, beBytes]
        rw [s_post2, s2_post, hs1, hr, show 8 * (9 - it.start.val) = 8 * (8 - it.start.val) + 8 by omega,
          ← List.replicate_append_replicate, show i2.val = (List.replicate (8 * (8 - it.start.val)) 0#u8).length by
            simp [i2_post, i1_post, i_post]; omega,
          setSlice!_append _ _ _ _ (by simp [length_beBytes]), hst,
          show 8 * (9 - (it.start.val + 1)) = 8 * (8 - it.start.val) by omega]
        simp only [List.append_assoc, List.append_cancel_left_eq]
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
          List.reverse_append, List.flatMap_append]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have h9 : it.start.val = 9 := by omega
      have hv : (v.val).length = 9 := v.property
      rw [hr, h9, List.take_of_length_le (by omega)]
      simp
  · exact ⟨hs, he, hr⟩

@[step]
theorem u64x9_to_be_spec (v : Std.Array U64 9#usize) :
    mid.util.u64x9_to_big_endian v ⦃ b => beNat b.val = wordsNat v.val ⦄ := by
  unfold mid.util.u64x9_to_big_endian
  apply WP.spec_mono (u64x9_to_be_loop_spec v _ _ (by simp) (by simp) (by simp))
  intro b hb
  rw [hb]
  have hv : (v.val).length = 9 := v.property
  generalize v.val = l at hv ⊢
  match l, hv with
  | [a, b, c, d, e, f, g, i, j], _ =>
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, beNat_append, length_beBytes,
      beNat_beBytes, wordsNat, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil,
      List.length_append]
    ring

/-! ## Field elements and points, `mid::p521` -/

theorem fe_lt_p521 (fe : mid.p521.FieldElement) (n : Nat) (h : feNat fe = n % p521) : feNat fe < p521 := by
  rw [h]; exact Nat.mod_lt _ p521_pos

@[step]
theorem fe_add_spec (a b : mid.p521.FieldElement) (ha : feNat a < p521) (hb : feNat b < p521) :
    mid.p521.FieldElement.add a b ⦃ r => feNat r = (feNat a + feNat b) % p521 ⦄ := by
  unfold mid.p521.FieldElement.add mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step with bignum_add_p521_spec _ a b as ⟨r, hr⟩
  exact hr ha hb

theorem CURVE_A_val : wordsNat mid.p521.CURVE_A.val = p521 - 3 := by
  simp only [mid.p521.CURVE_A, Array.make, p521]; decide

theorem CURVE_B_val : wordsNat mid.p521.CURVE_B.val = b521 := by
  simp only [mid.p521.CURVE_B, Array.make, b521]; decide

/-- The curve's equation, as `on_curve` evaluates it: `x² + a` times `x`,
plus `b`. -/
theorem curve_eq (x y : Nat) :
    (y ^ 2 % p521 = ((x ^ 2 % p521 + (p521 - 3)) % p521 * x % p521 + b521) % p521) ↔
      y ^ 2 % p521 = (x ^ 3 + (p521 - 3) * x + b521) % p521 := by
  have h : ((x ^ 2 % p521 + (p521 - 3)) % p521 * x % p521 + b521) % p521 =
      (x ^ 3 + (p521 - 3) * x + b521) % p521 := by
    rw [← ZMod.natCast_eq_natCast_iff']
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_mod,
      Nat.cast_sub (show 3 ≤ p521 by simp only [p521]; decide), ZMod.natCast_self]
    ring
  rw [h]

@[step]
theorem on_curve_spec (_h : Runs) (pt : mid.p521.AffinePoint) (hx : wordsNat (pt.xy.val.take 9) < p521)
    (hy : wordsNat ((pt.xy.val.drop 9).take 9) < p521) :
    mid.p521.AffinePoint.on_curve pt ⦃ b =>
      (b ↔ p521OnCurve (some (wordsNat (pt.xy.val.take 9), wordsNat ((pt.xy.val.drop 9).take 9)))) ⦄ := by
  unfold mid.p521.AffinePoint.on_curve
  step as ⟨x, hxv⟩
  have hx' : feNat x < p521 := by rw [hxv]; exact hx
  step as ⟨r0, hr0⟩
  have hA : feNat mid.p521.CURVE_A < p521 := by
    show wordsNat mid.p521.CURVE_A.val < p521
    rw [CURVE_A_val]; simp only [p521]; decide
  have hr0' := fe_lt_p521 _ _ hr0
  step as ⟨r1, hr1⟩
  have hr1' := fe_lt_p521 _ _ hr1
  step as ⟨r2, hr2⟩
  have hr2' := fe_lt_p521 _ _ hr2
  have hB : feNat mid.p521.CURVE_B < p521 := by
    show wordsNat mid.p521.CURVE_B.val < p521
    rw [CURVE_B_val]; simp only [b521, p521]; decide
  step as ⟨r3, hr3⟩
  step as ⟨y, hyv⟩
  have hy' : feNat y < p521 := by rw [hyv]; exact hy
  step as ⟨l, hl'⟩
  step*
  rw [b_post, s_post, s1_post, Array.val_to_slice, Array.val_to_slice, decide_eq_true_iff]
  simp only [feNat] at hl' hr3 hr2 hr1 hr0 hxv hyv
  rw [hl', hr3, hr2, hr1, hr0, CURVE_A_val, CURVE_B_val, hxv, hyv]
  simp only [p521OnCurve, nist.OnCurve, hx, hy, true_and]
  exact curve_eq _ _

/-- The limbs of `CURVE_PRIME`, most significant last. -/
theorem CURVE_PRIME_val : mid.p521.CURVE_PRIME.val =
    [18446744073709551615#u64, 18446744073709551615#u64, 18446744073709551615#u64,
      18446744073709551615#u64, 18446744073709551615#u64, 18446744073709551615#u64,
      18446744073709551615#u64, 18446744073709551615#u64, 511#u64] := by
  simp [mid.p521.CURVE_PRIME, Array.make]

theorem wordsNat_CURVE_PRIME : wordsNat mid.p521.CURVE_PRIME.val = p521 := by
  simp only [CURVE_PRIME_val, wordsNat, p521]; decide

/-- Comparing limbs from the top, the first that differ decide which number
is smaller. -/
theorem lt_p521_of_top (v : List U64) (hv : v.length = 9) (s : Nat) (hs : s < 9)
    (heq : ∀ k < s, v[8 - k]! = mid.p521.CURVE_PRIME.val[8 - k]!)
    (hne : v[8 - s]! ≠ mid.p521.CURVE_PRIME.val[8 - s]!) :
    wordsNat v < p521 ↔ v[8 - s]!.val < (mid.p521.CURVE_PRIME.val[8 - s]!).val := by
  match v, hv with
  | [a, b, c, d, e, f, g, i, j], _ =>
    have ha := a.hBounds
    have hb := b.hBounds
    have hc := c.hBounds
    have hd := d.hBounds
    have he := e.hBounds
    have hf := f.hBounds
    have hg := g.hBounds
    have hi := i.hBounds
    have hj := j.hBounds
    simp only [UScalarTy.numBits] at ha hb hc hd he hf hg hi hj
    simp only [CURVE_PRIME_val, UScalar.eq_equiv] at heq hne ⊢
    simp only [wordsNat, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, p521]
    have e := fun k (hk : k < s) => heq k hk
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hne ⊢; omega
    · have e8 := e 0 (by omega)
      simp at hne e8 ⊢; omega
    · have e8 := e 0 (by omega); have e7 := e 1 (by omega)
      simp at hne e8 e7 ⊢; omega
    · have e8 := e 0 (by omega); have e7 := e 1 (by omega); have e6 := e 2 (by omega)
      simp at hne e8 e7 e6 ⊢; omega
    · have e8 := e 0 (by omega); have e7 := e 1 (by omega); have e6 := e 2 (by omega)
      have e5 := e 3 (by omega)
      simp at hne e8 e7 e6 e5 ⊢; omega
    · have e8 := e 0 (by omega); have e7 := e 1 (by omega); have e6 := e 2 (by omega)
      have e5 := e 3 (by omega); have e4 := e 4 (by omega)
      simp at hne e8 e7 e6 e5 e4 ⊢; omega
    · have e8 := e 0 (by omega); have e7 := e 1 (by omega); have e6 := e 2 (by omega)
      have e5 := e 3 (by omega); have e4 := e 4 (by omega); have e3 := e 5 (by omega)
      simp at hne e8 e7 e6 e5 e4 e3 ⊢; omega
    · have e8 := e 0 (by omega); have e7 := e 1 (by omega); have e6 := e 2 (by omega)
      have e5 := e 3 (by omega); have e4 := e 4 (by omega); have e3 := e 5 (by omega)
      have e2 := e 6 (by omega)
      simp at hne e8 e7 e6 e5 e4 e3 e2 ⊢; omega
    · have e8 := e 0 (by omega); have e7 := e 1 (by omega); have e6 := e 2 (by omega)
      have e5 := e 3 (by omega); have e4 := e 4 (by omega); have e3 := e 5 (by omega)
      have e2 := e 6 (by omega); have e1 := e 7 (by omega)
      simp at hne e8 e7 e6 e5 e4 e3 e2 e1 ⊢; omega

theorem getElem_eq_getElem! {α : Type _} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l[i] = l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem below_p_loop_spec (v : Std.Array U64 9#usize) (iter : core.ops.range.Range Std.Usize)
    (hs : iter.start.val ≤ 9) (he : iter.end.val = 9)
    (heq : ∀ k < iter.start.val, v.val[8 - k]! = mid.p521.CURVE_PRIME.val[8 - k]!) :
    mid.p521.public_below_p_loop
      iter v ⦃ b => (b ↔ wordsNat v.val < p521) ⦄ := by
  have hv : (v.val).length = 9 := v.property
  unfold mid.p521.public_below_p_loop
  apply loop.spec_decr_nat (fun x => 9 - x.start.val)
    (fun x => x.start.val ≤ 9 ∧ x.end.val = 9 ∧
      ∀ k < x.start.val, v.val[8 - k]! = mid.p521.CURVE_PRIME.val[8 - k]!)
  · rintro it ⟨hs, he, heq⟩
    unfold mid.p521.public_below_p_loop.body
    step as ⟨o, iter1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step*
      · rename_i hne
        have hj : j.val < 9 := by omega
        have hne' : v.val[8 - it.start.val]! ≠ mid.p521.CURVE_PRIME.val[8 - it.start.val]! := by
          rw [← j_post, ← getElem_eq_getElem! _ _ (by omega),
            ← getElem_eq_getElem! _ _ (by simp [CURVE_PRIME_val]; omega), ← i1_post, ← i2_post]
          simpa using hne
        rw [lt_p521_of_top v.val hv _ (by omega) heq hne', decide_eq_true_iff, UScalar.lt_equiv,
          i1_post, i2_post, ← j_post, getElem_eq_getElem! _ _ (by omega),
          getElem_eq_getElem! _ _ (by simp [CURVE_PRIME_val]; omega)]
      · rename_i heq1
        refine ⟨by omega, by simp [he1, he], ?_, by omega⟩
        intro k hk
        by_cases hks : k = it.start.val
        · subst hks
          rw [← j_post, ← getElem_eq_getElem! _ _ (by omega),
            ← getElem_eq_getElem! _ _ (by simp [CURVE_PRIME_val]; omega), ← i1_post, ← i2_post]
          exact UScalar.eq_of_val_eq (by simpa using heq1)
        · exact heq k (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_lt]
      have hall : v.val = mid.p521.CURVE_PRIME.val := by
        apply List.ext_getElem! (by simp [hv, CURVE_PRIME_val])
        intro n
        by_cases hn : n < 9
        · have := heq (8 - n) (by omega)
          rwa [show 8 - (8 - n) = n by omega] at this
        · simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega : v.val.length ≤ n),
            List.getElem?_eq_none (by simp [CURVE_PRIME_val]; omega :
              mid.p521.CURVE_PRIME.val.length ≤ n)]
      rw [hall, wordsNat_CURVE_PRIME]
  · exact ⟨hs, he, heq⟩

@[step]
theorem below_p_spec (v : Std.Array U64 9#usize) :
    mid.p521.public_below_p v ⦃ b => (b ↔ wordsNat v.val < p521) ⦄ :=
  below_p_loop_spec v _ (by simp) (by simp) (by simp)

theorem from_xy_spec (x y : mid.p521.FieldElement) :
    mid.p521.AffinePoint.from_xy x y ⦃ pt => pt.xy.val = x.val ++ y.val ⦄ := by
  unfold mid.p521.AffinePoint.from_xy mid.p521.AffinePoint.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]
  step*
  · simp [mid.p521.AffinePoint.X]
  · simp [mid.p521.AffinePoint.X]
  · simp [s_post1, mid.p521.AffinePoint.X]
  · simp [mid.p521.AffinePoint.Y]
  · simp [mid.p521.AffinePoint.Y]
  · simp [s3_post1, mid.p521.AffinePoint.Y]
  · have hx : (x.val).length = 9 := x.property
    have hy : (y.val).length = 9 := y.property
    rw [s3_post2, s5_post, s2_post, s_post2]
    have h8 : (Array.repeat 18#usize core.default.DefaultU64.default).val =
        [] ++ List.replicate 9 core.default.DefaultU64.default ++
          List.replicate 9 core.default.DefaultU64.default := by
      simp [Array.repeat]
    simp only [mid.p521.AffinePoint.X, mid.p521.AffinePoint.Y, Array.val_to_slice, h8]
    rw [show (0#usize).val = ([] : List U64).length by simp,
      setSlice!_append _ _ _ _ (by simp [hx]), List.nil_append,
      show (9#usize).val = x.val.length by simp [hx],
      ← List.append_nil (x.val ++ List.replicate 9 _), setSlice!_append _ _ _ _ (by simp [hy])]
    simp

theorem from_x962_spec (_h : Runs) (bytes : Slice U8) :
    mid.p521.AffinePoint.from_x962_uncompressed bytes ⦃ r =>
      match bytes.val.head? with
      | none => r = .Err (.KeyRejected .WrongLength)
      | some b0 =>
        if b0 = 4#u8 then
          if bytes.length = 133 then
            if p521OnCurve (some (p521Coords bytes.val)) then
              ∃ pt, r = .Ok pt ∧ p521Affine (some (p521Coords bytes.val)) pt.xy.val
            else r = .Err (.KeyRejected .NotOnCurve)
          else r = .Err (.KeyRejected .WrongLength)
        else r = .Err (.KeyRejected .Compressed) ⦄ := by
  unfold mid.p521.AffinePoint.from_x962_uncompressed
  simp only [core.slice.Slice.first, core.convert.IntoFrom.into,
    error.Error.Insts.CoreConvertFromKeyFormatError.from]
  rcases hb : bytes.val.head? with _ | b0
  · simp
  · simp only [bind_ok]
    split
    · have h4 : (4#8#uscalar : U8) = 4#u8 := UScalar.eq_of_val_eq rfl
      simp only [h4, ↓reduceIte]
      simp only [mid.p521.PublicKey.BYTES, mid.p521.FieldElement.BYTES]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      by_cases hl : bytes.length = 133
      · have hlen : (bytes.len != i2) = false := by
          simp only [bne_eq_false_iff_eq]
          apply UScalar.eq_of_val_eq
          simp [Slice.len, hi2, hi1]; simpa [Slice.length] using hl
        simp only [hlen, Bool.false_eq_true, ↓reduceIte, hl]
        step as ⟨_, xy, _, _, _, hxy⟩
        step as ⟨x, y, hxl, _, hx, hy⟩
        have hyl : y.length = 66 := by
          simp only [Slice.length, hy, hxy, List.length_drop]; simp [Slice.length] at hl; omega
        step with be_short_spec x (by omega) as ⟨o1, x1, eo1, hx1⟩
        rw [eo1]
        simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
        step with be_short_spec y (by omega) as ⟨o2, y1, eo2, hy1⟩
        rw [eo2]
        simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
        have hc : p521Coords bytes.val = (wordsNat x1.val, wordsNat y1.val) := by
          rw [hx1, hy1, hx, hy, hxy, p521Coords]
          simp only [List.slice, List.drop_drop]
          simp [Slice.length] at hl
          congr 2
          rw [List.take_of_length_le (by simp; omega)]
        rw [hc]
        step as ⟨bx, hbx⟩
        by_cases hxp : wordsNat x1.val < p521
        · simp only [hxp, iff_true] at hbx
          simp only [hbx, ↓reduceIte]
          step as ⟨by', hby⟩
          by_cases hyp : wordsNat y1.val < p521
          · simp only [hyp, iff_true] at hby
            simp only [hby, ↓reduceIte]
            step with from_xy_spec x1 y1 as ⟨pt, hpt⟩
            have hx9 : x1.val.length = 9 := x1.property
            have hptx : wordsNat (pt.xy.val.take 9) = wordsNat x1.val := by
              rw [hpt, List.take_left' hx9]
            have hpty : wordsNat ((pt.xy.val.drop 9).take 9) = wordsNat y1.val := by
              have hy9 : y1.val.length = 9 := y1.property
              rw [hpt, List.drop_left' hx9, List.take_of_length_le (by omega)]
            step with on_curve_spec _h pt (by rw [hptx]; exact hxp) (by rw [hpty]; exact hyp)
              as ⟨oc, hoc⟩
            rw [hptx, hpty] at hoc
            split
            · rename_i hon
              have hc : p521OnCurve (some (wordsNat x1.val, wordsNat y1.val)) := hoc.mp hon
              simp only [WP.spec_ok, hc, ↓reduceIte]
              refine ⟨pt, rfl, ?_⟩
              exact ⟨by rw [hptx]; exact hxp, by rw [hpty]; exact hyp, by rw [hptx, hpty]⟩
            · rename_i hon
              have hc : ¬ p521OnCurve (some (wordsNat x1.val, wordsNat y1.val)) :=
                fun h => hon (hoc.mpr h)
              simp [WP.spec_ok, hc]
          · simp only [hyp, iff_false] at hby
            have hon : ¬ p521OnCurve (some (wordsNat x1.val, wordsNat y1.val)) := fun h => hyp h.2.1
            simp [hby, WP.spec_ok, hon]
        · simp only [hxp, iff_false] at hbx
          have hon : ¬ p521OnCurve (some (wordsNat x1.val, wordsNat y1.val)) := fun h => hxp h.1
          simp [hbx, WP.spec_ok, hon]
      · have hlen : (bytes.len != i2) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro h; apply hl
          have := congrArg UScalar.val h
          simp [Slice.len, hi2, hi1] at this; simpa [Slice.length] using this
        simp [hlen, hl, WP.spec_ok]
    · rename_i hne
      have h4 : b0 ≠ 4#u8 := fun h => hne (by rw [h]; exact UScalar.eq_of_val_eq rfl)
      simp [WP.spec_ok, h4]

/-! ## Scalar multiplication and the shared secret -/

@[step]
theorem multiply_spec (_h : Runs) (k : mid.p521.Scalar) (pt : mid.p521.AffinePoint) (P : nist.Point)
    (hP : p521OnCurve P) (hrep : p521Affine P pt.xy.val) :
    mid.p521.JacobianPoint.multiply k pt ⦃ j =>
      p521Represents (p521Pow P (wordsNat k.val)) j.xyz.val ⦄ := by
  unfold mid.p521.JacobianPoint.multiply
  step with infinity_spec as ⟨j0, _⟩
  step with from_affine_spec pt P hrep as ⟨jp, hjp⟩
  step as ⟨a, ha⟩
  exact ha P hP hjp

/-- Big-endian bytes with a value below `256 ^ (l.length - n)` start with
`n` zero bytes, so dropping them keeps the value. -/
theorem beNat_drop_of_lt (l : List U8) (n : Nat) (hn : n ≤ l.length)
    (h : beNat l < 256 ^ (l.length - n)) : beNat (l.drop n) = beNat l := by
  have e := beNat_append (l.take n) (l.drop n)
  rw [List.take_append_drop, List.length_drop] at e
  have h0 : beNat (l.take n) = 0 := by
    by_contra hne
    have := Nat.le_mul_of_pos_left (256 ^ (l.length - n)) (Nat.pos_of_ne_zero hne)
    omega
  rw [e, h0]; simp

@[step]
theorem as_bytes_spec (fe : mid.p521.FieldElement) (hfe : feNat fe < p521) :
    mid.p521.FieldElement.as_bytes fe ⦃ b => beNat b.val = feNat fe ⦄ := by
  unfold mid.p521.FieldElement.as_bytes
  simp only [mid.p521.FieldElement.BYTES, Array.index_SliceIndexRangeFromUsizeSlice]
  step as ⟨a, ha⟩
  have hal : a.val.length = 72 := a.property
  step as ⟨i, hi⟩
  step as ⟨s, hs, hsl⟩
  step with core.array.TryFromArrayCopySlice.try_from.step 66#usize core.marker.CopyU8 s as ⟨r, hr⟩
  rcases r with b | e
  · obtain ⟨hb, -⟩ := hr
    simp only [core.result.Result.unwrap, WP.spec_ok]
    have hlt : beNat a.val < 256 ^ (a.val.length - i.val) := by
      rw [ha, hal, hi]
      exact lt_of_lt_of_le hfe (by simp only [p521]; decide)
    rw [hb, hs, Array.val_to_slice, beNat_drop_of_lt _ _ (by simp [hi, hal]) hlt, ha]
  · exact absurd (by simp [hsl, hi, hal]) hr

theorem not_onCurve_zero : ¬ p521OnCurve (some (0, 0)) := by
  simp [p521OnCurve, nist.OnCurve, p521, b521]

@[step]
theorem diffie_hellman_spec (h : Runs) (k : mid.p521.PrivateKey) (peer : mid.p521.PublicKey)
    (P : nist.Point) (hP : p521OnCurve P) (hrep : p521Affine P peer.point.xy.val) :
    mid.p521.PrivateKey.diffie_hellman k peer ⦃ r =>
      match p521Pow P (wordsNat k.scalar.val) with
      | some (x, y) =>
        if p521OnCurve (some (x, y)) then ∃ s, r = .Ok s ∧ beNat s.val = x else r = .Err .Fault
      | none => r = .Err .Fault ⦄ := by
  unfold mid.p521.PrivateKey.diffie_hellman low.ct.into_public
  step with new_secret_spec h
  step with multiply_spec h _ _ P hP hrep as ⟨j, hj⟩
  step with Swu.as_affine_spec h j _ hj as ⟨q, hqx, hqy, hq⟩
  step with on_curve_spec h q hqx hqy as ⟨b, hb⟩
  rw [hq] at hb
  rcases hQ : p521Pow P (wordsNat k.scalar.val) with _ | ⟨x, y⟩
  · rw [hQ] at hb
    simp only [Option.getD_none, not_onCurve_zero, iff_false] at hb
    simp [hb]
  · rw [hQ] at hb hq
    simp only [Option.getD_some] at hb hq
    by_cases hc : p521OnCurve (some (x, y))
    · have hbt : b = true := hb.mpr hc
      simp only [hbt, hc, ↓reduceIte]
      step as ⟨fx, hfx⟩
      have hfx' : feNat fx < p521 := by rw [hfx]; exact hqx
      step as ⟨sb, hsb⟩
      refine ⟨sb, rfl, ?_⟩
      rw [hsb, hfx]
      exact congrArg Prod.fst hq
    · have hbf : b = false := by simpa [hc] using hb
      simp [hbf, hc]

theorem public_from_x962_spec (h : Runs) (bytes : Slice U8) :
    mid.p521.PublicKey.from_x962_uncompressed bytes ⦃ r =>
      match bytes.val.head? with
      | none => r = .Err (.KeyRejected .WrongLength)
      | some b0 =>
        if b0 = 4#u8 then
          if bytes.length = 133 then
            if p521OnCurve (some (p521Coords bytes.val)) then
              ∃ pk, r = .Ok pk ∧ p521Affine (some (p521Coords bytes.val)) pk.point.xy.val
            else r = .Err (.KeyRejected .NotOnCurve)
          else r = .Err (.KeyRejected .WrongLength)
        else r = .Err (.KeyRejected .Compressed) ⦄ := by
  unfold mid.p521.PublicKey.from_x962_uncompressed
  step with new_public_spec h
  step with from_x962_spec h bytes as ⟨r, hr⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rcases hb : bytes.val.head? with _ | b0
  · simp only [hb] at hr
    subst hr
    simp
  · simp only [hb] at hr ⊢
    by_cases h4 : b0 = 4#u8 <;> simp only [h4, ↓reduceIte] at hr ⊢
    · by_cases hl : bytes.length = 133 <;> simp only [hl, ↓reduceIte] at hr ⊢
      · by_cases hon : p521OnCurve (some (p521Coords bytes.val)) <;> simp only [hon, ↓reduceIte] at hr ⊢
        · obtain ⟨pt, rfl, hpt⟩ := hr
          simp [hpt]
        · subst hr; simp
      · subst hr; simp
    · subst hr; simp

theorem agree_spec (h : Runs) (k : mid.p521.PrivateKey) (peer : Slice U8) :
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      p521Agreement (wordsNat k.scalar.val) peer.val r ⦄ := by
  unfold high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.agree p521Agreement
  step with public_from_x962_spec h peer as ⟨r, hr⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rcases hb : peer.val.head? with _ | b0
  · simp only [hb] at hr
    subst hr
    simp
  · simp only [hb] at hr ⊢
    by_cases h4 : b0 = 4#u8 <;> simp only [h4, ↓reduceIte] at hr ⊢
    · by_cases hl : peer.length = 133 <;> simp only [hl, ↓reduceIte] at hr ⊢
      · by_cases hon : p521OnCurve (some (p521Coords peer.val)) <;> simp only [hon, ↓reduceIte] at hr ⊢
        · obtain ⟨pk, rfl, hpk⟩ := hr
          simp only
          step with diffie_hellman_spec h k pk _ hon hpk as ⟨r1, hr1⟩
          rcases hq : p521Pow (some (p521Coords peer.val)) (wordsNat k.scalar.val) with _ | ⟨x, y⟩ <;>
            simp only [hq] at hr1 ⊢
          · subst hr1; simp
          · by_cases hc : p521OnCurve (some (x, y)) <;> simp only [hc, ↓reduceIte] at hr1 ⊢
            · obtain ⟨s, rfl, hs⟩ := hr1
              simp [hs]
            · subst hr1; simp
        · subst hr; simp
      · subst hr; simp
    · subst hr; simp

end P521

open P521 in
/-- P-521 ECDH with a key whose scalar is `k`'s: `p521Agreement`. -/
theorem p521_agree (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey) (hk : key.«private» = .P521 k)
    (peer : Slice U8) :
    high.agreement.PrivateKey.agree key peer ⦃ r =>
      p521Agreement (wordsNat k.key.scalar.val) peer.val r ⦄ := by
  unfold high.agreement.PrivateKey.agree high.agreement.Keyed.agree
  rw [hk]
  step with P521.agree_spec h k.key peer as ⟨r, hr⟩
  rcases r with s | e <;> simpa using hr

/-- The shared secret's bytes are the ones `p521_agree` states. -/
theorem p521_shared_secret (s : mid.p521.SharedSecret) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref (.P521 s) ⦃ b =>
      b.val = s.val ⦄ := by
  simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, Array.val_to_slice]

end rind.x86_64
