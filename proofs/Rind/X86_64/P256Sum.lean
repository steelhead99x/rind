module
public import Rind.X86_64.P256Ecdsa
public import Rind.P256Group
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec
open rind.x86_64.Naf (nafVal nafDigit nafVal_drop naf_spec)

/-!
# P-256's public sums, `JacobianMontPoint::public_sum`

`public_sum_spec` proves that `mid::p256`'s `public_sum` returns each point
times its scalar, summed, in Mathlib's group of the curve's points, over
s2n-bignum's point routines, and `public_mul_sum_spec` that
`Point::public_mul_sum` does, whatever the batch, through `mid::sum_passes`'s
passes, which `Rind.SumPasses` models.

The sum is Straus's method over `low::generic::naf::public_naf`'s width-two
forms, which `Rind.X86_64.Naf` proves: each column doubles the sum and adds
or subtracts each point whose digit there is nonzero, so after the digits
from `i` up, the sum is each point times its form's digits from `i` up, read
as a number.

`admin/prove` writes P-384's proof, `Rind.X86_64.P384Sum`, from this file by
renaming the curve, and each aarch64 copy by renaming the target.
-/

namespace rind.x86_64

namespace P256Sum

open P256

/-- The curve's points, Mathlib's group. -/
abbrev C := p256Curve.Point

instance : Inhabited C := ⟨0⟩

/-- An affine point and its scalar's form. -/
abbrev Form := mid.p256.AffineMontPoint × Std.Array I8 257#usize

/-- The points beside their forms' digits. -/
def pairs (Xs : List C) (ts : List Form) : List (C × List I8) :=
  List.zipWith (fun X t => (X, t.2.val)) Xs ts

/-- Each point times its form's digits from `i` up, summed. -/
noncomputable def prefixes (ps : List (C × List I8)) (i : Nat) : C :=
  (ps.map fun p => nafVal (p.2.drop i) • p.1).sum

/-- Each point times its form's digit `i`, summed. -/
noncomputable def column (ps : List (C × List I8)) (i : Nat) : C :=
  (ps.map fun p => (p.2[i]!).val • p.1).sum

theorem prefixes_step (ps : List (C × List I8)) (i : Nat) (hi : ∀ p ∈ ps, i < p.2.length) :
    prefixes ps i = prefixes ps (i + 1) + prefixes ps (i + 1) + column ps i := by
  induction ps with
  | nil => simp [prefixes, column]
  | cons p ps ih =>
    have hp := hi p List.mem_cons_self
    have hps := ih (fun q hq => hi q (List.mem_cons_of_mem _ hq))
    simp only [prefixes, column, List.map_cons, List.sum_cons] at hps ⊢
    rw [hps, nafVal_drop p.2 i hp, add_zsmul, mul_zsmul, two_zsmul]
    abel

/-- Each term's point is the affine point it holds, and its form's digits are
width-two digits. -/
def FormOk (X : C) (t : Form) : Prop :=
  p256Represents2 (nist.fromM X) (pairNat t.1.xy.val) ∧ ∀ j < 257, nafDigit 2 (t.2.val[j]!).val

theorem pairs_take_succ (Xs : List C) (ts : List Form) (n : Nat) (hX : n < Xs.length) (ht : n < ts.length) :
    pairs (Xs.take (n + 1)) (ts.take (n + 1)) = pairs (Xs.take n) (ts.take n) ++ [(Xs[n], ts[n].2.val)] := by
  simp only [pairs, List.take_add_one, List.getElem?_eq_getElem hX, List.getElem?_eq_getElem ht,
    Option.toList_some]
  rw [List.zipWith_append (by simp; omega)]
  rfl

theorem pairs_mem {Xs : List C} {ts : List Form} {p : C × List I8} (hp : p ∈ pairs Xs ts) :
    p.2.length = 257 := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hp
  simp only [pairs, List.getElem_zipWith]
  exact (ts[n]'(by simp [pairs] at hn; omega)).2.property

/-- A step of a slice's iterator: the element at its index, until the end. -/
theorem slice_next_spec {T : Type} (it : core.slice.iter.Iter T) :
    core.slice.iter.IteratorSliceIter.next it ⦃ o it' => it'.slice = it.slice ∧
      if h : it.i < it.slice.val.length then o = some it.slice.val[it.i] ∧ it'.i = it.i + 1
      else o = none ∧ it'.i = it.i ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases h : it.i < it.slice.val.length
  · rw [dite_eq_left (by simpa [Slice.len, Slice.length] using h)]
    simp only [WP.spec_ok, dite_eq_left h]
    exact ⟨rfl, rfl, rfl⟩
  · rw [dite_eq_right (by simpa [Slice.len, Slice.length] using h)]
    simp only [WP.spec_ok, dite_eq_right h]
    exact ⟨rfl, rfl, rfl⟩

/-- `public_add_digit` adds the point times a width-two digit. -/
@[step]
theorem add_digit_spec (_hr : Runs) (self : mid.p256.JacobianMontPoint) (point : mid.p256.AffineMontPoint)
    (d : I8) (A X : C) (ha : jrep (nist.fromM A) self) (hp : p256Represents2 (nist.fromM X) (pairNat point.xy.val))
    (hd : nafDigit 2 d.val) :
    mid.p256.JacobianMontPoint.public_add_digit self point d ⦃ r => jrep (nist.fromM (A + d.val • X)) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_add_digit
  have hA := nist.onCurve_fromM A
  have hX := nist.onCurve_fromM X
  split
  · rename_i hpos
    have hpos' : 0 < d.val := by simpa using (IScalar.lt_equiv _ _).mp hpos
    have h1 : d.val = 1 := by rcases hd with h | ⟨-, -, h⟩ <;> omega
    step with add_affine_spec _hr self point _ _ hA hX ha hp as ⟨r, hr⟩
    rwa [h1, one_zsmul, ← nist.fromM_add]
  · rename_i hpos
    split
    · rename_i hneg
      have hneg' : d.val < 0 := by simpa using (IScalar.lt_equiv _ _).mp hneg
      have h1 : d.val = -1 := by rcases hd with h | ⟨-, h, -⟩ <;> omega
      step with negate_y_spec point _ hp as ⟨q, hq⟩
      rw [p256Neg, nist.neg_fromM] at hq
      step with add_affine_spec _hr self q _ _ hA (nist.onCurve_fromM _) ha hq as ⟨r, hr⟩
      rwa [h1, neg_one_zsmul, ← nist.fromM_add]
    · rename_i hneg
      have h0 : d.val = 0 := by
        have h1 : ¬ 0 < d.val := fun h => hpos ((IScalar.lt_equiv _ _).mpr (by simpa using h))
        have h2 : ¬ d.val < 0 := fun h => hneg ((IScalar.lt_equiv _ _).mpr (by simpa using h))
        omega
      simp only [WP.spec_ok]
      rwa [h0, zero_zsmul, add_zero]

theorem add_column_loop_spec (_hr : Runs) (i : Usize) (hi : i.val < 257) (terms : Slice Form) (Xs : List C)
    (hXl : Xs.length = terms.val.length) (hok : ∀ n < terms.val.length, FormOk Xs[n]! terms.val[n]!)
    (A : C) (n : Nat) (hn : n ≤ terms.val.length) (sum : mid.p256.JacobianMontPoint)
    (hs : jrep (nist.fromM (A + column (pairs (Xs.take n) (terms.val.take n)) i.val)) sum) :
    mid.p256.JacobianMontPoint.public_add_column_loop ⟨terms, n⟩ sum i ⦃ r =>
      jrep (nist.fromM (A + column (pairs Xs terms.val) i.val)) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_add_column_loop
  apply loop.spec_decr_nat (fun x => terms.val.length - x.1.i)
    (fun x => x.1.slice = terms ∧ x.1.i ≤ terms.val.length ∧
      jrep (nist.fromM (A + column (pairs (Xs.take x.1.i) (terms.val.take x.1.i)) i.val)) x.2)
  · rintro ⟨⟨s, k⟩, sum⟩ ⟨hs, hk, hsum⟩
    simp only at hs hk hsum ⊢
    subst hs
    unfold mid.p256.JacobianMontPoint.public_add_column_loop.body
    step with slice_next_spec as ⟨o, it1, hsl, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hi1⟩ := ho
      simp only
      have hk' : k < s.val.length := hlt
      have hok' := hok k hk'
      rw [getElem!_pos s.val k hk'] at hok'
      rcases hpk : s.val[k] with ⟨pt, dg⟩
      rw [hpk] at hok'
      obtain ⟨hpt, hdg⟩ := hok'
      have hdl : dg.val.length = 257 := dg.property
      step as ⟨d, hd⟩
      have hd' : d = dg.val[i.val]! := by rw [hd, getElem!_pos _ _ (by omega)]
      step with add_digit_spec _hr sum pt d _ Xs[k]! hsum hpt (by rw [hd']; exact hdg i.val hi) as ⟨r, hr⟩
      refine ⟨by rw [hsl], by omega, ?_, by omega⟩
      rw [hi1, pairs_take_succ Xs s.val k (by omega) hk', hpk]
      rw [getElem!_pos Xs k (by omega), hd'] at hr
      simpa [column, add_assoc] using hr
    · obtain ⟨rfl, -⟩ := ho
      simp only [WP.spec_ok]
      have hk' : k = s.val.length := by omega
      rw [hk', List.take_of_length_le (by omega), List.take_of_length_le (le_refl _)] at hsum
      exact hsum
  · exact ⟨rfl, hn, hs⟩

@[step]
theorem add_column_spec (_hr : Runs) (sum : mid.p256.JacobianMontPoint) (terms : Slice Form) (i : Usize)
    (hi : i.val < 257) (Xs : List C) (hXl : Xs.length = terms.val.length)
    (hok : ∀ n < terms.val.length, FormOk Xs[n]! terms.val[n]!) (A : C) (hs : jrep (nist.fromM A) sum) :
    mid.p256.JacobianMontPoint.public_add_column sum terms i ⦃ r =>
      jrep (nist.fromM (A + column (pairs Xs terms.val) i.val)) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_add_column
  rw [show SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter terms = ok ⟨terms, 0⟩ from rfl,
    bind_ok]
  exact add_column_loop_spec _hr i hi terms Xs hXl hok A 0 (by omega) sum (by simpa [column, pairs] using hs)

theorem straus_loop_spec (_hr : Runs) (terms : Slice Form) (Xs : List C) (hXl : Xs.length = terms.val.length)
    (hok : ∀ n < terms.val.length, FormOk Xs[n]! terms.val[n]!)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hs : iter.iter.start.val = 0)
    (he : iter.iter.end.val ≤ 257) (sum : mid.p256.JacobianMontPoint)
    (hsum : jrep (nist.fromM (prefixes (pairs Xs terms.val) iter.iter.end.val)) sum) :
    mid.p256.JacobianMontPoint.public_straus_loop iter terms sum ⦃ r =>
      jrep (nist.fromM (prefixes (pairs Xs terms.val) 0)) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_straus_loop
  apply loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start.val = 0 ∧ x.1.iter.end.val ≤ 257 ∧
      jrep (nist.fromM (prefixes (pairs Xs terms.val) x.1.iter.end.val)) x.2)
  · rintro ⟨it, sum⟩ ⟨hs, he, hsum⟩
    simp only at hs he hsum ⊢
    unfold mid.p256.JacobianMontPoint.public_straus_loop.body
    step as ⟨o, it1, hst, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he1⟩ := ho
      simp only
      set S := prefixes (pairs Xs terms.val) it.iter.end.val
      step with is_infinity_spec sum _ hsum as ⟨b, hb⟩
      apply WP.spec_bind (Pₘ := fun r1 => jrep (nist.fromM (S + S)) r1)
      · split
        · rename_i hbt
          simp only [WP.spec_ok]
          have h0 : S = 0 := nist.eq_zero_of_fromM (hb.mp hbt)
          rw [h0, add_zero, ← h0]
          exact hsum
        · step with double_spec _hr sum _ hsum as ⟨r1, hr1⟩
          rw [← nist.fromM_add]; exact hr1
      intro r1 hr1
      step with add_column_spec _hr r1 terms it1.iter.end (by omega) Xs hXl hok _ hr1 as ⟨r2, hr2⟩
      refine ⟨by rw [hst]; exact hs, by omega, ?_, by omega⟩
      have hie : it1.iter.end.val + 1 = it.iter.end.val := he1
      rw [prefixes_step _ it1.iter.end.val (fun p hp => by rw [pairs_mem hp]; omega), hie]
      exact hr2
    · obtain rfl := ho
      simp only [WP.spec_ok]
      rwa [show it.iter.end.val = 0 by omega] at hsum
  · exact ⟨hs, he, hsum⟩

theorem prefixes_top (ps : List (C × List I8)) (hl : ∀ p ∈ ps, p.2.length = 257) : prefixes ps 257 = 0 := by
  simp only [prefixes]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  rw [List.drop_of_length_le (by rw [hl p hp])]
  simp [nafVal]

@[step]
theorem straus_spec (_hr : Runs) (terms : Slice Form) (Xs : List C) (hXl : Xs.length = terms.val.length)
    (hok : ∀ n < terms.val.length, FormOk Xs[n]! terms.val[n]!) :
    mid.p256.JacobianMontPoint.public_straus terms ⦃ r =>
      jrep (nist.fromM (prefixes (pairs Xs terms.val) 0)) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_straus
  step as ⟨sum, hsum⟩
  step as ⟨iter, hiter⟩
  apply straus_loop_spec _hr terms Xs hXl hok iter (by simp [hiter]) (by simp [hiter])
  rw [show iter.iter.end.val = 257 by simp [hiter], prefixes_top _ (fun p hp => pairs_mem hp)]
  exact hsum

/-- Each point times its scalar, summed. -/
noncomputable def inputs (Xs : List C) (ts : List (mid.p256.AffineMontPoint × Std.Array U64 4#usize)) : C :=
  (List.zipWith (fun X (t : mid.p256.AffineMontPoint × Std.Array U64 4#usize) => (wordsNat t.2.val : Int) • X)
    Xs ts).sum

/-- What the term loop keeps: each form holds its term's point and its
scalar's width-two digits. -/
def FormsOf (terms : List (mid.p256.AffineMontPoint × Std.Array U64 4#usize)) (forms : List Form) : Prop :=
  forms.length ≤ terms.length ∧ ∀ m < forms.length, (forms[m]!).1 = (terms[m]!).1 ∧
    nafVal (forms[m]!).2.val = wordsNat (terms[m]!).2.val ∧ ∀ j < 257, nafDigit 2 ((forms[m]!).2.val[j]!).val

theorem sum_loop_spec (terms : Slice (mid.p256.AffineMontPoint × Std.Array U64 4#usize)) (n : Nat)
    (hn : n ≤ terms.val.length) (forms : alloc.vec.Vec Form) (hf : forms.val.length = n)
    (hinv : FormsOf terms.val forms.val) :
    mid.p256.JacobianMontPoint.public_sum_loop ⟨terms, n⟩ forms ⦃ r =>
      r.val.length = terms.val.length ∧ FormsOf terms.val r.val ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_sum_loop
  apply loop.spec_decr_nat (fun x => terms.val.length - x.1.i)
    (fun x => x.1.slice = terms ∧ x.1.i ≤ terms.val.length ∧ x.2.val.length = x.1.i ∧ FormsOf terms.val x.2.val)
  · rintro ⟨⟨s, k⟩, fs⟩ ⟨hs, hk, hfl, hinv⟩
    simp only at hs hk hfl hinv ⊢
    subst hs
    unfold mid.p256.JacobianMontPoint.public_sum_loop.body
    step with slice_next_spec as ⟨o, it1, hsl, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hi1⟩ := ho
      simp only
      have hk' : k < s.val.length := hlt
      rcases hpk : s.val[k] with ⟨pt, sc⟩
      have hscl : sc.val.length = 4 := sc.property
      simp only [lift, bind_ok, Array.to_slice_mut]
      step with naf_spec 2#u32 (by simp) sc.to_slice 256 (by simp [Slice.length, hscl]) (by norm_num)
        (by simp [Slice.length, hscl]) (Array.repeat 257#usize 0#i8).to_slice
        (by show (Array.to_slice _).val.length = _; rw [Array.val_to_slice]; exact (Array.repeat 257#usize 0#i8).property)
        as ⟨r, hrl, hrv, hrd⟩
      have hlen : fs.val.length < Usize.max := by
        have : s.val.length ≤ Usize.max := s.property
        omega
      step as ⟨fs1, hfs1⟩
      have hdv : (Array.from_slice (Array.repeat 257#usize 0#i8) r).val = r.val :=
        Array.from_slice_val _ _ (by simp [Slice.length] at hrl; simpa using hrl)
      refine ⟨by rw [hsl], by omega, by rw [hfs1, hi1]; simp [hfl], ⟨by rw [hfs1]; simp; omega, ?_⟩, by omega⟩
      intro m hm
      rw [hfs1] at hm ⊢
      simp only [List.length_append, List.length_singleton] at hm
      rcases Nat.lt_or_ge m fs.val.length with hm' | hm'
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left hm', ← getElem!_pos]
        exact hinv.2 m hm'
      · obtain rfl : m = fs.val.length := by omega
        rw [getElem!_pos _ _ (by simp), List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero, hfl]
        rw [getElem!_pos s.val k hk', hpk]
        refine ⟨rfl, by rw [hdv, hrv, Array.val_to_slice], fun j hj => ?_⟩
        rw [hdv]
        simpa using hrd j (by omega)
    · obtain ⟨rfl, -⟩ := ho
      simp only [WP.spec_ok]
      exact ⟨by omega, hinv⟩
  · exact ⟨rfl, hn, hf, hinv⟩

theorem prefixes_inputs (Xs : List C) (terms : List (mid.p256.AffineMontPoint × Std.Array U64 4#usize))
    (forms : List Form) (hl : Xs.length = terms.length) (hfl : forms.length = terms.length)
    (hf : FormsOf terms forms) : prefixes (pairs Xs forms) 0 = inputs Xs terms := by
  simp only [prefixes, inputs, pairs, List.drop_zero]
  congr 1
  apply List.ext_getElem (by simp [hl, hfl])
  intro m h1 h2
  simp only [List.length_map, List.length_zipWith] at h1
  simp only [List.getElem_map, List.getElem_zipWith]
  have := (hf.2 m (by omega)).2.1
  rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)] at this
  rw [this]

/-- `public_sum` returns each point times its scalar, summed, for affine
points of the curve. -/
theorem public_sum_spec (_hr : Runs) (terms : Slice (mid.p256.AffineMontPoint × Std.Array U64 4#usize))
    (Xs : List C) (hl : Xs.length = terms.val.length)
    (hX : ∀ n < terms.val.length, p256Represents2 (nist.fromM Xs[n]!) (pairNat (terms.val[n]!).1.xy.val)) :
    mid.p256.JacobianMontPoint.public_sum terms ⦃ r => jrep (nist.fromM (inputs Xs terms.val)) r ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_sum
  rw [show SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter terms = ok ⟨terms, 0⟩ from rfl,
    bind_ok]
  step with sum_loop_spec terms 0 (by omega) (alloc.vec.Vec.new _) (by simp) ⟨by simp, by simp⟩ as
    ⟨forms, hfl, hf⟩
  have hd : (alloc.vec.Vec.deref forms).val = forms.val := by simp [alloc.vec.Vec.deref]
  have hok : ∀ n < (alloc.vec.Vec.deref forms).val.length, FormOk Xs[n]! (alloc.vec.Vec.deref forms).val[n]! := by
    intro n hn
    rw [hd] at hn ⊢
    obtain ⟨hpt, -, hdg⟩ := hf.2 n hn
    exact ⟨by rw [hpt]; exact hX n (by omega), hdg⟩
  apply WP.spec_mono (straus_spec _hr (alloc.vec.Vec.deref forms) Xs (by rw [hd]; omega) hok)
  intro r hr
  rw [hd, prefixes_inputs Xs terms.val forms.val hl hfl hf] at hr
  exact hr

/-- Affine coordinates recover the same point when the Jacobian point is finite. -/
theorem as_affine_spec (hr : Runs) (pt : mid.p256.JacobianMontPoint) (P : nist.Point)
    (hp : jrep P pt) (hne : P ≠ none) :
    mid.p256.JacobianMontPoint.as_affine pt ⦃ a => p256Represents2 P (pairNat a.xy.val) ⦄ := by
  obtain ⟨-, -, hz, hz0, -⟩ := jrep_some P pt hp hne
  unfold mid.p256.JacobianMontPoint.as_affine
  step with jac_z_spec pt as ⟨z, hzv⟩
  have heq : feNat z = (tripleNat pt.xyz.val).2.2 := by simp [feNat, hzv, tripleNat]
  step with demont_spec hr z (heq ▸ hz) as ⟨d, hd⟩
  have hdv : (feNat d : ZMod p256) = dec (tripleNat pt.xyz.val).2.2 := by
    rw [hd, val_dec, heq]; exact ZMod.natCast_zmod_val _
  have hd0 : feNat d % p256 ≠ 0 := by
    intro he
    apply hz0
    rw [← hdv, ← cast_mod_p, he, Nat.cast_zero]
  step as ⟨i, _, hi1, hi2⟩
  have hi : feNat d * feNat i % p256 = 1 := by solve_by_elim
  have hiv : (feNat i : ZMod p256) = (dec (tripleNat pt.xyz.val).2.2)⁻¹ := by
    have h := congrArg (fun n : Nat => (n : ZMod p256)) hi
    simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_one, hdv] at h
    exact (inv_eq_of_mul_eq_one_right h).symm
  step with as_mont_spec hr i as ⟨zi, hzi⟩
  exact as_affine_by_spec hr pt P hp hne zi (hzi ▸ Nat.mod_lt _ (by decide))
    (by rw [hzi, dec_tomont, hiv])

/-- A pass returns the affine sum, or `none` exactly when it is infinity. -/
theorem public_sum_pass_spec (hr : Runs) (terms : Slice (mid.p256.AffineMontPoint × Std.Array U64 4#usize))
    (Xs : List C) (hl : Xs.length = terms.val.length)
    (hX : ∀ n < terms.val.length, p256Represents2 (nist.fromM Xs[n]!) (pairNat (terms.val[n]!).1.xy.val)) :
    mid.p256.JacobianMontPoint.public_sum_pass terms ⦃ r =>
      match r with
      | none => inputs Xs terms.val = 0
      | some a => p256Represents2 (nist.fromM (inputs Xs terms.val)) (pairNat a.xy.val) ⦄ := by
  unfold mid.p256.JacobianMontPoint.public_sum_pass
  step with public_sum_spec hr terms Xs hl hX as ⟨j, hj⟩
  step with is_infinity_spec j _ hj as ⟨b, hb⟩
  split
  · rename_i ht
    simp only [WP.spec_ok]
    exact nist.eq_zero_of_fromM (hb.mp ht)
  · rename_i hf
    step with as_affine_spec hr j _ hj (fun hn => hf (hb.mpr hn)) as ⟨a, ha⟩
    exact ha

/-! ## Passes

`public_mul_sum` sums its terms in `sum_passes`'s passes, each carrying the
last one's affine sum as a term of scalar one, or nothing at infinity. -/

/-- A term's affine point holds `X`. -/
def Holds (X : C) (t : mid.p256.AffineMontPoint × Std.Array U64 4#usize) : Prop :=
  p256Represents2 (nist.fromM X) (pairNat t.1.xy.val)

/-- A term's scalar times `X`. -/
noncomputable def times (X : C) (t : mid.p256.AffineMontPoint × Std.Array U64 4#usize) : C :=
  (wordsNat t.2.val : Int) • X

/-- A term stands for its scalar times the point its affine point holds. -/
def TermRep (t : mid.p256.AffineMontPoint × Std.Array U64 4#usize) (g : C) : Prop :=
  ∃ X : C, Holds X t ∧ g = times X t

/-- A pass's sum stands for its affine point, or zero at infinity. -/
def SumRep (r : Option mid.p256.AffineMontPoint) (g : C) : Prop :=
  match r with
  | none => g = 0
  | some a => p256Represents2 (nist.fromM g) (pairNat a.xy.val)

/-- The scalar one, as `carry` writes it: a one word, then zeros. -/
theorem wordsNat_one (n : Usize) (hn : 0 < n.val) :
    wordsNat ((Array.repeat n 0#u64).set 0#usize 1#u64).val = 1 := by
  rw [Array.set_val_eq, Array.repeat_val]
  obtain ⟨k, hk⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1, by omega⟩
  rw [hk]
  simp [wordsNat, Nat.ofDigits, List.replicate_succ]

theorem carry_spec (r : Option mid.p256.AffineMontPoint) (g : C) (hr : SumRep r g) :
    mid.p256.JacobianMontPoint.Insts.RindMidSumPassPointScalarPairAffineMontPointArrayU644OptionPoint.carry r
      ⦃ c => ∃ gs, List.Forall₂ TermRep c.toList gs ∧ gs.sum = g ⦄ := by
  unfold mid.p256.JacobianMontPoint.Insts.RindMidSumPassPointScalarPairAffineMontPointArrayU644OptionPoint.carry
  cases r with
  | none =>
    simp [core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    exact hr.symm
  | some a =>
    simp [core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    step as ⟨one, hone⟩
    simp only [Option.toList_some]
    refine ⟨[g], List.Forall₂.cons ⟨g, hr, ?_⟩ List.Forall₂.nil, by simp⟩
    unfold times
    subst hone
    rw [wordsNat_one _ (by simp)]
    simp

theorem pass_spec (hr : Runs) (ts : Slice (mid.p256.AffineMontPoint × Std.Array U64 4#usize))
    (gs : List C) (h : List.Forall₂ TermRep ts.val gs) :
    mid.p256.JacobianMontPoint.Insts.RindMidSumPassPointScalarPairAffineMontPointArrayU644OptionPoint.pass ts
      ⦃ r => SumRep r gs.sum ⦄ := by
  obtain ⟨Xs, hl, hX, rfl⟩ := rind.publicSum.zipWith_of_forall₂ Holds times ts.val gs h
  unfold mid.p256.JacobianMontPoint.Insts.RindMidSumPassPointScalarPairAffineMontPointArrayU644OptionPoint.pass
  step with public_sum_pass_spec hr ts Xs hl hX as ⟨o, ho⟩
  cases o with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, SumRep]
    exact ho
  | some a =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, SumRep]
    exact ho

/-- `few`, whose body is `pass`'s. -/
theorem few_spec (hr : Runs) (ts : Slice (mid.p256.AffineMontPoint × Std.Array U64 4#usize))
    (gs : List C) (h : List.Forall₂ TermRep ts.val gs) :
    mid.p256.JacobianMontPoint.Insts.RindMidSumPassPointScalarPairAffineMontPointArrayU644OptionPoint.few ts
      ⦃ r => SumRep r gs.sum ⦄ := by
  have := pass_spec hr ts gs h
  unfold mid.p256.JacobianMontPoint.Insts.RindMidSumPassPointScalarPairAffineMontPointArrayU644OptionPoint.pass at this
  unfold mid.p256.JacobianMontPoint.Insts.RindMidSumPassPointScalarPairAffineMontPointArrayU644OptionPoint.few
  exact this

/-- `Point::public_mul_sum` over the points and scalars its iterator yields:
each point times its scalar, summed, as an affine point or `None` at
infinity, whatever the batch, through `sum_passes`'s passes. -/
theorem public_mul_sum_spec (hr : Runs) {T1 I : Type}
    (inst : core.iter.traits.collect.IntoIterator T1 (mid.p256.AffineMontPoint × Std.Array U64 4#usize) I)
    (terms : T1) (it : I) (hit : inst.into_iter terms = ok it)
    (xs : List (mid.p256.AffineMontPoint × Std.Array U64 4#usize))
    (hy : rind.publicSum.Yields inst.iteratorInst.next it xs) (Xs : List C) (hl : Xs.length = xs.length)
    (hX : ∀ n < xs.length, p256Represents2 (nist.fromM Xs[n]!) (pairNat (xs[n]!).1.xy.val)) :
    mid.p256.Point.public_mul_sum inst terms ⦃ r => SumRep r (inputs Xs xs) ⦄ := by
  unfold mid.p256.Point.public_mul_sum
  rw [hit, bind_ok]
  unfold mid.sum_passes
  exact rind.publicSum.Ops.sumPasses_spec _ TermRep TermRep SumRep
    (fun p s g h => by simpa [mid.p256.JacobianMontPoint.Insts.RindMidSumPassPointScalarPairAffineMontPointArrayU644OptionPoint.term] using h)
    carry_spec (fun ts gs _ h => few_spec hr ts gs h) (fun ts gs _ h => pass_spec hr ts gs h) it xs _ hy
    (rind.publicSum.forall₂_of_zipWith Holds times Xs xs hl hX)

end P256Sum

end rind.x86_64
