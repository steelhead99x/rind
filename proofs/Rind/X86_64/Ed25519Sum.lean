module
public import Rind.X86_64.Ed25519Msm
-- BEGIN mux
public import Rind.X86_64.Ed25519MsmDispatch
-- END mux
public import Rind.X86_64.Ristretto255
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec curve25519 rind.spec.ristretto255

/-!
# Edwards25519's and ristretto255's public sums

`public_mul_sum_spec` proves that `mid::edwards25519`'s `Point::public_mul_sum`
returns each point times its scalar, summed, whatever the batch (for scalars
below `2^255` where the AVX2 dispatch can take them), through `mid::sum_passes`'s passes, which `Rind.SumPasses`
models: a whole input of one or two terms runs the paired multiplication,
`public_msm`, which `Msm.msm_spec` covers, and every pass of a longer one,
even a last pass of the carry and one term, the shared-doubling sum, which
`Msm.sum_spec` covers. `ristretto_mul_sum_spec` proves the same of
ristretto255's `Element::public_mul_sum`, whose elements are Edwards points.

`admin/prove` writes the aarch64 copy by renaming the target and dropping
x86_64's AVX2 dispatch, its hypothesis, and the scalar bounds only its AVX2
wrapper asserts, as for `Rind.X86_64.Ed25519Verify`, since aarch64 runs the
Straus loop on every CPU.
-/

namespace rind.x86_64.Ed25519Sum

open Msm (Rep)

/-- Four reduced words, as the field element `public_msm` reads. -/
theorem fe_words (a b c d : U64) (hlt : wordsNat [a, b, c, d] < p25519) :
    Std.Array.make 4#usize [a, b, c, d] (by simp) = Fe25519.repr (wordsNat [a, b, c, d] : ZMod p) := by
  unfold Fe25519.repr
  apply eq_limbArray
  rw [ZMod.val_natCast, p_eq, Nat.mod_eq_of_lt hlt]
  rfl

theorem index_ok {n : Usize} (v : Std.Array U64 n) (i : Usize) (hi : i.val < n.val) :
    v.index_usize i = ok v.val[i.val]! := by
  have hl : i.val < v.val.length := by simp [hi]
  have := Std.Array.index_usize_spec v i hl
  cases e : v.index_usize i with
  | div | vis _ _ => simp [e] at this
  | ret x =>
    have hx := (WP.spec_ok x).mp (e ▸ this)
    rw [hx, getElem!_pos v.val i.val hl]

theorem take_four (l : List U64) (o : Nat) (h : o + 4 ≤ l.length) :
    (l.drop o).take 4 = [l[o]!, l[o + 1]!, l[o + 2]!, l[o + 3]!] := by
  rw [getElem!_pos l o (by omega), getElem!_pos l (o + 1) (by omega), getElem!_pos l (o + 2) (by omega),
    getElem!_pos l (o + 3) (by omega)]
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_cons, List.length_nil] at h2
  interval_cases i <;> simp

/-- Four reduced words of a point, read by constant index. -/
theorem fe_at (l : List U64) (o : Nat) (h : o + 4 ≤ l.length) (hlt : wordsNat ((l.drop o).take 4) < p25519) :
    Std.Array.make 4#usize [l[o]!, l[o + 1]!, l[o + 2]!, l[o + 3]!] (by simp) = Fe25519.repr (coord l o) := by
  rw [coord, take_four l o h]
  rw [take_four l o h] at hlt
  exact fe_words _ _ _ _ hlt

/-- `public_msm`: `[base]B + [s]P + [t]Q`, in extended coordinates, from the
paired routine's projective ones. -/
theorem public_msm_base_spec (h : Runs) (hmsm : Msm.MsmRuns) (base : Std.Array U64 4#usize)
    (p q : Std.Array U64 16#usize)
    (s t : Std.Array U64 4#usize) (P Q : EdG) (hp : Rep P p.val) (hq : Rep Q q.val)
    -- BEGIN mux
    (hs : wordsNat s.val < 2 ^ 255) (ht : wordsNat t.val < 2 ^ 255)
    -- END mux
    :
    mid.edwards25519.Point.public_msm base
      (Std.Array.make 2#usize [(p, s), (q, t)]) ⦃ r =>
        Rep (Msm.gB ^ wordsNat base.val * P ^ wordsNat s.val * Q ^ wordsNat t.val) r.val ⦄ := by
  unfold mid.edwards25519.Point.public_msm
  have i0 : (Std.Array.make 2#usize [(p, s), (q, t)]).index_usize 0#usize = ok (p, s) := by rfl
  have i1 : (Std.Array.make 2#usize [(p, s), (q, t)]).index_usize 1#usize = ok (q, t) := by rfl
  simp only [i0, i1, bind_ok, uncurry_apply_pair]
  apply WP.spec_bind (Msm.msm_spec h hmsm (Std.Array.repeat 12#usize 0#u64) base
    (Std.Array.make 2#usize [s, t]) (Std.Array.make 2#usize [p, q]) P.1 Q.1 P.2 Q.2
    (by simpa [Msm.Rep] using hp) (by simpa [Msm.Rep] using hq)
    -- BEGIN mux
    (by simpa [Std.Array.make] using hs) (by simpa [Std.Array.make] using ht)
    -- END mux
    )
  intro xyz hxyz
  simp (disch := simp) only [index_ok xyz, bind_ok]
  set G : EdG := Msm.gB ^ wordsNat base.val * P ^ wordsNat s.val * Q ^ wordsNat t.val
  have hG : edMul (edMul (edPow edB (wordsNat base.val))
      (edPow P.1 (wordsNat (Std.Array.make 2#usize [s, t]).val[0]!.val)))
      (edPow Q.1 (wordsNat (Std.Array.make 2#usize [s, t]).val[1]!.val)) = G.1 := by
    have hB : edPow edB (wordsNat base.val) = (Msm.gB ^ wordsNat base.val).1 := by rw [Msm.pow_val']; rfl
    rw [hB, ← Msm.pow_val', ← Msm.pow_val', ← EdG.mul_val, ← EdG.mul_val]
    simp [G, Std.Array.make]
  rw [hG] at hxyz
  obtain ⟨D, hD⟩ := exists_ofDalek G.2
  rw [← hD] at hxyz
  have hred := hxyz
  obtain ⟨hx0, hy0, hz0, -, -, -⟩ := hred
  obtain ⟨hz, hx, hy⟩ := projective_coords hxyz
  have hlen : xyz.val.length = 12 := by simp
  have e0 : Std.Array.make 4#usize [xyz.val[0]!, xyz.val[1]!, xyz.val[2]!, xyz.val[3]!] (by simp) =
      Fe25519.repr (coord xyz.val 0) := fe_at xyz.val 0 (by omega) (by simpa using hx0)
  have e4 : Std.Array.make 4#usize [xyz.val[4]!, xyz.val[5]!, xyz.val[6]!, xyz.val[7]!] (by simp) =
      Fe25519.repr (coord xyz.val 4) := fe_at xyz.val 4 (by omega) hy0
  have e8 : Std.Array.make 4#usize [xyz.val[8]!, xyz.val[9]!, xyz.val[10]!, xyz.val[11]!] (by simp) =
      Fe25519.repr (coord xyz.val 8) := fe_at xyz.val 8 (by omega) hz0
  simp only [Usize.ofNat, UScalar.ofNatCore_val_eq] at ⊢
  simp only [e0, e4, e8, Fe25519.mul h, Fe25519.sqr h, Fe25519.from_coordinates,
    bind_ok, WP.spec_ok]
  have := exProjective_pack D (coord xyz.val 8 ^ 2) (pow_ne_zero 2 hz)
  rw [hD] at this
  have a1 : coord xyz.val 0 * coord xyz.val 8 = D.x * coord xyz.val 8 ^ 2 := by rw [hx]; ring
  have a2 : coord xyz.val 4 * coord xyz.val 8 = D.y * coord xyz.val 8 ^ 2 := by rw [hy]; ring
  have a3 : coord xyz.val 0 * coord xyz.val 4 = D.x * D.y * coord xyz.val 8 ^ 2 := by rw [hx, hy]; ring
  rw [a1, a2, a3]
  exact this

/-- `public_msm` with a zero base scalar: `[s]P + [t]Q`. -/
theorem public_msm_spec (h : Runs) (hmsm : Msm.MsmRuns) (p q : Std.Array U64 16#usize)
    (s t : Std.Array U64 4#usize) (P Q : EdG) (hp : Rep P p.val) (hq : Rep Q q.val)
    -- BEGIN mux
    (hs : wordsNat s.val < 2 ^ 255) (ht : wordsNat t.val < 2 ^ 255)
    -- END mux
    :
    mid.edwards25519.Point.public_msm (Std.Array.repeat 4#usize 0#u64)
      (Std.Array.make 2#usize [(p, s), (q, t)]) ⦃ r =>
        Rep (P ^ wordsNat s.val * Q ^ wordsNat t.val) r.val ⦄ := by
  have h0 : wordsNat (Std.Array.repeat 4#usize 0#u64).val = 0 := by
    simp [wordsNat, Nat.ofDigits]
  have hm := public_msm_base_spec h hmsm (Std.Array.repeat 4#usize 0#u64) p q s t P Q hp hq
    -- BEGIN mux
    hs ht
    -- END mux
  rw [h0, pow_zero, one_mul] at hm
  exact hm

/-- `Point::IDENTITY`, the neutral point in extended coordinates. -/
theorem identity_rep : Rep 1 mid.edwards25519.Point.IDENTITY.val := by
  simp only [mid.edwards25519.Point.IDENTITY]
  simp [Rep, ExProjective, Projective, wordsNat, Nat.ofDigits, edId, Int.ModEq, p25519, EdG.one_val]

/-! ## Passes

`public_mul_sum` sums its terms in `sum_passes`'s passes, each carrying the
last one's sum as a term of scalar one. The group is written additively for
`Rind.SumPasses`. -/

abbrev Term := Std.Array U64 16#usize × Std.Array U64 4#usize

/-- What the paired multiplication needs of a term's scalar: below `2^255`
where the AVX2 dispatch can take it, which the AVX2 wrapper asserts and every
`mid::edwards25519::Scalar` is; nothing where only the Straus loop runs. -/
def ScalarOk (s : Std.Array U64 4#usize) : Prop :=
  -- BEGIN mux
  wordsNat s.val < 2 ^ 255 ∧
  -- END mux
  True

/-- A term's point holds `P`, and its scalar is `ScalarOk`. -/
def Holds (P : EdG) (t : Term) : Prop := Rep P t.1.val ∧ ScalarOk t.2

/-- A term's scalar times `P`. -/
noncomputable def times (P : EdG) (t : Term) : Additive EdG := Additive.ofMul (P ^ wordsNat t.2.val)

/-- A term stands for its scalar times the point it holds. -/
def TermRep (t : Term) (g : Additive EdG) : Prop := ∃ P, Holds P t ∧ g = times P t

/-- A pass's sum stands for its point. -/
def SumRep (r : mid.edwards25519.Point) (g : Additive EdG) : Prop := Rep g.toMul r.val

theorem sum_times (Ps : List EdG) (ts : List Term) :
    (List.zipWith times Ps ts).sum = Additive.ofMul (Msm.inputs Ps ts) := by
  rw [Msm.inputs, ofMul_list_prod, List.map_zipWith]
  rfl

theorem carry_spec (r : mid.edwards25519.Point) (g : Additive EdG) (hr : SumRep r g) :
    mid.edwards25519.Point.Insts.RindMidSumPassPointScalarPairArrayU6416ArrayU644Point.carry r
      ⦃ c => ∃ gs, List.Forall₂ TermRep c.toList gs ∧ gs.sum = g ⦄ := by
  unfold mid.edwards25519.Point.Insts.RindMidSumPassPointScalarPairArrayU6416ArrayU644Point.carry
  simp only [WP.spec_ok, Option.toList_some]
  refine ⟨[g], List.Forall₂.cons ⟨g.toMul, ⟨hr, by first | exact ⟨by simp [wordsNat, Nat.ofDigits, Std.Array.make], trivial⟩ | trivial⟩, ?_⟩ List.Forall₂.nil, by simp⟩
  simp [times, wordsNat, Nat.ofDigits, Std.Array.make]

theorem few_spec (h : Runs) (hmsm : Msm.MsmRuns) (ts : Slice Term) (gs : List (Additive EdG))
    (hg : List.Forall₂ TermRep ts.val gs) :
    mid.edwards25519.Point.Insts.RindMidSumPassPointScalarPairArrayU6416ArrayU644Point.few ts
      ⦃ r => SumRep r gs.sum ⦄ := by
  obtain ⟨Ps, hl, hP, rfl⟩ := rind.publicSum.zipWith_of_forall₂ Holds times ts.val gs hg
  rw [sum_times]
  unfold mid.edwards25519.Point.Insts.RindMidSumPassPointScalarPairArrayU6416ArrayU644Point.few SumRep
  simp only [Slice.len_val, toMul_ofMul]
  have hlen : ts.length = ts.val.length := rfl
  split
  · rename_i heq
    have h0 : ts.val = [] := List.eq_nil_of_length_eq_zero (hlen ▸ heq)
    have hP0 : Ps = [] := List.eq_nil_of_length_eq_zero (by rw [hl, h0]; rfl)
    simp only [WP.spec_ok, h0, hP0, Msm.inputs, List.zipWith_nil_left, List.prod_nil]
    exact identity_rep
  · rename_i heq
    obtain ⟨⟨p0, s0⟩, h1⟩ := List.length_eq_one_iff.mp (hlen ▸ heq)
    obtain ⟨P0, hP1⟩ := List.length_eq_one_iff.mp (hl.trans (hlen ▸ heq))
    have hp0 : Holds P0 (p0, s0) := by simpa [h1, hP1] using hP 0 (by simp [h1])
    step as ⟨p, hp⟩
    simp only [h1, List.getElem_cons_zero] at hp
    subst hp
    apply WP.spec_mono (public_msm_spec h hmsm p0 _ s0 (Std.Array.repeat 4#usize 0#u64) P0 1 hp0.1 identity_rep
      -- BEGIN mux
      hp0.2.1 (by simp [wordsNat, Nat.ofDigits])
      -- END mux
      )
    intro r hr
    simpa [Msm.inputs, h1, hP1] using hr
  · rename_i heq
    obtain ⟨⟨p0, s0⟩, ⟨p1, s1⟩, h2⟩ := List.length_eq_two.mp (hlen ▸ heq)
    obtain ⟨P0, P1, hP2⟩ := List.length_eq_two.mp (hl.trans (hlen ▸ heq))
    have hp0 : Holds P0 (p0, s0) := by simpa [h2, hP2] using hP 0 (by simp [h2])
    have hp1 : Holds P1 (p1, s1) := by simpa [h2, hP2] using hP 1 (by simp [h2])
    step as ⟨p, hp⟩
    step as ⟨p', hp'⟩
    simp only [h2, List.getElem_cons_zero, List.getElem_cons_succ] at hp hp'
    subst hp hp'
    apply WP.spec_mono (public_msm_spec h hmsm p0 p1 s0 s1 P0 P1 hp0.1 hp1.1
      -- BEGIN mux
      hp0.2.1 hp1.2.1
      -- END mux
      )
    intro r hr
    simpa [Msm.inputs, h2, hP2] using hr
  · step with Msm.sum_spec h ts Ps hl (fun n hn => (hP n hn).1) as ⟨r, hr⟩
    exact hr

theorem pass_spec (h : Runs) (ts : Slice Term) (gs : List (Additive EdG))
    (hg : List.Forall₂ TermRep ts.val gs) :
    mid.edwards25519.Point.Insts.RindMidSumPassPointScalarPairArrayU6416ArrayU644Point.pass ts
      ⦃ r => SumRep r gs.sum ⦄ := by
  obtain ⟨Ps, hl, hP, rfl⟩ := rind.publicSum.zipWith_of_forall₂ Holds times ts.val gs hg
  rw [sum_times]
  unfold mid.edwards25519.Point.Insts.RindMidSumPassPointScalarPairArrayU6416ArrayU644Point.pass SumRep
  simp only [toMul_ofMul]
  step with Msm.sum_spec h ts Ps hl (fun n hn => (hP n hn).1) as ⟨r, hr⟩
  exact hr

/-- `Point::public_mul_sum` over the points and scalars its iterator yields:
each point times its scalar, summed, in extended coordinates, whatever the
batch, through `sum_passes`'s passes (for scalars below `2^255` where the
AVX2 dispatch can take them). -/
theorem public_mul_sum_spec (h : Runs) (hmsm : Msm.MsmRuns) {T1 I : Type}
    (inst : core.iter.traits.collect.IntoIterator T1 Term I)
    (terms : T1) (it : I) (hit : inst.into_iter terms = ok it) (xs : List Term)
    (hy : rind.publicSum.Yields inst.iteratorInst.next it xs) (Ps : List EdG) (hl : Ps.length = xs.length)
    (hP : ∀ n < xs.length, Rep Ps[n]! (xs[n]!).1.val)
    -- BEGIN mux
    (hs : ∀ n < xs.length, wordsNat (xs[n]!).2.val < 2 ^ 255)
    -- END mux
    :
    mid.edwards25519.Point.public_mul_sum inst terms ⦃ r => Rep (Msm.inputs Ps xs) r.val ⦄ := by
  unfold mid.edwards25519.Point.public_mul_sum
  rw [hit, bind_ok]
  unfold mid.sum_passes
  show _ ⦃ r => SumRep r (Additive.ofMul (Msm.inputs Ps xs)) ⦄
  rw [← sum_times]
  exact rind.publicSum.Ops.sumPasses_spec _ TermRep TermRep SumRep
    (fun p s g h => by simpa [mid.edwards25519.Point.Insts.RindMidSumPassPointScalarPairArrayU6416ArrayU644Point.term] using h)
    carry_spec (fun ts gs _ hg => few_spec h hmsm ts gs hg) (fun ts gs _ hg => pass_spec h ts gs hg) it xs _ hy
    (rind.publicSum.forall₂_of_zipWith Holds times Ps xs hl (fun n hn => ⟨hP n hn, by first | exact ⟨hs n hn, trivial⟩ | trivial⟩))

/-- ristretto255's `Element::public_mul_sum`: the same sum, of the Edwards
points its elements hold. -/
theorem ristretto_mul_sum_spec (h : Runs) (hmsm : Msm.MsmRuns) {T1 I : Type}
    (inst : core.iter.traits.collect.IntoIterator T1 Term I)
    (terms : T1) (it : I) (hit : inst.into_iter terms = ok it) (xs : List Term)
    (hy : rind.publicSum.Yields inst.iteratorInst.next it xs) (Ps : List EdG) (hl : Ps.length = xs.length)
    (hP : ∀ n < xs.length, Rep Ps[n]! (xs[n]!).1.val)
    -- BEGIN mux
    (hs : ∀ n < xs.length, wordsNat (xs[n]!).2.val < 2 ^ 255)
    -- END mux
    :
    mid.ristretto255.Element.public_mul_sum inst terms ⦃ r => Rep (Msm.inputs Ps xs) r.val ⦄ := by
  unfold mid.ristretto255.Element.public_mul_sum
  rw [hit, bind_ok]
  unfold mid.sum_passes
  show _ ⦃ r => SumRep r (Additive.ofMul (Msm.inputs Ps xs)) ⦄
  rw [← sum_times]
  exact rind.publicSum.Ops.sumPasses_spec _ TermRep TermRep SumRep
    (fun p s g h => by
      simpa [mid.ristretto255.Element.Insts.RindMidSumPassElementScalarPairArrayU6416ArrayU644Element.term,
        mid.edwards25519.Point.Insts.RindMidSumPassPointScalarPairArrayU6416ArrayU644Point.term] using h)
    (fun r g hr => by
      simpa [mid.ristretto255.Element.Insts.RindMidSumPassElementScalarPairArrayU6416ArrayU644Element.carry]
        using carry_spec r g hr)
    (fun ts gs _ hg => by
      dsimp only
      unfold mid.ristretto255.Element.Insts.RindMidSumPassElementScalarPairArrayU6416ArrayU644Element.few
      step with few_spec h hmsm ts gs hg as ⟨r, hr⟩
      exact hr)
    (fun ts gs _ hg => by
      dsimp only
      unfold mid.ristretto255.Element.Insts.RindMidSumPassElementScalarPairArrayU6416ArrayU644Element.pass
      step with pass_spec h ts gs hg as ⟨r, hr⟩
      exact hr)
    it xs _ hy (rind.publicSum.forall₂_of_zipWith Holds times Ps xs hl (fun n hn => ⟨hP n hn, by first | exact ⟨hs n hn, trivial⟩ | trivial⟩))

end rind.x86_64.Ed25519Sum
