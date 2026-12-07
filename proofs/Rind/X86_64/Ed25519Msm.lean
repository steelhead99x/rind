module
public import Rind.X86_64.Ed25519
public import Rind.X86_64.Naf
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.edwards
open rind.x86_64.Naf (nafVal nafDigit nafVal_drop naf_spec nafVal_append)

/-!
# Ed25519 verification's multi-scalar multiplication on x86_64

`msm_point_spec` proves that `low::generic::edwards25519_msm` writes
`[base]B + [s₀]P₀ + [s₁]P₁` in projective coordinates, over s2n-bignum's
point routines, and `sum_spec` that `edwards25519_sum`, which public sums of
three or more terms run, writes `Σ [sᵢ]Pᵢ` in extended ones.

The multiplication is Straus's method over `low::generic::naf::public_naf`'s
non-adjacent forms, which `Rind.X86_64.Naf` proves: width-8 forms of `base`'s
two 128-bit halves, read against the static tables of `B`'s and `[2^128]B`'s
odd multiples, which the kernel checks here, and width-5 forms of `s₀` and
`s₁`, read against tables of `P₀`'s and `P₁`'s odd multiples that the
multiplication builds. Each step doubles the sum and adds each digit's
multiple, so after the digits from `i` up, the sum is each point times its
form's digits from `i` up, read as a number.
-/

namespace rind.x86_64

namespace Msm

private theorem getElem_eq_getElem! {α : Type _} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l[i] = l[i]! := by
  rw [getElem!_pos l i h]

/-! ## Points of the group in s2n-bignum's coordinates -/

/-- `l` holds the point `g` in extended coordinates. -/
def Rep (g : EdG) (l : List U64) : Prop := ExProjective g.1 l

/-- `l` holds the point `g` in projective coordinates. -/
def PRep (g : EdG) (l : List U64) : Prop := Projective g.1 l

theorem Rep.prep {g : EdG} {l : List U64} (h : Rep g l) : PRep g l := h.1

/-- Only the first twelve words name a point in projective coordinates. -/
theorem prep_take (g : EdG) (l : List U64) : PRep g (l.take 12) ↔ PRep g l := by
  simp only [PRep, Projective, List.take_take, List.drop_take]
  norm_num

theorem pow_val' (g : EdG) (n : Nat) : (g ^ n).1 = edPow g.1 n := EdG.pow_val g n

@[step]
theorem epadd_spec (h : Runs) (p3 p1 p2 : Std.Array U64 16#usize) (g1 g2 : EdG) (h1 : Rep g1 p1.val)
    (h2 : Rep g2 p2.val) :
    low.x86_64.adx_mux.edwards25519_epadd p3 p1 p2 ⦃ r => Rep (g1 * g2) r.val ⦄ := by
  apply WP.spec_mono (edwards25519_epadd_mux_spec h p3 p1 p2)
  intro r hr
  exact hr g1.1 g2.1 g1.2 g2.2 h1 h2

@[step]
theorem epdouble_spec (h : Runs) (p3 : Std.Array U64 16#usize) (p1 : Std.Array U64 12#usize) (g : EdG)
    (h1 : PRep g p1.val) :
    low.x86_64.adx_mux.edwards25519_epdouble p3 p1 ⦃ r => Rep (g * g) r.val ⦄ := by
  apply WP.spec_mono (edwards25519_epdouble_mux_spec h p3 p1)
  intro r hr
  exact hr g.1 g.2 h1

@[step]
theorem pdouble_spec (h : Runs) (p3 p1 : Std.Array U64 12#usize) (g : EdG) (h1 : PRep g p1.val) :
    low.x86_64.adx_mux.edwards25519_pdouble p3 p1 ⦃ r => PRep (g * g) r.val ⦄ := by
  apply WP.spec_mono (edwards25519_pdouble_mux_spec h p3 p1)
  intro r hr
  exact hr g.1 g.2 h1

@[step]
theorem projective_spec (point : Std.Array U64 16#usize) :
    low.generic.edwards25519_msm.projective point ⦃ r => r.val = point.val.take 12 ⦄ := by
  unfold low.generic.edwards25519_msm.projective
  step*
  simp_all [List.slice]

/-! ## Writing part of a point -/

/-- `&mut a[..n]`: the first `n` elements, which write back over `a`'s. -/
theorem index_mut_to_spec {T : Type} {N : Usize} (a : Std.Array T N) (n : Usize) (hn : n.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice T)) a
      { «end» := n } ⦃ s back =>
      s.length = n.val ∧ ∀ t : Slice T, t.length = n.val → (back t).val = t.val ++ a.val.drop n.val ⦄ := by
  have hl : a.val.length = N.val := a.property
  unfold core.array.Array.index_mut
  simp only [core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
  rw [ite_eq_left (by simp [Slice.length]; omega)]
  simp only [Std.bind_tc_ok, WP.spec_ok]
  refine ⟨by simp [Slice.length, List.slice]; omega, fun t ht => ?_⟩
  have ht' : t.val.length = n.val := ht
  rw [Array.from_slice_val _ _ (by simp [List.length_setSlice!])]
  simp only [Array.val_to_slice, Slice.from_val, List.setSlice!]
  simp [ht', hl, Nat.min_eq_left (show n.val ≤ N.val by omega)]

/-! ## Negation -/

/-- The four 4-word coordinates of 16 words. -/
theorem layout (a b c d : List U64) (ha : a.length = 4) (hb : b.length = 4) (hc : c.length = 4)
    (hd : d.length = 4) :
    (a ++ (b ++ (c ++ d))).take 4 = a ∧ ((a ++ (b ++ (c ++ d))).drop 4).take 4 = b ∧
      ((a ++ (b ++ (c ++ d))).drop 8).take 4 = c ∧ ((a ++ (b ++ (c ++ d))).drop 12).take 4 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [List.drop_append, ha, hb, hc, hd, List.take_of_length_le, List.drop_of_length_le]

/-- `-(x, y) = (-x, y)`: `X` and `T` negated mod p. -/
theorem neg_spec (point : Std.Array U64 16#usize) (g : EdG) (hg : Rep g point.val) :
    low.generic.edwards25519_msm.neg point ⦃ r => Rep g⁻¹ r.val ⦄ := by
  unfold low.generic.edwards25519_msm.neg
  have hl : point.val.length = 16 := point.property
  obtain ⟨⟨hX, hY, hZ, hZ0, hXc, hYc⟩, hT, hTc⟩ := hg
  step as ⟨s, hs, hsl⟩
  step as ⟨r, a0, hr, ha0⟩
  step as ⟨x0, hx0⟩
  rw [hr] at hx0
  injection hx0 with hx0
  subst hx0
  step as ⟨x1, x1_post⟩
  step as ⟨s1, hs1, hs1l⟩
  step as ⟨r1, a1, hr1, ha1⟩
  step as ⟨y0, hy0⟩
  rw [hr1] at hy0
  injection hy0 with hy0
  subst hy0
  step as ⟨t1, t1_post⟩
  step with index_mut_to_spec point 4#usize (by scalar_tac) as ⟨s2, back, hs2, hback⟩
  simp only [lift, bind_ok]
  step as ⟨s4, hs4⟩
  step with index_mut_from_spec (back s4) 12#usize (by scalar_tac) as ⟨s5, back1, hs5, hback1⟩
  step as ⟨s7, hs7⟩
  rw [ha0, hs] at x1_post
  rw [ha1, hs1] at t1_post
  simp only [Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero] at x1_post t1_post
  have hT4 : List.take 4 (List.drop 12 point.val) = List.drop 12 point.val :=
    List.take_of_length_le (by simp [hl])
  rw [hT4] at hT hTc
  have hx1 := x1_post (le_of_lt hX)
  have ht1 := t1_post (le_of_lt hT)
  have hx1l : x1.val.length = 4 := x1.property
  have ht1l : t1.val.length = 4 := t1.property
  have hL : (back1 s7).val =
      x1.val ++ (List.take 4 (List.drop 4 point.val) ++ (List.take 4 (List.drop 8 point.val) ++ t1.val)) := by
    rw [hback1 _ (by simp [hs7, Slice.length, ht1l]), hback _ (by simp [hs4, Slice.length, hx1l]), hs7, hs4]
    simp only [Array.val_to_slice]
    rw [List.take_append, hx1l, List.take_of_length_le (by omega), show 12 - 4 = 4 + 4 by rfl, List.take_add,
      List.drop_drop]
    simp
  rw [hL]
  have hneg : ∀ {a : ℕ}, a < p25519 → (((p25519 - a) % p25519 : ℕ) : ℤ) ≡ -(a : ℤ) [ZMOD p25519] := by
    intro a ha
    push_cast [Nat.cast_sub (le_of_lt ha)]
    exact (Int.mod_modEq _ _).trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
  have hx := Int.mod_modEq (-(g.1.1)) p25519
  simp only [Rep, ExProjective, Projective, EdG.inv_val, edNeg]
  obtain ⟨e1, e2, e3, e4⟩ := layout x1.val (List.take 4 (List.drop 4 point.val))
    (List.take 4 (List.drop 8 point.val)) t1.val hx1l (by simp [hl]) (by simp [hl]) ht1l
  simp only [e1, e2, e3, e4]
  have hxn : (wordsNat x1.val : ℤ) ≡ -(wordsNat (List.take 4 point.val) : ℤ) [ZMOD p25519] := by
    rw [hx1]; exact hneg hX
  have htn : (wordsNat t1.val : ℤ) ≡ -(wordsNat (List.drop 12 point.val) : ℤ) [ZMOD p25519] := by
    rw [ht1]; exact hneg hT
  refine ⟨⟨by rw [hx1]; exact Nat.mod_lt _ (by decide), hY, hZ, hZ0, ?_, hYc⟩,
    by rw [ht1]; exact Nat.mod_lt _ (by decide), ?_⟩
  · refine hxn.trans ((hXc.neg).trans ?_)
    rw [← neg_mul]
    exact (hx.mul_right _).symm
  · refine ((htn.mul_right _).trans ?_).trans (hxn.mul_right _).symm
    rw [neg_mul, neg_mul]
    exact hTc.neg

/-! ## Adding a digit's multiple -/

/-- `add_digit` adds `[digit]p`, for a digit of a form whose digits stay below
twice the table's length and `table` holding the odd multiple of `p` it reads. -/
@[step]
theorem add_digit_spec (h : Runs) (acc : Std.Array U64 16#usize) (table : Slice (Std.Array U64 16#usize))
    (digit : I8) (a p : EdG) (ha : Rep a acc.val)
    (ht : ∀ i < table.length, 2 * i + 1 = digit.val.natAbs → Rep (p ^ (2 * i + 1)) (table.val[i]!).val)
    (hd : nafDigit (2 * table.length) digit.val) :
    low.generic.edwards25519_msm.add_digit acc table digit ⦃ r => Rep (a * p ^ digit.val) r.val ⦄ := by
  unfold low.generic.edwards25519_msm.add_digit
  split
  · rename_i hne
    have hv : digit.val ≠ 0 := by
      intro h0
      have : digit = 0#i8 := (IScalar.eq_equiv _ _).mpr (by rw [h0]; rfl)
      simp [this] at hne
    have hodd : digit.val.natAbs % 2 = 1 ∧ digit.val.natAbs < 2 * table.length := by
      rcases hd with h0 | ⟨h1, h2, h3⟩
      · exact absurd h0 hv
      · omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok]
    generalize hi2 : core.convert.num.FromUsizeU8.from i1 = i2
    have hi2v : i2.val = digit.val.natAbs / 2 := by
      rw [← hi2, core.convert.num.FromUsizeU8.from_val_eq, hi1, hi]
    step as ⟨entry, hentry⟩
    have hrep : Rep (p ^ digit.val.natAbs) entry.val := by
      have := ht i2.val (by omega) (by omega)
      rw [show 2 * i2.val + 1 = digit.val.natAbs by omega] at this
      rw [hentry, getElem_eq_getElem! _ _ (by
        rw [hi2v]; have : table.length = table.val.length := rfl; omega)]
      exact this
    split
    · step with epadd_spec h acc acc entry a _ ha hrep as ⟨r, hr⟩
      rename_i hpos
      have hpos' : 0 < digit.val := by simpa using (IScalar.lt_equiv _ _).mp hpos
      rwa [← zpow_natCast, show ((digit.val.natAbs : ℕ) : ℤ) = digit.val by omega] at hr
    · rename_i hpos
      have hneg' : digit.val < 0 := by
        have : ¬ 0 < digit.val := fun h' => hpos ((IScalar.lt_equiv _ _).mpr (by simpa using h'))
        omega
      step with neg_spec entry _ hrep as ⟨e', he'⟩
      step with epadd_spec h acc acc e' a _ ha he' as ⟨r, hr⟩
      rwa [← zpow_natCast, ← zpow_neg, show -((digit.val.natAbs : ℕ) : ℤ) = digit.val by omega] at hr
  · rename_i he
    simp only [WP.spec_ok]
    have : digit.val = 0 := by simpa using he
    rw [this, zpow_zero, mul_one]
    exact ha

/-! ## Tables of odd multiples -/

/-- `odd_multiples` writes `[P, 3P, ..., 15P]`. -/
@[step]
theorem odd_multiples_spec (h : Runs) (point : Std.Array U64 16#usize) (g : EdG) (hg : Rep g point.val) :
    low.generic.edwards25519_msm.odd_multiples point ⦃ t =>
      ∀ i < 8, Rep (g ^ (2 * i + 1)) (t.val[i]!).val ⦄ := by
  unfold low.generic.edwards25519_msm.odd_multiples low.generic.edwards25519_msm.odd_multiples_loop
  step as ⟨a, ha⟩
  step with epdouble_spec h _ a g (by rw [ha, prep_take]; exact hg.prep) as ⟨d, hd⟩
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ 8 ∧ x.1.end.val = 8 ∧
      ∀ i < x.1.start.val, Rep (g ^ (2 * i + 1)) (x.2.val[i]!).val)
  · rintro ⟨it, t⟩ ⟨hs1, hs, he, ht⟩
    simp only at hs1 hs he ht ⊢
    unfold low.generic.edwards25519_msm.odd_multiples_loop.body
    have htl : t.val.length = 8 := t.property
    step as ⟨o, it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨j, hj⟩
      step as ⟨prev, hprev⟩
      step as ⟨cur, back, hcur, hback⟩
      have hp : Rep (g ^ (2 * j.val + 1)) prev.val := by
        rw [hprev, getElem_eq_getElem! _ _ (by omega)]; exact ht _ (by omega)
      step with epadd_spec h cur prev d _ _ hp hd as ⟨n, hn⟩
      refine ⟨by omega, by omega, by rw [he1, he], ?_, by omega⟩
      intro i hi
      rw [hback]
      by_cases hie : i = it.start.val
      · subst hie
        rw [Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]
        simp only [Option.getD_some]
        rw [show 2 * it.start.val + 1 = (2 * j.val + 1) + 2 by omega, pow_add, pow_two]
        exact hn
      · rw [Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega),
          ← List.getElem!_eq_getElem?_getD]
        exact ht i (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      intro i hi
      exact ht i (by omega)
  · refine ⟨by simp, by simp, by simp, ?_⟩
    intro i hi
    have : i = 0 := by simp at hi; omega
    subst this
    simpa using hg

/-! ## The static tables of `B`'s and `[2^128]B`'s odd multiples -/

/-- Whether `e` holds the point `Q` in extended coordinates with `Z = 1`. -/
def entryOk (e : List U64) (Q : ℕ × ℕ) : Bool :=
  wordsNat (e.take 4) == Q.1 && wordsNat ((e.drop 4).take 4) == Q.2 &&
    wordsNat ((e.drop 8).take 4) == 1 && wordsNat ((e.drop 12).take 4) == Q.1 * Q.2 % p25519

/-- Whether `es` holds `Q`, `Q + D`, `Q + 2D`, ..., each sum checked by
`edAddOk`. -/
def tableOk (D : ℕ × ℕ) : List (List U64) → ℕ × ℕ → Bool
  | [], _ => true
  | e :: es, Q => entryOk e Q &&
    (let S := edAddC Q D
     edAddOk Q D S && force S.1 fun a => force S.2 fun b => tableOk D es (a, b))

/-- Whether `es` holds the odd multiples of `[k]P`. -/
def oddTableOk (P : ℕ × ℕ) (k : ℕ) (es : List (List U64)) : Bool :=
  match edMulCheck P 256 k with
  | some Q => edAddOk Q Q (edAddC Q Q) && tableOk (edAddC Q Q) es Q
  | none => false

theorem tableOk_spec (X : Point dF) {D : ℕ × ℕ} (hD : coords (X + X) = D) :
    ∀ (es : List (List U64)) (j : ℕ), tableOk D es (coords ((2 * j + 1) • X)) = true →
      ∀ i (hi : i < es.length), entryOk es[i] (coords ((2 * (j + i) + 1) • X)) = true
  | [], _, _, i, hi => absurd hi (by simp)
  | e :: es, j, h, i, hi => by
    simp only [tableOk, Bool.and_eq_true, force_eq] at h
    obtain ⟨he, hS, ht⟩ := h
    rcases i with _ | i
    · simpa using he
    · rw [← hD] at hS
      have hS' := edAddOk_spec hS
      rw [hD] at hS'
      simp only [Prod.mk.eta] at ht
      rw [← hS', show (2 * j + 1) • X + (X + X) = (2 * (j + 1) + 1) • X by
        rw [← two_nsmul, ← add_nsmul]; ring_nf] at ht
      have := tableOk_spec X hD es (j + 1) ht i (by simpa using hi)
      simpa [show j + 1 + i = j + (i + 1) by omega] using this

theorem rep_of_entryOk (g : EdG) (Q : Point dF) (hg : g.1 = ofPoint Q) (e : List U64)
    (h : entryOk e (coords Q) = true) : Rep g e := by
  simp only [entryOk, coords, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hx, hy⟩, hz⟩, ht⟩ := h
  have hxp := ZMod.val_lt Q.1.1
  have hyp := ZMod.val_lt Q.1.2
  simp only [Rep, ExProjective, Projective, hg, ofPoint, hx, hy, hz, ht]
  refine ⟨⟨hxp, hyp, by decide, by decide, by simp [Int.ModEq], by simp [Int.ModEq]⟩,
    Nat.mod_lt _ (by decide), ?_⟩
  simp only [Int.ModEq]
  push_cast [Int.natCast_mod]
  simp

/-- `B` in the group. -/
def gB : EdG := ⟨edB, edOnCurve_B⟩

@[simp] theorem gB_val : gB.1 = edB := rfl

/-- The `i`-th sixteen words of `T`. -/
def chunk (T : List U64) (i : ℕ) : List U64 := (T.drop (16 * i)).take 16

theorem odd_table (k : ℕ) (T : Std.Array U64 1024#usize)
    (h : oddTableOk (edB.1.toNat, edB.2.toNat) k ((List.range 64).map (chunk T.val)) = true) :
    ∀ i < 64, Rep ((gB ^ k) ^ (2 * i + 1)) (chunk T.val i) := by
  intro i hi
  set X := toPoint edB edOnCurve_B
  have hX : coords X = (edB.1.toNat, edB.2.toNat) := coords_toPoint edB edOnCurve_B
  unfold oddTableOk at h
  rw [← hX] at h
  split at h
  · rename_i Q hQ
    simp only [Bool.and_eq_true] at h
    obtain ⟨hD, ht⟩ := h
    have hk := edMulCheck_spec X 256 k Q hQ
    rw [← hk] at hD ht
    have hD' := edAddOk_spec hD
    have he := tableOk_spec (k • X) hD' _ 0 (by simpa using ht) i (by simp; omega)
    rw [List.getElem_map, List.getElem_range] at he
    refine rep_of_entryOk _ _ ?_ _ (by simpa using he)
    rw [← pow_mul, pow_val', show gB.1 = ofPoint X from (ofPoint_toPoint edB edOnCurve_B).symm, edPow_ofPoint,
      mul_comm, mul_nsmul, smul_smul, smul_smul, mul_comm]
  · simp at h

theorem base_table_ok :
    oddTableOk (edB.1.toNat, edB.2.toNat) 1
      ((List.range 64).map (chunk low.generic.edwards25519_msm.BASE_ODD_MULTIPLES.val)) = true := by
  decide +kernel

theorem base128_table_ok :
    oddTableOk (edB.1.toNat, edB.2.toNat) (2 ^ 128)
      ((List.range 64).map (chunk low.generic.edwards25519_msm.BASE128_ODD_MULTIPLES.val)) = true := by
  decide +kernel

theorem base_table :
    ∀ i < 64, Rep (gB ^ (2 * i + 1)) (chunk low.generic.edwards25519_msm.BASE_ODD_MULTIPLES.val i) := by
  have := odd_table 1 low.generic.edwards25519_msm.BASE_ODD_MULTIPLES base_table_ok
  simpa only [pow_one] using this

theorem base128_table :
    ∀ i < 64, Rep ((gB ^ 2 ^ 128) ^ (2 * i + 1)) (chunk low.generic.edwards25519_msm.BASE128_ODD_MULTIPLES.val i) :=
  odd_table (2 ^ 128) low.generic.edwards25519_msm.BASE128_ODD_MULTIPLES base128_table_ok

/-- `as_chunks`'s chunk `i` is the `i`-th run of `N`. -/
theorem as_chunks_spec {T : Type} [Inhabited T] (N : Usize) (s : Slice T) (hN : 0 < N.val) :
    core.slice.Slice.as_chunks N s ⦃ c _ =>
      c.val.length = s.length / N.val ∧
      ∀ i, i < c.val.length → (c.val[i]!).val = (s.val.drop (i * N.val)).take N.val ⦄ := by
  simp only [core.slice.Slice.as_chunks, show ¬(N.val = 0) by omega, ↓reduceIte, WP.spec_ok]
  refine ⟨by simp, ?_⟩
  intro i hi
  simp only [Slice.from_val, List.length_ofFn] at hi
  rw [getElem!_pos _ i (by simpa using hi)]
  simp

/-! ## The highest nonzero digit -/

theorem top_loop_spec (nafs : Std.Array (Std.Array I8 257#usize) 4#usize)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hs : iter.iter.start.val = 0)
    (he : iter.iter.end.val ≤ 257)
    (hz : ∀ k < 4, ∀ j, iter.iter.end.val ≤ j → j < 257 → (nafs.val[k]!.val[j]!).val = 0) :
    low.generic.edwards25519_msm.top_loop iter nafs ⦃ t =>
      t.val ≤ 257 ∧ ∀ k < 4, ∀ j, t.val ≤ j → j < 257 → (nafs.val[k]!.val[j]!).val = 0 ⦄ := by
  unfold low.generic.edwards25519_msm.top_loop
  apply loop.spec_decr_nat (fun x => x.iter.end.val)
    (fun x => x.iter.start.val = 0 ∧ x.iter.end.val ≤ 257 ∧
      ∀ k < 4, ∀ j, x.iter.end.val ≤ j → j < 257 → (nafs.val[k]!.val[j]!).val = 0)
  · rintro it ⟨hs, he, hz⟩
    unfold low.generic.edwards25519_msm.top_loop.body
    have hnl : nafs.val.length = 4 := nafs.property
    step as ⟨o, it1, hst, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he1⟩ := ho
      simp only
      have hi : it1.iter.end.val < 257 := by omega
      have hz1 : ∀ k < 4, ∀ j, it1.iter.end.val + 1 ≤ j → j < 257 → (nafs.val[k]!.val[j]!).val = 0 :=
        fun k hk j hj hj' => hz k hk j (by omega) hj'
      have hget : ∀ k < 4, ∀ (r : Std.Array I8 257#usize) (hk : k < nafs.val.length), r = nafs.val[k] →
          ∀ (d : I8) (hj : it1.iter.end.val < r.val.length), d = r.val[it1.iter.end.val] →
            d = (nafs.val[k]! : Std.Array I8 257#usize).val[it1.iter.end.val]! := by
        intro k _ r hk hr d hj hd
        subst hd hr
        rw [getElem_eq_getElem! _ _ hj, getElem!_pos nafs.val k hk]
      have hzero : ∀ d : I8, ¬(d != 0#i8) = true → d.val = 0 := by
        intro d hd
        simpa using hd
      step as ⟨a, ha⟩
      step as ⟨i1, hi1⟩
      split
      · step as ⟨i2, hi2⟩
        exact ⟨by omega, by rw [hi2]; exact hz1⟩
      rename_i hn0
      step as ⟨a1, ha1⟩
      step as ⟨i2, hi2⟩
      split
      · step as ⟨i3, hi3⟩
        exact ⟨by omega, by rw [hi3]; exact hz1⟩
      rename_i hn1
      step as ⟨a2, ha2⟩
      step as ⟨i3, hi3⟩
      split
      · step as ⟨i4, hi4⟩
        exact ⟨by omega, by rw [hi4]; exact hz1⟩
      rename_i hn2
      step as ⟨a3, ha3⟩
      step as ⟨i4, hi4⟩
      split
      · step as ⟨i5, hi5⟩
        exact ⟨by omega, by rw [hi5]; exact hz1⟩
      rename_i hn3
      simp only [WP.spec_ok]
      refine ⟨by rw [hst]; exact hs, by omega, ?_, by omega⟩
      have e0 := hget 0 (by omega) a _ ha i1 _ hi1
      have e1 := hget 1 (by omega) a1 _ ha1 i2 _ hi2
      have e2 := hget 2 (by omega) a2 _ ha2 i3 _ hi3
      have e3 := hget 3 (by omega) a3 _ ha3 i4 _ hi4
      intro k hk j hj hj'
      rcases Nat.lt_or_ge it1.iter.end.val j with hlt' | hle'
      · exact hz1 k hk j (by omega) hj'
      · obtain rfl : j = it1.iter.end.val := by omega
        interval_cases k
        · rw [← e0]; exact hzero _ hn0
        · rw [← e1]; exact hzero _ hn1
        · rw [← e2]; exact hzero _ hn2
        · rw [← e3]; exact hzero _ hn3
    · obtain rfl := ho
      simp only [WP.spec_ok]
      refine ⟨by simp, ?_⟩
      intro k hk j _ hj
      exact hz k hk j (by omega) hj
  · exact ⟨hs, he, hz⟩

/-- `top` is one past the highest nonzero digit of any form, or 0. -/
@[step]
theorem top_spec (nafs : Std.Array (Std.Array I8 257#usize) 4#usize) :
    low.generic.edwards25519_msm.top nafs ⦃ t =>
      t.val ≤ 257 ∧ ∀ k < 4, ∀ j, t.val ≤ j → j < 257 → (nafs.val[k]!.val[j]!).val = 0 ⦄ := by
  unfold low.generic.edwards25519_msm.top
  step as ⟨iter, iter_post⟩
  exact top_loop_spec nafs iter (by simp [iter_post]) (by simp [iter_post])
    (fun k _ j hj hj' => absurd hj' (by simp [iter_post] at hj; omega))

/-- Digits that are all zero read as zero. -/
theorem nafVal_eq_zero (l : List I8) (h : ∀ x ∈ l, x.val = 0) : nafVal l = 0 := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp only [nafVal]
    rw [h d (by simp), ih (fun x hx => h x (by simp [hx]))]
    simp

/-- Digits followed by zeros: the same number, and every digit still one. -/
theorem pad_zeros (A : Int) (r tail : List I8) (htail : ∀ x ∈ tail, x.val = 0)
    (hr : ∀ j < r.length, nafDigit A (r[j]!).val) :
    nafVal (r ++ tail) = nafVal r ∧ ∀ j : Nat, nafDigit A (((r ++ tail)[j]! : I8)).val := by
  refine ⟨by rw [nafVal_append, nafVal_eq_zero tail htail, mul_zero, add_zero], fun j => ?_⟩
  by_cases hj : j < r.length
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getElem!_eq_getElem?_getD]
    exact hr j hj
  · left
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    cases h : tail[j - r.length]? with
    | none => rfl
    | some x => exact htail x (List.mem_of_getElem? h)

/-- Words that are zero from `n` on add nothing. -/
theorem wordsNat_take_of_zero (l : List U64) (n : Nat) (h : ∀ x ∈ l.drop n, x.val = 0) :
    wordsNat (l.take n) = wordsNat l := by
  have hz : l.drop n = List.replicate (l.drop n).length 0#u64 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, fun x hx => ?_⟩
    have := h x hx
    exact UScalar.eq_of_val_eq (by simpa using this)
  rw [rind.spec.rsa.wordsNat_take_drop l n, hz, rind.spec.rsa.wordsNat_replicate_zero]
  simp

/-- `scalar_naf` writes `k`'s width-5 form over zeros. -/
@[step]
theorem scalar_naf_spec (k : Std.Array U64 4#usize) (digits : Std.Array I8 257#usize)
    (hz : ∀ x ∈ digits.val, x.val = 0) :
    low.generic.edwards25519_msm.scalar_naf k digits ⦃ r =>
      (∀ j : Nat, nafDigit 16 (r.val[j]! : I8).val) ∧ nafVal r.val = wordsNat k.val ⦄ := by
  have hkl : k.val.length = 4 := k.property
  have hdl : digits.val.length = 257 := digits.property
  have tail : ∀ (w : Usize), 1 ≤ w.val → w.val ≤ 4 → wordsNat (k.val.take w.val) = wordsNat k.val →
      (do
        let s ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := w } k.to_slice
        let i1 ← 64#usize * w
        let i2 ← i1 + 1#usize
        let (s1, index_mut_back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.I8)) digits { «end» := i2 }
        let s2 ← low.generic.naf.public_naf 5#u32 s s1
        ok (index_mut_back s2)) ⦃ r => (∀ j : Nat, nafDigit 16 (r.val[j]! : I8).val) ∧ nafVal r.val = wordsNat k.val ⦄ := by
    intro w hw1 hw4 hwk
    step as ⟨s, hs0, hsl⟩
    have hs : s.val = k.val.take w.val := by simp_all [List.slice]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with index_mut_to_spec digits i2 (by simp; omega) as ⟨s1, back, hs1, hback⟩
    step with naf_spec 5#u32 (by simp) s (64 * w.val) (by rw [hsl]) (by omega) (by omega) s1
      (by rw [hs1]; omega) as ⟨r, hrl, hrv, hrd⟩
    rw [hback r (by rw [hrl]; omega)]
    have hp := pad_zeros 16 r.val (digits.val.drop i2.val) (fun x hx => hz x (List.mem_of_mem_drop hx))
      (fun j hj => by simpa using hrd j (by simp [Slice.length] at hrl; omega))
    refine ⟨hp.2, ?_⟩
    rw [hp.1, hrv, hs, hwk]
  have hk4 : k.val = [k.val[0], k.val[1], k.val[2], k.val[3]] := by
    apply List.ext_getElem (by simp [hkl])
    intro n h1 h2
    simp only [hkl] at h1
    interval_cases n <;> simp
  unfold low.generic.edwards25519_msm.scalar_naf
  step as ⟨i, hi⟩
  split
  · simp only [bind_ok]
    exact tail 4#usize (by simp) (by simp) (by rw [List.take_of_length_le (by simp [hkl])])
  · rename_i h3
    step as ⟨i1, hi1⟩
    split
    · simp only [bind_ok]
      refine tail 3#usize (by simp) (by simp) (wordsNat_take_of_zero _ _ ?_)
      intro x hx
      rw [hk4] at hx
      simp at hx
      clear hk4 tail
      obtain rfl := hx
      simp_all
    · step as ⟨i2, hi2⟩
      split
      · simp only [bind_ok]
        refine tail 2#usize (by simp) (by simp) (wordsNat_take_of_zero _ _ ?_)
        intro x hx
        rw [hk4] at hx
        simp at hx
        clear hk4 tail
        rcases hx with rfl | rfl <;> simp_all
      · simp only [bind_ok]
        refine tail 1#usize (by simp) (by simp) (wordsNat_take_of_zero _ _ ?_)
        intro x hx
        rw [hk4] at hx
        simp at hx
        clear hk4 tail
        rcases hx with rfl | rfl | rfl <;> simp_all

/-- `non_adjacent_forms` writes the width-8 forms of `base`'s halves and the
width-5 forms of the scalars. -/
@[step]
theorem non_adjacent_forms_spec (base : Std.Array U64 4#usize) (scalars : Std.Array (Std.Array U64 4#usize) 2#usize) :
    low.generic.edwards25519_msm.non_adjacent_forms base scalars ⦃ nafs =>
      (∀ k < 4, ∀ j < 257, nafDigit (if k < 2 then 128 else 16) (nafs.val[k]!.val[j]!).val) ∧
      nafVal (nafs.val[0]! : Std.Array I8 257#usize).val = wordsNat (base.val.take 2) ∧
      nafVal (nafs.val[1]! : Std.Array I8 257#usize).val = wordsNat (base.val.drop 2) ∧
      nafVal (nafs.val[2]! : Std.Array I8 257#usize).val = wordsNat (scalars.val[0]!).val ∧
      nafVal (nafs.val[3]! : Std.Array I8 257#usize).val = wordsNat (scalars.val[1]!).val ⦄ := by
  unfold low.generic.edwards25519_msm.non_adjacent_forms
  have hbl : base.val.length = 4 := base.property
  step as ⟨s, hs0, hsl⟩
  have hs : s.val = base.val.take 2 := by simp_all [List.slice]
  step as ⟨a1, back1, ha1, hback1⟩
  step with index_mut_to_spec a1 129#usize (by simp) as ⟨s1, b1, hs1, hb1⟩
  step with naf_spec 8#u32 (by simp) s 128 (by simp [Slice.length, hs, hbl]) (by decide)
    (by simp [Slice.length, hs, hbl]) s1 (by rw [hs1]) as ⟨s2, hs2l, hs2v, hs2d⟩
  step as ⟨s3, hs3, _⟩
  step as ⟨a3, back2, ha3, hback2⟩
  step with index_mut_to_spec a3 129#usize (by simp) as ⟨s4, b3, hs4, hb3⟩
  step with naf_spec 8#u32 (by simp) s3 128 (by simp [Slice.length, hs3, hbl]) (by decide)
    (by simp [Slice.length, hs3, hbl]) s4 (by rw [hs4]) as ⟨s5, hs5l, hs5v, hs5d⟩
  step as ⟨a4, ha4⟩
  step as ⟨a6, back4, ha6, hback4⟩
  have hZ : ∀ x ∈ (Std.Array.repeat 257#usize 0#i8).val, x.val = 0 := by
    intro x hx
    rw [Std.Array.repeat_val, List.mem_replicate] at hx
    rw [hx.2]; rfl
  have hz6 : a6 = Std.Array.repeat 257#usize 0#i8 := by
    subst ha6 hback4 hback2 hback1
    generalize Std.Array.repeat 257#usize 0#i8 = z
    simp [Std.Array.set_val_eq, Std.Array.repeat, List.replicate]
  step with scalar_naf_spec a4 a6 (hz6 ▸ hZ) as ⟨a7, ha7d, ha7v⟩
  step as ⟨a8, ha8⟩
  step as ⟨a9, back5, ha9, hback5⟩
  have hz9 : a9 = Std.Array.repeat 257#usize 0#i8 := by
    subst ha9 hback5 hback4 hback2 hback1
    generalize Std.Array.repeat 257#usize 0#i8 = z
    simp [Std.Array.set_val_eq, Std.Array.repeat, List.replicate]
  step with scalar_naf_spec a8 a9 (hz9 ▸ hZ) as ⟨a10, ha10d, ha10v⟩
  have hz1 : a1 = Std.Array.repeat 257#usize 0#i8 := by
    subst ha1
    generalize Std.Array.repeat 257#usize 0#i8 = z
    simp [Std.Array.repeat, List.replicate]
  have hz3 : a3 = Std.Array.repeat 257#usize 0#i8 := by
    subst ha3 hback2 hback1
    generalize Std.Array.repeat 257#usize 0#i8 = z
    simp [Std.Array.set_val_eq, Std.Array.repeat, List.replicate]
  have hF : (back5 a10).val = [b1 s2, b3 s5, a7, a10] := by
    subst hback5 hback4 hback2 hback1
    generalize Std.Array.repeat 257#usize 0#i8 = z
    simp [Std.Array.set_val_eq, Std.Array.repeat, List.replicate]
  have hp1 := pad_zeros 128 s2.val (a1.val.drop 129) (fun x hx => hZ x (hz1 ▸ List.mem_of_mem_drop hx))
    (fun j hj => by simpa using hs2d j (by simp [Slice.length] at hs2l; omega))
  have hp3 := pad_zeros 128 s5.val (a3.val.drop 129) (fun x hx => hZ x (hz3 ▸ List.mem_of_mem_drop hx))
    (fun j hj => by simpa using hs5d j (by simp [Slice.length] at hs5l; omega))
  rw [← hb1 s2 (by rw [hs2l])] at hp1
  rw [← hb3 s5 (by rw [hs5l])] at hp3
  have hsc : ∀ (i : Nat) (h : i < 2) (a : Std.Array U64 4#usize), a = scalars.val[i]'(by
      have : scalars.val.length = 2 := scalars.property; omega) → a.val = (scalars.val[i]!).val := by
    intro i h a ha
    rw [ha, getElem!_pos]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk j _
    rw [hF]
    interval_cases k
    · exact hp1.2 j
    · exact hp3.2 j
    · exact ha7d j
    · exact ha10d j
  · rw [hF]; simp only [List.getElem!_cons_zero]
    rw [hp1.1, hs2v, hs]
  · rw [hF]; simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
    rw [hp3.1, hs5v, hs3, Array.val_to_slice]
  · rw [hF]; simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
    rw [ha7v, hsc 0 (by omega) a4 ha4]
  · rw [hF]; simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
    rw [ha10v, hsc 1 (by omega) a8 ha8]

/-! ## The loop -/

/-- The sum each point's form's digits from `i` up name. -/
noncomputable def acc (nafs : Std.Array (Std.Array I8 257#usize) 4#usize) (B0 B1 P0 P1 : EdG) (i : ℕ) : EdG :=
  B0 ^ nafVal ((nafs.val[0]!).val.drop i) * B1 ^ nafVal ((nafs.val[1]!).val.drop i) *
    P0 ^ nafVal ((nafs.val[2]!).val.drop i) * P1 ^ nafVal ((nafs.val[3]!).val.drop i)

theorem acc_step (nafs : Std.Array (Std.Array I8 257#usize) 4#usize) (B0 B1 P0 P1 : EdG) (i : ℕ) (hi : i < 257) :
    acc nafs B0 B1 P0 P1 i = acc nafs B0 B1 P0 P1 (i + 1) * acc nafs B0 B1 P0 P1 (i + 1) *
      B0 ^ (nafs.val[0]!.val[i]!).val * B1 ^ (nafs.val[1]!.val[i]!).val *
      P0 ^ (nafs.val[2]!.val[i]!).val * P1 ^ (nafs.val[3]!.val[i]!).val := by
  have hl : ∀ k : ℕ, (nafs.val[k]! : Std.Array I8 257#usize).val.length = 257 :=
    fun k => (nafs.val[k]! : Std.Array I8 257#usize).property
  have hd : ∀ (X : EdG) (d v : ℤ), X ^ (d + 2 * v) = X ^ v * X ^ v * X ^ d := by
    intro X d v; rw [zpow_add, two_mul, zpow_add, mul_comm]
  simp only [acc]
  rw [nafVal_drop (nafs.val[0]! : Std.Array I8 257#usize).val i (by rw [hl]; exact hi),
    nafVal_drop (nafs.val[1]! : Std.Array I8 257#usize).val i (by rw [hl]; exact hi),
    nafVal_drop (nafs.val[2]! : Std.Array I8 257#usize).val i (by rw [hl]; exact hi),
    nafVal_drop (nafs.val[3]! : Std.Array I8 257#usize).val i (by rw [hl]; exact hi), hd, hd, hd, hd]
  ac_rfl

/-- Whether all four digits are zero. -/
@[step]
theorem digits_eq_spec (a b c d : I8) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqI8 (Std.Array.make 4#usize [a, b, c, d])
      (Std.Array.repeat 4#usize 0#i8) ⦃ r => r = true ↔ (a.val = 0 ∧ b.val = 0 ∧ c.val = 0 ∧ d.val = 0) ⦄ := by
  simp [core.array.equality.PartialEqArray.eq, Std.Array.make, Std.Array.repeat]
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> by_cases hc : c.val = 0 <;>
    by_cases hd : d.val = 0 <;> simp [ha, hb, hc, hd, WP.spec_ok, pure]

theorem loop_spec (h : Runs) (nafs : Std.Array (Std.Array I8 257#usize) 4#usize)
    (table0 table1 : Std.Array (Std.Array U64 16#usize) 8#usize) (P0 P1 : EdG)
    (hd : ∀ k < 4, ∀ j < 257, nafDigit (if k < 2 then 128 else 16) (nafs.val[k]!.val[j]!).val)
    (ht0 : ∀ i < 8, Rep (P0 ^ (2 * i + 1)) (table0.val[i]!).val)
    (ht1 : ∀ i < 8, Rep (P1 ^ (2 * i + 1)) (table1.val[i]!).val)
    (a : Std.Array U64 16#usize) (i : Usize) (hi : i.val ≤ 257)
    (ha : PRep (acc nafs gB (gB ^ 2 ^ 128) P0 P1 i.val) a.val) :
    low.generic.edwards25519_msm.edwards25519_msm_loop nafs table0 table1 a i ⦃ r =>
      PRep (acc nafs gB (gB ^ 2 ^ 128) P0 P1 0) r.val ⦄ := by
  unfold low.generic.edwards25519_msm.edwards25519_msm_loop
  have hB0 := base_table
  have hB1 := base128_table
  apply loop.spec_decr_nat (fun x => x.2.val)
    (fun x => x.2.val ≤ 257 ∧ PRep (acc nafs gB (gB ^ 2 ^ 128) P0 P1 x.2.val) x.1.val)
  · rintro ⟨a, i⟩ ⟨hi, ha⟩
    simp only at hi ha ⊢
    unfold low.generic.edwards25519_msm.edwards25519_msm_loop.body
    have hnl : nafs.val.length = 4 := nafs.property
    have hrow : ∀ k : ℕ, (nafs.val[k]! : Std.Array I8 257#usize).val.length = 257 :=
    fun k => (nafs.val[k]! : Std.Array I8 257#usize).property
    split
    · rename_i hpos
      have hpos' : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨r0, hr0⟩
      step as ⟨d0, hd0⟩
      step as ⟨r1, hr1⟩
      step as ⟨d1, hd1⟩
      step as ⟨r2, hr2⟩
      step as ⟨d2, hd2⟩
      step as ⟨r3, hr3⟩
      step as ⟨d3, hd3⟩
      have hget : ∀ k < 4, ∀ (r : Std.Array I8 257#usize) (hk : k < nafs.val.length), r = nafs.val[k] →
          ∀ (d : I8) (hj : i1.val < r.val.length), d = r.val[i1.val] →
            d = (nafs.val[k]! : Std.Array I8 257#usize).val[i1.val]! := by
        intro k _ r hk hr d hj hd
        subst hd hr
        rw [getElem_eq_getElem! _ _ hj, getElem!_pos nafs.val k hk]
      have e0 := hget 0 (by omega) r0 _ hr0 d0 _ hd0
      have e1 := hget 1 (by omega) r1 _ hr1 d1 _ hd1
      have e2 := hget 2 (by omega) r2 _ hr2 d2 _ hd2
      have e3 := hget 3 (by omega) r3 _ hr3 d3 _ hd3
      have hS := acc_step nafs gB (gB ^ 2 ^ 128) P0 P1 i1.val (by omega)
      rw [show i1.val + 1 = i.val by omega, ← e0, ← e1, ← e2, ← e3] at hS
      step as ⟨b, hb⟩
      split
      · rename_i hbt
        obtain ⟨z0, z1, z2, z3⟩ := hb.mp hbt
        rw [z0, z1, z2, z3] at hS
        simp only [zpow_zero, mul_one] at hS
        step as ⟨p, hp⟩
        step with pdouble_spec h _ p _ (by rw [hp, prep_take]; exact ha) as ⟨dbl, hdbl⟩
        step with index_mut_to_spec a 12#usize (by scalar_tac) as ⟨sl, back, hsl, hback⟩
        simp only [lift, bind_ok]
        have hdl : dbl.val.length = 12 := dbl.property
        step with core.slice.Slice.copy_from_slice.step_spec _ sl dbl.to_slice
          (by simp [hsl, Slice.length, hdl]) as ⟨s2, hs2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [← prep_take, hback _ (by simp [hs2, Slice.length, hdl]), hs2, hS]
        simpa [List.take_append_of_le_length, hdl] using hdbl
      · step as ⟨p, hp⟩
        step with epdouble_spec h a p _ (by rw [hp, prep_take]; exact ha) as ⟨e, he⟩
        have hchunks : ∀ (T : Std.Array U64 1024#usize) (c : Slice (Std.Array U64 16#usize)) (g : EdG),
            (∀ i < 64, Rep (g ^ (2 * i + 1)) (chunk T.val i)) → c.val.length = T.to_slice.length / 16 →
            (∀ i < c.val.length, (c.val[i]!).val = (T.to_slice.val.drop (i * 16)).take 16) →
            c.length = 64 ∧ ∀ i < c.length, Rep (g ^ (2 * i + 1)) (c.val[i]!).val := by
          intro T c g hT hcl hc
          have hTl : T.val.length = 1024 := T.property
          have hcl' : c.val.length = 64 := by rw [hcl]; simp [Slice.length, hTl]
          refine ⟨hcl', fun i hi => ?_⟩
          have hi' : i < c.val.length := hi
          rw [hc i hi', Array.val_to_slice, Nat.mul_comm i 16]
          exact hT i (by omega)
        have htab : ∀ (T : Std.Array (Std.Array U64 16#usize) 8#usize) (g : EdG),
            (∀ i < 8, Rep (g ^ (2 * i + 1)) (T.val[i]!).val) →
            T.to_slice.length = 8 ∧ ∀ i < T.to_slice.length, Rep (g ^ (2 * i + 1)) (T.to_slice.val[i]!).val := by
          intro T g hT
          have hTl : T.val.length = 8 := T.property
          refine ⟨by simp [Slice.length, hTl], fun i hi => ?_⟩
          rw [Array.val_to_slice]
          exact hT i (by simpa [Slice.length, hTl] using hi)
        simp only [lift, bind_ok]
        step with as_chunks_spec 16#usize low.generic.edwards25519_msm.BASE_ODD_MULTIPLES.to_slice (by simp)
          as ⟨c0, _, hc0l, hc0⟩
        obtain ⟨hc0l', hc0'⟩ := hchunks _ c0 gB hB0 hc0l hc0
        have hdig0 := hd 0 (by omega) i1.val (by omega)
        have hdig1 := hd 1 (by omega) i1.val (by omega)
        have hdig2 := hd 2 (by omega) i1.val (by omega)
        have hdig3 := hd 3 (by omega) i1.val (by omega)
        rw [← e0] at hdig0
        rw [← e1] at hdig1
        rw [← e2] at hdig2
        rw [← e3] at hdig3
        simp only [show (0 : ℕ) < 2 from by decide, show (1 : ℕ) < 2 from by decide,
          show ¬ (2 : ℕ) < 2 from by decide, show ¬ (3 : ℕ) < 2 from by decide, ↓reduceIte] at hdig0 hdig1 hdig2 hdig3
        step as ⟨i6, hi6⟩
        simp only [Std.Array.make_val, List.getElem_cons_zero] at hi6
        subst i6
        step with add_digit_spec h e c0 d0 _ gB he (fun i hi _ => hc0' i hi) (by rw [hc0l']; exact hdig0) as ⟨acc2, hacc2⟩
        step with as_chunks_spec 16#usize low.generic.edwards25519_msm.BASE128_ODD_MULTIPLES.to_slice (by simp)
          as ⟨c1, _, hc1l, hc1⟩
        obtain ⟨hc1l', hc1'⟩ := hchunks _ c1 _ hB1 hc1l hc1
        step as ⟨i7, hi7⟩
        simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] at hi7
        subst i7
        step with add_digit_spec h acc2 c1 d1 _ _ hacc2 (fun i hi _ => hc1' i hi) (by rw [hc1l']; exact hdig1) as ⟨acc3, hacc3⟩
        obtain ⟨ht0l, ht0'⟩ := htab table0 P0 ht0
        obtain ⟨ht1l, ht1'⟩ := htab table1 P1 ht1
        step as ⟨i8, hi8⟩
        simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] at hi8
        subst i8
        step with add_digit_spec h acc3 table0.to_slice d2 _ _ hacc3 (fun i hi _ => ht0' i hi) (by rw [ht0l]; exact hdig2)
          as ⟨acc4, hacc4⟩
        step as ⟨i9, hi9⟩
        simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] at hi9
        subst i9
        step with add_digit_spec h acc4 table1.to_slice d3 _ _ hacc4 (fun i hi _ => ht1' i hi) (by rw [ht1l]; exact hdig3)
          as ⟨acc5, hacc5⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hS]
        exact hacc5.prep
    · rename_i hz
      have : i.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rwa [this] at ha
  · exact ⟨hi, ha⟩

/-! ## The multiplication -/

/-- `B` and the two points' sum by `base` and the two scalars, as words. -/
@[step]
theorem msm_generic_spec (h : Runs) (res : Std.Array U64 12#usize) (base : Std.Array U64 4#usize)
    (scalars : Std.Array (Std.Array U64 4#usize) 2#usize) (points : Std.Array (Std.Array U64 16#usize) 2#usize)
    (P0 P1 : EdG) (h0 : Rep P0 (points.val[0]!).val) (h1 : Rep P1 (points.val[1]!).val) :
    low.generic.edwards25519_msm.edwards25519_msm res base scalars points ⦃ r =>
      PRep (gB ^ wordsNat base.val * P0 ^ wordsNat (scalars.val[0]!).val * P1 ^ wordsNat (scalars.val[1]!).val)
        r.val ⦄ := by
  unfold low.generic.edwards25519_msm.edwards25519_msm
  have hpl : points.val.length = 2 := points.property
  step as ⟨nafs, hd, h0v, h1v, h2v, h3v⟩
  step as ⟨a, ha⟩
  step with odd_multiples_spec h a P0 (by rw [ha, getElem_eq_getElem! _ _ (by omega)]; exact h0) as ⟨t0, ht0⟩
  step as ⟨a1, ha1⟩
  step with odd_multiples_spec h a1 P1 (by rw [ha1, getElem_eq_getElem! _ _ (by omega)]; exact h1) as ⟨t1, ht1⟩
  step as ⟨i, hi, hz⟩
  have hrow : ∀ k : ℕ, (nafs.val[k]! : Std.Array I8 257#usize).val.length = 257 :=
    fun k => (nafs.val[k]! : Std.Array I8 257#usize).property
  have hzero : ∀ k : ℕ, k < 4 → nafVal ((nafs.val[k]!).val.drop i.val) = 0 := by
    intro k hk
    apply nafVal_eq_zero
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_drop, hrow] at hm
    rw [List.getElem_drop, getElem_eq_getElem! _ _ (by first | omega | (rw [hrow]; omega))]
    exact hz k hk _ (by omega) (by omega)
  have hid : PRep (acc nafs gB (gB ^ 2 ^ 128) P0 P1 i.val) low.generic.edwards25519_msm.IDENTITY.val := by
    rw [show acc nafs gB (gB ^ 2 ^ 128) P0 P1 i.val = 1 by
      simp only [acc, hzero 0 (by omega), hzero 1 (by omega), hzero 2 (by omega), hzero 3 (by omega), zpow_zero,
        mul_one]]
    simp only [low.generic.edwards25519_msm.IDENTITY]
    simp [PRep, Projective, wordsNat, Nat.ofDigits, edId, Int.ModEq, p25519]
  step with loop_spec h nafs t0 t1 P0 P1 hd ht0 ht1 _ i hi hid as ⟨r, hr⟩
  simp only [lift, bind_ok, Array.to_slice_mut]
  step as ⟨q, hq⟩
  have hql : q.val.length = 12 := q.property
  have hresl : res.val.length = 12 := res.property
  step with core.slice.Slice.copy_from_slice.step_spec _ res.to_slice q.to_slice
    (by simp [Slice.length, hql, hresl]) as ⟨s2, hs2⟩
  rw [hs2, Array.from_slice_val _ _ (by simp [hql]), Array.val_to_slice, hq, prep_take]
  have hacc : acc nafs gB (gB ^ 2 ^ 128) P0 P1 0 =
      gB ^ wordsNat base.val * P0 ^ wordsNat (scalars.val[0]!).val * P1 ^ wordsNat (scalars.val[1]!).val := by
    have hb : wordsNat base.val = wordsNat (base.val.take 2) + 2 ^ 128 * wordsNat (base.val.drop 2) := by
      conv_lhs => rw [← List.take_append_drop 2 base.val]
      rw [rind.spec.rsa.wordsNat_append, List.length_take, show min 2 base.val.length = 2 by
        have : base.val.length = 4 := base.property
        omega]
    simp only [acc, List.drop_zero, h0v, h1v, h2v, h3v, zpow_natCast, hb, pow_add, pow_mul]
  rw [hacc] at hr
  exact hr

/-- `low::generic::edwards25519_msm` writes `[base]B + [s₀]P₀ + [s₁]P₁` in
projective coordinates, for two points of the group in extended ones. -/
theorem msm_point_spec (h : Runs) (res : Std.Array U64 12#usize) (base : Std.Array U64 4#usize)
    (scalars : Std.Array (Std.Array U64 4#usize) 2#usize) (points : Std.Array (Std.Array U64 16#usize) 2#usize)
    (P₀ P₁ : EdPoint) (hP₀ : edOnCurve P₀) (hP₁ : edOnCurve P₁)
    (h₀ : ExProjective P₀ (points.val[0]!).val) (h₁ : ExProjective P₁ (points.val[1]!).val) :
    low.generic.edwards25519_msm.edwards25519_msm res base scalars points ⦃ r =>
      Projective (edMul (edMul (edPow edB (wordsNat base.val)) (edPow P₀ (wordsNat (scalars.val[0]!).val)))
        (edPow P₁ (wordsNat (scalars.val[1]!).val))) r.val ⦄ := by
  have hg := msm_generic_spec h res base scalars points ⟨P₀, hP₀⟩ ⟨P₁, hP₁⟩ h₀ h₁
  simp only [PRep, EdG.mul_val, pow_val'] at hg
  exact hg

/-! ## Shared doublings over any number of terms

`low::generic::edwards25519_msm::edwards25519_sum`, which public sums of more
than two terms run, reads every term's width-5 form in one Straus loop. -/

noncomputable instance : Inhabited EdG := ⟨1⟩

/-- A form and the odd multiples its digits read. -/
abbrev Term := Std.Array I8 257#usize × Std.Array (Std.Array U64 16#usize) 8#usize

/-- The points beside their terms' digits, as `Naf.prefixes` reads them. -/
def pairs (gs : List EdG) (ts : List Term) : List (EdG × List I8) :=
  List.zipWith (fun g t => (g, t.1.val)) gs ts

/-- Each digit is a width-5 digit, and the table holds the odd multiple of `g`
that a nonzero digit reads. -/
def TermOk (g : EdG) (t : Term) : Prop :=
  ∀ j < 257, nafDigit 16 (t.1.val[j]!).val ∧
    ∀ k < 8, 2 * k + 1 = (t.1.val[j]!).val.natAbs → Rep (g ^ (2 * k + 1)) (t.2.val[k]!).val

/-- The terms' digits in column `i`, each times its point. -/
noncomputable def column (ps : List (EdG × List I8)) (i : Nat) : EdG :=
  (ps.map fun (g, ds) => g ^ (ds[i]!).val).prod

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

theorem pairs_take_succ (gs : List EdG) (ts : List Term) (n : Nat) (hg : n < gs.length) (ht : n < ts.length) :
    pairs (gs.take (n + 1)) (ts.take (n + 1)) = pairs (gs.take n) (ts.take n) ++ [(gs[n], ts[n].1.val)] := by
  simp only [pairs, List.take_add_one, List.getElem?_eq_getElem hg, List.getElem?_eq_getElem ht,
    Option.toList_some]
  rw [List.zipWith_append (by simp; omega)]
  rfl

theorem pairs_length (gs : List EdG) (ts : List Term) (h : gs.length = ts.length) :
    (pairs gs ts).length = ts.length := by
  simp [pairs, h]

theorem pairs_mem {gs : List EdG} {ts : List Term} {p : EdG × List I8} (hp : p ∈ pairs gs ts) :
    p.2.length = 257 := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hp
  simp only [pairs, List.getElem_zipWith]
  exact (ts[n]'(by simp [pairs] at hn; omega)).1.property

/-- `add_column` adds each term's digit in column `i` times its point. -/
theorem add_column_loop_spec (h : Runs) (i : Usize) (hi : i.val < 257) (tables : Slice Term) (gs : List EdG)
    (hgl : gs.length = tables.val.length) (hok : ∀ n < tables.val.length, TermOk gs[n]! tables.val[n]!)
    (a : EdG) (n : Nat) (hn : n ≤ tables.val.length) (acc : Std.Array U64 16#usize)
    (ha : Rep (a * column (pairs (gs.take n) (tables.val.take n)) i.val) acc.val) :
    low.generic.edwards25519_msm.add_column_loop ⟨tables, n⟩ acc i ⦃ r =>
      Rep (a * column (pairs gs tables.val) i.val) r.val ⦄ := by
  unfold low.generic.edwards25519_msm.add_column_loop
  apply loop.spec_decr_nat (fun x => tables.val.length - x.1.i)
    (fun x => x.1.slice = tables ∧ x.1.i ≤ tables.val.length ∧
      Rep (a * column (pairs (gs.take x.1.i) (tables.val.take x.1.i)) i.val) x.2.val)
  · rintro ⟨⟨s, k⟩, acc⟩ ⟨hs, hk, ha⟩
    simp only at hs hk ha ⊢
    subst hs
    unfold low.generic.edwards25519_msm.add_column_loop.body
    step with slice_next_spec as ⟨o, it1, hsl, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hi1⟩ := ho
      simp only
      have hk' : k < s.val.length := hlt
      simp only [lift, bind_ok]
      have hok' := hok k hk'
      rw [getElem!_pos s.val k hk'] at hok'
      rcases hpk : s.val[k] with ⟨dg, tb⟩
      rw [hpk] at hok'
      have hdl : dg.val.length = 257 := dg.property
      step as ⟨d, hd'⟩
      have hd'' : d = dg.val[i.val]! := by rw [hd', getElem!_pos _ _ (by omega)]
      have htl : tb.to_slice.length = 8 := by simp [Slice.length]
      step with add_digit_spec h acc tb.to_slice d _ gs[k]! ha
        (fun m hm hmd => by
          rw [htl] at hm
          rw [Array.val_to_slice]
          exact (hok' i.val hi).2 m hm (by rw [hmd, hd'']))
        (by rw [htl, hd'']; exact (hok' i.val hi).1)
        as ⟨r, hr⟩
      refine ⟨by rw [hsl], by omega, ?_, by omega⟩
      rw [hi1, pairs_take_succ gs s.val k (by omega) hk', hpk]
      rw [getElem!_pos gs k (by omega), hd''] at hr
      simpa [column, mul_assoc] using hr
    · obtain ⟨rfl, -⟩ := ho
      simp only [WP.spec_ok]
      have hk' : k = s.val.length := by omega
      rw [hk', List.take_of_length_le (by omega), List.take_of_length_le (le_refl _)] at ha
      exact ha
  · exact ⟨rfl, hn, ha⟩

@[step]
theorem add_column_spec (h : Runs) (acc : Std.Array U64 16#usize) (tables : Slice Term) (i : Usize)
    (hi : i.val < 257) (gs : List EdG) (hgl : gs.length = tables.val.length)
    (hok : ∀ n < tables.val.length, TermOk gs[n]! tables.val[n]!) (a : EdG) (ha : Rep a acc.val) :
    low.generic.edwards25519_msm.add_column acc tables i ⦃ r =>
      Rep (a * column (pairs gs tables.val) i.val) r.val ⦄ := by
  unfold low.generic.edwards25519_msm.add_column
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  exact add_column_loop_spec h i hi tables gs hgl hok a 0 (by omega) acc
    (by simpa [column, pairs] using ha)

/-- The identity in extended coordinates. -/
theorem identity_rep : Rep 1 low.generic.edwards25519_msm.IDENTITY.val := by
  simp only [low.generic.edwards25519_msm.IDENTITY]
  simp [Rep, ExProjective, Projective, wordsNat, Nat.ofDigits, edId, Int.ModEq, p25519, EdG.one_val]

theorem sum_columns_loop_spec (h : Runs) (tables : Slice Term) (gs : List EdG)
    (hgl : gs.length = tables.val.length) (hok : ∀ n < tables.val.length, TermOk gs[n]! tables.val[n]!)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hs : iter.iter.start.val = 0)
    (he : iter.iter.end.val ≤ 257) (acc : Std.Array U64 16#usize)
    (ha : Rep (Naf.prefixes (pairs gs tables.val) iter.iter.end.val) acc.val) :
    low.generic.edwards25519_msm.sum_columns_loop iter tables acc ⦃ r =>
      Rep (Naf.prefixes (pairs gs tables.val) 0) r.val ⦄ := by
  unfold low.generic.edwards25519_msm.sum_columns_loop
  apply loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start.val = 0 ∧ x.1.iter.end.val ≤ 257 ∧
      Rep (Naf.prefixes (pairs gs tables.val) x.1.iter.end.val) x.2.val)
  · rintro ⟨it, acc⟩ ⟨hs, he, ha⟩
    simp only at hs he ha ⊢
    unfold low.generic.edwards25519_msm.sum_columns_loop.body
    step as ⟨o, it1, hst, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he1⟩ := ho
      simp only
      step as ⟨p, hp⟩
      step with epdouble_spec h acc p _ (by rw [hp, prep_take]; exact ha.prep) as ⟨d, hd⟩
      step with add_column_spec h d tables it1.iter.end (by omega) gs hgl hok _ hd as ⟨r, hr⟩
      refine ⟨by rw [hst]; exact hs, by omega, ?_, by omega⟩
      have hie : it1.iter.end.val + 1 = it.iter.end.val := he1
      rw [Naf.prefixes_step _ it1.iter.end.val (fun t ht => by rw [pairs_mem ht]; omega), hie, pow_two]
      exact hr
    · obtain rfl := ho
      simp only [WP.spec_ok]
      rwa [show it.iter.end.val = 0 by omega] at ha
  · exact ⟨hs, he, ha⟩

/-- Digits that are zero from `c` up leave the prefixes from `c` at the identity. -/
theorem prefixes_zero (ps : List (EdG × List I8)) (c : Nat)
    (hz : ∀ p ∈ ps, ∀ j, c ≤ j → (p.2[j]!).val = 0) : Naf.prefixes ps c = 1 := by
  simp only [Naf.prefixes]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨⟨g, ds⟩, hp, rfl⟩ := List.mem_map.mp hx
  simp only
  rw [nafVal_eq_zero _ (fun d hd => by
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hd
    rw [List.getElem_drop, ← getElem!_pos _ _ (by simp at hm; omega)]
    exact hz _ hp _ (by omega)), zpow_zero]

@[step]
theorem sum_columns_spec (h : Runs) (tables : Slice Term) (columns : Usize) (hc : columns.val ≤ 257)
    (gs : List EdG) (hgl : gs.length = tables.val.length)
    (hok : ∀ n < tables.val.length, TermOk gs[n]! tables.val[n]!)
    (hz : ∀ n < tables.val.length, ∀ j, columns.val ≤ j → ((tables.val[n]!).1.val[j]!).val = 0) :
    low.generic.edwards25519_msm.sum_columns tables columns ⦃ r =>
      Rep (Naf.prefixes (pairs gs tables.val) 0) r.val ⦄ := by
  unfold low.generic.edwards25519_msm.sum_columns
  step as ⟨iter, hiter⟩
  apply sum_columns_loop_spec h tables gs hgl hok iter (by simp [hiter]) (by simp [hiter]; omega)
  rw [show iter.iter.end.val = columns.val by simp [hiter], prefixes_zero]
  · exact identity_rep
  · intro p hp j hj
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [pairs, List.getElem_zipWith]
    have hn' : n < tables.val.length := by simp [pairs] at hn; omega
    rw [← getElem!_pos tables.val n hn']
    exact hz n hn' j hj

/-- `form_top` is one past the highest nonzero digit, or 0. -/
theorem form_top_loop_spec (digits : Std.Array I8 257#usize)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hs : iter.iter.start.val = 0)
    (he : iter.iter.end.val ≤ 257)
    (hz : ∀ j, iter.iter.end.val ≤ j → j < 257 → (digits.val[j]!).val = 0) :
    low.generic.edwards25519_msm.form_top_loop iter digits ⦃ t =>
      t.val ≤ 257 ∧ ∀ j, t.val ≤ j → j < 257 → (digits.val[j]!).val = 0 ⦄ := by
  unfold low.generic.edwards25519_msm.form_top_loop
  apply loop.spec_decr_nat (fun x => x.iter.end.val)
    (fun x => x.iter.start.val = 0 ∧ x.iter.end.val ≤ 257 ∧
      ∀ j, x.iter.end.val ≤ j → j < 257 → (digits.val[j]!).val = 0)
  · rintro it ⟨hs, he, hz⟩
    unfold low.generic.edwards25519_msm.form_top_loop.body
    have hdl : digits.val.length = 257 := digits.property
    step as ⟨o, it1, hst, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he1⟩ := ho
      simp only
      step as ⟨d, hd⟩
      have hd' : d = digits.val[it1.iter.end.val]! := by rw [hd, getElem!_pos _ _ (by omega)]
      split
      · step as ⟨t, ht⟩
        refine ⟨by omega, fun j hj hj' => hz j (by omega) hj'⟩
      · rename_i hne
        simp only [WP.spec_ok]
        refine ⟨by rw [hst]; exact hs, by omega, ?_, by omega⟩
        intro j hj hj'
        rcases Nat.lt_or_ge it1.iter.end.val j with hlt' | hle'
        · exact hz j (by omega) hj'
        · obtain rfl : j = it1.iter.end.val := by omega
          rw [← hd']
          simpa using hne
    · obtain rfl := ho
      simp only [WP.spec_ok]
      exact ⟨by simp, fun j _ hj => hz j (by omega) hj⟩
  · exact ⟨hs, he, hz⟩

@[step]
theorem form_top_spec (digits : Std.Array I8 257#usize) :
    low.generic.edwards25519_msm.form_top digits ⦃ t =>
      t.val ≤ 257 ∧ ∀ j, t.val ≤ j → j < 257 → (digits.val[j]!).val = 0 ⦄ := by
  unfold low.generic.edwards25519_msm.form_top
  step as ⟨iter, hiter⟩
  exact form_top_loop_spec digits iter (by simp [hiter]) (by simp [hiter])
    (fun j hj hj' => absurd hj' (by simp [hiter] at hj; omega))

@[step]
theorem wider_spec (a b : Usize) :
    low.generic.edwards25519_msm.wider a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold low.generic.edwards25519_msm.wider
  split <;> simp only [WP.spec_ok] <;> scalar_tac

/-- `term_table` holds each odd multiple of `g` that the form's digits read. -/
@[step]
theorem term_table_spec (h : Runs) (point : Std.Array U64 16#usize) (digits : Std.Array I8 257#usize)
    (top : Usize) (g : EdG) (hg : Rep g point.val)
    (hz : ∀ j, top.val ≤ j → j < 257 → (digits.val[j]!).val = 0) :
    low.generic.edwards25519_msm.term_table point digits top ⦃ t =>
      ∀ j < 257, ∀ k < 8, 2 * k + 1 = (digits.val[j]!).val.natAbs → Rep (g ^ (2 * k + 1)) (t.val[k]!).val ⦄ := by
  unfold low.generic.edwards25519_msm.term_table
  have hdl : digits.val.length = 257 := digits.property
  have hodd : low.generic.edwards25519_msm.odd_multiples point ⦃ t =>
      ∀ j < 257, ∀ k < 8, 2 * k + 1 = (digits.val[j]!).val.natAbs → Rep (g ^ (2 * k + 1)) (t.val[k]!).val ⦄ :=
    WP.spec_mono (odd_multiples_spec h point g hg) (fun t ht _ _ k hk _ => ht k hk)
  split
  · rename_i htop
    step as ⟨d0, hd0⟩
    split
    · rename_i hone
      simp only [WP.spec_ok]
      intro j hj k hk hkd
      have hj0 : j = 0 := by
        by_contra hj0
        have := hz j (by simp [htop]; omega) hj
        omega
      subst hj0
      have : (digits.val[0]!).val = 1 := by rw [getElem!_pos digits.val 0 (by omega), ← hd0, hone]; rfl
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [Std.Array.repeat] using hg
    · exact hodd
  · exact hodd

/-- The points of the terms read so far, each to its scalar. -/
noncomputable def inputs (Ps : List EdG) (ts : List (Std.Array U64 16#usize × Std.Array U64 4#usize)) : EdG :=
  (List.zipWith (fun P (t : Std.Array U64 16#usize × Std.Array U64 4#usize) => P ^ wordsNat t.2.val) Ps ts).prod

theorem inputs_take_succ (Ps : List EdG) (ts : List (Std.Array U64 16#usize × Std.Array U64 4#usize)) (n : Nat)
    (hP : n < Ps.length) (ht : n < ts.length) :
    inputs (Ps.take (n + 1)) (ts.take (n + 1)) = inputs (Ps.take n) (ts.take n) * Ps[n] ^ wordsNat ts[n].2.val := by
  simp only [inputs, List.take_add_one, List.getElem?_eq_getElem hP, List.getElem?_eq_getElem ht, Option.toList_some]
  rw [List.zipWith_append (by simp; omega)]
  simp

theorem prefixes_pairs_append (gs : List EdG) (ts : List Term) (g : EdG) (t : Term) (hl : gs.length = ts.length) :
    Naf.prefixes (pairs (gs ++ [g]) (ts ++ [t])) 0 = Naf.prefixes (pairs gs ts) 0 * g ^ nafVal t.1.val := by
  simp only [Naf.prefixes, pairs]
  rw [List.zipWith_append hl]
  simp

theorem getElem!_append_lt {α : Type _} [Inhabited α] (l1 l2 : List α) (i : Nat) (h : i < l1.length) :
    (l1 ++ l2)[i]! = l1[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem getElem!_append_length {α : Type _} [Inhabited α] (l1 : List α) (x : α) :
    (l1 ++ [x])[l1.length]! = x := by
  rw [getElem!_pos _ _ (by simp)]; simp

/-- What the term loop keeps: the terms with a nonzero scalar, each with its
point, sum to the terms read so far, and no digit reaches `columns`. -/
def SumInv (Ps : List EdG) (terms : List (Std.Array U64 16#usize × Std.Array U64 4#usize)) (n : Nat)
    (columns : Usize) (tables : List Term) : Prop :=
  columns.val ≤ 257 ∧ tables.length ≤ n ∧
    ∃ gs : List EdG, gs.length = tables.length ∧ (∀ m < tables.length, TermOk gs[m]! tables[m]!) ∧
      (∀ m < tables.length, ∀ j, columns.val ≤ j → ((tables[m]!).1.val[j]!).val = 0) ∧
      Naf.prefixes (pairs gs tables) 0 = inputs (Ps.take n) (terms.take n)

theorem sum_loop_spec (h : Runs) (terms : Slice (Std.Array U64 16#usize × Std.Array U64 4#usize))
    (Ps : List EdG) (hl : Ps.length = terms.val.length)
    (hP : ∀ n < terms.val.length, Rep Ps[n]! (terms.val[n]!).1.val)
    (n : Nat) (hn : n ≤ terms.val.length) (columns : Usize) (tables : alloc.vec.Vec Term)
    (hinv : SumInv Ps terms.val n columns tables.val) :
    low.generic.edwards25519_msm.edwards25519_sum_loop ⟨terms, n⟩ columns tables ⦃ c ts =>
      SumInv Ps terms.val terms.val.length c ts.val ⦄ := by
  unfold low.generic.edwards25519_msm.edwards25519_sum_loop
  apply loop.spec_decr_nat (fun x => terms.val.length - x.1.i)
    (fun x => x.1.slice = terms ∧ x.1.i ≤ terms.val.length ∧ SumInv Ps terms.val x.1.i x.2.1 x.2.2.val)
  · rintro ⟨⟨s, k⟩, c, tb⟩ ⟨hs, hk, hinv⟩
    simp only at hs hk hinv ⊢
    subst hs
    unfold low.generic.edwards25519_msm.edwards25519_sum_loop.body
    step with slice_next_spec as ⟨o, it1, hsl, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hi1⟩ := ho
      simp only
      have hk' : k < s.val.length := hlt
      have hPk := hP k hk'
      rw [getElem!_pos s.val k hk'] at hPk
      rcases hpk : s.val[k] with ⟨pt, sc⟩
      rw [hpk] at hPk
      obtain ⟨hc, htl, gs, hgl, hok, hzc, hsum⟩ := hinv
      step with scalar_naf_spec sc (Std.Array.repeat 257#usize 0#i8)
        (fun x hx => by rw [Std.Array.repeat_val, List.mem_replicate] at hx; rw [hx.2]; rfl) as
        ⟨dg, hdd, hdv⟩
      step as ⟨top, htop, hz⟩
      step as ⟨c1, hc1⟩
      have hstep : inputs (Ps.take (k + 1)) (s.val.take (k + 1)) =
          inputs (Ps.take k) (s.val.take k) * Ps[k]! ^ nafVal dg.val := by
        rw [inputs_take_succ Ps s.val k (by omega) hk', hpk, getElem!_pos Ps k (by omega)]
        simp [hdv]
      split
      · rename_i hne
        have hne' : top.val ≠ 0 := by simpa using hne
        step with term_table_spec h pt dg top Ps[k]! hPk hz as ⟨tab, htab⟩
        have hlen : tb.val.length < Usize.max := by
          have : s.val.length ≤ Usize.max := s.property
          omega
        step as ⟨tb1, htb1⟩
        refine ⟨by rw [hsl], by omega, ⟨by omega, by rw [htb1]; simp; omega, gs ++ [Ps[k]!], ?_, ?_, ?_, ?_⟩, by omega⟩
        · rw [htb1]; simp [hgl]
        · intro m hm
          rw [htb1] at hm ⊢
          simp only [List.length_append, List.length_singleton] at hm
          rcases Nat.lt_or_ge m tb.val.length with hm' | hm'
          · rw [getElem!_append_lt _ _ _ (by omega), getElem!_append_lt _ _ _ hm']
            exact hok m hm'
          · obtain rfl : m = tb.val.length := by omega
            rw [← hgl, getElem!_append_length, hgl, getElem!_append_length]
            exact fun j hj => ⟨hdd j, htab j hj⟩
        · intro m hm j hj
          rw [htb1] at hm ⊢
          simp only [List.length_append, List.length_singleton] at hm
          rcases Nat.lt_or_ge m tb.val.length with hm' | hm'
          · rw [getElem!_append_lt _ _ _ hm']
            exact hzc m hm' j (by omega)
          · obtain rfl : m = tb.val.length := by omega
            rw [getElem!_append_length]
            by_cases hj257 : j < 257
            · exact hz j (by omega) hj257
            · have hdl : dg.val.length = 257 := dg.property
              show (dg.val[j]!).val = 0
              rw [getElem!_neg _ _ (by omega)]; rfl
        · rw [hi1, htb1, prefixes_pairs_append gs tb.val _ _ hgl, hsum, hstep]
      · rename_i hz0
        have ht0 : top.val = 0 := by simpa using hz0
        simp only [WP.spec_ok]
        refine ⟨by rw [hsl], by omega, ⟨by omega, by omega, gs, hgl, hok, ?_, ?_⟩, by omega⟩
        · intro m hm j hj
          exact hzc m hm j (by omega)
        · have hdl : dg.val.length = 257 := dg.property
          have h0 : nafVal dg.val = 0 := by
            apply nafVal_eq_zero
            intro x hx
            obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
            rw [getElem_eq_getElem! _ _ hm]
            exact hz m (by omega) (by omega)
          rw [hi1, hstep, h0, zpow_zero, mul_one, hsum]
    · obtain ⟨rfl, -⟩ := ho
      simp only [WP.spec_ok]
      have hk' : k = s.val.length := by omega
      rw [← hk']
      exact hinv
  · exact ⟨rfl, hn, hinv⟩

/-- `edwards25519_sum` writes each point times its scalar, summed, in extended
coordinates, for points of the group. -/
theorem sum_spec (h : Runs) (terms : Slice (Std.Array U64 16#usize × Std.Array U64 4#usize))
    (Ps : List EdG) (hl : Ps.length = terms.val.length)
    (hP : ∀ n < terms.val.length, Rep Ps[n]! (terms.val[n]!).1.val) :
    low.generic.edwards25519_msm.edwards25519_sum terms ⦃ r => Rep (inputs Ps terms.val) r.val ⦄ := by
  unfold low.generic.edwards25519_msm.edwards25519_sum
  rw [show SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter terms = ok ⟨terms, 0⟩ from rfl,
    bind_ok]
  step with sum_loop_spec h terms Ps hl hP 0 (by omega) 0#usize (alloc.vec.Vec.new _)
    ⟨by simp, by simp, [], rfl, by simp, by simp, by simp [Naf.prefixes, pairs, inputs]⟩ as ⟨c, tb, hinv⟩
  obtain ⟨hc, -, gs, hgl, hok, hzc, hsum⟩ := hinv
  rw [List.take_of_length_le (by omega), List.take_of_length_le (le_refl _)] at hsum
  have hd : (alloc.vec.Vec.deref tb).val = tb.val := by simp [alloc.vec.Vec.deref]
  apply WP.spec_mono (sum_columns_spec h (alloc.vec.Vec.deref tb) c hc gs (by rw [hd]; exact hgl)
    (by rw [hd]; exact hok) (by rw [hd]; exact hzc))
  intro r hr
  rw [← hsum, ← hd]
  exact hr

-- BEGIN mux
/-! ## x86_64's dispatch

`admin/prove` writes the aarch64 proof from this file by renaming the target,
the point routines included, and dropping this section, since aarch64 runs
the loop on every CPU. -/

/-- Ed25519 verification's multi-scalar multiplication runs rind's Straus loop
over s2n-bignum's point routines where `HaveAvx2::check_ed25519_verify`
finds none. The check reads no input. -/
def MsmS2n : Prop :=
  low.x86_64.cpu.HaveAvx2.check_ed25519_verify = ok none

/-- `low::x86_64::adx_mux::edwards25519_msm` writes what `msm_point_spec`
says, where the CPU runs the Straus loop. -/
theorem msm_spec (h : Runs) (hm : MsmS2n) (res : Std.Array U64 12#usize) (base : Std.Array U64 4#usize)
    (scalars : Std.Array (Std.Array U64 4#usize) 2#usize) (points : Std.Array (Std.Array U64 16#usize) 2#usize)
    (P₀ P₁ : EdPoint) (hP₀ : edOnCurve P₀) (hP₁ : edOnCurve P₁)
    (h₀ : ExProjective P₀ (points.val[0]!).val) (h₁ : ExProjective P₁ (points.val[1]!).val) :
    low.x86_64.adx_mux.edwards25519_msm res base scalars points ⦃ r =>
      Projective (edMul (edMul (edPow edB (wordsNat base.val)) (edPow P₀ (wordsNat (scalars.val[0]!).val)))
        (edPow P₁ (wordsNat (scalars.val[1]!).val))) r.val ⦄ := by
  have hg := msm_point_spec h res base scalars points P₀ P₁ hP₀ hP₁ h₀ h₁
  unfold low.x86_64.adx_mux.edwards25519_msm
  rw [hm]
  simp only [bind_ok]
  exact hg
-- END mux

end Msm

end rind.x86_64
