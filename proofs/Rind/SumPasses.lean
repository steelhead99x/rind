module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# The public sums' pass loop

Aeneas's model of `Iterator` lacks the `map`, `peekable`, `size_hint`,
`by_ref`, and `take` that `sum_passes` calls on the iterator it takes
generically, so the translation leaves it opaque and this file models it by
hand, quoting its Rust, which `admin/prove` checks against the source. Each
target's `FunsExternal` instantiates the model with the translated
`SumPass` instance and the caller's iterator, so each group's proof reaches
its translated `term`, `carry`, and `pass`.

A sum of at most two terms allocates no pass buffer. `size_hint` and
`with_capacity` only size the scratch, so the model leaves them out, and the
`extend`s after `clear` build each pass's terms afresh.
`extend` draws from `take` until it has `SUM_PASS` terms or the iterator runs
out, as `Ops.take` does; whether it calls `next` or folds, it draws the same
items, since the callers' iterators draw nothing else.

```rust
pub(crate) const SUM_PASS: usize = 128;

pub(crate) trait SumPass {
    /// The points summed.
    type Point;
    /// Their scalars.
    type Scalar;
    /// A point and its scalar, as a pass reads them.
    type Term;
    /// A pass's sum.
    type Sum;

    /// The term for `scalar * point`.
    fn term(point: &Self::Point, scalar: &Self::Scalar) -> Self::Term;

    /// The term of scalar one that carries `sum` into the next pass, if any.
    fn carry(sum: &Self::Sum) -> Option<Self::Term>;

    /// The sum of each term's scalar times its point, for a whole input of at
    /// most two terms.
    fn few(terms: &[Self::Term]) -> Self::Sum;

    /// The sum of each term's scalar times its point, for a pass of a longer
    /// input.
    fn pass(terms: &[Self::Term]) -> Self::Sum;
}

pub(crate) fn sum_passes<'a, S: SumPass>(
    terms: impl Iterator<Item = (&'a S::Point, &'a S::Scalar)>,
) -> S::Sum
where
    S::Point: 'a,
    S::Scalar: 'a,
{
    let mut terms = terms
        .map(|(point, scalar)| S::term(point, scalar))
        .peekable();
    let Some(first) = terms.next() else {
        return S::few(&[]);
    };
    let Some(second) = terms.next() else {
        return S::few(&[first]);
    };
    if terms.peek().is_none() {
        return S::few(&[first, second]);
    }
    let size = terms.size_hint().0.saturating_add(2).min(SUM_PASS);
    let mut pass = Vec::with_capacity(size.saturating_add(1));
    pass.extend([first, second]);
    pass.extend(terms.by_ref().take(SUM_PASS - 2));
    loop {
        let sum = S::pass(&pass);
        if terms.peek().is_none() {
            return sum;
        }
        pass.clear();
        pass.extend(S::carry(&sum));
        pass.extend(terms.by_ref().take(SUM_PASS));
    }
}

```
-/

namespace rind.publicSum

/-- A group's translated `SumPass` instance, with its caller's iterator's
`next`. -/
structure Ops (I P Sc T S : Type _) where
  next : I → Result (Option (P × Sc) × I)
  term : P → Sc → Result T
  carry : S → Result (Option T)
  few : Slice T → Result S
  pass : Slice T → Result S

/-- `Peekable<Map<I, _>>`: the term `peek` drew and kept, if any, and the
caller's iterator. -/
structure Terms (I T : Type _) where
  peeked : Option (Option T)
  iter : I

section
variable {I P Sc T S : Type _}

/-- `Map::next`: the term for the iterator's next point and scalar. -/
def Ops.mapNext (op : Ops I P Sc T S) (it : I) : Result (Option T × I) := do
  let (o, it) ← op.next it
  match o with
  | none => ok (none, it)
  | some (p, s) => do
    let t ← op.term p s
    ok (some t, it)

/-- `Peekable::next`: the kept term, or else the next one. -/
def Ops.termsNext (op : Ops I P Sc T S) (ts : Terms I T) : Result (Option T × Terms I T) :=
  match ts.peeked with
  | some o => ok (o, { ts with peeked := none })
  | none => do
    let (o, it) ← op.mapNext ts.iter
    ok (o, { peeked := none, iter := it })

/-- `Peekable::peek`: the kept term, or else the next one, which it keeps. -/
def Ops.peek (op : Ops I P Sc T S) (ts : Terms I T) : Result (Option T × Terms I T) :=
  match ts.peeked with
  | some o => ok (o, ts)
  | none => do
    let (o, it) ← op.mapNext ts.iter
    ok (o, { peeked := some o, iter := it })

/-- `pass.extend(terms.by_ref().take(n))`'s terms: `Take` draws at most `n`,
and `extend` stops at the first `None`. -/
def Ops.take (op : Ops I P Sc T S) : Nat → Terms I T → Result (List T × Terms I T)
  | 0, ts => ok ([], ts)
  | n + 1, ts => do
    let (o, ts) ← op.termsNext ts
    match o with
    | none => ok ([], ts)
    | some t => do
      let (rest, ts) ← op.take n ts
      ok (t :: rest, ts)

/-- `SUM_PASS`. -/
def sumPass : Nat := 128

theorem sumPass_le_max : sumPass + 1 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [sumPass, U32.max_eq, U64.max_eq]

/-- The loop from a pass's `terms`: each pass after it sums the last one's
carry and at most `SUM_PASS` more terms, until `peek` finds none left. -/
def Ops.passes (op : Ops I P Sc T S) (ts : Terms I T) (terms : List T) : Result S :=
  if h : terms.length ≤ Usize.max then do
    let total ← op.pass (Slice.from terms h)
    let (o, ts) ← op.peek ts
    match o with
    | none => ok total
    | some _ => do
      let carry ← op.carry total
      let (items, ts) ← op.take sumPass ts
      op.passes ts (carry.toList ++ items)
  else fail .panic
partial_fixpoint

/-- `sum_passes`: `few` for at most two terms, and otherwise a first pass of
at most `SUM_PASS` terms, then the loop. -/
def Ops.sumPasses (op : Ops I P Sc T S) (it : I) : Result S := do
  let (o₁, ts) ← op.termsNext { peeked := none, iter := it }
  match o₁ with
  | none => op.few (Slice.from [] (by simp))
  | some a => do
    let (o₂, ts) ← op.termsNext ts
    match o₂ with
    | none => op.few (Slice.from [a] (by have := sumPass_le_max; simp [sumPass] at this ⊢; omega))
    | some b => do
      let (o₃, ts) ← op.peek ts
      match o₃ with
      | none => op.few (Slice.from [a, b] (by have := sumPass_le_max; simp [sumPass] at this ⊢; omega))
      | some _ => do
        let (items, ts) ← op.take (sumPass - 2) ts
        op.passes ts ([a, b] ++ items)

/-- `next` yields `xs` from `it` in order, then `None`, leaving the iterator as
it was. -/
inductive Yields {X : Type _} (next : I → Result (Option X × I)) : I → List X → Prop
  | nil {it : I} : next it = ok (none, it) → Yields next it []
  | cons {it it' : I} {x : X} {xs : List X} :
      next it = ok (some x, it') → Yields next it' xs → Yields next it (x :: xs)

/-! ## Correctness

Given what each item, term, and sum stands for in a monoid, a
sum of the passes stands for the sum of what the items do, when `term` maps
an item to a term standing for the same, `carry` gives terms summing to what
its sum stands for, and `pass` sums its terms. -/

variable {G : Type _}

/-- What the terms left stand for: the kept one's, if `peek` drew one, then
those of the items the iterator has left. -/
def Ops.Left (op : Ops I P Sc T S) (ItemRep : P × Sc → G → Prop) (TermRep : T → G → Prop)
    (ts : Terms I T) (gs : List G) : Prop :=
  match ts.peeked with
  | none => ∃ xs, Yields op.next ts.iter xs ∧ List.Forall₂ ItemRep xs gs
  | some none => False
  | some (some t) => ∃ g gs', gs = g :: gs' ∧ TermRep t g ∧
      ∃ xs, Yields op.next ts.iter xs ∧ List.Forall₂ ItemRep xs gs'

variable (op : Ops I P Sc T S) (ItemRep : P × Sc → G → Prop) (TermRep : T → G → Prop)
  (SumRep : S → G → Prop)

theorem Ops.mapNext_spec (hterm : ∀ p s g, ItemRep (p, s) g → op.term p s ⦃ t => TermRep t g ⦄)
    (it : I) (xs : List (P × Sc)) (gs : List G) (hy : Yields op.next it xs)
    (hxs : List.Forall₂ ItemRep xs gs) :
    op.mapNext it ⦃ (o, it') =>
      match o with
      | none => gs = [] ∧ ∃ xs, Yields op.next it' xs ∧ List.Forall₂ ItemRep xs []
      | some t => ∃ g gs', gs = g :: gs' ∧ TermRep t g ∧
          ∃ xs, Yields op.next it' xs ∧ List.Forall₂ ItemRep xs gs' ⦄ := by
  unfold Ops.mapNext
  cases hy with
  | nil h =>
    cases hxs
    rw [h]
    simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨trivial, [], Yields.nil h, List.Forall₂.nil⟩
  | cons h hy' =>
    rename_i it' x xs'
    obtain ⟨p, s⟩ := x
    cases hxs with
    | cons hx hxs' =>
      rename_i g gs'
      rw [h]
      simp only [bind_ok, uncurry_apply_pair]
      apply WP.spec_bind (hterm p s g hx)
      intro t ht
      simp only [WP.spec_ok, uncurry_apply_pair]
      exact ⟨g, gs', rfl, ht, xs', hy', hxs'⟩

theorem Ops.termsNext_spec (hterm : ∀ p s g, ItemRep (p, s) g → op.term p s ⦃ t => TermRep t g ⦄)
    (ts : Terms I T) (gs : List G) (hl : op.Left ItemRep TermRep ts gs) :
    op.termsNext ts ⦃ (o, ts') =>
      match o with
      | none => gs = [] ∧ op.Left ItemRep TermRep ts' []
      | some t => ∃ g gs', gs = g :: gs' ∧ TermRep t g ∧ op.Left ItemRep TermRep ts' gs' ⦄ := by
  rcases ts with ⟨peeked, it⟩
  unfold Ops.termsNext
  unfold Ops.Left at hl
  cases peeked with
  | none =>
    obtain ⟨xs, hy, hxs⟩ := hl
    apply WP.spec_bind (op.mapNext_spec ItemRep TermRep hterm it xs gs hy hxs)
    rintro ⟨o, it'⟩ h
    simp only [uncurry_apply_pair, WP.spec_ok] at h ⊢
    cases o with
    | none => exact ⟨h.1, h.2⟩
    | some t => exact h
  | some o =>
    cases o with
    | none => exact hl.elim
    | some t =>
      obtain ⟨g, gs', rfl, ht, xs, hy, hxs⟩ := hl
      simp only [WP.spec_ok, uncurry_apply_pair]
      exact ⟨g, gs', rfl, ht, xs, hy, hxs⟩

theorem Ops.take_spec (hterm : ∀ p s g, ItemRep (p, s) g → op.term p s ⦃ t => TermRep t g ⦄)
    (n : Nat) (ts : Terms I T) (gs : List G) (hl : op.Left ItemRep TermRep ts gs) :
    op.take n ts ⦃ (items, ts') => ∃ gs₁ gs₂, gs = gs₁ ++ gs₂ ∧ List.Forall₂ TermRep items gs₁ ∧
      gs₁.length = min n gs.length ∧ op.Left ItemRep TermRep ts' gs₂ ⦄ := by
  induction n generalizing ts gs with
  | zero =>
    unfold Ops.take
    simp only [WP.spec_ok, uncurry_apply_pair]
    exact ⟨[], gs, rfl, List.Forall₂.nil, by simp, hl⟩
  | succ n ih =>
    unfold Ops.take
    apply WP.spec_bind (op.termsNext_spec ItemRep TermRep hterm ts gs hl)
    rintro ⟨o, ts'⟩ h
    simp only [uncurry_apply_pair] at h ⊢
    cases o with
    | none =>
      obtain ⟨rfl, hl'⟩ := h
      simp only [WP.spec_ok, uncurry_apply_pair]
      exact ⟨[], [], rfl, List.Forall₂.nil, by simp, hl'⟩
    | some t =>
      obtain ⟨g, gs', rfl, ht, hl'⟩ := h
      apply WP.spec_bind (ih ts' gs' hl')
      rintro ⟨rest, ts''⟩ h
      simp only [uncurry_apply_pair] at h
      obtain ⟨gs₁, gs₂, rfl, hr, hlen, hl''⟩ := h
      simp only [WP.spec_ok, uncurry_apply_pair]
      refine ⟨g :: gs₁, gs₂, rfl, List.Forall₂.cons ht hr, ?_, hl''⟩
      simp only [List.length_cons, List.length_append] at hlen ⊢
      omega

theorem Ops.peek_spec (hterm : ∀ p s g, ItemRep (p, s) g → op.term p s ⦃ t => TermRep t g ⦄)
    (ts : Terms I T) (gs : List G) (hl : op.Left ItemRep TermRep ts gs) :
    op.peek ts ⦃ (o, ts') =>
      match o with
      | none => gs = []
      | some _ => gs ≠ [] ∧ op.Left ItemRep TermRep ts' gs ⦄ := by
  rcases ts with ⟨peeked, it⟩
  unfold Ops.peek
  unfold Ops.Left at hl
  cases peeked with
  | none =>
    obtain ⟨xs, hy, hxs⟩ := hl
    apply WP.spec_bind (op.mapNext_spec ItemRep TermRep hterm it xs gs hy hxs)
    rintro ⟨o, it'⟩ h
    simp only [uncurry_apply_pair, WP.spec_ok] at h ⊢
    cases o with
    | none => exact h.1
    | some t =>
      obtain ⟨g, gs', rfl, ht, h'⟩ := h
      exact ⟨List.cons_ne_nil _ _, g, gs', rfl, ht, h'⟩
  | some o =>
    cases o with
    | none => exact hl.elim
    | some t =>
      obtain ⟨g, gs', rfl, ht, h'⟩ := hl
      simp only [WP.spec_ok, uncurry_apply_pair]
      exact ⟨List.cons_ne_nil _ _, g, gs', rfl, ht, h'⟩

variable [AddMonoid G]

theorem Ops.passes_spec (hterm : ∀ p s g, ItemRep (p, s) g → op.term p s ⦃ t => TermRep t g ⦄)
    (hcarry : ∀ s g, SumRep s g → op.carry s ⦃ c => ∃ gs, List.Forall₂ TermRep c.toList gs ∧ gs.sum = g ⦄)
    (hpass : ∀ (ts : Slice T) (gs : List G), ts.val.length ≤ sumPass + 1 →
      List.Forall₂ TermRep ts.val gs → op.pass ts ⦃ r => SumRep r gs.sum ⦄)
    (n : Nat) (ts : Terms I T) (terms : List T) (gt gs : List G) (hn : gs.length = n)
    (hlen : terms.length ≤ sumPass + 1) (ht : List.Forall₂ TermRep terms gt)
    (hl : op.Left ItemRep TermRep ts gs) :
    op.passes ts terms ⦃ r => SumRep r (gt.sum + gs.sum) ⦄ := by
  induction n using Nat.strong_induction_on generalizing ts terms gt gs with
  | _ n ih =>
  rw [Ops.passes.eq_def]
  have hmax : terms.length ≤ Usize.max := le_trans hlen sumPass_le_max
  split
  case isFalse h => exact absurd hmax h
  case isTrue =>
    apply WP.spec_bind (hpass (Slice.from terms hmax) gt (by simpa using hlen) (by simpa using ht))
    intro total htotal
    apply WP.spec_bind (op.peek_spec ItemRep TermRep hterm ts gs hl)
    rintro ⟨o, ts'⟩ h
    simp only [uncurry_apply_pair] at h ⊢
    cases o with
    | none =>
      subst h
      simpa [WP.spec_ok] using htotal
    | some _ =>
      obtain ⟨hne, hl'⟩ := h
      apply WP.spec_bind (hcarry total gt.sum htotal)
      rintro c ⟨cs, hcs, hcsum⟩
      apply WP.spec_bind (op.take_spec ItemRep TermRep hterm sumPass ts' gs hl')
      rintro ⟨items, ts''⟩ h
      simp only [uncurry_apply_pair] at h ⊢
      obtain ⟨gs₁, gs₂, rfl, hitems, hlen₁, hl''⟩ := h
      have hlt : gs₂.length < n := by
        have h0 : (gs₁ ++ gs₂).length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
        have hpos : gs₁.length ≠ 0 := by
          rw [hlen₁]
          simp only [sumPass]
          omega
        simp only [List.length_append] at hn
        omega
      have hlen' : (c.toList ++ items).length ≤ sumPass + 1 := by
        have h1 := hitems.length_eq
        have h2 : c.toList.length ≤ 1 := by
          cases c <;> simp only [Option.toList, List.length_nil, List.length_cons] <;> omega
        simp only [List.length_append]
        omega
      have := ih gs₂.length hlt ts'' (c.toList ++ items) (cs ++ gs₁) gs₂ rfl hlen'
        (List.rel_append hcs hitems) hl''
      simpa [List.sum_append, hcsum, add_assoc] using this

/-- `sum_passes` over the items `it` yields sums what they stand for. -/
theorem Ops.sumPasses_spec (hterm : ∀ p s g, ItemRep (p, s) g → op.term p s ⦃ t => TermRep t g ⦄)
    (hcarry : ∀ s g, SumRep s g → op.carry s ⦃ c => ∃ gs, List.Forall₂ TermRep c.toList gs ∧ gs.sum = g ⦄)
    (hfew : ∀ (ts : Slice T) (gs : List G), ts.val.length ≤ 2 →
      List.Forall₂ TermRep ts.val gs → op.few ts ⦃ r => SumRep r gs.sum ⦄)
    (hpass : ∀ (ts : Slice T) (gs : List G), ts.val.length ≤ sumPass + 1 →
      List.Forall₂ TermRep ts.val gs → op.pass ts ⦃ r => SumRep r gs.sum ⦄)
    (it : I) (xs : List (P × Sc)) (gs : List G) (hy : Yields op.next it xs)
    (hxs : List.Forall₂ ItemRep xs gs) :
    op.sumPasses it ⦃ r => SumRep r gs.sum ⦄ := by
  unfold Ops.sumPasses
  apply WP.spec_bind (op.termsNext_spec ItemRep TermRep hterm { peeked := none, iter := it } gs ⟨xs, hy, hxs⟩)
  rintro ⟨o₁, ts₁⟩ h₁
  simp only [uncurry_apply_pair] at h₁ ⊢
  cases o₁ with
  | none =>
    obtain ⟨rfl, -⟩ := h₁
    exact hfew _ [] (by simp) (by simp)
  | some a =>
    obtain ⟨ga, gs₁, rfl, ha, hl₁⟩ := h₁
    apply WP.spec_bind (op.termsNext_spec ItemRep TermRep hterm ts₁ gs₁ hl₁)
    rintro ⟨o₂, ts₂⟩ h₂
    simp only [uncurry_apply_pair] at h₂ ⊢
    cases o₂ with
    | none =>
      obtain ⟨rfl, -⟩ := h₂
      simpa using hfew _ [ga] (by simp) (by simpa using ha)
    | some b =>
      obtain ⟨gb, gs₂, rfl, hb, hl₂⟩ := h₂
      apply WP.spec_bind (op.peek_spec ItemRep TermRep hterm ts₂ gs₂ hl₂)
      rintro ⟨o₃, ts₃⟩ h₃
      simp only [uncurry_apply_pair] at h₃ ⊢
      cases o₃ with
      | none =>
        subst h₃
        simpa using hfew _ [ga, gb] (by simp) (by simpa using ⟨ha, hb⟩)
      | some _ =>
        obtain ⟨-, hl₃⟩ := h₃
        apply WP.spec_bind (op.take_spec ItemRep TermRep hterm (sumPass - 2) ts₃ gs₂ hl₃)
        rintro ⟨items, ts₄⟩ h₄
        simp only [uncurry_apply_pair] at h₄ ⊢
        obtain ⟨gs₃, gs₄, rfl, hitems, hlen, hl₄⟩ := h₄
        have hlen' : ([a, b] ++ items).length ≤ sumPass + 1 := by
          have := hitems.length_eq
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
          simp only [sumPass] at hlen ⊢
          omega
        have := op.passes_spec ItemRep TermRep SumRep hterm hcarry hpass gs₄.length ts₄ ([a, b] ++ items)
          ([ga, gb] ++ gs₃) gs₄ rfl hlen' (List.rel_append (by simpa using ⟨ha, hb⟩) hitems) hl₄
        simpa [List.sum_append, add_assoc] using this

/-! ## Items standing for products

Each group's items stand for a point times its scalar, for some point the
item holds. -/

theorem forall₂_of_zipWith {α β γ : Type _} [Inhabited α] [Inhabited β] (R : α → β → Prop)
    (f : α → β → γ) (Xs : List α) (ts : List β) (hl : Xs.length = ts.length)
    (hR : ∀ n < ts.length, R Xs[n]! ts[n]!) :
    List.Forall₂ (fun t g => ∃ X, R X t ∧ g = f X t) ts (List.zipWith f Xs ts) := by
  induction ts generalizing Xs with
  | nil =>
    cases Xs with
    | nil => exact List.Forall₂.nil
    | cons _ _ => simp at hl
  | cons t ts ih =>
    cases Xs with
    | nil => simp at hl
    | cons X Xs =>
      simp only [List.zipWith_cons_cons]
      refine List.Forall₂.cons ⟨X, by simpa using hR 0 (by simp), rfl⟩ (ih Xs (by simpa using hl) ?_)
      intro n hn
      simpa using hR (n + 1) (by simp; omega)

theorem zipWith_of_forall₂ {α β γ : Type _} [Inhabited α] [Inhabited β] (R : α → β → Prop)
    (f : α → β → γ) (ts : List β) (gs : List γ)
    (h : List.Forall₂ (fun t g => ∃ X, R X t ∧ g = f X t) ts gs) :
    ∃ Xs : List α, Xs.length = ts.length ∧ (∀ n < ts.length, R Xs[n]! ts[n]!) ∧
      gs = List.zipWith f Xs ts := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons hx _ ih =>
    rename_i t g ts gs
    obtain ⟨X, hX, rfl⟩ := hx
    obtain ⟨Xs, hl, hR, rfl⟩ := ih
    refine ⟨X :: Xs, by simp [hl], ?_, rfl⟩
    intro n hn
    cases n with
    | zero => simpa using hX
    | succ n => simpa using hR n (by simpa using hn)

end

end rind.publicSum
