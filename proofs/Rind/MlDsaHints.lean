module
public import Rind.MlDsaCoding
@[expose] public section

/-!
# FIPS 204's hint unpacking, in closed form

`HintBitUnpack` (Algorithm 21) runs nested loops with early returns. These
lemmas state what it returns: `hintBitUnpack_some` the hints, polynomial `i`
with a 1 at each index its slice of the encoding lists (`hintVec`), when the
encoding is well formed (`HintsOk`), and `hintBitUnpack_none` nothing
otherwise.
-/

open VG.Spec.MlDsa

namespace rind.spec.mldsa

/-- A `for` loop over `List.range' a m`, in `Id`, keeps an invariant `I` from
index to index, and each early stop, and the end, meets `Q`. -/
theorem forIn_inv {σ : Type} (f : ℕ → σ → Id (ForInStep σ)) (I : ℕ → σ → Prop) (Q : σ → Prop) :
    ∀ (m a : ℕ) (s : σ), I a s →
    (∀ i s, a ≤ i → i < a + m → I i s →
      (∀ s', f i s = .yield s' → I (i + 1) s') ∧ (∀ s', f i s = .done s' → Q s')) →
    (∀ s, I (a + m) s → Q s) →
    Q (Id.run (forIn (List.range' a m) s f))
  | 0, a, s, hI, _, hend => by simpa using hend s (by simpa using hI)
  | m + 1, a, s, hI, hstep, hend => by
    rw [List.range'_succ, List.forIn_cons]
    obtain ⟨hy, hd⟩ := hstep a s le_rfl (by omega) hI
    cases h : f a s with
    | done s' => exact hd s' h
    | yield s' =>
      have := forIn_inv f I Q m (a + 1) s' (hy s' h)
        (fun i s h1 h2 => hstep i s (by omega) (by omega))
        (fun s hs => hend s (by rw [show a + (m + 1) = a + 1 + m by omega]; exact hs))
      exact this

/-- The count byte of polynomial `i`: how many hints polynomials `0` to `i` hold. -/
def hcnt (y : List Byte) (ω i : ℕ) : ℕ := (y.getD (ω + i) 0).toNat

/-- Where polynomial `i`'s indices start: the previous count, or 0. -/
def hprev (y : List Byte) (ω : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => hcnt y ω i

/-- The indices `y` lists from position `a` to before `b` include `j`. -/
def lists (y : List Byte) (a b j : ℕ) : Bool :=
  (List.range' a (b - a)).any fun t => (y.getD t 0).toNat == j

/-- Polynomial `i` of the hints `y` encodes: a 1 at each index its slice lists. -/
def hintVec (y : List Byte) (ω i : ℕ) : Vector Bool n :=
  Vector.ofFn fun j => lists y (hprev y ω i) (hcnt y ω i) j.val

/-- The counts of polynomials `0` to `i` never fall or pass `ω`. -/
def CountsOk (y : List Byte) (ω i : ℕ) : Prop := hprev y ω i ≤ hcnt y ω i ∧ hcnt y ω i ≤ ω

/-- Polynomial `i`'s indices strictly increase. -/
def Increasing (y : List Byte) (ω i : ℕ) : Prop :=
  ∀ t, hprev y ω i < t → t < hcnt y ω i → (y.getD (t - 1) 0).toNat < (y.getD t 0).toNat

/-- `y` is an encoding `HintBitUnpack` accepts: no count falls or passes `ω`,
each polynomial's indices strictly increase, and the padding is zero. -/
def HintsOk (y : List Byte) (ω k : ℕ) : Prop :=
  (∀ i < k, CountsOk y ω i ∧ Increasing y ω i) ∧ ∀ t, hprev y ω k ≤ t → t < ω → y.getD t 0 = 0

/-! ## The hints, as the loops fill them -/

/-- `forIn_inv`, followed by `g`. -/
theorem forIn_inv_bind {σ β : Type} (f : ℕ → σ → Id (ForInStep σ)) (g : σ → Id β)
    (I : ℕ → σ → Prop) (Q : σ → Prop) (P : β → Prop) (m a : ℕ) (s : σ) (hI : I a s)
    (hstep : ∀ i s, a ≤ i → i < a + m → I i s →
      (∀ s', f i s = .yield s' → I (i + 1) s') ∧ (∀ s', f i s = .done s' → Q s'))
    (hend : ∀ s, I (a + m) s → Q s) (hg : ∀ s, Q s → P (Id.run (g s))) :
    P (Id.run (forIn (List.range' a m) s f >>= g)) :=
  hg _ (forIn_inv f I Q m a s hI hstep hend)

/-- Polynomial `i` of the hints so far, holding the indices from `a` to before `b`. -/
def partialVec (y : List Byte) (a b : ℕ) : Vector Bool n := Vector.ofFn fun j => lists y a b j.val

/-- The hints, with polynomials before `a` done and `a` holding `cur`. -/
def hfill (y : List Byte) (ω k a : ℕ) (cur : Vector Bool n) : List (Vector Bool n) :=
  (List.range k).map fun i => if i < a then hintVec y ω i else if i = a then cur else Vector.replicate n false

theorem toArray_getD (y : List Byte) (i : ℕ) : y.toArray.getD i 0 = y.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem arr_getD {α : Type} (h : Array α) (i : ℕ) (d : α) : h.getD i d = h.toList.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem arr_set!_toList {α : Type} (h : Array α) (i : ℕ) (v : α) : (h.set! i v).toList = h.toList.set i v := by
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]

theorem hfill_set (y : List Byte) (ω k i : ℕ) (cur v : Vector Bool n) :
    (hfill y ω k i cur).set i v = hfill y ω k i v := by
  unfold hfill
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases hj : i = j
  · subst hj; simp
  · simp [hj, Ne.symm hj]

theorem hfill_getD (y : List Byte) (ω k i : ℕ) (hi : i < k) (cur d : Vector Bool n) :
    (hfill y ω k i cur).getD i d = cur := by
  unfold hfill
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem hfill_next (y : List Byte) (ω k i : ℕ) :
    hfill y ω k i (hintVec y ω i) = hfill y ω k (i + 1) (Vector.replicate n false) := by
  unfold hfill
  refine List.map_congr_left fun j _ => ?_
  by_cases h1 : j < i
  · simp [h1, show j < i + 1 by omega]
  · by_cases h2 : j = i
    · subst h2; simp
    · simp [h1, h2, show ¬ j < i + 1 by omega]

theorem hfill_end (y : List Byte) (ω k : ℕ) :
    hfill y ω k k (Vector.replicate n false) = (List.range k).map (hintVec y ω) := by
  unfold hfill
  refine List.map_congr_left fun j hj => ?_
  simp [List.mem_range.1 hj]

theorem hfill_zero (y : List Byte) (ω k : ℕ) :
    (Array.replicate k (Vector.replicate n false)).toList = hfill y ω k 0 (Vector.replicate n false) := by
  unfold hfill
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [Array.toList_replicate, List.getElem_replicate, List.getElem_map, List.getElem_range]
  by_cases hj : j = 0 <;> simp [hj]

theorem partialVec_self (y : List Byte) (a : ℕ) : partialVec y a a = Vector.replicate n false := by
  ext j hj
  simp [partialVec, lists]

theorem partialVec_succ (y : List Byte) (a b : ℕ) (hab : a ≤ b) :
    (partialVec y a b).set! (y.getD b 0).toNat true = partialVec y a (b + 1) := by
  ext j hj
  rw [Vector.getElem_set! hj]
  simp only [partialVec, Vector.getElem_ofFn, lists, show b + 1 - a = (b - a) + 1 by omega,
    List.range'_concat, List.any_append, show a + 1 * (b - a) = b by omega]
  rw [Bool.or_comm]
  simp [Bool.beq_eq_decide_eq]

/-- `HintBitUnpack`'s loop state: an early return, the hints, and the index. -/
abbrev HSt := Option (Option (List (Vector Bool n))) × Array (Vector Bool n) × ℕ

/-- Before polynomial `a`: no return, the index at its start, and every
polynomial before it checked and filled. -/
def OuterI (y : List Byte) (ω k a : ℕ) (s : HSt) : Prop :=
  s.1 = none ∧ s.2.2 = hprev y ω a ∧ s.2.1.toList = hfill y ω k a (Vector.replicate n false) ∧
    ∀ i < a, CountsOk y ω i ∧ Increasing y ω i

/-- After the polynomials: all checked and filled, or a return of `none` for a
polynomial that fails its checks. -/
def OuterQ (y : List Byte) (ω k : ℕ) (s : HSt) : Prop :=
  (s.1 = none ∧ s.2.2 = hprev y ω k ∧ s.2.1.toList = (List.range k).map (hintVec y ω) ∧
    ∀ i < k, CountsOk y ω i ∧ Increasing y ω i) ∨
  (s.1 = some none ∧ ¬ ∀ i < k, CountsOk y ω i ∧ Increasing y ω i)

/-- `t` indices into polynomial `i`: those read, increasing, and set. -/
def InnerI (y : List Byte) (ω k i t : ℕ) (s : HSt) : Prop :=
  s.1 = none ∧ s.2.2 = hprev y ω i + t ∧
    s.2.1.toList = hfill y ω k i (partialVec y (hprev y ω i) (hprev y ω i + t)) ∧
    ∀ u, hprev y ω i < u → u < hprev y ω i + t → (y.getD (u - 1) 0).toNat < (y.getD u 0).toNat

/-- After polynomial `i`'s indices: it filled, or a return of `none` if they
do not increase. -/
def InnerQ (y : List Byte) (ω k i : ℕ) (s : HSt) : Prop :=
  (s.1 = none ∧ s.2.2 = hcnt y ω i ∧ s.2.1.toList = hfill y ω k i (hintVec y ω i) ∧ Increasing y ω i) ∨
  (s.1 = some none ∧ ¬ Increasing y ω i)

/-- `HintBitUnpack(y)` returns the hints `hintVec` reads if `y` is well formed,
and `⊥` otherwise. -/
theorem hintBitUnpack_cases (ω k : ℕ) (y : List Byte) (P : Option (List (Vector Bool n)) → Prop)
    (hs : HintsOk y ω k → P (some ((List.range k).map (hintVec y ω)))) (hn : ¬ HintsOk y ω k → P none) :
    P (hintBitUnpack ω k y) := by
  unfold hintBitUnpack
  simp only [List.range_eq_range', toArray_getD]
  refine forIn_inv_bind _ _ (OuterI y ω k) (OuterQ y ω k) P k 0 _ ?_ ?_ ?_ ?_
  · exact ⟨rfl, rfl, hfill_zero y ω k, fun i hi => by omega⟩
  · rintro a ⟨r, h, idx⟩ _ ha ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    subst h1 h2
    simp only
    split_ifs with hb
    · refine ⟨fun s' h => (by cases h), fun s' h => ?_⟩
      cases h
      refine Or.inr ⟨rfl, fun hall => ?_⟩
      have := (hall a (by omega)).1
      unfold CountsOk hcnt at this
      omega
    · have hc : CountsOk y ω a := by unfold CountsOk hcnt; omega
      refine forIn_inv_bind _ _ (InnerI y ω k a) (InnerQ y ω k a)
        (fun (r : ForInStep HSt) => (∀ s', r = .yield s' → OuterI y ω k (a + 1) s') ∧
          (∀ s', r = .done s' → OuterQ y ω k s'))
        _ 0 _ ?_ ?_ ?_ ?_
      · exact ⟨rfl, rfl, by rw [h3, Nat.add_zero, partialVec_self], fun u h1 h2 => by omega⟩
      · rintro t ⟨r', h', idx'⟩ _ ht ⟨g1, g2, g3, g4⟩
        simp only at g1 g2 g3 g4
        subst g1 g2
        have hk : a < k := by omega
        have hset : (h'.set! a ((h'.getD a (Vector.replicate n false)).set! (y.getD (hprev y ω a + t) 0).toNat true)).toList =
            hfill y ω k a (partialVec y (hprev y ω a) (hprev y ω a + (t + 1))) := by
          rw [arr_set!_toList, arr_getD, g3, hfill_getD _ _ _ _ hk, partialVec_succ _ _ _ (by omega),
            hfill_set, Nat.add_assoc]
        simp only
        split_ifs with hgt hge
        · refine ⟨fun s' h => (by cases h), fun s' h => ?_⟩
          cases h
          refine Or.inr ⟨rfl, fun hinc => ?_⟩
          have := hinc (hprev y ω a + t) hgt (by unfold hcnt; omega)
          omega
        · refine ⟨fun s' h => ?_, fun s' h => by cases h⟩
          cases h
          refine ⟨rfl, by simp only; omega, hset, fun u hu1 hu2 => ?_⟩
          by_cases hu : u = hprev y ω a + t
          · subst hu; omega
          · exact g4 u hu1 (by omega)
        · refine ⟨fun s' h => ?_, fun s' h => by cases h⟩
          cases h
          refine ⟨rfl, by simp only; omega, hset, fun u hu1 hu2 => ?_⟩
          exact g4 u hu1 (by omega)
      · rintro ⟨r', h', idx'⟩ ⟨g1, g2, g3, g4⟩
        simp only [Nat.zero_add] at g1 g2 g3 g4
        have he : hprev y ω a + ((y.getD (ω + a) 0).toNat - hprev y ω a) = hcnt y ω a := by
          unfold hcnt; omega
        rw [he] at g2 g3 g4
        exact Or.inl ⟨g1, g2, by rw [g3]; rfl, g4⟩
      · rintro ⟨r', h', idx'⟩ hq
        rcases hq with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩
        · simp only at g1 g2 g3
          subst g1
          refine ⟨fun s' h => ?_, fun s' h => by cases h⟩
          cases h
          refine ⟨rfl, g2, by rw [g3, hfill_next], fun i hi => ?_⟩
          by_cases hia : i = a
          · subst hia; exact ⟨hc, g4⟩
          · exact h4 i (by omega)
        · simp only at g1
          subst g1
          refine ⟨fun s' h => (by cases h), fun s' h => ?_⟩
          cases h
          exact Or.inr ⟨rfl, fun hall => g2 (hall a (by omega)).2⟩
  · rintro s ⟨h1, h2, h3, h4⟩
    simp only [Nat.zero_add] at h2 h3 h4
    exact Or.inl ⟨h1, h2, by rw [h3, hfill_end], h4⟩
  · rintro ⟨r, h, idx⟩ hq
    rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · simp only at h1 h2 h3 h4
      subst h1 h2
      simp only
      refine forIn_inv_bind _ _ (fun t (st : Option (Option (List (Vector Bool n))) × Unit) =>
          st.1 = none ∧ ∀ u, hprev y ω k ≤ u → u < t → y.getD u 0 = 0)
        (fun st => (st.1 = none ∧ ∀ u, hprev y ω k ≤ u → u < ω → y.getD u 0 = 0) ∨
          (st.1 = some none ∧ ∃ u, hprev y ω k ≤ u ∧ u < ω ∧ y.getD u 0 ≠ 0))
        P _ _ _ ⟨rfl, fun u h1 h2 => by omega⟩ ?_ ?_ ?_
      · rintro t ⟨r', u'⟩ ht1 ht2 ⟨g1, g2⟩
        simp only at g1 g2
        subst g1
        split_ifs with hz
        · refine ⟨fun s' h => (by cases h), fun s' h => ?_⟩
          cases h
          exact Or.inr ⟨rfl, t, ht1, by omega, hz⟩
        · refine ⟨fun s' h => ?_, fun s' h => by cases h⟩
          cases h
          refine ⟨rfl, fun u hu1 hu2 => ?_⟩
          by_cases hut : u = t
          · subst hut; simpa using hz
          · exact g2 u hu1 (by omega)
      · rintro st ⟨g1, g2⟩
        exact Or.inl ⟨g1, fun u hu1 hu2 => g2 u hu1 (by omega)⟩
      · rintro ⟨r', u'⟩ hq
        rcases hq with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · simp only at g1
          subst g1
          simp only
          rw [h3]
          exact hs ⟨h4, g2⟩
        · simp only at g1
          subst g1
          exact hn fun hok => by
            obtain ⟨u, hu1, hu2, hu3⟩ := g2
            exact hu3 (hok.2 u hu1 hu2)
    · simp only at h1
      subst h1
      exact hn fun hok => h2 hok.1

end rind.spec.mldsa
