module
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section

/-! The order rind's WOTS+ verification hashes its chains in: by the steps
each takes, most first, and by index among equals, as a counting sort places
them. `pos t L c` is where chain `c` of `L` lands when chain `x` takes `t x`
steps; the positions are a permutation of `[0, L)` sorted by steps. -/

namespace rind.spec.slhdsa.chainOrder

/-- The chains of `L` that take more than `s` steps. -/
def above (t : Nat → Nat) (L s : Nat) : Nat := ((Finset.range L).filter fun x => s < t x).card

/-- The chains below `m` that take `s` steps. -/
def equal (t : Nat → Nat) (m s : Nat) : Nat := ((Finset.range m).filter fun x => t x = s).card

/-- Where the counting sort places chain `c`: after every chain taking more
steps, and after the chains before it taking as many. -/
def pos (t : Nat → Nat) (L c : Nat) : Nat := above t L (t c) + equal t c (t c)

theorem equal_succ (t : Nat → Nat) (m s : Nat) :
    equal t (m + 1) s = equal t m s + if t m = s then 1 else 0 := by
  simp only [equal, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem pos_lt (t : Nat → Nat) (L c : Nat) (hc : c < L) : pos t L c < L := by
  unfold pos above equal
  have hdisj : Disjoint ((Finset.range L).filter fun x => t c < t x)
      ((Finset.range c).filter fun x => t x = t c) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter] at hx hx'
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  have hsub : ((Finset.range L).filter fun x => t c < t x) ∪
      ((Finset.range c).filter fun x => t x = t c) ⊆ (Finset.range L).erase c := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hx ⊢
    rcases hx with ⟨hx, hlt⟩ | ⟨hx, _⟩
    · exact ⟨fun h => by subst h; omega, hx⟩
    · exact ⟨by omega, by omega⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simpa using hc), Finset.card_range] at this
  omega

/-- A chain taking fewer steps, or as many from a later index, lands later. -/
theorem pos_lt_pos (t : Nat → Nat) (L c c' : Nat) (hc : c < L)
    (h : t c' < t c ∨ (t c' = t c ∧ c < c')) : pos t L c < pos t L c' := by
  unfold pos
  rcases h with h | ⟨h, hlt⟩
  · -- every chain counted before `c` takes more steps than `c'`, and so does `c`.
    have hsub : ((Finset.range L).filter fun x => t c < t x) ∪
        ((Finset.range c).filter fun x => t x = t c) ∪ {c} ⊆
          (Finset.range L).filter fun x => t c' < t x := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hx ⊢
      rcases hx with (⟨hx, hlt⟩ | ⟨hx, heq⟩) | rfl
      · exact ⟨hx, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨hc, h⟩
    have hd1 : Disjoint ((Finset.range L).filter fun x => t c < t x)
        ((Finset.range c).filter fun x => t x = t c) := by
      rw [Finset.disjoint_left]; intro x hx hx'; simp only [Finset.mem_filter] at hx hx'; omega
    have hd2 : Disjoint (((Finset.range L).filter fun x => t c < t x) ∪
        ((Finset.range c).filter fun x => t x = t c)) {c} := by
      rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_singleton] at this
    unfold above equal
    omega
  · unfold above equal
    rw [h]
    have hsub : insert c ((Finset.range c).filter fun x => t x = t c) ⊆
        (Finset.range c').filter fun x => t x = t c := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hx ⊢
      rcases hx with rfl | ⟨hx, heq⟩
      · exact ⟨hlt, rfl⟩
      · exact ⟨by omega, heq⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp)] at this
    omega

theorem pos_injective (t : Nat → Nat) (L c c' : Nat) (hc : c < L) (hc' : c' < L)
    (h : pos t L c = pos t L c') : c = c' := by
  by_contra hne
  rcases Nat.lt_trichotomy (t c) (t c') with hlt | heq | hgt
  · have := pos_lt_pos t L c' c hc' (Or.inl hlt); omega
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := pos_lt_pos t L c c' hc (Or.inr ⟨heq.symm, hlt⟩); omega
    · have := pos_lt_pos t L c' c hc' (Or.inr ⟨heq, hgt⟩); omega
  · have := pos_lt_pos t L c c' hc (Or.inl hgt); omega

/-- Every position below `L` holds a chain. -/
theorem pos_surjective (t : Nat → Nat) (L p : Nat) (hp : p < L) : ∃ c < L, pos t L c = p := by
  have himage : (Finset.range L).image (pos t L) = Finset.range L := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
      obtain ⟨c, hc, rfl⟩ := hx
      exact pos_lt t L c hc
    · rw [Finset.card_image_of_injOn]
      intro c hc c' hc' h
      exact pos_injective t L c c' (by simpa using hc) (by simpa using hc') h
  have : p ∈ (Finset.range L).image (pos t L) := by rw [himage]; simpa using hp
  simp only [Finset.mem_image, Finset.mem_range] at this
  exact this

/-- Later positions hold chains taking no more steps. -/
theorem steps_antitone (t : Nat → Nat) (L c c' : Nat) (hc' : c' < L)
    (h : pos t L c < pos t L c') : t c' ≤ t c := by
  by_contra hlt
  have := pos_lt_pos t L c' c hc' (Or.inl (by omega))
  omega

/-- The chains of `L` that take at least `s` steps. -/
def atLeast (t : Nat → Nat) (L s : Nat) : Nat := ((Finset.range L).filter fun x => s ≤ t x).card

theorem above_eq_atLeast (t : Nat → Nat) (L s : Nat) : above t L s = atLeast t L (s + 1) := by
  simp only [above, atLeast]
  congr 1

/-- Counting from the most steps down: those taking at least `s`. -/
theorem atLeast_eq (t : Nat → Nat) (L s : Nat) :
    atLeast t L s = atLeast t L (s + 1) + equal t L s := by
  simp only [atLeast, equal]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter] at hx hx'
    omega

theorem atLeast_zero (t : Nat → Nat) (L : Nat) : atLeast t L 0 = L := by
  simp [atLeast]

theorem atLeast_of_lt (t : Nat → Nat) (L s : Nat) (ht : ∀ x < L, t x < s) : atLeast t L s = 0 := by
  simp only [atLeast, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_range]
  intro x hx hle
  have := ht x hx
  omega

end rind.spec.slhdsa.chainOrder
