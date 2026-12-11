module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Spec
@[expose] public section

/-!
# Argon2 initialized prefixes

How many blocks from the start of each lane are set before each compression
of the traversal, which `Traversal.lean` proves the Rust memory wrapper's
counters equal, and the bounds `Argon2Memory::compress` asserts at each
step. The fill visits each pass's four slices in order, and each slice's
lanes one after another.
-/

namespace Rind.Argon2

/-- The initialized prefix before `index` in a fill. In pass zero, earlier
lanes have finished the current slice and later lanes have only finished the
earlier slices (plus the seed blocks). On later passes every block is set. -/
def initialized (segment pass slice lane index other : Nat) : Nat :=
  if pass ≠ 0 then 4 * segment
  else if other < lane then (slice + 1) * segment
  else if other = lane then slice * segment + index
  else max 2 (slice * segment)

/-- The preceding column, with the lane wrap used in later passes. -/
def previousColumn (segment column : Nat) : Nat :=
  if column = 0 then 4 * segment - 1 else column - 1

theorem cyclicColumn_eq {laneLength column : Nat} (h : column < 2 * laneLength) :
    column % laneLength = if laneLength ≤ column then column - laneLength else column := by
  split
  · rename_i hw
    rw [Nat.mod_eq_sub_mod hw, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- On a repeated pass, wrapping the ordered same-lane candidates never
returns to the destination. -/
private theorem sameLaneCandidate_ne {segment pass slice index offset : Nat}
    (hsegment : 2 ≤ segment) (hslice : slice < 4)
    (hindex : index < segment) (hcount : offset < referenceCount segment pass slice index true) :
    (referenceStart segment pass slice + offset) % (4 * segment) ≠ slice * segment + index := by
  have hsum : referenceStart segment pass slice + offset < 2 * (4 * segment) := by
    by_cases hp : pass = 0 <;> interval_cases slice <;>
      simp_all [referenceCount, referenceStart] <;> omega
  rw [cyclicColumn_eq hsum]
  by_cases hp : pass = 0 <;> interval_cases slice <;>
    simp_all [referenceCount, referenceStart] <;> split <;> omega

/-- Preconditions on the indexes and initialized prefixes for
`Argon2Memory::compress`. Inputs may alias each other. The destination
starts at the end of its prefix in pass zero and inside its prefix later. -/
theorem compressReady {lanes segment pass slice lane index referenceLane offset : Nat}
    (hsegment : 2 ≤ segment) (hslice : slice < 4)
    (hfirst : firstIndex pass slice ≤ index) (hindex : index < segment)
    (hlane : lane < lanes) (hrefLane : referenceLane < lanes)
    (hoffset : offset < referenceCount segment pass slice index (decide (referenceLane = lane))) :
    let column := slice * segment + index
    let reference := (referenceStart segment pass slice + offset) % (4 * segment)
    let previous := previousColumn segment column
    let set := initialized segment pass slice lane index
    lane < lanes ∧ referenceLane < lanes ∧ column < 4 * segment ∧
      (if pass = 0 then column = set lane else column < set lane) ∧
      previous < set lane ∧ reference < set referenceLane ∧
      previous ≠ column ∧ (referenceLane, reference) ≠ (lane, column) := by
  let column := slice * segment + index
  let reference := (referenceStart segment pass slice + offset) % (4 * segment)
  let previous := previousColumn segment column
  let set := initialized segment pass slice lane index
  have hcolumn : column < 4 * segment := by
    have h := Nat.mul_le_mul_right segment (show slice + 1 ≤ 4 by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    dsimp [column]
    omega
  have hpositive (hp : pass = 0) : 0 < column := by
    by_cases hs0 : slice = 0
    · have hi : 2 ≤ index := by simpa [firstIndex, hp, hs0] using hfirst
      simp [column, hs0]
      omega
    · exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hs0) (by omega))
        (Nat.le_add_right _ _)
  have hset : set lane = if pass = 0 then column else 4 * segment := by
    simp [set, initialized, column]
  have hrange : reference < 4 * segment := Nat.mod_lt _ (by omega)
  refine ⟨hlane, hrefLane, hcolumn, ?_, ?_, ?_, ?_, ?_⟩
  · change if pass = 0 then column = set lane else column < set lane
    by_cases hp : pass = 0 <;> simp [hset, hp, hcolumn]
  · change previous < set lane
    by_cases hp : pass = 0
    · have := hpositive hp
      simp [hset, hp, previous, previousColumn, Nat.ne_of_gt this]
      omega
    · simp only [hset, hp, ite_false, previous, previousColumn]
      split <;> omega
  · change reference < set referenceLane
    by_cases hp : pass = 0
    · by_cases heq : referenceLane = lane
      · subst referenceLane
        simp [hp, referenceCount] at hoffset
        simpa [reference, referenceStart, hp, Nat.mod_eq_of_lt (show offset < 4 * segment by omega),
          hset] using (show offset < column by simpa [column] using Nat.lt_of_lt_of_le hoffset (Nat.sub_le _ _))
      · have hcutoff : offset < slice * segment := by
          simpa [hp, heq, referenceCount] using
            Nat.lt_of_lt_of_le hoffset (Nat.sub_le _ _)
        have hbefore : slice * segment ≤ set referenceLane := by
          simp only [set, initialized, hp, ne_eq, not_true_eq_false, ite_false, heq]
          split
          · rw [Nat.add_mul, Nat.one_mul]; omega
          · omega
        simpa [reference, referenceStart, hp, Nat.mod_eq_of_lt (show offset < 4 * segment by omega)]
          using Nat.lt_of_lt_of_le hcutoff hbefore
    · simpa [set, initialized, hp] using hrange
  · change previous ≠ column
    by_cases hzero : column = 0 <;> simp [previous, previousColumn, hzero] <;> omega
  · intro heq
    have hl := (Prod.mk.inj heq).1
    subst referenceLane
    have href := (Prod.mk.inj heq).2
    exact sameLaneCandidate_ne hsegment hslice hindex (by simpa using hoffset) href

/-- Seeding leaves all lanes ready to start slice zero at column two. -/
theorem initialized_seed (segment other : Nat) :
    initialized segment 0 0 0 2 other = 2 := by
  simp [initialized]

/-- Writing the current destination extends only its prefix in pass zero.
Later passes overwrite an initialized destination by XOR. -/
theorem initialized_step {segment pass slice lane index other : Nat} :
    initialized segment pass slice lane (index + 1) other =
      if pass = 0 ∧ other = lane then initialized segment pass slice lane index other + 1
      else initialized segment pass slice lane index other := by
  by_cases hp : pass = 0 <;> by_cases heq : other = lane <;> simp [initialized, hp, heq, Nat.add_assoc]

/-- Finishing one lane and starting the next preserves every prefix. -/
theorem initialized_nextLane {segment pass slice lane other : Nat} (hs : 2 ≤ segment) :
    initialized segment pass slice lane segment other =
      initialized segment pass slice (lane + 1) (firstIndex pass slice) other := by
  by_cases hp : pass = 0
  · by_cases h₁ : other < lane
    · have h₂ : other < lane + 1 := by omega
      simp [initialized, hp, h₁, h₂]
    · by_cases heq : other = lane
      · subst other
        simp [initialized, hp, Nat.add_mul]
      · have h₂ : ¬ other < lane + 1 := by omega
        by_cases heq' : other = lane + 1
        · subst other
          by_cases hslice : slice = 0
          · simp [initialized, hp, firstIndex, hslice]
          · have h := Nat.mul_le_mul_right segment (show 1 ≤ slice by omega)
            simp at h
            simp [initialized, hp, firstIndex, hslice]
            omega
        · simp [initialized, hp, h₁, h₂, heq, heq']
  · simp [initialized, hp]

/-- When all lanes finish a slice, initialization agrees at the next slice. -/
theorem initialized_nextSlice {lanes segment pass slice other : Nat}
    (hother : other < lanes) (hsegment : 2 ≤ segment) :
    initialized segment pass slice lanes segment other =
      initialized segment pass (slice + 1) 0 (firstIndex pass (slice + 1)) other := by
  by_cases hp : pass = 0
  · have h := Nat.mul_le_mul_right segment (show 1 ≤ slice + 1 by omega)
    simp at h
    by_cases ho : other = 0
    · subst other
      simp [initialized, hp, hother, firstIndex]
    · simp [initialized, hp, hother, ho]
      omega
  · simp [initialized, hp]

/-- The pass after this one starts where this pass's last slice ends. -/
theorem initialized_afterPass {segment pass other : Nat} (hsegment : 2 ≤ segment) :
    initialized segment pass 4 0 (firstIndex pass 4) other =
      initialized segment (pass + 1) 0 0 (firstIndex (pass + 1) 0) other := by
  by_cases hp : pass = 0
  · by_cases ho : other = 0 <;> simp [initialized, firstIndex, hp, ho]; omega
  · simp [initialized, hp]


end Rind.Argon2
