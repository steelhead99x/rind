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
lanes in groups, one group after another, stepping a group's lanes in
lockstep: each lane's block at an index, then each lane's at the next.
-/

namespace Rind.Argon2

/-- The initialized prefix of lane `other` before the lockstep group of lanes
`group` up to `stop` writes lane `lane`'s block at `index`. In pass zero,
lanes before the group have finished the current slice, the group's lanes
before `lane` have written `index` too, the rest of the group has reached
it, and later lanes have only finished the earlier slices (plus the seed
blocks). On later passes every block is set. -/
def initialized (segment pass slice group stop lane index other : Nat) : Nat :=
  if pass ≠ 0 then 4 * segment
  else if other < group then (slice + 1) * segment
  else if other < lane then slice * segment + index + 1
  else if other < stop then slice * segment + index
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
`Argon2Memory::compress`, from any prefixes that set the destination's lane
up to it in pass zero, and every other lane through the earlier slices, and
every block later. Inputs may alias each other. The destination starts at
the end of its prefix in pass zero and inside its prefix later. -/
theorem compressReady {lanes segment pass slice lane index referenceLane offset : Nat}
    {set : Nat → Nat}
    (hsegment : 2 ≤ segment) (hslice : slice < 4)
    (hfirst : firstIndex pass slice ≤ index) (hindex : index < segment)
    (hlane : lane < lanes) (hrefLane : referenceLane < lanes)
    (hoffset : offset < referenceCount segment pass slice index (decide (referenceLane = lane)))
    (hset : set lane = if pass = 0 then slice * segment + index else 4 * segment)
    (hbefore : pass = 0 → slice * segment ≤ set referenceLane)
    (hlater : pass ≠ 0 → set referenceLane = 4 * segment) :
    let column := slice * segment + index
    let reference := (referenceStart segment pass slice + offset) % (4 * segment)
    let previous := previousColumn segment column
    lane < lanes ∧ referenceLane < lanes ∧ column < 4 * segment ∧
      (if pass = 0 then column = set lane else column < set lane) ∧
      previous < set lane ∧ reference < set referenceLane ∧
      previous ≠ column ∧ (referenceLane, reference) ≠ (lane, column) := by
  let column := slice * segment + index
  let reference := (referenceStart segment pass slice + offset) % (4 * segment)
  let previous := previousColumn segment column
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
  have hset' : set lane = if pass = 0 then column else 4 * segment := hset
  have hrange : reference < 4 * segment := Nat.mod_lt _ (by omega)
  refine ⟨hlane, hrefLane, hcolumn, ?_, ?_, ?_, ?_, ?_⟩
  · change if pass = 0 then column = set lane else column < set lane
    by_cases hp : pass = 0 <;> simp [hset', hp, hcolumn]
  · change previous < set lane
    by_cases hp : pass = 0
    · have := hpositive hp
      simp [hset', hp, previous, previousColumn, Nat.ne_of_gt this]
      omega
    · simp only [hset', hp, ite_false, previous, previousColumn]
      split <;> omega
  · change reference < set referenceLane
    by_cases hp : pass = 0
    · by_cases heq : referenceLane = lane
      · subst referenceLane
        simp [hp, referenceCount] at hoffset
        simpa [reference, referenceStart, hp, Nat.mod_eq_of_lt (show offset < 4 * segment by omega),
          hset'] using (show offset < column by simpa [column] using Nat.lt_of_lt_of_le hoffset (Nat.sub_le _ _))
      · have hcutoff : offset < slice * segment := by
          simpa [hp, heq, referenceCount] using
            Nat.lt_of_lt_of_le hoffset (Nat.sub_le _ _)
        simpa [reference, referenceStart, hp, Nat.mod_eq_of_lt (show offset < 4 * segment by omega)]
          using Nat.lt_of_lt_of_le hcutoff (hbefore hp)
    · rw [hlater hp]; exact hrange
  · change previous ≠ column
    by_cases hzero : column = 0 <;> simp [previous, previousColumn, hzero] <;> omega
  · intro heq
    have hl := (Prod.mk.inj heq).1
    subst referenceLane
    have href := (Prod.mk.inj heq).2
    exact sameLaneCandidate_ne hsegment hslice hindex (by simpa using hoffset) href

/-- The group's prefixes meet `compressReady`'s for each of its lanes. -/
theorem initialized_lane {segment pass slice group stop lane index : Nat}
    (hgroup : group ≤ lane) (hlane : lane < stop) :
    initialized segment pass slice group stop lane index lane =
      if pass = 0 then slice * segment + index else 4 * segment := by
  by_cases hp : pass = 0 <;> simp [initialized, hp, show ¬ lane < group by omega, hlane]

theorem initialized_before {segment pass slice group stop lane index other : Nat}
    (hp : pass = 0) :
    slice * segment ≤ initialized segment pass slice group stop lane index other := by
  simp only [initialized, hp, ne_eq, not_true_eq_false, ite_false]
  split
  · rw [Nat.add_mul, Nat.one_mul]; omega
  · split
    · omega
    · split <;> omega

theorem initialized_later {segment pass slice group stop lane index other : Nat}
    (hp : pass ≠ 0) :
    initialized segment pass slice group stop lane index other = 4 * segment := by
  simp [initialized, hp]

/-- Seeding leaves all lanes ready to start slice zero at column two. -/
theorem initialized_seed (segment other : Nat) :
    initialized segment 0 0 0 0 0 2 other = 2 := by
  simp [initialized]

/-- Writing a lane's block extends only its prefix in pass zero, and moves
the group on to its next lane. Later passes overwrite an initialized
destination by XOR. -/
theorem initialized_step {segment pass slice group stop lane index other : Nat}
    (hgroup : group ≤ lane) (hlane : lane < stop) :
    initialized segment pass slice group stop (lane + 1) index other =
      if pass = 0 ∧ other = lane then initialized segment pass slice group stop lane index other + 1
      else initialized segment pass slice group stop lane index other := by
  by_cases hp : pass = 0
  · by_cases heq : other = lane
    · subst heq
      simp [initialized, hp, show ¬ other < group by omega, hlane]
    · by_cases h1 : other < lane
      · simp [initialized, hp, heq, h1, show other < lane + 1 by omega]
      · simp [initialized, hp, heq, h1, show ¬ other < lane + 1 by omega]
  · simp [initialized, hp]

/-- Once the group's every lane wrote `index`, it starts again from its
first lane at the next index. -/
theorem initialized_nextIndex {segment pass slice group stop index other : Nat} :
    initialized segment pass slice group stop stop index other =
      initialized segment pass slice group stop group (index + 1) other := by
  by_cases hp : pass = 0
  · by_cases h1 : other < group
    · simp [initialized, hp, h1]
    · by_cases h2 : other < stop
      · simp [initialized, hp, h1, h2, Nat.add_assoc]
      · simp [initialized, hp, h1, h2]
  · simp [initialized, hp]

/-- A group starts with its lanes at the slice's first index, whatever its
last lane, so a group that finished its segments starts the next. -/
theorem initialized_groupStart {segment pass slice group stop other : Nat}
    (hsegment : 2 ≤ segment) :
    initialized segment pass slice group stop group (firstIndex pass slice) other =
      initialized segment pass slice group group group (firstIndex pass slice) other := by
  by_cases hp : pass = 0
  · by_cases h1 : other < group
    · simp [initialized, hp, h1]
    · by_cases h2 : other < stop
      · by_cases hs : slice = 0
        · simp [initialized, hp, h1, h2, hs, firstIndex]
        · have h := Nat.mul_le_mul_right segment (show 1 ≤ slice by omega)
          simp at h
          simp [initialized, hp, h1, h2, hs, firstIndex]
          omega
      · simp [initialized, hp, h1, h2]
  · simp [initialized, hp]

/-- A group that finished its segments leaves the next group to start. -/
theorem initialized_nextGroup {segment pass slice group stop other : Nat}
    (hgroup : group ≤ stop) :
    initialized segment pass slice group stop group segment other =
      initialized segment pass slice stop stop stop (firstIndex pass slice) other := by
  by_cases hp : pass = 0
  · by_cases h1 : other < group
    · simp [initialized, hp, h1, show other < stop by omega]
    · by_cases h2 : other < stop
      · simp [initialized, hp, h1, h2, Nat.add_mul]
      · simp [initialized, hp, h1, h2]
  · simp [initialized, hp]

/-- When all lanes finish a slice, initialization agrees at the next slice. -/
theorem initialized_nextSlice {lanes segment pass slice other : Nat}
    (hother : other < lanes) (hsegment : 2 ≤ segment) :
    initialized segment pass slice lanes lanes lanes (firstIndex pass slice) other =
      initialized segment pass (slice + 1) 0 0 0 (firstIndex pass (slice + 1)) other := by
  by_cases hp : pass = 0
  · have h := Nat.mul_le_mul_right segment (show 1 ≤ slice + 1 by omega)
    simp at h
    simp [initialized, hp, hother]
    omega
  · simp [initialized, hp]

/-- The pass after this one starts where this pass's last slice ends. -/
theorem initialized_afterPass {segment pass other : Nat} (hsegment : 2 ≤ segment) :
    initialized segment pass 4 0 0 0 (firstIndex pass 4) other =
      initialized segment (pass + 1) 0 0 0 0 (firstIndex (pass + 1) 0) other := by
  by_cases hp : pass = 0
  · simp [initialized, hp]; omega
  · simp [initialized, hp]


end Rind.Argon2
