module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Mathlib.Tactic.IntervalCases
@[expose] public section

namespace Rind.Argon2

abbrev wordBase : Nat := 2 ^ 32
abbrev reciprocalBase : Nat := 2 ^ 64

/-- RFC 9106 §3.1's lengths in bytes: a password and a salt of at most 2^32-1,
and a tag from 4 to 2^32-1. -/
abbrev RfcLengths (password salt tag : Nat) : Prop :=
  password ≤ 2 ^ 32 - 1 ∧ salt ≤ 2 ^ 32 - 1 ∧ 4 ≤ tag ∧ tag ≤ 2 ^ 32 - 1

/-- RFC 9106 §3.1 rounds the memory down to a multiple of four blocks per lane. -/
def segmentLength (memory lanes : Nat) : Nat := memory / (4 * lanes)

theorem segmentLength_bounds (memory lanes : Nat)
    (hlanes : 0 < lanes) (hmemory : 8 * lanes ≤ memory) :
    2 ≤ segmentLength memory lanes ∧ lanes * (4 * segmentLength memory lanes) ≤ memory := by
  have hdiv : 0 < 4 * lanes := Nat.mul_pos (by decide) hlanes
  constructor
  · apply (Nat.le_div_iff_mul_le hdiv).2
    simpa [← Nat.mul_assoc] using hmemory
  · rw [show lanes * (4 * segmentLength memory lanes) =
        segmentLength memory lanes * (4 * lanes) by ac_rfl]
    exact Nat.div_mul_le_self _ _

/-- The rounded reciprocal used by the lane reducer, represented modulo 2^64. -/
def reciprocal (lanes : Nat) : Nat := ((reciprocalBase - 1) / lanes + 1) % reciprocalBase

/-- Lemire, Kaser and Kurz's direct remainder identity in rind's lane range. -/
theorem directRemainder (lanes word : Nat) (hlanes : 0 < lanes)
    (hbound : lanes < 2 ^ 24) (hword : word < wordBase) :
    ((reciprocal lanes * word) % reciprocalBase * lanes) / reciprocalBase = word % lanes := by
  let b := reciprocalBase
  let c := (b - 1) / lanes + 1
  let e := c * lanes - b
  have hb : 0 < b := by decide
  have hq := Nat.mod_add_div (b - 1) lanes
  have hr := Nat.mod_lt (b - 1) hlanes
  have hc : c * lanes = b + e := by
    dsimp [c, e]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((b - 1) / lanes) lanes]
    omega
  have he : e < lanes := by
    dsimp [c, e]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((b - 1) / lanes) lanes]
    omega
  have hsmall : e * word < b := by
    calc
      e * word ≤ (2 ^ 24) * wordBase :=
        Nat.mul_le_mul (by omega) (Nat.le_of_lt hword)
      _ < b := by decide
  have hrem := Nat.mod_lt word hlanes
  have hsplit : (c * word) * lanes =
      (word / lanes) * (b * lanes) + (word % lanes) * b + e * word := by
    calc
      (c * word) * lanes = (c * lanes) * word := by ac_rfl
      _ = b * word + e * word := by rw [hc, Nat.add_mul]
      _ = b * (word % lanes + lanes * (word / lanes)) + e * word :=
        congrArg (fun n => b * n + e * word) (Nat.mod_add_div word lanes).symm
      _ = _ := by
        rw [Nat.mul_add, Nat.mul_comm b (word % lanes), Nat.add_comm (word % lanes * b),
          ← Nat.mul_assoc b lanes (word / lanes), Nat.mul_comm (b * lanes) (word / lanes)]
  have htail : word % lanes * b + e * word < b * lanes := by
    have h := Nat.mul_le_mul_right b (show word % lanes + 1 ≤ lanes by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm lanes b] at h
    omega
  change ((c % b * word) % b * lanes) / b = word % lanes
  rw [Nat.mod_mul_mod, ← Nat.mul_mod_mul_right, hsplit,
    Nat.add_assoc, Nat.add_comm ((word / lanes) * (b * lanes)),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htail]
  exact Nat.div_eq_of_lt_le
    (Nat.le_add_right _ _)
    (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (word % lanes) b]; omega)

/-- Number of seed blocks skipped by the first segment of the first pass. -/
def firstIndex (pass slice : Nat) : Nat := if pass = 0 ∧ slice = 0 then 2 else 0

/-- The preceding column, with the lane wrap used in later passes. -/
def previousColumn (segment column : Nat) : Nat :=
  if column = 0 then 4 * segment - 1 else column - 1

/-- The oldest finished segment starts immediately after this slice on a repeated pass. -/
def referenceStart (segment pass slice : Nat) : Nat :=
  if pass = 0 then 0 else ((slice + 1) % 4) * segment

/-- Size of the ordered reference area W from RFC 9106 §3.4.2.
On the first pass only earlier segments exist. Omit the preceding block in
the current lane, or the last available block of another lane at index zero. -/
def referenceCount (segment pass slice index : Nat) (sameLane : Bool) : Nat :=
  (if pass = 0 then slice else 3) * segment + (if sameLane then index else 0) -
    (if sameLane || index == 0 then 1 else 0)

/-- W in chronological segment order, wrapping from the end of the lane to its start. -/
def referenceArea (segment pass slice index : Nat) (sameLane : Bool) : List Nat :=
  (List.range (referenceCount segment pass slice index sameLane)).map fun offset =>
    (referenceStart segment pass slice + offset) % (4 * segment)

/-- Position zz within W, using the two truncated products specified in RFC 9106. -/
def referenceOrdinal (count j1 : Nat) : Nat :=
  count - 1 - count * (j1 * j1 / wordBase) / wordBase

/-- The RFC forces the current lane in the first slice. Otherwise use J2 mod p. -/
def referenceLane (lanes pass slice lane word : Nat) : Nat :=
  if pass = 0 ∧ slice = 0 then lane else (word / wordBase) % lanes

/-- The RFC's lane and rank in W for the low and high halves of one address word. -/
def referenceRank (lanes segment pass slice lane index word : Nat) : Nat :=
  referenceOrdinal
    (referenceCount segment pass slice index (decide (referenceLane lanes pass slice lane word = lane)))
    (word % wordBase)

theorem referenceCount_bounds {segment pass slice index : Nat} {sameLane : Bool}
    (hsegment : 2 ≤ segment) (hslice : slice < 4)
    (hfirst : firstIndex pass slice ≤ index) (hindex : index < segment)
    (hforced : pass = 0 → slice = 0 → sameLane = true) :
    0 < referenceCount segment pass slice index sameLane ∧
      referenceCount segment pass slice index sameLane < 4 * segment := by
  cases sameLane <;> by_cases hp : pass = 0 <;> by_cases hi : index = 0 <;>
    interval_cases slice <;> simp_all [firstIndex, referenceCount] <;> omega

theorem referenceOrdinal_lt {count j1 : Nat} (hcount : 0 < count)
    (hj1 : j1 < wordBase) :
    count * (j1 * j1 / wordBase) / wordBase < count ∧ referenceOrdinal count j1 < count := by
  have hx : j1 * j1 / wordBase < wordBase := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < wordBase)).2
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right j1 (Nat.le_of_lt hj1))
      (Nat.mul_lt_mul_of_pos_left hj1 (by decide : 0 < wordBase))
  have hy : count * (j1 * j1 / wordBase) / wordBase < count := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < wordBase)).2
    exact Nat.mul_lt_mul_of_pos_left hx hcount
  refine ⟨hy, ?_⟩
  unfold referenceOrdinal
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hcount (by decide))

theorem referenceArea_length (segment pass slice index : Nat) (sameLane : Bool) :
    (referenceArea segment pass slice index sameLane).length =
      referenceCount segment pass slice index sameLane := by
  simp [referenceArea]

theorem referenceArea_get {segment pass slice index offset : Nat} {sameLane : Bool}
    (h : offset < referenceCount segment pass slice index sameLane) :
    (referenceArea segment pass slice index sameLane)[offset]'(by
      simpa only [referenceArea_length] using h) =
      (referenceStart segment pass slice + offset) % (4 * segment) := by
  simp [referenceArea]

end Rind.Argon2
