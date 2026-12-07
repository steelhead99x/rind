module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Indexing
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Rind.Argon2

open rind.argon2

/-- The RFC forces the current lane in the first slice. Otherwise use J2 mod p. -/
def referenceLane (lanes pass slice lane word : Nat) : Nat :=
  if pass = 0 ∧ slice = 0 then lane else (word / wordBase) % lanes

/-- The RFC's lane and rank in W for the low and high halves of one address word. -/
def referenceRank (lanes segment pass slice lane index word : Nat) : Nat :=
  referenceOrdinal
    (referenceCount segment pass slice index (decide (referenceLane lanes pass slice lane word = lane)))
    (word % wordBase)

/-- The extracted selection produces the RFC's lane and column for every
address word, regardless of which of Argon2id's two sources supplies it. -/
theorem reference_spec (geometry : mid.argon2.Geometry) (pass : U32)
    (slice : Usize) (lane : U32) (index : Usize) (word : U64)
    (h64 : System.Platform.numBits = 64)
    (hl : 0 < geometry.lanes.val) (hlmax : geometry.lanes.val < 2 ^ 24)
    (hr : geometry.lane_reciprocal.val = reciprocal geometry.lanes.val)
    (hsegment : 2 ≤ geometry.segment_len.val)
    (hlen : geometry.lane_len.val = 4 * geometry.segment_len.val)
    (hmem : geometry.lane_len.val < wordBase) (hslice : slice.val < 4)
    (hfirst : firstIndex pass.val slice.val ≤ index.val) (hindex : index.val < geometry.segment_len.val) :
    geometry.reference pass slice lane index word ⦃ ref =>
      ref.1.val = referenceLane geometry.lanes.val pass.val slice.val lane.val word.val ∧
      ref.2.val =
        (referenceStart geometry.segment_len.val pass.val slice.val +
          referenceRank geometry.lanes.val geometry.segment_len.val pass.val slice.val lane.val
            index.val word.val) % (4 * geometry.segment_len.val) ⦄ := by
  let selected := referenceLane geometry.lanes.val pass.val slice.val lane.val word.val
  have hw : word.val < reciprocalBase := word.hBounds
  unfold mid.argon2.Geometry.reference
  apply WP.spec_bind (Pₘ := fun b => b = decide (pass.val = 0 ∧ slice.val = 0))
  · have hs : slice = 0#usize ↔ slice.val = 0 := by
      constructor <;> intro h <;> scalar_tac
    by_cases hp : pass = 0#u32
    · simp [hp, hs]
    · have hpv : pass.val ≠ 0 := by scalar_tac
      simp [hp, hpv]
  · intro b hb
    subst b
    apply WP.spec_bind (Pₘ := fun r => r.val = selected)
    · split
      · rename_i h
        simp_all [selected, referenceLane]
      · rename_i h
        step as ⟨upper, hupper, _⟩
        have hu : upper.val = word.val / wordBase := by rw [hupper, Nat.shiftRight_eq_div_pow]
        step as ⟨j2, hj2⟩
        have hj2' : j2.val = word.val / wordBase := by
          rw [hj2, UScalar.cast_val_eq, hu]
          apply Nat.mod_eq_of_lt
          apply (Nat.div_lt_iff_lt_mul (by decide : 0 < wordBase)).2
          exact hw
        apply WP.spec_mono (lane_of_spec geometry j2 hl hlmax hr)
        intro r hs
        have hnot : ¬ (pass.val = 0 ∧ slice.val = 0) := by simpa using h
        simpa [selected, referenceLane, hnot, hj2'] using hs
    · intro r hr'
      step as ⟨j1, hj1⟩
      have hj1' : j1.val = word.val % wordBase := by rw [hj1, UScalar.cast_val_eq]; rfl
      have hd : decide (r = lane) = decide (selected = lane.val) := by
        have hv : r = lane ↔ selected = lane.val := by
          rw [← hr']
          exact ⟨fun h => congrArg UScalar.val h, UScalar.eq_of_val_eq⟩
        simp [hv]
      have hforced (hp : pass.val = 0) (hs : slice.val = 0) : decide (r = lane) = true := by
        rw [hd]
        simp [selected, referenceLane, hp, hs]
      step with reference_index_spec geometry pass slice index j1 (decide (r = lane)) h64
        hsegment hlen hmem hslice hfirst hindex hforced as ⟨column, hcolumn⟩
      refine ⟨hr', ?_⟩
      simpa [referenceRank, selected, hd, hj1'] using hcolumn

/-- With the schedule's initialized prefixes, the indexes passed by an
extracted reference selection satisfy the memory wrapper's caller contract. -/
theorem reference_compressReady (geometry : mid.argon2.Geometry) (pass : U32)
    (slice : Usize) (lane : U32) (index : Usize) (word : U64)
    (h64 : System.Platform.numBits = 64)
    (hl : 0 < geometry.lanes.val) (hlmax : geometry.lanes.val < 2 ^ 24)
    (hr : geometry.lane_reciprocal.val = reciprocal geometry.lanes.val)
    (hsegment : 2 ≤ geometry.segment_len.val)
    (hlen : geometry.lane_len.val = 4 * geometry.segment_len.val)
    (hmem : geometry.lane_len.val < wordBase) (hslice : slice.val < 4)
    (hfirst : firstIndex pass.val slice.val ≤ index.val) (hindex : index.val < geometry.segment_len.val)
    (hlane : lane.val < geometry.lanes.val) :
    let segment := geometry.segment_len.val
    let destination := slice.val * segment + index.val
    let previous := previousColumn segment destination
    let set := initialized segment pass.val slice.val lane.val index.val
    geometry.reference pass slice lane index word ⦃ ref =>
      ref.1.val < geometry.lanes.val ∧ destination < 4 * segment ∧
      (if pass.val = 0 then destination = set lane.val else destination < set lane.val) ∧
      previous < set lane.val ∧ ref.2.val < set ref.1.val ∧
      previous ≠ destination ∧ (ref.1.val, ref.2.val) ≠ (lane.val, destination) ⦄ := by
  apply WP.spec_mono
    (reference_spec geometry pass slice lane index word h64 hl hlmax hr hsegment hlen hmem hslice hfirst hindex)
  intro ref ⟨hrefLane, hrefCol⟩
  let sameLane := decide (ref.1.val = lane.val)
  have hforced (hp : pass.val = 0) (hs : slice.val = 0) : sameLane = true := by
    simp [sameLane, hrefLane, referenceLane, hp, hs]
  have href : ref.1.val < geometry.lanes.val := by
    rw [hrefLane]
    unfold referenceLane
    split
    · exact hlane
    · exact Nat.mod_lt _ hl
  obtain ⟨hcount, _⟩ := referenceCount_bounds hsegment hslice hfirst hindex hforced
  obtain ⟨_, hoffset⟩ := referenceOrdinal_lt hcount (Nat.mod_lt word.val (by decide : 0 < wordBase))
  have hready := compressReady hsegment hslice hfirst hindex hlane href hoffset
  have hcol :
      ref.2.val = (referenceStart geometry.segment_len.val pass.val slice.val +
        referenceOrdinal (referenceCount geometry.segment_len.val pass.val slice.val index.val sameLane)
          (word.val % wordBase)) % (4 * geometry.segment_len.val) := by
    rw [hrefCol, referenceRank]
    simp [sameLane, hrefLane]
  rw [hcol]
  exact hready.2

/-- At any iteration of the quoted traversal, the actual extracted reference
selection supplies initialized and nonaliasing reads to the memory model.
The prefix lengths here come from running the seed and fill loops up to
this iteration. Both Argon2id address modes are covered by the arbitrary word. -/
theorem traversal_compressReady (geometry : mid.argon2.Geometry) (pass : U32)
    (slice : Usize) (lane : U32) (index : Usize) (word : U64)
    (h64 : System.Platform.numBits = 64)
    (hl : 0 < geometry.lanes.val) (hlmax : geometry.lanes.val < 2 ^ 24)
    (hr : geometry.lane_reciprocal.val = reciprocal geometry.lanes.val)
    (hsegment : 2 ≤ geometry.segment_len.val)
    (hlen : geometry.lane_len.val = 4 * geometry.segment_len.val)
    (hmem : geometry.lane_len.val < wordBase) (hslice : slice.val < 4)
    (hfirst : firstIndex pass.val slice.val ≤ index.val) (hindex : index.val < geometry.segment_len.val)
    (hlane : lane.val < geometry.lanes.val) :
    let segment := geometry.segment_len.val
    let destination := slice.val * segment + index.val
    let previous := previousColumn segment destination
    let set := prefixesBefore geometry.lanes.val segment pass.val slice.val lane.val index.val
    geometry.reference pass slice lane index word ⦃ ref =>
      ref.1.val < geometry.lanes.val ∧ destination < 4 * segment ∧
      (if pass.val = 0 then destination = set lane.val else destination < set lane.val) ∧
      previous < set lane.val ∧ ref.2.val < set ref.1.val ∧
      previous ≠ destination ∧ (ref.1.val, ref.2.val) ≠ (lane.val, destination) ⦄ := by
  apply WP.spec_mono (reference_compressReady geometry pass slice lane index word
    h64 hl hlmax hr hsegment hlen hmem hslice hfirst hindex hlane)
  intro ref h
  have href := h.1
  simpa only [prefixesBefore_eq_initialized hsegment hfirst hlane,
    prefixesBefore_eq_initialized hsegment hfirst href] using h


end Rind.Argon2
