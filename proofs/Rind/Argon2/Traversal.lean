module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Caller
public import Rind.Argon2.TraversalSpec
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Rind.Argon2

open rind.argon2 rind.argon2.low.generic.argon2

theorem count_spec {geometry : mid.argon2.Geometry} {memory : Argon2Memory} {set : Nat → Nat}
    (h : Holds geometry memory set) {lane : Usize} (hlane : lane.val < geometry.lanes.val) :
    memory.count lane ⦃ c => c.val = set lane.val ⦄ := by
  obtain ⟨_, hlength, hset⟩ := h
  have hl : lane.val < memory.set.length := by omega
  have := hset lane.val hlane
  simp only [Argon2Memory.count, List.getElem?_eq_getElem hl, Result.ofOption, WP.spec_ok]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] using this

theorem holds_set {geometry : mid.argon2.Geometry} {memory : Argon2Memory} {set : Nat → Nat}
    (h : Holds geometry memory set) {lane : Nat} (hlane : lane < geometry.lanes.val) (next : Usize)
    (blocks : Nat → Nat → Argon2Block) :
    Holds geometry { memory with set := memory.set.set lane next, blocks }
      (fun other => if other = lane then next.val else set other) := by
  obtain ⟨hlen, hlength, hset⟩ := h
  refine ⟨hlen, by simp [hlength], fun other hother => ?_⟩
  have := hset other hother
  by_cases heq : other = lane
  · subst heq
    simp [List.getD_eq_getElem?_getD, hlength, hother]
  · simp [List.getD_eq_getElem?_getD, Ne.symm heq, heq] at this ⊢
    exact this

theorem holds_write {geometry : mid.argon2.Geometry} {memory : Argon2Memory} {set : Nat → Nat}
    (h : Holds geometry memory set) (lane column : Nat) (block : Argon2Block) :
    Holds geometry (memory.write lane column block) set := h

/-- One compression, with the indexes `reference_compressReady` guarantees,
meets every assertion and sets the destination's block in pass zero. -/
theorem compress_spec {geometry : mid.argon2.Geometry} {memory : Argon2Memory} {set : Nat → Nat}
    (h : Holds geometry memory set) (g : low.Argon2Kernel) (pass : Nat)
    (lane column refLane refColumn : Usize)
    (hlen : geometry.lane_len.val = 4 * geometry.segment_len.val)
    (hmem : geometry.lane_len.val < wordBase)
    (hlane : lane.val < geometry.lanes.val) (hrefLane : refLane.val < geometry.lanes.val)
    (hcolumn : column.val < 4 * geometry.segment_len.val)
    (hdest : if pass = 0 then column.val = set lane.val else column.val < set lane.val)
    (hprev : previousColumn geometry.segment_len.val column.val < set lane.val)
    (href : refColumn.val < set refLane.val)
    (hne : previousColumn geometry.segment_len.val column.val ≠ column.val)
    (hrefne : (refLane.val, refColumn.val) ≠ (lane.val, column.val)) :
    memory.compress g (lane, column) (refLane, refColumn) ⦃ memory' =>
      Holds geometry memory'
        (fun other => if pass = 0 ∧ other = lane.val then set other + 1 else set other) ⦄ := by
  have hholds := h
  obtain ⟨hlane_len, _, _⟩ := h
  unfold Argon2Memory.compress
  simp only
  apply WP.spec_bind (Pₘ := fun previous : Usize =>
    previous.val = previousColumn geometry.segment_len.val column.val)
  · split
    · rename_i hz
      have : memory.lane_len.val = 4 * geometry.segment_len.val := by rw [hlane_len, hlen]
      step as ⟨previous, hp⟩
      simp [previousColumn, hz, hp, this]
    · rename_i hz
      step as ⟨previous, hp⟩
      simp [previousColumn, hz, hp]
  · intro previous hprevious
    step with count_spec hholds hlane as ⟨c, hc⟩
    have hc_le : column.val ≤ c.val := by
      rw [hc]; split at hdest <;> omega
    have hassert : column < memory.lane_len ∧ column ≤ c ∧ previous < c := by
      have : memory.lane_len.val = 4 * geometry.segment_len.val := by rw [hlane_len, hlen]
      refine ⟨?_, ?_, ?_⟩ <;> scalar_tac
    simp only [massert, hassert, and_self, ite_true, bind_ok]
    step with count_spec hholds hrefLane as ⟨rc, hrc⟩
    have hrassert : refColumn < rc := by scalar_tac
    simp only [hrassert, ite_true, bind_ok]
    have hne' : previous ≠ column ∧ (refLane, refColumn) ≠ (lane, column) := by
      constructor
      · intro heq; apply hne; rw [← hprevious, heq]
      · intro heq; apply hrefne; simp_all
    split
    case isFalse h => exact absurd hne' h
    simp only [bind_ok]
    split
    · rename_i heq
      have hcv : column.val = c.val := by rw [heq]
      have hp : pass = 0 := by
        by_contra hp
        simp only [hp, ite_false] at hdest
        omega
      have hcb : c.val < wordBase := by omega
      step as ⟨next, hnext⟩
      let out := low.argon2G g (memory.blocks lane.val previous.val)
        (memory.blocks refLane.val refColumn.val)
      have := holds_set (holds_write hholds lane.val column.val out) hlane next
        (memory.write lane.val column.val out).blocks
      refine ⟨this.1, this.2.1, fun other hother => ?_⟩
      refine (this.2.2 other hother).trans ?_
      by_cases ho : other = lane.val
      · subst ho; simp [hp, hnext, hc]
      · simp [ho]
    · rename_i hneq
      have hp : pass ≠ 0 := by
        intro hp
        simp only [hp, ite_true] at hdest
        exact hneq (UScalar.eq_of_val_eq (by omega))
      simp only [WP.spec_ok]
      have := holds_write hholds lane.val column.val
        (low.argon2Xor (memory.blocks lane.val column.val) (low.argon2G g
          (memory.blocks lane.val previous.val) (memory.blocks refLane.val refColumn.val)))
      simpa [hp] using this

/-- The geometry bounds every traversal theorem assumes, which
`geometry_valid` derives from an accepted cost. -/
structure Valid (geometry : mid.argon2.Geometry) : Prop where
  lanes_pos : 0 < geometry.lanes.val
  lanes_lt : geometry.lanes.val < 2 ^ 24
  reciprocal : geometry.lane_reciprocal.val = reciprocal geometry.lanes.val
  segment : 2 ≤ geometry.segment_len.val
  lane_len : geometry.lane_len.val = 4 * geometry.segment_len.val
  total : geometry.lanes.val * geometry.lane_len.val < wordBase

theorem Valid.lane_len_lt {geometry : mid.argon2.Geometry} (hv : Valid geometry) :
    geometry.lane_len.val < wordBase :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hv.lanes_pos) hv.total

theorem holds_congr {geometry : mid.argon2.Geometry} {memory : Argon2Memory} {set set' : Nat → Nat}
    (h : Holds geometry memory set) (heq : ∀ other < geometry.lanes.val, set other = set' other) :
    Holds geometry memory set' :=
  ⟨h.1, h.2.1, fun other hother => (h.2.2 other hother).trans (heq other hother)⟩

/-- Counting up the address input never panics: word 6 wraps. -/
theorem next_addresses_spec (g : low.Argon2Kernel) (input : Argon2Block) :
    mid.argon2.next_addresses g input ⦃ _ => True ⦄ := by
  unfold mid.argon2.next_addresses
  step as ⟨word, _⟩
  step as ⟨counted, _⟩
  step as ⟨updated, _⟩
  simp [low.generic.argon2.Argon2Kernel.g]

/-- The previous block is set at every destination the schedule visits. -/
theorem previous_lt {segment pass slice lane index : Nat} (hsegment : 2 ≤ segment)
    (hslice : slice < 4) (hfirst : firstIndex pass slice ≤ index) (hindex : index < segment) :
    previousColumn segment (slice * segment + index) <
      initialized segment pass slice lane index lane := by
  have hforced : pass = 0 → slice = 0 → decide (lane = lane) = true := by simp
  obtain ⟨hcount, _⟩ := referenceCount_bounds hsegment hslice hfirst hindex hforced
  exact (compressReady (lanes := lane + 1) (referenceLane := lane) (offset := 0) hsegment hslice
    hfirst hindex (by omega) (by omega) hcount).2.2.2.2.1

theorem block_spec {geometry : mid.argon2.Geometry} {memory : Argon2Memory} {set : Nat → Nat}
    (h : Holds geometry memory set) {lane column : Usize} (hlane : lane.val < geometry.lanes.val)
    (hcolumn : column.val < set lane.val) :
    memory.block lane column ⦃ _ => True ⦄ := by
  unfold Argon2Memory.block
  step with count_spec h hlane as ⟨c, hc⟩
  have : column < c := by scalar_tac
  simp [massert, this]

/-- One iteration of a segment's loop compresses the next destination. -/
theorem fill_segment_body_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (h64 : System.Platform.numBits = 64) (g : low.Argon2Kernel) (pass : U32) (slice : Usize)
    (lane : U32) (independent : Bool) (iter : core.ops.range.Range Usize)
    (memory : Argon2Memory) (input addresses : Argon2Block)
    (hslice : slice.val < 4) (hlane : lane.val < geometry.lanes.val)
    (hfirst : firstIndex pass.val slice.val ≤ iter.start.val) (hlt : iter.start.val < iter.end.val)
    (hend : iter.end = geometry.segment_len)
    (h : Holds geometry memory
      (initialized geometry.segment_len.val pass.val slice.val lane.val iter.start.val)) :
    mid.argon2.Geometry.fill_segment_loop.body geometry.lanes geometry.lane_reciprocal
      geometry.passes geometry.segment_len geometry.lane_len g pass slice lane independent iter
      memory input addresses ⦃ r => ∃ iter' memory' input' addresses',
        r = .cont (iter', memory', input', addresses') ∧ iter'.start.val = iter.start.val + 1 ∧
        iter'.end = iter.end ∧ Holds geometry memory'
          (initialized geometry.segment_len.val pass.val slice.val lane.val (iter.start.val + 1)) ⦄ := by
  have hsegment := hv.segment
  have hlen := hv.lane_len
  have hmem := hv.lane_len_lt
  have hindex : iter.start.val < geometry.segment_len.val := by rw [← hend]; exact hlt
  have hslice_mul : slice.val * geometry.segment_len.val ≤ 3 * geometry.segment_len.val :=
    Nat.mul_le_mul_right _ (by omega)
  unfold mid.argon2.Geometry.fill_segment_loop.body mid.argon2.ADDRESSES_PER_BLOCK
  step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt as ⟨o, iter1, ho, hst, hen⟩
  subst ho
  simp only
  step as ⟨base, hbase⟩
  step as ⟨column, hcolumn⟩
  have hcolumn' : column.val = slice.val * geometry.segment_len.val + iter.start.val := by
    rw [hcolumn, hbase]
  have hprev := previous_lt (lane := lane.val) hsegment hslice hfirst hindex
  apply WP.spec_bind (Pₘ := fun t : Argon2Block × Argon2Block × core.ops.range.Range Usize × U64 =>
    t.2.2.1 = iter1)
  · split
    · step as ⟨wordIndex, hwordIndex⟩
      have hwi : wordIndex.val < 128 := by
        rw [hwordIndex]; exact Nat.mod_lt _ (by simp)
      apply WP.spec_bind (Pₘ := fun _ => True)
      · split
        · apply WP.spec_bind (next_addresses_spec g input)
          rintro ⟨addresses3, input3⟩ _
          simp
        · simp
      · rintro ⟨input2, addresses2⟩ _
        step with Array.index_usize_spec addresses2 wordIndex (by simp; omega)
    · apply WP.spec_bind (Pₘ := fun previous : Usize =>
        previous.val = previousColumn geometry.segment_len.val column.val)
      · split
        · rename_i hz
          step as ⟨previous, hp⟩
          simp [previousColumn, hp, hlen, hz]
        · step as ⟨previous, hp⟩
          simp only [previousColumn]
          split <;> omega
      · intro previous hprevious
        step as ⟨wideLane, hwideLane⟩
        have hwl : wideLane.val = lane.val := by rw [hwideLane]; scalar_tac
        have hprev' : previous.val < initialized geometry.segment_len.val pass.val slice.val lane.val
            iter.start.val wideLane.val := by rw [hprevious, hcolumn', hwl]; exact hprev
        step with block_spec h (lane := wideLane) (by omega) hprev' as ⟨b⟩
        step with Array.index_usize_spec b 0#usize (by simp)
        simp [low.ct.into_public]
  · rintro ⟨input1, addresses1, iter2, random⟩ hiter
    simp only at hiter
    subst hiter
    have hgeometry : mid.argon2.Geometry.mk geometry.lanes geometry.lane_reciprocal
        geometry.passes geometry.segment_len geometry.lane_len = geometry := rfl
    simp only [hgeometry]
    step with reference_compressReady geometry pass slice lane iter.start random h64 hv.lanes_pos
      hv.lanes_lt hv.reciprocal hsegment hlen hmem hslice hfirst hindex hlane as ⟨refLane, refColumn, hrefLane, hdestination, hdest, hprevious, hrefColumn, hne, hrefne⟩
    step as ⟨wideLane, hwideLane⟩
    have hwl : wideLane.val = lane.val := by rw [hwideLane]; scalar_tac
    step as ⟨wideRef, hwideRef⟩
    have hwr : wideRef.val = refLane.val := by rw [hwideRef]; scalar_tac
    rw [← hcolumn'] at hdestination hdest hprevious hne hrefne
    step with compress_spec h g pass.val wideLane column wideRef refColumn hlen hmem (by omega)
      (by omega) hdestination (by rw [hwl]; exact hdest) (by rw [hwl]; exact hprevious)
      (by rw [hwr]; exact hrefColumn) hne (by rw [hwl, hwr]; exact hrefne) as ⟨memory1, hmemory1⟩
    refine ⟨_, memory1, input1, addresses1, rfl, hst, hen, holds_congr hmemory1 ?_⟩
    intro other _
    rw [initialized_step, hwl]

/-- A segment's loop compresses each remaining destination in order. -/
theorem fill_segment_loop_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (h64 : System.Platform.numBits = 64) (g : low.Argon2Kernel) (pass : U32) (slice : Usize)
    (lane : U32) (independent : Bool) (iter : core.ops.range.Range Usize)
    (memory : Argon2Memory) (input addresses : Argon2Block)
    (hslice : slice.val < 4) (hlane : lane.val < geometry.lanes.val)
    (hfirst : firstIndex pass.val slice.val ≤ iter.start.val) (hle : iter.start.val ≤ iter.end.val)
    (hend : iter.end = geometry.segment_len)
    (h : Holds geometry memory
      (initialized geometry.segment_len.val pass.val slice.val lane.val iter.start.val)) :
    mid.argon2.Geometry.fill_segment_loop iter geometry.lanes geometry.lane_reciprocal
      geometry.passes geometry.segment_len geometry.lane_len g memory pass slice lane independent
      input addresses ⦃ memory' => Holds geometry memory'
        (initialized geometry.segment_len.val pass.val slice.val lane.val geometry.segment_len.val) ⦄ := by
  unfold mid.argon2.Geometry.fill_segment_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => firstIndex pass.val slice.val ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧
      x.1.end = geometry.segment_len ∧
      Holds geometry x.2.1
        (initialized geometry.segment_len.val pass.val slice.val lane.val x.1.start.val))
  · rintro ⟨iter1, memory1, input1, addresses1⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    by_cases hlt : iter1.start.val < iter1.end.val
    · apply WP.spec_mono (fill_segment_body_spec geometry hv h64 g pass slice lane independent iter1
        memory1 input1 addresses1 hslice hlane h1 hlt h3 h4)
      rintro r ⟨iter', memory', input', addresses', rfl, hs, he, hh⟩
      have he' : iter'.end.val = iter1.end.val := by rw [he]
      simp only
      exact ⟨⟨by omega, by omega, by rw [he, h3], by rw [hs]; exact hh⟩, by omega⟩
    · unfold mid.argon2.Geometry.fill_segment_loop.body
      step with core.iter.range.IteratorRange.next_Usize_none_spec iter1 (by omega) as ⟨o, iter', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have : iter1.start.val = geometry.segment_len.val := by rw [← h3]; omega
      rw [this] at h4
      exact h4
  · exact ⟨hfirst, hle, hend, h⟩

/-- A segment's fill compresses every destination it owns: the seed blocks'
two on the first pass's first slice excepted, as `firstIndex` says. -/
theorem fill_segment_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (h64 : System.Platform.numBits = 64) (g : low.Argon2Kernel) (pass : U32) (slice : Usize)
    (lane : U32) (memory : Argon2Memory)
    (hslice : slice.val < 4) (hlane : lane.val < geometry.lanes.val)
    (h : Holds geometry memory (initialized geometry.segment_len.val pass.val slice.val lane.val
      (firstIndex pass.val slice.val))) :
    geometry.fill_segment g memory pass slice lane ⦃ memory' => Holds geometry memory'
      (initialized geometry.segment_len.val pass.val slice.val lane.val geometry.segment_len.val) ⦄ := by
  have hsegment := hv.segment
  have htotal := hv.total
  unfold mid.argon2.Geometry.fill_segment
  apply WP.spec_bind (Pₘ := fun _ => True)
  · split
    · unfold mid.argon2.SYNC_POINTS
      step as ⟨half, _⟩
    · simp
  · intro independent _
    apply WP.spec_bind (Pₘ := fun t : mid.argon2.Geometry × Argon2Block => t.1 = geometry)
    · split
      · step as ⟨s, back, hs, hslen, _⟩
        step as ⟨wpass, _⟩
        step as ⟨wlane, _⟩
        step as ⟨wslice, _⟩
        step as ⟨lanes, hlanes⟩
        have hl : lanes.val = geometry.lanes.val := by rw [hlanes]; scalar_tac
        step as ⟨total, htotal'⟩
        step as ⟨wtotal, _⟩
        step as ⟨wpasses, _⟩
        step as ⟨wtype, _⟩
        step as ⟨s1, hs1⟩
        step as ⟨s2, _⟩
      · simp
    · rintro ⟨self1, input⟩ hself
      simp only at hself
      subst self1
      apply WP.spec_bind (Pₘ := fun first : Usize => first.val = firstIndex pass.val slice.val)
      · split
        · rename_i hp
          have hp' : pass.val = 0 := by scalar_tac
          split
          · rename_i hs
            have hs' : slice.val = 0 := by scalar_tac
            simp [firstIndex, hp', hs']
          · rename_i hs
            have hs' : slice.val ≠ 0 := fun h => hs (by scalar_tac)
            simp [firstIndex, hs']
        · rename_i hp
          have hp' : pass.val ≠ 0 := fun h => hp (by scalar_tac)
          simp [firstIndex, hp']
      · intro first hfirst
        apply WP.spec_bind (Pₘ := fun _ => True)
        · split
          · split
            · apply WP.spec_bind (next_addresses_spec g input)
              rintro ⟨addresses1, input2⟩ _
              simp
            · simp
          · simp
        · rintro ⟨input1, addresses⟩ _
          apply fill_segment_loop_spec geometry hv h64 g pass slice lane independent _ memory input1
            addresses hslice hlane (by simp [hfirst]) (by simp [hfirst]; unfold firstIndex; split <;> omega)
            rfl (by simpa [hfirst] using h)

theorem geometry_eta (geometry : mid.argon2.Geometry) :
    mid.argon2.Geometry.mk geometry.lanes geometry.lane_reciprocal geometry.passes
      geometry.segment_len geometry.lane_len = geometry := rfl

/-- One slice fills each lane's segment in turn. -/
theorem fill_lanes_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (h64 : System.Platform.numBits = 64) (g : low.Argon2Kernel) (pass : U32) (slice : Usize)
    (iter : core.ops.range.Range U32) (memory : Argon2Memory) (hslice : slice.val < 4)
    (hle : iter.start.val ≤ iter.end.val) (hend : iter.end = geometry.lanes)
    (h : Holds geometry memory (initialized geometry.segment_len.val pass.val slice.val iter.start.val
      (firstIndex pass.val slice.val))) :
    mid.argon2.Geometry.fill_loop1_loop0_loop0 iter geometry.lanes geometry.lane_reciprocal
      geometry.passes geometry.segment_len geometry.lane_len g memory pass slice ⦃ memory' =>
        Holds geometry memory' (initialized geometry.segment_len.val pass.val slice.val
          geometry.lanes.val (firstIndex pass.val slice.val)) ⦄ := by
  unfold mid.argon2.Geometry.fill_loop1_loop0_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ x.1.end.val ∧ x.1.end = geometry.lanes ∧
      Holds geometry x.2 (initialized geometry.segment_len.val pass.val slice.val x.1.start.val
        (firstIndex pass.val slice.val)))
  · rintro ⟨iter1, memory1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold mid.argon2.Geometry.fill_loop1_loop0_loop0.body
    by_cases hlt : iter1.start.val < iter1.end.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec iter1 hlt as ⟨o, iter', ho, hs, he⟩
      subst ho
      simp only [geometry_eta]
      have hlane : iter1.start.val < geometry.lanes.val := by rw [← h2]; exact hlt
      step with fill_segment_spec geometry hv h64 g pass slice iter1.start memory1 hslice hlane h3
        as ⟨memory2, hmemory2⟩
      have he' : iter'.end.val = iter1.end.val := by rw [he]
      refine ⟨by omega, by rw [he, h2], ?_, by omega⟩
      rw [hs]
      exact holds_congr hmemory2 fun other _ => initialized_nextLane hv.segment
    · step with core.iter.range.IteratorRange.next_U32_none_spec iter1 (by omega) as ⟨o, iter', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have : iter1.start.val = geometry.lanes.val := by rw [← h2]; omega
      rw [this] at h3
      exact h3
  · exact ⟨hle, hend, h⟩

/-- One pass fills its four slices in turn. -/
theorem fill_slices_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (h64 : System.Platform.numBits = 64) (g : low.Argon2Kernel) (pass : U32)
    (iter : core.ops.range.Range Usize) (memory : Argon2Memory)
    (hle : iter.start.val ≤ 4) (hend : iter.end.val = 4)
    (h : Holds geometry memory (initialized geometry.segment_len.val pass.val iter.start.val 0
      (firstIndex pass.val iter.start.val))) :
    mid.argon2.Geometry.fill_loop1_loop0 iter geometry.lanes geometry.lane_reciprocal
      geometry.passes geometry.segment_len geometry.lane_len g memory pass ⦃ memory' =>
        Holds geometry memory' (initialized geometry.segment_len.val (pass.val + 1) 0 0
          (firstIndex (pass.val + 1) 0)) ⦄ := by
  unfold mid.argon2.Geometry.fill_loop1_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ 4 ∧ x.1.end.val = 4 ∧
      Holds geometry x.2 (initialized geometry.segment_len.val pass.val x.1.start.val 0
        (firstIndex pass.val x.1.start.val)))
  · rintro ⟨iter1, memory1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold mid.argon2.Geometry.fill_loop1_loop0.body
    by_cases hlt : iter1.start.val < iter1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec iter1 hlt as ⟨o, iter', ho, hs, he⟩
      subst ho
      simp only
      step with fill_lanes_spec geometry hv h64 g pass iter1.start ⟨0#u32, geometry.lanes⟩ memory1
        (by omega) (by simp) rfl (by simpa using h3) as ⟨memory2, hmemory2⟩
      have he' : iter'.end.val = iter1.end.val := by rw [he]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hs]
      exact holds_congr hmemory2 fun other hother => by
        rw [← initialized_nextSlice hother hv.segment]
        simp [initialized, hother]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec iter1 (by omega) as ⟨o, iter', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have : iter1.start.val = 4 := by omega
      rw [this] at h3
      exact holds_congr h3 fun other _ => initialized_afterPass hv.segment
  · exact ⟨hle, hend, h⟩

/-- The passes, from the seeded memory on, leave every lane fully set. -/
theorem fill_passes_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (h64 : System.Platform.numBits = 64) (g : low.Argon2Kernel)
    (iter : core.ops.range.Range U32) (memory : Argon2Memory)
    (hle : iter.start.val ≤ iter.end.val)
    (h : Holds geometry memory (initialized geometry.segment_len.val iter.start.val 0 0
      (firstIndex iter.start.val 0))) :
    mid.argon2.Geometry.fill_loop1 iter geometry.lanes geometry.lane_reciprocal
      geometry.passes geometry.segment_len geometry.lane_len g memory ⦃ memory' =>
        Holds geometry memory' (initialized geometry.segment_len.val iter.end.val 0 0
          (firstIndex iter.end.val 0)) ⦄ := by
  unfold mid.argon2.Geometry.fill_loop1
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ x.1.end.val ∧ x.1.end = iter.end ∧
      Holds geometry x.2 (initialized geometry.segment_len.val x.1.start.val 0 0
        (firstIndex x.1.start.val 0)))
  · rintro ⟨iter1, memory1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold mid.argon2.Geometry.fill_loop1.body
    by_cases hlt : iter1.start.val < iter1.end.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec iter1 hlt as ⟨o, iter', ho, hs, he⟩
      subst ho
      simp only
      unfold mid.argon2.SYNC_POINTS
      step with fill_slices_spec geometry hv h64 g iter1.start ⟨0#usize, 4#usize⟩ memory1
        (by simp) (by simp) (by simpa using h3) as ⟨memory2, hmemory2⟩
      have he' : iter'.end.val = iter1.end.val := by rw [he]
      refine ⟨by omega, by rw [he, h2], ?_, by omega⟩
      rw [hs]
      exact hmemory2
    · step with core.iter.range.IteratorRange.next_U32_none_spec iter1 (by omega) as ⟨o, iter', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have : iter1.start.val = iter.end.val := by rw [← h2]; omega
      rw [this] at h3
      exact h3
  · exact ⟨hle, rfl, h⟩

/-- A push below the lane's length sets the lane's next block. -/
theorem push_spec {geometry : mid.argon2.Geometry} {memory : Argon2Memory} {set : Nat → Nat}
    (h : Holds geometry memory set) (hmem : geometry.lane_len.val < wordBase) {lane : Usize}
    (hlane : lane.val < geometry.lanes.val) (hroom : set lane.val < geometry.lane_len.val)
    (block : Argon2Block) :
    memory.push lane block ⦃ memory' =>
      Holds geometry memory' (fun other => if other = lane.val then set other + 1 else set other) ⦄ := by
  have hholds := h
  obtain ⟨hlane_len, _, _⟩ := h
  unfold Argon2Memory.push
  step with count_spec hholds hlane as ⟨c, hc⟩
  have hassert : c < memory.lane_len := by rw [hlane_len]; scalar_tac
  simp only [massert, hassert, ite_true, bind_ok]
  step as ⟨next, hnext⟩
  have := holds_set (holds_write hholds lane.val c.val block) hlane next
    (memory.write lane.val c.val block).blocks
  refine ⟨this.1, this.2.1, fun other hother => (this.2.2 other hother).trans ?_⟩
  by_cases ho : other = lane.val
  · subst ho; simp [hnext, hc]
  · simp [ho]

/-- One lane's two seed blocks. -/
theorem fill_seedColumns_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (h0 : Std.Array U8 64#usize) (lane : U32) (hlane : lane.val < geometry.lanes.val)
    (iter : core.ops.range.Range U32) (memory : Argon2Memory)
    (hle : iter.start.val ≤ 2) (hend : iter.end.val = 2)
    (h : Holds geometry memory
      (fun other => if other < lane.val then 2 else if other = lane.val then iter.start.val else 0)) :
    mid.argon2.Geometry.fill_loop0_loop0 iter memory h0 lane ⦃ memory' =>
      Holds geometry memory' (fun other => if other < lane.val + 1 then 2 else 0) ⦄ := by
  have hmem := hv.lane_len_lt
  have hlen := hv.lane_len
  have hsegment := hv.segment
  unfold mid.argon2.Geometry.fill_loop0_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ 2 ∧ x.1.end.val = 2 ∧ Holds geometry x.2
      (fun other => if other < lane.val then 2 else if other = lane.val then x.1.start.val else 0))
  · rintro ⟨iter1, memory1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold mid.argon2.Geometry.fill_loop0_loop0.body
    by_cases hlt : iter1.start.val < iter1.end.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec iter1 hlt as ⟨o, iter', ho, hs, he⟩
      subst ho
      simp only
      step as ⟨wideLane, hwideLane⟩
      have hwl : wideLane.val = lane.val := by rw [hwideLane]; scalar_tac
      simp only [mid.argon2.seed_block, bind_ok]
      step with push_spec h3 hmem (lane := wideLane) (by omega) (by simp [hwl]; omega) _
        as ⟨memory2, hmemory2⟩
      have he' : iter'.end.val = iter1.end.val := by rw [he]
      refine ⟨by omega, by omega, holds_congr hmemory2 fun other _ => ?_, by omega⟩
      rw [hs, hwl]
      by_cases ho : other = lane.val
      · subst ho; simp
      · simp [ho]
    · step with core.iter.range.IteratorRange.next_U32_none_spec iter1 (by omega) as ⟨o, iter', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have : iter1.start.val = 2 := by omega
      refine holds_congr h3 fun other _ => ?_
      rw [this]
      by_cases ho : other = lane.val
      · subst ho; simp
      · by_cases hl : other < lane.val
        · simp [hl, show other < lane.val + 1 by omega]
        · simp [hl, ho, show ¬ other < lane.val + 1 by omega]
  · exact ⟨hle, hend, h⟩

/-- Seeding pushes two blocks per lane, setting each lane's first two. -/
theorem fill_seed_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (h0 : Std.Array U8 64#usize) (iter : core.ops.range.Range U32) (memory : Argon2Memory)
    (hle : iter.start.val ≤ iter.end.val) (hend : iter.end = geometry.lanes)
    (h : Holds geometry memory (fun other => if other < iter.start.val then 2 else 0)) :
    mid.argon2.Geometry.fill_loop0 iter memory h0 ⦃ memory' =>
      Holds geometry memory' (fun _ => 2) ⦄ := by
  unfold mid.argon2.Geometry.fill_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ x.1.end.val ∧ x.1.end = geometry.lanes ∧
      Holds geometry x.2 (fun other => if other < x.1.start.val then 2 else 0))
  · rintro ⟨iter1, memory1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold mid.argon2.Geometry.fill_loop0.body
    by_cases hlt : iter1.start.val < iter1.end.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec iter1 hlt as ⟨o, iter', ho, hs, he⟩
      subst ho
      simp only
      have hlane : iter1.start.val < geometry.lanes.val := by rw [← h2]; exact hlt
      step with fill_seedColumns_spec geometry hv h0 iter1.start hlane ⟨0#u32, 2#u32⟩ memory1
        (by simp) (by simp) (holds_congr h3 fun other _ => by
          by_cases hl : other < iter1.start.val
          · simp [hl]
          · by_cases ho : other = iter1.start.val <;> simp [hl, ho]) as ⟨memory2, hmemory2⟩
      have he' : iter'.end.val = iter1.end.val := by rw [he]
      refine ⟨by omega, by rw [he, h2], ?_, by omega⟩
      rw [hs]
      exact hmemory2
    · step with core.iter.range.IteratorRange.next_U32_none_spec iter1 (by omega) as ⟨o, iter', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have : iter1.start.val = geometry.lanes.val := by rw [← h2]; omega
      exact holds_congr h3 fun other hother => by simp [this, hother]
  · exact ⟨hle, hend, h⟩

/-- `Geometry::fill` from freshly allocated memory meets every assertion of the
memory wrapper, so each `Argon2Memory::compress` reads two set blocks, neither
of them its destination, and leaves every block of every lane set. -/
theorem fill_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (h64 : System.Platform.numBits = 64) (hpasses : 0 < geometry.passes.val)
    (g : low.Argon2Kernel) (memory : Argon2Memory) (h0 : Std.Array U8 64#usize)
    (h : Holds geometry memory (fun _ => 0)) :
    geometry.fill g memory h0 ⦃ memory' => Holds geometry memory' (fun _ => geometry.lane_len.val) ⦄ := by
  unfold mid.argon2.Geometry.fill
  step with fill_seed_spec geometry hv h0 ⟨0#u32, geometry.lanes⟩ memory (by simp) rfl (by simpa using h)
    as ⟨seeded, hseeded⟩
  step with fill_passes_spec geometry hv h64 g ⟨0#u32, geometry.passes⟩ seeded (by simp)
    (holds_congr hseeded fun other _ => by simp [initialized, firstIndex]) as ⟨filled, hfilled⟩
  refine holds_congr hfilled fun other _ => ?_
  simp [initialized, Nat.ne_of_gt hpasses, hv.lane_len]

/-- Every cost `Params::new` accepts is legal. -/
theorem params_new_legal (memory passes lanes : U32) :
    high.argon2.Params.new memory passes lanes ⦃ r => ∀ params, r = .Ok params → Legal params ⦄ := by
  unfold high.argon2.Params.new
  split
  · simp
  · rename_i hp
    split
    · simp
    · rename_i hl
      step as ⟨max, hmax, _⟩
      have hmaxv : max.val = 2 ^ 24 := by simp [hmax, Nat.shiftLeft_eq, U32.size, U32.numBits]
      split
      · simp
      · rename_i hlmax
        step as ⟨wideMemory, hwMem⟩
        step as ⟨wideLanes, hwLanes⟩
        have hwMemVal : wideMemory.val = memory.val := by rw [hwMem, U32.cast_U64_val_eq]
        have hwLanesVal : wideLanes.val = lanes.val := by rw [hwLanes, U32.cast_U64_val_eq]
        step as ⟨min, hmin⟩
        split
        · simp
        · rename_i hcompare
          simp only [WP.spec_ok, core.result.Result.Ok.injEq, forall_eq']
          refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac

/-- RFC 9106's two recommended costs are legal. -/
theorem recommended_legal :
    high.argon2.Params.FIRST_RECOMMENDED ⦃ params => Legal params ⦄ ∧
      high.argon2.Params.SECOND_RECOMMENDED ⦃ params => Legal params ⦄ := by
  constructor
  · unfold high.argon2.Params.FIRST_RECOMMENDED
    step as ⟨memory, hmemory, _⟩
    have : memory.val = 2 ^ 21 := by simp [hmemory, Nat.shiftLeft_eq, U32.size, U32.numBits]
    simp [Legal, this]
  · unfold high.argon2.Params.SECOND_RECOMMENDED
    step as ⟨memory, hmemory, _⟩
    have : memory.val = 2 ^ 16 := by simp [hmemory, Nat.shiftLeft_eq, U32.size, U32.numBits]
    simp [Legal, this]

/-- The geometry of a legal cost meets the traversal's bounds. -/
theorem geometry_valid (params : high.argon2.Params) (hp : Legal params) :
    params.cost ⦃ cost => mid.argon2.Geometry.new cost ⦃ geometry =>
      Valid geometry ∧ geometry.lanes = params.lanes ∧ geometry.passes = params.passes ∧
        0 < geometry.passes.val ⦄ ⦄ := by
  obtain ⟨hpasses, hl, hlmax, hm⟩ := hp
  simp only [high.argon2.Params.cost, WP.spec_ok]
  apply WP.spec_mono (geometry_new_spec _ hl hlmax hm)
  rintro geometry ⟨hlanes, hpasses', hsegment, hlen, hrecip⟩
  have ⟨hseg2, hrounded⟩ := segmentLength_bounds _ _ hl hm
  have hmemory : params.memory_kib.val < wordBase := params.memory_kib.hBounds
  simp only at hlanes hpasses' hsegment hrecip
  refine ⟨⟨by rw [hlanes]; exact hl, by rw [hlanes]; exact hlmax, by rw [hrecip, hlanes],
    by rw [hsegment]; exact hseg2, hlen, ?_⟩, hlanes, hpasses', by rw [hpasses']; exact hpasses⟩
  rw [hlanes, hlen, hsegment]
  omega

/-- The memory `Argon2Memory::new` returns sets no block. -/
theorem new_holds {geometry : mid.argon2.Geometry} {lanes : Usize} {memory : Argon2Memory}
    (hlanes : lanes.val = geometry.lanes.val)
    (h : Argon2Memory.new lanes geometry.lane_len = ok (.Ok memory)) :
    Holds geometry memory (fun _ => 0) := by
  simp only [Argon2Memory.new] at h
  split at h
  · simp only [ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    refine ⟨rfl, by simp [hlanes], fun other hother => ?_⟩
    simp [List.getD_eq_getElem?_getD, hlanes, hother]
  · simp at h

/-- On x86_64 and aarch64, for every cost a caller can construct, the actual
Rust traversal, seeding and every pass, slice, lane, and segment index,
meets every assertion of the memory wrapper from the memory it allocates on:
each `Argon2Memory::compress` call's inputs are set blocks, neither one its
destination, and each `push` and `block` stays inside the set prefix. It
ends with every block of every lane set, which the final xor reads. -/
theorem traversal_spec (params : high.argon2.Params) (hp : Legal params)
    (h64 : System.Platform.numBits = 64) (g : low.Argon2Kernel) (h0 : Std.Array U8 64#usize) :
    params.cost ⦃ cost => mid.argon2.Geometry.new cost ⦃ geometry =>
      ∀ lanes memory, lanes.val = cost.lanes.val →
        Argon2Memory.new lanes geometry.lane_len = ok (.Ok memory) →
        geometry.fill g memory h0 ⦃ memory' =>
          Holds geometry memory' (fun _ => geometry.lane_len.val) ⦄ ⦄ ⦄ := by
  have hvalid := geometry_valid params hp
  simp only [high.argon2.Params.cost, WP.spec_ok] at hvalid ⊢
  apply WP.spec_mono hvalid
  rintro geometry ⟨hv, hlanes, _, hpasses⟩ lanes memory hl hnew
  exact fill_spec geometry hv h64 hpasses g memory h0
    (new_holds (by rw [hl, hlanes]) hnew)

end Rind.Argon2
