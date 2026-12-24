module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Caller
public import Rind.Argon2.Hash
public import Rind.Argon2.Addresses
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
meets every assertion and implements the pass-dependent matrix update. -/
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
        (fun other => if pass = 0 ∧ other = lane.val then set other + 1 else set other) ∧
      memory'.blocks = (matrixStep (low.argon2G g) memory.blocks geometry.segment_len.val
        pass lane.val column.val refLane.val refColumn.val).read ⦄ := by
  have hholds := h
  obtain ⟨hlane_len, _, _⟩ := h
  unfold Argon2Memory.compress
  simp only [g.correct, bind_ok]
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
      refine ⟨⟨this.1, this.2.1, fun other hother => ?_⟩,
        by simp only [matrixStep, hp, ite_true, hprevious, Argon2Memory.write]⟩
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
      exact ⟨by simpa [hp] using this,
        by simp only [matrixStep, hp, ite_false, hprevious, Argon2Memory.write]⟩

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

/-- The previous block is set at every destination the schedule visits. -/
theorem previous_lt {segment pass slice index : Nat} (hsegment : 2 ≤ segment)
    (hslice : slice < 4) (hfirst : firstIndex pass slice ≤ index) (hindex : index < segment) :
    previousColumn segment (slice * segment + index) <
      if pass = 0 then slice * segment + index else 4 * segment := by
  have hforced : pass = 0 → slice = 0 → decide (0 = 0) = true := by simp
  obtain ⟨hcount, _⟩ := referenceCount_bounds hsegment hslice hfirst hindex hforced
  have hmul : slice * segment ≤ 3 * segment := Nat.mul_le_mul_right _ (by omega)
  exact (compressReady (lanes := 1) (lane := 0) (referenceLane := 0) (offset := 0)
    (set := fun _ => if pass = 0 then slice * segment + index else 4 * segment) hsegment hslice
    hfirst hindex (by omega) (by omega) hcount rfl (fun hp => by simp [hp])
    (fun hp => by simp [hp])).2.2.2.2.1

theorem block_spec {geometry : mid.argon2.Geometry} {memory : Argon2Memory} {set : Nat → Nat}
    (h : Holds geometry memory set) {lane column : Usize} (hlane : lane.val < geometry.lanes.val)
    (hcolumn : column.val < set lane.val) :
    memory.block lane column ⦃ b => b = memory.blocks lane.val column.val ⦄ := by
  unfold Argon2Memory.block
  step with count_spec h hlane as ⟨c, hc⟩
  have : column < c := by scalar_tac
  simp [massert, this]

theorem geometry_eta (geometry : mid.argon2.Geometry) :
    mid.argon2.Geometry.mk geometry.lanes geometry.lane_reciprocal geometry.passes
      geometry.segment_len geometry.lane_len = geometry := rfl

/-- Reading the first word of a lane's set block before `column` never panics. -/
theorem previous_word_spec {geometry : mid.argon2.Geometry} (hv : Valid geometry)
    {memory : Argon2Memory} {set : Nat → Nat} (h : Holds geometry memory set) {lane : U32}
    {column : Usize} (hlane : lane.val < geometry.lanes.val)
    (hprev : previousColumn geometry.segment_len.val column.val < set lane.val) :
    geometry.previous_word memory lane column ⦃ w =>
      w = (memory.blocks lane.val (previousColumn geometry.segment_len.val column.val)).val[0]! ⦄ := by
  have hlen := hv.lane_len
  have hsegment := hv.segment
  unfold mid.argon2.Geometry.previous_word
  apply WP.spec_bind (Pₘ := fun previous : Usize =>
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
    step with block_spec h (lane := wideLane) (by omega) (by rw [hprevious, hwl]; exact hprev)
      as ⟨b, hb⟩
    step with Array.index_usize_spec b 0#usize (by simp) as ⟨w, hw⟩
    simp only [low.ct.into_public, WP.spec_ok]
    rw [hw, ← getElem!_pos b.val, hb, hwl, hprevious]

/-- Picking a reference never panics where the schedule asks for one. -/
theorem reference_ok (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (hfit : 2 * geometry.lane_len.val ≤ Usize.size) (pass : U32) (slice : Usize) (lane : U32)
    (index : Usize) (word : U64) (hslice : slice.val < 4)
    (hfirst : firstIndex pass.val slice.val ≤ index.val)
    (hindex : index.val < geometry.segment_len.val) :
    geometry.reference pass slice lane index word ⦃ _ => True ⦄ :=
  WP.spec_mono (reference_spec geometry pass slice lane index word hfit hv.lanes_pos hv.lanes_lt
    hv.reciprocal hv.segment hv.lane_len hv.lane_len_lt hslice hfirst hindex) (fun _ _ => trivial)

theorem visible_at {geometry : mid.argon2.Geometry} {m : Argon2Memory} {set : Nat → Nat}
    (h : Holds geometry m set) {l c : Nat} (hl : l < geometry.lanes.val) (hc : c < set l) :
    (visible geometry m).read l c = m.blocks l c := by
  simp only [visible, hl, h.2.2 l hl, hc, and_self, ite_true]

private theorem visible_step {geometry : mid.argon2.Geometry} {m n : Argon2Memory} {set : Nat → Nat}
    {pass l c r j : Nat} {f : Compression}
    (h : Holds geometry m set)
    (hn : Holds geometry n (fun k => if pass = 0 ∧ k = l then set k + 1 else set k))
    (hw : n.blocks = (matrixStep f m.blocks geometry.segment_len.val pass l c r j).read)
    (hl : l < geometry.lanes.val) (hr : r < geometry.lanes.val)
    (hd : if pass = 0 then c = set l else c < set l)
    (hp : previousColumn geometry.segment_len.val c < set l) (hj : j < set r) :
    visible geometry n = matrixStep f (visible geometry m).read geometry.segment_len.val pass l c r j := by
  apply Matrix.ext
  funext a b
  by_cases he : a = l ∧ b = c
  · obtain ⟨rfl, rfl⟩ := he
    rw [visible_at hn hl (by split_ifs at hd ⊢ <;> omega), hw]
    simp only [matrixStep, ite_true, and_self, visible_at h hl hp, visible_at h hr hj]
    split
    · rfl
    · rename_i hne
      rw [visible_at h hl (by simpa [hne] using hd)]
  · simp only [visible, hw, matrixStep, he, ite_false]
    by_cases ha : a < geometry.lanes.val
    · simp only [hn.2.2 a ha, h.2.2 a ha, ha, true_and]
      by_cases hal : a = l
      · subst a
        simp only [true_and, and_true] at he ⊢
        split_ifs at hd ⊢ <;> first | omega | rfl
      · simp [hal]
    · simp [ha]

theorem visit_next (f : Matrix → Nat → Matrix) {start stop : Nat} (h : start < stop)
    (blocks : Matrix) :
    visit f start stop blocks = visit f (start + 1) stop (f blocks start) := by
  unfold visit
  rw [show stop - start = stop - (start + 1) + 1 by omega, List.range'_succ, List.foldl_cons]

theorem visit_done (f : Matrix → Nat → Matrix) (stop : Nat) (blocks : Matrix) :
    visit f stop stop blocks = blocks := by simp [visit]

/-- One lane's step of a lockstep group compresses its block at `index`, then
prefetches. -/
theorem fill_lane_body_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (hfit : 2 * geometry.lane_len.val ≤ Usize.size) (g : low.Argon2Kernel) (pass : U32) (slice : Usize)
    (group : U32) (independent : Bool) (index column : Usize)
    (iter : core.ops.range.Range U32) (memory : Argon2Memory)
    (inputs addresses : Streams)
    (hmode : independent = true ↔ pass.val = 0 ∧ slice.val < 2)
    (hsync : independent = true → InSync geometry g pass.val slice.val group.val iter.end.val
      iter.start.val index.val inputs addresses)
    (hslice : slice.val < 4) (hfirst : firstIndex pass.val slice.val ≤ index.val)
    (hindex : index.val < geometry.segment_len.val)
    (hcolumn : column.val = slice.val * geometry.segment_len.val + index.val)
    (hgroup : group.val ≤ iter.start.val) (hlt : iter.start.val < iter.end.val)
    (hwidth : iter.end.val ≤ group.val + 4) (hlanes : iter.end.val ≤ geometry.lanes.val)
    (h : Holds geometry memory (initialized geometry.segment_len.val pass.val slice.val group.val
      iter.end.val iter.start.val index.val)) :
    mid.argon2.Geometry.fill_segments_loop1_loop0.body geometry.lanes geometry.lane_reciprocal
      geometry.passes geometry.segment_len geometry.lane_len g pass slice group independent index
      column iter memory inputs addresses ⦃ r => ∃ iter' memory' inputs' addresses',
        r = .cont (iter', memory', inputs', addresses') ∧ iter'.start.val = iter.start.val + 1 ∧
        iter'.end = iter.end ∧ Holds geometry memory'
          (initialized geometry.segment_len.val pass.val slice.val group.val iter.end.val
            (iter.start.val + 1) index.val) ∧
        (independent = true → InSync geometry g pass.val slice.val group.val iter.end.val
          (iter.start.val + 1) index.val inputs' addresses') ∧
        visible geometry memory' = fillPosition (low.argon2G g) geometry pass.val slice.val
          index.val (visible geometry memory) iter.start.val ⦄ := by
  have hsegment := hv.segment
  have hlen := hv.lane_len
  have hmem := hv.lane_len_lt
  have hslice_mul : slice.val * geometry.segment_len.val ≤ 3 * geometry.segment_len.val :=
    Nat.mul_le_mul_right _ (by omega)
  have hlane : iter.start.val < geometry.lanes.val := by omega
  have hcol4 : column.val < 4 * geometry.segment_len.val := by omega
  have hset := initialized_lane (segment := geometry.segment_len.val) (pass := pass.val)
    (slice := slice.val) (index := index.val) hgroup hlt
  have hprev := previous_lt hsegment hslice hfirst hindex
  rw [← hset, ← hcolumn] at hprev
  unfold mid.argon2.Geometry.fill_segments_loop1_loop0.body mid.argon2.ADDRESSES_PER_BLOCK
    mid.argon2.PREFETCH_AHEAD
  step with core.iter.range.IteratorRange.next_U32_some_spec iter hlt as ⟨o, iter1, ho, hst, hen⟩
  subst ho
  simp only
  step as ⟨offset, hoffset⟩
  step as ⟨stream, hstream⟩
  have his : stream.val = iter.start.val - group.val := by rw [hstream]; scalar_tac
  have hs : stream.val < 4 := by omega
  simp only [geometry_eta]
  apply WP.spec_bind (Pₘ := fun t : Std.Array Argon2Block 4#usize × Std.Array Argon2Block 4#usize ×
    core.ops.range.Range U32 × U64 => t.2.2.1 = iter1 ∧
      (independent = true → InSync geometry g pass.val slice.val group.val iter.end.val
        (iter.start.val + 1) index.val t.1 t.2.1) ∧
      t.2.2.2 = randomWord (low.argon2G g) geometry pass.val slice.val iter.start.val
        index.val (visible geometry memory))
  · split
    · rename_i hind
      step as ⟨word, hword⟩
      have hw : word.val < 128 := by rw [hword]; exact Nat.mod_lt _ (by simp)
      apply WP.spec_bind (refresh_spec (hsync hind) hgroup hlt his hs (word := word) hword)
      · rintro ⟨inputs2, addresses2⟩ ⟨hsync', hblock⟩
        step as ⟨ahead, hahead⟩
        step as ⟨later, hlater⟩
        simp only [show (stream < 4#usize) = True by simp; scalar_tac, Bool.or_true, massert,
          decide_true, ite_true, bind_ok]
        apply WP.spec_bind (Pₘ := fun _ => True)
        · split
          · split
            · step with Array.index_usize_spec addresses2 stream (by simp; omega) as ⟨ab, _⟩
              step with Array.index_usize_spec ab later (by simp; scalar_tac) as ⟨random1, _⟩
              step with reference_ok geometry hv hfit pass slice iter.start ahead random1 hslice
                (by scalar_tac) (by scalar_tac)
              simp [Argon2Memory.prefetch]
            · simp
          · simp
        · intro _ _
          step with Array.index_usize_spec addresses2 stream (by simp; omega) as ⟨ab, hab⟩
          step with Array.index_usize_spec ab word (by simp; omega) as ⟨random, hr⟩
          refine ⟨fun _ => hsync', ?_⟩
          rw [randomWord, ite_eq_left (hmode.mp hind), addressWord, hr, ← getElem!_pos ab.val, hab,
            ← getElem!_pos addresses2.val, hblock, hword]
    · rename_i hdep
      step with previous_word_spec hv h (lane := iter.start) hlane hprev as ⟨random, hr⟩
      refine ⟨fun hi => (hdep hi).elim, ?_⟩
      rw [randomWord, ite_eq_right (mt hmode.mpr hdep), ← hcolumn, visible_at h hlane hprev, hr]
  · rintro ⟨inputs1, addresses1, iter2, random⟩ ⟨hiter, hsync', hr⟩
    simp only at hiter hsync' hr
    subst hiter
    step with reference_compressReady geometry pass slice iter.start index random hfit hv.lanes_pos
      hv.lanes_lt hv.reciprocal hsegment hlen hmem hslice hfirst hindex hlane
      (set := initialized geometry.segment_len.val pass.val slice.val group.val iter.end.val
        iter.start.val index.val) hset (fun hp _ => initialized_before hp)
      (fun hp _ => initialized_later hp)
      as ⟨refLane, refColumn, hrefLane, hdestination, hdest, hprevious, hrefColumn, hne, hrefne, hrl, hrc⟩
    step as ⟨wideLane, hwideLane⟩
    have hwl : wideLane.val = iter.start.val := by rw [hwideLane]; scalar_tac
    step as ⟨wideRef, hwideRef⟩
    have hwr : wideRef.val = refLane.val := by rw [hwideRef]; scalar_tac
    rw [← hcolumn] at hdestination hdest hprevious hne hrefne
    step with compress_spec h g pass.val wideLane column wideRef refColumn hlen hmem (by omega)
      (by omega) hdestination (by rw [hwl]; exact hdest) (by rw [hwl]; exact hprevious)
      (by rw [hwr]; exact hrefColumn) hne (by rw [hwl, hwr]; exact hrefne) as ⟨memory1, hmemory1, hwrite⟩
    have hstep := visible_step h hmemory1 hwrite (by omega) (by omega)
      (by rw [hwl]; exact hdest) (by rw [hwl]; exact hprevious) (by rw [hwr]; exact hrefColumn)
    rw [hwl, hwr, hrl, hrc, hr, hcolumn] at hstep
    have hnext : Holds geometry memory1 (initialized geometry.segment_len.val pass.val slice.val
        group.val iter.end.val (iter.start.val + 1) index.val) :=
      holds_congr hmemory1 fun other _ => by rw [initialized_step hgroup hlt, hwl]
    split
    · simp only [WP.spec_ok]
      exact ⟨_, _, _, _, rfl, hst, hen, hnext, hsync', hstep⟩
    · step as ⟨nextIndex, hnextIndex⟩
      split
      · step as ⟨nextColumn, hnextColumn⟩
        have hset' := initialized_lane (segment := geometry.segment_len.val) (pass := pass.val)
          (slice := slice.val) (group := group.val) (stop := iter.end.val)
          (lane := iter.start.val) (index := index.val) hgroup hlt
        have hnc : nextColumn.val = column.val + 1 := by scalar_tac
        step with previous_word_spec hv hnext (lane := iter.start) hlane (by
          rw [initialized_step hgroup hlt, hset', hnc]
          simp only [previousColumn, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
          by_cases hp : pass.val = 0 <;> simp [hp] <;> omega) as ⟨random1, _⟩
        step with reference_ok geometry hv hfit pass slice iter.start nextIndex random1 hslice
          (by scalar_tac) (by scalar_tac)
        simp only [Argon2Memory.prefetch, bind_ok, WP.spec_ok]
        exact ⟨_, _, _, _, rfl, hst, hen, hnext, hsync', hstep⟩
      · simp only [WP.spec_ok]
        exact ⟨_, _, _, _, rfl, hst, hen, hnext, hsync', hstep⟩

/-- A lockstep group's lanes each compress their block at `index`. -/
theorem fill_lanes_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (hfit : 2 * geometry.lane_len.val ≤ Usize.size) (g : low.Argon2Kernel) (pass : U32) (slice : Usize)
    (group : U32) (independent : Bool) (index column : Usize)
    (iter : core.ops.range.Range U32) (memory : Argon2Memory)
    (inputs addresses : Streams)
    (hmode : independent = true ↔ pass.val = 0 ∧ slice.val < 2)
    (hsync : independent = true → InSync geometry g pass.val slice.val group.val iter.end.val
      iter.start.val index.val inputs addresses)
    (hslice : slice.val < 4) (hfirst : firstIndex pass.val slice.val ≤ index.val)
    (hindex : index.val < geometry.segment_len.val)
    (hcolumn : column.val = slice.val * geometry.segment_len.val + index.val)
    (hgroup : group.val ≤ iter.start.val) (hle : iter.start.val ≤ iter.end.val)
    (hwidth : iter.end.val ≤ group.val + 4) (hlanes : iter.end.val ≤ geometry.lanes.val)
    (h : Holds geometry memory (initialized geometry.segment_len.val pass.val slice.val group.val
      iter.end.val iter.start.val index.val)) :
    mid.argon2.Geometry.fill_segments_loop1_loop0 iter geometry.lanes geometry.lane_reciprocal
      geometry.passes geometry.segment_len geometry.lane_len g memory pass slice group independent
      inputs addresses index column ⦃ r => Holds geometry r.1
        (initialized geometry.segment_len.val pass.val slice.val group.val iter.end.val
          iter.end.val index.val) ∧
        (independent = true → InSync geometry g pass.val slice.val group.val iter.end.val
          group.val (index.val + 1) r.2.1 r.2.2) ∧
        visible geometry r.1 = visit (fillPosition (low.argon2G g) geometry pass.val slice.val index.val)
          iter.start.val iter.end.val (visible geometry memory) ⦄ := by
  let remaining := fun i m => visit (fillPosition (low.argon2G g) geometry pass.val slice.val index.val)
    i iter.end.val (visible geometry m)
  unfold mid.argon2.Geometry.fill_segments_loop1_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => group.val ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧ x.1.end = iter.end ∧
      Holds geometry x.2.1 (initialized geometry.segment_len.val pass.val slice.val group.val
        iter.end.val x.1.start.val index.val) ∧
      (independent = true → InSync geometry g pass.val slice.val group.val iter.end.val
        x.1.start.val index.val x.2.2.1 x.2.2.2) ∧
      remaining x.1.start.val x.2.1 = remaining iter.start.val memory)
  · rintro ⟨iter1, memory1, inputs1, addresses1⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6
    by_cases hlt : iter1.start.val < iter1.end.val
    · have hend : iter1.end.val = iter.end.val := by rw [h3]
      rw [← hend] at h4 h5
      apply WP.spec_mono (fill_lane_body_spec geometry hv hfit g pass slice group independent index
        column iter1 memory1 inputs1 addresses1 hmode h5 hslice hfirst hindex hcolumn h1 hlt (by omega)
        (by omega) h4)
      rintro r ⟨iter', memory', inputs', addresses', rfl, hs, he, hh, hsx, hx⟩
      have he' : iter'.end.val = iter1.end.val := by rw [he]
      simp only
      refine ⟨⟨by omega, by omega, by rw [he, h3], ?_, ?_, ?_⟩, by omega⟩
      · rw [hs, ← hend]; exact hh
      · rw [hs, ← hend]; exact hsx
      · rw [← h6]
        unfold remaining
        rw [hs, hx, visit_next _ (show iter1.start.val < iter.end.val by omega)]
    · unfold mid.argon2.Geometry.fill_segments_loop1_loop0.body
      step with core.iter.range.IteratorRange.next_U32_none_spec iter1 (by omega) as ⟨o, iter', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have : iter1.start.val = iter.end.val := by rw [← h3]; omega
      rw [this] at h4 h5 h6
      refine ⟨h4, ?_, by simpa only [remaining, visit_done] using h6⟩
      intro hind l hg hl
      simpa only [ite_eq_left hl, ite_eq_right (show ¬ l < group.val by omega)]
        using h5 hind l hg hl
  · exact ⟨hgroup, hle, rfl, h, hsync, rfl⟩

/-- A lockstep group's loop over indexes fills its lanes' segments. -/
theorem fill_indexes_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (hfit : 2 * geometry.lane_len.val ≤ Usize.size) (g : low.Argon2Kernel) (pass : U32) (slice : Usize)
    (group stop : U32) (independent : Bool) (iter : core.ops.range.Range Usize)
    (memory : Argon2Memory) (inputs addresses : Streams)
    (hmode : independent = true ↔ pass.val = 0 ∧ slice.val < 2)
    (hsync : independent = true → InSync geometry g pass.val slice.val group.val stop.val
      group.val iter.start.val inputs addresses)
    (hslice : slice.val < 4) (hgroup : group.val ≤ stop.val) (hwidth : stop.val ≤ group.val + 4)
    (hlanes : stop.val ≤ geometry.lanes.val)
    (hfirst : firstIndex pass.val slice.val ≤ iter.start.val) (hle : iter.start.val ≤ iter.end.val)
    (hend : iter.end = geometry.segment_len)
    (h : Holds geometry memory (initialized geometry.segment_len.val pass.val slice.val group.val
      stop.val group.val iter.start.val)) :
    mid.argon2.Geometry.fill_segments_loop1 iter geometry.lanes geometry.lane_reciprocal
      geometry.passes geometry.segment_len geometry.lane_len g memory pass slice group stop
      independent inputs addresses ⦃ memory' => Holds geometry memory'
        (initialized geometry.segment_len.val pass.val slice.val group.val stop.val group.val
          geometry.segment_len.val) ∧
        visible geometry memory' = visit
          (fillIndex (low.argon2G g) geometry pass.val slice.val group.val stop.val)
          iter.start.val geometry.segment_len.val (visible geometry memory) ⦄ := by
  let remaining := fun i m => visit
    (fillIndex (low.argon2G g) geometry pass.val slice.val group.val stop.val)
    i geometry.segment_len.val (visible geometry m)
  have hslice_mul : slice.val * geometry.segment_len.val ≤ 3 * geometry.segment_len.val :=
    Nat.mul_le_mul_right _ (by omega)
  have hmem := hv.lane_len_lt
  have hlen := hv.lane_len
  unfold mid.argon2.Geometry.fill_segments_loop1
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => firstIndex pass.val slice.val ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧
      x.1.end = geometry.segment_len ∧
      Holds geometry x.2.1 (initialized geometry.segment_len.val pass.val slice.val group.val
        stop.val group.val x.1.start.val) ∧
      (independent = true → InSync geometry g pass.val slice.val group.val stop.val group.val
        x.1.start.val x.2.2.1 x.2.2.2) ∧
      remaining x.1.start.val x.2.1 = remaining iter.start.val memory)
  · rintro ⟨iter1, memory1, inputs1, addresses1⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6
    unfold mid.argon2.Geometry.fill_segments_loop1.body
    by_cases hlt : iter1.start.val < iter1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec iter1 hlt as ⟨o, iter', ho, hs, he⟩
      subst ho
      simp only
      have hindex : iter1.start.val < geometry.segment_len.val := by rw [← h3]; exact hlt
      step as ⟨base, hbase⟩
      step as ⟨column, hcolumn⟩
      step with fill_lanes_spec geometry hv hfit g pass slice group independent iter1.start column
        ⟨group, stop⟩ memory1 inputs1 addresses1 hmode h5 hslice h1 hindex (by rw [hcolumn, hbase])
        (by simp) (by simpa using hgroup) (by simpa using hwidth) (by simpa using hlanes)
        (by simpa using h4) as ⟨memory2, inputs2, addresses2, hmemory2, hsync2, hx⟩
      have he' : iter'.end.val = iter1.end.val := by rw [he]
      refine ⟨by omega, by omega, by rw [he, h3], ?_, ?_, ?_, by omega⟩
      · rw [hs]
        exact holds_congr (by simpa using hmemory2) fun other _ => initialized_nextIndex
      · rw [hs]; exact hsync2
      · rw [← h6]
        unfold remaining
        rw [hs, hx, visit_next _ hindex, fillIndex]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec iter1 (by omega) as ⟨o, iter', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have : iter1.start.val = geometry.segment_len.val := by rw [← h3]; omega
      rw [this] at h4 h6
      exact ⟨h4, by simpa only [remaining, visit_done] using h6⟩
  · exact ⟨hfirst, hle, hend, h, hsync, rfl⟩

/-- A lockstep group fills its lanes' segments: the seed blocks' two on the
first pass's first slice excepted, as `firstIndex` says. -/
theorem fill_segments_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (hfit : 2 * geometry.lane_len.val ≤ Usize.size) (g : low.Argon2Kernel) (pass : U32) (slice : Usize)
    (group stop : U32) (memory : Argon2Memory)
    (hslice : slice.val < 4) (hgroup : group.val ≤ stop.val) (hwidth : stop.val ≤ group.val + 4)
    (hlanes : stop.val ≤ geometry.lanes.val)
    (h : Holds geometry memory (initialized geometry.segment_len.val pass.val slice.val group.val
      group.val group.val (firstIndex pass.val slice.val))) :
    geometry.fill_segments g memory pass slice group stop ⦃ memory' => Holds geometry memory'
      (initialized geometry.segment_len.val pass.val slice.val stop.val stop.val stop.val
        (firstIndex pass.val slice.val)) ∧
      visible geometry memory' = fillGroup (low.argon2G g) geometry pass.val slice.val
        group.val stop.val (visible geometry memory) ⦄ := by
  have hsegment := hv.segment
  unfold mid.argon2.Geometry.fill_segments
  apply WP.spec_bind (Pₘ := fun independent : Bool =>
    independent = true ↔ pass.val = 0 ∧ slice.val < 2)
  · split
    · rename_i hp
      unfold mid.argon2.SYNC_POINTS
      step as ⟨half, hh⟩
      simp [hp, UScalar.lt_equiv, hh]
    · rename_i hp
      have hp' : pass.val ≠ 0 := by scalar_tac
      simp [hp']
  · intro independent hmode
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
      apply WP.spec_bind (fill_streams_spec geometry hv.total g pass slice group stop independent
        first (by rw [hfirst]; unfold firstIndex; split <;> omega) hgroup hwidth)
      rintro ⟨self1, inputs, addresses⟩ ⟨hself, hsync⟩
      simp only at hself hsync
      subst self1
      apply WP.spec_mono (fill_indexes_spec geometry hv hfit g pass slice group stop independent
        ⟨first, geometry.segment_len⟩
        memory inputs addresses hmode hsync hslice hgroup hwidth hlanes (by simp [hfirst])
        (by simp [hfirst]; unfold firstIndex; split <;> omega) rfl
        (holds_congr h fun other _ => by
          simp only [hfirst]; exact (initialized_groupStart hsegment).symm))
      rintro memory' ⟨hmemory', hx⟩
      refine ⟨holds_congr hmemory' fun other _ => initialized_nextGroup hgroup, ?_⟩
      simpa only [fillGroup, hfirst] using hx

/-- The next lockstep group's end: at most `LOCKSTEP` lanes on. -/
theorem group_end_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry) (group : U32)
    (hlt : group.val < geometry.lanes.val) :
    geometry.group_end group ⦃ stop => group.val < stop.val ∧ stop.val ≤ group.val + 4 ∧
      stop.val ≤ geometry.lanes.val ∧ stop.val = min (group.val + 4) geometry.lanes.val ⦄ := by
  have := hv.lanes_lt
  unfold mid.argon2.Geometry.group_end mid.argon2.LOCKSTEP
  step as ⟨rest, hrest⟩
  step as ⟨width, hwidth⟩
  have hw : width.val = 4 := by rw [hwidth]; scalar_tac
  split
  · rename_i hgt
    step as ⟨width2, hwidth2⟩
    have hw2 : width2.val = 4 := by rw [hwidth2]; scalar_tac
    step as ⟨stop, hstop⟩
    scalar_tac
  · rename_i hle
    simp only [WP.spec_ok]
    scalar_tac

/-- One slice fills its lanes' segments, a lockstep group after another. -/
theorem fill_groups_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (hfit : 2 * geometry.lane_len.val ≤ Usize.size) (g : low.Argon2Kernel) (pass : U32) (slice : Usize)
    (group : U32) (memory : Argon2Memory) (hslice : slice.val < 4)
    (hle : group.val ≤ geometry.lanes.val)
    (h : Holds geometry memory (initialized geometry.segment_len.val pass.val slice.val group.val
      group.val group.val (firstIndex pass.val slice.val))) :
    mid.argon2.Geometry.fill_loop1_loop0_loop0 geometry.lanes geometry.lane_reciprocal
      geometry.passes geometry.segment_len geometry.lane_len g memory pass slice group
      ⦃ memory' => Holds geometry memory' (initialized geometry.segment_len.val pass.val slice.val
        geometry.lanes.val geometry.lanes.val geometry.lanes.val (firstIndex pass.val slice.val)) ∧
        visible geometry memory' = groups (low.argon2G g) geometry pass.val slice.val group.val
          (visible geometry memory) ⦄ := by
  let remaining := fun i m => groups (low.argon2G g) geometry pass.val slice.val i (visible geometry m)
  unfold mid.argon2.Geometry.fill_loop1_loop0_loop0
  apply loop.spec_decr_nat (fun x => geometry.lanes.val - x.2.val)
    (fun x => x.2.val ≤ geometry.lanes.val ∧
      Holds geometry x.1 (initialized geometry.segment_len.val pass.val slice.val x.2.val x.2.val
        x.2.val (firstIndex pass.val slice.val)) ∧
      remaining x.2.val x.1 = remaining group.val memory)
  · rintro ⟨memory1, group1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold mid.argon2.Geometry.fill_loop1_loop0_loop0.body
    simp only [geometry_eta]
    split
    · rename_i hlt
      have hlt' : group1.val < geometry.lanes.val := by scalar_tac
      step with group_end_spec geometry hv group1 hlt' as ⟨stop, hgt, hwidth, hlanes, hend⟩
      step with fill_segments_spec geometry hv hfit g pass slice group1 stop memory1 hslice
        (by omega) hwidth hlanes h2 as ⟨memory2, hmemory2, hx⟩
      refine ⟨hlanes, hmemory2, ?_, by omega⟩
      rw [← h3]
      unfold remaining
      rw [groups.eq_1 _ _ _ _ group1.val, ite_eq_left hlt', hx, hend]
    · rename_i hge
      have : group1.val = geometry.lanes.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at h2
      unfold remaining at h3
      rw [groups.eq_1 _ _ _ _ group1.val, ite_eq_right (by omega)] at h3
      exact ⟨h2, h3⟩
  · exact ⟨hle, h, rfl⟩

/-- One pass fills its four slices in turn. -/
theorem fill_slices_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (hfit : 2 * geometry.lane_len.val ≤ Usize.size) (g : low.Argon2Kernel) (pass : U32)
    (iter : core.ops.range.Range Usize) (memory : Argon2Memory)
    (hle : iter.start.val ≤ 4) (hend : iter.end.val = 4)
    (h : Holds geometry memory (initialized geometry.segment_len.val pass.val iter.start.val 0 0 0
      (firstIndex pass.val iter.start.val))) :
    mid.argon2.Geometry.fill_loop1_loop0 iter geometry.lanes geometry.lane_reciprocal
      geometry.passes geometry.segment_len geometry.lane_len g memory pass ⦃ memory' =>
        Holds geometry memory' (initialized geometry.segment_len.val (pass.val + 1) 0 0 0 0
          (firstIndex (pass.val + 1) 0)) ∧
        visible geometry memory' = visit (fillSlice (low.argon2G g) geometry pass.val)
          iter.start.val 4 (visible geometry memory) ⦄ := by
  let remaining := fun i m => visit (fillSlice (low.argon2G g) geometry pass.val)
    i 4 (visible geometry m)
  unfold mid.argon2.Geometry.fill_loop1_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ 4 ∧ x.1.end.val = 4 ∧
      Holds geometry x.2 (initialized geometry.segment_len.val pass.val x.1.start.val 0 0 0
        (firstIndex pass.val x.1.start.val)) ∧
      remaining x.1.start.val x.2 = remaining iter.start.val memory)
  · rintro ⟨iter1, memory1⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    unfold mid.argon2.Geometry.fill_loop1_loop0.body
    by_cases hlt : iter1.start.val < iter1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec iter1 hlt as ⟨o, iter', ho, hs, he⟩
      subst ho
      simp only
      step with fill_groups_spec geometry hv hfit g pass iter1.start 0#u32 memory1 (by omega)
        (by simp) (by simpa using h3) as ⟨memory2, hmemory2, hx⟩
      have he' : iter'.end.val = iter1.end.val := by rw [he]
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · rw [hs]
        exact holds_congr hmemory2 fun other hother => initialized_nextSlice hother hv.segment
      · rw [← h4]
        unfold remaining
        rw [hs, hx, visit_next _ (show iter1.start.val < 4 by omega), fillSlice]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec iter1 (by omega) as ⟨o, iter', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have : iter1.start.val = 4 := by omega
      rw [this] at h3 h4
      exact ⟨holds_congr h3 fun other _ => initialized_afterPass hv.segment,
        by simpa only [remaining, visit_done] using h4⟩
  · exact ⟨hle, hend, h, rfl⟩

/-- The passes, from the seeded memory on, leave every lane fully set. -/
theorem fill_passes_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (hfit : 2 * geometry.lane_len.val ≤ Usize.size) (g : low.Argon2Kernel)
    (iter : core.ops.range.Range U32) (memory : Argon2Memory)
    (hle : iter.start.val ≤ iter.end.val)
    (h : Holds geometry memory (initialized geometry.segment_len.val iter.start.val 0 0 0 0
      (firstIndex iter.start.val 0))) :
    mid.argon2.Geometry.fill_loop1 iter geometry.lanes geometry.lane_reciprocal
      geometry.passes geometry.segment_len geometry.lane_len g memory ⦃ memory' =>
        Holds geometry memory' (initialized geometry.segment_len.val iter.end.val 0 0 0 0
          (firstIndex iter.end.val 0)) ∧
        visible geometry memory' = visit (fillPass (low.argon2G g) geometry)
          iter.start.val iter.end.val (visible geometry memory) ⦄ := by
  let remaining := fun i m =>
    visit (fillPass (low.argon2G g) geometry) i iter.end.val (visible geometry m)
  unfold mid.argon2.Geometry.fill_loop1
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ x.1.end.val ∧ x.1.end = iter.end ∧
      Holds geometry x.2 (initialized geometry.segment_len.val x.1.start.val 0 0 0 0
        (firstIndex x.1.start.val 0)) ∧
      remaining x.1.start.val x.2 = remaining iter.start.val memory)
  · rintro ⟨iter1, memory1⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    unfold mid.argon2.Geometry.fill_loop1.body
    by_cases hlt : iter1.start.val < iter1.end.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec iter1 hlt as ⟨o, iter', ho, hs, he⟩
      subst ho
      simp only
      unfold mid.argon2.SYNC_POINTS
      step with fill_slices_spec geometry hv hfit g iter1.start ⟨0#usize, 4#usize⟩ memory1
        (by simp) (by simp) (by simpa using h3) as ⟨memory2, hmemory2, hx⟩
      have he' : iter'.end.val = iter1.end.val := by rw [he]
      refine ⟨by omega, by rw [he, h2], ?_, ?_, by omega⟩
      · rw [hs]; exact hmemory2
      · rw [← h4]
        unfold remaining
        rw [hs, hx, visit_next _ (show iter1.start.val < iter.end.val by rw [← h2]; exact hlt)]
        rfl
    · step with core.iter.range.IteratorRange.next_U32_none_spec iter1 (by omega) as ⟨o, iter', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have : iter1.start.val = iter.end.val := by rw [← h2]; omega
      rw [this] at h3 h4
      exact ⟨h3, by simpa only [remaining, visit_done] using h4⟩
  · exact ⟨hle, rfl, h, rfl⟩

/-- A push below the lane's length sets the lane's next block. -/
theorem push_spec {geometry : mid.argon2.Geometry} {memory : Argon2Memory} {set : Nat → Nat}
    (h : Holds geometry memory set) (hmem : geometry.lane_len.val < wordBase) {lane : Usize}
    (hlane : lane.val < geometry.lanes.val) (hroom : set lane.val < geometry.lane_len.val)
    (block : Argon2Block) :
    memory.push lane block ⦃ memory' =>
      Holds geometry memory' (fun other => if other = lane.val then set other + 1 else set other) ∧
      memory'.blocks = fun l c =>
        if l = lane.val ∧ c = set lane.val then block else memory.blocks l c ⦄ := by
  have hholds := h
  obtain ⟨hlane_len, _, _⟩ := h
  unfold Argon2Memory.push
  step with count_spec hholds hlane as ⟨c, hc⟩
  have hassert : c < memory.lane_len := by rw [hlane_len]; scalar_tac
  simp only [massert, hassert, ite_true, bind_ok]
  step as ⟨next, hnext⟩
  have := holds_set (holds_write hholds lane.val c.val block) hlane next
    (memory.write lane.val c.val block).blocks
  refine ⟨⟨this.1, this.2.1, fun other hother => (this.2.2 other hother).trans ?_⟩,
    by simp only [Argon2Memory.write, hc]⟩
  by_cases ho : other = lane.val
  · subst ho; simp [hnext, hc]
  · simp [ho]

private theorem seeded_congr {geometry : mid.argon2.Geometry} {memory : Argon2Memory}
    {h0 : List U8} {set set' : Nat → Nat} (h : Seeded geometry memory h0 set)
    (heq : ∀ l < geometry.lanes.val, set l = set' l) : Seeded geometry memory h0 set' :=
  ⟨holds_congr h.1 heq, fun l hl c hc => h.2 l hl c (by rwa [heq l hl])⟩

private theorem seed_push {geometry : mid.argon2.Geometry} {memory : Argon2Memory}
    {h0 : List U8} {set : Nat → Nat} (h : Seeded geometry memory h0 set)
    (hmem : geometry.lane_len.val < wordBase) {lane : Usize}
    (hlane : lane.val < geometry.lanes.val) (hroom : set lane.val < geometry.lane_len.val)
    (block : Argon2Block) (hb : block = seed h0 (set lane.val) lane.val) :
    memory.push lane block ⦃ memory' => Seeded geometry memory' h0
      (fun other => if other = lane.val then set other + 1 else set other) ⦄ := by
  apply WP.spec_mono (push_spec h.1 hmem hlane hroom block)
  rintro _ ⟨hset, hw⟩
  refine ⟨hset, fun l hl c hc => ?_⟩
  simp only [hw] at hc ⊢
  split
  · rename_i heq; rw [heq.1, heq.2, hb]
  · rename_i hne
    apply h.2 l hl c
    split at hc
    · rename_i he; subst l; simp only [true_and] at hne; omega
    · exact hc

/-- One lane's two seed blocks. -/
theorem fill_seedColumns_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (h0 : Std.Array U8 64#usize) (lane : U32) (hlane : lane.val < geometry.lanes.val)
    (iter : core.ops.range.Range U32) (memory : Argon2Memory)
    (hle : iter.start.val ≤ 2) (hend : iter.end.val = 2)
    (h : Seeded geometry memory h0.val
      (fun other => if other < lane.val then 2 else if other = lane.val then iter.start.val else 0)) :
    mid.argon2.Geometry.fill_loop0_loop0 iter memory h0 lane ⦃ memory' =>
      Seeded geometry memory' h0.val (fun other => if other < lane.val + 1 then 2 else 0) ⦄ := by
  have hmem := hv.lane_len_lt
  have hlen := hv.lane_len
  have hsegment := hv.segment
  unfold mid.argon2.Geometry.fill_loop0_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ 2 ∧ x.1.end.val = 2 ∧ Seeded geometry x.2 h0.val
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
      step with seed_block_spec h0 iter1.start lane as ⟨block, hb⟩
      step with seed_push h3 hmem (lane := wideLane) (by omega) (by simp [hwl]; omega) block
        (by simp [hwl, hb])
        as ⟨memory2, hmemory2⟩
      have he' : iter'.end.val = iter1.end.val := by rw [he]
      refine ⟨by omega, by omega, seeded_congr hmemory2 fun other _ => ?_, by omega⟩
      rw [hs, hwl]
      by_cases ho : other = lane.val
      · subst ho; simp
      · simp [ho]
    · step with core.iter.range.IteratorRange.next_U32_none_spec iter1 (by omega) as ⟨o, iter', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have : iter1.start.val = 2 := by omega
      refine seeded_congr h3 fun other _ => ?_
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
    (h : Seeded geometry memory h0.val (fun other => if other < iter.start.val then 2 else 0)) :
    mid.argon2.Geometry.fill_loop0 iter memory h0 ⦃ memory' =>
      Seeded geometry memory' h0.val (fun _ => 2) ⦄ := by
  unfold mid.argon2.Geometry.fill_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ x.1.end.val ∧ x.1.end = geometry.lanes ∧
      Seeded geometry x.2 h0.val (fun other => if other < x.1.start.val then 2 else 0))
  · rintro ⟨iter1, memory1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold mid.argon2.Geometry.fill_loop0.body
    by_cases hlt : iter1.start.val < iter1.end.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec iter1 hlt as ⟨o, iter', ho, hs, he⟩
      subst ho
      simp only
      have hlane : iter1.start.val < geometry.lanes.val := by rw [← h2]; exact hlt
      step with fill_seedColumns_spec geometry hv h0 iter1.start hlane ⟨0#u32, 2#u32⟩ memory1
        (by simp) (by simp) (seeded_congr h3 fun other _ => by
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
      exact seeded_congr h3 fun other hother => by simp [this, hother]
  · exact ⟨hle, hend, h⟩

/-- `Geometry::fill` from freshly allocated memory meets every assertion of the
memory wrapper, so each `Argon2Memory::compress` reads two set blocks, neither
of them its destination, and leaves every block of every lane set. -/
theorem fill_spec (geometry : mid.argon2.Geometry) (hv : Valid geometry)
    (hfit : 2 * geometry.lane_len.val ≤ Usize.size) (hpasses : 0 < geometry.passes.val)
    (g : low.Argon2Kernel) (memory : Argon2Memory) (h0 : Std.Array U8 64#usize)
    (h : Holds geometry memory (fun _ => 0)) :
    geometry.fill g memory h0 ⦃ memory' => Holds geometry memory' (fun _ => geometry.lane_len.val) ∧
      visible geometry memory' = matrix (low.argon2G g) geometry h0.val ⦄ := by
  unfold mid.argon2.Geometry.fill
  step with fill_seed_spec geometry hv h0 ⟨0#u32, geometry.lanes⟩ memory (by simp) rfl
    (by simp [Seeded, h]) as ⟨seeded, hseeded⟩
  step with fill_passes_spec geometry hv hfit g ⟨0#u32, geometry.passes⟩ seeded (by simp)
    (holds_congr hseeded.1 fun other _ => by simp [initialized]) as ⟨filled, hfilled, hx⟩
  have hseed : visible geometry seeded = initialMatrix geometry h0.val := by
    apply Matrix.ext
    funext l c
    by_cases hl : l < geometry.lanes.val
    · simp only [visible, initialMatrix, hl, true_and, hseeded.1.2.2 l hl]
      split
      · exact hseeded.2 l hl c (by assumption)
      · rfl
    · simp [visible, initialMatrix, hl]
  refine ⟨holds_congr hfilled fun other _ => ?_, ?_⟩
  · simp [initialized, Nat.ne_of_gt hpasses, hv.lane_len]
  · rw [hx, hseed]; rfl

/-- Every cost `Params::new` accepts is legal. -/
theorem params_new_legal (memory passes lanes : U32) :
    high.argon2.Params.new { memory_kib := memory, passes, lanes } ⦃ r => ∀ params, r = .Ok params → Legal params ⦄ := by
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
        geometry.segment_len.val = segmentLength params.memory_kib.val params.lanes.val ∧
        0 < geometry.passes.val ⦄ ⦄ := by
  obtain ⟨hpasses, hl, hlmax, hm⟩ := hp
  simp only [high.argon2.Params.cost, WP.spec_ok]
  apply WP.spec_mono (geometry_new_spec _ hl hlmax hm)
  rintro geometry ⟨hlanes, hpasses', hsegment, hlen, hrecip⟩
  have ⟨hseg2, hrounded⟩ := segmentLength_bounds _ _ hl hm
  have hmemory : params.memory_kib.val < wordBase := params.memory_kib.hBounds
  simp only at hlanes hpasses' hsegment hrecip
  refine ⟨⟨by rw [hlanes]; exact hl, by rw [hlanes]; exact hlmax, by rw [hrecip, hlanes],
    by rw [hsegment]; exact hseg2, hlen, ?_⟩, hlanes, hpasses', hsegment,
    by rw [hpasses']; exact hpasses⟩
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

/-- The rounded lane length never exceeds the requested block count. -/
theorem Legal.lane_bound {params : high.argon2.Params} (hp : Legal params) :
    4 * segmentLength params.memory_kib.val params.lanes.val ≤ params.memory_kib.val :=
  (Nat.le_mul_of_pos_left _ hp.2.1).trans (segmentLength_bounds _ _ hp.2.1 hp.2.2.2).2

/-- On x86_64 and aarch64, for every cost a caller can construct, the actual
Rust traversal, seeding and every pass, slice, lane, and segment index,
meets every assertion of the memory wrapper from the memory it allocates on:
each `Argon2Memory::compress` call's inputs are set blocks, neither one its
destination, and each `push` and `block` stays inside the set prefix. It
ends with every block of every lane set, which the final xor reads. -/
theorem traversal_spec (params : high.argon2.Params) (hp : Legal params)
    (hfit : 2 * params.memory_kib.val ≤ Usize.size) (g : low.Argon2Kernel) (h0 : Std.Array U8 64#usize) :
    params.cost ⦃ cost => mid.argon2.Geometry.new cost ⦃ geometry =>
      ∀ lanes memory, lanes.val = cost.lanes.val →
        Argon2Memory.new lanes geometry.lane_len = ok (.Ok memory) →
        geometry.fill g memory h0 ⦃ memory' =>
          Holds geometry memory' (fun _ => geometry.lane_len.val) ∧
          visible geometry memory' = matrix (low.argon2G g) geometry h0.val ⦄ ⦄ ⦄ := by
  have hvalid := geometry_valid params hp
  simp only [high.argon2.Params.cost, WP.spec_ok] at hvalid ⊢
  apply WP.spec_mono hvalid
  rintro geometry ⟨hv, hlanes, _, hs, hpasses⟩ lanes memory hl hnew
  have hroom : 2 * geometry.lane_len.val ≤ Usize.size := by
    rw [hv.lane_len, hs]
    exact (Nat.mul_le_mul_left 2 hp.lane_bound).trans hfit
  exact fill_spec geometry hv hroom hpasses g memory h0
    (new_holds (by rw [hl, hlanes]) hnew)

end Rind.Argon2
