module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Spec
@[expose] public section

/-!
# Argon2 memory traversal

The model follows the seed loop and the pass, slice, lane, and index
ranges in the Rust implementation. The state counts the blocks initialized
in each lane, as `Argon2Memory::set` does. The address computations can
supply any 64-bit word. `Caller.lean` applies the extracted selection
theorem at each iteration. `admin/prove` checks these quotes against both
the traversal and the memory wrapper.

```rust
const SYNC_POINTS: usize = 4;

    let lanes = cost.lanes as usize;

    let geometry = Geometry::new(cost);

    let mut memory = Memory::new(lanes, geometry.lane_len)?;

    for lane in 0..cost.lanes {
        for column in 0..2u32 {
            h0[64..68].copy_from_slice(&column.to_le_bytes());
            h0[68..].copy_from_slice(&lane.to_le_bytes());
            long_hash(&[&h0], &mut bytes);
            let mut block = Block::ZERO;
            for (word, bytes) in block.0.iter_mut().zip(bytes.as_chunks::<8>().0) {
                *word = u64::from_le_bytes(*bytes);
            }
            memory.push(lane as usize, block);
        }
    }

    for pass in 0..cost.passes {
        for slice in 0..SYNC_POINTS {
            // A slice's segments reference only each other's earlier slices,
            // so filling them one after another gives what filling them in
            // parallel would.
            for lane in 0..cost.lanes {
                geometry.fill_segment(g, &mut memory, pass, slice, lane);
            }
        }
    }

    fn fill_segment(
        &self,
        g: Argon2Kernel,
        memory: &mut Memory,
        pass: u32,
        slice: usize,
        lane: u32,
    ) {
        // Argon2id takes its first pass's first half of references from a
        // stream that depends only on public values, and the rest from the
        // memory itself.
        let independent = pass == 0 && slice < SYNC_POINTS / 2;
        let mut input = Block::ZERO;
        let mut addresses = Block::ZERO;
        if independent {
            input.0[..6].copy_from_slice(&[
                pass as u64,
                lane as u64,
                slice as u64,
                (self.lanes as usize * self.lane_len) as u64,
                self.passes as u64,
                ARGON2ID as u64,
            ]);
        }

        // The first two blocks of each lane were set from H0.
        let first = if pass == 0 && slice == 0 { 2 } else { 0 };
        if independent && first != 0 {
            addresses = next_addresses(g, &mut input);
        }

        for index in first..self.segment_len {
            let column = slice * self.segment_len + index;
            let random = match independent {
                true => {
                    if index % ADDRESSES_PER_BLOCK == 0 {
                        addresses = next_addresses(g, &mut input);
                    }
                    addresses.0[index % ADDRESSES_PER_BLOCK]
                }
                // The one place Argon2 indexes by a secret: the leak that
                // buys its resistance to time-memory trade-offs, which
                // RFC 9106 and RFC 9807 accept, and `AGENTS.md` excepts.
                false => {
                    let previous = match column {
                        0 => self.lane_len - 1,
                        _ => column - 1,
                    };
                    low::ct::into_public(memory.block(lane as usize, previous).0[0])
                }
            };

            let (reference_lane, reference_column) =
                self.reference(pass, slice, lane, index, random);
            memory.compress(
                g,
                (lane as usize, column),
                (reference_lane as usize, reference_column),
            );
        }
    }

pub(crate) struct Argon2Memory {
    // One reservation per lane, never given a length: `set` says what is
    // initialized. Separate, since one allocation of RFC 9106's first
    // recommendation, 2 GiB, passes `isize::MAX` on 32-bit targets.
    lanes: Vec<Vec<Argon2Block>>,
    lane_len: usize,
    // How many blocks from the start of each lane are set.
    set: Vec<usize>,
}

    pub(crate) fn new(lanes: usize, lane_len: usize) -> Result<Self, Error> {
        // Built apart from `Self`, so a failed reservation frees the earlier
        // ones without `drop` writing to their untouched pages.
        let mut reserved = Vec::new();
        let mut set = Vec::new();
        reserved
            .try_reserve_exact(lanes)
            .and_then(|()| set.try_reserve_exact(lanes))
            .map_err(|_| Error::OutOfMemory)?;
        for _ in 0..lanes {
            let mut lane = Vec::new();
            lane.try_reserve_exact(lane_len)
                .map_err(|_| Error::OutOfMemory)?;
            reserved.push(lane);
        }
        set.resize(lanes, 0);
        Ok(Self {
            lanes: reserved,
            lane_len,
            set,
        })
    }

    pub(crate) fn push(&mut self, lane: usize, block: Argon2Block) {
        let column = self.set[lane];
        assert!(column < self.lane_len);
        self.lanes[lane].spare_capacity_mut()[column].write(block);
        self.set[lane] += 1;
    }

    pub(crate) fn block(&self, lane: usize, column: usize) -> &Argon2Block {
        assert!(column < self.set[lane]);
        // SAFETY: the block lies in the lane's reservation, since `set`
        // counts no further than `lane_len`, and is set.
        unsafe { &*self.lanes[lane].as_ptr().add(column) }
    }

    pub(crate) fn compress(
        &mut self,
        g: Argon2Kernel,
        (lane, column): (usize, usize),
        (reference_lane, reference_column): (usize, usize),
    ) {
        let previous = match column {
            0 => self.lane_len - 1,
            _ => column - 1,
        };
        let set = self.set[lane];
        assert!(column < self.lane_len && column <= set && previous < set);
        assert!(reference_column < self.set[reference_lane]);
        assert!(previous != column && (reference_lane, reference_column) != (lane, column));

        let (before, rest) = self.lanes.split_at_mut(lane);
        let (current, after) = rest
            .split_first_mut()
            .expect("set[lane] above indexed lane, so lanes has one from lane on");
        let other = match reference_lane < lane {
            true => Some(&before[reference_lane]),
            false => after.get(reference_lane.wrapping_sub(lane + 1)),
        };
        let (head, rest) = current.spare_capacity_mut().split_at_mut(column);
        let (out_block, tail) = rest
            .split_first_mut()
            .expect("column < lane_len, asserted, and the lane reserved lane_len blocks");
        let pick = |i: usize| match i < column {
            true => &head[i],
            false => &tail[i - column - 1],
        };
        // SAFETY: both are set, as asserted above, and another lane's block
        // lies in its reservation, since its `set` counts no further than
        // `lane_len`.
        let (previous, reference) = unsafe {
            (
                pick(previous).assume_init_ref(),
                match other {
                    Some(other) => &*other.as_ptr().add(reference_column),
                    None => pick(reference_column).assume_init_ref(),
                },
            )
        };
        match column == set {
            true => {
                g.compress(previous, reference, Argon2Out::Set(out_block));
                self.set[lane] += 1;
            }
            // SAFETY: the block is set, since `column` is below `set`.
            false => g.compress(
                previous,
                reference,
                Argon2Out::Xor(unsafe { out_block.assume_init_mut() }),
            ),
        }
    }

```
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

/-- After the fourth slice of pass zero, all lanes are initialized. -/
theorem initialized_nextPass {lanes segment pass other : Nat} (hother : other < lanes) :
    initialized segment pass 3 lanes segment other =
      initialized segment (pass + 1) 0 0 0 other := by
  by_cases hp : pass = 0 <;> simp [initialized, hp, hother]

/-- Run a half-open range, indexed by its first value and length. -/
private def visit (f : Nat → (Nat → Nat) → Nat → Nat) (start : Nat) :
    Nat → (Nat → Nat) → Nat → Nat
  | 0, set => set
  | size + 1, set => visit f (start + 1) size (f start set)

private theorem visit_invariant (f : Nat → (Nat → Nat) → Nat → Nat)
    (P : Nat → (Nat → Nat) → Prop)
    (step : ∀ i set, P i set → P (i + 1) (f i set))
    (count start : Nat) (set : Nat → Nat) (h : P start set) :
    P (start + count) (visit f start count set) := by
  induction count generalizing start set with
  | zero => simpa [visit] using h
  | succ count ih =>
    simpa [visit, Nat.add_assoc, Nat.add_comm 1 count] using
      ih (start + 1) (f start set) (step start set h)

private def writeBlock (pass lane : Nat) (before : Nat → Nat) (other : Nat) : Nat :=
  if pass = 0 ∧ other = lane then before other + 1 else before other

private def visitSegment (endIndex pass slice lane : Nat) (set : Nat → Nat) : Nat → Nat :=
  let start := firstIndex pass slice
  visit (fun _ => writeBlock pass lane) start (endIndex - start) set

private theorem visitSegment_invariant {lanes segment pass slice lane endIndex : Nat}
    (hs : firstIndex pass slice ≤ endIndex) (set : Nat → Nat)
    (h : ∀ other < lanes, set other = initialized segment pass slice lane (firstIndex pass slice) other) :
    ∀ other < lanes, visitSegment endIndex pass slice lane set other =
      initialized segment pass slice lane endIndex other := by
  let start := firstIndex pass slice
  simpa only [visitSegment, start, Nat.add_sub_of_le hs] using
    visit_invariant (fun _ => writeBlock pass lane) (fun index set =>
      ∀ other < lanes, set other = initialized segment pass slice lane index other)
      (by
        intro i before hbefore other hother
        simp only [writeBlock, initialized_step, hbefore other hother])
      (endIndex - start) start set h

private def visitSlice (lanes segment pass slice : Nat) (set : Nat → Nat) : Nat → Nat :=
  visit (fun lane => visitSegment segment pass slice lane) 0 lanes set

private theorem visitSlice_invariant {lanes segment pass slice : Nat}
    (hsegment : 2 ≤ segment) (set : Nat → Nat)
    (h : ∀ other < lanes, set other = initialized segment pass slice 0 (firstIndex pass slice) other) :
    ∀ other < lanes, visitSlice lanes segment pass slice set other =
      initialized segment pass (slice + 1) 0 (firstIndex pass (slice + 1)) other := by
  have hi := visit_invariant (fun lane => visitSegment segment pass slice lane)
    (fun lane set => ∀ other < lanes,
      set other = initialized segment pass slice lane (firstIndex pass slice) other)
    (by
      intro lane before hbefore other hother
      have hfirst : firstIndex pass slice ≤ segment := by
        unfold firstIndex
        split <;> omega
      rw [visitSegment_invariant hfirst before hbefore other hother, initialized_nextLane hsegment])
    lanes 0 set h
  intro other hother
  rw [show visitSlice lanes segment pass slice set other =
      initialized segment pass slice lanes (firstIndex pass slice) other by simpa [visitSlice] using hi other hother,
    ← initialized_nextSlice hother hsegment]
  by_cases hp : pass = 0 <;> simp [initialized, hp, hother]

private def visitPass (lanes segment pass : Nat) (set : Nat → Nat) : Nat → Nat :=
  visit (fun slice => visitSlice lanes segment pass slice) 0 4 set

private theorem visitPass_invariant {lanes segment pass : Nat}
    (hsegment : 2 ≤ segment) (set : Nat → Nat)
    (h : ∀ other < lanes, set other = initialized segment pass 0 0 (firstIndex pass 0) other) :
    ∀ other < lanes, visitPass lanes segment pass set other =
      initialized segment (pass + 1) 0 0 (firstIndex (pass + 1) 0) other := by
  have hi := visit_invariant (fun slice => visitSlice lanes segment pass slice)
    (fun slice set => ∀ other < lanes,
      set other = initialized segment pass slice 0 (firstIndex pass slice) other)
    (fun _ before hbefore => visitSlice_invariant hsegment before hbefore)
    4 0 set h
  intro other hother
  simp only [Nat.zero_add] at hi
  rw [visitPass, hi other hother, ← initialized_nextSlice (slice := 3) hother hsegment,
    initialized_nextPass hother]
  simp [firstIndex]

private def seedPrefixes (lanes : Nat) : Nat → Nat :=
  visit (fun lane => visit (fun _ => writeBlock 0 lane) 0 2) 0 lanes (fun _ => 0)

private theorem seedPrefixes_eq {lanes other : Nat} (hother : other < lanes) :
    seedPrefixes lanes other = 2 := by
  have h := visit_invariant (fun lane => visit (fun _ => writeBlock 0 lane) 0 2)
    (fun lane set => ∀ other < lanes, set other = if other < lane then 2 else 0)
    (by
      intro lane before hbefore i hi
      have hb := hbefore i hi
      by_cases heq : i = lane
      · subst i
        simp [visit, writeBlock, hb]
      · have hnext : i < lane + 1 ↔ i < lane := by omega
        simp [visit, writeBlock, heq, hnext, hb])
    lanes 0 (fun _ => 0) (by simp)
  simpa [seedPrefixes, hother] using h other hother

/-- The prefix state after the pass, slice, lane and index ranges in order.
Seeding pushes twice per lane. Only first-pass writes extend a prefix. -/
@[no_expose] def fillPrefixes (lanes segment passes : Nat) : Nat → Nat :=
  visit (fun pass => visitPass lanes segment pass) 0 passes (seedPrefixes lanes)

private theorem fillPrefixes_invariant {lanes segment passes : Nat} (hsegment : 2 ≤ segment) :
    ∀ other < lanes, fillPrefixes lanes segment passes other =
      initialized segment passes 0 0 (firstIndex passes 0) other := by
  simpa only [fillPrefixes, Nat.zero_add] using
    visit_invariant (fun pass => visitPass lanes segment pass)
      (fun pass set => ∀ other < lanes,
        set other = initialized segment pass 0 0 (firstIndex pass 0) other)
      (fun _ before hbefore => visitPass_invariant hsegment before hbefore)
      passes 0 (seedPrefixes lanes) (by
        intro i hi
        rw [seedPrefixes_eq hi, show firstIndex 0 0 = 2 by decide, initialized_seed])

theorem fillPrefixes_full {lanes segment passes : Nat} (hsegment : 2 ≤ segment)
    (hpasses : 0 < passes) {other : Nat} (hother : other < lanes) :
    fillPrefixes lanes segment passes other = 4 * segment := by
  simpa [initialized, Nat.ne_of_gt hpasses] using
    fillPrefixes_invariant (passes := passes) hsegment other hother

/-- Run every range only up to the current loop position. This is the state
before the current compression in the quoted traversal. -/
@[no_expose] def prefixesBefore (lanes segment pass slice lane index : Nat) : Nat → Nat :=
  let afterPasses := fillPrefixes lanes segment pass
  let afterSlices := visit (fun sl => visitSlice lanes segment pass sl) 0 slice afterPasses
  let afterLanes := visit (fun k => visitSegment segment pass slice k) 0 lane afterSlices
  visitSegment index pass slice lane afterLanes

theorem prefixesBefore_eq_initialized {lanes segment pass slice lane index other : Nat}
    (hsegment : 2 ≤ segment) (hindex : firstIndex pass slice ≤ index) (hother : other < lanes) :
    prefixesBefore lanes segment pass slice lane index other =
      initialized segment pass slice lane index other := by
  let afterPasses := fillPrefixes lanes segment pass
  let afterSlices := visit (fun sl => visitSlice lanes segment pass sl) 0 slice afterPasses
  let afterLanes := visit (fun k => visitSegment segment pass slice k) 0 lane afterSlices
  have hi := visit_invariant (fun sl => visitSlice lanes segment pass sl)
    (fun sl set => ∀ k < lanes, set k = initialized segment pass sl 0 (firstIndex pass sl) k)
    (fun _ before hb => visitSlice_invariant hsegment before hb)
    slice 0 afterPasses (fillPrefixes_invariant hsegment)
  have hslice : ∀ k < lanes, afterSlices k = initialized segment pass slice 0 (firstIndex pass slice) k := by
    simpa only [afterSlices, Nat.zero_add] using hi
  have hn := visit_invariant (fun k => visitSegment segment pass slice k)
    (fun k set => ∀ l < lanes, set l = initialized segment pass slice k (firstIndex pass slice) l)
    (by
      intro k before hb l hl
      have hfirst : firstIndex pass slice ≤ segment := by
        unfold firstIndex
        split <;> omega
      rw [visitSegment_invariant hfirst before hb l hl, initialized_nextLane hsegment])
    lane 0 afterSlices hslice
  have hlane : ∀ k < lanes, afterLanes k = initialized segment pass slice lane (firstIndex pass slice) k := by
    simpa only [afterLanes, Nat.zero_add] using hn
  exact visitSegment_invariant hindex afterLanes hlane other hother


end Rind.Argon2
