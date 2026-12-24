module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Funs
public import Rind.Argon2.Memory
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Rind.Argon2

open rind.argon2

private theorem usize_size_ge : wordBase ≤ Usize.size := by
  cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, wordBase, *]

/-- Every legal RFC cost is accepted by the extracted constructor. -/
theorem params_new_spec (memory passes lanes : U32)
    (hp : 0 < passes.val) (hl : 0 < lanes.val) (hlmax : lanes.val < 2 ^ 24)
    (hm : 8 * lanes.val ≤ memory.val) :
    high.argon2.Params.new { memory_kib := memory, passes, lanes } ⦃ r =>
      r = .Ok { memory_kib := memory, passes, lanes } ⦄ := by
  have hp' : passes ≠ 0#u32 := by scalar_tac
  have hl' : lanes ≠ 0#u32 := by scalar_tac
  simp only [high.argon2.Params.new, hp', hl', ite_false]
  step as ⟨max, hmax, _⟩
  have hmaxv : max.val = 2 ^ 24 := by simp [hmax, Nat.shiftLeft_eq, U32.size, U32.numBits]
  have hmax' : ¬ lanes ≥ max := by scalar_tac
  simp only [hmax', ite_false]
  step as ⟨wideMemory, hwMem⟩
  step as ⟨wideLanes, hwLanes⟩
  have hwMemVal : wideMemory.val = memory.val := by rw [hwMem, U32.cast_U64_val_eq]
  have hwLanesVal : wideLanes.val = lanes.val := by rw [hwLanes, U32.cast_U64_val_eq]
  step as ⟨min, hmin⟩
  have hminVal : min.val = 8 * lanes.val := by rw [hmin, hwLanesVal]
  have hcompare : ¬ wideMemory < min := by scalar_tac
  simp [hcompare]

/-- Segment rounding, totals, and the wrapped reciprocal in the extracted setup. -/
theorem geometry_new_spec (cost : mid.argon2.Cost)
    (hl : 0 < cost.lanes.val) (hlmax : cost.lanes.val < 2 ^ 24)
    (hm : 8 * cost.lanes.val ≤ cost.memory_kib.val) :
    mid.argon2.Geometry.new cost ⦃ r =>
      r.lanes = cost.lanes ∧ r.passes = cost.passes ∧
      r.segment_len.val = segmentLength cost.memory_kib.val cost.lanes.val ∧
      r.lane_len.val = 4 * r.segment_len.val ∧
      r.lane_reciprocal.val = reciprocal cost.lanes.val ⦄ := by
  have ⟨_, hrounded⟩ := segmentLength_bounds _ _ hl hm
  have hmem : cost.memory_kib.val < wordBase := cost.memory_kib.hBounds
  have husize := usize_size_ge
  have hsegment : 4 * segmentLength cost.memory_kib.val cost.lanes.val ≤ cost.memory_kib.val := by
    have h := Nat.mul_le_mul_right (4 * segmentLength cost.memory_kib.val cost.lanes.val) hl
    simpa using h.trans hrounded
  unfold mid.argon2.Geometry.new mid.argon2.SYNC_POINTS
  step as ⟨memory, hmemory⟩
  step as ⟨lanes, hlanes⟩
  have hm' : memory.val = cost.memory_kib.val := by rw [hmemory, U32.cast_Usize_val_eq]
  have hl' : lanes.val = cost.lanes.val := by rw [hlanes, U32.cast_Usize_val_eq]
  step as ⟨stride, hstride⟩
  have hs' : stride.val = 4 * cost.lanes.val := by rw [hstride, hl']
  step as ⟨segment, hseg⟩
  have hseg' : segment.val = segmentLength cost.memory_kib.val cost.lanes.val := by
    rw [hseg, hm', hs']
    rfl
  step as ⟨wideLanes, hwide⟩
  have hw' : wideLanes.val = cost.lanes.val := by rw [hwide, U32.cast_U64_val_eq]
  step as ⟨quotient, hquot⟩
  step as ⟨recip, hrecip⟩
  step as ⟨laneLength, hlen⟩
  refine ⟨hseg', ?_, ?_⟩
  · rw [hlen, Nat.mul_comm]
  · rw [hrecip, core.num.U64.wrapping_add_val_eq, hquot, hw']
    simp [reciprocal, reciprocalBase, U64.size, U64.numBits, U64.rMax]

/-- The extracted reducer computes J2 mod p, including the zero reciprocal at p = 1. -/
theorem lane_of_spec (geometry : mid.argon2.Geometry) (word : U32)
    (hl : 0 < geometry.lanes.val) (hlmax : geometry.lanes.val < 2 ^ 24)
    (hr : geometry.lane_reciprocal.val = reciprocal geometry.lanes.val) :
    geometry.lane_of word ⦃ r => r.val = word.val % geometry.lanes.val ⦄ := by
  have hword : word.val < wordBase := word.hBounds
  have hrem := Nat.mod_lt word.val hl
  have hex := directRemainder geometry.lanes.val word.val hl hlmax hword
  unfold mid.argon2.Geometry.lane_of
  step as ⟨wideWord, hw⟩
  step as ⟨fraction, hf⟩
  step as ⟨wideFraction, hwf⟩
  step as ⟨wideLanes, hwl⟩
  have hwf' : wideFraction.val = fraction.val := by rw [hwf, U64.cast_U128_val_eq]
  have hwl' : wideLanes.val = geometry.lanes.val := by rw [hwl, U32.cast_U128_val_eq]
  have hf' : fraction.val = (reciprocal geometry.lanes.val * word.val) % reciprocalBase := by
    rw [hf, core.num.U64.wrapping_mul_val_eq, hr, hw, U32.cast_U64_val_eq]
    simp [reciprocalBase, U64.size, U64.numBits]
  have hprod : wideFraction.val * wideLanes.val < U128.size := by
    rw [hwf', hwl']
    exact lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.le_of_lt fraction.hBounds) (Nat.le_of_lt hlmax))
      (by simp [U128.size, U128.numBits, UScalarTy.numBits])
  step as ⟨product, hproduct⟩
  step as ⟨upper, hupper, _⟩
  have hu : upper.val = word.val % geometry.lanes.val := by
    rw [hupper, Nat.shiftRight_eq_div_pow, hproduct, hwf', hwl', hf']
    exact hex
  simp only [UScalar.cast_val_eq, hu]
  exact Nat.mod_eq_of_lt (hrem.trans (hlmax.trans (by decide : 2 ^ 24 < wordBase)))

private theorem uscalar_zero_val : (0#32#uscalar : U32).val = 0 := by rfl

private theorem index_eq_zero_iff (index : Usize) :
    (index = 0#usize) ↔ index.val = 0 := by
  constructor <;> intro h <;> scalar_tac

private theorem decide_index_eq_zero (index : Usize) :
    (decide (index = 0#usize)).toNat = if index.val = 0 then 1 else 0 := by
  simp [index_eq_zero_iff, Bool.toNat]

/-- The extracted reference column is the RFC's zz-th entry of W. Before
wrapping, the start and relative index are both below the lane length. -/
theorem reference_index_spec (geometry : mid.argon2.Geometry) (pass : U32)
    (slice index : Usize) (j1 : U32) (sameLane : Bool)
    (hfit : 2 * geometry.lane_len.val ≤ Usize.size)
    (hsegment : 2 ≤ geometry.segment_len.val)
    (hlen : geometry.lane_len.val = 4 * geometry.segment_len.val)
    (hmem : geometry.lane_len.val < wordBase)
    (hslice : slice.val < 4) (hfirst : firstIndex pass.val slice.val ≤ index.val)
    (hindex : index.val < geometry.segment_len.val)
    (hforced : pass.val = 0 → slice.val = 0 → sameLane = true) :
    let segment := geometry.segment_len.val
    let count := referenceCount segment pass.val slice.val index.val sameLane
    geometry.reference_index pass slice index j1 sameLane ⦃ column =>
      column.val = (referenceStart segment pass.val slice.val +
        referenceOrdinal count j1.val) % (4 * segment) ⦄ := by
  dsimp only
  let segment := geometry.segment_len.val
  let count := referenceCount segment pass.val slice.val index.val sameLane
  have husize := usize_size_ge
  have hword : j1.val < wordBase := j1.hBounds
  obtain ⟨hpositive, hcount⟩ := referenceCount_bounds hsegment hslice hfirst hindex hforced
  obtain ⟨hy, hord⟩ := referenceOrdinal_lt hpositive hword
  change 0 < count at hpositive
  change count < 4 * segment at hcount
  have hslice_mul : slice.val * segment ≤ 3 * segment :=
    Nat.mul_le_mul_right segment (by omega)
  have hcolumn : slice.val * segment + index.val < 4 * segment := by omega
  have hmax : 4 * segment < wordBase := by simpa [segment, ← hlen] using hmem
  have hstart : referenceStart segment pass.val slice.val < 4 * segment := by
    unfold referenceStart
    split
    · omega
    · have h := Nat.mul_le_mul_right segment (show (slice.val + 1) % 4 ≤ 3 by omega)
      omega
  unfold mid.argon2.Geometry.reference_index
  apply WP.spec_bind (Pₘ := fun t =>
    t.1 = geometry.segment_len ∧ t.2.1 = geometry.lane_len ∧ t.2.2.val = count)
  · split
    · cases sameLane
      · simp only [Bool.false_eq_true, ite_false]
        have hcount' : count = slice.val * segment - (if index.val = 0 then 1 else 0) := by
          simp [count, referenceCount, uscalar_zero_val]
        apply WP.spec_bind (Pₘ := fun r => r.val = count)
        · step as ⟨base, hb⟩
          step as ⟨skip, hskip⟩
          have hv : skip.val = if index.val = 0 then 1 else 0 := by
            rw [hskip, decide_index_eq_zero]
          step as ⟨n, hn⟩ <;> scalar_tac
        · intro n hn
          simp [hn]
      · simp only [ite_true]
        have hcount' : count = slice.val * segment + index.val - 1 := by
          simp [count, referenceCount, uscalar_zero_val]
        apply WP.spec_bind (Pₘ := fun r => r.val = count)
        · step as ⟨base, hb⟩
          step as ⟨ending, he⟩
          step as ⟨n, hn⟩ <;> scalar_tac
        · intro n hn
          simp [hn]
    · rename_i hp
      have hp' : pass.val ≠ 0 := fun hz =>
        hp (UScalar.eq_of_val_eq (hz.trans uscalar_zero_val.symm))
      cases sameLane
      · simp only [Bool.false_eq_true, ite_false]
        have hcount' : count = 3 * segment - (if index.val = 0 then 1 else 0) := by
          simp [count, referenceCount, hp']
        apply WP.spec_bind (Pₘ := fun r => r.val = count)
        · step as ⟨base, hb⟩
          step as ⟨skip, hskip⟩
          have hv : skip.val = if index.val = 0 then 1 else 0 := by
            rw [hskip, decide_index_eq_zero]
          step as ⟨n, hn⟩ <;> scalar_tac
        · intro n hn
          simp [hn]
      · simp only [ite_true]
        have hcount' : count = 3 * segment + index.val - 1 := by
          simp [count, referenceCount, hp']
        apply WP.spec_bind (Pₘ := fun r => r.val = count)
        · step as ⟨base, hb⟩
          step as ⟨ending, he⟩
          step as ⟨n, hn⟩; scalar_tac
        · intro n hn
          simp [hn]
  · rintro ⟨seg, length, finishedWord⟩ ⟨rfl, rfl, hfinishedWord⟩
    step as ⟨finished, hfinished⟩
    have hfv : finished.val = count := by
      rw [hfinished, UScalar.cast_val_eq, hfinishedWord]
      exact Nat.mod_eq_of_lt (hcount.trans (hmax.trans (by simp [wordBase])))
    step as ⟨j1Left, hleft⟩
    step as ⟨j1Right, hright⟩
    have hleft' : j1Left.val = j1.val := by rw [hleft, U32.cast_U64_val_eq]
    have hright' : j1Right.val = j1.val := by rw [hright, U32.cast_U64_val_eq]
    have hsquare : j1Left.val * j1Right.val < reciprocalBase := by
      rw [hleft', hright']
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hword))
        (Nat.mul_lt_mul_of_pos_left hword (by decide : 0 < wordBase))
    step as ⟨square, hsquareWord⟩
    step as ⟨x, hx, _⟩
    have hx' : x.val = j1.val * j1.val / wordBase := by
      rw [hx, Nat.shiftRight_eq_div_pow, hsquareWord, hleft', hright']
    have hxb : x.val < wordBase := by
      rw [hx']
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < wordBase)).2
        (by rw [show wordBase * wordBase = reciprocalBase by decide]; simpa only [hleft', hright'] using hsquare)
    step as ⟨last, hlast⟩
    have hprod : finished.val * x.val < reciprocalBase := by
      have hfb : finished.val < wordBase := by rw [hfv]; exact hcount.trans hmax
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hfb))
        (Nat.mul_lt_mul_of_pos_left hxb (by decide : 0 < wordBase))
    step as ⟨product, hproduct⟩
    step as ⟨y, hyr, _⟩
    have hyv : y.val = count * (j1.val * j1.val / wordBase) / wordBase := by
      rw [hyr, Nat.shiftRight_eq_div_pow, hproduct, hfv, hx']
    step as ⟨relative, hrel⟩
    have hrelv : relative.val = referenceOrdinal count j1.val := by
      rw [hrel, hlast, hfv, hyv]
      rfl
    apply WP.spec_bind (Pₘ := fun start => start.val = referenceStart segment pass.val slice.val)
    · split
      · simp [referenceStart, uscalar_zero_val]
      · rename_i hp
        have hp' : pass.val ≠ 0 := fun hz =>
          hp (UScalar.eq_of_val_eq (hz.trans uscalar_zero_val.symm))
        unfold mid.argon2.SYNC_POINTS
        step as ⟨three, hthree⟩
        have hthreev : three.val = 3 := by scalar_tac
        split
        · rename_i heq
          have hs : slice.val = 3 := by scalar_tac
          simp [referenceStart, hp', hs]
        · rename_i hne
          have hs : slice.val + 1 < 4 := by scalar_tac
          step as ⟨nextSlice, hnextSlice⟩
          step as ⟨start, hstart'⟩
          · have h := Nat.mul_le_mul_right geometry.segment_len.val (Nat.le_of_lt hs)
            scalar_tac
          · simp [hstart', hnextSlice, referenceStart, hp', Nat.mod_eq_of_lt hs, segment]
    · intro start hstart'
      step as ⟨narrowed, hnarrowed⟩
      have hnarrowed' : narrowed.val = referenceOrdinal count j1.val := by
        rw [hnarrowed, UScalar.cast_val_eq, hrelv]
        apply Nat.mod_eq_of_lt
        simpa [Usize.size, Usize.numBits] using hord.trans (hcount.trans (hmax.trans_le husize))
      have hroom : start.val + narrowed.val < Usize.size := by
        rw [hstart', hnarrowed']
        have : 2 * (4 * segment) ≤ Usize.size := by rw [← hlen]; exact hfit
        omega
      step as ⟨column, hcolumn'⟩
      have hsum : column.val < 2 * (4 * segment) := by
        rw [hcolumn', hstart', hnarrowed']
        omega
      have hwrap := cyclicColumn_eq hsum
      rw [← hstart', ← hnarrowed', ← hcolumn', hwrap]
      split <;> rename_i hcond
      · have hcond' : 4 * segment ≤ column.val := by scalar_tac
        rw [ite_eq_left hcond']
        step as ⟨result, hresult⟩
        omega
      · have hcond' : ¬ 4 * segment ≤ column.val := by scalar_tac
        simp [hcond']


end Rind.Argon2
