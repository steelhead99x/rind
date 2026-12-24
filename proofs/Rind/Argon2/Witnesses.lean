module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.HypothesisWitness
public import Rind.Argon2.Block
public import Rind.Argon2.Backend
@[expose] public section

open Aeneas Aeneas.Std Result
namespace Rind.Argon2.witness
open rind.argon2 rind.argon2.low.generic.argon2

-- One lane of eight blocks. The first two are seeds, so the first
-- compression is at index zero of slice one, with column zero available.
private abbrev geo := layout params
private theorem valid : Valid geo := (layout_spec legal).2
private theorem segment : geo.segment_len.val = 2 := by
  change (BitVec.ofNat System.Platform.numBits 2).toNat = 2
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

private theorem allocates :
    low.argon2Allocates (UScalar.cast .Usize params.lanes) geo.lane_len =
      low.argon2Allocates 1#usize 8#usize := by
  have hl : UScalar.cast .Usize params.lanes = 1#usize :=
    UScalar.eq_of_val_eq (U32.cast_Usize_val_eq _)
  have hm : geo.lane_len = 8#usize := UScalar.eq_of_val_eq (by rw [valid.lane_len, segment]; rfl)
  rw [hl, hm]

private theorem room : 2 * geo.lane_len.val ≤ Usize.size := by
  rw [valid.lane_len, segment]
  exact fits

private abbrev block := Array.repeat 128#usize 0#u64
private abbrev h0 := Array.repeat 64#usize 0#u8
private abbrev state := Array.repeat 16#usize 0#u64
private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice

private def memory (n : Usize) : Argon2Memory := ⟨geo.lane_len, [n], fun _ _ => block⟩

private theorem holds (n : Usize) : Holds geo (memory n) (fun _ => n.val) := by
  refine ⟨rfl, rfl, ?_⟩
  intro l hl
  change l < 1 at hl
  interval_cases l
  rfl

private abbrev kernel := portableKernel

-- Exercise the comparison contract with a backend that returns the
-- comparison flag directly, independent of either target's assembly.
private abbrev backend : Backend .x86_64 where
  new := ok kernel
  width := .narrow
  compare16 a b := ok (if a.val = b.val then 0#usize else 1#usize)
  compareBytes a b := ok (if a.val.take (min a.length b.length) = b.val.take (min a.length b.length)
    then 0#u8 else 1#u8)

attribute [local instance] backend

private theorem comparisons : Comparisons .x86_64 where
  fixed a b := by
    change ok (if a.val = b.val then 0#usize else 1#usize) ⦃ r => r.val = 0 ↔ a.val = b.val ⦄
    rw [WP.spec_ok]
    split <;> simp_all
  bytes a b := by
    let n := min a.length b.length
    change ok (if a.val.take n = b.val.take n then 0#u8 else 1#u8)
      ⦃ r => r.val = 0 ↔ a.val.take n = b.val.take n ⦄
    rw [WP.spec_ok]
    split <;> simp_all

theorem paramsNew : hypotheses_of% params_new_spec :=
  ⟨8#u32, 1#u32, 1#u32, by decide, by decide, by decide, by decide, trivial⟩

theorem geometryNew : hypotheses_of% geometry_new_spec :=
  ⟨requested params, by decide, by decide, by decide, trivial⟩

theorem remainder : hypotheses_of% directRemainder :=
  ⟨1, 0, by decide, by decide, by decide, trivial⟩

theorem lane : hypotheses_of% lane_of_spec :=
  ⟨geo, 0#u32, valid.lanes_pos, valid.lanes_lt, valid.reciprocal, trivial⟩

theorem referenceIndex : hypotheses_of% reference_index_spec :=
  ⟨geo, 0#u32, 1#usize, 0#usize, 0#u32, true, room, valid.segment, valid.lane_len,
    valid.lane_len_lt, by decide, by decide,
    by simp [segment], fun _ _ => rfl, trivial⟩

theorem reference : hypotheses_of% reference_spec :=
  ⟨geo, 0#u32, 1#usize, 0#u32, 0#usize, 0#u64, room, valid.lanes_pos, valid.lanes_lt,
    valid.reciprocal, valid.segment, valid.lane_len, valid.lane_len_lt, by decide, by decide,
    by simp [segment], trivial⟩

theorem ready : hypotheses_of% reference_compressReady :=
  ⟨geo, 0#u32, 1#usize, 0#u32, 0#usize, 0#u64, room, valid.lanes_pos, valid.lanes_lt,
    valid.reciprocal, valid.segment, valid.lane_len, valid.lane_len_lt, by decide, by decide,
    by simp [segment], valid.lanes_pos, fun _ => geo.segment_len.val,
    by simp, by simp, by simp, trivial⟩

theorem paramsLegal : hypotheses_of% params_new_legal := ⟨8#u32, 1#u32, 1#u32, trivial⟩

theorem geometry : hypotheses_of% geometry_valid := ⟨params, legal, trivial⟩

theorem compress : hypotheses_of% compress_spec := by
  refine ⟨geo, _, _, holds 2#usize, kernel, 0, 0#usize, 2#usize, 0#usize, 0#usize,
    valid.lane_len, valid.lane_len_lt, valid.lanes_pos, valid.lanes_pos, ?_, rfl,
    by decide, by decide, by decide, by decide, trivial⟩
  simp [segment]

theorem segments : hypotheses_of% fill_segments_spec := by
  refine ⟨geo, valid, room, kernel, 0#u32, 1#usize, 0#u32, 1#u32, memory 2#usize,
    by decide, by decide, by decide, by decide, ?_, trivial⟩
  apply holds_congr (holds 2#usize)
  intro l hl
  simp [initialized, segment]

theorem fill : hypotheses_of% fill_spec :=
  ⟨geo, valid, room, by decide, kernel, _, h0, holds 0#usize, trivial⟩

theorem traversal : hypotheses_of% traversal_spec := ⟨params, legal, fits, kernel, h0, trivial⟩

theorem fbla : hypotheses_of% fbla_spec := ⟨0#u64, 0#u64, trivial⟩

theorem gb : hypotheses_of% gb_spec :=
  ⟨state, 0#usize, 4#usize, 8#usize, 12#usize, by decide, by decide, by decide, by decide, trivial⟩

theorem blakeG : hypotheses_of% blake2b_g_spec :=
  ⟨state, 0#usize, 4#usize, 8#usize, 12#usize, 0#u64, 0#u64,
    by decide, by decide, by decide, by decide, trivial⟩

theorem permute16 : hypotheses_of% permute16_spec := ⟨state, trivial⟩

theorem blakeRound : hypotheses_of% blake2b_round_spec := by
  refine ⟨state, state, Array.repeat 16#usize 0#usize, ?_, trivial⟩
  intro i hi
  rw [index, Array.repeat_val, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]
  decide

theorem lengths : hypotheses_of% check_lengths_spec := ⟨bytes, bytes, 32#usize, trivial⟩

theorem allocationFailure (ha : low.argon2Allocates 1#usize 8#usize = false) :
    hypotheses_of% allocation_failure_spec :=
  ⟨_, backend, requested params, geo, bytes, bytes, empty, empty, tagBytes, (layout_spec legal).1,
    allocates.trans ha, trivial⟩

theorem wrongLength : hypotheses_of% wrong_length_spec :=
  ⟨_, backend, params, bytes, empty, tagBytes, by simp [ValidLengths, RfcLengths, empty], trivial⟩

theorem reserveFailure (ha : reserveSucceeds 0 32 = false) : hypotheses_of% reserve_failure_spec :=
  ⟨_, backend, params, bytes, bytes, tagBytes, by simp [ValidLengths, RfcLengths, bytes, tagBytes],
    by decide, ha, trivial⟩

private theorem fresh : ∃ ctx, Hashes ctx 32 [] :=
  WP.spec_exists (blake2b_new_spec 32#usize (by decide) (by decide))

theorem buffered : hypotheses_of% update_buffered_spec := by
  obtain ⟨ctx, _, hu, _⟩ := fresh
  exact ⟨ctx, empty, hu, trivial⟩

theorem fromBytes : hypotheses_of% block_from_le_bytes_spec := ⟨Array.repeat 1024#usize 0#u8, trivial⟩

theorem blakeCompress : hypotheses_of% blake2b_compress_spec :=
  ⟨Blake.iv, Array.repeat 128#usize 0#u8, 0#u128, false, trivial⟩

theorem blakeNew : hypotheses_of% blake2b_new_spec := ⟨32#usize, by decide, by decide, trivial⟩

theorem blakeUpdate : hypotheses_of% blake2b_update_spec := by
  obtain ⟨ctx, h⟩ := fresh
  exact ⟨ctx, _, _, h, bytes, trivial⟩

theorem blakeFinish : hypotheses_of% blake2b_finish_spec := by
  obtain ⟨ctx, h⟩ := fresh
  exact ⟨ctx, _, _, h, tagBytes, rfl, by decide, trivial⟩

theorem longInit : hypotheses_of% long_hash_init_spec := ⟨32#usize, by decide, trivial⟩

theorem longFinish : hypotheses_of% long_hash_finish_spec := by
  obtain ⟨ctx, h⟩ := WP.spec_exists (long_hash_init_spec 32#usize (by decide))
  exact ⟨ctx, [], tagBytes, by simpa using h, trivial⟩

theorem seedBlock : hypotheses_of% seed_block_spec := ⟨h0, 0#u32, 0#u32, trivial⟩

theorem addresses : hypotheses_of% next_addresses_spec := ⟨kernel, block, trivial⟩

theorem streams : hypotheses_of% fill_streams_spec :=
  ⟨geo, valid.total, kernel, 0#u32, 1#usize, 0#u32, 1#u32, true, 0#usize,
    by decide, by decide, by decide, trivial⟩

private theorem synced : ∃ i a, InSync geo kernel 0 1 0 1 0 0 i a := by
  obtain ⟨r, _, h⟩ := WP.spec_exists
    (fill_streams_spec geo valid.total kernel 0#u32 1#usize 0#u32 1#u32 true 0#usize
      (by decide) (by decide) (by decide))
  exact ⟨_, _, h rfl⟩

theorem refresh : hypotheses_of% refresh_spec := by
  obtain ⟨i, a, h⟩ := synced
  exact ⟨_, _, _, _, _, _, _, _, i, a, h, by decide, by decide, 0#usize, 0#usize,
    rfl, by decide, rfl, trivial⟩

theorem laneBody : hypotheses_of% fill_lane_body_spec := by
  obtain ⟨i, a, h⟩ := synced
  refine ⟨geo, valid, room, kernel, 0#u32, 1#usize, 0#u32, true, 0#usize, 2#usize,
    ⟨0#u32, 1#u32⟩, memory 2#usize, i, a, by decide, fun _ => h, by decide, by decide,
    ?_, ?_, by decide, by decide, by decide, by decide, ?_, trivial⟩
  · simp [segment]
  · simp [segment]
  · apply holds_congr (holds 2#usize)
    intro l hl
    change l < 1 at hl
    interval_cases l
    simp [initialized, segment]

theorem xor : hypotheses_of% xor_spec := ⟨block, block, trivial⟩

theorem finalBlock : hypotheses_of% final_block_spec :=
  ⟨geo, valid, _, holds geo.lane_len, 1#usize, rfl, trivial⟩

theorem toBytes : hypotheses_of% block_to_le_bytes_spec := ⟨block, trivial⟩

theorem argon (ha : low.argon2Allocates 1#usize 8#usize = true) : hypotheses_of% argon2id_spec :=
  ⟨params, kernel, _, backend, legal, fits, allocates.trans ha, rfl, bytes, bytes, empty, empty, tagBytes, by decide, trivial⟩

theorem derive : hypotheses_of% derive_spec :=
  ⟨params, kernel, _, backend, legal, fits, rfl, bytes, bytes, tagBytes, trivial⟩

theorem verify : hypotheses_of% verify_spec :=
  ⟨params, kernel, _, backend, legal, fits, rfl, bytes, bytes, tagBytes,
    @ct_equal_spec .x86_64 backend comparisons rfl, trivial⟩

theorem row : hypotheses_of% permute_row_spec := ⟨block, 0#usize, by decide, trivial⟩

theorem permuteBlock : hypotheses_of% permute_block_spec := ⟨block, trivial⟩

theorem scalar : hypotheses_of% scalar_compress_spec := ⟨block, block, none, trivial⟩

theorem previous : hypotheses_of% previous_word_spec :=
  ⟨geo, valid, _, _, holds 2#usize, 0#u32, 2#usize, valid.lanes_pos, by decide, trivial⟩

theorem push : hypotheses_of% push_spec :=
  ⟨geo, _, _, holds 0#usize, valid.lane_len_lt, 0#usize, valid.lanes_pos,
    by simp [valid.lane_len, segment], block, trivial⟩

theorem seed : hypotheses_of% fill_seed_spec :=
  ⟨geo, valid, h0, ⟨0#u32, 1#u32⟩, memory 0#usize, by decide, rfl,
    by refine ⟨?_, by simp⟩; simpa using holds 0#usize, trivial⟩

theorem zeroise : hypotheses_of% zeroise_spec := ⟨_, backend, tagBytes, by decide, trivial⟩

end Rind.Argon2.witness
