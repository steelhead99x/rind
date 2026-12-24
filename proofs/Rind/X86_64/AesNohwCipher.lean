module
public import Rind.X86_64.AesNohwLanes
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.vale rind.simd
set_option linter.dupNamespace false

/-! # The bitsliced cipher

Encryption is FIPS 197's cipher on every block. Decryption visits the same round
keys backwards, adding each before InvMixColumns.
-/

namespace rind.x86_64.low.x86_64.aes_nohw
open rind.x86_64.aes.low.x86_64.aes_nohw

variable {alg : Algorithm} {kw : List (BitVec 32)} {s : Schedule} {N : Usize}

/-- Both blocks of each round's lane hold that round key. -/
def ScheduleIs (alg : Algorithm) (kw : List (BitVec 32)) (s : Schedule) : Prop :=
  s.rounds.val = nr alg ∧ ∀ r ≤ nr alg, ∀ i < 2, planeBlock s.keys.val[r]! i = roundKey alg kw r

private theorem keys_get {r : Nat} (hr : r ≤ nr alg) : (keyToRoundKeys alg kw)[r]! = roundKey alg kw r := by
  rw [keyToRoundKeys_eq, getElem!_range_map _ (by omega)]

private theorem nr_bounds (alg : Algorithm) : 1 ≤ nr alg ∧ nr alg ≤ 14 := by cases alg <;> decide

/-- Read a translated loop body as `lanesBody`. -/
local macro "lanes_body " body:ident : tactic => `(tactic| (
  funext it w
  simp only [$body:ident, lanesBody]
  congr 1
  funext ⟨o, it1⟩
  cases o <;> simp only [uncurry_apply_pair, Std.bind_assoc]))

/-! ## Encryption -/

private theorem first_round (w : Lanes N) (key : Lane) {k : Quad32} (hk : ∀ i < 2, planeBlock key i = k) :
    Schedule.encrypt_lanes_loop0 { start := 0#usize, «end» := N } w key ⦃ r =>
      ∀ q < 2 * N.val, batchBlock planeBlock r q = batchBlock wordBlock w q ^^^ k ⦄ := by
  have hb : @Schedule.encrypt_lanes_loop0.body N key = lanesBody fun a => (do
      let a ← transpose a
      add_round_key a key) := by
    lanes_body Schedule.encrypt_lanes_loop0.body
  unfold Schedule.encrypt_lanes_loop0
  rw [hb]
  apply lanes_spec (F := (· ^^^ k))
  intro a
  step with transpose_block a as ⟨a1, h1, _⟩
  apply WP.spec_mono (add_round_key_block a1 key)
  intro r hr i hi
  rw [hr i hi, h1 i hi, hk i hi]

private theorem middle_round (w : Lanes N) (key : Lane) {k : Quad32} (hk : ∀ i < 2, planeBlock key i = k) :
    Schedule.encrypt_lanes_loop1_loop0 { start := 0#usize, «end» := N } w key ⦃ r =>
      ∀ q < 2 * N.val, batchBlock planeBlock r q = evalRound (batchBlock planeBlock w q) k ⦄ := by
  have hb : @Schedule.encrypt_lanes_loop1_loop0.body N key = lanesBody fun a => (do
      let a ← sub_bytes a
      let a ← shift_rows a
      let a ← mix_columns a
      add_round_key a key) := by
    lanes_body Schedule.encrypt_lanes_loop1_loop0.body
  unfold Schedule.encrypt_lanes_loop1_loop0
  rw [hb]
  apply lanes_spec (F := (evalRound · k))
  intro a
  step with sub_bytes_block a as ⟨a1, h1⟩
  step with shift_rows_block a1 as ⟨a2, h2⟩
  step with mix_columns_block a2 as ⟨a3, h3⟩
  apply WP.spec_mono (add_round_key_block a3 key)
  intro r hr i hi
  rw [hr i hi, h3 i hi, h2 i hi, h1 i hi, hk i hi, evalRound]

private theorem last_round (w : Lanes N) (key : Lane) {k : Quad32} (hk : ∀ i < 2, planeBlock key i = k) :
    Schedule.encrypt_lanes_loop2 { start := 0#usize, «end» := N } w key ⦃ r =>
      ∀ q < 2 * N.val, batchBlock wordBlock r q = shiftRows (subBytes (batchBlock planeBlock w q)) ^^^ k ⦄ := by
  have hb : @Schedule.encrypt_lanes_loop2.body N key = lanesBody fun a => (do
      let a ← sub_bytes a
      let a ← shift_rows a
      let a ← add_round_key a key
      transpose a) := by
    lanes_body Schedule.encrypt_lanes_loop2.body
  unfold Schedule.encrypt_lanes_loop2
  rw [hb]
  apply lanes_spec (F := fun x => shiftRows (subBytes x) ^^^ k)
  intro a
  step with sub_bytes_block a as ⟨a1, h1⟩
  step with shift_rows_block a1 as ⟨a2, h2⟩
  step with add_round_key_block a2 key as ⟨a3, h3⟩
  apply WP.spec_mono (transpose_block a3)
  rintro r ⟨-, hr⟩ i hi
  rw [hr i hi, h3 i hi, h2 i hi, h1 i hi, hk i hi]

private theorem middle_rounds (h : ScheduleIs alg kw s) (w : Lanes N) :
    Schedule.encrypt_lanes_loop1 { start := 1#usize, «end» := s.rounds } s.keys w ⦃ r =>
      ∀ q < 2 * N.val, batchBlock planeBlock r q =
        evalRounds (batchBlock planeBlock w q) (keyToRoundKeys alg kw) (nr alg - 1) ⦄ := by
  have hn := nr_bounds alg
  unfold Schedule.encrypt_lanes_loop1
  apply loop.spec_decr_nat (fun x => nr alg - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ nr alg ∧ x.1.end.val = nr alg ∧
      ∀ q < 2 * N.val, batchBlock planeBlock x.2 q =
        evalRounds (batchBlock planeBlock w q) (keyToRoundKeys alg kw) (x.1.start.val - 1))
  · rintro ⟨it, st⟩ ⟨h1, hs, he, hst⟩
    simp only at h1 hs he hst ⊢
    unfold Schedule.encrypt_lanes_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step with Array.index_usize_spec s.keys it.start (by simp; omega) as ⟨k, hk⟩
      step with middle_round st k (fun i hi => by rw [hk, ← getElem!_pos]; exact h.2 _ (by omega) i hi) as ⟨w1, hw1⟩
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      intro q hq
      rw [hw1 q hq, hst q hq, show it'.start.val - 1 = it.start.val - 1 + 1 by omega, evalRounds,
        keys_get (by omega), Nat.sub_add_cancel h1]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simpa [show it.start.val = nr alg by omega] using hst
  · exact ⟨by simp, by simpa using hn.1, h.1, fun q _ => by simp [evalRounds]⟩

/-- `encrypt_lanes` is the cipher on each block. -/
theorem ScheduleIs.encrypt_lanes (h : ScheduleIs alg kw s) (N : Usize) (blocks : Slice Block)
    (hn : blocks.val.length ≤ 2 * N.val) :
    s.encrypt_lanes N blocks ⦃ r => r.val.length = blocks.val.length ∧
      ∀ q < blocks.val.length, loadBytes r.val[q]!.val = aesEncrypt alg kw (loadBytes blocks.val[q]!.val) ⦄ := by
  have hr := nr_bounds alg
  unfold Schedule.encrypt_lanes
  step with load_spec N blocks hn as ⟨w, hw⟩
  step with Array.index_usize_spec s.keys 0#usize (by simp) as ⟨k0, hk0⟩
  step with first_round w k0 (fun i hi => by rw [hk0, ← getElem!_pos]; exact h.2 0 (by omega) i hi) as ⟨w1, hw1⟩
  step with middle_rounds h w1 as ⟨w2, hw2⟩
  step with Array.index_usize_spec s.keys s.rounds (by simp [h.1]; omega) as ⟨kn, hkn⟩
  step with last_round w2 kn (fun i hi => by rw [hkn, ← getElem!_pos, h.1]; exact h.2 _ le_rfl i hi) as ⟨w3, hw3⟩
  apply WP.spec_mono (store_spec blocks w3 hn)
  rintro r ⟨hl, hr⟩
  refine ⟨hl, fun q hq => ?_⟩
  rw [hr q hq, hw3 q (by omega), hw2 q (by omega), hw1 q (by omega), hw q hq, aesEncrypt, evalCipher,
    keys_get (Nat.zero_le _), keys_get le_rfl]

/-! ## Decryption -/

private theorem inv_first_round (w : Lanes N) (key : Lane) {k : Quad32} (hk : ∀ i < 2, planeBlock key i = k) :
    Schedule.decrypt_lanes_loop0 { start := 0#usize, «end» := N } w key ⦃ r =>
      ∀ q < 2 * N.val, batchBlock planeBlock r q = invSubBytes (invShiftRows (batchBlock wordBlock w q ^^^ k)) ⦄ := by
  have hb : @Schedule.decrypt_lanes_loop0.body N key = lanesBody fun a => (do
      let a ← transpose a
      let a ← add_round_key a key
      let a ← inv_shift_rows a
      inv_sub_bytes a) := by
    lanes_body Schedule.decrypt_lanes_loop0.body
  unfold Schedule.decrypt_lanes_loop0
  rw [hb]
  apply lanes_spec (F := fun x => invSubBytes (invShiftRows (x ^^^ k)))
  intro a
  step with transpose_block a as ⟨a1, h1, _⟩
  step with add_round_key_block a1 key as ⟨a2, h2⟩
  step with inv_shift_rows_block a2 as ⟨a3, h3⟩
  apply WP.spec_mono (inv_sub_bytes_block a3)
  intro r hr i hi
  rw [hr i hi, h3 i hi, h2 i hi, h1 i hi, hk i hi]

private theorem inv_middle_round (w : Lanes N) (key : Lane) {k : Quad32} (hk : ∀ i < 2, planeBlock key i = k) :
    Schedule.decrypt_lanes_loop1_loop0 { start := 0#usize, «end» := N } w key ⦃ r =>
      ∀ q < 2 * N.val, batchBlock planeBlock r q = invRound (batchBlock planeBlock w q) k ⦄ := by
  have hb : @Schedule.decrypt_lanes_loop1_loop0.body N key = lanesBody fun a => (do
      let a ← add_round_key a key
      let a ← inv_mix_columns a
      let a ← inv_shift_rows a
      inv_sub_bytes a) := by
    lanes_body Schedule.decrypt_lanes_loop1_loop0.body
  unfold Schedule.decrypt_lanes_loop1_loop0
  rw [hb]
  apply lanes_spec (F := (invRound · k))
  intro a
  step with add_round_key_block a key as ⟨a1, h1⟩
  step with inv_mix_columns_block a1 as ⟨a2, h2⟩
  step with inv_shift_rows_block a2 as ⟨a3, h3⟩
  apply WP.spec_mono (inv_sub_bytes_block a3)
  intro r hr i hi
  rw [hr i hi, h3 i hi, h2 i hi, h1 i hi, hk i hi, invRound]

private theorem inv_last_round (w : Lanes N) (key : Lane) {k : Quad32} (hk : ∀ i < 2, planeBlock key i = k) :
    Schedule.decrypt_lanes_loop2 { start := 0#usize, «end» := N } w key ⦃ r =>
      ∀ q < 2 * N.val, batchBlock wordBlock r q = batchBlock planeBlock w q ^^^ k ⦄ := by
  have hb : @Schedule.decrypt_lanes_loop2.body N key = lanesBody fun a => (do
      let a ← add_round_key a key
      transpose a) := by
    lanes_body Schedule.decrypt_lanes_loop2.body
  unfold Schedule.decrypt_lanes_loop2
  rw [hb]
  apply lanes_spec (F := (· ^^^ k))
  intro a
  step with add_round_key_block a key as ⟨a1, h1⟩
  apply WP.spec_mono (transpose_block a1)
  rintro r ⟨-, hr⟩ i hi
  rw [hr i hi, h1 i hi, hk i hi]

/-- The middle round keys, last first, as decryption folds them. -/
private def midKeys (alg : Algorithm) (kw : List (BitVec 32)) : List Quad32 :=
  (((keyToRoundKeys alg kw).take (nr alg)).drop 1).reverse

private theorem midKeys_length : (midKeys alg kw).length = nr alg - 1 := by
  simp [midKeys, keyToRoundKeys_eq]

private theorem midKeys_get {j : Nat} (hj : j < nr alg - 1) : (midKeys alg kw)[j]! = roundKey alg kw (nr alg - 1 - j) := by
  rw [getElem!_pos _ _ (by rw [midKeys_length]; exact hj)]
  simp only [midKeys, List.getElem_reverse, List.getElem_drop, List.getElem_take, keyToRoundKeys_eq,
    List.getElem_map, List.getElem_range, List.length_drop, List.length_take, List.length_map, List.length_range]
  congr 1
  omega

private theorem inv_middle_rounds (h : ScheduleIs alg kw s) (w : Lanes N) :
    Schedule.decrypt_lanes_loop1 { start := 1#usize, «end» := s.rounds } s.keys s.rounds w ⦃ r =>
      ∀ q < 2 * N.val, batchBlock planeBlock r q =
        (midKeys alg kw).foldl invRound (batchBlock planeBlock w q) ⦄ := by
  have hn := nr_bounds alg
  unfold Schedule.decrypt_lanes_loop1
  apply loop.spec_decr_nat (fun x => nr alg - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ nr alg ∧ x.1.end.val = nr alg ∧
      ∀ q < 2 * N.val, batchBlock planeBlock x.2 q =
        ((midKeys alg kw).take (x.1.start.val - 1)).foldl invRound (batchBlock planeBlock w q))
  · rintro ⟨it, st⟩ ⟨h1, hs, he, hst⟩
    simp only at h1 hs he hst ⊢
    unfold Schedule.decrypt_lanes_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      have hs' := h.1
      step as ⟨i, hi⟩
      step with Array.index_usize_spec s.keys i (by simp; omega) as ⟨k, hk⟩
      step with inv_middle_round st k (fun i hi => by rw [hk, ← getElem!_pos]; exact h.2 _ (by omega) i hi) as ⟨w1, hw1⟩
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      intro q hq
      have hl : it.start.val - 1 < (midKeys alg kw).length := by rw [midKeys_length]; omega
      rw [hw1 q hq, hst q hq, show it'.start.val - 1 = it.start.val - 1 + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem hl, ← getElem!_pos, midKeys_get (by omega)]
      simp [show i.val = nr alg - 1 - (it.start.val - 1) by omega]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simpa [show it.start.val = nr alg by omega, ← midKeys_length (alg := alg) (kw := kw)] using hst
  · exact ⟨by simp, by simpa using hn.1, h.1, fun q _ => by simp⟩

/-- `decrypt_lanes` is the inverse cipher on each block. -/
theorem ScheduleIs.decrypt_lanes (h : ScheduleIs alg kw s) (N : Usize) (blocks : Slice Block)
    (hn : blocks.val.length ≤ 2 * N.val) :
    Schedule.decrypt_lanes N s blocks ⦃ r => r.val.length = blocks.val.length ∧
      ∀ q < blocks.val.length, loadBytes r.val[q]!.val = aesDecrypt alg kw (loadBytes blocks.val[q]!.val) ⦄ := by
  have hr := nr_bounds alg
  unfold Schedule.decrypt_lanes
  step with load_spec N blocks hn as ⟨w, hw⟩
  step with Array.index_usize_spec s.keys s.rounds (by simp [h.1]; omega) as ⟨kn, hkn⟩
  step with inv_first_round w kn (fun i hi => by rw [hkn, ← getElem!_pos, h.1]; exact h.2 _ le_rfl i hi) as ⟨w1, hw1⟩
  step with inv_middle_rounds h w1 as ⟨w2, hw2⟩
  step with Array.index_usize_spec s.keys 0#usize (by simp) as ⟨k0, hk0⟩
  step with inv_last_round w2 k0 (fun i hi => by rw [hk0, ← getElem!_pos]; exact h.2 0 (by omega) i hi) as ⟨w3, hw3⟩
  apply WP.spec_mono (store_spec blocks w3 hn)
  rintro r ⟨hl, hr⟩
  refine ⟨hl, fun q hq => ?_⟩
  rw [hr q hq, hw3 q (by omega), hw2 q (by omega), hw1 q (by omega), hw q hq, aesDecrypt,
    eqInvCipher_forward_keys _ _ _ (by simp [keyToRoundKeys_eq]), keys_get (Nat.zero_le _), keys_get le_rfl, midKeys]

/-! ## Batches -/

/-- The most blocks a pass takes, `BATCH`: eight in four lanes, or, as `admin/prove` writes this line
for a target whose build has no 128-bit vectors, two in one. -/
scoped notation "batch" => 8

theorem batch_spec : BATCH ⦃ n => n.val = batch ⦄ := by
  unfold BATCH LANES
  step as ⟨n, hn⟩
  simp [hn]

theorem ScheduleIs.encrypt_batch (h : ScheduleIs alg kw s) (blocks : Slice Block) (hn : blocks.val.length ≤ batch) :
    s.encrypt_batch blocks ⦃ r => r.val.length = blocks.val.length ∧
      ∀ q < blocks.val.length, loadBytes r.val[q]!.val = aesEncrypt alg kw (loadBytes blocks.val[q]!.val) ⦄ := by
  unfold Schedule.encrypt_batch
  simp only
  split
  · exact h.encrypt_lanes 1#usize blocks (by scalar_tac)
  · exact h.encrypt_lanes _ blocks (by scalar_tac)

theorem ScheduleIs.decrypt_batch (h : ScheduleIs alg kw s) (blocks : Slice Block) (hn : blocks.val.length ≤ batch) :
    Schedule.decrypt_batch s blocks ⦃ r => r.val.length = blocks.val.length ∧
      ∀ q < blocks.val.length, loadBytes r.val[q]!.val = aesDecrypt alg kw (loadBytes blocks.val[q]!.val) ⦄ := by
  unfold Schedule.decrypt_batch
  simp only
  split
  · exact h.decrypt_lanes 1#usize blocks (by scalar_tac)
  · exact h.decrypt_lanes _ blocks (by scalar_tac)

end rind.x86_64.low.x86_64.aes_nohw
