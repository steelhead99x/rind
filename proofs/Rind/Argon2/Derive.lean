module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Api
public import Rind.Argon2.Final
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Rind.Argon2
open rind.argon2 rind.argon2.low.generic.argon2

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

variable {params : high.argon2.Params} {g : low.Argon2Kernel}

abbrev requested (params : high.argon2.Params) : mid.argon2.Cost :=
  ⟨params.memory_kib, params.passes, params.lanes⟩

/-- Only the allocator's decision, independent of the initial memory contents. -/
abbrev Allocates (params : high.argon2.Params) : Prop :=
  low.argon2Allocates (UScalar.cast .Usize params.lanes) (layout params).lane_len = true

theorem layout_spec (hp : Legal params) :
    mid.argon2.Geometry.new (requested params) = ok (layout params) ∧ Valid (layout params) := by
  have hv := geometry_valid params hp
  rw [high.argon2.Params.cost, WP.spec_ok] at hv
  obtain ⟨geometry, hg, hv, hl, hpass, hs, _⟩ := returned hv
  have heq : layout params = geometry := by
    rw [← hl] at hs
    simp only [layout, asWord, ← hv.reciprocal, ← hs, ← hv.lane_len, ← hl, ← hpass,
      UScalar.BitVec_ofNat_val, U64.BitVec_ofNat_val]
  rw [heq]
  exact ⟨hg, hv⟩

variable {target : Target} [Backend target]

/-- Follow the Rust driver on a successful allocation, from the requested
cost in H₀ through the rounded geometry to the tag from the last column. -/
theorem argon2id_spec (hp : Legal params) (hfit : 2 * params.memory_kib.val ≤ Usize.size)
    (ha : Allocates params)
    (hk : low.Argon2Kernel.new = ok g) (password salt secret data out : Slice U8)
    (hn : 0 < out.length) :
    mid.argon2.argon2id (requested params) password salt secret data out ⦃ status result =>
      status = .Ok () ∧ result.length = out.length ∧
      result.val = tag (low.argon2G g) params password.val salt.val secret.val data.val out.length ⦄ := by
  let cost := requested params
  let geometry := layout params
  obtain ⟨hg, hv⟩ := layout_spec hp
  have hpasses : 0 < geometry.passes.val := hp.1
  have hl : (UScalar.cast .Usize cost.lanes).val = geometry.lanes.val :=
    U32.cast_Usize_val_eq _
  let memory : Argon2Memory :=
    ⟨geometry.lane_len, List.replicate (UScalar.cast .Usize cost.lanes).val 0#usize, low.argon2Unset⟩
  have hm : Argon2Memory.new (UScalar.cast .Usize cost.lanes) geometry.lane_len = ok (.Ok memory) := by
    unfold Allocates at ha
    simp only [Argon2Memory.new, cost, geometry, ha, ite_true]
    rfl
  have hmem := new_holds (geometry := geometry) hl hm
  dsimp only [cost, geometry] at hm
  simp only [mid.argon2.argon2id, low.mcdt.Mcdt.enter, lift, bind_ok, hg, hm,
    core.result.Result.Insts.CoreOpsTry.branch, mid.blake2b.MAX_OUT_LEN, Array.to_slice_mut, hk]
  step with blake2b_new_spec 64#usize (by decide) (by decide) as ⟨ctx, h⟩
  step with blake2b_update_spec h _ as ⟨c1, h1⟩
  step with blake2b_update_spec h1 _ as ⟨c2, h2⟩
  step with blake2b_update_spec h2 _ as ⟨c3, h3⟩
  step with blake2b_update_spec h3 _ as ⟨c4, h4⟩
  step with blake2b_update_spec h4 _ as ⟨c5, h5⟩
  step with blake2b_update_spec h5 _ as ⟨c6, h6⟩
  step with update_prefixed_spec h6 password as ⟨c7, h7⟩
  step with update_prefixed_spec h7 salt as ⟨c8, h8⟩
  step with update_prefixed_spec h8 secret as ⟨c9, h9⟩
  step with update_prefixed_spec h9 data as ⟨c10, h10⟩
  let buf := Array.repeat 64#usize 0#u8
  step with blake2b_finish_spec h10 buf.to_slice (by simp [buf]) (by decide) as ⟨digest, hd, hh⟩
  let h0 := buf.from_slice digest
  have hh0 : h0.val = initialHash cost.lanes.val out.length cost.memory_kib.val cost.passes.val
      password.val salt.val secret.val data.val := by
    rw [show h0.val = digest.val from Array.from_slice_val _ _ hd]
    simp only [Array.val_to_slice, List.nil_append, le32_len, Slice.len_val] at hh
    simp only [le32_word, mid.argon2.VERSION, mid.argon2.ARGON2ID] at hh
    exact hh
  have hroom : 2 * geometry.lane_len.val ≤ Usize.size := by
    simp only [geometry, layout, UScalar.val, BitVec.toNat_ofNat]
    exact (Nat.mul_le_mul_left 2 ((Nat.mod_le _ _).trans hp.lane_bound)).trans hfit
  obtain ⟨filled, hf, hfilled, hmatrix⟩ := returned (fill_spec geometry hv hroom hpasses g memory h0 hmem)
  simp only [h0, buf] at hf
  rw [hf, bind_ok]
  step with final_block_spec hv hfilled _ hl as ⟨last, hlast⟩
  step with block_to_le_bytes_spec last as ⟨bytes, hb⟩
  step with long_hash_init_spec out.len (by rwa [Slice.len_val]) as ⟨c, hinit⟩
  step with blake2b_update_spec hinit _ as ⟨c', hfinal⟩
  rw [Slice.len_val, Array.val_to_slice] at hfinal
  step with long_hash_finish_spec out hfinal as ⟨result, hlen, htag⟩
  refine ⟨hlen, ?_⟩
  rw [htag, hb, hlast, hl, hmatrix, hh0, tag]

/-- The public API supplies empty secret and associated data. Both error
paths preserve the caller's output, including a refused matrix allocation. -/
theorem derive_spec (hp : Legal params) (hfit : 2 * params.memory_kib.val ≤ Usize.size)
    (hk : low.Argon2Kernel.new = ok g) (password salt out : Slice U8) :
    high.argon2.Secret.derive (some password) params salt out ⦃ status result =>
      if ValidLengths password salt out.length then
        if Allocates params then
          status = .Ok () ∧ result.length = out.length ∧
          result.val = tag (low.argon2G g) params password.val salt.val [] [] out.length
        else status = .Err .OutOfMemory ∧ result = out
      else status = .Err .WrongLength ∧ result = out ⦄ := by
  by_cases h : ValidLengths password salt out.length
  · simp only [high.argon2.Secret.derive, low.entry.Entry.new_secret, bind_ok, check_lengths_spec,
      Slice.len_val, ite_eq_left h, core.result.Result.Insts.CoreOpsTry.branch,
      high.argon2.Params.cost, password_eq, lift]
    by_cases ha : Allocates params
    · simp only [ite_eq_left ha]
      exact argon2id_spec hp hfit ha hk password salt (Std.Array.empty U8).to_slice
        (Std.Array.empty U8).to_slice out (by have := h.1.2.2.1; omega)
    · simp only [ite_eq_right ha]
      rw [allocation_failure_spec _ _ _ _ _ _ _ (layout_spec hp).1 (Bool.eq_false_iff.mpr ha)]
      simp
  · rw [(wrong_length_spec params password salt out h).1]
    simp [h]

theorem zeroise_spec (s : Slice U8) (bound : s.length < 2 ^ 63) :
    low.generic.zeroise.zeroise U8.Insts.RindLowGenericZeroiseZeroable s
      ⦃ result => result.val = List.replicate s.length 0#u8 ⦄ := by
  simp only [low.generic.zeroise.zeroise, massert, bound, ite_true, bind_ok, WP.spec_ok, Slice.from_val, wipe_eq]

/-- Verification reports length and allocation failures, then compares the
complete tag. It calls the wipe even on matrix allocation failure. -/
theorem verify_spec (hp : Legal params) (hfit : 2 * params.memory_kib.val ≤ Usize.size)
    (hk : low.Argon2Kernel.new = ok g) (password salt expected : Slice U8)
    (hcmp : ∀ x y : Slice U8, low.generic.ct_equal.ct_equal x y ⦃ b => b = decide (x.val = y.val) ⦄) :
    high.argon2.Secret.verify (some password) params salt expected ⦃ status =>
      status = if expected.length < 16 then .Err .WrongLength
        else if ¬ ValidLengths password salt expected.length then .Err .WrongLength
        else if reserveSucceeds 0 expected.length = false ∨ ¬ Allocates params then .Err .OutOfMemory
        else if tag (low.argon2G g) params password.val salt.val [] [] expected.length = expected.val
          then .Ok () else .Err .BadSignature ⦄ := by
  have hs : Slice.len expected < high.argon2.MIN_STORED_LEN ↔ expected.length < 16 := by
    simp [UScalar.lt_equiv, high.argon2.MIN_STORED_LEN]
  by_cases hshort : expected.length < 16
  · simp [high.argon2.Secret.verify, low.entry.Entry.new_secret, hs, hshort]
  simp only [hshort, ite_false]
  by_cases h : ValidLengths password salt expected.length
  case neg =>
    rw [(wrong_length_spec params password salt expected h).2]
    simp [h]
  by_cases hr : reserveSucceeds 0 expected.length = true
  case neg =>
    have hf := Bool.eq_false_iff.mpr hr
    rw [reserve_failure_spec _ _ _ _ h (Nat.le_of_not_lt hshort) hf]
    simp only [ite_eq_right (not_not.mpr h)]
    simp [hf]
  have hlen : (alloc.vec.Vec.new U8).val.length = 0 := by rfl
  simp only [high.argon2.Secret.verify, hs, hshort, ite_false, low.entry.Entry.new_secret, bind_ok, check_lengths_spec,
    Slice.len_val, ite_eq_left h, ite_eq_right (not_not.mpr h), core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.try_reserve_exact, hlen, hr, core.result.Result.is_err,
    high.argon2.Params.cost, password_eq, lift, alloc.vec.Vec.deref_mut]
  simp
  step with alloc.vec.Vec.resize_spec core.clone.CloneU8 _ _ 0#u8 rfl as ⟨buf, hb⟩
  have hl : buf.slice.length = expected.length := by
    change buf.val.length = expected.length
    simp [hb]
  have hbound : buf.slice.length < 2 ^ 63 := by
    rw [hl]
    exact lt_of_le_of_lt h.1.2.2.2 (by decide)
  by_cases ha : Allocates params
  case neg =>
    rw [allocation_failure_spec _ _ _ _ _ _ _ (layout_spec hp).1 (Bool.eq_false_iff.mpr ha)]
    simp only [bind_ok]
    step with zeroise_spec _ hbound
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, ha]
  unfold Allocates at ha
  simp only [ha, Bool.true_eq_false, ite_false]
  step with argon2id_spec hp hfit ha hk password salt (Std.Array.empty U8).to_slice
    (Std.Array.empty U8).to_slice buf.slice (by have := h.1.2.2.1; omega) as ⟨status, key, hs, hkey, ht⟩
  rw [hl] at ht
  subst status
  simp only [low.ct.into_public, bind_ok]
  step with hcmp _ _ as ⟨b, hcmp'⟩
  step with zeroise_spec _ (hkey ▸ hbound : key.length < 2 ^ 63)
  simp only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] at hcmp'
  simp only [hcmp', decide_eq_true_eq]
  change key.val = tag (low.argon2G g) params password.val salt.val [] [] expected.val.length at ht
  rw [← ht]
  split <;> simp

end Rind.Argon2
