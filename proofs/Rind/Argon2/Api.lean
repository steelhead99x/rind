module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Funs
public import Rind.Argon2.Spec
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Rind.Argon2
open rind.argon2

theorem password_eq (p : Slice U8) : high.argon2.Secret.password (some p) = ok p := by
  simp [high.argon2.Secret.password, core.option.Option.as_deref,
    core.option.Option.unwrap_or_default_shared, core.ops.deref.DerefBoxInst,
    alloc.boxed.Box.deref]

/-- RFC 9106 §3.1's lengths, with rind's own floor of eight salt bytes, which
the reference implementation also requires. -/
abbrev ValidLengths (password salt : Slice U8) (n : Nat) : Prop :=
  RfcLengths password.length salt.length n ∧ 8 ≤ salt.length

theorem check_lengths_spec (password salt : Slice U8) (n : Usize) :
    high.argon2.Secret.check_lengths (some password) salt n =
      ok (if ValidLengths password salt n.val then .Ok () else .Err .WrongLength) := by
  have hcast : (UScalar.cast UScalarTy.Usize core.num.U32.MAX).val = 2 ^ 32 - 1 := by
    simp only [UScalar.cast_val_eq, core.num.U32.MAX]
    rcases System.Platform.numBits_eq with h | h <;> simp [h, U32.rMax]
  simp only [ValidLengths, RfcLengths, high.argon2.Secret.check_lengths, password_eq, bind_ok,
    lift, ge_iff_le, UScalar.le_equiv, Slice.len_val, hcast]
  split_ifs <;> simp_all <;> omega

variable {target : Target} [Backend target]

/-- A refused matrix allocation propagates before the first output write. -/
theorem allocation_failure_spec (cost : mid.argon2.Cost) (geometry : mid.argon2.Geometry)
    (password salt secret data out : Slice U8)
    (hg : mid.argon2.Geometry.new cost = ok geometry)
    (ha : low.argon2Allocates (UScalar.cast .Usize cost.lanes) geometry.lane_len = false) :
    mid.argon2.argon2id cost password salt secret data out = ok (.Err .OutOfMemory, out) := by
  simp only [mid.argon2.argon2id, low.mcdt.Mcdt.enter, lift, bind_ok, hg,
    low.generic.argon2.Argon2Memory.new, ha, Bool.false_eq_true, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  simp

/-- Both public entry points reject invalid lengths before any allocation
or output write. -/
theorem wrong_length_spec (params : high.argon2.Params) (password salt out : Slice U8)
    (h : ¬ ValidLengths password salt out.length) :
    high.argon2.Secret.derive (some password) params salt out = ok (.Err .WrongLength, out) ∧
    high.argon2.Secret.verify (some password) params salt out = ok (.Err .WrongLength) := by
  by_cases hs : Slice.len out < high.argon2.MIN_STORED_LEN <;>
    simp [hs, high.argon2.Secret.derive, high.argon2.Secret.verify, low.entry.Entry.new_secret,
    check_lengths_spec, h, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- Verification reports a refused key reservation before starting Argon2. -/
theorem reserve_failure_spec (params : high.argon2.Params) (password salt tag : Slice U8)
    (h : ValidLengths password salt tag.length)
    (hl : 16 ≤ tag.length)
    (ha : reserveSucceeds 0 tag.length = false) :
    high.argon2.Secret.verify (some password) params salt tag = ok (.Err .OutOfMemory) := by
  have hs : ¬ Slice.len tag < high.argon2.MIN_STORED_LEN := by
    simpa [UScalar.lt_equiv, Slice.len_val, high.argon2.MIN_STORED_LEN] using hl
  have hlen : (alloc.vec.Vec.new U8).val.length = 0 := by rfl
  simp only [high.argon2.Secret.verify, hs, low.entry.Entry.new_secret, bind_ok,
    check_lengths_spec, Slice.len_val, ite_eq_left h, core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.try_reserve_exact, hlen, ha,
    Bool.false_eq_true, ite_false, core.result.Result.is_err]
  simp

end Rind.Argon2
