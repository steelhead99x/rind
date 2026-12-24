import Rind.Aarch64.Generated.AssemblyLinked
import Rind.Aarch64.Generated.S2nSha3
open Aeneas Aeneas.Std rind.spec

namespace rind.aarch64

-- The permutation applies only with the specified round constants.
example (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄ :=
  sha3_keccak_f1600_spec_generated a rc hrc

set_option linter.unusedVariables false in
example (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize) : True := by
  fail_if_success
    have : low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
        r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄ := by
      apply sha3_keccak_f1600_spec_generated
      assumption
  trivial

/-! No `CallDesc` describes a call that cannot happen, or whose Sail runs would
hold vacuously because no machine can hold its code (kixel-ai/rind#2552).
`test-hol-axioms.lean` checks that both targets refuse arguments memory has no
room for. -/

section
open abi aapcs64

-- The rule does not say what a caller promises about the stack, so no call may use it.
example {α} [Layout α] (d : CallDesc α) : d.stack ≠ 16 := by simp [d.noStack]

-- The linker must resolve a symbol's address and a call.
open ArmPilot.Routine in
example : ¬ Loads (inlineObject (.block [.vg (.adrSym .x0 "TABLE")])) := by decide +kernel
open ArmPilot.Routine in
example : ¬ Loads (inlineObject (.call "helper" (.block []))) := by decide +kernel
example : ¬ Loads (.call "helper" (.block []) : VG.Prog asm.I) := by decide +kernel
example : Loads (.block [] : VG.Prog asm.I) := by decide +kernel

-- An inline block has no RET, so it is no function, and a function is no block.
/-- error: rind::low::aarch64::mldsa_pointwise_acc_l4::mldsa_pointwise_acc_l4 is not a function on Arm's Sail model -/
#guard_msgs in
example := registered_sail_program% "rind::low::aarch64::mldsa_pointwise_acc_l4::mldsa_pointwise_acc_l4"
/-- error: rind::low::aarch64::bignum_point_select::bignum_aff_point_select_p521_neon is not an inline block on Arm's Sail model -/
#guard_msgs in
example := registered_sail_block% "rind::low::aarch64::bignum_point_select::bignum_aff_point_select_p521_neon"

end

end rind.aarch64
