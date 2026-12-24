module
public import Rind.BvWitness
public import Aeneas.Std.Core.Atomic
meta import Rind.BvWitness
public section

open Aeneas.Std Lean Elab Command

namespace rind.witness.test

theorem nonzero (x : BitVec 8) (_ : x ≠ 0) : x ≠ 0 := by assumption

theorem adds (x y : BitVec 8) : (x ^^^ y) + 2 * (x &&& y) = x + y := by bv_decide

theorem certified : hypotheses_of% nonzero :=
  have _ := adds 1 2
  ⟨1, by decide, trivial⟩

theorem plain : hypotheses_of% nonzero := ⟨1, by decide, trivial⟩

/-- error: rind.witness.test.plain adds no bv_decide axiom: use #check_witness -/
#guard_msgs in
#bv_witness nonzero using plain

-- Aeneas declares this type as an axiom. The kernel replay refuses it, so the module forgets this witness.
/-- error: witness adds axiom Aeneas.Std.core.sync.atomic.AtomicBool -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  elabCommand (← `(theorem $(mkIdent `trusting) : hypotheses_of% nonzero :=
    have _ : Type := core.sync.atomic.AtomicBool
    certified))
  elabCommand (← `(#bv_witness nonzero using $(mkIdent `trusting)))
  setEnv env

/-- error: witness has no additional dependency on Aeneas.Std.core.sync.atomic.AtomicBool -/
#guard_msgs in
#bv_witness nonzero using certified with [core.sync.atomic.AtomicBool]

/-- error: missing hypothesis witness for rind.witness.test.nonzero -/
#guard_msgs in
#bv_axioms nonzero

/-- info: rind.witness.test.certified witnesses rind.witness.test.nonzero; outside facts: []; additional axioms: [] and bv_decide's -/
#guard_msgs in
#bv_witness nonzero using certified

#bv_axioms nonzero

end rind.witness.test
