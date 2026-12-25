module
public import VerifiedGarbage.Spec.Gcm
import all Rind.FunsExternal
public import Rind.BvAxioms
public import Rind.Core
public import Rind.CallBoundary
public import Rind.Yields
@[expose] public section

open Aeneas Aeneas.Std Result

namespace rind.witness.test

theorem incompatible {n : Nat} (_ : n = 0) (_ : n = 1) : False := by omega

def Contract (n : Nat) : Prop := ∀ m, m = n → m ≠ n → False
def Alias := Contract

theorem named (n : Nat) : Alias n := fun _ h hn => hn h

example : ¬ (hypotheses_of% named) := by
  rintro ⟨_, _, h, hn, _⟩
  exact hn h

example : ¬ (hypotheses_of% incompatible) := by
  rintro ⟨n, h₀, h₁, _⟩
  omega

-- What a search returns is its postcondition, not an input, but every premise
-- before it still is one.
theorem yields (n : Nat) (h : n = 0) (h' : n = 1) : Yields (ok n) fun _ => False := by omega

example : ¬ (hypotheses_of% yields) := by
  rintro ⟨n, h, h', _⟩
  omega

theorem yieldsAny (n : Nat) : Yields (ok n) fun m => m = n := .ok rfl

example : hypotheses_of% yieldsAny := ⟨0, trivial⟩

theorem letBound (n : Nat) :
    let next := n + 1
    next = 0 → False := by
  dsimp only
  omega

example : ¬ (hypotheses_of% letBound) := by
  rintro ⟨n, h, _⟩
  omega

theorem fromFalse (h : False) : hypotheses_of% incompatible := h.elim

/-- error: expected an outside return fact at False -/
#guard_msgs in
#check_witness incompatible using fromFalse

-- The former model admitted this return even for a 32-byte borrow.
example (r : core.result.Result Unit getrandom.error.Error) :
    getrandom.fill (Array.repeat 32#usize 0#u8).to_slice ≠ ok (r, (Array.repeat 0#usize 0#u8).to_slice) := by
  intro h
  have impossible : (0 : Nat) = 32 := getrandom.fill_length h
  contradiction

theorem existentialInput (_ : ∃ s : Slice U8, ∃ p, getrandom.fillBorrowed s = ok p) :
    hypotheses_of% noArguments := trivial

/-- error: expected closed inputs at getrandom.fillBorrowed s -/
#guard_msgs in
#check_witness noArguments using existentialInput

/-- error: witness has no additional dependency on propext -/
#guard_msgs in
#check_witness noArguments using noArguments with [propext]

set_option rind.requireWitness true in
/-- error: missing hypothesis witness for rind.witness.test.incompatible -/
#guard_msgs in
#print axioms incompatible

/-- error: missing hypothesis witness for rind.witness.noArguments -/
#guard_msgs in
#bv_axioms noArguments

/-- error: rind.witness.noArguments no longer depends on axioms: [propext] -/
#guard_msgs in
#bv_axioms noArguments propext

end rind.witness.test

-- An imported theorem reads as an axiom across modules; it still needs a witness.
set_option rind.requireWitness true in
/-- error: missing hypothesis witness for rind.witness.noArguments -/
#guard_msgs in
#print axioms rind.witness.noArguments

-- The reference occurs only in a structure field, not in the type of Post.
namespace rind.witness.test
structure Post : Prop where
  output : VG.Spec.Gcm.Block = VG.Spec.Gcm.Block

theorem indirect : Post := ⟨rfl⟩

/-- error: rind.witness.test.indirect depends on VG specification VG.Spec.Gcm.Block -/
#guard_msgs in
#check_witness indirect using rind.witness.noArguments

/-- error: rind.witness.test.indirect depends on VG specification VG.Spec.Gcm.Block -/
#guard_msgs in
#check_spec_boundary indirect

/-- error: rind.witness.test.indirect depends on VG specification VG.Spec.Gcm.Block -/
#guard_msgs in
#print axioms indirect
end rind.witness.test
