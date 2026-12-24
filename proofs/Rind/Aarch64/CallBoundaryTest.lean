module
public import Rind.Aarch64.Abi
public import Rind.Aarch64.CallBoundary
public import Rind.Aarch64.AesGcm8x192Witness
@[expose] public section

/-! `#check_spec_boundary` refuses a witness that names no loaded machine, or that rests on its own rule. -/

open ArmPilot.Routine rind.aarch64.gcm8x192

namespace rind.aarch64.boundary.test

/-- Without one the run reaches every exit, so a rule may pick any result. -/
theorem vacuous {c s} (unloaded : ¬ rind.abi.Represents.state (isa := Rind.AArch64.isa) SailRun c s) (t u) :
    SailRun c s t u := fun loaded related syms => (unloaded ⟨_, _, loaded, related, syms⟩).elim

theorem stateOnly {α} {c : SailCall α} (h : AesGcmLinked c) :
    (∃ s, c.entry s) ∧ ∀ s u, c.entry s → c.frame s u → ∃ r, c.output s u r :=
  ⟨(linked_entry h).imp fun _ s => s.1, fun s u _ _ => linked_output h s u⟩

/--
error: rind.aarch64.boundary.test.stateOnly shows
  ∀ {α : Type} {c : SailCall α},
    AesGcmLinked c → (∃ s, c.entry s) ∧ ∀ (s u : Rind.AArch64.isa.State), c.entry s → c.frame s u → ∃ r, c.output s u r
not that every call is possible,
  ∀ {α : Type} {c : SailCall α}, AesGcmLinked c → abi.Possible c
-/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcm using stateOnly

/-- A theorem that rests on the rule it is named for shows nothing. -/
theorem circular {α} {c : SailCall α} (h : AesGcmLinked c) : rind.abi.Possible c :=
  have _ := rind.aarch64.aapcs64_call.aesgcm h
  ⟨linked_entry h, fun s u _ _ => linked_output h s u⟩

/-- error: rind.aarch64.boundary.test.circular rests on the axiom rind.aarch64.aapcs64_call.aesgcm -/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcm using circular

end rind.aarch64.boundary.test
