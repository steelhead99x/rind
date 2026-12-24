module
public import Rind.Abi
public meta import Lean
public meta import Rind.BvAxioms
public meta import Rind.HypothesisWitness
public meta import Rind.SpecBoundary

/-!
# Calling rules that cannot prove `False`

A calling rule, an axiom `Linked c → Sound c`, transfers any postcondition
shown for every entry state and every result. A call with no entry state, or
an exit no result matches, meets that for every postcondition, `False` among
them (kixel-ai/rind#2552). So each rule needs a theorem that every call it
covers is `Possible`, and `#check_spec_boundary` refuses one without it.
-/

@[expose] public section

namespace rind.abi

/-- The entry states a run relation describes: every one for an instruction
model's own execution. A relation read through another machine holds of anything
at a state no such machine represents, so a rule over it would transfer anything
from there. Each `AssemblyBoundary` lists its target's relations. -/
class Represents (isa : VG.ISA) {Code : Type}
    (run : Code → isa.State → List VG.Leak → isa.State → Prop) where
  state : Code → isa.State → Prop

/-- The call has an entry state its run describes, and every exit within its
frame reads back as some Rust result. -/
def Possible {isa : VG.ISA} {α Code : Type} {run} [Represents isa run] (c : Invocation isa α Code run) : Prop :=
  (∃ s, c.entry s ∧ Represents.state run c.code s) ∧
    ∀ s u, c.entry s → c.frame s u → ∃ r, c.output s u r

end rind.abi

end

public meta section

open Lean Meta Elab

namespace rind.boundary

/-- A calling rule with no theorem yet that its calls are possible. -/
structure Exemption where
  rule : Name
  /-- How many calls the family may have, so none joins it unproven. -/
  calls : Nat
  reason : String

private def descriptor := "`generic-abi-descriptor` proves it once for every `CallDesc` call"
private def generated := "`unify-ffi-axioms` proves it for the calls `admin/vg-bridges` generates"

/-- Every rule still without that theorem. Only remove lines: name the theorem
after `using` in the rule's pin and delete its line here. `admin/lean-modules
--changed` refuses a line or a call the base does not have. -/
def exemptions : List Exemption := [
  ⟨`rind.x86_64.sysv_x86_64_call.affine, 2, descriptor⟩,
  ⟨`rind.x86_64.sysv_x86_64_call.argon2, 3, descriptor⟩,
  ⟨`rind.x86_64.sysv_x86_64_call.chacha20, 1, descriptor⟩,
  ⟨`rind.x86_64.sysv_x86_64_call.chacha20poly1305, 4, descriptor⟩,
  ⟨`rind.x86_64.sysv_x86_64_call.ghash, 1, descriptor⟩,
  ⟨`rind.x86_64.sysv_x86_64_call.rsamont, 13, descriptor⟩,
  ⟨`rind.x86_64.sysv_x86_64_call.vaescbc, 1, descriptor⟩,
  ⟨`rind.x86_64.sysv_x86_64_call.vpaes, 6, descriptor⟩,
  ⟨`rind.x86_64.sysv_x86_64_call.vgchacha20, 3, generated⟩,
  ⟨`rind.x86_64.sysv_x86_64_call.vgchacha20poly1305, 2, generated⟩,
  ⟨`rind.x86_64.sysv_x86_64_call.vghmac, 2, generated⟩,
  ⟨`rind.x86_64.sysv_x86_64_call.vgpoly1305, 2, generated⟩,
  ⟨`rind.aarch64.aapcs64_call.aesgcmshort, 1, descriptor⟩,
  ⟨`rind.aarch64.aapcs64_call.argon2, 1, descriptor⟩,
  ⟨`rind.aarch64.aapcs64_call.chacha20poly1305, 2, descriptor⟩,
  ⟨`rind.aarch64.aapcs64_call.compare, 1, descriptor⟩,
  ⟨`rind.aarch64.aapcs64_call.ghashneon, 2, descriptor⟩,
  ⟨`rind.aarch64.aapcs64_call.ghashpmull, 2, descriptor⟩,
  ⟨`rind.aarch64.aapcs64_call.rsamont, 1, descriptor⟩,
  ⟨`rind.aarch64.aapcs64_call.sha1, 2, descriptor⟩]

/-- Refuse a calling rule unless `witness` shows every call it covers possible,
or `exempt` lists it. What the witness must prove is the rule itself with
`Possible` in place of `Sound`. -/
def requirePossible (exempt : List Exemption) (root : Name) (witness : Option Name) : MetaM Unit := do
  let seen ← checkSpecBoundary root {}
  let info ← getConstInfo root
  let rule := statement info
  forallTelescope rule fun args result => do
    let_expr rind.abi.Sound isa α code run call := result
      | if witness.isSome then throwError "{root} is not a calling rule, so it takes no witness"
        -- An axiom about a call in another shape would escape this check.
        if seen.contains ``rind.abi.Invocation && (info.type.isProp || (← rind.witness.isAxiom root)) then
          throwError "{root} assumes something of a call other than `Linked c → Sound c`"
    let #[linked] ← args.filterM fun arg => do isProp (← inferType arg)
      | throwError "{root} takes more than one relation over its call"
    let linked ← inferType linked
    let some (.inductInfo family) := linked.getAppFn.constName?.bind (← getEnv).find?
      | throwError "{root} takes {linked}, which is not a closed relation"
    unless call.isFVar && linked.getAppArgs.back? == some call do
      throwError "{root} takes {linked}, which does not bind the call {call}"
    for e in exempt do
      if e.rule.getPrefix == root.getPrefix && !(← getEnv).contains e.rule then
        throwError "{e.rule} is gone, so remove its exemption"
    let exemption := exempt.find? (·.rule == root)
    let some witness := witness
      | let some e := exemption
          | throwError "{root} needs a theorem that every call it covers is `rind.abi.Possible`, named after `using`"
        if e.calls < family.ctors.length then
          throwError "{root} covers {family.ctors.length} calls and is exempt for {e.calls}: prove the new ones possible"
    if exemption.isSome then throwError "{root} has a witness, so remove its exemption"
    let some states ← synthInstance? (← mkAppM ``rind.abi.Represents #[isa, run])
      | throwError "no `rind.abi.Represents` instance for {run}: fix {root} to one run relation \
          and say which entry states it describes"
    let goal ← mkForallFVars args (mkAppN (mkConst ``rind.abi.Possible) #[isa, α, code, run, states, call])
    unless ← rind.witness.isTheorem witness do throwError "{witness} is not a theorem"
    let shown := (← getConstInfo witness).type
    unless ← isDefEq shown goal do
      throwError "{witness} shows{indentExpr shown}\nnot that every call is possible,{indentExpr goal}"
    let env := (← getEnv).setExporting false
    for ax in ← collectAxioms witness do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax || rind.isBvAxiom env ax do
        throwError "{witness} rests on the axiom {ax}"

/-- Check a standalone routine pinned outside a witness inventory. A calling
rule also names the theorem that its calls are possible. -/
syntax "#check_spec_boundary " ident (" using " ident)? : command
elab_rules : command | `(#check_spec_boundary $id $[using $witness]?) => Command.liftTermElabM do
  let root ← realizeGlobalConstNoOverloadWithInfo id
  let witness ← witness.mapM fun stx => realizeGlobalConstNoOverloadWithInfo stx
  requirePossible exemptions root witness

end rind.boundary
