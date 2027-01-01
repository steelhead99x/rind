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
from there. `Rind.<target>.Boundary` lists its target's relations. -/
class Represents {σ ω Code : Type} (run : Code → σ → ω → σ → Prop) where
  state : Code → σ → Prop

/-- The call has an entry state its run describes, and every exit within its
frame reads back as some Rust result. -/
def Possible {σ ω α Code : Type} {run} [Represents run] (c : Invocation σ ω α Code run) : Prop :=
  (∃ s, c.entry s ∧ Represents.state run c.code s) ∧
    ∀ s u, c.entry s → c.frame s u → ∃ r, c.output s u r

/-- `build` makes a target's calls from a `CallDesc`, and `claim` says that one
is constant time, its argument `program` being the call's program.
`Rind.<target>.Boundary` lists its target's. -/
class CallModel {α : Sort u} (build : α) {β : outParam (Sort v)} (claim : outParam β) (program : outParam Nat) : Prop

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

/-- Every rule still without that theorem. Only remove lines: name the theorem
after `using` in the rule's pin and delete its line here. `admin/lean-modules
--changed` refuses a line or a call the base does not have. -/
def exemptions : List Exemption := []

/-- What Rust may run on Kraken's machine: a function, or an `asm!` block without memory or with it. -/
def krakenCalls : List Name := [`rind.x86_64.kraken.Call, `rind.x86_64.kraken.Block, `rind.x86_64.kraken.MemoryBlock]

/-- Refuse a call of the closed relation `family` that a `CallModel` builds and
no constant-time theorem covers.
One of `theorems` must make the model's claim about the call's own program, as
the registry writes it: unfolding two programs to compare them takes seconds. -/
def checkTimed (family : InductiveVal) (theorems : List Name) : MetaM Unit := withoutExporting do
  let claims ← theorems.mapM fun thm => return (thm, (← getConstInfo thm).type)
  let mut used : List Name := []
  for ctor in family.ctors do
    used := used ++ (← forallTelescope (← getConstInfo ctor).type fun _ linked => do
      let some call := linked.getAppArgs.back? | throwError "{ctor} names no call"
      let mut body := call
      repeat
        let build := body.getAppFn
        if krakenCalls.any (build.isConstOf <| ·.str "mk") ||
            build.constName?.any (·.getPrefix.componentsRev.head? == some `CallDesc) then
          let type ← inferType build
          let level ← mkFreshLevelMVar
          let claimType ← mkFreshExprMVar (mkSort level)
          let claim ← mkFreshExprMVar claimType
          let program ← mkFreshExprMVar (mkConst ``Nat)
          let model := mkAppN (mkConst ``rind.abi.CallModel [← getLevel type, level])
            #[type, build, claimType, claim, program]
          unless (← synthInstance? model).isSome do
            throwError "no `rind.abi.CallModel` for {build}: import its target's `Boundary`"
          let some claim := (← instantiateMVars claim).getAppFn.constName? | throwError "{build} has no claim"
          let some program ← getNatValue? (← instantiateMVars program) | throwError "{build} has no program"
          let timed ← claims.filterM fun (_, type) => do
            unless type.isAppOf claim do return false
            body.getAppArgs.anyM fun arg => withReducible <| isDefEq type.getAppArgs[program]! arg
          if timed.isEmpty then throwError "{call.getAppFn} has no constant-time theorem"
          return timed.map (·.1)
        let some next ← delta? body | break
        body := next.headBeta
      return [])
  for thm in theorems do
    unless used.contains thm do throwError "{.ofConstName thm} times no call of {.ofConstName family.name}"

/-- Run once in each architecture's `Boundary.Inventory`, which imports every exempt rule.
A single family's boundary imports only the rules it checks. -/
def checkExemptions (exempt : List Exemption) (rulePrefix : Name) : MetaM Unit := do
  for e in exempt do
    if e.rule.getPrefix == rulePrefix && !(← getEnv).contains e.rule then
      throwError "{e.rule} is gone, so remove its exemption"

/-- Refuse a calling rule unless `witness` shows every call it covers possible,
or `exempt` lists it. What the witness must prove is the rule itself with
`Possible` in place of `Sound`. Neither the rule nor a `timed` theorem may
state anything over VG's specifications. -/
def requirePossible (exempt : List Exemption) (root : Name) (witness : Option Name)
    (timed : List Name := []) : MetaM Unit := do
  let seen ← checkSpecBoundary root {}
  let _ ← timed.foldlM (fun seen thm => checkSpecBoundary thm seen) seen
  let info ← getConstInfo root
  let rule := statement info
  forallTelescope rule fun args result => do
    -- Each of Kraken's rules, and what a witness shows in its place.
    let kraken := [(`rind.x86_64.kraken.Sound, 3, `rind.x86_64.kraken.Possible),
      (`rind.x86_64.kraken.Block.Sound, 1, `rind.x86_64.kraken.Block.Possible),
      (`rind.x86_64.kraken.MemoryBlock.Sound, 3, `rind.x86_64.kraken.MemoryBlock.Possible)].findSome? fun (sound, arity, possible) =>
        if result.isAppOfArity sound arity then some possible else none
    unless kraken.isSome || result.isAppOfArity ``rind.abi.Sound 6 do
      if witness.isSome || !timed.isEmpty then throwError "{root} is not a calling rule, so it takes no witness"
      if (``rind.abi.Invocation :: krakenCalls).any seen.contains &&
          (info.type.isProp || (← rind.witness.isAxiom root)) then
        throwError "{root} assumes something of a call other than `Linked c → Sound c`"
      return
    let call := result.appArg!
    let #[linked] ← args.filterM fun arg => do isProp (← inferType arg)
      | throwError "{root} takes more than one relation over its call"
    let linked ← inferType linked
    let some (.inductInfo family) := linked.getAppFn.constName?.bind (← getEnv).find?
      | throwError "{root} takes {linked}, which is not a closed relation"
    unless call.isFVar && linked.getAppArgs.back? == some call do
      throwError "{root} takes {linked}, which does not bind the call {call}"
    checkTimed family timed
    let exemption := exempt.find? (·.rule == root)
    let some witness := witness
      | let some e := exemption
          | throwError "{root} needs a theorem that every call it covers is `rind.abi.Possible`, named after `using`"
        if e.calls < family.ctors.length then
          throwError "{root} covers {family.ctors.length} calls and is exempt for {e.calls}: prove the new ones possible"
    if exemption.isSome then throwError "{root} has a witness, so remove its exemption"
    let possible ← if let some possible := kraken then pure (mkAppN (mkConst possible) result.getAppArgs) else do
      let_expr rind.abi.Sound σ ω α code run call := result | unreachable!
      let some states ← synthInstance? (← mkAppM ``rind.abi.Represents #[run])
        | throwError "no `rind.abi.Represents` instance for {run}: fix {root} to one run relation \
            and say which entry states it describes"
      pure (mkAppN (mkConst ``rind.abi.Possible) #[σ, ω, α, code, run, states, call])
    let goal ← mkForallFVars args possible
    unless ← rind.witness.isTheorem witness do throwError "{witness} is not a theorem"
    let shown := (← getConstInfo witness).type
    unless ← isDefEq shown goal do
      throwError "{witness} shows{indentExpr shown}\nnot that every call is possible,{indentExpr goal}"
    let env := (← getEnv).setExporting false
    for ax in ← collectAxioms witness do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax || rind.isBvAxiom env ax do
        throwError "{witness} rests on the axiom {ax}"

/-- Check a standalone routine pinned outside a witness inventory. A calling
rule also names the theorem that its calls are possible, and a constant-time
theorem for every call built from a `CallDesc`. -/
syntax "#check_spec_boundary " ident (" using " ident)? (&" timed" " [" ident,+ "]")? : command
elab_rules : command | `(#check_spec_boundary $id $[using $witness]? $[timed [$timings,*]]?) => Command.liftTermElabM do
  let root ← realizeGlobalConstNoOverloadWithInfo id
  let witness ← witness.mapM fun stx => realizeGlobalConstNoOverloadWithInfo stx
  let timed ← ((timings.map (·.getElems)).getD #[]).mapM fun stx => realizeGlobalConstNoOverloadWithInfo stx
  requirePossible exemptions root witness timed.toList

end rind.boundary
