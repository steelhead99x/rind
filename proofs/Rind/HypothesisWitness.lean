module
public import Rind.SpecBoundary
public import Lean
public import Aeneas.Std.Primitives
public meta import Lean
public meta import Aeneas.Std.Primitives

open Lean Meta Elab

namespace rind.witness

/-- Shared witness for a theorem with no arguments. -/
public theorem noArguments : True := trivial

public meta section

structure Checked where
  witnesses : NameSet := {}
  -- Contracts in one module share specifications and Rust translations.
  inspected : NameSet := {}
  deriving Inhabited

initialize checked : EnvExtension Checked ← registerEnvExtension (pure {})

register_option rind.requireWitness : Bool := {
  defValue := false
  descr := "require a checked hypothesis witness before each theorem's axiom pin in this module"
}

/-- Whether `c` is an axiom. Across modules an imported theorem or opaque
constant reads as an axiom too, so this asks whether `c` depends on itself,
as only an axiom does. -/
def isAxiom (c : Name) : CoreM Bool := return (← collectAxioms c).contains c

/-- Whether `c` is a theorem, also when imported from a module, where it reads
as an axiom: a proposition that is not an axiom. -/
def isTheorem (c : Name) : MetaM Bool := do
  let info ← getConstInfo c
  if info.isTheorem then return true
  return info.isAxiom && !(← isAxiom c) && (← isProp info.type)

@[command_elab Lean.Parser.Command.printAxioms]
def checkAxiomPin : Command.CommandElab := fun stx => do
  let `(#print axioms $id) := stx | throwUnsupportedSyntax
  let decl ← Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let state := checked.getState (← getEnv)
  -- Direct axiom pins record the assumptions themselves. Some inventories
  -- also pin theorems for which they do not yet require witnesses.
  unless state.witnesses.contains decl || (← Command.liftCoreM (isAxiom decl)) do
    if rind.requireWitness.get (← getOptions) then
      throwErrorAt id "missing hypothesis witness for {decl}"
    let inspected ← Command.liftCoreM <| checkSpecBoundary decl state.inspected
    modifyEnv fun env => checked.setState env { state with inspected }
  Command.elabPrintAxioms stx

/-- Chase aliases of contracts such as `VG.ConstantTime`. Stop at the
postcondition itself. The quantifiers implementing weakest preconditions,
absence of failure and negation are not inputs to the program. -/
partial def contractBinders (type : Expr) : MetaM Expr := do
  if type.isForall || type.isLet then return type
  if let some n := type.getAppFn.constName? then
    if [`Aeneas.Std.WP.spec, `Aeneas.Std.WP.dspec, `rind.PanicFree, ``Not, ``Ne].contains n then
      return type
  if let some body ← unfoldDefinition? type then
    return ← contractBinders body.headBeta
  return type

/-- Existentially bind every premise, including binders following a local
`let` in the theorem's statement or defined by a named contract. -/
partial def existentialTelescope (type : Expr) : MetaM Expr := do
  forallTelescope type fun args result => do
    let tail ← match ← contractBinders result with
    | .letE _ _ value body _ => existentialTelescope (body.instantiate1 value)
    | e@(.forallE ..) => existentialTelescope e
    | _ => pure (mkConst ``True)
    args.foldrM (init := tail) fun arg body => do
      mkAppM ``Exists #[← mkLambdaFVars #[arg] body]

def hypotheses (id : Syntax) : TermElabM Expr := do
  let decl ← realizeGlobalConstNoOverloadWithInfo id
  let thm ← getConstInfo decl
  unless ← isTheorem decl do throwErrorAt id "expected a theorem"
  existentialTelescope thm.type

/-- The proposition that all of this theorem's arguments have a joint instance. -/
elab "hypotheses_of% " id:ident : term => hypotheses id

/-- Only constructor patterns and the result's existentially bound fields may
select a return value. In particular a hidden empty type cannot be quantified
just to make the outside fact false. -/
partial def resultFields (e : Expr) : MetaM (Array Expr) := do
  let e ← whnf e
  if e.isFVar then return #[e]
  let some ctor := e.getAppFn.constName? | throwError "expected a return constructor at {e}"
  let .ctorInfo info ← getConstInfo ctor | throwError "expected a return constructor at {e}"
  let args := e.getAppArgs
  unless args.size == info.numParams + info.numFields do throwError "unsaturated constructor {e}"
  return (← (args.extract info.numParams args.size).mapM resultFields).flatten

/-- Whole opaque dispatch functions used in universal block contracts. Pin
each to one concrete implementation, so an arbitrary predicate on the
dispatch (or an equation to a different function) cannot serve as a fact. -/
private def dispatchModels : List (Name × Name) := [
  (`rind.x86_64.low.x86_64.sha1.sha1_compress_blocks_shaext, `rind.x86_64.witness.sha1Model),
  (`rind.x86_64.low.x86_64.sha1.sha1_compress_blocks_avx2, `rind.x86_64.witness.sha1Model),
  (`rind.x86_64.low.x86_64.sha1.sha1_compress_blocks_avx, `rind.x86_64.witness.sha1Model),
  (`rind.x86_64.low.x86_64.sha1.sha1_compress_blocks_ssse3, `rind.x86_64.witness.sha1Model),
  (`rind.x86_64.low.x86_64.sha1.sha1_compress_padded_shaext, `rind.x86_64.witness.sha1PaddedModel)]

/-- Unfold wrappers so the pin records the actual calls, successful return
patterns, and connectives. Each existential belongs to a single return. -/
partial def outsideFact (p : Expr) (vars indices : Array Expr := #[]) : MetaM Expr := do
  let e ← whnf p
  let fn := e.getAppFn
  let args := e.getAppArgs
  if e.isForall && vars.isEmpty && e.bindingDomain!.isConstOf ``Nat then
    withLocalDeclD e.bindingName! e.bindingDomain! fun i => do
      let body ← outsideFact (e.bindingBody!.instantiate1 i) #[] (indices.push i)
      mkForallFVars #[i] body
  else if e.isAppOfArity ``Exists 2 then
    let pred := args[1]!
    let name := if pred.isLambda then pred.bindingName! else `result
    withLocalDeclD name args[0]! fun x => do
      let body ← outsideFact (pred.beta #[x]) (vars.push x) indices
      mkAppM ``Exists #[← mkLambdaFVars #[x] body]
  else if vars.isEmpty && indices.isEmpty && (fn.isConstOf ``And || fn.isConstOf ``Or) then
    return mkApp2 fn (← outsideFact args[0]!) (← outsideFact args[1]!)
  else
    let_expr Eq _ lhs rhs := e | throwError "expected an outside return fact at {e}"
    let some call := lhs.getAppFn.constName? | throwError "expected an opaque external check at {lhs}"
    -- A draw may depend on its index, never on an existential return field.
    let inputs := lhs.getAppArgs
    unless inputs.all (fun arg => !arg.hasFVar || indices.contains arg) && indices.all inputs.contains do
      throwError "expected closed inputs or a quantified draw index at {lhs}"
    let some mod ← findModuleOf? call | throwError "unknown module for {call}"
    -- Each pin file imports its `FunsExternal` modules with `import all`, so
    -- an opaque constant there keeps its kind rather than reading as an axiom.
    let .opaqueInfo _ ← getConstInfo call | throwError "{call} is not opaque"
    if vars.isEmpty && indices.isEmpty then
      if let some model := dispatchModels.lookup call then
        if lhs.isConst && rhs.getAppFn.isConstOf model then return e
      -- Allocation success and refusal are both observable outside choices.
      if mod == `Rind.Argon2.FunsExternal &&
          [`rind.argon2.reserveSucceeds, `rind.argon2.low.argon2Allocates].contains call &&
          (rhs.isConstOf ``true || rhs.isConstOf ``false) then return e
    unless mod == `Rind.FunsExternal || (mod.getPrefix.getPrefix == `Rind && mod.getString! == "FunsExternal") ||
        mod == `Rind.Aarch64.Aes.FunsExternal || mod == `Rind.X86_64.Aes.FunsExternal ||
        mod == `Rind.Aarch64.ChaCha20.FunsExternal || mod == `Rind.X86_64.ChaCha20.FunsExternal ||
        (mod == `Rind.X86_64.Rsa.AssemblyExternal &&
          [`rind.x86_64.low.x86_64.cpu.HaveAvx512ForRsa.check,
           `rind.x86_64.low.x86_64.cpu.HaveBmi1Bmi2Adx.check].contains call) do
      throwError "{call} is outside the architecture's FunsExternal module"
    let_expr Aeneas.Std.Result.ok _ result := rhs | throwError "expected a successful return at {rhs}"
    let fields ← resultFields result
    unless fields.size == vars.size && vars.all fields.contains do
      throwError "expected a return pattern binding exactly its existential fields at {e}"
    return e

declare_syntax_cat witness_axioms
syntax " with " "[" ident,* "]" : witness_axioms

/-- Check a named proof against the pinned theorem's actual binders. Any axiom
beyond the theorem's pins and Lean's logic must be listed explicitly. -/
elab "#check_witness " id:ident " using " proofId:ident extras:(witness_axioms)? :
    command => Command.liftTermElabM do
  let goal ← hypotheses id
  let thm ← realizeGlobalConstNoOverloadWithInfo id
  let proof ← realizeGlobalConstNoOverloadWithInfo proofId
  let decl ← getConstInfo proof
  unless ← isTheorem proof do throwErrorAt proofId "expected a witness theorem"
  let facts ← forallTelescope decl.type fun args result => do
    unless ← isDefEq result goal do throwErrorAt proofId "witness does not establish the hypotheses of {thm}"
    args.mapM fun arg => do
      let ty ← inferType arg
      unless ← isProp ty do throwErrorAt proofId "witness takes a data argument of type {ty}"
      outsideFact ty
  let allowed := (← collectAxioms thm) ++ #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := (← collectAxioms proof).filter (!allowed.contains ·)
  let pinned ← match extras with
    | some stx =>
      let `(witness_axioms| with [$ids:ident,*]) := stx | throwUnsupportedSyntax
      ids.getElems.mapM fun id => do
        let name ← realizeGlobalConstNoOverloadWithInfo id
        pure name
    | none => pure #[]
  for ax in extra do
    unless pinned.contains ax do throwErrorAt proofId "witness adds axiom {ax}"
  for ax in pinned do
    unless extra.contains ax do throwErrorAt proofId "witness has no additional dependency on {ax}"
  unless pinned.size == extra.size do throwErrorAt proofId "duplicate witness axiom pin"
  let state := checked.getState (← getEnv)
  let inspected ← checkSpecBoundary thm state.inspected
  modifyEnv fun env => checked.setState env { witnesses := state.witnesses.insert thm, inspected }
  let dependencies := if extra.isEmpty then m!"" else m!"; additional axioms: {extra.toList}"
  logInfo m!"{proof} witnesses {thm}; outside facts: {facts.toList}{dependencies}"

end

end rind.witness
