module
public import Lean
public meta import Lean

open Lean Elab Command Meta
public meta section

namespace rind

/-- What a pin asserts: a definition's proposition, which lets a test state a
rule without assuming it, or else the constant's own statement. -/
def statement (info : ConstantInfo) : Expr :=
  if info.type.isProp then info.value?.getD info.type else info.type

/-- Follow a contract's type, including definitions and structure fields.
Theorem bodies may use VG to prove equivalence. Check module provenance
because namespaces need not match file names. -/
def checkSpecBoundary (root : Name) (visited : NameSet) : CoreM NameSet := do
  let env := (← getEnv).setExporting false
  let some info := env.find? root | throwError "missing contract {root}"
  let mut seen := visited
  let mut pending := (statement info).getUsedConstantsAsSet.toList
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some decl := env.find? name | throwError "unknown dependency {name} of {root}"
    -- The round constants are data used to build machine-code bytes. Keep
    -- checking every other dependency of the generated program.
    if name == `VG.Spec.Sha512.Ks then continue
    if let some idx := env.getModuleIdxFor? name then
      if (`VerifiedGarbage.Spec).isPrefixOf env.header.moduleNames[idx.toNat]! then
        throwError "{root} depends on VG specification {name}"
    if let .inductInfo i := decl then pending := i.ctors ++ pending
    let deps := if decl.isTheorem then decl.type.getUsedConstantsAsSet else decl.getUsedConstantsAsSet
    pending := deps.toList ++ pending
  return seen

/-- `#assembly_axiom` refuses a call without a constant-time theorem. Hold the
calls that `linked` builds from a `CallDesc` to that too. Each entry of
`models` names what builds a call, one of whose arguments is its program, the
constant-time claim about the model it runs on, and which of the claim's
arguments is the program. One of `theorems`
must make that claim about the call's own program, as the registry writes it:
unfolding two programs to compare them takes seconds. -/
def checkTimed (linked : Name) (models : List (Name × Name × Nat)) (theorems : List Name) : MetaM Unit :=
  withoutExporting do
  let env ← getEnv
  let some idx := env.getModuleIdx? linked | throwError "missing module {linked}"
  let claims ← theorems.mapM fun thm => return (← getConstInfo thm).type
  for call in env.header.moduleData[idx]!.constNames do
    let some value := (← getConstInfo call).value? | continue
    lambdaTelescope value fun _ body => do
      let some (_, claimed, program) := models.find? (body.isAppOf ·.1) | return
      let timed ← (claims.filter (·.isAppOf claimed)).anyM fun claim => body.getAppArgs.anyM fun arg =>
        withReducible <| isDefEq claim.getAppArgs[program]! arg
      unless timed do throwError "{call} has no constant-time theorem"

end rind
