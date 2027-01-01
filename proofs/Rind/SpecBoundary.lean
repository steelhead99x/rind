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
    if let some idx := env.getModuleIdxFor? name then
      if (`VerifiedGarbage.Spec).isPrefixOf env.header.moduleNames[idx.toNat]! then
        throwError "{root} depends on VG specification {name}"
    if let .inductInfo i := decl then pending := i.ctors ++ pending
    let deps := if decl.isTheorem then decl.type.getUsedConstantsAsSet else decl.getUsedConstantsAsSet
    pending := deps.toList ++ pending
  return seen

end rind
