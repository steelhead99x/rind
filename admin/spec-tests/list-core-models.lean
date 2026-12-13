import Lean

/-!
Prints what the modules an `@<file>` argument names, one per line, declare,
read from the `.olean` files `lake build` wrote, for
`admin/spec-tests/check-core-models`, which runs it with `lake env lean --run`
from `proofs/`. Each output line is tab-separated:

- `module <module>`, for each module read, even one that declares nothing
  listed here;
- `<kind> <module> <name> <user name>`, for each definition, `opaque`, axiom,
  and inductive type but those Lean derives from another declaration, as
  `generated` describes. The user name is `name` without the prefix Lean
  gives a private declaration.

Theorems, constructors, recursors, and `Quot`'s primitives model no Rust, so
it leaves them out. Each module is read on its own, since rind's per-target
translations share global names and no environment can hold them all.

With `--models` first, it also leaves out the projections and the recursors
and other auxiliaries Lean derives from a type, which it tells apart in an
environment, so the modules must then share one.
-/

open Lean

/-- The declarations of `module`, as `admin/kernel-replay.lean` reads them. -/
unsafe def readConstants (module : Name) : IO (Array (Name × ConstantInfo)) := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"list-core-models: {module} has no .olean at {mFile}"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  let some (first, _) := parts[0]? | throw <| IO.userError s!"list-core-models: cannot read {module}"
  -- The exported part shows a private declaration to nobody and an unexposed
  -- definition as an axiom; the private part holds every declaration as it is.
  if first.isModule && parts.size != 3 then
    throw <| IO.userError s!"list-core-models: {module} has no .olean.private beside {mFile}"
  let some (last, _) := (if first.isModule then parts.back? else parts[0]?) | unreachable!
  return last.constNames.zip last.constants

/-- Whether Lean derives `n` from another declaration, such as a matcher,
`f.match_1`, or its splitter. `Name.isInternalDetail` alone would also hide the
models of Rust items named with a leading underscore, such as
`core.core_arch.x86.__m128i`, so one component of `n` must be internal and
the name before it declared. A numeric component is Lean's own. -/
def generated (declared : NameSet) : Name → Bool
  | .str p s => ((Name.mkSimple s).isInternalDetail && declared.contains p) || generated declared p
  | .num _ _ => true
  | .anonymous => false

/-- Whether Lean derives `n` from a type in `env`. -/
def derived (env : Environment) (n : Name) : Bool :=
  isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n ||
    match env.find? n.getPrefix with
    | some (.inductInfo t) => n == mkCtorIdxName t.name || n == t.name ++ `noConfusionType
    | _ => false

def kind? : ConstantInfo → Option String
  | .defnInfo _ => some "defn"
  | .opaqueInfo _ => some "opaque"
  | .axiomInfo _ => some "axiom"
  | .inductInfo _ => some "induct"
  | .thmInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => none

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let (models, file) ← match args with
    | ["--models", file] => pure (true, file)
    | [file] => pure (false, file)
    | _ => throw <| IO.userError "usage: list-core-models [--models] @<file of modules>"
  let modules := (← IO.FS.lines (file.dropPrefix "@").toString).map String.toName
  if modules.isEmpty || modules.any (·.isAnonymous) then
    throw <| IO.userError s!"list-core-models: {file} must name one module a line"
  let env? ← if models then
      some <$> importModules (modules.map ({ module := ·, importAll := true })) {}
    else pure none
  let read ← modules.mapM fun m => return (m, ← readConstants m)
  let declared : NameSet := read.foldl (init := {}) fun s (_, constants) =>
    constants.foldl (fun s (n, _) => s.insert (privateToUserName n)) s
  let out ← IO.getStdout
  for (module, constants) in read do
    out.putStrLn s!"module\t{module}"
    for (name, info) in constants do
      let user := privateToUserName name
      if let some kind := kind? info then
        unless generated declared user || env?.any (derived · name) do
          out.putStrLn s!"{kind}\t{module}\t{name}\t{user}"
  return 0
