import Lean

/-!
Writes the axioms that the pins in the modules named on the command line
admit, for `admin/external-kernels`, as a JSON list of the module that
declares each and its name's components. A pin is a command the module's build
checked, which fails it when a theorem rests on any other axiom:

- `#print axioms` under a `#guard_msgs` without options, whose docstring is the
  whole message, so it gives the theorem's full name;
- armv7's `#bv_axioms`, which records the axioms it found, since its
  identifier could name another theorem once the build is done.

Lean's own parser finds the first, so text in a comment is no pin, and the
axioms are the ones the built theorem rests on, not the names the pin prints,
which are relative to its scope and so can stand for several axioms. Run it
with `lake env lean --run` after the build, on modules one environment can
hold.
-/

open Lean

/-- The theorem whose axioms a guarded `#print axioms` lists, or `none` for
another command and for a theorem that rests on no axiom. -/
def guardedTheorem? (stx : Syntax) : Option Name :=
  match stx with
  | `(command| $doc:docComment #guard_msgs in $cmd:command) =>
    if !cmd.raw.isOfKind ``Parser.Command.printAxioms then none
    else match doc.getDocString.splitOn "' depends on axioms: [" with
      | [theoremText, _] => match theoremText.splitOn "info: '" with
        | [_, n] => some n.toName
        | _ => none
      | _ => none
  | _ => none

/-- The theorems the guarded `#print axioms` of the source `path` name. -/
def guardedTheorems (env : Environment) (path : System.FilePath) : IO (Array Name) := do
  let input := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let (_, parser, _) ← Parser.parseHeader input
  let mut parser := parser
  let mut theorems := #[]
  repeat
    let (stx, next, _) := Parser.parseCommand input { env, options := {} } parser {}
    if Parser.isTerminalCommand stx then break
    parser := next
    if let some thm := guardedTheorem? stx then
      unless env.contains thm do throw <| IO.userError s!"axiom-pins: {path} pins {thm}, which its build lacks"
      theorems := theorems.push thm
  return theorems

/-- The axioms the `#bv_axioms` of the module `m` recorded. -/
unsafe def recordedAxioms (env : Environment) (m : Name) : Array Name :=
  let entries := (env.getModuleIdx? m).bind fun i =>
    env.header.moduleData[i]!.entries.findSome? fun (ext, entries) =>
      if ext == `Rind.Armv7.bvAxiomsExt then some entries else none
  -- The extension's entries are names.
  unsafeCast (entries.getD #[])

unsafe def main (args : List String) : IO UInt32 := do
  let out :: modules := args | throw <| IO.userError "usage: axiom-pins <out.json> <module>..."
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let sources ← getSrcSearchPath
  let mut pinning := #[]
  for m in modules.map String.toName do
    let some path ← sources.findModuleWithExt "lean" m
      | throw <| IO.userError s!"axiom-pins: {m} has no source in LEAN_SRC_PATH"
    let text ← IO.FS.readFile path
    if text.contains "#print axioms" || text.contains "#bv_axioms" then pinning := pinning.push (m, path)
  let mut axioms : NameSet := {}
  let mut pins := #[]
  if !pinning.isEmpty then
    let env ← importModules (pinning.map fun (m, _) => { module := m, importAll := true }) {} (loadExts := true)
    for (m, path) in pinning do
      for a in recordedAxioms env m do axioms := axioms.insert a
      for thm in ← guardedTheorems env path do
        let (used, _) ← (collectAxioms thm : CoreM _).toIO { fileName := "", fileMap := default } { env }
        for a in used do axioms := axioms.insert a
    for a in axioms.toArray do
      let some i := env.getModuleIdxFor? a | throw <| IO.userError s!"axiom-pins: no module declares {a}"
      pins := pins.push <| Json.arr #[toString env.header.moduleNames[i]!, Json.arr (nameJson a)]
  IO.FS.writeFile out (Json.arr pins).compress
  return 0
where
  /-- The components of `n`, as `admin/kernel-replay.lean` writes them. -/
  nameJson : Name → Array Json
    | .anonymous => #[]
    | .str p s => (nameJson p).push s
    | .num p i => (nameJson p).push i
