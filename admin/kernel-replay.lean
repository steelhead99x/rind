import Lean

/-!
Replays every declaration of the modules named on the command line through a
fresh copy of Lean's kernel, with `Kernel.Environment.replay`, the function
the toolchain's `leanchecker` calls, and fails when the kernel rejects one. So
a declaration some elaborator or tactic added without the kernel's check,
which `#print axioms` reads from the same environment and would not notice,
fails the run. `admin/prove lean` runs it, with `lake env lean --run`, on
every module the proofs build from this repository.

Each module is replayed once, against the declarations it imports, as
`leanchecker` replays it. `leanchecker` imports each module's imports on its
own, though, and for hundreds of modules over Mathlib that took most of its
time and memory, and a second import of a module in one process copies it
into memory rather than mapping it. So this imports the modules from outside
the arguments once per group of modules that can share an environment, the
import closure of some modules nothing else imports, whose declarations
share no name (rind's per-target translations share global names). Each
group's modules replay in chunks, in parallel, as many as `LEAN_NUM_THREADS`
or the CPU count allows; a chunk adds the declarations it imports from other
chunks without checking them, since their own chunks check them.

Given `--roots=<dir>` first, it also writes `<dir>/<n>.json` for the `n`th
group, for `admin/external-kernels`: the group's leaves, which import every
module it replays, those modules, the declarations of theirs an external
kernel must check, the fewest of them as roots whose export holds the rest,
and each axiom the group's environment holds with the module that declares it.
-/

open Lean

/-- What the replay reads of one module: its imports, and the declarations of
its most private part, which holds every declaration of the others. -/
structure Replayed where
  imports : Array Import
  constants : Array (Name × ConstantInfo)
  deriving Inhabited

unsafe def readModule (module : Name) : IO Replayed := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"kernel-replay: {module} has no .olean at {mFile}"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  -- The regions stay mapped until exit, since the declarations live in them.
  let parts ← readModuleDataParts fnames
  let some (first, _) := parts[0]? | throw <| IO.userError s!"kernel-replay: cannot read {module}"
  -- A module-system file's exported part leaves out its private declarations
  -- and unexposed bodies, which only its private part holds.
  if first.isModule && parts.size != 3 then
    throw <| IO.userError s!"kernel-replay: {module} has no .olean.private beside {mFile}"
  -- A file that left the module system can keep stale parts beside its `.olean`.
  let some (last, _) := (if first.isModule then parts.back? else parts[0]?) | unreachable!
  return { imports := first.imports, constants := last.constNames.zip last.constants }

/-- The modules of `mods` that `roots` reach through imports, roots included,
each after its imports. -/
partial def postorder (mods : Std.HashMap Name Replayed) (roots : Array Name) : Array Name :=
  let rec visit (m : Name) (s : NameSet × Array Name) : NameSet × Array Name :=
    if s.1.contains m || !mods.contains m then s
    else
      let s := mods[m]!.imports.foldl (fun s i => visit i.module s) (s.1.insert m, s.2)
      (s.1, s.2.push m)
  (roots.foldl (fun s r => visit r s) ({}, #[])).2

/-- Modules per chunk. Each chunk adds the declarations it imports from the
others, so smaller chunks cost more of that and run more in parallel. -/
def chunkSize := 16

/-- Adds the declaration `n` of `trusted`, after those of `trusted` it uses,
without checking it, unless the environment has it. -/
partial def trust (trusted : Std.HashMap Name ConstantInfo) (n : Name) :
    StateT (Kernel.Environment × NameSet) IO Unit := do
  let some ci := trusted[n]? | return
  if (← get).2.contains n then return
  let visit (ns : List Name) := modify fun (k, seen) => (k, ns.foldl NameSet.insert seen)
  let add (d : Declaration) : StateT (Kernel.Environment × NameSet) IO Unit := do
    match (← get).1.addDeclWithoutChecking d with
    | .ok k => modify fun (_, seen) => (k, seen)
    | .error e => throw <| IO.userError s!"kernel-replay: cannot add {n}: {← (e.toMessageData {}).toString}"
  if ((← get).1.find? n).isSome then return
  match ci with
  | .ctorInfo i => trust trusted i.induct
  | .recInfo i => i.all.forM (trust trusted)
  | .inductInfo i =>
    let ctors := i.all.flatMap fun t => match (trusted[t]? : Option ConstantInfo) with
      | some (.inductInfo ti) => ti.ctors
      | _ => []
    visit (i.all ++ ctors)
    for t in i.all ++ ctors do
      if let some c := trusted[t]? then
        for d in c.getUsedConstantsAsSet do trust trusted d
    let types ← i.all.mapM fun t => do
      let some (.inductInfo ti) := (trusted[t]? : Option ConstantInfo) | throw <| IO.userError s!"kernel-replay: {t} is not an inductive"
      let ctors ← ti.ctors.mapM fun c => do
        let some (.ctorInfo ci) := (trusted[c]? : Option ConstantInfo) | throw <| IO.userError s!"kernel-replay: {c} is not a constructor"
        pure { name := c, type := ci.type : Constructor }
      pure { name := t, type := ti.type, ctors : InductiveType }
    add (.inductDecl i.levelParams i.numParams types i.isUnsafe)
  | _ =>
    visit [n]
    for d in ci.getUsedConstantsAsSet do trust trusted d
    match ci with
    | .defnInfo i => add (.defnDecl i)
    | .thmInfo i => add (.thmDecl i)
    | .axiomInfo i => add (.axiomDecl i)
    | .opaqueInfo i => add (.opaqueDecl i)
    | _ => add .quotDecl

/-- Replays the declarations of `chunk` over `base`, the modules from outside
the arguments, with the rest of what it imports added unchecked. -/
unsafe def replayChunk (mods : Std.HashMap Name Replayed) (base : Kernel.Environment)
    (chunk : Array Name) : IO Unit := do
  let own := chunk.foldl NameSet.insert {}
  let mut trusted : Std.HashMap Name ConstantInfo := {}
  for m in postorder mods (chunk.flatMap fun m => mods[m]!.imports.map (·.module)) do
    unless own.contains m do
      for (n, ci) in mods[m]!.constants do
        trusted := trusted.insert n ci
  let (_, env, _) ← (trusted.keys.forM (trust trusted)).run (base, {})
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for m in chunk do
    for (n, ci) in mods[m]!.constants do
      newConstants := newConstants.insert n ci
  try
    discard <| env.replay newConstants
  catch e =>
    throw <| IO.userError s!"kernel-replay: the kernel rejects a declaration of one of {chunk}: {e}"

/-- The components of `n`, as JSON, so a reader can compare names without
parsing Lean's escapes. -/
def nameJson : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameJson p).push s
  | .num p i => (nameJson p).push i

/-- What `admin/external-kernels` exports of the modules `order` of a group
whose leaves are `leaves`: every declaration of theirs an external kernel can
check, all but unsafe and partial definitions, which no kernel checks, and
axioms, which one checks where a declaration uses one; and as roots for
`leanexport`, those of them no other uses, but constructors and recursors,
which their inductive's export holds, so the export of the roots holds all.
The axioms are those of `members`, every module of the group's closure, since
an earlier group may replay the module that declares one. -/
def exportRoots (mods : Std.HashMap Name Replayed) (leaves members order : Array Name) : Json := Id.run do
  let decls := order.flatMap fun m => mods[m]!.constants.filter fun (_, ci) =>
    match ci with
    | .axiomInfo _ => false
    | .defnInfo i => i.safety == .safe
    | _ => !ci.isUnsafe
  let used := decls.foldl (init := ({} : NameSet)) fun s (_, ci) =>
    ci.getUsedConstantsAsSet.foldl NameSet.insert s
  let roots := decls.filterMap fun (n, ci) => match ci with
    | .ctorInfo _ | .recInfo _ => none
    | _ => if used.contains n then none else some (toString n)
  let axioms := members.flatMap fun m => mods[m]!.constants.filterMap fun (n, ci) =>
    if ci matches .axiomInfo _ then some (Json.arr #[toString m, Json.arr (nameJson n)]) else none
  return Json.mkObj [
    ("modules", toJson (leaves.map toString)),
    ("members", toJson (order.map toString)),
    ("axioms", Json.arr axioms),
    ("roots", toJson roots),
    ("declarations", toJson (decls.map fun (n, _) => nameJson n))]

/-- Lean 4.36's `findOLean` caches each package's root, keyed by a name it
may read from an imported `.olean`, so freeing those regions would leave the
cache reading freed memory. While they are still mapped, this replaces its
entries with one under another search path, which the next call discards. -/
def dropOLeanCache : IO Unit := do
  let sp ← searchPathRef.get
  searchPathRef.set (sp ++ sp)
  try discard <| findOLean `Init finally searchPathRef.set sp

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- The Lake workspace, `proofs/`, whose own builds are this repository's.
  let root := (← IO.FS.realPath (← IO.currentDir)).toString
  let (rootsDir, args) := match args with
    | a :: rest => if a.startsWith "--roots=" then (some (a.drop 8).toString, rest) else (none, args)
    | [] => (none, args)
  let names := args.toArray.map String.toName
  if names.isEmpty || names.any (·.isAnonymous) then
    throw <| IO.userError "usage: kernel-replay [--roots=<dir>] <module>..."
  let mut mods : Std.HashMap Name Replayed := {}
  for m in names do
    mods := mods.insert m (← readModule m)
  if mods.size != names.size then
    throw <| IO.userError "kernel-replay: a module is named twice"
  -- The modules nothing else imports, each of whose closures elaboration
  -- built as one environment.
  let imported : NameSet := mods.fold (init := {}) fun s _ d =>
    d.imports.foldl (fun s i => s.insert i.module) s
  let leaves := (names.filter (!imported.contains ·)).qsort Name.lt
  -- Groups of leaves whose closures' declarations share no name, each with
  -- the module that declares each name.
  let mut groups : Array (Array Name × NameMap Name) := #[]
  for leaf in leaves do
    let members := postorder mods #[leaf]
    let fits (owners : NameMap Name) : Bool := members.all fun m =>
      mods[m]!.constants.all fun (n, _) => (owners.find? n).all (· == m)
    let add (owners : NameMap Name) : NameMap Name := members.foldl (init := owners) fun o m =>
      mods[m]!.constants.foldl (fun o (n, _) => o.insert n m) o
    match groups.findIdx? (fits ·.2) with
    | some i => groups := groups.modify i fun (ls, o) => (ls.push leaf, add o)
    | none => groups := groups.push (#[leaf], add {})
  let mut done : NameSet := {}
  let mut failed := false
  for (ls, _) in groups, n in [0:groups.size] do
    let members := postorder mods ls
    let order := members.filter (!done.contains ·)
    done := order.foldl NameSet.insert done
    if let some dir := rootsDir then
      IO.FS.writeFile s!"{dir}/{n}.json" (exportRoots mods ls members order).compress
    -- What the group's modules import from outside the arguments.
    let mut imports : Array Import := #[]
    let mut seen : NameSet := {}
    for m in members do
      for i in mods[m]!.imports do
        unless mods.contains i.module || seen.contains i.module do
          seen := seen.insert i.module
          imports := imports.push { module := i.module, importAll := true }
    -- A module of this repository's own build that is not an argument would
    -- load unchecked here, so the caller's list of modules missed it.
    for i in imports do
      let path ← IO.FS.realPath (← findOLean i.module)
      if path.toString.startsWith (root ++ "/") && !path.toString.startsWith (root ++ "/.lake/packages/") then
        throw <| IO.userError s!"kernel-replay: {i.module}, from this build at {path}, is imported but not an argument"
    let env ← importModules imports {} (loadExts := false)
    let mut tasks := #[]
    for i in [0:order.size:chunkSize] do
      tasks := tasks.push (← IO.asTask (replayChunk mods env.toKernelEnv order[i:i + chunkSize].toArray))
    for t in tasks do
      if let .error e := t.get then
        IO.eprintln e
        failed := true
    dropOLeanCache
    env.freeRegions
  if done.size != mods.size then
    throw <| IO.userError s!"kernel-replay: replayed {done.size} of {mods.size} modules"
  return if failed then 1 else 0
