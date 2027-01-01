import Lean

/-!
What the compiled proofs say about which translated functions cannot fail, for
`admin/panic-guard`, which compares it with `proofs/panic-guard.toml`.

usage: panic-guard <functions> <module | @file>...
       panic-guard --groups <module | @file>...

`<functions>` is a file with the name of a translated function per line. This
imports the modules together and in full, private declarations and the bodies of
definitions included, and prints one JSON object per line:

- `{"theorem", "module", "function", "calls", "kind", "statement", "fixed", "premises", "circular"}`
  for each theorem and each translated function it says never fails. `kind` is
  `PanicFree` where the statement says so by that name, whatever the function,
  and `spec` where it follows from a correctness theorem about one of
  `<functions>`, by `PanicFree.of_spec` or `PanicFree.of_dspec`. `statement` is
  the claim alone, every binder and premise it holds under and then `PanicFree`
  of the call: a postcondition is no part of it, but a premise added anywhere is,
  one inside a definition such as `VerifyPanicFree` included. `fixed` lists the
  value arguments that the theorem does not leave open, such as `4#usize` for a
  generic length, or `gcmApi a` for a cipher. `calls` lists the functions that a
  `do` block runs, whose own `function` is only `Aeneas.Std.bind`. A theorem that the call diverges, whose postcondition is `False`, says
  no such thing. `premises` says whether it assumes anything, and `circular` whether an
  assumption is about the function itself, so that the theorem is no evidence;
- `{"caller", "function"}` for each use of one of `<functions>` by another
  declaration of a translation;
- `{"claimed"}`, once a module, the functions that its theorems, but for the
  circular ones, say never fail;
- `{"unread", "module"}` for a theorem whose name ends in `panic_free` in whose
  statement this finds no claim, or for one about a `do` block that runs what
  this cannot tell, both of which `admin/panic-guard` refuses.

`--groups` prints the modules as arrays that can each be imported together, one
per line. A process imports only one of them: Lean maps a compiled module at a
fixed address, so a second import would copy gigabytes instead.
-/

open Lean Meta

/-- What says that a `Result` is no failure, and the index of that `Result`
among its arguments: `Rind.PanicFree` and Aeneas's weakest preconditions. -/
def noFailure : List (Name × Nat × String) :=
  [(`rind.PanicFree, 1, "PanicFree"), (`Aeneas.Std.WP.spec, 1, "spec"), (`Aeneas.Std.WP.dspec, 1, "spec")]

/-- What a `do` block is an application of. -/
def isBind (n : Name) : Bool := n == `Aeneas.Std.bind || n == ``Bind.bind

structure Claim where
  function : Name
  calls : Option (Array Name)
  kind : String
  statement : Expr
  fixed : Array String
  premises : Bool
  circular : Bool

/-- Whether `e` mentions `target`, itself or through the predicates it names,
whose definitions, fields and constructors it reads. -/
partial def mentions (target : Name) (e : Expr) : StateT NameSet MetaM Bool := do
  for c in e.getUsedConstants do
    if c == target then return true
    if (← get).contains c then continue
    modify (·.insert c)
    let info ← getConstInfo c
    unless ← forallTelescopeReducing info.type (fun _ body => return body.isProp) do continue
    let parts ← match info with
      | .defnInfo d => pure [d.value]
      | .inductInfo i => i.ctors.mapM fun ctor => return (← getConstInfo ctor).type
      | _ => pure []
    for part in parts do
      if ← mentions target part then return true
  return false

/-- The arguments of `call` that are values, neither types nor instances, and
that the statement does not take for every value: all but the first use of a
variable. One such as `gcmApi a` has a variable, but is only ever AES-GCM's. -/
def fixedArgs (call : Expr) : MetaM (Array String) := do
  let mut seen : Array Expr := #[]
  let mut found : Array String := #[]
  for arg in call.getAppArgs do
    let type ← whnfR (← inferType arg)
    if type.isSort || type.isForall || (← isClass? type).isSome then continue
    let arg := arg.consumeMData
    if arg.isFVar && !seen.contains arg then seen := seen.push arg else found := found.push (toString (← ppExpr arg))
  return found

/-- The functions that `call` runs, in order, or none where this cannot tell. A
`do` block runs each step that it binds and its last one, but not a function that
it only names, such as in a pair that it returns. -/
partial def runs (call : Expr) : MetaM (Option (Array Name)) := do
  let call := call.consumeMData.headBeta
  if let .letE _ _ value body _ := call then return ← runs (body.instantiate1 value)
  let some name := call.getAppFn.constName? | return none
  let args := call.getAppArgs
  if isBind name && args.size ≥ 2 then
    let next := args[args.size - 1]!
    let some before ← runs args[args.size - 2]! | return none
    let .forallE binder type _ _ ← whnf (← inferType next) | return none
    return ← withLocalDeclD binder type fun x => do
      let some after ← runs (mkApp next x) | return none
      return some (before ++ after.filter (!before.contains ·))
  if name == `Aeneas.Std.Result.ok || name == ``Pure.pure then return some #[]
  return if (`rind).isPrefixOf name then some #[name] else none

/-- Every no-failure claim that `type` makes for all `vars`. It walks only what
a proof of `type` proves outright: a premise is a binder, never a claim, and
neither is a side of an `Or`, or anything under a negation. Definitions unfold
until one of these shapes appears. -/
partial def claims (vars : Array Expr) (type : Expr) (fuel : Nat := 24) : MetaM (Array Claim) := do
  let type := type.consumeMData.headBeta
  if type.isForall then
    return ← forallBoundedTelescope type (some 1) fun xs body => claims (vars ++ xs) body fuel
  if let .letE _ _ value body _ := type then
    return ← claims vars (body.instantiate1 value) fuel
  let args := type.getAppArgs
  let some name := type.getAppFn.constName? | return #[]
  if name == ``And && args.size == 2 then
    return (← claims vars args[0]! fuel) ++ (← claims vars args[1]! fuel)
  if let some (_, index, kind) := noFailure.find? (·.1 == name) then
    let some call := args[index]? | return #[]
    let call := call.consumeMData.headBeta
    let post := args[index + 1]?.map (·.consumeMData.headBeta)
    -- That a call never returns is about the inputs for which it runs forever.
    if post.any fun p => p.isLambda && p.bindingBody!.consumeMData.isConstOf ``False then return #[]
    let mut found := #[]
    if let some function := call.getAppFn.constName? then
      let statement ← mkForallFVars vars (← mkAppM `rind.PanicFree #[call])
      let premises ← (← vars.mapM inferType).filterM isProp
      let circular ← premises.anyM fun p => do (mentions function (← instantiateMVars p)).run' {}
      let calls ← if isBind function then runs call else pure (some #[])
      found := found.push { function, calls, kind, statement, fixed := ← fixedArgs call, premises := !premises.isEmpty, circular }
    -- What a postcondition claims of the value returned, such as a key's methods.
    if let some post := post then
      if post.isLambda then
        found := found ++ (← lambdaBoundedTelescope post 1 fun xs body => do
          let returned ← mkEq call (← mkAppM `Aeneas.Std.Result.ok #[xs[0]!])
          withLocalDeclD `returned returned fun h => claims (vars ++ xs ++ #[h]) body fuel)
    return found
  if fuel == 0 then return #[]
  match ← unfoldDefinition? type with
  | some body => claims vars body (fuel - 1)
  | none => return #[]

def lines (file : String) : IO (Array String) :=
  return (← IO.FS.lines file).map (·.trimAscii.toString) |>.filter (· ≠ "")

/-- Aeneas's output, whose declarations are the Rust's, not proofs about it. -/
def isTranslation (module : Name) : Bool :=
  match module with
  | .str _ last => last.startsWith "Funs" && last != "FunsExternal"
  | _ => false

def printing : Options := ({} : Options)
  |>.set `pp.fullNames true |>.set `pp.deepTerms true |>.set `pp.proofs true
  |>.set `pp.maxSteps 10000000 |>.set `format.width 1000000 |>.set `maxRecDepth 100000

/-- One module's report. -/
def report (env : Environment) (functions : NameSet) (module : Name) (names : Array Name) : IO (Array Json) := do
  let mut out := #[]
  let mut claimed : NameSet := {}
  for n in names.qsort (·.toString < ·.toString) do
    let thm := (privateToUserName? n).getD n
    if thm.isInternalDetail then continue
    let some info := env.find? n | throw <| IO.userError s!"panic-guard: {module} lost {n}"
    if isTranslation module then
      if let some value := info.value? (allowOpaque := true) then
        for used in value.getUsedConstants.qsort (·.toString < ·.toString) do
          if functions.contains used && used != n then
            out := out.push (Json.mkObj [("caller", toJson n.toString), ("function", toJson used.toString)])
      continue
    unless info matches .thmInfo _ do continue
    let work : MetaM (Array Json × NameSet) := do
      let found ← claims #[] info.type
      let mut rows := #[]
      if found.isEmpty && thm.toString.endsWith "panic_free" then
        rows := rows.push (Json.mkObj [("unread", toJson thm.toString), ("module", toJson module.toString)])
      for c in found do
        unless c.kind == "PanicFree" || functions.contains c.function do continue
        let some calls := c.calls |
          rows := rows.push (Json.mkObj [("unread", toJson thm.toString), ("module", toJson module.toString)])
          continue
        -- No method of a `do` block hides its name, as in `pk.verify`.
        let named := if (`rind).isPrefixOf c.function then id else (·.set `pp.fieldNotation.generalized false)
        let statement ← withOptions named (ppExpr c.statement)
        rows := rows.push <| Json.mkObj [
          ("theorem", toJson thm.toString), ("module", toJson module.toString),
          ("function", toJson c.function.toString), ("calls", toJson (calls.map (·.toString))), ("kind", toJson c.kind),
          ("statement", toJson (toString statement)),
          ("fixed", toJson c.fixed),
          ("premises", toJson c.premises), ("circular", toJson c.circular)]
      return (rows, found.foldl (fun s c => if c.circular then s else s.insert c.function) {})
    let ((rows, more), _) ← (work.run').toIO { fileName := "", fileMap := default, options := printing,
                                               maxHeartbeats := 0, maxRecDepth := 100000 } { env }
    out := out ++ rows
    claimed := more.foldl NameSet.insert claimed
  unless claimed.isEmpty do
    out := out.push (Json.mkObj [("claimed", toJson (claimed.toArray.map (·.toString)))])
  return out

/-- What some modules import, in all, and which of those modules declare a name
that another one does too. `order` puts imports first. -/
structure Graph where
  imports : Std.HashMap Name (Array Name) := {}
  order : Array Name := #[]
  owners : Std.HashMap Name (Array (Name × ConstantInfo)) := {}
  clashes : Std.HashMap Name (Array Name) := {}

/-- Lean imports a name twice only for a theorem that says the same thing. -/
def sameTheorem : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b => a.type == b.type && a.levelParams == b.levelParams && a.all == b.all
  | _, _ => false

/-- Read `module` and all it imports, imports first, but for the packages and the
toolchain, whose gigabytes do not clash. -/
partial def visit (sysroot : System.FilePath) (module : Name) : StateT Graph IO Unit := do
  if (← get).imports.contains module then return
  let olean ← findOLean module
  if olean.components.contains "packages" || sysroot.toString.isPrefixOf olean.toString then
    modify fun g => { g with imports := g.imports.insert module #[] }
    return
  -- The last part has the bodies too, and refers to the ones before it.
  let files := ["", ".server", ".private"].toArray.map fun part => System.FilePath.mk (olean.toString ++ part)
  let parts ← readModuleDataParts (if ← files.back!.pathExists then files else #[olean])
  let some (data, _) := parts.back? | throw <| IO.userError s!"panic-guard: {module} is empty"
  let imports := data.imports.map (·.module)
  modify fun g => { g with imports := g.imports.insert module imports }
  for i in imports do visit sysroot i
  modify fun g => Id.run do
    let mut g := { g with order := g.order.push module }
    for n in data.constNames, info in data.constants do
      let before := g.owners.getD n #[]
      for (other, said) in before do
        unless sameTheorem info said do
          let clash := fun (c : Std.HashMap Name (Array Name)) a b =>
            let old := c.getD a #[]
            if old.contains b then c else c.insert a (old.push b)
          g := { g with clashes := clash (clash g.clashes module other) other module }
      g := { g with owners := g.owners.insert n (before.push (module, info)) }
    return g

/-- Split `modules` into groups that can be imported together: a name that two
modules declare, such as in two translations of the same C, stops an import.
Each module compiled, so nothing it imports is at odds with the rest. -/
def groups (modules : Array Name) : IO (Array (Array Name)) := do
  let (_, graph) ← (modules.forM (visit (← findSysroot))).run {}
  -- The modules with a clash that each one brings along.
  let mut brings : Std.HashMap Name NameSet := {}
  for m in graph.order do
    let mut all : NameSet := if graph.clashes.contains m then ({} : NameSet).insert m else {}
    for i in graph.imports.getD m #[] do
      all := (brings.getD i {}).foldl NameSet.insert all
    brings := brings.insert m all
  let mut found : Array (Array Name × NameSet) := #[]
  for m in modules do
    let mine := brings.getD m {}
    let barred := mine.foldl (fun s n => (graph.clashes.getD n #[]).foldl NameSet.insert s) ({} : NameSet)
    match found.findIdx? fun (_, held) => !held.any barred.contains with
    | some i => found := found.modify i fun (names, held) => (names.push m, mine.foldl NameSet.insert held)
    | none => found := found.push (#[m], mine)
  return found.map (·.1)

unsafe def main (args : List String) : IO UInt32 := do
  let first :: rest := args | throw <| IO.userError "usage: panic-guard <functions | --groups> <module | @file>..."
  initSearchPath (← findSysroot)
  let mut modules := #[]
  for arg in rest do
    modules := modules ++ (← if arg.startsWith "@" then lines (arg.drop 1).toString else pure #[arg])
  if modules.isEmpty then throw <| IO.userError "panic-guard: no modules"
  if first == "--groups" then
    for names in ← groups (modules.map (·.toName)) do
      IO.println (toJson (names.map (·.toString))).compress
    return 0
  let functions := (← lines first).foldl (fun s n => s.insert n.toName) ({} : NameSet)
  -- The printer's notation lives in extensions, and claims are stated with `rind.PanicFree`.
  enableInitializersExecution
  let env ← importModules ((modules.map (·.toName)).push `Rind.PanicFree |>.map fun m => { module := m }) {} (loadExts := true)
  -- `lean -j` bounds how many run at once. Waiting in order keeps the report's.
  let tasks ← modules.mapM fun m => do
    let some i := env.getModuleIdx? m.toName | throw <| IO.userError s!"panic-guard: {m} was not imported"
    IO.asTask (report env functions m.toName env.header.moduleData[i]!.constNames)
  for t in tasks do
    for row in ← IO.ofExcept (← IO.wait t) do IO.println row.compress
  return 0
