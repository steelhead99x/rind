import Lean
import Std.Sync.Mutex

/-!
Replays every declaration of the modules named on the command line, or one
per line in the file an `@<file>` argument names, through a fresh copy of
Lean's kernel, with `Kernel.Environment.replay`, the function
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
the arguments once, for all of them. rind's per-target translations share global
names, so it audits the modules in groups, each the import closure of some
modules nothing else imports, whose declarations share no name. Then it replays
each module as a task of its own, as many at once as `--workers` allows, which
`admin/prove` sizes by memory, along with `lean -j` (`lean --run` ignores
`LEAN_NUM_THREADS`). A task adds the declarations its module uses from the other
arguments without checking them, since their own tasks check them: it waits until
every argument its module imports has passed or is cached. Of those ready the
largest starts first. One that takes more than a few seconds is named on stderr
while it runs.

`--skip-replay=<file>` names the modules whose markers an earlier replay left,
and `--markers=<file>` the marker of each other module, as a module, a tab and a
path, which this writes once the module passes. So a run that stops or fails
later keeps the markers so far. They record only that the kernel accepted each
module and all it imports: every run audits the axioms of every module again.

With `--required-witnesses=<file>`, names in that file must each have at
most one declaring module across all groups. The same module may occur in
more than one group's import closure.

With `--dependencies=<dir>` the audit streams one declaration graph per
group to <dir>/<n>.jsonl. Only consume it after successful replay. Rows
give the owning module, declaration, kind, the constants its statement (its
type) names, and those only its body does: a theorem's proof, a
definition's value, an inductive's constructors and mutual siblings. Keep
all rows for a name, since imported proofs can differ. With
`--roots=<file>`, one dotted theorem name per line, those theorems' rows end,
in the first group that replays each, with what `statementOf` finds the
statement assumes and concludes. Each group also writes `<dir>/<n>.locations`,
one JSON array per theorem or non-standard axiom, giving its owning module,
declaration, and source line range. `admin/lean_dependencies.py` uses those
locations when it reports the dependency graph.

With `--export-only=<dir>` it skips replay and writes `<dir>/<n>.json` for the `n`th
group, for `admin/external-kernels`: the group's leaves, which import every
module it replays, the declarations of those modules an external kernel must
check, and the fewest of them as roots whose export holds the rest.

-/

open Lean

/-- What the replay reads of one module: its imports, and the declarations of
its most private part, which holds every declaration of the others. -/
structure Replayed where
  imports : Array Import
  constants : Array (Name × ConstantInfo)
  /-- `declRangeExt`'s entries, each a `Name × DeclarationRanges`. -/
  ranges : Array EnvExtensionEntry
  /-- Its size in bytes, which only orders the replay. Counting evaluations too
  predicted the kernel's work no better: 4,248 of them took 1.3 s in one module, and
  24 took a minute in another. -/
  weight : Nat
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
  let ranges := (last.entries.find? (·.1 == `Lean.declRangeExt)).elim #[] (·.2)
  let mut weight := 0
  for f in fnames do
    weight := weight + (← f.metadata).byteSize.toNat
  return { imports := first.imports, constants := last.constNames.zip last.constants, ranges, weight }

/-- The modules of `mods` that `roots` reach through imports, roots included,
each after its imports. -/
partial def postorder (mods : Std.HashMap Name Replayed) (roots : Array Name) : Array Name :=
  let rec visit (m : Name) (s : NameSet × Array Name) : NameSet × Array Name :=
    if s.1.contains m || !mods.contains m then s
    else
      let s := mods[m]!.imports.foldl (fun s i => visit i.module s) (s.1.insert m, s.2)
      (s.1, s.2.push m)
  (roots.foldl (fun s r => visit r s) ({}, #[])).2

/-- The constants the audit follows from a declaration, in the order its graph
row lists them: those its type names, and those only its body does. -/
def usesOf (ci : ConstantInfo) : Array Name × Array Name :=
  -- getUsedConstantsAsSet includes an inductive's own constructors.
  -- The kernel checks the whole mutual block, including sibling types.
  let types := ci.type.getUsedConstantsAsSet
  let bodies := match ci with
    | .inductInfo i => i.all.foldl NameSet.insert ci.getUsedConstantsAsSet
    | _ => ci.getUsedConstantsAsSet
  (types.toArray, bodies.toArray.filter (!types.contains ·))

/-- The components of `n`, as JSON, so a reader can compare names without
parsing Lean's escapes. -/
def nameJson : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameJson p).push s
  | .num p i => (nameJson p).push i

/-- Count certificate markers in the name itself. A dot inside an escaped
component never starts a new namespace. -/
def bvMarkers : Name → Nat
  | .anonymous => 0
  | .num p _ => bvMarkers p
  | .str p s =>
    let count := bvMarkers p
    match p with
    | .str (.str root "_native") "bv_decide" =>
      if !root.isAnonymous && s.startsWith "ax_" && s.toList.all isIdRest then count + 1 else count
    | _ => count

/-- The same certificate shape as Rind.BvAxioms, without importing any
of the code under replay into this checker. -/
def isBvAxiom (info : AxiomVal) : Bool := Id.run do
  unless bvMarkers info.name == 1 do return false
  -- #bv_axioms also counts marker text inside escaped components.
  unless (info.name.toString.splitOn "._native.bv_decide.ax_").length == 2 do return false
  let .app (.app (.app (.const ``Eq [.succ .zero]) (.const ``Bool [])) lhs)
      (.const ``Bool.true []) := info.type | return false
  let .app (.app (.const `Std.Tactic.BVDecide.Reflect.verifyBVExpr []) (.const _ []))
      (.const _ []) := lhs | return false
  return info.levelParams.isEmpty

/-- A declaration with what every group that reads it needs, found once. -/
structure Used where
  info : ConstantInfo
  /-- What `usesOf` finds: the constants its type names, and those only its body does. -/
  types : Array Name
  bodies : Array Name
  /-- Its row of the dependency graph, but for what its statement assumes. Each
  group's graph repeats those of most of what it imports, and writing them anew took
  most of the audit. -/
  row : Thunk String

/-- What the dependency graph calls `ci`. -/
def kindOf : ConstantInfo → String
  | .axiomInfo ax => if isBvAxiom ax then "bv_decide" else "axiom"
  | .thmInfo _ => "theorem"
  | _ => "definition"

def Used.of (owner : Name) (ci : ConstantInfo) : Used :=
  let (types, bodies) := usesOf ci
  { info := ci, types, bodies
    row := Thunk.mk fun _ => (toJson #[toJson (nameJson owner), toJson (nameJson ci.name), toJson (kindOf ci),
      toJson (types.map nameJson), toJson (bodies.map nameJson)]).compress }

/-- A module's safe declarations. -/
abbrev Declarations := Array Used

/-- Each name's declarations in the replayed modules, by module, since modules
that share no importer can reuse one. -/
abbrev Locals := Std.HashMap Name (List (Name × Used))

/-- Adds the declaration `n` of `trusted`, after those of `trusted` it uses,
without checking it, unless the environment has it. -/
partial def trust (trusted : Name → Option Used) (n : Name) :
    StateT (Kernel.Environment × NameSet) IO Unit := do
  let some { info := ci, types, bodies, .. } := trusted n | return
  if (← get).2.contains n then return
  let visit (ns : List Name) := modify fun (k, seen) => (k, ns.foldl NameSet.insert seen)
  let add (d : Declaration) : StateT (Kernel.Environment × NameSet) IO Unit := do
    match (← get).1.addDeclWithoutChecking d with
    | .ok k => modify fun (_, seen) => (k, seen)
    | .error e => throw <| IO.userError s!"kernel-replay: cannot add {n}: {← (e.toMessageData {}).toString}"
  if ((← get).1.find? n).isSome then return
  let uses (types bodies : Array Name) := do
    for d in types do trust trusted d
    for d in bodies do trust trusted d
  match ci with
  | .ctorInfo i => trust trusted i.induct
  | .recInfo i => i.all.forM (trust trusted)
  | .inductInfo i =>
    let ctors := i.all.flatMap fun t => match trusted t with
      | some { info := .inductInfo ti, .. } => ti.ctors
      | _ => []
    visit (i.all ++ ctors)
    for t in i.all ++ ctors do
      if let some used := trusted t then uses used.types used.bodies
    let types ← i.all.mapM fun t => do
      let some { info := .inductInfo ti, .. } := trusted t | throw <| IO.userError s!"kernel-replay: {t} is not an inductive"
      let ctors ← ti.ctors.mapM fun c => do
        let some { info := .ctorInfo ci, .. } := trusted c | throw <| IO.userError s!"kernel-replay: {c} is not a constructor"
        pure { name := c, type := ci.type : Constructor }
      pure { name := t, type := ti.type, ctors : InductiveType }
    add (.inductDecl i.levelParams i.numParams types i.isUnsafe)
  | _ =>
    visit [n]
    uses types bodies
    match ci with
    | .defnInfo i => add (.defnDecl i)
    | .thmInfo i => add (.thmDecl i)
    | .axiomInfo i => add (.axiomDecl i)
    | .opaqueInfo i => add (.opaqueDecl i)
    | _ => add .quotDecl

/-- Adds to `base` what the declarations `own` of a module transitively use of
those `trusted`, from the local modules it imports. A name that only another
module declares stays unknown to the kernel. -/
def environmentOf (trusted : Name → Option Used) (base : Kernel.Environment) (own : Declarations) :
    IO Kernel.Environment := do
  let roots : StateT (Kernel.Environment × NameSet) IO Unit := do
    for used in own do
      for d in used.types do trust trusted d
      for d in used.bodies do trust trusted d
  let (_, env, _) ← roots.run (base, {})
  return env

/-- Runs `check`, which replays `module`, on this thread. Another names the module
on stderr after 5 seconds and each time that doubles, until `check` returns, so
a proof the kernel is stuck on doesn't hang in silence. -/
def reporting (module : Name) (check : IO α) : IO α := do
  let start ← IO.monoMsNow
  let reporter ← IO.asTask (prio := .dedicated) do
    let mut next := 5000
    while !(← IO.checkCanceled) do
      let elapsed := (← IO.monoMsNow) - start
      if elapsed ≥ next then
        IO.eprintln s!"kernel-replay: after {elapsed / 1000} s, still replaying a declaration of {module}"
        next := 2 * next
      IO.sleep 100
  try check finally IO.cancel reporter

/-- Whether `Kernel.Environment.replay` takes `a` and `b`, of one name, for the same. -/
def sameTheorem : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b => a.type == b.type && a.levelParams == b.levelParams && a.all == b.all
  | _, _ => false

/-- Replays the declarations `own` of `module` over `base`, the modules from
outside the arguments, with only the imported local declarations they use added
unchecked. `replay` skips a theorem the environment already has, so this checks
its proof here under another name. -/
def replayModule (mods : Std.HashMap Name Replayed) (locals : Locals) (base : Kernel.Environment)
    (module : Name) (own : Declarations) : IO Unit := do
  let imports := (postorder mods (mods[module]!.imports.map (·.module))).foldl NameSet.insert {}
  let trusted (n : Name) := (locals.getD n []).findSome? fun (owner, used) =>
    if imports.contains owner then some used else none
  let env ← environmentOf trusted base own
  let uses : Std.HashMap Name Used := own.foldl (fun uses used => uses.insert used.info.name used) {}
  let constants := mods[module]!.constants.foldl (fun s (n, ci) => s.insert n ci) {}
  try
    reporting module do
      let mut all ← env.replay constants
      for (n, ci) in constants do
        let .thmInfo info := ci | continue
        unless (env.find? n).any (sameTheorem ci) do continue
        -- The other copy can be of a module this one does not import, so nothing
        -- local that the proof uses may lead back to it.
        let mut seen : NameSet := {}
        let mut todo := #[n]
        while let some m := todo.back? do
          todo := todo.pop
          let some used := uses[m]? <|> trusted m | continue
          for d in used.types ++ used.bodies do
            if d == n then throw <| IO.userError s!"while replaying declaration '{n}':\nits proof uses itself"
            unless seen.contains d do
              seen := seen.insert d
              todo := todo.push d
        match all.addDeclCore 0 0 (.thmDecl { info with name := .str n "_replayed" }) (cancelTk? := none) with
        | .ok added => all := added
        | .error e => throw <| IO.userError s!"while replaying declaration '{n}':\n{← (e.toMessageData {}).toString}"
  catch e =>
    throw <| IO.userError s!"kernel-replay: the kernel rejects a declaration of {module}: {e}"

/-- `call` on each of `items`, up to `workers` at once, in order, throwing the
first's error once all end. -/
def inParallel (workers : Nat) (items : Array α) (call : α → IO β) : IO (Array β) := do
  let next ← Std.Mutex.new 0
  let work : IO (Array (Nat × Except IO.Error β)) := do
    let mut results := #[]
    repeat
      let i ← next.atomically <| modifyGet fun i => (i, i + 1)
      let some item := items[i]? | break
      results := results.push (i, ← (call item).toBaseIO)
    return results
  let pool ← (List.range (min workers items.size)).mapM fun _ => IO.asTask (prio := .dedicated) work
  let mut results := #[]
  for t in pool do results := results ++ (← IO.ofExcept t.get)
  (results.qsort (·.1 < ·.1)).mapM fun (_, result) => IO.ofExcept result

/-- A module to replay. -/
structure Check where
  module : Name
  weight : Nat
  /-- The modules it waits for. -/
  needs : Array Name
  /-- What it imports from outside the arguments, unless it shares them. -/
  apart : Option (Array Name)

/-- The modules no worker has taken, heaviest first, those that passed, and how
many are being checked. -/
structure Queue where
  waiting : Array Check
  passed : NameSet
  running : Nat := 0

/-- The first module all of whose imports passed. -/
def Queue.ready? (q : Queue) : Option Nat :=
  q.waiting.findIdx? (·.needs.all q.passed.contains)

/-- Runs `check` on each of `checks`, up to `workers` at once, each after the
modules it needs passed. Returns every module that has. What imports a module
that fails is never checked. -/
def replayAll (workers : Nat) (checks : Array Check) (passed : NameSet) (check : Check → IO Unit) : IO NameSet := do
  let queue ← Std.Mutex.new ({ waiting := checks, passed } : Queue)
  let changed ← Std.Condvar.new
  let work : IO Unit := do
    repeat
      -- With none running, a module that is not ready now never will be.
      let next ← queue.atomicallyOnce changed
        (do let q ← get; return q.running == 0 || q.ready?.isSome)
        (do
          let q ← get
          let some i := q.ready? | return none
          let next := q.waiting[i]?
          set { q with waiting := q.waiting.eraseIdxIfInBounds i, running := q.running + 1 }
          return next)
      let some next := next | break
      let ok ← try check next; pure true catch e => IO.eprintln e; pure false
      queue.atomically <| modify fun q => { q with
        running := q.running - 1
        passed := if ok then q.passed.insert next.module else q.passed }
      changed.notifyAll
  let pool ← (List.range (min workers checks.size)).mapM fun _ => IO.asTask (prio := .dedicated) work
  for t in pool do IO.ofExcept t.get
  queue.atomically do return (← get).passed
def isStandard (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

/-- Read the components directly: a dotted string, a numeric string and a
numeric component must stay distinct. Certificate names are never ordinary
allowances, since that would bypass the type check below. -/
def readAllowed (path : String) : IO NameSet := do
  let mut allowed : NameSet := {}
  for line in ← IO.FS.lines path do
    let invalid := IO.userError s!"kernel-replay: invalid allowed axiom {line}"
    let .ok (.arr parts) := Json.parse line | throw invalid
    let mut n := Name.anonymous
    for part in parts do
      match part with
      | .str s =>
        if s.isEmpty then throw invalid
        n := .str n s
      | _ =>
        let .ok i := part.getNat? | throw invalid
        n := .num n i
    if n.isAnonymous || n == ``sorryAx || isStandard n || bvMarkers n != 0 then
      throw invalid
    if allowed.contains n then
      throw <| IO.userError s!"kernel-replay: duplicate allowed axiom {line}"
    allowed := allowed.insert n
  return allowed

/-- What a pinned theorem's statement takes for granted, and what it proves.
`assumes` holds each proposition the statement supposes, and each type of
data whose values carry a proof. `concludes` holds the propositions it
proves outright, and `establishes` the uses of this repository's predicates
its conclusion claims of a result, such as a new key's invariant. -/
structure Statement where
  assumes : Array Json := #[]
  concludes : Array Json := #[]
  establishes : Array Json := #[]

/-- Looks up a declaration, and whether it is from this repository, whose
propositions and types `statementOf` reads through. -/
abbrev Lookup := Name → Option (ConstantInfo × Bool)

/-- Removes `mdata`, which the kernel ignores. -/
partial def skipMData : Expr → Expr
  | .mdata _ e => skipMData e
  | e => e

/-- Whether a term of type `type` is a proposition, reading through type
synonyms, or none where that is not enough to tell. -/
partial def ofPropType (find : Lookup) (type : Expr) : Option Bool :=
  match skipMData type with
  | .sort l =>
    let l := l.normalize
    if l.isZero then some true else if l.isNeverZero then some false else none
  | .forallE .. => some false
  | type =>
    let head := skipMData type.getAppFn
    if head.isLambda && type.isApp then ofPropType find (head.beta type.getAppArgs) else
    match head with
    | .const n us => match find n with
      | some (.defnInfo d, _) =>
        ofPropType find ((d.value.instantiateLevelParams d.levelParams us).beta type.getAppArgs)
      | some (.inductInfo _, _) | some (.opaqueInfo _, _) => some false
      | _ => none
    | _ => none

/-- Whether `e`, under binders of the types `ctx` (innermost first), is a
proposition, or none where its head's declared type does not tell, which
callers take for one. -/
partial def isProposition (find : Lookup) (ctx : List Expr) (e : Expr) : Option Bool :=
  match skipMData e with
  | .forallE _ d b _ => isProposition find (d :: ctx) b
  | .letE _ _ v b _ => isProposition find ctx (b.instantiate1 v)
  | .sort _ | .lit _ => some false
  | e =>
    let head := skipMData e.getAppFn
    -- `headBeta` stops at the first redex, and a `match`'s motive nests them.
    if head.isLambda && e.isApp then isProposition find ctx (head.beta e.getAppArgs) else
    let type : Option Expr := match head with
      | .const n us => (find n).map fun (ci, _) => ci.type.instantiateLevelParams ci.levelParams us
      | .bvar i => ctx[i]?.map (·.liftLooseBVars 0 (i + 1))
      | _ => none
    let result := e.getAppArgs.foldl (init := type) fun t arg =>
      match t.map skipMData with
      | some (.forallE _ _ b _) => some (b.instantiate1 arg)
      | _ => none
    result.bind (ofPropType find)

/-- An expression as JSON, `depth` binders below the theorem's statement:
`["v", n]` is the statement's `n`th bound variable, outermost first, and
`["b", i]` one bound within the expression, `below` binders deep. -/
partial def exprJson (depth : Nat) (below : Nat) : Expr → Json
  | .bvar i => if i < below then toJson [toJson "b", toJson i]
      else toJson [toJson "v", toJson (depth + below - 1 - i)]
  | .sort l => toJson [toJson "s", toJson (toString l)]
  | .const n us => toJson [toJson "c", toJson (nameJson n), toJson (us.map toString)]
  | .app f a => toJson [toJson "a", exprJson depth below f, exprJson depth below a]
  | .lam _ d b _ => toJson [toJson "l", exprJson depth below d, exprJson depth (below + 1) b]
  | .forallE _ d b _ => toJson [toJson "p", exprJson depth below d, exprJson depth (below + 1) b]
  | .letE _ t v b _ => toJson [toJson "t", exprJson depth below t, exprJson depth below v, exprJson depth (below + 1) b]
  | .lit (.natVal n) => toJson [toJson "n", toJson (toString n)]
  | .lit (.strVal s) => toJson [toJson "str", toJson s]
  | .mdata _ e => exprJson depth below e
  | .proj n i e => toJson [toJson "j", toJson (nameJson n), toJson i, exprJson depth below e]
  | .fvar _ | .mvar _ => toJson [toJson "?"]

/-- Whether a declared type ends in `Prop`, so its constant is a predicate. -/
def endsInProp : Expr → Bool
  | .forallE _ _ b _ => endsInProp b
  | .mdata _ e => endsInProp e
  | .sort l => l.normalize.isZero
  | _ => false

/-- Whether a declared type ends in a universe of data, so its constant is a type. -/
def endsInSort : Expr → Bool
  | .forallE _ _ b _ => endsInSort b
  | .mdata _ e => endsInSort e
  | .sort l => l.normalize.isNeverZero
  | _ => false

/-- Whether a declared type ends in Aeneas's `Result`, as every translated
Rust function's does, so its constant is code rather than a specification. -/
def endsInResult : Expr → Bool
  | .forallE _ _ b _ => endsInResult b
  | .mdata _ e => endsInResult e
  | e => e.getAppFn.isConstOf `Aeneas.Std.Result

/-- The code each definition leads to, kept across a group's assumptions. -/
abbrev Codes := Std.HashMap Name NameSet

/-- The code `n` leads to, through every definition of this repository it
unfolds to, so no name or wrapper hides one. It stops at the code itself, and
at types and theorems. -/
partial def codeOf (find : Lookup) (n : Name) : StateM Codes NameSet :=
  Prod.fst <$> visit 0 {} n
where
  -- `none` for code itself.
  uses (n : Name) : Option (Array Name) :=
    match find n with
    | none => none
    | some (_, false) => some #[]
    | some (ci, true) => match ci with
      | .thmInfo _ | .ctorInfo _ => some #[]
      -- Charon leaves a type it cannot read opaque, or an axiom.
      | .axiomInfo a => if endsInSort a.type then some #[] else none
      | .defnInfo d => if endsInResult d.type then none else some d.value.getUsedConstants
      | .opaqueInfo d => if endsInResult d.type then none else some d.value.getUsedConstants
      | .inductInfo i => some <| if endsInProp i.type then
          i.ctors.toArray.flatMap fun c => ((find c).map (·.1.type.getUsedConstants)).getD #[]
        else #[]
      | _ => some #[]
  -- What `n` leads to, and the outermost constant of `path` it leads back to,
  -- by depth, if any. One that leads back sees only part of its cycle's code
  -- and keeps nothing. Only an inductive predicate's constructors do.
  visit (depth : Nat) (path : NameMap Nat) (n : Name) : StateM Codes (NameSet × Option Nat) := do
    if let some known := (← get)[n]? then return (known, none)
    if let some above := path.find? n then return ({}, some above)
    let some next := uses n | do
      modify (·.insert n (NameSet.empty.insert n))
      return (NameSet.empty.insert n, none)
    let mut found : NameSet := {}
    let mut back := depth
    for m in next do
      let (code, above) ← visit (depth + 1) (path.insert n depth) m
      found := code.foldl NameSet.insert found
      back := min back (above.getD depth)
    if back < depth then return (found, some back)
    modify (·.insert n found)
    return (found, none)

/-- The constants of this repository through which `e` says something: not
data types, their constructors and fields, or theorems, which only spell what
it is about. -/
def claims (find : Lookup) (e : Expr) : Array Name :=
  let isData n := match find n with
    | some (.inductInfo i, _) => !endsInProp i.type
    | none => false
    | some (ci, _) => endsInSort ci.type
  let rec isField : Expr → Bool
    | .lam _ _ b _ => isField b
    | .mdata _ e => isField e
    | .proj n _ (.bvar 0) => isData n
    | _ => false
  e.getUsedConstants.filter fun n => match find n with
    | some (.thmInfo _, _) | some (_, false) => false
    | some (.ctorInfo c, _) => !isData c.induct
    -- Lean's own numbering of a type's constructors, which `match` compares.
    | some (.defnInfo d, _) => !isData n && !isField d.value && !(n matches .str _ "ctorIdx" && isData n.getPrefix)
    | _ => !isData n

/-- The fields of `args`' instance of a structure or inductive: each
constructor's binder types past the parameters, with the binders before each. -/
def fieldsOf (find : Lookup) (i : InductiveVal) (us : List Level) (args : Array Expr) :
    Array (List Expr × Expr) := Id.run do
  let mut found := #[]
  for c in i.ctors do
    let some (ctor, _) := find c | continue
    let mut t := ctor.type.instantiateLevelParams ctor.levelParams us
    for a in args[0:i.numParams] do
      if let .forallE _ _ b _ := skipMData t then t := b.instantiate1 a
    let mut before := []
    while true do
      let .forallE _ d b _ := skipMData t | break
      found := found.push (before, d)
      before := d :: before
      t := b
  return found

/-- Whether `type` is one of this repository's own that holds something, whose
values only its constructors make, unlike a number or an enum. -/
partial def isOwnType (find : Lookup) (type : Expr) : Bool :=
  match (skipMData (skipMData type).getAppFn).constName?.bind find with
  | some (.inductInfo t, true) => t.ctors.any fun ctor =>
    if let some (.ctorInfo c, _) := find ctor then c.numFields > 0 else false
  | some (.defnInfo d, true) => isOwnType find d.value
  | _ => false

/-- The statement's variables, numbered as `exprJson` does, that `e` depends on
where each variable in scope depends on those `env` gives. -/
def dependsOn (env : List (List Nat)) (e : Expr) : List Nat :=
  ((List.range env.length).flatMap fun i => if e.hasLooseBVar i then env[i]?.getD [] else []).eraseDups

/-- What `takenBy` finds: the statement's variables its code takes, and the
groups that one binder's type ties together. -/
structure Taken where
  vars : List Nat := []
  ties : List (List Nat) := []

/-- Collects the variables that the code a statement concludes something of
takes, reading through this repository's predicates. Its hypotheses run no
code for it, but may tie one variable to another, as `m = n` does. A variable
bound within the conclusion may depend on all that `e` or the call around it
mentions, and a computation's result on what that computation does. `own`
holds the statement's variables that only a constructor makes. -/
partial def takenBy (find : Lookup) (own : List Nat) (env : List (List Nat)) (outright : Bool) (e : Expr) :
    StateT (Taken × Std.HashSet (Expr × List (List Nat))) (StateM Codes) Unit := do
  unless outright do
    let key := (e, if e.hasLooseBVars then env else [])
    if (← get).2.contains key then return
    modify fun (t, seen) => (t, seen.insert key)
  let inner (scope : Expr) (a : Expr) := do
    let mut a := skipMData a
    let mut env := env
    let bound := dependsOn env scope
    while true do
      let .lam _ d b _ := a | break
      takenBy find own env false d
      env := bound :: env
      a := skipMData b
    takenBy find own env false a
  match e with
  | .mdata _ e => takenBy find own env outright e
  | .proj _ _ e => takenBy find own env false e
  | .letE _ _ v b _ => takenBy find own env outright (b.instantiate1 v)
  | .forallE _ d b _ =>
    if outright then
      let level := env.length
      let own := if isOwnType find d then level :: own else own
      let tie := (level :: dependsOn env d).filter (!own.contains ·)
      modify fun (t, seen) => ({ t with ties := tie :: t.ties }, seen)
      takenBy find own ([level] :: env) true b
    else
      takenBy find own env false d
      takenBy find own (dependsOn env e :: env) false b
  | .lam .. => inner e e
  | .app .. | .const .. =>
    let head := skipMData e.getAppFn
    let args := e.getAppArgs
    if head.isLambda && !args.isEmpty then return ← takenBy find own env outright (head.beta args)
    if let .const n us := head then
      if n == ``And && args.size == 2 then
        for a in args do takenBy find own env outright a
        return
      unless (← codeOf find n).isEmpty do
        if let some (.defnInfo d, true) := find n then
          if endsInProp d.type then
            return ← takenBy find own env false ((d.value.instantiateLevelParams d.levelParams us).beta args)
        modify fun (t, seen) => ({ t with vars := dependsOn env e ++ t.vars }, seen)
        return
      if n == `Aeneas.Std.bind || n == `Aeneas.Std.WP.spec then
        if let some then_ := args.back? then
          let ran := args.pop.back?.getD then_
          takenBy find own env false ran
          return ← inner ran then_
    else takenBy find own env false head
    for a in args do inner e a
  | _ => return

/-- Every variable the code takes, directly or through ties. -/
partial def Taken.all (t : Taken) : List Nat :=
  let found := (t.ties.filter (·.any t.vars.contains)).flatten.filter (!t.vars.contains ·)
  if found.isEmpty then t.vars else { t with vars := found.eraseDups ++ t.vars }.all

/-- Whether `args`, a predicate's, hold a value of this repository's own, and
nothing else that is in `taken`. Whatever constructs such a value then fits
the theorem's code to it, whichever other arguments its invariant names. A
predicate that also ranges over what the code takes says what a routine does
on some of its inputs. -/
def isInvariant (find : Lookup) (ctx : List Expr) (below : Nat) (taken : List Nat) (args : Array Expr) : Bool :=
  let isOwn i := isOwnType find (ctx[i]?.getD (.sort 0))
  args.any (fun a => if let .bvar i := skipMData a then isOwn i else false) &&
    (List.range ctx.length).all fun i => !args.any (·.hasLooseBVar i) || isOwn i ||
      (i ≥ below && !taken.contains (ctx.length - 1 - i))

/-- An assumption `e` as a tree: `expr`, the code it is about, what else it
claims something through, whether it mentions the statement's variables,
whether it is an invariant of this repository's own values, and the
assumptions it stands for, whether it is a predicate of this repository or
a connective over other propositions, and the `body` of a universal quantifier
or an implication. `ctx` binds `below` variables of its
own past the statement's, and `path` holds the predicates being unfolded. -/
partial def assumption (find : Lookup) (taken : List Nat) (ctx : List Expr) (below : Nat) (path : List Name) (e : Expr) :
    StateM Codes Json := do
  let e := skipMData e
  let head := skipMData e.getAppFn
  let args := e.getAppArgs
  if head.isLambda && !args.isEmpty then assumption find taken ctx below path (head.beta args) else
  let under := assumption find taken
  let ours := match head with
    | .const n us => (find n).bind fun (ci, ours) => if ours && endsInProp ci.type then some (n, us, ci) else none
    | _ => none
  let parts : Array Json ← match ours with
    | some (n, us, ci) => if path.contains n then pure #[] else match ci with
      | .defnInfo d => pure #[← under ctx below (n :: path) ((d.value.instantiateLevelParams d.levelParams us).beta args)]
      | .inductInfo i => (fieldsOf find i us args).filterMapM fun (before, d) => do
          let ctx := before ++ ctx
          if isProposition find ctx d == some false then return none
          return some (← under ctx (below + before.length) (n :: path) d)
      | _ => pure #[]
    -- What a denial denies is no part of what it says.
    | none => if head.isConstOf ``Not then pure #[] else args.filterMapM fun a => do
      -- `And`, `Exists`, `match` and the like, whose arguments are propositions.
      let mut a := skipMData a
      let mut ctx := ctx
      let mut bound := 0
      while true do
        let .lam _ d b _ := a | break
        ctx := d :: ctx
        a := skipMData b
        bound := bound + 1
      if a matches .sort _ | .lit _ | .bvar _ then return none
      if isProposition find ctx a != some true then return none
      return some (← under ctx (below + bound) path a)
  let body : List (String × Json) ← match e with
    | .forallE _ d b _ => pure [("body", ← under (d :: ctx) (below + 1) path b)]
    | _ => pure []
  let mut code : NameSet := {}
  for n in e.getUsedConstants do code := (← codeOf find n).foldl NameSet.insert code
  return Json.mkObj <| body ++ [
    ("expr", exprJson (ctx.length - below) below e),
    ("closed", toJson (!(e.hasLooseBVars && (List.range ctx.length).any fun i => i ≥ below && e.hasLooseBVar i))),
    ("predicate", toJson (ours.map fun (n, _, _) => nameJson n)),
    ("value", toJson (ours.isSome && isInvariant find ctx below taken args)),
    ("claims", toJson ((claims find e).map nameJson)),
    ("code", toJson (code.toList.map nameJson)),
    ("parts", .arr parts)]

/-- What the propositions inside `type`, under binders of the types `ctx`,
claim something through, as a library's subtype or `PLift` holds one. -/
partial def claimsWithin (find : Lookup) (ctx : List Expr) (type : Expr) : Array Name :=
  match skipMData type with
  | .forallE _ d b _ | .lam _ d b _ =>
    if isProposition find ctx type == some true then claims find type
    else claimsWithin find ctx d ++ claimsWithin find (d :: ctx) b
  | .letE _ _ v b _ => claimsWithin find ctx (b.instantiate1 v)
  | .proj _ _ e => claimsWithin find ctx e
  | e =>
    if isProposition find ctx e == some true then claims find e
    else e.getAppArgs.flatMap (claimsWithin find ctx)

/-- The constants of `type`, the type of some data under binders of the types
`ctx`, that let its values carry a proof: a predicate it names, what a
proposition within it claims something through, or an inductive of this
repository with a field that is one, wherever its fields' types and type
synonyms lead. -/
partial def proofCarriers (find : Lookup) (ctx : List Expr) (type : Expr) : StateM NameSet (Array Name) := do
  let mut found := claimsWithin find ctx type
  for n in type.getUsedConstants do
    if (← get).contains n then continue
    let some (ci, true) := find n | continue
    modify (·.insert n)
    -- A theorem proves its proposition rather than supposing it, as an
    -- array's length does in its type.
    if ci matches .thmInfo _ then continue
    if endsInProp ci.type then found := found.push n
    match ci with
    | .inductInfo i =>
      for c in i.ctors do
        if let some (ctor, _) := find c then
          let mut t := ctor.type
          let mut ctx := []
          let mut index := 0
          while true do
            let .forallE _ d b _ := skipMData t | break
            if index ≥ i.numParams then
              if isProposition find ctx d != some false then found := found.push c
              else found := found ++ (← proofCarriers find ctx d)
            ctx := d :: ctx
            t := b
            index := index + 1
    | .defnInfo i => if endsInSort i.type then found := found ++ (← proofCarriers find [] i.value)
    | _ => pure ()
  return found

/-- The subterms `statementOf` has read: whether as a claim, and under what
binders where a subterm mentions any. -/
abbrev Seen := Std.HashSet (Expr × Bool × List Expr × List Name)

/-- Collects `Statement` from a theorem's type. It visits every subterm, and
reads through this repository's propositions where the statement claims one,
so an assumption stays visible inside a definition or a structure's field.
`outright` holds while nothing but universal quantifiers and conjunctions
surround `e`. An assumption within an assumption counts too, which can only
ask for more, but notes in `within` the predicates claimed around it, `inside`.
`path` holds the inductive predicates being read, whose own occurrences in
their fields say nothing new. -/
partial def statementOf (find : Lookup) (taken : List Nat) (inside path : List Name) (ctx : List Expr)
    (outright claimed : Bool) (e : Expr) : StateT (Statement × Seen) (StateM Codes) Unit := do
  -- Terms share subterms, so walking one as a tree can take exponential time.
  unless outright do
    let key := (e, claimed, if e.hasLooseBVars then ctx else [], inside)
    if (← get).2.contains key then return
    modify fun (s, seen) => (s, seen.insert key)
  let under := statementOf find taken inside path
  let assume (d : Expr) (fields : List (String × Json)) : StateT (Statement × Seen) (StateM Codes) Unit := do
    let tree ← assumption find taken ctx 0 [] d
    let fields := if outright then fields else ("within", toJson (inside.map nameJson)) :: fields
    modify fun (s, seen) => ({ s with assumes := s.assumes.push (tree.mergeObj (Json.mkObj fields)) }, seen)
  match e with
  | .mdata _ e => under ctx outright claimed e
  | .forallE _ d b _ =>
    match isProposition find ctx d with
    | some false =>
      let carriers := (proofCarriers find ctx d).run' {} |>.run
      unless carriers.isEmpty do assume d [("carries", toJson (carriers.map nameJson))]
    | _ => assume d []
    under (d :: ctx) outright claimed b
  | .lam _ d b _ => under (d :: ctx) false claimed b
  | .letE _ _ v b _ => under ctx outright claimed (b.instantiate1 v)
  | .proj _ _ e => under ctx false claimed e
  | .app .. | .const .. =>
    let head := skipMData e.getAppFn
    let args := e.getAppArgs
    if head.isLambda && !args.isEmpty then
      under ctx outright claimed (head.beta args)
      return
    if head.isConstOf ``And && args.size == 2 then
      for a in args do under ctx outright claimed a
      return
    if outright then
      modify fun (s, seen) => ({ s with concludes := s.concludes.push (exprJson ctx.length 0 e) }, seen)
    -- None says its sides hold.
    if head.isConstOf ``Not || head.isConstOf ``Iff || head.isConstOf ``Or then
      for a in args do under ctx false false a
      return
    if let .const n us := head then
      if let some (ci, true) := find n then
        if claimed && endsInProp ci.type then
          modify fun (s, seen) => ({ s with establishes := s.establishes.push (exprJson ctx.length 0 e) }, seen)
        if isProposition find ctx e != some false && !path.contains n then
          match ci with
          | .defnInfo i =>
            statementOf find taken (if claimed then n :: inside else inside) path ctx false claimed
              ((i.value.instantiateLevelParams i.levelParams us).beta args)
          | .inductInfo i =>
            for (before, d) in fieldsOf find i us args do
              statementOf find taken (if claimed then n :: inside else inside) (n :: path) (before ++ ctx) false claimed d
          | _ => pure ()
    for a in args do under ctx false claimed a
    unless head.isConst || head.isBVar do under ctx false claimed head
  | _ => return

/-- Where a declaration is written: its own first and last lines, or else those of
what its name extends, such as the function whose `match` made `f.match_1`, with
that name. -/
def placeOf (lines : Std.HashMap Name (Nat × Nat)) (n : Name) : Json :=
  match lines[n]? with
  | some (first, last) => toJson [first, last]
  | none => within n.getPrefix
where
  within : Name → Json
    | .anonymous => .null
    | n@(.str p _) | n@(.num p _) => match lines[n]? with
      | some (first, last) => .arr #[toJson first, toJson last, toJson (nameJson n)]
      | none => within p

/-- The modules from outside the arguments, imported as one environment. -/
structure Base where
  kernel : Kernel.Environment
  /-- Each module's imports. -/
  imports : Std.HashMap Name (Array Name)
  /-- Each name's declarations, by module. Lean allows different proofs of the
  same theorem, and `Environment.find?` retains only one of them. -/
  constants : Std.HashMap Name (List (Name × Thunk Used))

def importOutside (imports : Array Name) : IO Environment :=
  importModules (imports.map fun module => { module, importAll := true }) {} (loadExts := false)

def Base.load (imports : Array Name) : IO Base := do
  let env ← importOutside imports
  let data := env.header.moduleNames.zip env.header.moduleData
  let size := data.foldl (fun n (_, m) => n + m.constants.size) 0
  let mut constants := .emptyWithCapacity size
  for (owner, m) in data do
    for n in m.constNames, ci in m.constants do
      constants := constants.insert n ((owner, Thunk.mk fun _ => Used.of owner ci) :: constants.getD n [])
  return {
    kernel := env.toKernelEnv
    imports := data.foldl (init := {}) fun s (owner, m) => s.insert owner (m.imports.map (·.module))
    constants }

/-- The modules of `base` that `roots` reach through imports, themselves included. -/
partial def Base.closure (base : Base) (roots : Array Name) : NameSet :=
  let rec visit (seen : NameSet) (m : Name) : NameSet :=
    if seen.contains m then seen else (base.imports.getD m #[]).foldl visit (seen.insert m)
  roots.foldl visit {}

/-- Audit every safe declaration, even an unused axiom generated by a tactic.
Follow types and bodies into the imported environment (including sorryAx in Init).
Use one worklist per group since different translations reuse names. `safe`
holds each member's safe declarations and what `usesOf` finds of them. Of what
`base` declares, it reads the modules in `outside`, which the members import.
Every group a module joins replays the same imports beside it, so only the one
that has it `first` reads its pinned statements. Returns the axioms it met. -/
unsafe def audit (mods : Std.HashMap Name Replayed)
    (safe : Std.HashMap Name (Task Declarations))
    (members : Array Name) (first : NameSet)
    (base : Base) (outside : NameSet) (allowed roots : NameSet)
    (graph locations : Option IO.FS.Handle) : IO NameSet := do
  let mut used : NameSet := {}
  let mut codes : Codes := {}
  let imported (n : Name) : Option (List (Name × Thunk Used)) :=
    (base.constants[n]?.map (·.filter fun (owner, _) => outside.contains owner)).filter (!·.isEmpty)
  let mut localNames : Std.HashMap Name ConstantInfo := {}
  let mut todo := #[]
  for m in members do
    let some found := safe[m]? | throw <| IO.userError s!"kernel-replay: {m} has no uses"
    for found in found.get do
      localNames := localNames.insert found.info.name found.info
      todo := todo.push (m, found)
  let own := localNames
  let find : Lookup := fun n => match own[n]? with
    | some ci => some (ci, true)
    | none => ((imported n).bind List.head?).map fun (_, found) => (found.get.info, false)
  let mut seen : Std.HashSet Name := {}
  let mut lines : Std.HashMap Name (Std.HashMap Name (Nat × Nat)) := {}
  let mut located : Std.HashSet (Name × Name) := {}
  while let some (owner, found) := todo.back? do
    todo := todo.pop
    let ci := found.info
    let n := ci.name
    if let .axiomInfo ax := ci then
      -- admin/check-bv-lrat checks only the replayed modules' certificates.
      if n == ``sorryAx || !(isStandard n || (isBvAxiom ax && mods.contains owner) || allowed.contains n) then
        throw <| IO.userError s!"kernel-replay: unpermitted axiom {n}"
      used := used.insert n
    if let some out := graph then
      let mut row := found.row.get
      if ci matches .thmInfo _ then if roots.contains n then
        unless mods.contains owner do
          throw <| IO.userError s!"kernel-replay: pinned theorem {n} is from {owner}, which is not an argument"
        if first.contains owner then
          let (((), taken, _), known) := ((takenBy find [] [] true ci.type).run ({}, {})).run codes
          let (((), s, _), known) := ((statementOf find taken.all [] [] [] true true ci.type).run ({}, {})).run known
          codes := known
          let statement := Json.mkObj [("assumes", .arr s.assumes), ("concludes", .arr s.concludes), ("establishes", .arr s.establishes)]
          row := s!"{row.dropEnd 1},{statement.compress}]"
      out.putStrLn row
      if let some locOut := locations then
        let kind := kindOf ci
        if mods.contains owner && ((kind == "theorem" && roots.contains n) || (kind == "axiom" && !isStandard n)) && !located.contains (owner, n) then
          located := located.insert (owner, n)
          unless lines.contains owner do
            let entries : Array (Name × DeclarationRanges) := unsafeCast mods[owner]!.ranges
            lines := lines.insert owner <| entries.foldl (init := {}) fun m (d, r) =>
              m.insert d (r.range.pos.line, r.range.endPos.line)
          let place := placeOf lines[owner]! n
          locOut.putStrLn (Json.arr #[toJson (nameJson owner), toJson (nameJson n), place]).compress
    for d in found.types ++ found.bodies do
      unless seen.contains d do
        seen := seen.insert d
        if let some deps := imported d then
          for (owner, found) in deps do todo := todo.push (owner, found.get)
        else unless localNames.contains d do
          throw <| IO.userError s!"kernel-replay: unknown dependency {d}"
  return used

/-- What `admin/external-kernels` exports of the modules `order` of a group
whose leaves are `leaves`: every declaration of theirs an external kernel can
check, all but unsafe and partial definitions, which no kernel checks, and
axioms, which one checks where a declaration uses one; and as roots for
`leanexport`, those of them no other uses, but constructors and recursors,
which their inductive's export holds, so the export of the roots holds all. -/
def exportRoots (mods : Std.HashMap Name Replayed) (leaves order : Array Name) : Json := Id.run do
  let decls := order.flatMap fun m => mods[m]!.constants.filter fun (_, ci) =>
    match ci with
    | .axiomInfo _ => false
    | .defnInfo i => i.safety == .safe
    | _ => !ci.isUnsafe
  let used := decls.foldl (init := ({} : NameSet)) fun s (_, ci) =>
    ci.getUsedConstantsAsSet.foldl NameSet.insert s
  let roots := decls.filterMap fun (n, ci) => match ci with
    | .ctorInfo _ | .recInfo _ => none
    -- Name.toString skips escaping for macro scopes. leanexport parses
    -- name literals, where even a generated _@ component needs guillemets.
    | _ => if used.contains n then none else some (Name.toStringWithSep "." true n)
  return Json.mkObj [
    ("modules", toJson (leaves.map toString)),
    ("roots", toJson roots),
    ("declarations", toJson (decls.map fun (n, _) => nameJson n))]

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- Optional `--workers=<N>` caps the modules replayed at once (default 4).
  let (workers, args) ← match args with
    | arg :: rest =>
      if arg.startsWith "--workers=" then
        let raw := (arg.drop 10).toString
        match raw.toNat? with
        | some n =>
          if n > 0 then pure (n, rest)
          else throw <| IO.userError s!"kernel-replay: --workers must be positive, got {raw}"
        | none => throw <| IO.userError s!"kernel-replay: invalid --workers value {raw}"
      else pure (4, args)
    | [] => pure (4, [])
  let (skipFile, args) ← match args with
    | arg :: rest =>
      if arg.startsWith "--skip-replay=" then pure (some (arg.drop 14).toString, rest)
      else pure (none, args)
    | [] => pure (none, [])
  let mut skipped : NameSet := {}
  if let some path := skipFile then
    for line in ← IO.FS.lines path do
      let name := line.toName
      unless name.isAnonymous do skipped := skipped.insert name
  let (markersFile, args) := match args with
    | arg :: rest =>
      if arg.startsWith "--markers=" then (some (arg.drop 10).toString, rest)
      else (none, args)
    | [] => (none, [])
  let mut markers : Std.HashMap Name System.FilePath := {}
  if let some path := markersFile then
    for line in ← IO.FS.lines path do
      let [module, marker] := line.splitOn "\t" | throw <| IO.userError s!"kernel-replay: invalid marker {line}"
      markers := markers.insert module.toName marker
  -- The standalone Arm slice admits no partial definitions, including
  -- private helpers in the local models its proof statements depend on.
  let total := args.head? == some "--total"
  let args := if total then args.drop 1 else args
  -- The Lake workspace, `proofs/`, whose own builds are this repository's.
  let root := (← IO.FS.realPath (← IO.currentDir)).toString
  let mode :: args := args | throw <| IO.userError "kernel-replay: missing mode"
  let exportOnly := mode.startsWith "--export-only=" && !total
  let allowed ← if mode.startsWith "--allowed-axioms=" then
    readAllowed (mode.drop 17).toString
  else if exportOnly then pure {} else
    throw <| IO.userError "kernel-replay: expected --allowed-axioms=<file> or --export-only=<dir>"
  let checkUnused := !exportOnly && args.head? == some "--check-unused"
  let args := if checkUnused then args.drop 1 else args
  let (graphs, args) := match args with
    | arg :: rest => if !exportOnly && arg.startsWith "--dependencies=" then
        (some (arg.drop 15).toString, rest)
      else (none, args)
    | [] => (none, [])
  let (rootsFile, args) := match args with
    | arg :: rest => if graphs.isSome && arg.startsWith "--roots=" then
        (some (arg.drop 8).toString, rest)
      else (none, args)
    | [] => (none, [])
  let (required, args) ← match args with
    | arg :: rest => do
      if arg.startsWith "--required-witnesses=" then
        let lines ← IO.FS.lines (arg.drop 21).toString
        pure (lines.foldl (fun s line => s.insert line.toName) ({} : NameSet), rest)
      else pure ({}, args)
    | [] => pure ({}, [])
  let mut roots : NameSet := {}
  if let some path := rootsFile then
    for line in ← IO.FS.lines path do roots := roots.insert line.toName
  let mut unused := if checkUnused then allowed else {}
  -- `@<file>` stands for the modules its lines name, since Windows caps a
  -- command line at 32,767 characters and the proofs' modules take more.
  let mut names : Array Name := #[]
  for arg in args do
    if arg.startsWith "@" then
      for line in ← IO.FS.lines (String.ofList (arg.toList.drop 1)) do
        names := names.push line.toName
    else
      names := names.push arg.toName
  if names.isEmpty || names.any (·.isAnonymous) then
    throw <| IO.userError "usage: kernel-replay [--workers=<N>] [--skip-replay=<file>] [--markers=<file>] [--total] (--allowed-axioms=<file> [--check-unused] [--dependencies=<dir> [--roots=<file>]] [--required-witnesses=<file>] | --export-only=<dir>) (<module> | @<file of modules>)..."
  let mut mods : Std.HashMap Name Replayed := {}
  -- Check each module once, before a name collision can split its importers
  -- into separate replay groups. Even a cached module contributes declarations.
  let mut owners : Std.HashMap Name Name := {}
  for m in names do
    let data ← readModule m
    unless required.isEmpty do
      for (name, _) in data.constants do
        if required.contains name then
          if let some other := owners[name]? then
            throw <| IO.userError s!"kernel-replay: required witness {name} declared by both {other} and {m}"
          owners := owners.insert name m
    if total then
      -- A partial def has an opaque logical body. The compiler's
      -- _unsafe_rec helper is marked partial even for total recursion.
      for (name, ci) in data.constants do
        if let .opaqueInfo _ := ci then
          throw <| IO.userError s!"kernel-replay: opaque or partial definition {name} in {m}"
    mods := mods.insert m data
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
  -- What a declaration uses depends on nothing but the declaration, and finding
  -- it took most of the audit, so its module's groups share it. Share nothing by
  -- a declaration's name, which modules can reuse. The audit waits for all its
  -- members' tasks, so none runs beside a replay.
  let mut safe : Std.HashMap Name (Task Declarations) := {}
  let mut done : NameSet := {}
  let hits := skipped.size
  let mut passed : NameSet := {}
  let mut parts : Array (Array Name × Array Name) := #[]
  -- What modules import from outside the arguments.
  let outsideOf (members : Array Name) : Array Name := Id.run do
    let mut imports : Array Name := #[]
    let mut seen : NameSet := {}
    for m in members do
      for i in mods[m]!.imports do
        unless mods.contains i.module || seen.contains i.module do
          seen := seen.insert i.module
          imports := imports.push i.module
    return imports
  let imports := if exportOnly then #[] else outsideOf names
  -- A module of this repository's own build that is not an argument would
  -- load unchecked here, so the caller's list of modules missed it.
  for i in imports do
    let path ← IO.FS.realPath (← findOLean i)
    if path.toString.startsWith (root ++ "/") && !path.toString.startsWith (root ++ "/.lake/packages/") then
      throw <| IO.userError s!"kernel-replay: {i}, from this build at {path}, is imported but not an argument"
  -- Importing these, and indexing what they declare, took each group longer
  -- than most of its modules took to replay, so the groups share them.
  let shared ← Base.load imports
  for (ls, _) in groups, n in [0:groups.size] do
    let members := postorder mods ls
    let order := members.filter (!done.contains ·)
    done := order.foldl NameSet.insert done
    if exportOnly then
      let dir := (mode.drop 14).toString
      IO.FS.writeFile s!"{dir}/{n}.json" (exportRoots mods ls order).compress
      continue
    for m in order do
      safe := safe.insert m <| Task.spawn fun _ => mods[m]!.constants.filterMap fun (_, ci) =>
        if ci.isUnsafe || ci.isPartial then none else some (Used.of m ci)
    -- A marker stands only on its imports' own. Postorder visits those first, so
    -- erasing a hit propagates to all its importers, including those in later
    -- groups.
    for m in order do
      if skipped.contains m && mods[m]!.imports.any (fun i =>
          mods.contains i.module && !skipped.contains i.module) then
        skipped := skipped.erase m
      if skipped.contains m then passed := passed.insert m
    parts := parts.push (members, order)
  let declared := safe
  let audited ← inParallel workers (Array.range parts.size) fun n => do
    let (members, order) := parts[n]!
    let imports := outsideOf members
    let outside := shared.closure imports
    let graph ← graphs.mapM fun dir => IO.FS.Handle.mk s!"{dir}/{n}.jsonl" .write
    let locations ← graphs.mapM fun dir => IO.FS.Handle.mk s!"{dir}/{n}.locations" .write
    audit mods declared members (order.foldl NameSet.insert {}) shared outside allowed roots graph locations
  for used in audited do unused := used.foldl (fun unused n => unused.erase n) unused
  -- Each module's environment takes from here what the audit found.
  let mut locals : Locals := {}
  for (m, found) in declared do
    for used in found.get do
      locals := locals.insert used.info.name ((m, used) :: locals.getD used.info.name [])
  let index := locals
  -- Another module's imports from outside can declare a name that one of these, or
  -- a local import of its, does too. Apart from the rest, it meets only its own.
  -- Lean generates one equation lemma in each module that needs it, though, so
  -- the same theorem twice is no clash: `replayModule` checks both proofs.
  let mut clashing : NameSet := {}
  let mut apart : NameMap (Array Name) := {}
  for (_, order) in parts do
    for m in order do
      let members := postorder mods #[m]
      let inside := members.foldl NameSet.insert {}
      let imports := outsideOf members
      let moduleOutside := shared.closure imports
      let clashes (l : Name) (outside : Name → Bool) := mods[l]!.constants.any fun (n, ci) =>
        (shared.constants.getD n []).any fun (owner, other) => !outside owner && !sameTheorem ci other.get.info
      let referencesOutside (l : Name) := declared[l]!.get.any fun used =>
        (used.types ++ used.bodies).any fun n =>
          !(locals.getD n []).any (fun (owner, _) => inside.contains owner) &&
            !(shared.constants.getD n []).any (fun (external, _) => moduleOutside.contains external)
      if clashes m (fun _ => false) || referencesOutside m || mods[m]!.imports.any (clashing.contains ·.module) then
        clashing := clashing.insert m
        if members.any (fun l => clashes l moduleOutside.contains || referencesOutside l) then
          apart := apart.insert m imports
  let alone := apart
  -- A marker is valid only with the ordinary shared base.  A colliding
  -- declaration needs an isolated import environment, so force that module
  -- through the kernel again and remove its old marker before replaying it.
  -- The collision walk above includes every local importer of such a module.
  for (m, _) in apart do
    if skipped.contains m then
      skipped := skipped.erase m
      passed := passed.erase m
      if let some marker := markers[m]? then
        try IO.FS.removeFile marker catch _ => pure ()
  let skip := skipped
  let checks := parts.flatMap fun (_, order) =>
    (order.filter (!skip.contains ·)).map fun module =>
      let { imports, weight, .. } := mods[module]!
      { module, weight, needs := (imports.map (·.module)).filter mods.contains, apart := alone.find? module }
  passed ← replayAll workers (checks.qsort (·.weight > ·.weight)) passed fun { module, apart, .. } => do
    let base ← match apart with
      | none => pure shared.kernel
      | some imports => importOutside imports <&> (·.toKernelEnv)
    replayModule mods index base module declared[module]!.get
    if let some marker := markers[module]? then IO.FS.writeFile marker ""
  if skipped.size < hits then
    IO.eprintln s!"kernel-replay: cache hits promoted to replay for uncached local imports: {hits - skipped.size}"
  if done.size != mods.size then
    throw <| IO.userError s!"kernel-replay: replayed {done.size} of {mods.size} modules"
  let left := names.filter (!passed.contains ·)
  unless exportOnly || left.isEmpty do
    IO.eprintln s!"kernel-replay: {left.size} of {mods.size} modules did not pass, or import one that did not"
  unless unused.isEmpty do
    throw <| IO.userError s!"kernel-replay: unused allowed axioms: {unused.toList}"
  return if exportOnly || left.isEmpty then 0 else 1
