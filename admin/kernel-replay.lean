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
the arguments once per group of modules that can share an environment, the
import closure of some modules nothing else imports, whose declarations
share no name (rind's per-target translations share global names). Each
group's modules replay in chunks, in parallel, as many as `lean -j` allows,
which `admin/prove` sizes by memory (`lean --run` ignores
`LEAN_NUM_THREADS`); a chunk adds the declarations it imports from other
chunks without checking them, since their own chunks check them. A chunk that
takes more than a few seconds is named on stderr while it runs.

With `--dependencies=<dir>` the audit streams one declaration graph per
group to <dir>/<n>.jsonl. Only consume it after successful replay. Rows
give the owning module, declaration, kind, the constants its statement (its
type) names, and those only its body does: a theorem's proof, a
definition's value, an inductive's constructors and mutual siblings. Keep
all rows for a name, since imported proofs can differ. With
`--roots=<file>`, one dotted theorem name per line, those theorems' rows end,
in the first group that replays each, with what `statementOf` finds the
statement assumes and concludes. With `--describe=<file>` too, naming
declarations the same way, <dir>/<n>.declarations gives the content of what
their statements and the axioms under their proofs rest on, for the digests
the maintainer signs (`admin/lean_dependencies.py`).

With `--export-only=<dir>` it skips replay and writes `<dir>/<n>.json` for the `n`th
group, for `admin/external-kernels`: the group's leaves, which import every
module it replays, the declarations of those modules an external kernel must
check, and the fewest of them as roots whose export holds the rest.

With `--describe-only=<file>` it checks nothing either, and writes the content
of every declaration of the modules it is given, as `--describe` does, for
`declare_templates` in `admin/lean_dependencies.py`.
-/

open Lean

/-- What the replay reads of one module: its imports, and the declarations of
its most private part, which holds every declaration of the others. -/
structure Replayed where
  imports : Array Import
  constants : Array (Name × ConstantInfo)
  /-- `declRangeExt`'s entries, each a `Name × DeclarationRanges`. -/
  ranges : Array EnvExtensionEntry
  /-- An estimate of the kernel's work, in bytes, which only orders the replay. -/
  weight : Nat
  deriving Inhabited

/-- What `Replayed.weight` counts for a lemma the kernel proves by evaluation. -/
def evaluationWeight := 8000000

/-- Whether the whole of `ci`'s proof is one `of_decide_eq_true`. `decide +kernel`
gives each evaluation such a lemma of its own. -/
def isEvaluation (ci : ConstantInfo) : Bool :=
  if let .thmInfo i := ci then i.value.getAppFn.isConstOf ``of_decide_eq_true else false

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
  -- The proof terms' size, and a charge for each evaluation, which leaves a
  -- term of a few bytes however long the kernel takes over it.
  let mut weight := (last.constants.filter isEvaluation).size * evaluationWeight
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

/-- The most modules in a chunk. Each chunk adds the declarations it imports from
the others, so smaller chunks cost more of that and run more in parallel. -/
def chunkSize := 16

/-- The most weight in a chunk, unless one module alone has more. Simulated from the
aarch64 group's measured chunks, this and `evaluationWeight` keep 4 workers within
30 s of each other. Building a chunk's environment took up to 2 minutes there, so
smaller chunks were slower. -/
def chunkWeight := 320000000

/-- Splits `order`, which lists each module after its imports, into chunks, heaviest
first, so that a long one starts early rather than holding up its group's end. Each
is a run of `order`: were a module replayed apart from the chunk around it, that
chunk would trust it before the declarations it uses. -/
def chunksOf (mods : Std.HashMap Name Replayed) (order : Array Name) : Array (Array Name) := Id.run do
  let mut chunks : Array (Array Name × Nat) := #[]
  let mut chunk := #[]
  let mut total := 0
  for m in order do
    let weight := mods[m]!.weight
    if !chunk.isEmpty && (chunk.size == chunkSize || total + weight > chunkWeight) then
      chunks := chunks.push (chunk, total)
      chunk := #[]
      total := 0
    chunk := chunk.push m
    total := total + weight
  unless chunk.isEmpty do chunks := chunks.push (chunk, total)
  return (chunks.qsort (·.2 > ·.2)).map (·.1)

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

/-- Builds the kernel environment for `chunk` by adding only the constants of
its imported local modules that `newConstants` transitively reference, then
drops the temporary `trusted` map before kernel checking begins. -/
def buildChunkEnv (mods : Std.HashMap Name Replayed) (base : Kernel.Environment)
    (chunk : Array Name) (newConstants : Std.HashMap Name ConstantInfo) : IO Kernel.Environment := do
  let own := chunk.foldl NameSet.insert {}
  let mut trusted : Std.HashMap Name ConstantInfo := {}
  for m in postorder mods (chunk.flatMap fun m => mods[m]!.imports.map (·.module)) do
    unless own.contains m do
      for (n, ci) in mods[m]!.constants do
        trusted := trusted.insert n ci
  let mut roots : Array Name := #[]
  for (_, ci) in newConstants do
    for d in ci.getUsedConstantsAsSet do
      if trusted.contains d then
        roots := roots.push d
    if let .inductInfo i := ci then
      for t in i.all do
        if trusted.contains t then
          roots := roots.push t
  let (_, env, _) ← (roots.forM (trust trusted)).run (base, {})
  return env

/-- Runs `check`, which replays `chunk`, on this thread. Another names the chunk
on stderr after 5 seconds and each time that doubles, until `check` returns, so
a proof the kernel is stuck on doesn't hang in silence. -/
def reporting (chunk : Array Name) (check : IO α) : IO α := do
  let start ← IO.monoMsNow
  let reporter ← IO.asTask (prio := .dedicated) do
    let mut next := 5000
    while !(← IO.checkCanceled) do
      let elapsed := (← IO.monoMsNow) - start
      if elapsed ≥ next then
        IO.eprintln s!"kernel-replay: after {elapsed / 1000} s, still replaying a declaration of one of {chunk}"
        next := 2 * next
      IO.sleep 100
  try check finally IO.cancel reporter

/-- Replays the declarations of `chunk` over `base`, the modules from outside
the arguments, with only the reachable imported local declarations added
unchecked. -/
unsafe def replayChunk (mods : Std.HashMap Name Replayed) (base : Kernel.Environment)
    (chunk : Array Name) : IO Unit := do
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for m in chunk do
    for (n, ci) in mods[m]!.constants do
      newConstants := newConstants.insert n ci
  let env ← buildChunkEnv mods base chunk newConstants
  try
    discard <| reporting chunk (env.replay newConstants)
  catch e =>
    throw <| IO.userError s!"kernel-replay: the kernel rejects a declaration of one of {chunk}: {e}"

/-- The components of `n`, as JSON, so a reader can compare names without
parsing Lean's escapes. -/
def nameJson : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameJson p).push s
  | .num p i => (nameJson p).push i

def isStandard (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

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

/-- The nodes of the expressions read so far, each once, and where each is. -/
structure Nodes where
  seen : Std.HashMap Expr Nat := {}
  ids : Std.HashMap String Nat := {}
  nodes : Array Json := #[]

/-- Adds an expression's nodes, each after those it names by index, and gives
its own. Two expressions the kernel cannot tell apart by more than binder names
or `mdata` give the same nodes, and shared subterms cost one node, since some
terms are exponentially larger as trees. -/
partial def addNodes (e : Expr) : StateM Nodes Nat := do
  let e := skipMData e
  if let some i := (← get).seen[e]? then return i
  let node ← match e with
    | .bvar i => pure #[toJson "b", toJson i]
    | .sort l => pure #[toJson "s", toJson (toString l)]
    | .const n us => pure #[toJson "c", toJson (nameJson n), toJson (us.map toString)]
    | .app f a => pure #[toJson "a", toJson (← addNodes f), toJson (← addNodes a)]
    | .lam _ d b _ => pure #[toJson "l", toJson (← addNodes d), toJson (← addNodes b)]
    | .forallE _ d b _ => pure #[toJson "p", toJson (← addNodes d), toJson (← addNodes b)]
    | .letE _ t v b _ => pure #[toJson "t", toJson (← addNodes t), toJson (← addNodes v), toJson (← addNodes b)]
    | .lit (.natVal n) => pure #[toJson "n", toJson (toString n)]
    | .lit (.strVal s) => pure #[toJson "str", toJson s]
    | .proj n i e => pure #[toJson "j", toJson (nameJson n), toJson i, toJson (← addNodes e)]
    | .mdata .. | .fvar _ | .mvar _ => pure #[toJson "?"]
  let key := (Json.arr node).compress
  modifyGet fun s =>
    let i := s.ids[key]?.getD s.nodes.size
    (i, { seen := s.seen.insert e i, ids := s.ids.insert key i,
          nodes := if i < s.nodes.size then s.nodes else s.nodes.push (.arr node) })

/-- What Lean generates beside an inductive type that nothing in it names: its
eliminators, and a projection for each field, whose name only the constructor's
binder keeps. -/
def besideOf (known : Name → Bool) (find : Lookup) (i : InductiveVal) : List Name :=
  let rec fields : Expr → List Name
    | .forallE n _ b _ => (i.name ++ n) :: fields b
    | _ => []
  let projections := i.ctors.flatMap fun c => ((find c).map fun (ci, _) => fields ci.type).getD []
  (["rec", "casesOn", "recOn", "noConfusion", "noConfusionType", "ctorIdx"].map (Name.str i.name ·) ++ projections).eraseDups.filter known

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

/-- A declaration's kind and all the kernel reads of it but a theorem's proof. -/
def contentOf (ci : ConstantInfo) : Array Json :=
  let (kind, values, facts) : String × List Expr × List Json := match ci with
    | .axiomInfo _ => ("axiom", [], [])
    | .defnInfo d => ("definition", [d.value], [])
    | .thmInfo _ => ("theorem", [], [])
    | .opaqueInfo d => ("opaque", [d.value], [])
    | .quotInfo _ => ("quotient", [], [])
    | .inductInfo i => ("inductive", [], [toJson i.numParams, toJson (i.all.map nameJson), toJson (i.ctors.map nameJson)])
    | .ctorInfo c => ("constructor", [], [toJson (nameJson c.induct), toJson c.cidx, toJson c.numParams])
    | .recInfo r => ("recursor", [], [toJson (r.all.map nameJson), toJson r.k])
  let (terms, s) := ((ci.type :: values).mapM addNodes).run {}
  #[toJson kind, .arr #[toJson (ci.levelParams.map toString), toJson facts, .arr s.nodes, toJson terms]]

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

/-- Audit every safe declaration, even an unused axiom generated by a tactic.
Follow types and bodies into the imported environment (including sorryAx in Init).
Use one worklist per group since different translations reuse names. `safe`
holds each member's safe declarations and what `usesOf` finds of them. -/
unsafe def audit (mods : Std.HashMap Name Replayed)
    (safe : Std.HashMap Name (Task (Array (Name × ConstantInfo × Array Name × Array Name))))
    (members : Array Name)
    (base : Environment) (allowed unused roots described : NameSet) (read : Std.HashSet (Name × Name))
    (graph descriptions : Option IO.FS.Handle) : IO (NameSet × Std.HashSet (Name × Name)) := do
  let mut unused := unused
  let mut read := read
  let mut codes : Codes := {}
  -- Lean allows different proofs of the same theorem, even across imported
  -- and replayed modules. Environment.find? retains only one of them.
  let data := base.header.moduleData
  let size := data.foldl (fun n m => n + m.constants.size) 0
  let mut imported : Std.HashMap Name (List (Name × ConstantInfo)) := .emptyWithCapacity size
  for m in data, owner in base.header.moduleNames do
    for n in m.constNames, ci in m.constants do
      imported := imported.insert n ((owner, ci) :: imported.getD n [])
  let mut localNames : Std.HashMap Name ConstantInfo := {}
  let mut todo := #[]
  for m in members do
    let some found := safe[m]? | throw <| IO.userError s!"kernel-replay: {m} has no uses"
    for (n, ci, types, bodies) in found.get do
      localNames := localNames.insert n ci
      todo := todo.push (m, ci, types, bodies)
  let own := localNames
  let find : Lookup := fun n => match own[n]? with
    | some ci => some (ci, true)
    | none => (imported[n]?.bind List.head?).map fun (_, ci) => (ci, false)
  let mut seen : Std.HashSet Name := {}
  -- Each local declaration's module and uses, for `descriptions`.
  let mut uses : Std.HashMap Name (Array (Name × ConstantInfo × Array Name × Array Name)) := {}
  while let some (owner, ci, types, bodies) := todo.back? do
    todo := todo.pop
    let n := ci.name
    if let .axiomInfo ax := ci then
      -- admin/check-bv-lrat checks only the replayed modules' certificates.
      if n == ``sorryAx || !(isStandard n || (isBvAxiom ax && mods.contains owner) || allowed.contains n) then
        throw <| IO.userError s!"kernel-replay: unpermitted axiom {n}"
      unused := unused.erase n
    if let some out := graph then
      let kind := match ci with
        | .axiomInfo ax => if isBvAxiom ax then "bv_decide" else "axiom"
        | .thmInfo _ => "theorem"
        | _ => "definition"
      let row := #[toJson (nameJson owner), toJson (nameJson n), toJson kind,
        toJson (types.map nameJson), toJson (bodies.map nameJson)]
      let mut row := row
      -- Every group a module joins replays the same imports beside it.
      if kind == "theorem" && roots.contains n && !read.contains (owner, n) then
        read := read.insert (owner, n)
        let (((), taken, _), known) := ((takenBy find [] [] true ci.type).run ({}, {})).run codes
        let (((), s, _), known) := ((statementOf find taken.all [] [] [] true true ci.type).run ({}, {})).run known
        codes := known
        row := row.push (Json.mkObj [("assumes", .arr s.assumes), ("concludes", .arr s.concludes),
          ("establishes", .arr s.establishes)])
      out.putStrLn (Json.arr row).compress
      if descriptions.isSome && own.contains n then
        uses := uses.insert n ((uses.getD n #[]).push (owner, ci, types, bodies))
    for d in types ++ bodies do
      unless seen.contains d do
        seen := seen.insert d
        if let some deps := imported[d]? then
          for (owner, ci) in deps do todo := todo.push (owner, ci, usesOf ci)
        else unless localNames.contains d do
          throw <| IO.userError s!"kernel-replay: unknown dependency {d}"
  if let some out := descriptions then
    -- The walk `Graph.successors` in admin/lean_dependencies.py makes: whether
    -- a statement rests on a declaration, or only a checked proof uses it.
    let mut walk := described.toArray.map (·, true)
    let mut walked : Std.HashSet (Name × Bool) := {}
    let mut written : NameSet := {}
    let mut lines : Std.HashMap Name (Std.HashMap Name (Nat × Nat)) := {}
    while let some (n, stated) := walk.back? do
      walk := walk.pop
      if walked.contains (n, stated) then continue
      walked := walked.insert (n, stated)
      for (owner, ci, types, bodies) in uses.getD n #[] do
        let axiomatic := if let .axiomInfo ax := ci then !isBvAxiom ax else false
        for d in types do walk := walk.push (d, stated || axiomatic)
        for d in bodies do walk := walk.push (d, stated && !(ci matches .thmInfo _))
        unless (stated || axiomatic) && !written.contains n do continue
        written := written.insert n
        let beside := if let .inductInfo i := ci then besideOf uses.contains find i else []
        for d in beside do walk := walk.push (d, true)
        unless lines.contains owner do
          let entries : Array (Name × DeclarationRanges) := unsafeCast mods[owner]!.ranges
          lines := lines.insert owner <| entries.foldl (init := {}) fun m (d, r) =>
            m.insert d (r.range.pos.line, r.range.endPos.line)
        let place := placeOf lines[owner]! n
        out.putStrLn (Json.arr (#[toJson (nameJson owner), toJson (nameJson n), place, toJson (beside.map nameJson)] ++ contentOf ci)).compress
  return (unused, read)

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
  -- Optional `--workers=<N>` caps concurrent chunk tasks in the streaming pool
  -- (default 4) so hundreds of chunk closures are never queued upfront.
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
  -- The standalone Arm slice admits no partial definitions, including
  -- private helpers in the local models its proof statements depend on.
  let total := args.head? == some "--total"
  let args := if total then args.drop 1 else args
  -- The Lake workspace, `proofs/`, whose own builds are this repository's.
  let root := (← IO.FS.realPath (← IO.currentDir)).toString
  let mode :: args := args | throw <| IO.userError "kernel-replay: missing mode"
  if mode.startsWith "--describe-only=" then
    let out ← IO.FS.Handle.mk (mode.drop 16).toString .write
    for m in args do
      for (n, ci) in (← readModule m.toName).constants do
        out.putStrLn (Json.arr (#[toJson #[m], toJson (nameJson n), .null, .arr #[]] ++ contentOf ci)).compress
    return 0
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
  let (describeFile, args) := match args with
    | arg :: rest => if graphs.isSome && arg.startsWith "--describe=" then
        (some (arg.drop 11).toString, rest)
      else (none, args)
    | [] => (none, [])
  let mut roots : NameSet := {}
  if let some path := rootsFile then
    for line in ← IO.FS.lines path do roots := roots.insert line.toName
  let mut described : NameSet := {}
  if let some path := describeFile then
    for line in ← IO.FS.lines path do described := described.insert line.toName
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
    throw <| IO.userError "usage: kernel-replay [--workers=<N>] [--skip-replay=<file>] [--total] (--allowed-axioms=<file> [--check-unused] [--dependencies=<dir> [--roots=<file>] [--describe=<file>]] | --export-only=<dir>) (<module> | @<file of modules>)..."
  let mut mods : Std.HashMap Name Replayed := {}
  for m in names do
    let data ← readModule m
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
  let mut safe : Std.HashMap Name (Task (Array (Name × ConstantInfo × Array Name × Array Name))) := {}
  let mut done : NameSet := {}
  let mut read : Std.HashSet (Name × Name) := {}
  let hits := skipped.size
  let mut failed := false
  for (ls, _) in groups, n in [0:groups.size] do
    let members := postorder mods ls
    let order := members.filter (!done.contains ·)
    done := order.foldl NameSet.insert done
    if exportOnly then
      let dir := (mode.drop 14).toString
      IO.FS.writeFile s!"{dir}/{n}.json" (exportRoots mods ls order).compress
      continue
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
    let graph ← graphs.mapM fun dir => IO.FS.Handle.mk s!"{dir}/{n}.jsonl" .write
    let descriptions ← if describeFile.isNone then pure none else
      graphs.mapM fun dir => IO.FS.Handle.mk s!"{dir}/{n}.declarations" .write
    for m in members do
      unless safe.contains m do
        let constants := mods[m]!.constants
        safe := safe.insert m <| Task.spawn fun _ => constants.filterMap fun (n, ci) =>
          if ci.isUnsafe || ci.isPartial then none else some (n, ci, usesOf ci)
    (unused, read) ← audit mods safe members env allowed unused roots described read graph descriptions
    -- A trusted inductive cannot depend on a declaration still awaiting replay
    -- in its chunk. Postorder visits imports first, so erasing a hit propagates
    -- to all its importers, including those in later groups.
    for m in order do
      if skipped.contains m && mods[m]!.imports.any (fun i =>
          mods.contains i.module && !skipped.contains i.module) then
        skipped := skipped.erase m
    let replayOrder := order.filter (!skipped.contains ·)
    -- A bounded worker pool keeps at most `workers` chunk environments live in
    -- memory at once.
    let chunks := chunksOf mods replayOrder
    let baseKernel := env.toKernelEnv
    let workerCount := min workers chunks.size
    if workerCount <= 1 then
      for chunk in chunks do
        try
          replayChunk mods baseKernel chunk
        catch e =>
          IO.eprintln e
          failed := true
    else
      let nextIdx ← Std.Mutex.new (0 : Nat)
      let mut pool := #[]
      for _ in [0:workerCount] do
        pool := pool.push (← IO.asTask (prio := .dedicated) do
          let mut workerFailed := false
          while true do
            let idx ← nextIdx.atomically do
              let i ← get
              set (i + 1)
              return i
            if h : idx < chunks.size then
              try
                replayChunk mods baseKernel chunks[idx]
              catch e =>
                IO.eprintln e
                workerFailed := true
            else
              break
          return workerFailed)
      for t in pool do
        match t.get with
        | .ok wf => if wf then failed := true
        | .error e =>
          IO.eprintln e
          failed := true
    dropOLeanCache
    env.freeRegions
  if skipped.size < hits then
    IO.eprintln s!"kernel-replay: cache hits promoted to replay for uncached local imports: {hits - skipped.size}"
  if done.size != mods.size then
    throw <| IO.userError s!"kernel-replay: replayed {done.size} of {mods.size} modules"
  unless unused.isEmpty do
    throw <| IO.userError s!"kernel-replay: unused allowed axioms: {unused.toList}"
  return if failed then 1 else 0
