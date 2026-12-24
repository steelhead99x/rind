import Lean

/-!
Audits the compiled `.olean` files of the modules named on the command line,
or one per line in the file an `@<file>` argument names, for every construct
that makes compiled code run something the kernel did not check, or that the
kernel never checks, against `admin/tcb-allowlist` (the first argument), which
`admin/ledger` checks the sources against too:

- `@[implemented_by]`, `@[extern]`, `@[csimp]`, `@[init]`, `@[builtin_init]`,
  and `@[export]` entries, read from each module's serialized
  `ModuleData.entries` across all its `.olean*` parts, without importing it, so
  no module initializer or extension callback runs;
- `unsafe` and `partial` declarations, by each constant's kernel kind (a
  partial definition has an opaque owner, while a total recursive definition
  has a kernel-checked definition even though both generate `_unsafe_rec`);
- any reference to `Lean.trustCompiler`, and any `native_decide` axiom, which
  are never allowed.

Each pinned `@[implemented_by]` that names a theorem must have that theorem,
in the same module, state exactly `@decl = @replacement`; the kernel replay
checks its proof. Any construct the allowlist does not pin for the module's
file fails the run. `debug.skipKernelTC` leaves no trace in `ModuleData`, so
`admin/ledger` bans it in the sources and kernel replay rejects what it adds.
-/

open Lean

structure Pin where
  kind : String
  decl : String
  theorem? : Option Name

/-- Where `admin/tcb-allowlist` names a module's source. -/
def fileOf (m : Name) : String :=
  let path := "/".intercalate (m.components.map (·.toString (escape := false)))
  if [`VerifiedGarbage, `VgOwned, `RindIsa, `AvxIfma, `Cosim, `ArmPilot].contains m.getRoot then
    s!"proofs/verified-garbage/{path}.lean"
  else if [`Curve25519Dalek, `ForHumans, `Proofs].contains m.getRoot then
    s!"proofs/curve25519-dalek/{path}.lean"
  else if m.getRoot == `EllipticCurve then s!"proofs/elliptic-curve/{path}.lean"
  else s!"proofs/{path}.lean"

def userName (n : Name) : Name := (privateToUserName? n).getD n

def parsePins (text : String) : Except String (Std.HashMap String (Array Pin)) := do
  let vgProof := "proofs/verified-garbage/VerifiedGarbage/Proof/"
  let mut pins : Std.HashMap String (Array Pin) := {}
  for line in text.splitOn "\n" do
    let mut words := ((line.splitOn "#")[0]!).splitToList Char.isWhitespace |>.filter (· ≠ "")
    if words.head? == some "source" || words.head? == some "compiled" then
      let [tag, kind, file, _] := words | throw s!"olean-audit: cannot read allowlist line {line}"
      unless (kind == "unsafe" || kind == "partial") && file.startsWith vgProof do
        throw s!"olean-audit: only VG proof helpers (unsafe or partial) may have separate pins: {line}"
      if tag == "source" then continue
      words := words.drop 1
    match words with
    | [] => pure ()
    | kind :: _ =>
      unless ["implemented_by", "csimp", "unsafe", "partial", "init"].contains kind do
        throw s!"olean-audit: unknown kind in allowlist line {line}"
      match words with
      | [_, file, decl] =>
        if kind == "implemented_by" && !file.startsWith vgProof then
          throw s!"olean-audit: {decl} in {file} needs an equality theorem"
        if kind == "init" && file != "proofs/Rind/HypothesisWitness.lean" then
          throw s!"olean-audit: {file} permits no initializer"
        if kind == "unsafe" && file.startsWith "proofs/Rind/" then
          throw s!"olean-audit: {file} permits no unsafe declaration"
        pins := pins.alter file (·.getD #[] |>.push ⟨kind, decl, none⟩ |> some)
      | ["implemented_by", file, decl, thm] =>
        pins := pins.alter file (·.getD #[] |>.push ⟨kind, decl, some thm.toName⟩ |> some)
      | _ => throw s!"olean-audit: cannot read allowlist line {line}"
  return pins

/-- Read the serialized data directly, without running initializers or loading extensions. -/
unsafe def readModule (module : Name) : IO (Array ModuleData) := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"olean-audit: {module} has no .olean at {mFile}"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  let some (first, _) := parts[0]? | throw <| IO.userError s!"olean-audit: cannot read {module}"
  if first.isModule && parts.size != 3 then
    throw <| IO.userError s!"olean-audit: {module} has no .olean.private beside {mFile}"
  -- A file that stopped using `module` can have stale sidecars.
  return if first.isModule then parts.map Prod.fst else #[first]

abbrev Constants := Std.HashMap Name ConstantInfo

/-- Lean.Meta.Constructions.CtorIdx implements the inductive's case split
with a read of the runtime constructor tag. Check the actual implementation. -/
def ctorImpl (cs : Constants) (decl target : Name) : Bool := Id.run do
  let .str ind "ctorIdx" := decl | return false
  let some (.inductInfo i) := cs[ind]? | return false
  let some (.defnInfo d) := cs[decl]? | return false
  let some (.defnInfo v) := cs[target]? | return false
  unless i.numCtors != 1 && !i.isUnsafe && target == decl.str "_impl" &&
      d.safety == .safe && v.safety == .unsafe && d.type == v.type do return false
  let rec body : Expr → Expr
    | .lam _ _ b _ => body b
    | e => e
  -- mkCtorIdx applies casesOn to the parameters, motive, indices, input
  -- and one literal branch per constructor, in tag order.
  let cases := body d.value
  let args := cases.getAppArgs
  let first := i.numParams + i.numIndices + 2
  unless cases.getAppFn.isConstOf (mkCasesOnName ind) && args.size == first + i.numCtors &&
      args[first - 1]? == some (.bvar 0) do return false
  for alt in args[first:], tag in [:i.numCtors] do
    unless body alt == mkRawNatLit tag do return false
  return body v.value matches .app (.app (.const ``getObjTagNat _) _) (.bvar 0)

/-- An unsafe term generates a safe opaque wrapper implemented by its
unsafe helper. The helper itself must have an exact compiled pin. -/
def unsafeWrapper (cs : Constants) (decl target : Name) : Bool := Id.run do
  let .str p s := decl | return false
  let .str q t := target | return false
  let some (.opaqueInfo d) := cs[decl]? | return false
  let some (.defnInfo v) := cs[target]? | return false
  return p == q && s.startsWith "unsafe_impl_" && t.startsWith "unsafe_" &&
    !d.isUnsafe && v.safety == .unsafe && d.type == v.type

/-- `bv_decide` also uses `Lean.ofReduceBool`. Only the native decision
tactics introduce these auxiliary axioms. -/
def nativeAxiom (ci : ConstantInfo) : Bool := Id.run do
  let .axiomInfo _ := ci | return false
  let .str (.str (.str _ "_native") tactic) ax := ci.name | return false
  return (tactic == "native_decide" || tactic == "decide") && ax.startsWith "ax_"

/-- Inspect every part's entries. Use the full private definitions for
ownership and equality, as public parts can contain opaque projections. -/
unsafe def findings (parts : Array ModuleData) (cs : Constants) :
    Array (String × Name × Name) × Array String := Id.run do
  let mut out := #[]
  let mut banned := #[]
  let mut ctorImpls : NameSet := {}
  for d in parts do
    for (ext, es) in d.entries do
      -- ModuleData erases the entry type. Each registered extension name
      -- below fixes that type in the same toolchain that wrote the module.
      if ext == Compiler.implementedByAttr.ext.name then
        for (decl, target) in (unsafeCast es : Array (Name × Name)) do
          if ctorImpl cs decl target then
            ctorImpls := ctorImpls.insert target
          else unless unsafeWrapper cs decl target do
            out := out.push ("implemented_by", decl, target)
      else if ext == Compiler.CSimp.ext.ext.name then
        for e in (unsafeCast es : Array (ScopedEnvExtension.Entry Compiler.CSimp.Entry)) do
          let e := match e with | .global e => e | .scoped _ e => e
          out := out.push ("csimp", e.thmName, .anonymous)
      else if ext == externAttr.ext.name then
        for (decl, _) in (unsafeCast es : Array (Name × ExternAttrData)) do
          out := out.push ("extern", decl, .anonymous)
      else
        for (kind, attr) in [("init", regularInitAttr), ("builtin_init", builtinInitAttr), ("export", exportAttr)] do
          if ext == attr.ext.name then
            for (decl, _) in (unsafeCast es : Array (Name × Name)) do
              out := out.push (kind, decl, .anonymous)
  -- Lean.AddDecl exports a hidden partial definition as an unsafe axiom.
  -- Classify each name once, using its most complete representation.
  for (_, ci) in cs do
    -- The compiler looks up this name even for a safe declaration. Only
    -- Lean's partial recursion auxiliaries below may occupy it.
    let owner := Compiler.isUnsafeRecName? ci.name
    if owner.isSome && !ci.isPartial then
      banned := banned.push s!"{userName ci.name} is reserved for Lean's recursion helpers"
    else if ci.isUnsafe && !ctorImpls.contains ci.name then
      out := out.push ("unsafe", ci.name, .anonymous)
    if let .defnInfo v := ci then
      if v.safety == .partial then
        -- Lean.Elab.addAndCompilePartialRec generates these for both
        -- total recursion and partial definitions. Only the latter has
        -- an opaque logical declaration (addAndCompilePartial).
        match owner with
        | some n =>
          match cs[n]? with
          | some (.defnInfo f) =>
            unless f.safety == .safe && f.type == v.type do
              out := out.push ("partial", v.name, .anonymous)
          | some (.opaqueInfo f) =>
            out := out.push ("partial", if f.type == v.type then n else v.name, .anonymous)
          | _ => out := out.push ("partial", v.name, .anonymous)
        | none => out := out.push ("partial", v.name, .anonymous)
    if nativeAxiom ci then
      banned := banned.push s!"{userName ci.name} is a native decision axiom"
    for c in ci.getUsedConstantsAsSet do
      if c == `Lean.trustCompiler then
        banned := banned.push s!"{userName ci.name} uses {c}"
  return (out.toList.eraseDups.toArray, banned)

def moduleArgs (args : List String) : IO (Array Name) := do
  let mut mods := #[]
  for a in args do
    if a.startsWith "@" then
      for l in (← IO.FS.lines (a.drop 1).toString) do
        if l.trimAscii.toString != "" then mods := mods.push l.trimAscii.toString.toName
    else mods := mods.push a.toName
  return mods

unsafe def main (args : List String) : IO UInt32 := do
  let allow :: rest := args | throw <| IO.userError "usage: olean-audit <allowlist> <module | @file>..."
  let pins ← IO.ofExcept (parsePins (← IO.FS.readFile allow))
  initSearchPath (← findSysroot)
  let mut errors := #[]
  let mut count := 0
  let executable := rest.head? == some "--executable"
  let modules ← moduleArgs (if executable then rest.drop 1 else rest)
  if modules.isEmpty then throw <| IO.userError "olean-audit: no modules"
  for m in modules do
    let parts ← readModule m
    let cs : Constants := parts.foldl (fun acc d =>
      d.constants.foldl (fun s ci => s.insert ci.name ci) acc) {}
    let file := fileOf m
    let mine := pins.getD file #[]
    let (found, banned) := findings parts cs
    errors := errors ++ banned.map (s!"{m}: " ++ ·)
    for pin in mine do
      unless found.any (fun (kind, decl, _) => pin.kind == kind && pin.decl == (userName decl).toString) do
        errors := errors.push s!"{m}: stale {pin.kind} pin {pin.decl} in admin/tcb-allowlist"
    for (kind, decl, target) in found do
      count := count + 1
      match mine.find? (fun p => p.kind == kind && p.decl == (userName decl).toString) with
      | none => errors := errors.push s!"{m}: {kind} {userName decl} is not pinned for {file} in admin/tcb-allowlist"
      | some p =>
        -- The proof job may load tactics that register elaboration state or
        -- run compiled helpers. None of those exceptions apply to executables.
        if executable && (kind == "init" || kind == "unsafe" ||
            kind == "implemented_by" && p.theorem?.isNone ||
            kind == "partial") then
          errors := errors.push s!"{m}: proof-only {kind} {decl} in an executable"
        let some thm := p.theorem? | continue
        let ok := match cs[thm]? with
          | some (.thmInfo v) => match v.type.eq? with
            | some (_, lhs, rhs) =>
              -- The equation must hold uniformly, including at non-Prop universes.
              let levels := v.levelParams.map mkLevelParam
              lhs == mkConst decl levels && rhs == mkConst target levels
            | none => false
          | _ => false
        unless ok do
          errors := errors.push s!"{m}: {thm} is not a theorem in {m} stating @{decl} = @{target} at all universes, which its @[implemented_by] needs"
  if errors.isEmpty then
    IO.println s!"olean-audit: {modules.size} modules, {count} pinned constructs, none unpinned"
    return 0
  for e in errors do IO.eprintln e
  IO.eprintln s!"olean-audit: {errors.size} unpinned or unproven compiler overrides or unchecked declarations"
  return 1
