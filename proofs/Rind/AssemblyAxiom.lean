module
public import Rind.Abi
public import Aeneas.Std.Slice
public import RindIsa.Proven
public import Rind.BvAxioms
public import Lean
@[expose] public section

/-!
The generator reads a compiled assembly theorem's functional-correctness
claim and checks that the same program and precondition have a constant-time
proof and an entry-state witness. A binding identifies the call, the memory
reads it represents, and the machine conditions justified by the Rust call
and its ABI. Every condition is accounted for before emitting the wrapper's
proposition.
-/

open Lean Meta Elab Command

namespace Rind.AssemblyAxiom

/-- Substitute one typed machine observation with its Rust representation. -/
structure Read where
  α : Type
  machine : α
  expected : α
  wrapper : α

/-- One part of the entry state that the constant-time claim may treat as public. -/
structure Public where
  α : Type
  observe : α

/-- Machine conditions discharged by the ABI, along with the observations and
length conditions that tie an invocation to the wrapper's arguments. `pub`
lists, in order, the parts of the entry state the constant-time theorem's
public relation must equate, and nothing else: the wrapper's pointers, widths,
stack pointer, and static addresses, never the values behind them. -/
structure Binding where
  entry : List Prop
  frame : List Prop
  reads : List Read
  premises : List Prop
  pub : List Public
  /-- ML-DSA input rows occupy 256 coefficients each. Only one row is returned. -/
  rows : Option Nat := none

/-- Function-valued observations agree only on the borrow, never beyond its end. -/
def coincide (count : Nat) (a b : Nat → Int) : Prop := ∀ i < count, a i = b i

private meta def app (e : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless e.isAppOfArity head arity do
    throwError "expected {head}, got {e}"
  return e.getAppArgs

private meta partial def elems (l : Expr) : MetaM (List Expr) := do
  let l ← withTransparency .default <| whnf l
  if l.isAppOfArity ``List.nil 1 then
    return []
  let args ← app l ``List.cons 3
  return args[1]! :: (← elems args[2]!)

private meta partial def conjuncts (p : Expr) : MetaM (List Expr) := do
  let p := p.consumeMData
  let .const name _ := p.getAppFn | throwError "expected a pre/postcondition structure, got {p}"
  -- A definition that names a structure, such as a postcondition shared by
  -- two routines, stands for that structure's conditions.
  if (getStructureInfo? (← getEnv) name).isNone then
    if let some unfolded ← unfoldDefinition? p then
      return ← conjuncts unfolded
    throwError "expected a pre/postcondition structure, got {p}"
  let .inductInfo info ← getConstInfo name | throwError "expected an inductive structure, got {p}"
  let [ctor] := info.ctors | throwError "expected one constructor for {p}"
  let ctorType ← instantiateForall (← getConstInfo ctor).type p.getAppArgs
  forallTelescope ctorType fun fields _ => do
    let mut leaves := []
    for field in fields do
      let prop ← inferType field
      unless ← isProp prop do
        throwError "expected a proof field, got {prop}"
      -- Keep equivalences as single conditions instead of duplicating both sides.
      if !prop.isAppOf ``Iff && (prop.getAppFn.constName?.bind (getStructureInfo? (← getEnv))).isSome then
        leaves := leaves ++ (← conjuncts prop)
      else
        leaves := leaves ++ [prop]
    return leaves

private meta def same (lhs rhs : Expr) : MetaM Bool :=
  withTransparency .all <| withNewMCtxDepth <| isDefEq lhs rhs

private meta def rewrite (reads : List (Expr × Expr)) (p : Expr) : MetaM Expr :=
  Meta.transform p (skipConstInApp := true) (pre := fun e => do
    let e := e.consumeMData
    for (machine, value) in reads do
      if e.getAppFn == machine.getAppFn && e.getAppNumArgs == machine.getAppNumArgs &&
          (← withTransparency .reducible <| withNewMCtxDepth <| isDefEq e machine) then
        return .done value
    return .continue)

/-- A machine condition may drop only when the binding accounts for its exact
proposition. Every other condition must translate without leaving machine state. -/
private meta def translate (states : Array Expr) (reads : List (Expr × Expr))
    (discharged conditions : List Expr) : MetaM (List Expr) := do
  let mut remaining := discharged
  let mut result := []
  for condition in conditions do
    let mut notDischarged := []
    let mut found := false
    for expected in remaining do
      if !found && (← same expected condition) then
        found := true
      else
        notDischarged := expected :: notDischarged
    remaining := notDischarged.reverse
    unless found do
      let translated ← rewrite reads (← zetaReduce condition)
      if states.any (fun s => translated.containsFVar s.fvarId!) then
        throwError "untranslated machine condition: {condition}"
      result := translated :: result
  unless remaining.isEmpty do
    throwError "machine conditions missing from the proof: {remaining}"
  return result.reverse

/-- The public relation a binding names: each listed observation of the entry
state `s` is equal in both states. -/
private meta def publicRelation (s : Expr) (observations : List Expr) : MetaM Expr := do
  let stateType ← inferType s
  withLocalDeclD `s₂ stateType fun s₂ => do
    let mut equalities := #[]
    for observation in observations do
      if observation.hasAnyFVar (· != s.fvarId!) then
        throwError "public observation {observation} depends on more than the entry state"
      equalities := equalities.push (← mkEq observation (observation.replaceFVar s s₂))
    let body ← match equalities.back? with
      | none => pure (mkConst ``True)
      | some last => equalities.pop.foldrM (fun p q => mkAppM ``And #[p, q]) last
    mkLambdaFVars #[s, s₂] body

private inductive Program where
  | vg (isa program : Expr)
  | sail (program : Expr) (run ct : Name)
  | graph (isa start run ct : Name)

/-- Read the same registry as `rind-asm`, keyed by the callee's full Rust path. -/
private meta def registeredProgram (path : String) : MetaM Program := do
  let mut matching : List Program := []
  if ← same (mkConst ``Rind.X86_64.ChaCha20Ssse3.path) (mkStrLit path) then
    matching := [.graph ``Rind.X86_64.isa ``Rind.X86_64.ChaCha20Ssse3.Label.start
      ``Rind.X86_64.ChaCha20Ssse3.Run ``Rind.X86_64.ChaCha20Ssse3.GraphCT]
  -- The Sail relations live beside ArmPilot, which this module does not
  -- import; elaborating a call fails if they are missing.
  if ← same (mkConst ``Rind.AArch64.BnMulMont.path) (mkStrLit path) then
    matching := .graph ``Rind.AArch64.isa ``Rind.AArch64.BnMulMont.Label.start
      `ArmPilot.Routine.Mont.SailRun `ArmPilot.Routine.Mont.SailCT :: matching
  let exec (isa : Name) (program : Expr) : Program := .vg (mkConst isa) program
  -- An aarch64 program states its execution and leakage on Arm's Sail model.
  let arm (run ct : Name) (program : Expr) : Program := .sail program run ct
  for (registry, ctor, arity, model) in
      [(``Rind.AArch64.proven, ``Rind.AArch64.Proven.mk, 3, arm `ArmPilot.Routine.SailRun `ArmPilot.Routine.SailCT),
       (``Rind.AArch64.provenBlocks, ``Prod.mk, 4, arm `ArmPilot.Routine.SailBlock `ArmPilot.Routine.SailBlockCT),
       (``Rind.X86_64.proven, ``Rind.X86_64.Proven.mk, 5, exec ``Rind.X86_64.isa),
       (``Rind.X86_64.provenBlocks, ``Prod.mk, 4, exec ``Rind.X86_64.isa)] do
    for entry in ← elems (mkConst registry) do
      let fields ← app (← withTransparency .default <| whnf entry) ctor arity
      let first := if ctor == ``Prod.mk then 2 else 0
      if ← same fields[first]! (mkStrLit path) then
        matching := model fields[first + 1]! :: matching
  match matching with
  | [program] => return program
  | [] => throwError "no byte-checked program registered for {path}"
  | _ => throwError "multiple byte-checked programs registered for {path}"

/-- The byte-checked program registered for the x86_64 routine at a Rust path. -/
elab "registered_program% " path:str : term => do
  let .vg _ program ← registeredProgram path.getString
    | throwError "{path.getString} is not a structured program"
  return program

/-- As `registered_program%`, for a function that must run on Arm's Sail model. -/
elab "registered_sail_program% " path:str : term => do
  let .sail program `ArmPilot.Routine.SailRun _ ← registeredProgram path.getString
    | throwError "{path.getString} is not a function on Arm's Sail model"
  return program

/-- As `registered_sail_program%`, for an inline block, which has no RET. -/
elab "registered_sail_block% " path:str : term => do
  let .sail program `ArmPilot.Routine.SailBlock _ ← registeredProgram path.getString
    | throwError "{path.getString} is not an inline block on Arm's Sail model"
  return program

private meta def conjunction (conditions : List Expr) : MetaM Expr := do
  let last :: rest := conditions.reverse | throwError "empty ABI observation"
  rest.foldlM (fun q p => mkAppM ``And #[p, q]) last

/-- Elaborate a closed table entry from the very same operand map used to
check the assembly theorem. Only observations of the initial state constrain
entry. A read of the result must depend on the exit state, and vice versa. -/
elab "assembly_call% " path:str call:ident output:binderIdent layout:term:max : term => do
  let binding ← Term.elabTerm layout none
  Term.synthesizeSyntheticMVarsNoPostponing
  let binding ← instantiateMVars binding
  let (isa, code, run) ← match ← registeredProgram path.getString with
    | .vg isa program => pure (isa, program, mkApp (mkConst ``VG.Exec) isa)
    | .sail program run _ => pure (mkConst ``Rind.AArch64.isa, program, mkConst run)
    | .graph isa label run _ => do
      let start ← mkAppM ``some #[mkConst label]
      pure (mkConst isa, start, mkConst run)
  let callee ← Term.elabTerm call none
  forallTelescope (← inferType callee) fun args result => do
    let α := (← app result ``Aeneas.Std.Result 1)[0]!
    let mapping := mkAppN binding args
    forallTelescope (← inferType mapping) fun states _ => do
      let #[s, u, r] := states | throwError "expected an entry, exit and result"
      let fields ← withTransparency .default <| whnf (mkAppN mapping states)
      let #[entry, frame, reads, _, _, rows] ← app fields ``Binding.mk 6
        | throwError "expected an assembly binding"
      let mut inputs ← elems entry
      let mut outputs := []
      let returned ← if α.isAppOfArity ``Prod 2 then mkAppM ``Prod.snd #[r] else pure r
      if (← inferType returned).isAppOf ``Aeneas.Std.Slice then
        let `(binderIdent| $id:ident) := output | throwError "missing output slice"
        let some arg ← args.findM? (fun a => do return (← a.fvarId!.getDecl).userName == id.getId)
          | throwError "unknown output slice"
        outputs := [← mkEq (← mkAppM ``Aeneas.Std.Slice.length #[returned]) (← mkAppM ``Aeneas.Std.Slice.length #[arg])]
      for read in ← elems reads do
        let #[ty, machine, expected, wrapper] ← app (← withTransparency .default <| whnf read) ``Read.mk 4
          | throwError "expected a read binding"
        unless ← same machine expected do throwError "machine observation changed: {machine} is not {expected}"
        let machine ← Core.betaReduce (← zetaReduce machine)
        let wrapper ← Core.betaReduce (← zetaReduce wrapper)
        let exit := machine.containsFVar u.fvarId!
        unless exit == wrapper.containsFVar r.fvarId! do throwError "unpaired result read"
        let condition ← if ty.isForall then do
          let #[_, n] ← app (← whnf rows) ``Option.some 2 | throwError "unbounded coefficient read"
          let count ← if exit then pure (mkNatLit 256) else mkAppM ``Nat.mul #[mkNatLit 256, n]
          mkAppM ``coincide #[count, machine, wrapper]
        else mkEq machine wrapper
        if exit then outputs := outputs ++ [condition] else inputs := inputs ++ [condition]
      let entry ← mkLambdaFVars #[s] (← conjunction inputs)
      let frame ← mkLambdaFVars #[s, u] (← conjunction (← elems frame))
      let output ← mkLambdaFVars #[s, u, r] (← conjunction outputs)
      let invocation := mkAppN (mkConst ``rind.abi.Invocation.mk)
        #[isa, α, ← inferType code, run, mkAppN callee args, code, entry, frame, output]
      mkLambdaFVars args invocation

private meta def proposition (source call : Name) (outputName : Option Name) (path : String)
    (binding : Expr) : MetaM Expr := do
  let registered ← registeredProgram path
  let .thmInfo info ← getConstInfo source | throwError "expected a checked theorem, got {source}"
  -- Sail lifts rest on `bv_decide` certificates, which replay checks.
  let env := (← getEnv).setExporting false
  unless (← collectAxioms source).all fun a =>
      #[``propext, ``Classical.choice, ``Quot.sound].contains a || rind.isBvAxiom env a do
    throwError "{source} has an axiom beyond Lean's standard three and bv_decide's"
  let #[functional, supporting] ← app info.type ``And 2
    | throwError "expected a functional proof for {source}"
  unless supporting.isAppOfArity ``And 2 do
    throwError "{source} has no separate constant-time proof and entry-state witness"
  let #[constantTime, witness] ← app supporting ``And 2
    | throwError "expected a constant-time proof and entry-state witness for {source}"
  forallTelescope functional fun preArgs existsTrace => do
    let #[s, hpre] := preArgs | throwError "expected an entry state and its precondition"
    let precondition ← mkLambdaFVars #[s] (← inferType hpre)
    unless ← same witness (← mkAppM ``Exists #[precondition]) do
      throwError "{source} does not witness its functional precondition"
    let trace := (← app existsTrace ``Exists 2)[1]!
    lambdaTelescope trace fun traceArgs existsState => do
      let #[trace] := traceArgs | throwError "expected the execution trace"
      let exit := (← app existsState ``Exists 2)[1]!
      lambdaTelescope exit fun exitArgs happens => do
        let #[s'] := exitArgs | throwError "expected the exit state"
        let #[execution, post] ← app happens ``And 2 | throwError "expected execution and postcondition"
        let expected ← match registered with
          | .vg isa program => pure (mkAppN (mkConst ``VG.Exec) #[isa, program, s, trace, s'])
          | .sail program run _ => pure (mkAppN (mkConst run) #[program, s, trace, s'])
          | .graph _ label run _ => do
            let start ← mkAppM ``some #[mkConst label]
            pure (mkAppN (mkConst run) #[start, s, trace, s'])
        unless ← same execution expected do
          throwError "{source} proves a different machine execution than the byte-checked program for {path}"
        let (ctPre, ctPub) ← match registered with
          | .vg isa program => do
            let #[ctIsa, ctPre, ctPub, ctProgram] ← app constantTime ``VG.ConstantTime 4
              | throwError "expected a constant-time proof for {source}"
            unless (← same ctIsa isa) && (← same ctProgram program) do
              throwError "{source}'s constant-time claim uses a different machine execution or precondition"
            pure (ctPre, ctPub)
          | .sail program _ ct => do
            let #[ctProgram, ctPre, ctPub] ← app constantTime ct 3
              | throwError "expected a Sail constant-time proof for {source}"
            unless ← same ctProgram program do
              throwError "{source}'s constant-time claim uses a different machine execution or precondition"
            pure (ctPre, ctPub)
          | .graph _ _ _ ct => do
            let #[ctPre, ctPub] ← app constantTime ct 2
              | throwError "expected a graph constant-time proof for {source}"
            pure (ctPre, ctPub)
        unless ← same ctPre precondition do
          throwError "{source}'s constant-time claim uses a different machine execution or precondition"
        let pre ← conjuncts (← inferType hpre)
        let post ← conjuncts post
        forallTelescope (← getConstInfo call).type fun args result => do
          let resultType := (← app result ``Aeneas.Std.Result 1)[0]!
          let (output, paired) ← match outputName with
            | some name => do
              let some arg ← args.findM? (fun arg => do return (← arg.fvarId!.getDecl).userName == name)
                | throwError "missing mutable output {name} for {source}"
              let outputType ← inferType arg
              -- A wrapper that also returns a value of its own returns it first,
              -- paired with the mutable output.
              let paired ← if ← same outputType resultType then pure false
                else if resultType.isAppOfArity ``Prod 2 && (← same outputType resultType.appArg!) then pure true
                else throwError "mutable output {name} has a different type than the result for {source}"
              pure (some arg, paired)
            | none => do
              unless (← same resultType (mkConst ``Aeneas.Std.U8)) ||
                  (← same resultType (mkConst ``Aeneas.Std.Usize)) do
                throwError "expected a scalar return for {source}"
              pure (none, false)
          withLocalDeclD `r resultType fun r => do
            let returned ← if paired then mkAppM ``Prod.snd #[r] else pure r
            let mapping ← withTransparency .default <| whnf
              (mkAppN binding (args ++ #[s, s', r]))
            let #[entry, frame, reads, premises, pub, _] ← app mapping ``Binding.mk 6
              | throwError "expected a wrapper binding"
            let observations ← (← elems pub).mapM fun observation => do
              let observation ← withTransparency .default <| whnf observation
              let #[_, value] ← app observation ``Public.mk 2 | throwError "expected a public observation"
              -- Registers come from operand records over the wrapper's
              -- arguments. Reduce them to the entry state alone.
              withTransparency .default <| Meta.reduce (← zetaReduce value)
            -- A relation that equates less, or more, than the binding's
            -- observations would weaken the constant-time claim.
            unless ← same ctPub (← publicRelation s observations) do
              throwError "{source}'s constant-time claim uses a different public relation than the binding"
            let reads ← (← elems reads).mapM fun read => do
              let read ← withTransparency .default <| whnf read
              let #[_, machine, expected, wrapper] ← app read ``Read.mk 4 | throwError "expected a read binding"
              unless ← withTransparency .all <| isDefEq machine expected do
                throwError "machine observation changed: {machine} is not {expected}"
              return ((← Core.betaReduce (← zetaReduce machine)).consumeMData, ← Core.betaReduce (← zetaReduce wrapper))
            let pre ← translate #[s, s', r] reads (← elems entry) pre
            let post ← translate #[s, s'] reads (← elems frame) post
            let premises ← elems premises
            -- Arrays carry their length in the result type.
            let slice ← match output with
              | some output => do
                pure (if (← inferType output).isAppOf ``Aeneas.Std.Slice then some output else none)
              | none => pure none
            let post : List Expr ← if let some output := slice then do
              let length ← mkAppM ``Aeneas.Std.Slice.length #[output]
              let resultLength ← mkAppM ``Aeneas.Std.Slice.length #[returned]
              pure ((← mkEq resultLength length) :: post)
            else
              pure post
            let conclusion :: rest := post.reverse
              | throwError "no result condition for {source}"
            let fullPost ← rest.foldlM (fun q p => mkAppM ``And #[p, q]) conclusion
            let fullPost ← mkLambdaFVars #[r] fullPost
            let call ← withTransparency .default <| whnf (mkAppN (mkConst call) args)
            let goal ← mkAppM ``Aeneas.Std.WP.spec #[call, fullPost]
            mkForallFVars args (← mkArrowN (premises ++ pre).toArray goal)

declare_syntax_cat wrapper_proof
syntax " := " term : wrapper_proof

/-- Render the generated declaration. `admin/prove` compares its bytes with
the checked-in file after the proof build, including after a cache hit. -/
elab "#assembly_axiom" out:str imports:str declared:str path:str source:ident call:ident
    output:binderIdent binding:term proof:(wrapper_proof)? : command => do
  -- A named mutable output supplies the result length. A scalar return
  -- comes directly from the block's output register.
  let outputName := match output with
    | `(binderIdent| $id:ident) => some id.getId
    | _ => none
  let type ← liftTermElabM do
    let layout ← Term.elabTerm binding none
    Term.synthesizeSyntheticMVarsNoPostponing
    proposition source.getId call.getId outputName path.getString (← instantiateMVars layout)
  unless !type.hasFVar && !type.hasMVar do
    throwError "unbound locals in generated proposition for {source}"
  let rendered ← liftTermElabM <| withOptions
    (fun o => o.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true
      |>.setBool `pp.coercions.types true |>.set `pp.width (100 : Nat)) (ppExpr type)
  -- The pretty printer may omit information that elaboration cannot recover.
  -- Check the emitted type in the same environment before writing it.
  liftTermElabM do
    let .ok parsedSyntax ← pure (Parser.runParserCategory (← getEnv) `term (toString rendered))
      | throwError "cannot parse the generated proposition for {source}"
    let parsed ← Term.elabTermEnsuringType parsedSyntax (some (.sort .zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    unless ← same type (← instantiateMVars parsed) do
      throwError "the emitted proposition changed for {source}"
  let (kind, body) ← match proof with
    | none => pure ("axiom ", "")
    | some body => do
      let `(wrapper_proof| := $term:term) := body | throwUnsupportedSyntax
      let some text := term.raw.reprint | throwError "cannot render the proof for {source}"
      liftTermElabM do
        let value ← Term.elabTermEnsuringType term (some type)
        Term.synthesizeSyntheticMVarsNoPostponing
        if (← instantiateMVars value).hasMVar then throwError "incomplete proof for {source}"
      pure ("theorem ", " :=\n  " ++ text.trimAscii.toString)
  liftIO <| IO.FS.writeFile out.getString (
    "module\n-- Generated by admin/prove from the Lean assembly theorem " ++ source.getId.toString ++ ".\n" ++
    "public import " ++ imports.getString ++ "\n@[expose] public section\n\n" ++
    kind ++ declared.getString ++ " :\n  " ++ (toString rendered).replace "\n" "\n  " ++ body ++ "\n")

end Rind.AssemblyAxiom
