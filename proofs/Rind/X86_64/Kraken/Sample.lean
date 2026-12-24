module
public import Rind.X86_64.Kraken.Grounded
public import RindIsa.X86_64.Compare

/-!
# One block bound through every part of the contract

It names a static, moves the stack, shifts by CL and reads the static. Its
site puts the static at 64, so the linked text holds the displacements 57
and 44. Broken texts of the byte comparison and of a small caller show what
the checker refuses.
-/

@[expose] public section
namespace Rind.X86_64.Ground.Sample

def items : List Instr :=
  [.leaSym .r11 ⟨"k", 0⟩, .push .rax, .vg (.shiftCl .shl .rax), .pop .rax,
    .rip (.movdqa .xmm0) "k" [1, 2]]

def needs : Needs := { symbols := ["k"], statics := [("k", [1, 2])], stack := true }

theorem runs : (text (.block items)).runs needs [] (.block items) = true := by decide +kernel

/-- Its static at 64, and no other name. -/
def linkage : Linkage := { needs with addr := fun _ => 64 }

private theorem linkable : Linkable linkage (text (.block items)) 0 where
  near {n i size} here a ha := by
    match n with
    | 0 | 4 => cases here; cases ha; decide +kernel
    | 1 | 2 | 3 => cases here; cases ha
    | n + 5 => cases here
  aligned {i size} here a ha := by
    rcases here with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩ <;> cases ha <;> rfl

/-- The text at 0 beside its static at 64. -/
def site : Site needs [] (text (.block items)) where
  program := lay linkage 0 [text (.block items)]
  layout := lay.layout linkage 0 (by decide +kernel) (by decide +kernel)
  addr := linkage.addr
  index := 0
  sits :=
    letI := lay.layout { needs with addr := linkage.addr } 0 (Ts := [text (.block items)]) (by decide +kernel) (by decide +kernel)
    (lay_sits (by decide +kernel) (by decide +kernel) (fun
      | 0, _, h => by cases h; exact linkable
      | _ + 1, _, h => nomatch h) 0 _ rfl).1.toSits
  library := fun _ h => nomatch h

/-- The program the linker writes there. -/
example : site.program =
    [.instr (.regular .W64 .W64 (.lea (g .r11) (rip 57))),
      .instr (.regular .W64 .W64 (.push (.reg (g .rax)))),
      .instr (shiftCl .shl .rax),
      .instr (.regular .W64 .W64 (.pop (.reg (g .rax)))),
      .instr (movdqaRip.ast .xmm0 44),
      .instr (.regular .W64 .W64 .ret)] := by decide +kernel

/-- Kraken runs it from any machine a source state describes. -/
example {Post : State → State → Prop} {s : State} {k : MachineData} (same : Matches s.vg k)
    (link : site.linkage.Holds k.dmem s)
    (proven : ∀ U, ∃ l t, VG.Exec isa (.block items) (fed s U) l t ∧ Post (fed s U) t) :
    ∃ U, Eventually (step1 site.program.toExecutable) (fun out => ∃ t, Post (fed s U) t ∧ Result k t 20 out) ⟨k, 0⟩ :=
  Text.correct runs site same link (leaf rfl) proven

/-- A displacement that reaches elsewhere is not a binding. -/
example : ¬ Linked (span site.program 0) 57 80 := by unfold Linked; decide +kernel

/-- Its shift keeps a proof over VG's traces from standing in for one over `observed`. -/
example : items.all quiet = false := rfl

/-! ## What the checker refuses of a text -/

/-- Whether the byte comparison still runs with its text changed by `f`. -/
def survives (f : Text → Text) : Bool := (f (text Compare.bytes)).runs {} [] Compare.bytes

example : survives id = true := by decide +kernel

/-- Its exit taken when the count is not zero. -/
example : survives (·.map fun | .jcc _ to n => .jcc (.vg .ne) to n | p => p) = false := by decide +kernel

/-- Its back edge past the test at its head. -/
example : survives (fun t => t.set 0 (t.getD 1 (.nop 1)) |>.set 1 (t.getD 0 (.nop 1))) = false := by
  decide +kernel

/-- A step left out, and one too many. -/
example : survives (·.eraseIdx 3) = false := by decide +kernel
example : survives (fun t => t.insertIdx 3 (t.getD 3 (.nop 1))) = false := by decide +kernel

/-- A step between its end and its return. -/
example : survives (fun t => t ++ [t.getD 1 (.nop 1)]) = false := by decide +kernel

/-! ## What it refuses of a call -/

def callee : VG.Prog isa := .block [.vg (.alu .add .rax (.imm 1)), .vg (.alu .add .rax (.imm 2))]

/-- It calls `f` twice, once behind a branch. -/
def caller : VG.Prog isa :=
  .seq (.call "f" callee) (.ite (.vg .e) (.call "f" callee) (.block [.vg (.alu .add .rax (.imm 3))]))

/-- Whether the caller still runs with its text changed by `f` and its library by `g`. -/
def calls (f : Text → Text) (g : Library → Library) (N : Needs := { stack := true }) : Bool :=
  (f (text caller)).runs N (g (library caller)) caller

example : calls id id = true := by decide +kernel
example : (text caller).links { stack := true } (library caller) = true := by decide +kernel

/-- One copy of the function serves both calls. -/
example : (library caller).map Prod.fst = ["f"] := by decide +kernel

/-- No such function, and a call of another name. -/
example : calls id (fun _ => []) = false := by decide +kernel
example : calls id (·.map fun F => ("g", F.2)) = false := by decide +kernel
example : calls (·.map fun | .call _ n => .call "g" n | p => p) (fun L => L ++ L.map fun F => ("g", F.2)) = false := by
  decide +kernel

/-- A function with a step left out, one too many, or another step. -/
example : calls id (·.map fun F => (F.1, F.2.drop 1)) = false := by decide +kernel
example : calls id (·.map fun F => (F.1, F.2 ++ F.2)) = false := by decide +kernel
example : calls id (·.map fun F => (F.1, F.2.reverse)) = false := by decide +kernel

/-- A stack the routine never said it needs. -/
example : calls id id {} = false := by decide +kernel

/-- Texts that share a label or a name cannot be linked together, and
`Kraken.WellFormedLayout` admits no program with a label twice. -/
example : (text Compare.bytes).links {} [("f", text Compare.bytes)] = false := by decide +kernel
example : (text caller).links {} [("f", text callee), ("f", text callee)] = false := by decide +kernel

end Rind.X86_64.Ground.Sample
