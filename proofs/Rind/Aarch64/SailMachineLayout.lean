module
public import Rind.Abi
public import Rind.Aarch64.SailLayout

/-!
# Calls observed on Arm's Sail machine

`SailCall` reads a run through `RindRelated`, so its result fixes every
register. A contract proved on the machine itself may leave the scratch
registers open, so its ABI rule observes the machine. `MachineCall` trusts
Arm's Sail semantics and the loaded words, and names no RindIsa state.
`CallsCall` covers a function that calls others, and does name one.
-/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- A machine and the image it fetches from. -/
structure Running where
  image : Image
  cpu : Machine

/-- `σ` as the state of an ABI rule, which reads nothing else of an ISA.
It has no instructions, so no structured program runs on it. -/
def observe (σ : Type) : ISA where
  State := σ
  Instr := Empty
  Cond := Empty
  exec := nofun
  addrs := nofun
  eval := nofun
  call _ := none
  callAddrs _ := []
  ret _ _ := none
  retAddrs _ := []
  writesSp := nofun
  push := nofun
  pop := nofun
  requires := nofun
  ptrEq _ _ k _ := k ()
  ptrEqDec _ _ k := k ()

/-- `Running` as the state of an ABI rule. -/
abbrev sail : ISA := observe Running

/-- From `c` loaded at the PC, the machine's own run returns to its link. The
entry layout supplies the loaded words. The model trace stays unused, as in
`SailRun`. -/
def MachineRun (c : Object) (s : Running) (_ : List Leak) (u : Running) : Prop :=
  LoadedCode s.image c s.cpu.pc ∧ (∃ pcs, s.image.Runs s.cpu pcs u.cpu) ∧ u.cpu.pc = s.cpu.x 30

/-- A call whose ABI rule observes the machine's own Sail run. -/
abbrev MachineCall (α : Type) := rind.abi.Invocation sail α Object MachineRun

/-- A running machine and the RindIsa state that describes it. -/
structure Described extends Running where
  state : State

/-- As `MachineRun`, for a function that calls others, to an exit that a
RindIsa state describes. `SailRun` fixes that state before the image. A callee
may leave its return address below the stack pointer, so here the exit state
depends on where the code is loaded. -/
def CallsRun (c : Prog isa) (s : Described) (_ : List Leak) (u : Described) : Prop :=
  LoadedCalls s.image c s.cpu.pc ∧ (∃ pcs, s.image.Runs s.cpu pcs u.cpu) ∧
    RindRelated u.state u.cpu ∧ u.cpu.pc = s.cpu.x 30

/-- A call, to a function that calls others, whose ABI rule reads the machine's own Sail run. -/
abbrev CallsCall (α : Type) := rind.abi.Invocation (observe Described) α (Prog isa) CallsRun

/-- The layout of such a call, stated over the states that describe its
machine. The entry supplies the loaded words of `code` and its callees. -/
def callsCall {α : Type} (rust : Aeneas.Std.Result α) (code : Prog isa) (entry : State → Prop)
    (frame : State → State → Prop) (output : State → State → α → Prop) : CallsCall α where
  rust := rust
  code := code
  entry s := LoadedCalls s.image code s.cpu.pc ∧ RindRelated s.state s.cpu ∧
    s.state.vg.syms = s.image.symbols ∧ entry s.state
  frame s u := frame s.state u.state
  output s u := output s.state u.state

/-- AAPCS64's callee-saved state (§6.1.1, §6.1.2) and memory outside
`writable`. x18 belongs to the platform, and x30 is each routine's return
address, which both still hold on return. -/
structure Preserves (writable : Addr → Bool) (a b : Machine) : Prop where
  mem : ∀ p, writable p = false → b.mem p = a.mem p
  sp : b.sp = a.sp
  gpr : ∀ i, 18 ≤ i → i ≤ 30 → b.x i = a.x i
  vector : ∀ i, 8 ≤ i → i < 16 → (b.z i).setWidth 64 = (a.z i).setWidth 64
  dit : b.dit = a.dit

end ArmPilot.Routine
