module
public import Cosim.VgLayout
public import Rind.Aarch64.SailMachineLayout
public import Rind.CallDesc
@[expose] public section

/-!
# How Rust calls VG's aarch64 functions

**Trusted.** `Rind.CallDesc` says what one Rust call passes, may change and
returns. This file says what that means for Arm's Sail machine when the code
calls other functions, uses the stack and reads static tables. It names no
state of VG's instruction model.

`Emission.listing` gives each function's words and relocations, which
`admin/linked-words` compares with rind's own release link.
`Rind.Aarch64.VgWitness` proves that every call the ABI rules admit has a
machine that can enter it, and a result.
-/

namespace ArmPilot.Routine
open VG VG.AArch64 rind.abi

/-- A VG function as the release build emits it: hot words, RET, then the arms laid out after it. -/
def vgObject (c : Prog isa) : Object :=
  ⟨(Linked.Emission.listing c).map fun l => (l.words.toList, l.relocs)⟩

/-- `c` at `p`, and each function it calls, directly or through another, at its symbol. -/
structure LoadedVg (im : Image) (c : Prog isa) (p : Addr) : Prop extends LinkedCode im (vgObject c) p where
  callee : ∀ x ∈ c.calls, LinkedCode im (vgObject x.2) (im.symbols x.1)

/-- As `MachineRun`, for a function that calls others. -/
def VgRun (c : Prog isa) (s : Running) (_ : List Leak) (u : Running) : Prop :=
  LoadedVg s.image c s.cpu.pc ∧ (∃ pcs, s.image.Runs s.cpu pcs u.cpu) ∧ u.cpu.pc = s.cpu.x 30

/-- A call to a VG function whose ABI rule observes the machine's own Sail run. -/
abbrev VgCall (α : Type) := rind.abi.Invocation sail α (Prog isa) VgRun

def Machine.gpr (a : Machine) (r : Reg) : Addr := a.x r.index

/-- The tables that the instructions of `c`, and of the functions it calls, name. -/
def vgTables (c : Prog isa) : List (String × List (BitVec 64)) :=
  printer.codeTables c ++ c.calls.flatMap fun x => printer.codeTables x.2

/-- One table, as the immutable `static` of 64-byte alignment that the emitter declares. -/
def vgStatic (ws : List (BitVec 64)) : Arg := .ref (ws.flatMap BitVec.toLEBytes) 64

variable {α β : Type} [Layout β]

/-- What holds when `code` starts. `statics` are the tables that it only names by address.
Rust's objects, the tables and the stack do not wrap around the address space. -/
structure VgEntry (code : Prog isa) (statics : List (String × List (BitVec 64))) (d : Operands Reg β)
    (s : Running) : Prop extends LoadedVg s.image code s.cpu.pc, d.Passed (Machine.gpr s.cpu) s.cpu.sp s.cpu.mem where
  aligned : s.cpu.sp.toNat % 16 = 0
  room : d.stack ≤ s.cpu.sp.toNat
  whole : ∀ r ∈ refs d.args (Machine.gpr s.cpu) ++ refMuts d.args (Machine.gpr s.cpu),
    r.base.toNat + r.len ≤ 2 ^ 64
  static : ∀ t ∈ statics ++ vgTables code, (vgStatic t.2).At s.cpu.mem (s.image.symbols t.1) ∧
    (s.image.symbols t.1).toNat + 8 * t.2.length ≤ 2 ^ 64 ∧
    ∀ w ∈ d.owned (Machine.gpr s.cpu) s.cpu.sp, Region.Disjoint ⟨s.image.symbols t.1, 8 * t.2.length⟩ w

/-- Rust's `rust` calls `code` as `d` describes. `value` is how the wrapper
reads its result from the final contents of the mutable buffers and x0. The
code may change what AAPCS64 lets a function change, so `d.clobbers` is unread. -/
def vgCall (rust : Aeneas.Std.Result α) (code : Prog isa) (d : Operands Reg β) (value : β → BitVec 64 → α)
    (statics : List (String × List (BitVec 64)) := []) : VgCall α where
  rust := rust
  code := code
  entry := VgEntry code statics d
  frame s u := Preserves (fun p => InRegions (d.owned (Machine.gpr s.cpu) s.cpu.sp) p 1) s.cpu u.cpu
  output s u r := ∃ b, d.Returned (Machine.gpr s.cpu) u.cpu.mem b ∧ r = value b (u.cpu.x 0)

end ArmPilot.Routine
