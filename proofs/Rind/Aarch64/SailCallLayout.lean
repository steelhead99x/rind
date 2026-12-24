module
public import Rind.Abi
public import Rind.Aarch64.SailLayout

/-! The run relations an ABI rule reads for call-free code, so the rule
trusts Arm's Sail semantics and the loaded words rather than RindIsa's `Exec`.
A function runs to its caller's link, and an inline block to the first word
after it. `SailCall` proves both. -/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- From every machine related to `s` at the loaded function, the machine's
own run returns to the entry link in a machine related to `u`. The model
trace stays unused: `SailCT` and `LoadedCode.paired` state leakage over the
Sail runs. -/
def SailRun (c : Prog isa) (s : State) (_ : List Leak) (u : State) : Prop :=
  ∀ {im : Image} {a : Machine}, LoadedCode im c a.pc → RindRelated s a → s.vg.syms = im.symbols →
    ∃ pcs x, im.Runs a pcs x ∧ RindRelated u x ∧ x.pc = s.vg.gpr .x30

/-- Machines at the loaded function related to entries with equal public
parts run to their own entry links, fetching the same PCs and appending the
same data addresses. -/
def SailCT (c : Prog isa) (Pre : State → Prop) (Pub : State → State → Prop) : Prop :=
  ∀ {im : Image} {a b : Machine} {s u : State}, LoadedCode im c a.pc → b.pc = a.pc →
    Pre s → Pre u → Pub s u → RindRelated s a → RindRelated u b →
    s.vg.syms = im.symbols → u.vg.syms = im.symbols →
    ∃ pcs data x y, im.Runs a pcs x ∧ im.Runs b pcs y ∧
      x.pc = s.vg.gpr .x30 ∧ y.pc = u.vg.gpr .x30 ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data

/-- The first word after an inline block loaded at `p`, which the caller
owns. There is none if the block does not encode. -/
def blockExit (c : Prog isa) (p : Addr) : Option Addr :=
  (layout c 0).map fun (ws, _) => wordPc p ws.length

/-- As `SailRun`, for an inline block: the run ends at the block's exit
rather than through a RET. -/
def SailBlock (c : Prog isa) (s : State) (_ : List Leak) (u : State) : Prop :=
  ∀ {im : Image} {a : Machine}, LoadedCode im (inlineObject c) a.pc → RindRelated s a →
    s.vg.syms = im.symbols →
    ∃ pcs x, im.Runs a pcs x ∧ RindRelated u x ∧ blockExit c a.pc = some x.pc

/-- As `SailCT`, for an inline block: both runs end at the block's exit. -/
def SailBlockCT (c : Prog isa) (Pre : State → Prop) (Pub : State → State → Prop) : Prop :=
  ∀ {im : Image} {a b : Machine} {s u : State}, LoadedCode im (inlineObject c) a.pc → b.pc = a.pc →
    Pre s → Pre u → Pub s u → RindRelated s a → RindRelated u b →
    s.vg.syms = im.symbols → u.vg.syms = im.symbols →
    ∃ pcs data x y, im.Runs a pcs x ∧ im.Runs b pcs y ∧
      blockExit c a.pc = some x.pc ∧ blockExit c a.pc = some y.pc ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data

/-- A call whose ABI rule reads the machine's own Sail run. -/
abbrev SailCall (α : Type) := rind.abi.Invocation isa α (Prog isa) SailRun

/-- As `SailCall`, for an inline block. -/
abbrev SailBlockCall (α : Type) := rind.abi.Invocation isa α (Prog isa) SailBlock

end ArmPilot.Routine
