module
public import Rind.Aarch64.SailLayout
public import RindIsa.AArch64.BnMulMont

/-! `bn_mul_mont`'s placement and run on Arm's Sail model, which the ABI's
closed call table names without `BnMontSail`'s proofs. -/

@[expose] public section
namespace ArmPilot.Routine.Mont
open VG Rind.AArch64 Rind.AArch64.BnMulMont

/-- The graph printer emits a single relocation-free list, including RETs. -/
@[irreducible] def object : Object := ⟨code.map (·, [])⟩

abbrev Loaded (im : Image) (p : Addr) := LoadedCode im object p

def location (p : Addr) (s : State) : Option Label → Addr
  | some l => wordPc p l.pc
  | none => s.vg.gpr .x30

/-- From every loaded machine related to `s` at `l`, the machine's own run
returns to the entry link in a machine related to `u`. The model trace
stays unused: `SailCT` states leakage over the Sail runs themselves. -/
def SailRun (l : Option Label) (s : State) (_ : List Leak) (u : State) : Prop :=
  ∀ {im : Image} {p : Addr} {a : Machine}, Loaded im p → a.pc = location p s l →
    RindRelated s a → s.vg.syms = im.symbols →
    ∃ pcs x, im.Runs a pcs x ∧ RindRelated u x ∧ x.pc = s.vg.gpr .x30

/-- Loaded machines related to entries with equal public parts run to their
own entry links, fetching the same PCs and appending the same data addresses. -/
def SailCT (Pre : State → Prop) (Pub : State → State → Prop) : Prop :=
  ∀ {im : Image} {p : Addr} {a b : Machine} {s s' : State}, Loaded im p →
    a.pc = location p s (some .start) → b.pc = a.pc → Pre s → Pre s' → Pub s s' →
    RindRelated s a → RindRelated s' b → s.vg.syms = im.symbols → s'.vg.syms = im.symbols →
    ∃ pcs data x y, im.Runs a pcs x ∧ im.Runs b pcs y ∧
      x.pc = s.vg.gpr .x30 ∧ y.pc = s'.vg.gpr .x30 ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data

end ArmPilot.Routine.Mont
