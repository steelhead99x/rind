module
public import ArmPilot.Relation
public import ArmPilot.Trace

/-!
A successful VG step and its RindIsa embedding refine the same word.
The PC increment is the non-branch path of __InstructionExecute in
fetch.sail (ThisInstrLength() is 32). These are single-step theorems.
-/

@[expose] public section
namespace ArmPilot
open VG.AArch64

abbrev Execution := Fields → Machine → Option Machine

def Fields.branch : Fields → Bool
  | .b .. | .bl .. | .blr .. | .ret .. | .bcond .. | .cbz .. | .cbnz .. | .tbz .. | .tbnz .. => true
  | _ => false

def step (execute : Execution) (w : BitVec 32) (a : Machine) : Option Machine := do
  let f ← dispatch w
  let b ← execute f a
  return if f.branch then b else { b with pc := b.pc + 4 }

theorem stepped {execute : Execution} {w f a b} (dec : dispatch w = some f)
    (seq : f.branch = false) (run : execute f a = some b) :
    step execute w a = some { b with pc := b.pc + 4 } := by
  simp [step, dec, run, seq]

/-- EL0 data effects and control flow, including both registers absent from VG. -/
abbrev After (s : State) (a b : Machine) (addresses : List VG.Addr) :=
  VGEffects s a b addresses (a.pc + 4)

/-- VG assumes the ABI alignment on SP memory operands. RindIsa's own
SP transfers check this in exec and ordinary register bases need none. -/
def Ready (i : Rind.AArch64.Instr) (a : Machine) : Prop :=
  match i with
  | .vg (.ldrSp ..) | .vg (.strSp ..) => a.sp.toNat % 16 = 0
  | _ => True

def Refines (execute : Execution) (i : Instr) : Prop :=
  ∃ w : BitVec 32, i.encode = some [w.toNat] ∧
    ∀ s a t, Related s a → Ready (.vg i) a → exec i s = some t →
      ∃ b, step execute w a = some b ∧ After t a b (addrs i s)

theorem Decodes.refines {execute : Execution} {i f} (word : Decodes i f)
    (seq : f.branch = false)
    (run : ∀ s a t, Related s a → Ready (.vg i) a → exec i s = some t →
      ∃ b, execute f a = some b ∧ Result t a b (addrs i s)) : Refines execute i := by
  obtain ⟨w, enc, dec⟩ := word
  refine ⟨w, enc, ?_⟩
  intro s a t h ready ok
  obtain ⟨b, hb, r⟩ := run s a t h ready ok
  refine ⟨_, stepped dec seq hb, ?_⟩
  exact ⟨⟨r.gpr, r.sp, r.nzcv, r.dit, r.low, r.mem⟩,
    ⟨r.x18, r.vl, congrArg (· + 4) r.pc, r.trace⟩, r.x29⟩

def RindRefines (execute : Execution) (i : Rind.AArch64.Instr) : Prop :=
  ∃ w : BitVec 32, i.encode = some [w.toNat] ∧
    ∀ s a t, RindRelated s a → Ready i a → Rind.AArch64.exec i s = some t →
      ∃ b, step execute w a = some b ∧ RindRelated t b ∧
        Effects a b (accesses i (Rind.AArch64.addrs i s)) (a.pc + 4)

theorem Refines.rind {execute i} (h : Refines execute i) : RindRefines execute (.vg i) := by
  obtain ⟨w, enc, run⟩ := h
  refine ⟨w, enc, ?_⟩
  intro s a t rel ready ok
  simp only [Rind.AArch64.exec, Option.map_eq_some_iff] at ok
  obtain ⟨g, hg, rfl⟩ := ok
  obtain ⟨b, hb, r⟩ := run s.vg a g rel.toRelated ready hg
  exact ⟨b, hb, ⟨r.toRelated, r.x29.trans rel.fp⟩, r.toEffects⟩

end ArmPilot
