module
public import Rind.X86_64.Kraken.Path

/-!
# Instructions that read a memory operand and write it back

RindIsa records the address once. Kraken reads and then writes it, and the
observer sees both.
-/

@[expose] public section
namespace Rind.X86_64.Ground

def Updates (i : Instr) (j : _root_.Instr) : Prop :=
  ∀ [Kraken.Labels] {base p s t}, exec i s = some t →
    Edge base p j s ((leaks i s).flatMap fun a => [.addr a, .addr a]) t p.upper

theorem notMem (m : MemOp) (w : Width) (hw : w.bytes = m.scale) :
    Updates (.notMem m) (.regular .W64 .W64 (.not (.mem (address m w)))) := by
  intro _ base p s t e
  simp only [exec, VG.X86_64.State.store64] at e
  split at e <;> cases e
  rename_i hr
  refine Edge.update (a := s.vg.ea m) (.not _) fun k _ h => ?_
  have b := h.regions.write hr
  simp only [run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load,
    MachineData.set, MachineData.store, h.ea m w hw p, Width.bytes, BitVec.zeroExtend,
    BitVec.setWidth_eq, h.bytes.load b, readBits]
  refine ⟨_, rfl, .step (.inl rfl) b.bound (.step (.inr rfl) b.bound (.done ?_))⟩
  exact ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, h.bytes.store _ (n := 8) (by decide) _,
    h.regions.mono (Extends.store _ _ _ _)⟩

theorem orMem (m : MemOp) (r : Gpr) (w : Width) (hw : w.bytes = m.scale) :
    Updates (.orMem m r) (.regular .W64 .W64 (.or (.mem (address m w)) (.reg (g r)))) := by
  intro _ base p s t e
  simp only [exec, VG.X86_64.State.store64] at e
  split at e <;> cases e
  rename_i hr
  refine Edge.update (a := s.vg.ea m) (.or _ r) fun k _ h => ?_
  have b := h.regions.write hr
  simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.load,
    MachineData.set, MachineData.store, h.ea m w hw p, h.read64, Width.bytes, BitVec.zeroExtend,
    BitVec.setWidth_eq, h.bytes.load b, readBits]
  refine ⟨_, rfl, .step (.inl rfl) b.bound (.flag fun af => .step (.inr rfl) b.bound (.done ?_))⟩
  exact ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated.flags _ false false af with },
    h.bytes.store _ (n := 8) (by decide) _, h.regions.mono (Extends.store _ _ _ _)⟩

/-- Translate a read and write back of one memory operand. -/
def translateUpdate : (i : Instr) → Option { j // Updates i j }
  | .notMem m => (scale m.scale).map fun w => ⟨_, notMem m w.val w.property⟩
  | .orMem m r => (scale m.scale).map fun w => ⟨_, orMem m r w.val w.property⟩
  | _ => none

/-- info: 'Rind.X86_64.Ground.translateUpdate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms translateUpdate

end Rind.X86_64.Ground
