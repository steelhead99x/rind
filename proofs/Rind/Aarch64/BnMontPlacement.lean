module
public import Rind.Aarch64.BnMontWords

@[expose] public section
namespace ArmPilot.Routine.Mont
open VG Rind.AArch64 Rind.AArch64.BnMulMont

variable {im : Image} {p : Addr}

def exitPcs (p : Addr) (n : Nat) : Exit → List Addr
  | .go l => if l.pc = n then [] else [wordPc p n]
  | _ => [wordPc p n]

theorem Loaded.exitStep (h : Loaded im p) {e n s a t dst} (ok : exitAt n e)
    (rel : RindRelated s a) (pc : a.pc = wordPc p n) (next : e.next s = some (t, dst)) :
    ∃ b, SailExec im a (exitPcs p n e) b ∧ RindRelated s b ∧
      b.pc = location p s dst ∧ b.trace = a.trace := by
  cases e with
  | ret =>
    simp only [Exit.next, Option.some.injEq, Prod.mk.injEq] at next
    obtain ⟨rfl,rfl⟩ := next
    obtain ⟨b, step, rb, ef⟩ := rind_returns s s s a rel (by simp [isa, AArch64.ret])
    have path := SailExec.word (im := im) (pc ▸ h.plain n AArch64.retWord (of_decide_eq_true ok) : im.fetch a.pc = _) step
    rw [pc] at path
    exact ⟨b, path, rb, ef.pc, by simpa using ef.trace⟩
  | go l =>
    simp only [Exit.next, Option.some.injEq, Prod.mk.injEq] at next
    obtain ⟨rfl,rfl⟩ := next
    simp only [exitAt, edgeAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    simp only [exitPcs]
    split
    · next eq => exact ⟨a, .nil _, rel, by rw [location, eq, pc], rfl⟩
    · next ne =>
      obtain ⟨reach, obj⟩ := ok.resolve_left ne
      have edge := h.edge n l.pc reach obj
      obtain ⟨_, fetch, step⟩ := edge.step
      have path := SailExec.word (im := im) (pc ▸ fetch : im.fetch a.pc = _) (step a)
      rw [pc] at path
      exact ⟨_, path, ⟨⟨rel.gpr, rel.sp, rel.nzcv, rel.dit, rel.low, rel.mem⟩, rel.fp⟩,
        by simp [location, target, pc, edge.dest], rfl⟩
  | branch c y z =>
    simp only [Exit.next, Option.map_eq_some_iff, Prod.mk.injEq] at next
    obtain ⟨flag, eval, rfl, rfl⟩ := next
    simp only [exitAt, testAt, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨fall, reach, obj⟩ := ok
    have test := h.test c n y.pc reach obj
    obtain ⟨_, fetch, step⟩ := test.step
    have path := Routes.direct fetch step test.dest s a flag rel.toRelated eval pc
    rw [pc] at path
    exact ⟨_, path, ⟨⟨rel.gpr, rel.sp, rel.nzcv, rel.dit, rel.low, rel.mem⟩, rel.fp⟩,
      by cases flag <;> simp [location, fall, wordPc], rfl⟩

end ArmPilot.Routine.Mont
