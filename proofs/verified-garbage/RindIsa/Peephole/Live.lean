module
public import RindIsa.X86_64
@[expose] public section

/-!
Backward liveness for straight-line x86_64 blocks. A dead register can be
changed arbitrarily on entry without changing the *entire* result, including
faults, memory and the address trace. The end of the block observes everything.
Unclassified instructions conservatively read everything.
-/

namespace Rind.X86_64.Peephole

open VG
open VG.X86_64 (Reg Src MemOp AluOp ShiftOp readSrc srcAddrs execAlu execShift arithFlags)

private abbrev G := VG.X86_64.State

def put (r : Reg) (v : Addr) (s : State) : State := { s with vg := s.vg.setReg r v }

def avoids (r : Reg) (m : MemOp) : Bool :=
  decide (m.base ≠ r ∧ m.index ≠ some r)

def independent (r : Reg) : Src → Bool
  | .reg x => decide (x ≠ r)
  | .mem m => avoids r m
  | .imm _ => true

/-- Propagate deadness of `r` back across one instruction. A pop or
independent move kills the old value even when the new one is live. -/
def back (r : Reg) (dead : Bool) : Instr → Bool
  | .pop d => decide (d = r) || dead
  | .vg (.mov d x) => independent r x && (decide (d = r) || dead)
  | .vg (.store m x) => avoids r m && decide (x ≠ r) && dead
  | .vg (.alu _ d x) => independent r x && decide (d ≠ r) && dead
  | .vg (.shift _ d _) => decide (d ≠ r) && dead
  | .shrd d x _ => decide (d ≠ r ∧ x ≠ r) && dead
  | .aluRsp .. | .stc | .cmc | .endbr64 => dead
  | _ => false

def deadReg (r : Reg) : List Instr → Bool
  | [] => false
  | i :: is => back r (deadReg r is) i

/-- Track the four modeled flags as a group. Shifts below overwrite all
four or fault independently of their input flags. -/
def backFlags (dead : Bool) : Instr → Bool
  | .shrd .. | .vg (.shift .shr ..) | .vg (.shift .shl ..) => true
  | .vg (.mov ..) | .endbr64 => dead
  | _ => false

def deadFlags : List Instr → Bool
  | [] => false
  | i :: is => backFlags (deadFlags is) i

private theorem ea (g : G) (r : Reg) (v : Addr) (m : MemOp) (h : avoids r m = true) :
    (g.setReg r v).ea m = g.ea m := by
  cases m with
  | mk b idx sc d =>
    cases idx <;> simp [avoids] at h <;> simp [VG.X86_64.State.ea, VG.X86_64.State.setReg, h]

private theorem src (g : G) (r : Reg) (v : Addr) (x : Src) (h : independent r x = true) :
    readSrc (g.setReg r v) x = readSrc g x ∧ srcAddrs (g.setReg r v) x = srcAddrs g x := by
  cases x with
  | mem m => simp only [readSrc, srcAddrs, ea g r v m h]; exact ⟨rfl, trivial⟩
  | reg d =>
    simp [independent] at h
    simp [readSrc, srcAddrs, VG.X86_64.State.setReg, h]
  | imm _ => exact ⟨rfl, rfl⟩

private theorem swap (g : G) (r d : Reg) (v w : Addr) (h : d ≠ r) :
    (g.setReg r v).setReg d w = (g.setReg d w).setReg r v := by
  simp only [VG.X86_64.State.setReg, VG.X86_64.State.mk.injEq]
  refine ⟨?_, by simp⟩
  funext x
  by_cases e : x = d
  · subst x; simp [h]
  · simp [e]

private theorem swapFlags (g : G) (r d : Reg) (v w : Addr) (h : d ≠ r) (c o z f : Option Bool) :
    ((g.setReg r v).setFlags c o z f).setReg d w = ((g.setFlags c o z f).setReg d w).setReg r v :=
  swap (g.setFlags c o z f) r d v w h

private theorem overwrite (g : G) (r : Reg) (v w : Addr) :
    (g.setReg r v).setReg r w = g.setReg r w := by
  simp [VG.X86_64.State.setReg]
  funext a
  split <;> simp_all

private theorem move (s : State) (r : Reg) (v a : Addr) (h : Reg.rsp ≠ r) :
    moveSp (put r v s) a = (moveSp s a).map (put r v) := by
  have hc : claimed (s.vg.setReg r v) = claimed s.vg := by
    simp [claimed, VG.X86_64.State.setReg, h]
  have hg : (s.vg.setReg r v).gpr .rsp = s.vg.gpr .rsp := ite_eq_right h
  simp only [moveSp, put, hc, hg, swap _ _ _ _ _ h]
  cases claimed s.vg <;> simp only [Option.bind_some, Option.bind_none, Option.map_none]
  split <;> first | rfl | split <;> rfl

private theorem alu (g : G) (r d : Reg) (v : Addr) (op : AluOp) (x : Src)
    (hd : d ≠ r) (hx : independent r x = true) :
    execAlu op d x (g.setReg r v) = (execAlu op d x g).map (fun t => t.setReg r v) := by
  have hg : (g.setReg r v).gpr d = g.gpr d := ite_eq_right hd
  simp only [execAlu, (src g r v x hx).1, hg]
  cases readSrc g x with
  | none => rfl
  | some b =>
    have hf (a : Addr) (c o : Bool) :
        arithFlags (g.setReg r v) a c o = (arithFlags g a c o).setReg r v := rfl
    have hc : (g.setReg r v).cf = g.cf := rfl
    cases op <;> simp only [Option.bind_some, hc, hf, swap _ _ _ _ _ hd, Option.map_some]
    all_goals cases g.cf <;> rfl

/-- The continuation is insensitive to a change of `r`. -/
def Dead (r : Reg) (is : List Instr) : Prop :=
  ∀ s v, execBlock isa is (put r v s) = execBlock isa is s

private theorem pass {r : Reg} {is : List Instr} (ih : Dead r is) (i : Instr)
    (s : State) (v : Addr) (ha : addrs i (put r v s) = addrs i s)
    (he : exec i (put r v s) = (exec i s).map (put r v)) :
    execBlock isa (i :: is) (put r v s) = execBlock isa (i :: is) s := by
  simp only [execBlock, isa, he, ha]
  cases exec i s with
  | none => rfl
  | some t => simp only [Option.map_some]; rw [ih t v]

theorem deadReg_sound {r : Reg} (hr : Reg.rsp ≠ r) {is : List Instr}
    (h : deadReg r is = true) : Dead r is := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    intro s v
    have hg : (s.vg.setReg r v).gpr .rsp = s.vg.gpr .rsp := ite_eq_right hr
    rw [deadReg] at h
    unfold back at h
    split at h <;> try simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    · rename_i d
      by_cases e : d = r
      · subst d
        have he : exec (.pop r) (put r v s) = exec (.pop r) s := by
          simp only [exec, Ne.symm hr, ↓reduceIte, show (put r v s).vg.gpr .rsp = _ from hg,
            show (put r v s).vg.load64 = s.vg.load64 from rfl, move s r v _ hr]
          cases s.vg.load64 (s.vg.gpr .rsp) <;> cases moveSp s (s.vg.gpr .rsp + 8) <;>
            simp [put, overwrite]
        simp only [execBlock, isa, he, addrs, show (put r v s).vg.gpr .rsp = _ from hg]
      · apply pass (ih (h.resolve_left e)) _ _ _ (by simp [addrs, put, hg])
        simp only [exec, show (put r v s).vg.gpr .rsp = _ from hg,
          show (put r v s).vg.load64 = s.vg.load64 from rfl, move s r v _ hr]
        split
        · rfl
        cases s.vg.load64 (s.vg.gpr .rsp) <;> cases moveSp s (s.vg.gpr .rsp + 8) <;>
          simp [put, swap _ _ _ _ _ e]
    · rename_i d x
      obtain ⟨hv, ha⟩ := src s.vg r v x h.1
      by_cases e : d = r
      · subst d
        simp only [execBlock, isa, exec, addrs, VG.X86_64.exec, VG.X86_64.addrs, put, hv, ha]
        cases readSrc s.vg x <;> simp [overwrite]
      · apply pass (ih (h.2.resolve_left e)) _ _ _ (by simp [addrs, VG.X86_64.addrs, put, ha])
        simp only [exec, VG.X86_64.exec, put, hv]
        cases readSrc s.vg x <;> simp [put, swap _ _ _ _ _ e]
    · rename_i m x
      have hm := ea s.vg r v m h.1.1
      apply pass (ih h.2) _ _ _ (by simp [addrs, VG.X86_64.addrs, put, hm])
      simp only [exec, VG.X86_64.exec, put, hm, show (s.vg.setReg r v).gpr x = s.vg.gpr x from ite_eq_right h.1.2]
      simp only [VG.X86_64.State.store64, VG.X86_64.State.setReg]
      by_cases ok : InRegions s.vg.wr (s.vg.ea m) 8 <;> simp only [ok, ↓reduceIte] <;> rfl
    · rename_i op d x
      apply pass (ih h.2) _ _ _ (by simp [addrs, VG.X86_64.addrs, put, (src s.vg r v x h.1.1).2])
      simp only [exec, VG.X86_64.exec, put, alu _ _ _ _ _ _ h.1.2 h.1.1]
      cases execAlu op d x s.vg <;> rfl
    · rename_i op d n
      apply pass (ih h.2) _ _ _ rfl
      simp only [exec, VG.X86_64.exec, put, execShift,
        show (s.vg.setReg r v).gpr d = s.vg.gpr d from ite_eq_right h.1]
      split
      · cases op <;> simp only [Option.map_some, swapFlags _ _ _ _ _ h.1] <;> rfl
      · rfl
    · rename_i d x n
      apply pass (ih h.2) _ _ _ rfl
      simp only [exec, put]
      split
      · simp only [show (s.vg.setReg r v).gpr d = s.vg.gpr d from ite_eq_right h.1.1,
          show (s.vg.setReg r v).gpr x = s.vg.gpr x from ite_eq_right h.1.2, swapFlags _ _ _ _ _ h.1.1]
        rfl
      · rfl
    · rename_i op w
      apply pass (ih h) _ _ _ rfl
      simp only [exec]
      split
      · next ho =>
        rcases ho with rfl | rfl | rfl <;>
          simp only [VG.X86_64.exec, execAlu, readSrc, Option.bind_some, put, arithFlags,
            VG.X86_64.State.setFlags, VG.X86_64.State.setReg, hr, ↓reduceIte] <;>
          rw [← move _ _ _ _ hr] <;> rfl
      · rfl
    · exact pass (ih h) _ _ _ rfl rfl
    · apply pass (ih h) _ _ _ rfl
      simp only [exec, put, VG.X86_64.State.setReg]
      cases s.vg.cf <;> rfl
    · exact pass (ih h) _ _ _ rfl rfl
    · contradiction

theorem deadFlags_sound {is : List Instr} (h : deadFlags is = true) (s : State)
    (c o z f : Option Bool) :
    execBlock isa is { s with vg := s.vg.setFlags c o z f } = execBlock isa is s := by
  induction is generalizing s with
  | nil => contradiction
  | cons i is ih =>
    rw [deadFlags] at h
    unfold backFlags at h
    split at h
    · simp only [execBlock, isa, exec, addrs, VG.X86_64.State.setFlags]
    · simp only [execBlock, isa, exec, addrs, VG.X86_64.exec, VG.X86_64.addrs, execShift, VG.X86_64.State.setFlags]
    · simp only [execBlock, isa, exec, addrs, VG.X86_64.exec, VG.X86_64.addrs, execShift, VG.X86_64.State.setFlags]
    · rename_i d x
      have hv : readSrc (s.vg.setFlags c o z f) x = readSrc s.vg x := by cases x <;> rfl
      have ha : srcAddrs (s.vg.setFlags c o z f) x = srcAddrs s.vg x := by cases x <;> rfl
      simp only [execBlock, isa, exec, VG.X86_64.exec, addrs, VG.X86_64.addrs, hv, ha]
      cases readSrc s.vg x with
      | none => rfl
      | some v =>
        exact congrArg (Option.map _) (ih h { s with vg := s.vg.setReg d v })
    · exact congrArg (Option.map _) (ih h s)
    · contradiction

end Rind.X86_64.Peephole
