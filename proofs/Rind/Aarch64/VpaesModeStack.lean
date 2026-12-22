module
public import Rind.Aarch64.VpaesModeInit
public import Rind.Aarch64.VpaesSetKey
@[expose] public section

/-! CBC encryption saves only FP and LR. CTR and CBC decryption
also save d8 through d15, because they call the pair cores. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale
open Rind.AArch64 (dreg)

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {s u : S} {m : Mode} {n : Nat}

def pushAll (s : S) := pushD (pushD (pushD (pushD (pushFrame s) .v8 .v9) .v10 .v11) .v12 .v13) .v14 .v15
def saved (m : Mode) (s : S) := if m = .enc then pushFrame s else pushAll s
def pushCode (m : Mode) : List Ins := if m = .enc then [.stpFrame,.movFp] else savePairs
def popCode (m : Mode) : List Ins := if m = .enc then [.restoreFrame16] else restorePairs

def pairTrace (p : Addr) := [Leak.addr p, .addr (p+8)]

def pushTrace (m : Mode) (sp : Addr) :=
  [.addr (sp-16),Leak.addr (sp-8)] ++ if m = .enc then [] else
    pairTrace (sp-32) ++ pairTrace (sp-48) ++ pairTrace (sp-64) ++ pairTrace (sp-80)

def popTrace (m : Mode) (sp : Addr) :=
  (if m = .enc then [] else
    pairTrace (sp-80) ++ pairTrace (sp-64) ++ pairTrace (sp-48) ++ pairTrace (sp-32)) ++ pairTrace (sp-16)

theorem saved_sp (m : Mode) (s : S) : (saved m s).vg.sp = bottom m s := by
  unfold saved bottom Mode.depth
  split
  · rfl
  · change s.vg.sp-16-16-16-16-16 = _; bv_omega

theorem push_at (s u : S) (al : s.vg.sp.toNat % 16 = 0) (wr : InRegions s.vg.wr (s.vg.sp-80) 80)
    (a b : VReg) (n : Nat) (lo : 16 ≤ n) (hi : n ≤ 80) (mod : n%16 = 0)
    (sp : frame u = s.vg.sp - BitVec.ofNat 64 n) (w : u.vg.wr = s.vg.wr) :
    execBlock I [.stpDPre a b 16] u = some (pushD u a b, pairTrace (s.vg.sp-BitVec.ofNat 64 n)) := by
  rw [← sp]
  apply push_d
  · unfold frame at sp; bv_omega
  · rw [sp,w]; exact lowered (n := 80) (sp := s.vg.sp) wr n lo hi

theorem push_mode (al : s.vg.sp.toNat % 16 = 0) (wr : InRegions s.vg.wr (bottom m s) m.depth) :
    execBlock I (pushCode m) s = some (saved m s,pushTrace m s.vg.sp) := by
  unfold pushCode saved pushTrace
  unfold bottom Mode.depth at wr
  split
  · next e =>
    simp only [e,↓reduceIte] at wr
    exact push_frame s al wr
  · next ne =>
    simp only [ne,↓reduceIte] at wr
    have e := push_frame s al (lowered (n := 80) (sp := s.vg.sp) wr 16 (by decide) (by decide))
    have a := push_at s (pushFrame s) al wr .v8 .v9 32 (by decide) (by decide) (by decide)
      (by change s.vg.sp-16-16 = _; bv_omega) rfl
    have b := push_at s (pushD (pushFrame s) .v8 .v9) al wr .v10 .v11 48 (by decide) (by decide) (by decide)
      (by change s.vg.sp-16-16-16 = _; bv_omega) rfl
    have c := push_at s (pushD (pushD (pushFrame s) .v8 .v9) .v10 .v11) al wr .v12 .v13 64
      (by decide) (by decide) (by decide) (by change s.vg.sp-16-16-16-16 = _; bv_omega) rfl
    have d := push_at s (pushD (pushD (pushD (pushFrame s) .v8 .v9) .v10 .v11) .v12 .v13) al wr .v14 .v15 80
      (by decide) (by decide) (by decide) (by change s.vg.sp-16-16-16-16-16 = _; bv_omega) rfl
    exact execBlock_append_of e (execBlock_append_of a (execBlock_append_of b (execBlock_append_of c d)))

theorem saved_other (m : Mode) (s : S) (x : Addr) (hx : ¬(x-bottom m s).toNat < m.depth) :
    (saved m s).vg.mem x = s.vg.mem x := by
  unfold saved
  unfold bottom Mode.depth at hx
  split
  · next e => simp only [e,↓reduceIte] at hx; exact save_other _ _ hx
  · next ne =>
    simp only [ne,↓reduceIte] at hx
    simp only [pushAll, pushD, pushFrame, frame]
    repeat rw [putPair_other _ _ _ _ _ (by bv_omega)]
    exact save_other _ _ (by unfold frame; bv_omega)

/-- The unread part of the saved frame is unchanged. -/
structure Rest (s u : S) (n : Nat) : Prop where
  sp : u.vg.sp = s.vg.sp
  aligned : s.vg.sp.toNat % 16 = 0
  read : InRegions (u.vg.rd ++ u.vg.wr) s.vg.sp n
  mem : ∀ x, (x-s.vg.sp).toNat < n → u.vg.mem x = s.vg.mem x

def restoredD (s u : S) (a b : VReg) := popD u a b (dreg s.vg a) (dreg s.vg b)

theorem Rest.pair {a b : VReg} (ne : a ≠ b) (hn : n ≤ 64) (p : Rest (pushD s a b) u (n+16)) :
    execBlock I [.ldpDPost a b 16] u = some (restoredD s u a b,pairTrace (frame s)) ∧
      Rest s (restoredD s u a b) n := by
  have sp : u.vg.sp = s.vg.sp-16 := p.sp
  have al : (s.vg.sp-16).toNat % 16 = 0 := p.aligned
  have r : InRegions (u.vg.rd ++ u.vg.wr) (s.vg.sp-16) (n+16) := p.read
  have ptr : frame s + BitVec.ofNat 64 16 = s.vg.sp := by unfold frame; bv_omega
  constructor
  · rw [show frame s = u.vg.sp from p.sp.symm]
    apply pop_d _ _ _ ne (by rw [sp,al])
    · rw [sp]; simpa using InRegions.sub r 0 16 (by omega)
    · rw [sp]
      exact (getPair s.vg.mem _ _ _).keep fun x hx => p.mem x (by change (x-(s.vg.sp-16)).toNat < n+16; omega)
  · refine ⟨?_, by bv_omega, ?_, ?_⟩
    · change u.vg.sp+16 = _; rw [sp]; bv_omega
    · have sub := InRegions.sub r 16 n (by omega)
      unfold frame at ptr
      rw [ptr] at sub
      exact sub
    · intro x hx
      change u.vg.mem x = _
      rw [p.mem x (by change (x-(s.vg.sp-16)).toNat < n+16; bv_omega)]
      exact putPair_other _ _ _ _ _ (by unfold frame; bv_omega)

theorem Rest.finish (p : Rest (pushFrame s) u 16) :
    execBlock I [.restoreFrame16] u = some (popFrame u,pairTrace (frame s)) ∧
      (popFrame u).vg.sp = s.vg.sp ∧ (popFrame u).x29 = s.x29 ∧ (popFrame u).vg.gpr .x30 = s.vg.gpr .x30 := by
  have sp : u.vg.sp = s.vg.sp - 16 := p.sp
  have saved : hasPair u.vg.mem u.vg.sp s.x29 (s.vg.gpr .x30) := by
    rw [sp]; exact (getFrame s).keep p.mem
  refine ⟨?_, ?_, saved.1, saved.2⟩
  · rw [show frame s = u.vg.sp from p.sp.symm]
    exact pop_frame _ (by rw [p.sp]; exact p.aligned) (by rw [p.sp]; exact p.read)
  · change u.vg.sp+16 = _; rw [sp]; bv_omega


def popFour (s u : S) :=
  restoredD s (restoredD s (restoredD s (restoredD s u .v14 .v15) .v12 .v13) .v10 .v11) .v8 .v9

theorem popped_vectors (s u : S) (r : VReg) (hr : r ∈ preservedV) :
    ((popFour s u).vg.v r).extractLsb' 0 64 = (s.vg.v r).extractLsb' 0 64 := by
  cases r <;> first | contradiction | exact restored_low _

theorem restoredD_mem (s u : S) (a b : VReg) : (restoredD s u a b).vg.mem = u.vg.mem := rfl
theorem restoredD_regs (s u : S) (a b : VReg) : (restoredD s u a b).vg.gpr = u.vg.gpr := rfl

theorem pop_mode (p : Rest (saved m s) u m.depth)
    (g : ∀ r ∈ preserved, r ≠ .x30 → u.vg.gpr r = s.vg.gpr r)
    (v : m = .enc → ∀ r ∈ preservedV, u.vg.v r = s.vg.v r) :
    ∃ t, execBlock I (popCode m) u = some (t,popTrace m s.vg.sp) ∧
      t.vg.mem = u.vg.mem ∧ abiPreserved s.vg t.vg ∧ t.x29 = s.x29 := by
  have reg (w : S) (same : w.vg.gpr = u.vg.gpr) (lr : (popFrame w).vg.gpr .x30 = s.vg.gpr .x30)
      (r : Reg) (hr : r ∈ preserved) : (popFrame w).vg.gpr r = s.vg.gpr r := by
    by_cases ne : r = .x30
    · subst r; exact lr
    · simp only [popFrame, gpr_write,ne,↓reduceIte,same,g r hr ne]
  unfold popCode popTrace
  unfold saved Mode.depth at p
  split
  · next eq =>
    simp only [eq,↓reduceIte] at p
    obtain ⟨e,sp,fp,lr⟩ := p.finish
    exact ⟨_,e,rfl,⟨reg _ rfl lr,sp,fun i hi => congrArg (BitVec.extractLsb' 0 64) (v eq i hi)⟩,fp⟩
  · next ne =>
    simp only [ne,↓reduceIte,pushAll] at p
    obtain ⟨a,p₁⟩ := Rest.pair (n := 64) (by decide) (by decide) p
    obtain ⟨b,p₂⟩ := Rest.pair (n := 48) (by decide) (by decide) p₁
    obtain ⟨c,p₃⟩ := Rest.pair (n := 32) (by decide) (by decide) p₂
    obtain ⟨d,p₄⟩ := Rest.pair (n := 16) (by decide) (by decide) p₃
    obtain ⟨e,sp,fp,lr⟩ := p₄.finish
    have run := execBlock_append_of a (execBlock_append_of b (execBlock_append_of c (execBlock_append_of d e)))
    have mem : (popFrame (popFour s u)).vg.mem = u.vg.mem := by
      simp only [popFrame, mem_write, popFour, restoredD_mem]
    have same : (popFour s u).vg.gpr = u.vg.gpr := by simp only [popFour, restoredD_regs]
    refine ⟨popFrame (popFour s u),?_,mem,⟨reg _ same lr,sp,popped_vectors s u⟩,fp⟩
    · have push (v : S) (a b : VReg) : (pushD v a b).vg.sp = v.vg.sp-16 := rfl
      simp only [frame,push,show (pushFrame s).vg.sp = s.vg.sp-16 from rfl] at run
      rw [show s.vg.sp-16-16 = s.vg.sp-32 by bv_omega,
        show s.vg.sp-32-16 = s.vg.sp-48 by bv_omega,
        show s.vg.sp-48-16 = s.vg.sp-64 by bv_omega,
        show s.vg.sp-64-16 = s.vg.sp-80 by bv_omega] at run
      exact run


end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.push_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.push_mode

/-- info: 'rind.aarch64.vpaes.pop_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.pop_mode
