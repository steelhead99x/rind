module
public import Rind.Aarch64.VpaesModeStack
@[expose] public section

/-! Entry conditions for a nonempty in-place call. The mode selects
the x2 unit and the frame depth. The IV is writable only for CBC. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {j : Job} {s u : S} {i : Nat}

def branchState (m : Mode) (s : S) : S :=
  if m = .ctr then s else withFlags s (s.vg.flagsAdd (s.vg.read .w .x5) (~~~0#32) true)

def Job.entry (j : Job) := branchState j.mode j.start
def Job.inside (j : Job) : Job := { j with start := saved j.mode j.entry }

structure ModePost (j : Job) (u : S) : Prop where
  result : ∀ i < j.n, u.vg.mem.read (j.ptr i) 16 = j.out i
  iv : u.vg.mem.read j.iv 16 = if j.mode = .ctr then j.iv0 else j.chain j.n
  mem : ∀ x, ¬(x-j.sp).toNat < j.mode.depth → ¬(x-j.data).toNat < 16*j.n →
    (j.mode ≠ .ctr → ¬(x-j.iv).toNat < 16) → u.vg.mem x = j.start.vg.mem x
  abi : abiPreserved j.start.vg u.vg
  fp : u.x29 = j.start.x29

theorem Job.entryFrame (j : Job) : Frame j.start j.entry [] [] ∧ j.entry.vg.mem = j.start.vg.mem := by
  unfold entry branchState; split
  · exact ⟨Frame.refl _ _ _, rfl⟩
  · exact withFlags_frame _ _

theorem saved_frame (m : Mode) (s : S) :
    (saved m s).vg.gpr = s.vg.gpr ∧ (saved m s).vg.v = s.vg.v ∧
    (saved m s).vg.rd = s.vg.rd ∧ (saved m s).vg.wr = s.vg.wr ∧ (saved m s).vg.syms = s.vg.syms := by
  unfold saved; split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Job.insideFrame (j : Job) :
    j.inside.start.vg.gpr = j.start.vg.gpr ∧ j.inside.start.vg.v = j.start.vg.v ∧
    j.inside.start.vg.rd = j.start.vg.rd ∧ j.inside.start.vg.wr = j.start.vg.wr ∧
    j.inside.start.vg.syms = j.start.vg.syms := by
  obtain ⟨g,v,r,w,y⟩ := saved_frame j.mode j.entry
  have f := j.entryFrame.1
  exact ⟨g.trans (funext fun i => f.gpr i (by simp)),v.trans (funext fun i => f.v i (by simp)),
    r.trans f.rd,w.trans f.wr,y.trans f.syms⟩

namespace ModePre

theorem bottom_eq (h : ModePre j) : bottom j.mode j.entry = j.sp := by
  rw [bottom,j.entryFrame.1.sp]; exact h.sp

theorem args (h : ModePre j) : Arguments j.inside := by
  obtain ⟨g,_,r,w,y⟩ := j.insideFrame
  refine ⟨(congrFun g _).trans h.src,(congrFun g _).trans h.dst,(congrFun g _).trans h.len,
    (congrFun g _).trans h.schedule,(congrFun g _).trans h.iv,(congrFun y _).trans h.syms,
    (saved_sp _ _).trans h.bottom_eq,?_⟩
  rw [r,w]; exact h.read

theorem other (h : ModePre j) (x : Addr) (hx : ¬(x-j.sp).toNat < j.mode.depth) :
    j.inside.start.vg.mem x = j.start.vg.mem x :=
  (saved_other j.mode j.entry x (by rw [h.bottom_eq]; exact hx)).trans (congrFun j.entryFrame.2 x)

theorem loads (h : ModePre j) {a : Addr} {n : Nat} (sep : Mem.Sep a n j.sp j.mode.depth) (hn : n < 2^64) :
    j.inside.start.vg.mem.read a n = j.start.vg.mem.read a n := read_away h.other sep hn

theorem valid (h : ModePre j) : Valid j.inside := by
  obtain ⟨_,_,r,w,_⟩ := j.insideFrame
  refine ⟨h.bound,?_,h.safeKey,h.safeTable,h.aligned,?_,?_,?_,?_,?_⟩
  · rw [w]; exact h.write
  · rw [r,w]; exact h.table
  · intro k hk
    exact (h.loads (sep_sub h.tableStack (16*k) 16 (by omega)) (by decide)).trans (h.row _ hk)
  · rw [r,w]; exact h.key
  · exact (h.loads (sep_sub h.keyStack 240 4 (by decide)) (by decide)).trans h.rounds
  · intro k hk
    change k ≤ nr j.alg at hk
    have := nr_bounds j.alg
    exact (h.loads (sep_sub h.keyStack (16*k) 16 (by omega)) (by decide)).trans (h.word _ hk)

theorem block (h : ModePre j) (hi : i < j.n) : j.inside.block i = j.block i :=
  h.loads (sep_sub h.dataStack (16*i) 16 (by omega)) (by decide)

theorem chain (h : ModePre j) (hi : i ≤ j.n) : j.inside.chain i = j.chain i := by
  induction i with
  | zero => exact h.loads h.ivStack (by decide)
  | succ i ih =>
    rw [Job.chain,Job.chain,h.block (by omega), ih (by omega)]
    rfl

theorem output (h : ModePre j) (hi : i < j.n) : j.inside.out i = j.out i := by
  rw [Job.out,Job.out,h.block hi,h.chain hi.le,show j.inside.iv0 = j.iv0 from h.chain (Nat.zero_le _)]
  rfl

end ModePre


def updateIV (m : Mode) : List Ins := if m = .ctr then [] else [.st1 1 .b16 (ivReg m) .x4 false]
def Layout.updateTrace (l : Layout) := if l.mode = .ctr then [] else [Leak.addr l.iv]
def Job.finalMem (j : Job) :=
  if j.mode = .ctr then j.inside.mem j.n else (j.inside.mem j.n).write j.iv 16 (j.chain j.n)

theorem update_iv (h : ModePre j) (p : Finished j.inside s) :
    ∃ v, execBlock I (updateIV j.mode) s = some (v,j.updateTrace) ∧ v.vg.mem = j.finalMem ∧ Frame s v [] [] := by
  unfold updateIV Layout.updateTrace Job.finalMem
  split
  · exact ⟨s,rfl,p.mem,Frame.refl _ _ _⟩
  · next ne =>
    have x : s.vg.gpr .x4 = j.iv := p.iv
    have wr : InRegions s.vg.wr j.iv 16 := by rw [p.wr,j.insideFrame.2.2.2.1]; exact h.update ne
    have data : s.vg.v (ivReg j.mode) = j.chain j.n := by
      rw [← h.chain (le_refl _)]
      cases m : j.mode
      · contradiction
      · exact p.enc m
      · exact p.dec m
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [Rind.AArch64.stVecs, Rind.AArch64.advance, x, data, wr, p.mem, Nat.reduceLeDiff,
        eq_self_iff_true, ite_true]
      rfl
    · simp
    · a64_out

theorem ModePre.rest (h : ModePre j) (p : Finished j.inside s)
    (mem : u.vg.mem = j.finalMem) (f : Frame s u [] []) :
    Rest (saved j.mode j.entry) u j.mode.depth := by
  have eq : (saved j.mode j.entry).vg.sp = j.sp := h.args.sp
  refine ⟨(f.sp.trans p.sp).trans eq.symm,?_,?_,?_⟩
  · rw [saved_sp,bottom,j.entryFrame.1.sp]
    have := h.stack
    unfold Mode.depth; split <;> bv_omega
  · rw [eq,f.wr,p.wr,j.insideFrame.2.2.2.1]
    exact readable_of_write h.writable
  · intro x hx
    rw [eq] at hx
    have iv : ¬(x-j.iv).toNat < 16 := fun e => h.ivStack _ e hx
    have data : ¬(x-j.data).toNat < 16*j.n := fun e => h.dataStack _ e hx
    rw [mem,Job.finalMem]
    split
    · exact h.valid.other (le_refl _) x data
    · rw [Mem.write_apply iv]; exact h.valid.other (le_refl _) x data

theorem final_data (h : ModePre j) (hi : i < j.n) : j.finalMem.read (j.ptr i) 16 = j.out i := by
  have sep : Mem.Sep (j.ptr i) 16 j.iv 16 := by
    intro x hx hv
    exact sep_sub (show Mem.Sep j.data (16*j.n) j.iv 16 from fun x h1 h2 => h.ivSafe x h2 h1)
      (16*i) 16 (by omega) x hx hv
  have e := (h.valid.written hi).trans (h.output hi)
  unfold Job.finalMem
  split
  · exact e
  · rw [Mem.read_write_sep sep (by decide)]; exact e

theorem final_iv (h : ModePre j) :
    j.finalMem.read j.iv 16 = if j.mode = .ctr then j.iv0 else j.chain j.n := by
  unfold Job.finalMem
  split
  · exact (h.valid.away (le_refl _) h.ivSafe (by decide)).trans (h.loads h.ivStack (by decide))
  · exact gcm8x192.read_block _ _ _

theorem wrap_up (h : ModePre j) (p : Finished j.inside s) :
    ∃ u, execBlock I (updateIV j.mode ++ popCode j.mode) s =
      some (u, j.updateTrace ++ popTrace j.mode j.start.vg.sp) ∧ ModePost j u := by
  obtain ⟨v,e,m,f⟩ := update_iv h p
  have g (r : Reg) (hr : r ∈ preserved) (ne : r ≠ .x30) : v.vg.gpr r = j.entry.vg.gpr r := by
    rw [f.gpr _ (by simp),p.gpr _ hr ne,j.insideFrame.1,j.entryFrame.1.gpr _ (by simp)]
  have vec (enc : j.mode = .enc) (r : VReg) (hr : r ∈ preservedV) : v.vg.v r = j.entry.vg.v r := by
    rw [f.v _ (by simp),p.vec enc _ hr,j.insideFrame.2.1,j.entryFrame.1.v _ (by simp)]
  obtain ⟨u,r,mem,abi,fp⟩ := pop_mode (h.rest p m f) g vec
  rw [j.entryFrame.1.sp] at r
  have endmem := mem.trans m
  refine ⟨u,execBlock_append_of e r,?_,by rw [endmem]; exact final_iv h,?_,?_,fp.trans j.entryFrame.1.x29⟩
  · intro i hi; rw [endmem]; exact final_data h hi
  · intro x hs hd hv
    have away := (h.valid.other (le_refl _) x hd).trans (h.other x hs)
    rw [endmem,Job.finalMem]
    split
    · exact away
    · next ne => rw [Mem.write_apply (hv ne)]; exact away
  · refine ⟨fun r hr => (abi.1 r hr).trans (j.entryFrame.1.gpr _ (by simp)),
      abi.2.1.trans j.entryFrame.1.sp,?_⟩
    intro r hr; rw [abi.2.2 _ hr,j.entryFrame.1.v _ (by simp)]

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.wrap_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.wrap_up
