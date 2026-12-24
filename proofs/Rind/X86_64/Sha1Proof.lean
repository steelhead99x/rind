module
public import Rind.X86_64.Sha1Loop
public import Rind.X86_64.Taint
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Frame
@[expose] public section

/-! # System V correctness and constant time for aws-lc's `sha1_block_data_order_nohw` -/

namespace rind.x86_64.sha1

open VG VG.X86_64 Rind.X86_64.Sha1 rind.x86_64.asm rind.x86_64.asm.stack
open rind.spec (blocks)

/-! ## The stack -/

/-- The five pushes, the 72 bytes below them, and up to 63 more to align the slots. -/
def room := 40 + 72 + 63

/-- The slots' address, given the caller's `rsp`. -/
def slotsAt (sp : Addr) : Addr :=
  (sp - 40 - (72 : BitVec 32).signExtend 64) &&& (-64 : BitVec 32).signExtend 64

/-- What the routine claims: the slots, the caller's `rsp` and the saved registers. -/
def claim (sp : Addr) : Region := ⟨slotsAt sp, sp.toNat - (slotsAt sp).toNat⟩

/-- The most stack it can claim. -/
def below (sp : Addr) : Region := ⟨sp - BitVec.ofNat 64 room, room⟩

variable {s u w : S} {sp : Addr} {rest : List Region}

theorem slotsAt_range (h : room ≤ sp.toNat) :
    (slotsAt sp).toNat + 112 ≤ sp.toNat ∧ sp.toNat ≤ (slotsAt sp).toNat + room ∧
      (slotsAt sp).toNat ≤ (sp - 40 - (72 : BitVec 32).signExtend 64).toNat := by
  obtain ⟨le, diff, -⟩ := round_down (sp - 40 - (72 : BitVec 32).signExtend 64)
  have e : (sp - 40 - (72 : BitVec 32).signExtend 64).toNat + 112 = sp.toNat := by
    rw [show (72 : BitVec 32).signExtend 64 = (72 : BitVec 64) by decide]
    unfold room at h
    bv_omega
  unfold slotsAt room
  exact ⟨by omega, by omega, le⟩

theorem claim_sub (h : room ≤ sp.toNat) : Region.Sub (claim sp) (below sp) := by
  have := slotsAt_range h
  intro a ha
  simp only [claim, below, Region.Contains, room] at *
  bv_omega

theorem in_claim (h : room ≤ sp.toNat) {k n : Nat} (hk : n ≤ k ∧ k ≤ 40) :
    (claim sp).Contains (sp - BitVec.ofNat 64 k) n := by
  have := slotsAt_range h
  simp only [claim, Region.Contains, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem top_in (h : room ≤ sp.toNat) : (claim sp).Contains (slotsAt sp + BitVec.ofNat 64 64) 8 := by
  have := slotsAt_range h
  simp only [claim, Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  omega

def spilled : Nat → Reg
  | 8 => .rbx | 16 => .rbp | 24 => .r12 | 32 => .r13 | _ => .r14

def spills := [8, 16, 24, 32, 40]

def pushed (s : S) : Mem :=
  let sp := s.vg.gpr .rsp
  spills.foldl (fun m k => m.writeW (sp - BitVec.ofNat 64 k) (s.vg.gpr (spilled k))) s.vg.mem

def setup (s : S) : Mem := (pushed s).writeW (slotsAt (s.vg.gpr .rsp) + BitVec.ofNat 64 64) (s.vg.gpr .rsp)

theorem setup_frame (h : room ≤ (s.vg.gpr .rsp).toNat) : VG.Frame [claim (s.vg.gpr .rsp)] s.vg.mem (setup s) := by
  unfold setup pushed spills
  simp only [List.foldl_cons, List.foldl_nil]
  iterate 6 refine VG.Frame.writeW ?_ (List.mem_singleton_self _) _ ?_
  · exact .refl _ _
  iterate 5 · exact in_claim h (by decide)
  exact top_in h

/-- What the epilogue reads back. -/
structure Saved (s : S) (m : Mem) : Prop where
  top : m.readW (slotsAt (s.vg.gpr .rsp) + BitVec.ofNat 64 64) 64 = s.vg.gpr .rsp
  regs : ∀ k ∈ spills, m.readW (s.vg.gpr .rsp - BitVec.ofNat 64 k) 64 = s.vg.gpr (spilled k)

theorem setup_saved (h : room ≤ (s.vg.gpr .rsp).toNat) : Saved s (setup s) := by
  have := slotsAt_range h
  refine ⟨readW_writeW_self _ _ _, fun k hk => ?_⟩
  have b : 8 ≤ k ∧ k ≤ 40 := by simp only [spills, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  rw [setup, readW_writeW_sep _ _ _ _ (by
    simp only [Apart, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)]
  simp only [spills, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := no_recover (unfold Apart; bv_omega)) only [pushed, spills, List.foldl_cons, List.foldl_nil,
      spilled, BitVec.ofNat_eq_ofNat, readW_writeW_self, readW_writeW_sep]

theorem Saved.keep {m m' : Mem} (h : Saved s m) (hs : room ≤ (s.vg.gpr .rsp).toNat)
    (sep : (stateAt (s.vg.gpr .rdi)).Disjoint (claim (s.vg.gpr .rsp)))
    (hf : VG.Frame [stateAt (s.vg.gpr .rdi), slots (slotsAt (s.vg.gpr .rsp))] m m') : Saved s m' := by
  have := slotsAt_range hs
  have keep (b : Addr) (hb : (claim (s.vg.gpr .rsp)).Contains b 8)
      (off : 64 ≤ (b - slotsAt (s.vg.gpr .rsp)).toNat) : m'.readW b 64 = m.readW b 64 := by
    refine hf.readW (r := ⟨b, 8⟩) (by simp [Region.Contains]) ?_ (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · intro x hx hy
      refine sep x hy ?_
      simp only [Region.Contains, claim] at hx hb ⊢
      bv_omega
    · intro x hx hy
      simp only [Region.Contains, slots, claim] at hx hy hb
      bv_omega
  refine ⟨(keep _ (top_in hs) (by simp [Offset.add_sub_cancel_left])).trans h.top, fun k hk => ?_⟩
  have b : 8 ≤ k ∧ k ≤ 40 := by simp only [spills, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  refine (keep _ (in_claim hs b) ?_).trans (h.regs k hk)
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## Entry -/

structure Entered (s u : S) (rest : List Region) : Prop where
  work : working u 0 = digest u.vg.mem (s.vg.gpr .rdi)
  mem : u.vg.mem = setup s
  next : u.vg.gpr .r9 = s.vg.gpr .rsi
  count : u.vg.gpr .r10 = s.vg.gpr .rdx
  frame : frame u = (slotsAt (s.vg.gpr .rsp), s.vg.gpr .rdi, s.vg.rd, claim (s.vg.gpr .rsp) :: rest, s.lo,
    s.vg.gpr .r15, vectors s.vg, s.k)

def pushes : List Rind.X86_64.Instr := prologue.take 6
def reserve := (prologue.drop 6).take 6
def initial := prologue.drop 12

theorem prologue_split : prologue = (pushes ++ reserve) ++ initial := rfl

structure Pushed (s u : S) (rest : List Region) : Prop where
  sp : u.vg.gpr .rsp = s.vg.gpr .rsp - 40
  regs : ∀ r ∉ [Reg.rsp, .rax], u.vg.gpr r = s.vg.gpr r
  ax : u.vg.gpr .rax = s.vg.gpr .rsp
  mem : u.vg.mem = pushed s
  wr : u.vg.wr = ⟨s.vg.gpr .rsp - 40, 40⟩ :: rest
  other : (u.vg.rd, u.lo, vectors u.vg, u.k) = (s.vg.rd, s.lo, vectors s.vg, s.k)

set_option linter.unusedSimpArgs false

theorem pushes_run (hw : s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: rest) (hl : s.lo.toNat + room ≤ (s.vg.gpr .rsp).toNat) :
    ∃ u, Runs pushes s u ∧ Pushed s u rest := by
  unfold room at hl
  apply runs_of_eq
  · rw [execBlock_acc]
    rw [show pushes = [.vg (.mov .rax (.reg .rsp)), .push .rbx, .push .rbp, .push .r12, .push .r13, .push .r14]
      from rfl, execAcc_cons, Rind.X86_64.exec, VG.X86_64.exec]
    simp only [readSrc, Option.map_some, Option.bind_some]
    rw [execAcc_cons, push_of (rest := rest) (n := 0), execAcc_cons, push_of (rest := rest) (n := 8),
      execAcc_cons, push_of (rest := rest) (n := 16), execAcc_cons, push_of (rest := rest) (n := 24),
      execAcc_cons, push_of (rest := rest) (n := 32)]
    · rfl
    all_goals
      simp -implicitDefEqProofs only [gpr_setMem, wr_setMem, gpr_grow, wr_grow, gpr_setReg,
        wr_setReg, hw, reduceCtorEq, ↓reduceIte, Nat.reduceAdd, BitVec.sub_sub, ne_eq, not_false_eq_true]
    all_goals bv_omega
  · constructor <;> first
      | rfl
      | (intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp only [gpr_setMem, gpr_grow, gpr_setReg, hr, ↓reduceIte])
      | (simp -implicitDefEqProofs only [gpr_setMem, mem_setMem, wr_setMem, gpr_grow, mem_grow, wr_grow,
          gpr_setReg, mem_setReg, reduceCtorEq, ↓reduceIte, pushed, spills, spilled, List.foldl_cons,
          List.foldl_nil, BitVec.sub_sub]; rfl)

structure Reserved (s u : S) (rest : List Region) : Prop where
  mem : u.vg.mem = setup s
  next : u.vg.gpr .r9 = s.vg.gpr .rsi
  count : u.vg.gpr .r10 = s.vg.gpr .rdx
  frame : frame u = (slotsAt (s.vg.gpr .rsp), s.vg.gpr .rdi, s.vg.rd, claim (s.vg.gpr .rsp) :: rest, s.lo,
    s.vg.gpr .r15, vectors s.vg, s.k)

theorem vectors_grow (g : State) (v : Addr) (n : Nat) (rest : List Region) :
    vectors (grow g v n rest) = vectors g := rfl

local macro "reserve_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp -implicitDefEqProofs only [$xs,*, execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec, execAlu,
    readSrc, Option.bind_some, Option.map_some, State.ea, m, BitVec.ofInt_natCast, gpr_setReg, gpr_setFlags,
    gpr_arithFlags, gpr_setMem, mem_setReg, mem_setFlags, mem_setMem, wr_setReg, wr_setFlags, wr_setMem, rd_setReg,
    rd_setFlags, rd_setMem, gpr_grow, wr_grow, mem_grow, rd_grow, reduceCtorEq, and_self, or_true, true_or,
    ↓reduceIte])

theorem reserve_run (h : Pushed s u rest) (hl : s.lo.toNat + room ≤ (s.vg.gpr .rsp).toNat) :
    ∃ v, Runs reserve u v ∧ Reserved s v rest := by
  obtain ⟨size, top, le⟩ := slotsAt_range (sp := s.vg.gpr .rsp) (by omega)
  have reg : ∀ r, r ≠ .rsp ∧ r ≠ .rax → u.vg.gpr r = s.vg.gpr r := fun r hr => h.regs r (by simp [hr])
  have di := reg .rdi (by decide)
  have si := reg .rsi (by decide)
  have dx := reg .rdx (by decide)
  have r15 := reg .r15 (by decide)
  have other := h.other
  simp only [Prod.mk.injEq] at other
  obtain ⟨rd, lo, vec, k⟩ := other
  have e' : (s.vg.gpr .rsp - 40 - (72 : BitVec 32).signExtend 64).toNat + 72 = (s.vg.gpr .rsp - 40).toNat := by
    rw [show (72 : BitVec 32).signExtend 64 = (72 : BitVec 64) by decide]; unfold room at hl; bv_omega
  have e : (s.vg.gpr .rsp - 40).toNat + 40 = (s.vg.gpr .rsp).toNat := by unfold room at hl; bv_omega
  have r8 : s.lo.toNat ≤ (slotsAt (s.vg.gpr .rsp)).toNat := by omega
  have len : 40 + 72 + ((s.vg.gpr .rsp - 40 - (72 : BitVec 32).signExtend 64).toNat - (slotsAt (s.vg.gpr .rsp)).toNat) =
      (s.vg.gpr .rsp).toNat - (slotsAt (s.vg.gpr .rsp)).toNat := by omega
  have fold : (s.vg.gpr .rsp - 40 - (72 : BitVec 32).signExtend 64) &&& (-64 : BitVec 32).signExtend 64 =
    slotsAt (s.vg.gpr .rsp) := rfl
  apply runs_of_eq
  · rw [execBlock_acc, show reserve = [.vg (.mov .r8 (.reg .rdi)), .aluRsp .sub 72, .vg (.mov .r9 (.reg .rsi)),
      .aluRsp .and (-64), .vg (.mov .r10 (.reg .rdx)), .vg (.store (m .rsp 64) .rax)] from rfl]
    reserve_simp [h.sp]
    rw [moveSp_down (n := 40) (rest := rest)]
    · reserve_simp [h.sp]
      rw [moveSp_down (n := 40 + 72) (rest := rest)]
      · reserve_simp [h.sp]
        rw [store64_of]
        · rfl
        · apply inR List.mem_cons_self
          simp only [Offset.add_sub_cancel_left, BitVec.toNat_ofNat, fold, len]
          omega
      · reserve_simp [h.sp]
        rw [show (s.vg.gpr .rsp - 40).toNat - (s.vg.gpr .rsp - 40 - (72 : BitVec 32).signExtend 64).toNat = 72 by omega]
      · reserve_simp [h.sp, lo]
        exact ⟨r8, le⟩
    · reserve_simp [h.sp, h.wr]
    · reserve_simp [h.sp, lo]
      omega
  · constructor
    · reserve_simp [h.sp, h.mem, h.ax]; rfl
    · reserve_simp [si]
    · reserve_simp [dx]
    · reserve_simp [h.sp, frame, di, r15, rd, lo, k, vectors_setReg, vectors_setMem, vectors_setFlags,
        vectors_grow, vec, fold, len, claim]

/-- Load the five state words. -/
theorem initial_run (h : ∃ r ∈ s.vg.wr, r.Contains (s.vg.gpr .r8) 20) :
    ∃ u, Runs initial s u ∧ working u 0 = digest s.vg.mem (s.vg.gpr .r8) ∧ u.vg.mem = s.vg.mem ∧
      fixed u = fixed s := by
  obtain ⟨r, hr, hc⟩ := h
  have read : ∀ j < 5, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8 + BitVec.ofNat 64 (4 * j)) 4 :=
    fun j hj => readable ⟨r, hr, within (n := 5) hc hj⟩
  have five : List.range 5 = [0, 1, 2, 3, 4] := rfl
  apply runs_of_eq
  · rw [execBlock_acc, show initial = ((List.range 5).map fun j => mov (v 0 j) (.mem (m .r8 (4 * j)))) ++
      [.jmpAlign 16] from rfl]
    simp (disch := no_recover first
      | decide
      | ((try simp only [rd_setReg, wr_setReg]); apply read; decide)) only
      [five, List.map_cons, List.map_nil, List.cons_append, List.nil_append, mov, m, execAcc_cons, execAcc_nil,
       Rind.X86_64.exec, VG.X86_64.exec, readSrc32, State.ea, State.setReg32, load32_of, Option.map_some,
       Option.bind_some, different, mem_setReg, BitVec.ofInt_natCast]
    rfl
  · refine ⟨?_, rfl, rfl⟩
    simp (disch := decide) only [working, word, digest, five, List.map_cons, List.map_nil, at4, written,
      different, low_extend]

theorem entry_run (hw : s.vg.wr = [⟨s.vg.gpr .rsp, 0⟩, stateAt (s.vg.gpr .rdi)])
    (hl : s.lo.toNat + room ≤ (s.vg.gpr .rsp).toNat) :
    ∃ u, Runs prologue s u ∧ Entered s u [stateAt (s.vg.gpr .rdi)] := by
  obtain ⟨x, ex, hx⟩ := pushes_run hw hl
  obtain ⟨y, ey, hy⟩ := reserve_run hx hl
  have env := hy.frame
  simp only [frame, Prod.mk.injEq] at env
  obtain ⟨sp, r8, rd, wr, more⟩ := env
  obtain ⟨u, eu, work, mem, fix⟩ := initial_run (s := y)
    ⟨_, by rw [wr]; exact .tail _ (.head _), by simp [r8, stateAt, Region.Contains]⟩
  simp only [fixed, Prod.mk.injEq] at fix
  obtain ⟨sp', r8', r9, r10, rd', wr', more'⟩ := fix
  refine ⟨u, (ex.append ey).append eu, by rw [work, mem, r8], mem.trans hy.mem, r9.trans hy.next,
    r10.trans hy.count, ?_⟩
  simp only [frame, sp', r8', rd', wr', more', sp, r8, rd, wr, more]

/-! ## Exit -/

/-- The epilogue's addresses. -/
def exitLeaks (sp : Addr) : List Leak :=
  .addr (slotsAt sp + BitVec.ofNat 64 64) :: [40, 32, 24, 16, 8].map fun k => .addr (sp - BitVec.ofNat 64 k)

structure Exited (s u w : S) (rest : List Region) : Prop where
  saved : ∀ r ∈ calleeSaved, w.vg.gpr r = s.vg.gpr r
  mem : VG.Frame [claim (s.vg.gpr .rsp)] u.vg.mem w.vg.mem
  other : (w.vg.wr, w.vg.rd, vectors w.vg, w.k) = (⟨s.vg.gpr .rsp, 0⟩ :: rest, s.vg.rd, vectors s.vg, s.k)

theorem neg_disp (a : Addr) (k : Nat) : a + BitVec.ofInt 64 (-(k : Int)) = a - BitVec.ofNat 64 k := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]

theorem exit_run (env : frame u = (slotsAt (s.vg.gpr .rsp), s.vg.gpr .rdi, s.vg.rd, claim (s.vg.gpr .rsp) :: rest,
      s.lo, s.vg.gpr .r15, vectors s.vg, s.k))
    (hs : room ≤ (s.vg.gpr .rsp).toNat) (h : Saved s u.vg.mem) :
    ∃ w, execBlock I epilogue u = some (w, exitLeaks (s.vg.gpr .rsp)) ∧ Exited s u w rest := by
  simp only [frame, Prod.mk.injEq] at env
  obtain ⟨sp, -, rd, wr, -, r15, vec, k⟩ := env
  have read {b : Addr} (hb : (claim (s.vg.gpr .rsp)).Contains b 8) : InRegions (u.vg.rd ++ u.vg.wr) b 8 := by
    rw [wr]
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, hb⟩
  have top := read (top_in hs)
  have regs (k : Nat) (hk : 8 ≤ k ∧ k ≤ 40) := read (in_claim hs hk)
  have ht := h.top
  have hr := h.regs
  have size := (slotsAt_range hs).1
  apply ex_of_eq
  · rw [execBlock_acc]
    simp -implicitDefEqProofs (disch := no_recover first | assumption | decide |
      ((try simp only [rd_setReg, wr_setReg]); first | exact top | (apply regs; decide))) only
      [epilogue, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs,
       readSrc, State.ea, m, srcAddrs, sp, ht, hr, gpr_setReg, mem_setReg, load64_of, Option.bind_some,
       Option.map_some, BitVec.ofInt_natCast, show BitVec.ofInt 64 0 = 0 from rfl, ofNat_zero, add_zero',
       show ∀ a, a + BitVec.ofInt 64 (-40) = a - BitVec.ofNat 64 40 from fun a => neg_disp a 40,
       show ∀ a, a + BitVec.ofInt 64 (-32) = a - BitVec.ofNat 64 32 from fun a => neg_disp a 32,
       show ∀ a, a + BitVec.ofInt 64 (-24) = a - BitVec.ofNat 64 24 from fun a => neg_disp a 24,
       show ∀ a, a + BitVec.ofInt 64 (-16) = a - BitVec.ofNat 64 16 from fun a => neg_disp a 16,
       show ∀ a, a + BitVec.ofInt 64 (-8) = a - BitVec.ofNat 64 8 from fun a => neg_disp a 8,
       reduceCtorEq, ↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [moveSp_up _ (s.vg.gpr .rsp) (slotsAt (s.vg.gpr .rsp)) (k := 0) (rest := rest)]
    · rfl
    · simp only [wr_setReg, wr, claim, Nat.zero_add]
    · exact sp
    · omega
  · rfl
  · refine ⟨?_, lose_frame _ _ _ _, ?_⟩
    · intro r hr
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact r15
    · rw [← vec, ← k, ← rd]; rfl

/-! ## The routine -/

def count (s : S) := (s.vg.gpr .rdx).toNat
def state (s : S) := stateAt (s.vg.gpr .rdi)
def input (s : S) : Region := ⟨s.vg.gpr .rsi, 64 * count s⟩

structure Pre (s : S) : Prop where
  some : count s ≠ 0
  room : s.lo.toNat + sha1.room ≤ (s.vg.gpr .rsp).toNat
  wr : s.vg.wr = [⟨s.vg.gpr .rsp, 0⟩, state s]
  rd : ∃ r ∈ s.vg.rd, r.Contains (s.vg.gpr .rsi) (64 * count s)
  state : (sha1.state s).Disjoint (below (s.vg.gpr .rsp))
  input : (sha1.input s).Disjoint (below (s.vg.gpr .rsp))
  data : (sha1.input s).Disjoint (sha1.state s)

structure Post (s u : S) : Prop where
  state : digest u.vg.mem (s.vg.gpr .rdi) =
    (blocks 64 (memoryBytes s.vg.mem (s.vg.gpr .rsi) (64 * count s))).foldl rind.spec.sha1.compress
      (digest s.vg.mem (s.vg.gpr .rdi))
  mem : VG.Frame [sha1.state s, below (s.vg.gpr .rsp)] s.vg.mem u.vg.mem
  saved : ∀ r ∈ calleeSaved, u.vg.gpr r = s.vg.gpr r
  other : (u.vg.wr, u.vg.rd, vectors u.vg, u.k) = (s.vg.wr, s.vg.rd, vectors s.vg, s.k)

/-- Only the three arguments and the stack pointer are public. -/
def Pub (s s' : S) : Prop := ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rsp], s.vg.gpr r = s'.vg.gpr r

theorem Post.abi (h : Post s u) : ∀ r ∉ [Reg.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11],
    u.vg.gpr r = s.vg.gpr r := by
  intro r hr
  apply h.saved
  cases r <;> simp [calleeSaved] at hr ⊢

theorem Pre.ready (h : Pre s) (e : Entered s u [stateAt (s.vg.gpr .rdi)]) : Ready u (count s) := by
  have hs : sha1.room ≤ (s.vg.gpr .rsp).toNat := by have := h.room; omega
  have ranges := slotsAt_range hs
  have env := e.frame
  simp only [frame, Prod.mk.injEq] at env
  obtain ⟨sp, r8, rd, wr, -⟩ := env
  have inner : Region.Sub (slots (slotsAt (s.vg.gpr .rsp))) (below (s.vg.gpr .rsp)) :=
    fun a ha => claim_sub hs a (by simp only [Region.Contains, slots, claim] at ha ⊢; omega)
  refine ⟨by rw [e.count]; simp [count], (s.vg.gpr .rdx).isLt, by rw [e.work, r8], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sp, r8, rd, wr, e.next]
  · exact ⟨_, .head _, by simp only [claim, Region.Contains, BitVec.sub_self]; simp; omega⟩
  · exact ⟨_, .tail _ (.head _), by simp [stateAt, Region.Contains]⟩
  · exact h.rd
  · exact h.state.sub_right inner
  · exact h.input.sub_right inner
  · exact h.data

theorem run (h : Pre s) : ∃ a t₀ b t₁ w, execBlock I prologue s = some (a, t₀) ∧
    Exec I (.loop (.block Rind.X86_64.Sha1.block) (.vg .ne)) a t₁ b ∧
    execBlock I epilogue b = some (w, exitLeaks (s.vg.gpr .rsp)) ∧ Post s w := by
  have hs : sha1.room ≤ (s.vg.gpr .rsp).toNat := by have := h.room; omega
  obtain ⟨a, ⟨t₀, ha⟩, e⟩ := entry_run h.wr h.room
  have ready := h.ready e
  have env := e.frame
  simp only [frame, Prod.mk.injEq] at env
  obtain ⟨sp, r8, rd, wr, -⟩ := env
  obtain ⟨n, hn⟩ : ∃ n, count s = n + 1 := ⟨count s - 1, by have := h.some; omega⟩
  rw [hn] at ready
  obtain ⟨t₁, b, hb, d⟩ := loop_run n a ready
  have state := d.state
  have mem := d.mem
  rw [r8, e.next, ← hn] at state
  rw [r8, sp] at mem
  have entryMem : VG.Frame [below (s.vg.gpr .rsp)] s.vg.mem a.vg.mem := by
    rw [e.mem]; exact (setup_frame hs).sub (by simpa using claim_sub hs)
  have inner : Region.Sub (slots (slotsAt (s.vg.gpr .rsp))) (below (s.vg.gpr .rsp)) :=
    fun a ha => claim_sub hs a (by
      have := slotsAt_range hs
      simp only [Region.Contains, slots, claim] at ha ⊢; omega)
  have saved := (setup_saved hs).keep (m' := b.vg.mem) hs (h.state.sub_right (claim_sub hs))
    (by rw [← e.mem]; exact mem)
  obtain ⟨w, hw, x⟩ := exit_run (d.frame.trans e.frame) hs saved
  have exitMem : VG.Frame [below (s.vg.gpr .rsp)] b.vg.mem w.vg.mem := x.mem.sub (by simpa using claim_sub hs)
  refine ⟨a, t₀, b, t₁, w, ha, hb, hw, ?_, ?_, x.saved, ?_⟩
  · rw [digest_keep exitMem fun _ hr => List.mem_singleton.mp hr ▸ h.state, state,
      digest_keep entryMem fun _ hr => List.mem_singleton.mp hr ▸ h.state,
      memoryBytes_keep entryMem fun _ hr => List.mem_singleton.mp hr ▸ h.input]
  · refine ((entryMem.mono (by simp)).trans (mem.sub ?_)).trans (exitMem.mono (by simp))
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨_, .inl rfl, fun _ => id⟩, ⟨_, .inr rfl, inner⟩⟩
  · rw [x.other, h.wr]; rfl

def witness : S where
  vg := { gpr := fun r => if r = .rsi then 512 else if r = .rdx then 1 else if r = .rsp then 4096 else 0,
          cf := none, zf := none, sf := none, of := none, mem := fun _ => 0,
          rd := [⟨512, 64⟩], wr := [⟨4096, 0⟩, stateAt 0] }
  lo := 0

theorem pre_witness : Pre witness := by
  refine ⟨by decide, by decide, rfl, ⟨_, .head _, by decide⟩, ?_, ?_, ?_⟩
  all_goals
    intro x hx hy
    simp [Region.Contains, state, input, below, stateAt, count, sha1.room, witness] at hx hy
    bv_omega

set_option maxRecDepth 100000 in
/-- From any state the calling convention allows, the routine compresses each whole block into the
state, writes nothing else but its stack, and leaks only its three arguments and `rsp`. -/
theorem correct : (∀ s, Pre s → ∃ t u, Exec I prog s t u ∧ Post s u) ∧ ConstantTime I Pre Pub prog ∧
    ∃ s, Pre s := by
  refine ⟨fun s h => ?_, fun s s' t t' u u' h h' pub e e' => ?_, _, pre_witness⟩
  · obtain ⟨_, _, _, _, w, a, b, c, post⟩ := run h
    exact ⟨_, w, .seq (.block a) (.seq b (.block c)), post⟩
  · obtain ⟨_, t₀, _, t₁, _, a, b, c, -⟩ := run h
    obtain ⟨_, t₀', _, t₁', _, a', b', c', -⟩ := run h'
    rw [(exec_det e (.seq (.block a) (.seq b (.block c)))).1,
      (exec_det e' (.seq (.block a') (.seq b' (.block c')))).1]
    have agree : taint.Agree [] (taint.entry [.rdi, .rsi, .rdx, .rsp]) s s' := by
      refine .of_agreeV ⟨fun r hr => pub r ?_, ?_, ?_, by simp⟩ rfl
      · cases r <;> first | decide | exact absurd hr (by decide)
      all_goals exact fun h => absurd h (by decide)
    have check : (taint.check [] (.seq (.block prologue) (.loop (.block Rind.X86_64.Sha1.block) (.vg .ne)))
        (taint.entry [.rdi, .rsi, .rdx, .rsp])).isSome = true := by decide +kernel
    obtain ⟨_, ok⟩ := Option.isSome_iff_exists.mp check
    have eq := (taint.check_sound ok agree (.seq (.block a) b) (.seq (.block a') b')).1
    rw [← List.append_assoc, ← List.append_assoc, eq, pub .rsp (by decide)]

end rind.x86_64.sha1

/-- info: 'rind.x86_64.sha1.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.sha1.correct
