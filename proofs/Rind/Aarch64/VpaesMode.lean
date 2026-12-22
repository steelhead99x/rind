module
public import Rind.Aarch64.VpaesCounter
public import Rind.Aarch64.AesGcm8x192Memory
public import VerifiedGarbage.Proof.Framework.Semantics
@[expose] public section

/-! State shared by the in-place CTR and CBC loops. The memory after i
blocks differs from the memory after saving the frame only in those
blocks. CBC encryption carries its last output and CBC decryption its
last input. CTR carries the low 32 bits of the counter. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale
open rind.aarch64.gcm8x192 (storeBlocks storeBlocks_other read_storeBlocks)

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

namespace Job

def cipher (j : Job) := aes j.mode.inverse j.alg j.ks
def chain (j : Job) : Nat → Quad32
  | 0 => j.iv0
  | i+1 => if j.mode = .enc then j.cipher (j.block i ^^^ j.chain i) else j.block i

def out (j : Job) (i : Nat) :=
  match j.mode with
  | .ctr => j.block i ^^^ j.cipher (counter j.iv0 i)
  | .enc => j.cipher (j.block i ^^^ j.chain i)
  | .dec => j.cipher (j.block i) ^^^ j.chain i

def mem (j : Job) := storeBlocks j.start.vg.mem j.data j.out

end Job

/-- Registers that survive each load, core call, and store. Only
CBC encryption uses the small frame and must keep v8 through v15. -/
structure Regs (j : Job) (s : S) : Prop where
  gpr : ∀ r ∈ preserved, r ≠ .x30 → s.vg.gpr r = j.start.vg.gpr r
  vec : j.mode = .enc → ∀ r ∈ preservedV, s.vg.v r = j.start.vg.v r
  sp : s.vg.sp = j.sp
  fp : s.x29 = j.start.x29
  rd : s.vg.rd = j.start.vg.rd
  wr : s.vg.wr = j.start.vg.wr
  table : s.vg.syms consts = j.table
  key : s.vg.gpr .x2 = j.key
  iv : s.vg.gpr .x4 = j.iv
  hot : Preheated j.mode.inverse s

structure Walk (j : Job) (i : Nat) (s : S) : Prop extends Regs j s where
  mem : s.vg.mem = j.mem i
  dst : s.vg.gpr .x1 = j.ptr i
  left : s.vg.gpr .x12 = j.left i

structure AtBlock (j : Job) (i : Nat) (s : S) : Prop extends Walk j i s where
  src : s.vg.gpr .x0 = j.ptr i

variable {j : Job} {i k : Nat} {s u : S}

theorem ptr_next (l : Layout) (i : Nat) : l.ptr i + 16 = l.ptr (i+1) := row_next _ _
theorem ptr_pair (l : Layout) (i : Nat) : l.ptr i + 32 = l.ptr (i+2) := by
  rw [← ptr_next, ← ptr_next, BitVec.add_assoc]; rfl

theorem Valid.other (h : Valid j) (hi : i ≤ j.n) (x : Addr) (hx : ¬(x-j.data).toNat < 16*i) :
    j.mem i x = j.start.vg.mem x :=
  storeBlocks_other _ _ _ _ i (by have := h.bound; omega) (by omega)

theorem Valid.read (h : Valid j) (hi : i ≤ k) (hk : k < j.n) : (j.mem i).read (j.ptr k) 16 = j.block k := by
  have hb := h.bound
  apply Mem.read_congr
  intro r hr
  apply h.other (hi.trans hk.le)
  unfold Layout.ptr rowAddr
  bv_omega

theorem Valid.written (h : Valid j) (hi : i < j.n) : (j.mem j.n).read (j.ptr i) 16 = j.out i :=
  read_storeBlocks _ _ _ _ h.bound _ hi

theorem Valid.away (h : Valid j) (hi : i ≤ j.n) {a : Addr} {n : Nat}
    (sep : Mem.Sep a n j.data (16*j.n)) (hn : n < 2^64) :
    (j.mem i).read a n = j.start.vg.mem.read a n :=
  read_away (h.other hi) (fun x hx hy => sep x hx (by omega)) hn

theorem Walk.core (p : Walk j i s) (h : Valid j) (hi : i ≤ j.n) : CorePre j.mode.inverse s j.count j.keys := by
  have hn := nr_bounds j.alg
  refine ⟨⟨?_, ?_⟩, by rw [p.table]; exact h.aligned, p.hot, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [p.rd,p.wr,p.table]; exact h.table
  · intro k hk
    rw [p.table,p.mem]
    exact (h.away hi (sep_sub h.safeTable (16*k) 16 (by omega)) (by decide)).trans (h.row _ hk)
  · unfold Job.count; cases j.alg <;> simp [sizeOk,nr]
  · rw [p.rd,p.wr,p.key]; exact h.key
  · rw [p.key,p.mem]
    exact (h.away hi (sep_sub h.safeKey 240 4 (by decide)) (by decide)).trans h.rounds
  · intro k hk
    unfold Job.count at hk
    rw [p.key,p.mem]
    exact (h.away hi (sep_sub h.safeKey (16*k) 16 (by omega)) (by decide)).trans (h.word _ (by omega))

theorem Regs.step {vs gs} (p : Regs j s) (f : Frame s u vs gs)
    (hv : ∀ v ∈ vs, v.index ≤ 15 ∧ (j.mode = .enc → v.index < 8))
    (hg : ∀ r ∈ gs, r ∈ [Reg.x0,.x1,.x6,.x7,.x12]) : Regs j u := by
  refine ⟨?_, ?_, f.sp.trans p.sp, f.x29.trans p.fp, f.rd.trans p.rd, f.wr.trans p.wr,
    (congrFun f.syms _).trans p.table, ?_, ?_, ?_⟩
  · intro r hr ne
    exact (f.gpr _ (fun m => by have := hg _ m; cases r <;> contradiction)).trans (p.gpr _ hr ne)
  · intro e v hr
    exact (f.v _ (fun m => by have := (hv _ m).2 e; cases v <;> contradiction)).trans (p.vec e _ hr)
  · exact (f.gpr _ (fun m => by have := hg _ m; contradiction)).trans p.key
  · exact (f.gpr _ (fun m => by have := hg _ m; contradiction)).trans p.iv
  · have hot := p.hot
    have same (r : VReg) (hr : 17 ≤ r.index) : u.vg.v r = s.vg.v r :=
      f.v r (fun m => by have := (hv _ m).1; omega)
    unfold Preheated at hot ⊢
    split at hot <;> split <;> try contradiction
    all_goals cases hot; constructor <;> rw [same _ (by decide)] <;> assumption

theorem Walk.load {vs} (p : Walk j i s) (f : Frame s u vs [.x0]) (mem : u.vg.mem = s.vg.mem)
    (hv : ∀ v ∈ vs, v.index ≤ 15 ∧ (j.mode = .enc → v.index < 8)) : Walk j i u :=
  ⟨p.toRegs.step f hv (by decide), mem.trans p.mem, (f.gpr .x1 (by decide)).trans p.dst,
    (f.gpr .x12 (by decide)).trans p.left⟩

theorem Walk.write (p : Walk j i s) (h : Valid j) (hk : i+k < j.n) :
    InRegions s.vg.wr (j.ptr (i+k)) 16 := by
  rw [p.wr]
  exact InRegions.sub h.write (16*(i+k)) 16 (by omega)


/-- For each public layout there is at most one trace of a given
core. Choose it once so the loops can compose traces by concatenation. -/
def Layout.matchesCore (l : Layout) (s : S) :=
  s.vg.gpr .x2 = l.key ∧ count s = BitVec.ofNat 32 (nr l.alg - 1) ∧
    s.vg.syms consts = l.table ∧ s.vg.sp = l.sp

theorem unique_core (l : Layout) (pair : Bool) :
    ∃ t, ∀ s u t', l.matchesCore s → Exec I (coreCode l.mode.inverse pair) s t' u → t' = t := by
  by_cases e : ∃ t s u, l.matchesCore s ∧ Exec I (coreCode l.mode.inverse pair) s t u
  · obtain ⟨t,s,u,h,ex⟩ := e
    have check : checkedCore (coreCode l.mode.inverse pair) := by
      apply cores_checked
      cases l.mode.inverse <;> cases pair <;> simp [coreCode]
    refine ⟨t, fun v w r g f => core_constant_time _ check _ _ _ _ _ _ trivial trivial ?_ f ex⟩
    exact ⟨g.1.trans h.1.symm, g.2.1.trans h.2.1.symm, g.2.2.1.trans h.2.2.1.symm, g.2.2.2.trans h.2.2.2.symm⟩
  · exact ⟨[], fun s u t h ex => False.elim (e ⟨t,s,u,h,ex⟩)⟩

noncomputable def Layout.coreTrace (l : Layout) (pair : Bool) := (unique_core l pair).choose

theorem Walk.call (p : Walk j i s) (h : Valid j) (hi : i ≤ j.n) (pair : Bool)
    (safe : j.mode = .enc → pair = false) (callee : String) :
    ∃ u, Exec I (.call callee (coreCode j.mode.inverse pair)) s (j.coreTrace pair) u ∧
      Walk j i u ∧ u.vg.gpr .x0 = s.vg.gpr .x0 ∧
      u.vg.v .v0 = j.cipher (s.vg.v (input pair)) ∧ (pair → u.vg.v .v1 = j.cipher (s.vg.v .v15)) ∧
      u.vg.gpr .x6 = s.vg.gpr .x6 ∧ ∀ r ∉ scratch pair, u.vg.v r = s.vg.v r := by
  have pre := p.core h hi
  obtain ⟨t, u, e, out, second, f, hot, v⟩ := core_call pair callee j.alg j.ks pre
  obtain ⟨a, run, gpr, sp, syms, mem⟩ := taint.direct_call e
  have key := gpr .x2 (by decide) (by decide) (by decide)
  have trace : t = j.coreTrace pair := (unique_core _ _).choose_spec a u t
    ⟨key.trans p.key, by rw [count, mem, key]; exact pre.schedule.rounds,
      (congrFun syms _).trans p.table, sp.trans p.sp⟩ run
  rw [trace] at e
  refine ⟨u,e,⟨⟨?_, ?_, f.sp.trans p.sp, f.fp.trans p.fp, f.rd.trans p.rd, f.wr.trans p.wr,
    (congrFun f.syms _).trans p.table, (f.gpr .x2 (by decide)).trans p.key,
    (f.gpr .x4 (by decide)).trans p.iv, hot⟩, f.mem.trans p.mem, (f.gpr .x1 (by decide)).trans p.dst,
    (f.gpr .x12 (by decide)).trans p.left⟩, f.gpr .x0 (by decide), out, second, f.gpr .x6 (by decide), v⟩
  · intro r hr ne
    exact (f.gpr r (by cases r <;> first | decide | contradiction)).trans (p.gpr _ hr ne)
  · intro enc r hr
    exact (v r (by rw [safe enc]; cases r <;> first | decide | contradiction)).trans (p.vec enc _ hr)

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.Walk.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.Walk.call

/-- info: 'rind.aarch64.vpaes.Valid.written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.Valid.written
