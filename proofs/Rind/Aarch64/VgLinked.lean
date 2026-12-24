module
public import Rind.Aarch64.Sail
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Framework.AArch64.Syms

@[expose] public section
namespace ArmPilot.Routine.Linked
open VG VG.AArch64

/-- Table contents are part of the image, disjoint from writable buffers
and the maximum simultaneous frame depth of this invocation. -/
abbrev Tables := String → List Addr → Prop

structure Valid (im : Image) (tables : Tables) (s : State) (depth : Nat) : Prop where
  symbols : s.syms = im.symbols
  aligned : s.sp.toNat % 16 = 0
  bound : 16 * depth < 2^64
  immutable : ∀ m, Frame (s.wr ++ [below s.sp (16 * depth)]) s.mem m →
    ∀ name ws, tables name ws → Static { s with mem := m } name ws

variable {im : Image} {tables : Tables} {s b : State} {n k : Nat} {c d : Prog isa}
  {p q r : Addr} {t : List Leak} {xs : List Addr}

theorem Valid.limit (v : Valid im tables s n) (le : k ≤ n) : Valid im tables s k :=
  ⟨v.symbols, v.aligned, by have := v.bound; omega, fun m f => v.immutable m
    (AArch64.Frame.below_mono f (by omega) v.bound)⟩

theorem Valid.after (v : Valid im tables s n) (run : Consumes c s t b xs)
    (le : c.aarch64Depth ≤ n) : Valid im tables b n := by
  have e := run b.unknowns
  have sym : b.syms = s.syms := by exact (AArch64.Exec.syms (s := { s with unknowns := supply xs b.unknowns }) e)
  have wr : b.wr = s.wr := (AArch64.Exec.rdwr e).2.1
  have sp : b.sp = s.sp := AArch64.Exec.sp (s := { s with unknowns := supply xs b.unknowns }) e
  have mem : Frame (s.wr ++ [below s.sp (16 * c.aarch64Depth)]) s.mem b.mem :=
    AArch64.Exec.frameSp (s := { s with unknowns := supply xs b.unknowns }) e (v.limit le).bound
  refine ⟨sym.trans v.symbols, by rw [sp]; exact v.aligned, v.bound, ?_⟩
  intro m f name ws h
  rw [wr, sp] at f
  have base := v.immutable m ((AArch64.Frame.below_mono mem (by omega) v.bound).trans f) name ws h
  simpa only [Static, sym] using base

theorem Valid.push {i : Instr} (v : Valid im tables s (n + i.frameUnits))
    (ok : AArch64.push i s = some b) (aligned : b.sp.toNat % 16 = 0) :
    Valid im tables b n := by
  have bound := v.bound
  obtain ⟨size, head, sp⟩ := push_sp ok
  have shape : size = 16 * i.frameUnits ∧ b.wr = ⟨b.sp,size⟩ :: s.wr ∧
      Frame [⟨b.sp,size⟩] s.mem b.mem := by
    cases i <;> simp only [AArch64.push, reduceCtorEq] at ok
    all_goals split at ok <;> cases ok
    all_goals simp only [List.head?_cons, Option.some.injEq, Region.mk.injEq] at head
    case push r =>
      obtain rfl := head.2
      exact ⟨rfl, rfl, Frame.write (.refl _ _) (List.mem_singleton_self _) _
        (by simp [Region.Contains])⟩
    case alloc bytes h =>
      exact ⟨by simp only [Instr.frameUnits]; omega, by rw [← head.2], .refl _ _⟩
  obtain ⟨rflSize, wr, mem⟩ := shape
  rw [Nat.mul_add, ← rflSize] at bound
  have sub : Region.Sub ⟨b.sp,size⟩ (below s.sp (16*n + size)) := by
    rw [sp]; exact below_sub (by omega) bound
  have inner : Region.Sub (below b.sp (16*n)) (below s.sp (16*n + size)) := by
    intro x hx
    simp only [Region.Contains, sp, BitVec.sub_sub, ← BitVec.ofNat_add] at hx ⊢
    rw [Nat.add_comm size] at hx
    omega
  refine ⟨(push_syms ok).trans v.symbols, aligned, by omega, ?_⟩
  intro m f name ws h
  rw [wr] at f
  have base := v.immutable m (by
    rw [Nat.mul_add, ← rflSize]
    refine Frame.trans (Frame.sub mem ?_) (Frame.sub f ?_)
    · intro y hy; obtain rfl := List.mem_singleton.mp hy
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), sub⟩
    · intro y hy
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | hy | rfl
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), sub⟩
      · exact ⟨_, List.mem_append_left _ hy, fun _ h => h⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), inner⟩) name ws h
  simpa only [Static, push_syms ok] using base

def Total (code : Prog isa) (s : State) (n : Nat) : Prop :=
  ∀ u, ∃ t b, Exec isa code { s with unknowns := u } t b ∧ t.length ≤ n

/-- A run logs `data` and leaves the two registers VG's states omit, x18 and the frame pointer. -/
structure Logs (a z : Machine) (data : List Addr) : Prop where
  trace : z.trace = a.trace ++ data
  x18 : z.x 18 = a.x 18
  x29 : z.x 29 = a.x 29

theorem Logs.trans {a m z : Machine} {x y : List Addr} (l : Logs a m x) (r : Logs m z y) : Logs a z (x ++ y) :=
  ⟨by rw [r.trace, l.trace, List.append_assoc], r.x18.trans l.x18, r.x29.trans l.x29⟩

theorem _root_.ArmPilot.VGEffects.logs {s : State} {a z : Machine} {x : List Addr} {pc : Addr}
    (h : VGEffects s a z x pc) : Logs a z x := ⟨h.trace, h.x18, h.x29⟩

/-- Every possible continuation can use the remaining input stream.
Only the constructed prefix depends on the concrete machine. -/
def Lifts (im : Image) (tables : Tables) (code : Prog isa) (start stop : Addr) : Prop :=
  ∃ D, UniqueTrace D ∧ ∀ s a n, Related s a → Valid im tables s code.aarch64Depth →
    a.pc = start → Total code s n →
    ∃ t b xs pcs z, Consumes code s t b xs ∧ SailExec im a pcs z ∧ Related b z ∧ z.pc = stop ∧
      ∃ data, D t pcs data ∧ Logs a z data

theorem Lifts.seq (left : Lifts im tables c p q) (right : Lifts im tables d q r) :
    Lifts im tables (.seq c d) p r := by
  obtain ⟨D, hd, left⟩ := left
  obtain ⟨E, he, right⟩ := right
  refine ⟨Chain D E, hd.chain he, ?_⟩
  intro s a n rel valid pc total
  simp only [Code.aarch64Depth] at valid
  have first : Total c s n := by
    intro u
    obtain ⟨_, _, e, h⟩ := total u
    cases e with
    | seq x y => exact ⟨_, _, x, by rw [List.length_append] at h; omega⟩
  obtain ⟨t, b, xs, l, m, run, steps, rb, pm, x, dx, tx⟩ :=
    left s a n rel (valid.limit (Nat.le_max_left ..)) pc first
  have second : Total d b n := by
    intro u
    obtain ⟨_, _, e, h⟩ := total (supply xs u)
    cases e with
    | seq x y =>
      rw [List.length_append] at h
      rw [(x.det (run u)).2] at y
      exact ⟨_, _, y, by omega⟩
  have vb := (valid.after run (Nat.le_max_left ..)).limit (Nat.le_max_right ..)
  obtain ⟨v, f, ys, k, z, run', steps', rf, pz, y, dy, ty⟩ := right b m n rb vb pm second
  exact ⟨_, _, _, _, _, run.seq run', .seq steps steps', rf, pz, _, .join dx dy, tx.trans ty⟩

/-- A branch at the loop latch takes the back edge exactly on true. -/
theorem Lifts.loop {cond : Cond} {w : BitVec 32} {off : Int}
    (body : Lifts im tables c p q) (fetch : im.fetch q = some w)
    (test : BranchAt (.vg cond) off w) (back : q + BitVec.ofInt 64 (4 * off) = p) :
    Lifts im tables (.loop c cond) p (q + 4) := by
  obtain ⟨D, hd, body⟩ := body
  refine ⟨Repeat q D, hd.repeat q, ?_⟩
  intro s a n rel valid pc total
  induction n using Nat.strongRecOn generalizing s a with
  | ind n ih =>
    have first : Total c s n := by
      intro u
      obtain ⟨_, _, e, h⟩ := total u
      cases e with
      | loopNext x _ _ | loopExit x _ => exact ⟨_, _, x, by simp at h; omega⟩
    obtain ⟨t, b, xs, l, m, run, steps, rb, pm, x, dx, tx⟩ := body s a n rel valid pc first
    have phase (u : Inputs) : ∃ flag, isa.eval cond ({ b with unknowns := u }) = some flag ∧
        (flag = true → ∃ v f, Exec isa (.loop c cond) ({ b with unknowns := u }) v f ∧ v.length < n) := by
      obtain ⟨_, _, e, h⟩ := total (supply xs u)
      cases e with
      | loopExit x test =>
        rw [(x.det (run u)).2] at test
        exact ⟨false, test, by simp⟩
      | loopNext x test y =>
        rw [(x.det (run u)).2] at test y
        exact ⟨true, test, fun _ => ⟨_, _, y, by simp at h; omega⟩⟩
    have stable (u : Inputs) : isa.eval cond ({ b with unknowns := u }) = isa.eval cond b := by
      cases cond <;> rfl
    obtain ⟨flag, eval, _⟩ := phase b.unknowns
    rw [stable] at eval
    have take := test ⟨b, 0⟩ m flag rb eval
    have path := SailExec.seq steps (.word (pm ▸ fetch : im.fetch m.pc = some w) take)
    cases flag with
    | false =>
      refine ⟨t ++ [.branch false], b, xs, _, _, ?_, path, ?_, ?_, x, by rw [pm]; exact .done dx, ⟨tx.trace, tx.x18, tx.x29⟩⟩
      · intro tail
        exact .loopExit (run tail) ((stable tail).trans eval)
      · exact ⟨rb.gpr, rb.sp, rb.nzcv, rb.dit, rb.low, rb.mem⟩
      · simp [target, pm]
    | true =>
      have rest : Total (.loop c cond) b (n - 1) ∧ 0 < n := by
        have more (u : Inputs) : ∃ v f, Exec isa (.loop c cond) ({ b with unknowns := u }) v f ∧ v.length < n := by
          obtain ⟨x, hx, next⟩ := phase u
          exact next (Option.some.inj (hx.symm.trans ((stable u).trans eval)))
        obtain ⟨_, _, _, hn⟩ := more b.unknowns
        refine ⟨fun u => ?_, by omega⟩
        obtain ⟨v, f, y, h⟩ := more u
        exact ⟨v, f, y, by omega⟩
      obtain ⟨v, f, ys, k, z, next, path', rf, pz, y, dy, ty⟩ :=
        ih (n - 1) (by have := rest.2; omega) b (target m off true)
          ⟨rb.gpr, rb.sp, rb.nzcv, rb.dit, rb.low, rb.mem⟩ (valid.after run (Nat.le_refl _)) (by simp [target, pm, back]) rest.1
      refine ⟨t ++ .branch true :: v, f, xs ++ ys, _, _, ?_, .seq path path', rf, pz,
        x ++ y, by rw [pm]; exact .more dx dy, .trans (m := target m off true) ⟨tx.trace, tx.x18, tx.x29⟩ ty⟩
      intro tail
      rw [supply_append]
      exact .loopNext (run _) ((stable _).trans eval) (next _)

theorem Lifts.branch {cond : Cond} {w : BitVec 32} {off : Int}
    (fetch : im.fetch p = some w) (test : BranchAt (.vg cond) off w)
    (yes : Lifts im tables c (p + BitVec.ofInt 64 (4 * off)) r)
    (no : Lifts im tables d (p + 4) r) : Lifts im tables (.ite cond c d) p r := by
  obtain ⟨D, hd, yes⟩ := yes
  obtain ⟨E, he, no⟩ := no
  refine ⟨Choice p D E, hd.choice p he, ?_⟩
  intro s a n rel valid pc total
  have stable (u : Inputs) : isa.eval cond ({ s with unknowns := u }) = isa.eval cond s := by
    cases cond <;> rfl
  have flag : ∃ x, isa.eval cond s = some x := by
    obtain ⟨_, _, run, _⟩ := total s.unknowns
    cases run with
    | iteT e _ | iteF e _ => exact ⟨_, e⟩
  obtain ⟨x, hx⟩ := flag
  have stepOk := test ⟨s, 0⟩ a x rel hx
  have ra : Related s (target a off x) := ⟨rel.gpr, rel.sp, rel.nzcv, rel.dit, rel.low, rel.mem⟩
  cases x
  · have sub : Total d s n := by
      intro u
      obtain ⟨_, _, run, h⟩ := total u
      cases run with
      | iteT e _ => rw [stable, hx] at e; contradiction
      | iteF _ run => exact ⟨_, _, run, by simp at h; omega⟩
    obtain ⟨t, b, xs, pcs, z, e, path, rb, pz, data, obs, trace⟩ := no _ _ n ra (valid.limit (Nat.le_max_right ..)) (by simp [target, pc]) sub
    exact ⟨.branch false :: t, b, xs, _, z, fun u => .iteF ((stable _).trans hx) (e u),
      .seq (.word (pc ▸ fetch) stepOk) path, rb, pz, data, by rw [pc]; exact .no obs, ⟨trace.trace, trace.x18, trace.x29⟩⟩
  · have sub : Total c s n := by
      intro u
      obtain ⟨_, _, run, h⟩ := total u
      cases run with
      | iteF e _ => rw [stable, hx] at e; contradiction
      | iteT _ run => exact ⟨_, _, run, by simp at h; omega⟩
    obtain ⟨t, b, xs, pcs, z, e, path, rb, pz, data, obs, trace⟩ := yes _ _ n ra (valid.limit (Nat.le_max_left ..)) (by simp [target, pc]) sub
    exact ⟨.branch true :: t, b, xs, _, z, fun u => .iteT ((stable _).trans hx) (e u),
      .seq (.word (pc ▸ fetch) stepOk) path, rb, pz, data, by rw [pc]; exact .yes obs, ⟨trace.trace, trace.x18, trace.x29⟩⟩

theorem Lifts.jump {w : BitVec 32} {off : Int}
    (fetch : im.fetch p = some w) (edge : JumpAt off w)
    (body : Lifts im tables c (p + BitVec.ofInt 64 (4 * off)) r) : Lifts im tables c p r := by
  obtain ⟨D, hd, body⟩ := body
  refine ⟨Chain (Fixed [p]) D, UniqueTrace.chain (uniqueFixed _) hd, ?_⟩
  intro s a n rel valid pc total
  have ra : Related s (target a off true) := ⟨rel.gpr, rel.sp, rel.nzcv, rel.dit, rel.low, rel.mem⟩
  obtain ⟨t, b, xs, pcs, z, e, path, rb, pz, data, obs, trace⟩ := body _ _ n ra valid (by simp [target, pc]) total
  exact ⟨t, b, xs, _, z, e, .seq (.word (pc ▸ fetch) (edge a)) path, rb, pz,
    data, by rw [pc]; exact .join (t := []) (l := [p]) (x := []) ⟨rfl,rfl,rfl⟩ obs, ⟨trace.trace, trace.x18, trace.x29⟩⟩


/-- A single linked instruction, in VG's encoder notation. -/
def At (im : Image) (p : Addr) (i : Instr) : Prop :=
  ∃ w : BitVec 32, i.encode = some [w.toNat] ∧ im.fetch p = some w

theorem At.fetch {i} {w : BitVec 32} (atPC : At im p i) (enc : i.encode = some [w.toNat]) :
    im.fetch p = some w := by
  obtain ⟨y, code, fetch⟩ := atPC
  have eq : y = w := BitVec.eq_of_toNat_eq (List.cons.inj (Option.some.inj (code.symm.trans enc))).1
  exact eq ▸ fetch

theorem count (i : Instr) : ∃ n, ∀ s, (addrs i s).length = n := by
  cases i <;> simp [addrs] <;> exact ⟨_, fun _ => rfl⟩

private theorem unchanged (a : Machine) (base : Addr) (bytes : Nat) :
    interfere a base bytes (released (fun _ => 0)) = a := by
  suffices (interfere a base bytes (released (fun _ => 0))).mem = a.mem by
    exact congrArg (fun m => { a with mem := m }) this
  rw [release_mem]
  funext x
  simp [lose]

/-- Choose the all-clear masks on return. The linked execution contains
just the fetched instructions, with no external writes to inactive stack. -/
theorem Lifts.frame {i j : Instr} {bytes : Nat}
    (start : At im p i) (enter : Enters i bytes)
    (body : Lifts im tables c (p + 4) q)
    (stop : At im q j) (leave : Leaves j bytes) :
    Lifts im tables (.frame i c j) p (q + 4) := by
  obtain ⟨D, hd, body⟩ := body
  obtain ⟨w, enc, pushStep⟩ := enter
  obtain ⟨y, code, popStep⟩ := leave
  obtain ⟨ni, ci⟩ := count i
  obtain ⟨nj, cj⟩ := count j
  refine ⟨Chain (Chain (WordTrace p (.vg i) ni) D) (WordTrace q (.vg j) nj),
    UniqueTrace.chain (UniqueTrace.chain (uniqueWord _ _ _) hd) (uniqueWord _ _ _), ?_⟩
  intro s a n rel valid pc total
  obtain ⟨saved, first⟩ : ∃ saved, push i s = some saved := by
    obtain ⟨_, _, e, _⟩ := total s.unknowns
    cases e with | frame ok _ _ => exact ⟨_, ok⟩
  obtain ⟨m, step1, rm, align, _⟩ := pushStep s a saved rel (by rw [rel.sp, valid.aligned]) first
  have stable (u : Inputs) : push i { s with unknowns := u } = some { saved with unknowns := u } := by
    cases i <;> simp only [push, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at first
    all_goals first | contradiction | obtain ⟨h, rfl⟩ := first; simp only [push, h, and_self, ↓reduceIte]
  have inside (u : Inputs) : ∃ t b out, Exec isa c { saved with unknowns := u } t b ∧
      pop j { saved with unknowns := u } b = some out ∧ t.length ≤ n := by
    obtain ⟨_, _, e, h⟩ := total u
    cases e with
    | frame x run ok =>
      obtain rfl := Option.some.inj (x.symm.trans (stable u))
      exact ⟨_, _, _, run, ok, by simp only [List.length_append] at h; omega⟩
  have inner : Total c saved n := by
    intro u
    obtain ⟨_, _, _, run, _, le⟩ := inside u
    exact ⟨_, _, run, le⟩
  have good := Valid.push (n := c.aarch64Depth) valid first (by rw [← rm.sp]; exact align)
  obtain ⟨t, b, xs, pcs, z, run, path, rb, pz, data, obs, trace⟩ :=
    body saved m n rm.toRelated good (by rw [rm.pc, pc]) inner
  let zero : Inputs := fun _ => 0
  let last := { b with unknowns := zero }
  obtain ⟨_, _, out, e, ok, _⟩ := inside (supply xs zero)
  rw [(e.det (run zero)).2] at ok
  have close : pop j saved last = some out := by
    cases j <;> exact ok
  have rl : Related last z := ⟨rb.gpr, rb.sp, rb.nzcv, rb.dit, rb.low, rb.mem⟩
  have aligned := (good.after run (Nat.le_refl _)).aligned
  obtain ⟨f, step2, _, rf, _⟩ := popStep saved last z out rl (by rw [rb.sp, aligned]) close
  rw [show last.unknowns = (fun _ => 0) from rfl, unchanged] at rf
  obtain ⟨ys, full⟩ := Consumes.frame first (b := last) (body := c) (t := t) (xs := xs) run close
  refine ⟨_, _, _, _, _, full, .seq (.seq (.word (pc ▸ start.fetch enc) step1) path)
    (.word (pz ▸ stop.fetch code) step2), rf.toRelated, by rw [rf.pc, pz], addrs i s ++ data ++ addrs j last, ?_,
    (rm.logs.trans trace).trans rf.logs⟩
  exact .join (.join ⟨_, ci s, rfl, by rw [pc], rfl⟩ obs) ⟨_, cj last, rfl, by rw [pz], rfl⟩
end ArmPilot.Routine.Linked
