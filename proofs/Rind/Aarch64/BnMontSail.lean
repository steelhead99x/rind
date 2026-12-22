module
public import Rind.Aarch64.BnMontPlacement
public import Rind.Aarch64.SailRun
public import Rind.Aarch64.BnMul4xMont
public import Rind.Aarch64.BnSqr8xMont

/-! A pair of terminating graph runs with equal leakage traverses the same
edges. Each block's decoder consumes a unique prefix, leaving equal suffixes
for the next edge. RET uses each run's own restored link register. -/

@[expose] public section
namespace ArmPilot.Routine.Mont
open VG Rind.AArch64 Rind.AArch64.BnMulMont

private theorem sameExit {e : Exit} {s s' t t' d d' r r'}
    (a : e.next s = some (t,d)) (b : e.next s' = some (t',d'))
    (eq : t ++ r = t' ++ r') : d = d' ∧ r = r' := by
  cases e <;> simp only [Exit.next, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at a b
  case branch =>
    obtain ⟨_, _, rfl, rfl⟩ := a
    obtain ⟨_, _, rfl, rfl⟩ := b
    simp only [List.singleton_append, List.cons.injEq, Leak.branch.injEq] at eq
    rw [eq.1, eq.2]
    exact ⟨rfl,rfl⟩
  all_goals obtain ⟨rfl,rfl⟩ := a; obtain ⟨rfl,rfl⟩ := b; exact ⟨rfl,eq⟩

variable {im : Image} {p : Addr} {a b : Machine} {s s' : State}

theorem Loaded.same (h : Loaded im p) {l t t' v v'}
    (left : Run l s t v) (right : Run l s' t' v') (eq : t = t')
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols)
    (pc : a.pc = location p s l) (pc' : b.pc = location p s' l) :
    ∃ pcs data x y, SailExec im a pcs x ∧ SailExec im b pcs y ∧ RindRelated v x ∧ RindRelated v' y ∧
      x.pc = v.vg.gpr .x30 ∧ y.pc = v'.vg.gpr .x30 ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data := by
  induction left generalizing s' t' v' a b with
  | stop =>
    cases right
    exact ⟨[], [], a, b, .nil _, .nil _, rel, rel', pc, pc', by simp, by simp⟩
  | @step l s u v t edge rest dst body next _ ih =>
    cases right with
    | step body' next' tail =>
      have ok := List.all_eq_true.mp all_checked l (mem_order l)
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at ok
      have placed := h.words ok.1.2
      obtain ⟨_, unique, run⟩ := placed.run (supported ok.1.1)
      obtain ⟨_, _, path, rb, sb, pb, ⟨_, obs, log⟩, _⟩ := run rel sym pc body
      obtain ⟨_, _, path', rb', sb', pb', ⟨_, obs', log'⟩, _⟩ := run rel' sym' pc' body'
      rw [List.append_assoc, List.append_assoc] at eq
      obtain ⟨rfl, rfl, suffix⟩ := unique obs obs' eq
      obtain ⟨rfl, restEq⟩ := sameExit next next' suffix
      obtain ⟨_, jump, rc, cp, cl⟩ := h.exitStep ok.2 rb pb next
      obtain ⟨_, jump', rc', cp', cl'⟩ := h.exitStep ok.2 rb' pb' next'
      obtain ⟨_, _, _, _, end1, end2, rx, ry, px, py, lx, ly⟩ :=
        ih tail restEq rc rc' sb sb' cp cp'
      exact ⟨_, _, _, _, .seq path (.seq jump end1), .seq path' (.seq jump' end2), rx, ry, px, py,
        by rw [lx, cl, log, List.append_assoc], by rw [ly, cl', log', List.append_assoc]⟩

open rind.aarch64.bn

/-- A pair of executions through RET, with the original arithmetic and ABI
postconditions and identical fetched PCs and data addresses. -/
def Contract (Pre : State → Prop) (Post : State → State → Prop) : Prop :=
  ∀ {im : Image} {a b : Machine} {s s' : State}, Loaded im a.pc → b.pc = a.pc →
    Pre s → Pre s' → Pub s s' → RindRelated s a → RindRelated s' b →
    s.vg.syms = im.symbols → s'.vg.syms = im.symbols →
    Paired im.Runs a b (Post s) (Post s')

private theorem compose {Pre : State → Prop} {Post : State → State → Prop}
    (correct : ∀ s, Pre s → ∃ t u, Run (some .start) s t u ∧ Post s u)
    (ct : GraphCT Pre Pub) (lr : ∀ s u, Post s u → u.vg.gpr .x30 = s.vg.gpr .x30) :
    Contract Pre Post := by
  intro im a b s s' loaded pc pre pre' pub rel rel' sym sym'
  obtain ⟨_, _, run, post⟩ := correct s pre
  obtain ⟨_, _, run', post'⟩ := correct s' pre'
  have direct : Loaded im.direct a.pc := ⟨loaded.plain, loaded.address⟩
  obtain ⟨_, _, _, _, left, right, rx, ry, px, py, tx, ty⟩ :=
    direct.same run run' (ct _ _ _ _ _ _ pre pre' pub run run') rel rel' sym sym' rfl pc
  exact ⟨_, _, _, _, _, _, left.run, right.run, rx, ry, post, post',
    px.trans ((lr _ _ post).trans (rel.gpr .x30).symm),
    py.trans ((lr _ _ post').trans (rel'.gpr .x30).symm), tx, ty⟩

theorem generic : Contract Pre Post :=
  compose bn_mul_mont_generic_correct.1 constant_time fun _ _ h => h.1.regs.2.2.2.2.1

theorem mul4 : Contract Pre4 Post4 :=
  compose bn_mul4x_mont_correct.1 constant_time4 fun _ _ h => h.1.regs.2.2.2.2.1

theorem square8 : Contract sqr.Pre8 sqr.Post8 :=
  compose sqr.bn_sqr8x_mont_correct.1
    (fun _ _ _ _ _ _ h k => sqr.constant_time _ _ _ _ _ _ h.toTracePre k.toTracePre)
    fun _ _ h => h.1.regs.2.2.2.2.1

/-- The square's leakage result requires neither separation nor a valid
inverse. Without separation RET uses the final, possibly clobbered link. -/
theorem square8Trace (loaded : Loaded im a.pc) (pc : b.pc = a.pc)
    (pre : sqr.TracePre s) (pre' : sqr.TracePre s') (pub : Pub s s')
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    ∃ pcs data x y, im.Runs a pcs x ∧ im.Runs b pcs y ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data := by
  obtain ⟨_, _, run⟩ := sqr.trace pre.width pre.same
  obtain ⟨_, _, head, tail, _⟩ := run s pre.entry
  obtain ⟨_, _, head', tail', _⟩ := run s' (by
    rw [show args s = args s' from pub]
    exact pre'.entry)
  have direct : Loaded im.direct a.pc := ⟨loaded.plain, loaded.address⟩
  obtain ⟨_, _, _, _, left, right, _, _, _, _, tx, ty⟩ :=
    direct.same (head tail) (head' tail') rfl rel rel' sym sym' rfl pc
  exact ⟨_, _, _, _, left.run, right.run, tx, ty⟩

theorem Run.sail {l t u} (run : Run l s t u) (lr : u.vg.gpr .x30 = s.vg.gpr .x30) :
    SailRun l s t u := by
  intro im p a loaded pc rel sym
  have direct : Loaded im.direct p := ⟨loaded.plain, loaded.address⟩
  obtain ⟨pcs, _, x, _, path, _, rx, _, px, _, _⟩ := direct.same run run rfl rel rel sym sym pc pc
  exact ⟨pcs, x, path.run, rx, px.trans lr⟩

theorem GraphCT.sail {Pre : State → Prop} {Post : State → State → Prop}
    {Pub : State → State → Prop}
    (correct : ∀ s, Pre s → ∃ t u, Run (some .start) s t u ∧ Post s u)
    (ct : GraphCT Pre Pub) (lr : ∀ s u, Post s u → u.vg.gpr .x30 = s.vg.gpr .x30) :
    SailCT Pre Pub := by
  intro im p a b s s' loaded pc pc' pre pre' pub rel rel' sym sym'
  obtain ⟨_, _, run, post⟩ := correct s pre
  obtain ⟨_, _, run', post'⟩ := correct s' pre'
  have direct : Loaded im.direct p := ⟨loaded.plain, loaded.address⟩
  obtain ⟨pcs, data, x, y, left, right, _, _, px, py, tx, ty⟩ :=
    direct.same run run' (ct _ _ _ _ _ _ pre pre' pub run run') rel rel' sym sym' pc (pc'.trans pc)
  exact ⟨pcs, data, x, y, left.run, right.run, px.trans (lr _ _ post), py.trans (lr _ _ post'),
    tx, ty⟩

end ArmPilot.Routine.Mont
