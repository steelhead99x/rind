module
public import Rind.X86_64.Kraken.Link
public import Rind.X86_64.Kraken.Table
public import Foundations.Isa.Observer

@[expose] public section
namespace Rind.X86_64.Ground
open X86Observer

def event : VG.Leak → Event
  | .addr a => .word a
  | .branch b => .branch b

/-- Even an aliasing destination must not hide the source from the observer. -/
theorem popcnt_sources [Kraken.Labels] (k : MachineData) (p : Std.Rco Int64) :
    let i := _root_.Instr.regular .W64 .W64 (.popcnt .rax (.reg .rax))
    let a := k.setReg .rax 1
    let b := k.setReg .rax 2
    (a.regs.get Reg.rax).cpop = (b.regs.get Reg.rax).cpop ∧
      before a p i ≠ before b p i := by
  refine ⟨?_, by intro h; cases h⟩
  change (1#64).cpop = (2#64).cpop
  decide +kernel

/-- A shift by CL reveals its count, whichever flags Kraken then leaves undefined. -/
theorem shiftCl_observed [Kraken.Labels] {s : State} {k : MachineData} (h : Related s.vg k)
    (op : VG.X86_64.VarShiftOp) (d : Gpr) (p : Std.Rco Int64)
    (post : List Event → MachineState → Prop) :
    observe (shiftCl op d) k p post ↔
      ((shiftCl op d).interp k p (fun a => .done ⟨a, p.upper⟩) (fun pc a => .done ⟨a, pc⟩)).All
        (post ((leaks (.vg (.shiftCl op d)) s).map .word)) := by
  cases op <;>
    simp only [shiftCl, observe, before, h.count p, Instr.interp, Operation.interp,
      RegOrMem.interp, MachineData.set, all, after, leaks, List.map, Kraken.Effects.All] <;>
    (repeat' split) <;> rfl

/-- A shift by zero has nothing to reveal. -/
private theorem shift0_observed [Kraken.Labels] (op : VG.X86_64.ShiftOp) (d : Gpr) (s : State)
    (k : MachineData) (p : Std.Rco Int64) (post : List Event → MachineState → Prop) :
    observe (shift0Ast op d) k p post ↔
      ((shift0Ast op d).interp k p (fun a => .done ⟨a, p.upper⟩) (fun pc a => .done ⟨a, pc⟩)).All
        (post ((leaks (.shift0 op d) s).map .word)) := by
  cases op <;>
    simp only [shift0Ast, shift, observe, before, Instr.interp, Operation.interp, RegOrMem.interp, all,
      Kraken.Effects.All] <;>
    (repeat' split) <;> rfl

/-- Two shifts by CL that differ only in their count are told apart, though
VG's own trace of both is empty. -/
theorem shiftCl_count_observed [Kraken.Labels] (p : Std.Rco Int64) (k : MachineData) :
    before (k.setReg .rcx 1) p (shiftCl .shl .rax) ≠ before (k.setReg .rcx 2) p (shiftCl .shl .rax) := by
  intro h
  have one : ShiftCountExpr.interpMasked .cl (k.setReg .rcx 1) p .W64 = 1 := by
    change 1 &&& 63 = 1; decide +kernel
  have two : ShiftCountExpr.interpMasked .cl (k.setReg .rcx 2) p .W64 = 2 := by
    change 2 &&& 63 = 2; decide +kernel
  simp only [before, shiftCl, one, two, Option.some.injEq, List.cons.injEq, Event.word.injEq] at h
  exact absurd h.1 (by decide)

set_option maxHeartbeats 2000000 in
/-- For every translated register instruction the only observations are
exactly those in the model, for every Kraken choice of undefined bits. -/
theorem observations [Kraken.Labels] {i : Instr} {j} (tr : registers i = some j)
    {s : State} {k : MachineData} (h : Related s.vg k) (p : Std.Rco Int64)
    (post : List Event → MachineState → Prop) :
    observe j.val k p post ↔
    (j.val.interp k p (fun a => .done ⟨a, p.upper⟩) (fun pc a => .done ⟨a, pc⟩)).All
      (post ((leaks i s).map .word)) := by
  rcases Option.or_eq_some_iff.mp tr with tr | ⟨_, tr⟩
  all_goals
    first | unfold legacyRegisters at tr | unfold avxRegisters at tr
    split at tr
  all_goals try split at tr
  all_goals
    simp only [Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at tr
    try contradiction
    try obtain ⟨w, _, rfl⟩ := tr
    try subst j
    try rfl
  all_goals
    first
    | simp only [observe, before, all, Instr.interp, Operation.interp, Kraken.Effects.All,
        RegOrMem.interp, Reg.interp] <;> (repeat' split) <;> rfl
    | rename_i op _ _ _; cases op <;> rfl
    | rename_i op _ _ _
      cases op <;> simp only [observe, shift, before, Instr.interp, Operation.interp,
        RegOrMem.interp, all, Kraken.Effects.All] <;> (repeat' split) <;> rfl
    | (rw [leaks_quiet (i := .prefetcht0 _) rfl, prefetch_address h _ _ w.property p]; rfl)
    | exact shiftCl_observed h _ _ p post
    | exact shift0_observed _ _ s k p post
    | simp only [observe, before, all, Instr.interp, Operation.interp, Kraken.Effects.All,
        RegOrMem.interp, h.read64, BitVec.zeroExtend, BitVec.setWidth_eq]
      rfl

/-- Each access is one event, whichever flags are left undefined between them. -/
private theorem Accesses.observed {e as P} (h : Accesses P as e)
    (post : List Event → MachineState → Prop) : all post e ↔ e.All (post (as.map .word)) := by
  induction h generalizing post with
  | done => rfl
  | flag _ ih => exact forall_congr' fun b => ih b post
  | @read a _ _ _ start _ ih | @write a _ _ _ start _ ih =>
    simp only [all, Kraken.Effects.All, start, List.map]
    rw [show BitVec.ofNat 64 a.toFin.castSucc.val = a from
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt a.isLt)]
    exact ih _

private theorem observedTransfer {p e as P} (t : Transfers p e as P)
    (post : List Event → MachineState → Prop) :
    all post e ↔ e.All (post (as.map .word)) := by
  obtain ⟨_, rfl, h⟩ := t
  exact h.observed post

private theorem all_congr {e : Effects} {R P Q : MachineState → Prop} (h : e.All R)
    (f : ∀ a, R a → (P a ↔ Q a)) : e.All P ↔ e.All Q := by
  induction e <;> simp only [Kraken.Effects.All] at * <;> first
    | exact f _ h
    | exact h.elim
    | rename_i ih; exact forall_congr' fun v => ih v (h v)
    | rename_i ih; exact ih () h

private theorem Accesses.outcome {e as P} (h : Accesses P as e) {Q : MachineState → Prop}
    (q : e.All Q) : ∃ out, P out ∧ Q out := by
  induction h with
  | done ok => exact ⟨_, ok, q⟩
  | flag _ ih => exact ih true (q true)
  | read _ _ ih | write _ _ ih => exact ih q

/-- Kraken's effects for a transfer reach at least one outcome. -/
private theorem Transfer.outcome {p e a P} (t : Transfer p e a P) {Q : MachineState → Prop}
    (h : e.All Q) : ∃ out, P out ∧ Q out := by
  obtain ⟨_, rfl, t⟩ := t
  exact t.outcome h

theorem Witness.observe [Kraken.Labels] {i j} (w : Witness i j) {s t : State} {k}
    (h : Matches s.vg k) (e : exec i s = some t) (p : Std.Rco Int64)
    (post : List Event → MachineState → Prop) :
    X86Observer.observe j k p post ↔ (run j k p).All (post ((leaks i s).map .word)) := by
  cases w with
  | register eq => exact observations eq h.toRelated p post
  | @memory i _ _ _ form hs =>
    simp only [exec, Option.map_eq_some_iff] at e
    obtain ⟨_, e, rfl⟩ := e
    obtain ⟨a, ha, access⟩ := form.access hs h e p
    have pre : before k p j = some [] := by
      cases form with
      | move f => cases f <;> rfl
      | evMove f => cases f <;> rfl
      | read f =>
        cases f <;> try rfl
        all_goals rename_i op _; cases op <;> rfl
    have last : (fun t out => post (after j t out) out) = post := by
      cases form with
      | move f => cases f <;> rfl
      | evMove f => cases f <;> rfl
      | read f =>
        cases f <;> try rfl
        all_goals rename_i op _; cases op <;> rfl
    have plain : leaks (.vg i) s = [a] := (leaks_quiet (by
      cases form with
      | move f => cases f <;> rfl
      | evMove f => cases f <;> rfl
      | read f => cases f <;> rfl) s).trans ha
    simp only [X86Observer.observe, pre, plain, List.nil_append, List.map]
    rw [last]
    exact observedTransfer access post
  | @isaMemory i _ _ _ form hs =>
    obtain ⟨a, ha, access⟩ := form.access hs h e p
    have pre : before k p j = some [] := by
      cases form with
      | move f | packed f => cases f <;> rfl
      | vload f => cases f <;> rfl
    have last : (fun t out => post (after j t out) out) = post := by
      cases form with
      | move f | packed f => cases f <;> rfl
      | vload f => cases f <;> rfl
    have plain : leaks i s = [a] := (leaks_quiet (by
      cases form with
      | move f | packed f => cases f <;> rfl
      | vload f => cases f <;> rfl) s).trans ha
    simp only [X86Observer.observe, pre, plain, List.nil_append, List.map]
    rw [last]
    exact observedTransfer access post
  | @extension i _ _ _ form hs =>
    obtain ⟨a, ha, access⟩ := form.access hs h e p
    have pre : before k p j = some [] := by
      cases form <;> rfl
    have last : (fun t out => post (after j t out) out) = post := by
      cases form <;> rfl
    have plain : leaks i s = [a] := (leaks_quiet (by
      cases form <;> rfl) s).trans ha
    simp only [X86Observer.observe, pre, plain, List.nil_append, List.map]
    rw [last]
    exact observedTransfer access post

theorem Edge.observations [Kraken.Labels] {p base j s tr t pc k}
    (edge : Edge base p j s tr t pc) (h : Matches s.vg k) (d : Extends base k.dmem)
    (post : List Event → MachineState → Prop) :
    observe j k p post ↔ (run j k p).All (post (tr.map event)) := by
  cases edge with
  | straight w e =>
    rw [w.observe h e]
    simp [List.map_map, Function.comp_def, event]
  | @branch c code label target s b hc hl test =>
    simp only [observe, before, run, Instr.interp, Operation.interp, h.cc _ _ hc _ test]
    cases b <;> rfl
  | jump | nop | symbol => rfl
  | zero s hl =>
    have rcx : k.regs.get (.low .rcx .W64) = s.vg.gpr .rcx := h.read64 .rcx
    simp only [observe, before, run, Instr.interp, Operation.interp, rcx]
    split <;> rfl
  | @access j s a t pc op step =>
    have pre : before k p j = some [] := by
      cases op <;> try rfl
      case packed f => cases f <;> rfl
    have last : (fun t out => post (after j t out) out) = post :=
      funext fun _ => funext fun _ => by
        cases op <;> try rfl
        case packed f => cases f <;> rfl
    simp only [observe, pre, List.nil_append, List.map, event]
    rw [last]
    exact observedTransfer (step k d h) post
  | @update j s a t pc op step =>
    have pre : before k p j = some [] := by cases op <;> rfl
    have last : (fun t out => post (after j t out) out) = post := by cases op <;> rfl
    simp only [observe, pre, List.nil_append, List.map, event]
    rw [last]
    exact observedTransfer (step k d h) post
  | moves op _ =>
    cases op with
    | lea | mov => rfl
    | alu op v => cases op <;> rfl
  | @returns s a t pc step =>
    have transfer := step k d h
    simp only [observe, before, List.map, event]
    refine (observedTransfer transfer _).trans (all_congr transfer.functional fun out result => ?_)
    simp only [after, List.map, List.nil_append, List.cons_append, result.1]

/-- Kraken reports the full address even though VG reports only a table offset.
The same symbol address and source trace suffice for every choice of flags. -/
theorem TableRead.constantTime [Kraken.Labels] {i} (read : TableRead i) (p : Std.Rco Int64)
    {s u t v : State} {k l : MachineData} (h : Matches s.vg k) (g : Matches u.vg l)
    (x : exec i s = some t) (y : exec i u = some v)
    (a : TableAt s.vg read.name read.words) (b : TableAt u.vg read.name read.words)
    (base : s.vg.syms read.name = u.vg.syms read.name) (off : leaks i s = leaks i u) :
    ∃ trace, observe read.ast k p (fun tr out => tr = trace ∧ Result k t p.upper out) ∧
      observe read.ast l p (fun tr out => tr = trace ∧ Result l v p.upper out) := by
  have left := read.edge (base := k.dmem) (p := p) x a
  have right := read.edge (base := l.dmem) (p := p) y b
  rw [off, base] at left
  refine ⟨((leaks i u).map fun off => VG.Leak.addr (off + u.vg.syms read.name)).map event,
    (left.observations h (fun _ => id) _).mpr ?_, (right.observations g (fun _ => id) _).mpr ?_⟩
  · exact weaken (left.step (fun _ => id) h) fun _ r => ⟨rfl, r⟩
  · exact weaken (right.step (fun _ => id) g) fun _ r => ⟨rfl, r⟩

/-- info: 'Rind.X86_64.Ground.TableRead.constantTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TableRead.constantTime

/-- Execution at the instruction in Kraken's layout, accumulating observations. -/
def observedStep (prog : Program) [Kraken.WellFormedLayout prog]
    (initial : MachineState × List Event) (post : MachineState × List Event → Prop) : Prop :=
  letI := prog.toExecutable.labels
  ∃ n j, prog[n]? = some (.instr j) ∧ initial.1.pc = (span prog n).lower ∧
    observe j initial.1.data (span prog n) (fun tr out => post (out, initial.2 ++ tr))

theorem Path.observed {prog : Program} [Kraken.WellFormedLayout prog]
    {base start s tr pc t k} (path : Path base prog start s tr pc t)
    (d : Extends base (MachineData.dmem k)) (h : Matches s.vg k) (seen : List Event) :
    Eventually (observedStep prog)
      (fun out => Result k t pc out.1 ∧ out.2 = seen ++ tr.map event) (⟨k, start⟩, seen) := by
  induction path generalizing k seen with
  | nil => exact .done _ ⟨⟨rfl, rfl, fun _ => id, h⟩, (List.append_nil _).symm⟩
  | @one n j s tr t pc atPC edge =>
    letI := prog.toExecutable.labels
    refine .step _ _ ?_ (fun _ ok => .done _ ok)
    refine ⟨n, j, atPC, rfl, ?_⟩
    rw [edge.observations h d]
    exact weaken (edge.step d h) (fun _ result => ⟨result, rfl⟩)
  | seq _ _ left right =>
    apply eventually_trans _ _ _ _ (left d h seen)
    rintro ⟨⟨mid, _⟩, trace⟩ ⟨⟨rfl, df, ext, rel⟩, eq⟩
    apply eventually_weaken _ _ _ _ _ (right (fun x hx => ext x (d x hx)) rel trace)
    rintro out ⟨⟨endPC, df', ext', rel'⟩, obs⟩
    refine ⟨⟨endPC, df'.trans df, fun x hx => ext' x (ext x hx), rel'⟩, ?_⟩
    dsimp only at eq
    rw [obs, eq, List.map_append, List.append_assoc]

def Observes (prog : Program) [Kraken.WellFormedLayout prog] (start stop : Int64)
    (k : MachineData) (t : State) (trace : List Event) : Prop :=
  Eventually (observedStep prog) (fun out => Result k t stop out.1 ∧ out.2 = trace)
    (⟨k, start⟩, [])

/-- The two executions need not agree on any undefined Kraken choices.
The same text, site and linkage are public, so both runs see each static at
one address. The source must be constant time over `observed`, which
`ConstantTime.observed` gives where no shift takes its count from CL. Return
targets agree because each return reaches the successor of the same call. -/
theorem Places.constantTime {prog : Program} [Kraken.WellFormedLayout prog] {L : Linkage}
    {start stop code} (d : Places L prog code start stop) {s₁ s₂ t₁ t₂ l r m n k₁ k₂}
    {pre : State → Prop} {pub : State → State → Prop}
    (ct : VG.ConstantTime observed pre pub code) (p₁ : pre s₁) (p₂ : pre s₂) (eq : pub s₁ s₂)
    (x : d.run s₁ l m t₁) (y : d.run s₂ r n t₂)
    (h₁ : Matches s₁.vg k₁) (h₂ : Matches s₂.vg k₂)
    (link₁ : L.Holds (MachineData.dmem k₁) s₁) (link₂ : L.Holds (MachineData.dmem k₂) s₂) :
    ∃ trace, Observes prog start stop k₁ t₁ trace ∧ Observes prog start stop k₂ t₂ trace := by
  obtain rfl := ct _ _ _ _ _ _ p₁ p₂ eq (d.source x) (d.source y)
  obtain ⟨-, rfl⟩ := d.agree (r₁ := []) (r₂ := []) x y rfl
  exact ⟨m.map event, (d.path link₁ x).observed (fun _ => id) h₁ [], (d.path link₂ y).observed (fun _ => id) h₂ []⟩

/-- The observer cannot tell apart two runs of a checked text whose source
proof calls them equal whatever the unknowns, at any site. -/
theorem Text.constantTime {N : Needs} {lib : Library} {T : Text} {code : VG.Prog isa}
    (runs : T.runs N lib code = true) (S : Site N lib T)
    {pre : State → Prop} {pub : State → State → Prop} (ct : VG.ConstantTime isa pre pub code)
    (noCL : code.all quiet = true) {s₁ s₂ k₁ k₂} (eq : ∀ U V, pub (fed s₁ U) (fed s₂ V))
    (x : ∀ U, ∃ l t, VG.Exec isa code (fed s₁ U) l t ∧ pre (fed s₁ U))
    (y : ∀ U, ∃ l t, VG.Exec isa code (fed s₂ U) l t ∧ pre (fed s₂ U))
    (h₁ : Matches s₁.vg k₁) (h₂ : Matches s₂.vg k₂)
    (link₁ : S.linkage.Holds (MachineData.dmem k₁) s₁) (link₂ : S.linkage.Holds (MachineData.dmem k₂) s₂)
    (clear₁ : code.calls ≠ [] → Clear s₁) (clear₂ : code.calls ≠ [] → Clear s₂) :
    ∃ trace t₁ t₂, Observes S.program S.start S.stop k₁ t₁ trace ∧
      Observes S.program S.start S.stop k₂ t₂ trace := by
  obtain ⟨d⟩ := T.places runs S
  obtain ⟨U, _, _, t₁, x, p₁⟩ := d.follows clear₁ x
  obtain ⟨V, _, _, t₂, y, p₂⟩ := d.follows clear₂ y
  obtain ⟨trace, both⟩ := d.constantTime (ConstantTime.observed noCL ct) p₁ p₂ (eq U V) x y (h₁.fed U) (h₂.fed V)
    (link₁.fed U) (link₂.fed V)
  exact ⟨trace, t₁, t₂, both⟩

/-- info: 'Rind.X86_64.Ground.Text.constantTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Text.constantTime

/-- info: 'Rind.X86_64.Ground.Path.functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Path.functional

/-- The observer distinguishes two returns that read the same stack slot
but pop different targets, even when they later reach the same code. -/
theorem ret_targets_observed [Kraken.Labels] {p : Std.Rco Int64} {k₁ k₂ : MachineData}
    {a : VG.Addr} {P₁ P₂ : MachineState → Prop} {pc₁ pc₂ : Int64}
    (x : Transfer p (run (.regular .W64 .W64 .ret) k₁ p) a P₁) (to₁ : ∀ out, P₁ out → out.pc = pc₁)
    (y : Transfer p (run (.regular .W64 .W64 .ret) k₂ p) a P₂) (to₂ : ∀ out, P₂ out → out.pc = pc₂)
    (differ : pc₁ ≠ pc₂) (trace : List Event) :
    ¬ (observe (.regular .W64 .W64 .ret) k₁ p (fun t _ => t = trace) ∧
       observe (.regular .W64 .W64 .ret) k₂ p (fun t _ => t = trace)) := by
  rintro ⟨first, second⟩
  simp only [observe, before, List.nil_append] at first second
  obtain ⟨out₁, h₁, e₁⟩ := x.outcome ((observedTransfer x _).1 first)
  obtain ⟨out₂, h₂, e₂⟩ := y.outcome ((observedTransfer y _).1 second)
  simp only [after, List.map, List.cons_append, List.nil_append] at e₁ e₂
  rw [← e₂] at e₁
  simp only [List.cons.injEq, Event.word.injEq, true_and, and_true] at e₁
  exact differ ((to₁ _ h₁).symm.trans ((Int64.toBitVec_inj.mp e₁).trans (to₂ _ h₂)))

/-- The observer distinguishes both hints even when execution erases them. -/
theorem prefetch_observed [Kraken.Labels] (k : MachineData) (p : Std.Rco Int64) :
    let a : MemOp := { base := .rdi, disp := 512 }
    let b : MemOp := { base := .rdi, disp := 576 }
    before k p (prefetch (address a .W8)) ≠ before k p (prefetch (address b .W8)) := by
  simp [before, prefetch, address, AddrExpr.interp, ConstExpr.interp!, BitVec.ofInt_add]

end Rind.X86_64.Ground
