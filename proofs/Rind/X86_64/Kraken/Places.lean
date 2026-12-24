module
public import Rind.X86_64.Kraken.Stack
public import Rind.X86_64.Kraken.Linkage
public import Rind.X86_64.Kraken.Update

/-!
# A routine's place in a linked text

`Placed` gives each instruction its step wherever the text puts it, symbol,
table and static operands included. `Places` puts a whole routine there, with
the jumps, padding and shared loop headers its layout adds, so an execution
of the routine is a path through the text (`Places.path`). It is the same
place for every execution, so what the observer sees is a function of the
source's trace (`Places.agree`).
-/

@[expose] public section
namespace Rind.X86_64.Ground

variable (L : Linkage)

/-- An instruction's Kraken form in the linked text at the span `p`. What a
form needs of the layout is here and what it needs of the state is in
`Linkage.Holds`. -/
inductive Placed (p : Std.Rco Int64) : Instr → _root_.Instr → Prop
  | plain {i j} (tr : translate i = some j) : Placed p i j.val
  | update {i j} (tr : translateUpdate i = some j) : Placed p i j.val
  | symbol {i offset} {j : { j // SymbolLoad i j offset }} {m : SymOp} (tr : translateLoad offset i = some j) (operand : symbol i = some m)
      (named : m.name ∈ L.symbols)
      (link : Linked p offset (L.addr m.name + .ofInt 64 m.disp)) : Placed p i j.val
  | stack {i j} (tr : translateStack i = some j) (moves : L.stack = true) : Placed p i j.val
  | table {i read} (tr : translateTable i = some read) (placed : (read.name, read.words) ∈ L.statics) :
      Placed p i read.ast
  | static {i offset read} (tr : translateStatic offset i = some read)
      (placed : (read.name, read.words) ∈ L.statics) (link : Linked p offset (L.addr read.name))
      (aligned : (L.addr read.name).toNat % read.align = 0) : Placed p i read.ast

/-- What the observer sees where the source records `l`: VG and RindIsa
record a static's offset for its address, and one address for a read
written back. -/
def Linkage.expose (L : Linkage) : Instr → List VG.Addr → List VG.Leak
  | .vg (.aluTbl _ _ _ name _), l | .vg (.movdquTbl _ _ name _), l | .vg (.vmovdquTbl _ _ name _), l
  | .vg (.vmovdqu32Tbl _ _ name _), l | .rip _ name _, l => l.map fun off => .addr (off + L.addr name)
  | .notMem _, l | .orMem .., l => l.flatMap fun a => [.addr a, .addr a]
  | _, l => l.map .addr

/-- An instruction whose trace the observer sees as the source records it. -/
abbrev direct (i : Instr) : Prop := ∀ (L : Linkage) l, L.expose i l = l.map .addr

theorem translate_direct {i j} (tr : translate i = some j) : direct i := by
  intro L l
  unfold Linkage.expose
  split <;> first | rfl | exact nomatch (show none = some _ from tr)

theorem translateLoad_direct {i offset} {j : { j // SymbolLoad i j offset }} (tr : translateLoad offset i = some j) : direct i := by
  intro L l
  unfold Linkage.expose
  split <;> first | rfl | exact nomatch (show none = some _ from tr)

theorem translateStack_direct {i j} (tr : translateStack i = some j) : direct i := by
  intro L l
  unfold Linkage.expose
  split <;> first | rfl | exact nomatch (show none = some _ from tr)

theorem translateUpdate_expose {i j} (tr : translateUpdate i = some j) (l : List VG.Addr) :
    L.expose i l = l.flatMap fun a => [.addr a, .addr a] := by
  unfold translateUpdate at tr
  split at tr <;> first | rfl | cases tr

theorem translateTable_expose {i read} (tr : translateTable i = some read) (l : List VG.Addr) :
    L.expose i l = l.map fun off => .addr (off + L.addr read.name) := by
  unfold translateTable at tr
  split at tr <;> first
    | cases tr
    | (simp only [TableForm.translate, Option.map_eq_some_iff] at tr
       obtain ⟨_, _, rfl⟩ := tr
       rfl)

theorem translateStatic_expose {i offset read} (tr : translateStatic offset i = some read)
    (l : List VG.Addr) : L.expose i l = l.map fun off => .addr (off + L.addr read.name) := by
  unfold translateStatic at tr
  split at tr <;> first
    | (cases tr; done)
    | (cases tr; rfl)
    | (simp only [StaticRead.packed, Option.map_eq_some_iff] at tr
       obtain ⟨_, _, rfl⟩ := tr
       rfl)

variable {L}

/-- One contract at entry discharges every premise about the state but the
unknowns a release draws. -/
theorem Placed.edge [Kraken.Labels] {p : Std.Rco Int64} {base : DataMem} {i j} {s t : State}
    (place : Placed L p i j) (h : L.Holds base s) (e : exec i s = some t)
    (kept : isa.writesSp i = true → Kept s t) :
    Edge base p j s (L.expose i (leaks i s)) t p.upper := by
  cases place with
  | @plain j tr => rw [translate_direct tr]; exact .straight j.property e
  | @update j tr => rw [translateUpdate_expose L tr]; exact j.property e
  | @symbol _ j m tr operand named link =>
    rw [translateLoad_direct tr]
    obtain ⟨m', operand', step⟩ := j.property
    obtain rfl := Option.some.inj (operand.symm.trans operand')
    exact step e (by simpa only [Mem.ea, h.symbols _ named] using link)
  | @stack j tr moves =>
    rw [translateStack_direct tr]
    exact j.property e (kept (translateStack_writes tr)) ((h.exec e).mapped moves).regions
  | @table read tr placed =>
    have edge := read.edge (base := base) (p := p) e (h.table placed)
    rwa [h.named _ placed, ← translateTable_expose L tr] at edge
  | @static _ read tr placed link aligned =>
    have named := h.named _ placed
    dsimp only at named
    have edge := read.edge (base := base) (p := p) e (h.static placed) (by rw [named]; exact link)
      (by rw [named]; exact aligned)
    rwa [named, ← translateStatic_expose L tr] at edge

variable (L)

/-- An execution's entry, the source's trace, the observer's and its end. -/
abbrev Rel := State → List VG.Leak → List VG.Leak → State → Prop

/-- A straight-line execution whose releases are `Kept`. The observer's trace
shows each access as `Linkage.expose` does. -/
inductive Steps : List Instr → Rel
  | nil {s} : Steps [] s [] [] s
  | cons {i items s u l m t} (here : exec i s = some u) (kept : isa.writesSp i = true → Kept s u)
      (rest : Steps items u l m t) :
      Steps (i :: items) s ((leaks i s).map .addr ++ l) (L.expose i (leaks i s) ++ m) t

inductive Then (R S : Rel) : Rel
  | mk {s u t l m r n} (x : R s l m u) (y : S u r n t) : Then R S s (l ++ r) (m ++ n) t

/-- One arm of a branch, whose bit the text flips if `flip`. -/
inductive Either (c : Cond) (flip : Bool) (R S : Rel) : Rel
  | mk {s t l m} (bit : Bool) (e : eval c s.vg = some bit) (arm : (if bit then R else S) s l m t) :
      Either c flip R S s (.branch bit :: l) (.branch (bit ^^ flip) :: m) t

inductive Laps (c : Cond) (flip : Bool) (R : Rel) : Rel
  | exit {s t l m} (x : R s l m t) (e : eval c t.vg = some false) :
      Laps c flip R s (l ++ [.branch false]) (m ++ [.branch flip]) t
  | again {s u t l m r n} (x : R s l m u) (e : eval c u.vg = some true) (rest : Laps c flip R u r n t) :
      Laps c flip R s (l ++ .branch true :: r) (m ++ .branch (!flip) :: n) t

/-- A call that pushes the address `ra` past it, which its return pops. The
observer sees that target too. -/
inductive Calls (ra : Int64) (R : Rel) : Rel
  | mk {s u v t l m} (enter : Rind.X86_64.call s = some u) (body : R u l m v) (leave : ret u v = some t)
      (pushed : s.vg.unknowns 0 = ra.toBitVec)
      (down : (s.vg.gpr .rsp - 8).toNat ≤ (s.vg.gpr .rsp).toNat)
      (keep : v.vg.unknowns 0 = 0)
      (up : (v.vg.gpr .rsp).toNat < (v.vg.gpr .rsp + 8).toNat) :
      Calls ra R s ([.addr (s.vg.gpr .rsp - 8)] ++ l ++ [.addr (v.vg.gpr .rsp)])
        ([.addr (s.vg.gpr .rsp - 8)] ++ m ++ [.addr (v.vg.gpr .rsp), .addr ra.toBitVec]) t

section Text
variable (prog : Program) [Kraken.WellFormedLayout prog]

/-- Only jumps, padding and labels lie between `a` and `b`. -/
def Glide (a b : Int64) : Prop := ∀ (base : DataMem) (s : State), Path base prog a s [] b s

/-- The text runs `items` from `a` to `b`. -/
def Block (a : Int64) (items : List Instr) (b : Int64) : Prop :=
  ∀ {base s l m t}, L.Holds base s → Steps L items s l m t → Path base prog a s m b t

/-- The text at `a` decides `c`, by a branch on its complement if `flip`. -/
def Test (c : Cond) (flip : Bool) (a yes no : Int64) : Prop :=
  ∀ (base : DataMem) (s : State) (bit : Bool), eval c s.vg = some bit →
    Path base prog a s [.branch (bit ^^ flip)] (if bit then yes else no) s

/-- Where the text puts `code`: from the first address to the second,
whichever way each branch goes. A loop comes back to where it started. -/
inductive Places : VG.Prog observed → Int64 → Int64 → Type
  | block {items a b} (runs : Block L prog a items b) : Places (.block items) a b
  | seq {x y a m b} (first : Places x a m) (second : Places y m b) : Places (.seq x y) a b
  | ite {c x y a yes no b} (flip : Bool) (test : Test prog c flip a yes no)
      (taken : Places x yes b) (other : Places y no b) : Places (.ite c x y) a b
  | loop {c x a head m b} (enter : Glide prog a head) (flip : Bool) (body : Places x head m)
      (test : Test prog c flip m head b) : Places (.loop x c) a b
  | call {name x a ra b} {n e : Nat} {off : Int64} (enter : Glide prog a (span prog n).lower)
      (site : prog[n]? = some (.instr (.regular .W64 .W64 (.call (.rel (.int64 off))))))
      (leave : prog[e]? = some (.instr (.regular .W64 .W64 .ret))) (moves : L.stack = true)
      (next : ra = (span prog n).upper) (body : Places x (ra + off) (span prog e).lower)
      (exit : Glide prog ra b) : Places (.call name x) a b

end Text

variable {L} {prog : Program} [Kraken.WellFormedLayout prog] {base : DataMem}
    {code : VG.Prog observed} {a b : Int64} {s t : State} {l m : List VG.Leak}

/-- The executions of the source that the machine at this place can follow. -/
def Places.run : {code : VG.Prog observed} → {a b : Int64} → Places L prog code a b → Rel
  | .block items, _, _, .block _ => Steps L items
  | _, _, _, .seq x y => Then x.run y.run
  | .ite c _ _, _, _, .ite flip _ x y => Either c flip x.run y.run
  | .loop _ c, _, _, .loop _ flip x _ => Laps c flip x.run
  | _, _, _, .call (ra := ra) _ _ _ _ _ x _ => Calls ra x.run

theorem Steps.source {items : List Instr} (r : Steps L items s l m t) :
    VG.execBlock observed items s = some (t, l) := by
  induction r with
  | nil => rfl
  | cons here _ _ ih =>
    rw [VG.execBlock, show observed.exec _ _ = some _ from here]
    exact Option.map_eq_some_iff.mpr ⟨_, ih, rfl⟩

theorem Places.source (d : Places L prog code a b) (r : d.run s l m t) :
    VG.Exec observed code s l t := by
  induction d generalizing s l m t with
  | block => exact .block (Steps.source r)
  | seq _ _ ihx ihy => obtain ⟨x, y⟩ := r; exact .seq (ihx x) (ihy y)
  | ite _ _ _ _ ihx ihy =>
    obtain ⟨bit, e, arm⟩ := r
    cases bit
    · exact .iteF e (ihy arm)
    · exact .iteT e (ihx arm)
  | loop _ _ _ _ ih =>
    change Laps _ _ _ s l m t at r
    induction r with
    | exit x e => exact .loopExit (ih x) e
    | again x e _ rest => exact .loopNext (ih x) e rest
  | call _ _ _ _ _ _ _ ih => obtain ⟨enter, body, leave⟩ := r; exact .call enter (ih body) leave

/-- The contract still holds wherever a piece of the routine ends. -/
theorem Places.holds (d : Places L prog code a b) (r : d.run s l m t) (h : L.Holds base s) :
    L.Holds base t :=
  h.keeps (Exec.keeps (d.source r))

theorem Places.path (d : Places L prog code a b) (h : L.Holds base s) (r : d.run s l m t) :
    Path base prog a s m b t := by
  induction d generalizing s l m t with
  | block runs => exact runs h r
  | seq x y ihx ihy => obtain ⟨p, q⟩ := r; exact .seq (ihx h p) (ihy (x.holds p h) q)
  | ite flip test x y ihx ihy =>
    obtain ⟨bit, e, arm⟩ := r
    refine .seq (test base s bit e) ?_
    cases bit
    · exact ihy h arm
    · exact ihx h arm
  | @loop c x a head m' b enter flip body test ih =>
    change Laps c flip body.run s l m t at r
    have laps : Path base prog head s m b t := by
      clear enter
      induction r with
      | exit p e => simpa using Path.seq (ih h p) (test base _ false e)
      | again p e _ rest =>
        refine .seq (ih h p) ?_
        simpa using Path.seq (test base _ true e) (rest (body.holds p h))
    exact .seq (enter base s) laps
  | @call _ _ _ _ _ n e off start site leave moves next body after ih =>
    letI := prog.toExecutable.labels
    subst next
    obtain ⟨enter, r, back, pushed, down, keep, up⟩ := r
    have entry := (h.mapped moves).keeps (call_keeps enter)
    have exit := entry.keeps (Exec.keeps (body.source r))
    obtain ⟨push, saved⟩ := Edge.enter (p := span prog n) off enter pushed down entry.regions
    have holds := h.keeps (call_keeps enter)
    have run := Path.seq (.seq (.one site push) (ih holds r)) (.one leave
      (.leave saved back keep up (exit.keeps (ret_keeps back)).regions (exit.top back up)))
    simpa only [List.nil_append, List.append_nil] using Path.seq (start base _) (.seq run (after base _))

/-! Two executions of the same code at the same place whose source traces
agree look the same to the observer, return targets included. -/

theorem src_length (s u : VG.X86_64.State) (src : VG.X86_64.Src) :
    (VG.X86_64.srcAddrs s src).length = (VG.X86_64.srcAddrs u src).length := by
  cases src <;> rfl

theorem vg_length (i : VG.X86_64.Instr) (s u : VG.X86_64.State) :
    (VG.X86_64.addrs i s).length = (VG.X86_64.addrs i u).length := by
  cases i <;> simp only [VG.X86_64.addrs, List.length_cons, List.length_nil, List.length_map, src_length s u]

/-- An instruction's source trace has the same length in every state. -/
theorem leaks_length (i : Instr) (s u : State) : (leaks i s).length = (leaks i u).length := by
  cases h : quiet i with
  | true =>
    rw [leaks_quiet h, leaks_quiet h]
    cases i <;> simp only [addrs, List.length_cons, List.length_nil, vg_length _ s.vg u.vg]
  | false =>
    unfold quiet at h
    split at h
    · rfl
    · cases h

/-- The source's trace, and so where one execution ends in a longer trace,
determines what the observer sees. -/
def Agree (R : Rel) : Prop :=
  ∀ {s₁ s₂ l₁ l₂ m₁ m₂ t₁ t₂ r₁ r₂}, R s₁ l₁ m₁ t₁ → R s₂ l₂ m₂ t₂ → l₁ ++ r₁ = l₂ ++ r₂ →
    l₁ = l₂ ∧ m₁ = m₂

theorem Steps.agree (items : List Instr) : Agree (Steps L items) := by
  intro s₁ s₂ l₁ l₂ m₁ m₂ t₁ t₂ r₁ r₂ x
  induction x generalizing s₂ l₂ m₂ t₂ with
  | nil => intro y _; cases y; exact ⟨rfl, rfl⟩
  | @cons i items s _ _ _ _ _ _ _ ih =>
    intro y eq
    cases y with
    | cons _ _ rest =>
      simp only [List.append_assoc] at eq
      obtain ⟨here, eq⟩ := List.append_inj eq (by simp only [List.length_map, leaks_length _ s s₂])
      obtain ⟨rfl, rfl⟩ := ih rest eq
      rw [(List.map_inj_right fun _ _ h => VG.Leak.addr.inj h).mp here]
      exact ⟨rfl, rfl⟩

theorem Then.agree {R S : Rel} (x : Agree R) (y : Agree S) : Agree (Then R S) := by
  rintro _ _ _ _ _ _ _ _ _ _ ⟨p, q⟩ ⟨p', q'⟩ eq
  simp only [List.append_assoc] at eq
  obtain ⟨rfl, rfl⟩ := x p p' eq
  obtain ⟨rfl, rfl⟩ := y q q' (List.append_cancel_left eq)
  exact ⟨rfl, rfl⟩

theorem Either.agree {c flip} {R S : Rel} (x : Agree R) (y : Agree S) : Agree (Either c flip R S) := by
  rintro _ _ _ _ _ _ _ _ _ _ ⟨bit, _, p⟩ ⟨bit', _, q⟩ eq
  simp only [List.cons_append, List.cons.injEq, VG.Leak.branch.injEq] at eq
  obtain ⟨rfl, eq⟩ := eq
  cases bit
  · obtain ⟨rfl, rfl⟩ := y p q eq; exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := x p q eq; exact ⟨rfl, rfl⟩

theorem Laps.agree {c flip} {R : Rel} (body : Agree R) : Agree (Laps c flip R) := by
  intro s₁ s₂ l₁ l₂ m₁ m₂ t₁ t₂ r₁ r₂ x
  induction x generalizing s₂ l₂ m₂ t₂ with
  | exit p _ =>
    intro y eq
    cases y with
    | exit q _ =>
      simp only [List.append_assoc] at eq
      obtain ⟨rfl, rfl⟩ := body p q eq
      exact ⟨rfl, rfl⟩
    | again q _ _ =>
      simp only [List.append_assoc] at eq
      obtain ⟨rfl, -⟩ := body p q eq
      simp at eq
  | again p _ _ ih =>
    intro y eq
    cases y with
    | exit q _ =>
      simp only [List.append_assoc] at eq
      obtain ⟨rfl, -⟩ := body p q eq
      simp at eq
    | again q _ rest =>
      simp only [List.append_assoc] at eq
      obtain ⟨rfl, rfl⟩ := body p q eq
      simp only [List.cons_append, List.append_cancel_left_eq, List.cons.injEq, true_and] at eq
      obtain ⟨rfl, rfl⟩ := ih rest eq
      exact ⟨rfl, rfl⟩

theorem Calls.agree {ra} {R : Rel} (body : Agree R) : Agree (Calls ra R) := by
  rintro _ _ _ _ _ _ _ _ _ _ ⟨_, p, _⟩ ⟨_, q, _⟩ eq
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
    VG.Leak.addr.injEq] at eq
  obtain ⟨push, eq⟩ := eq
  obtain ⟨rfl, rfl⟩ := body p q eq
  simp only [List.append_cancel_left_eq, List.cons.injEq, VG.Leak.addr.injEq] at eq
  rw [push, eq.1]
  exact ⟨rfl, rfl⟩

theorem Places.agree (d : Places L prog code a b) : Agree d.run := by
  induction d with
  | block => exact Steps.agree _
  | seq _ _ x y => exact Then.agree x y
  | ite _ _ _ _ x y => exact Either.agree x y
  | loop _ _ _ _ x => exact Laps.agree x
  | call _ _ _ _ _ _ _ x => exact Calls.agree x

/-- Every release this code makes from `s` is `Kept`: it makes none, or no
unknown it draws there is other than zero. -/
def Calm (code : VG.Prog observed) (s : State) : Prop :=
  code.all (fun i => !isa.writesSp i) = true ∨ ∀ n, s.vg.unknowns n = 0

theorem Calm.keeps {x : VG.Prog observed} (calm : Calm code s)
    (part : code.all (fun i => !isa.writesSp i) = true → x.all (fun i => !isa.writesSp i) = true)
    (k : Keeps s t) : Calm x t :=
  calm.imp part k.zeros

theorem Steps.follow {items : List Instr} (calm : Calm (.block items) s)
    (e : VG.execBlock observed items s = some (t, l)) : ∃ m, Steps L items s l m t := by
  induction items generalizing s l with
  | nil => cases e; exact ⟨_, .nil⟩
  | cons i items ih =>
    rw [VG.execBlock] at e
    split at e <;> try contradiction
    rename_i u step
    obtain ⟨⟨_, _⟩, rest, eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    have still (h : VG.Code.all (fun i => !isa.writesSp i) (.block (i :: items) : VG.Prog observed) = true) :
        (!isa.writesSp i) = true ∧ items.all (fun i => !isa.writesSp i) = true :=
      Bool.and_eq_true_iff.mp h
    obtain ⟨m, rest⟩ := ih (calm.keeps (x := .block items) (fun h => (still h).2) (exec_keeps step)) rest
    refine ⟨_, .cons step (fun w => ?_) rest⟩
    rcases calm with h | h
    · exact absurd w (by simpa using (still h).1)
    · exact fun _ _ => h _

/-- The machine can follow every execution that makes no call. One that does
must push the machine's return addresses, so it has to come with its `run`. -/
theorem Places.follow (d : Places L prog code a b) (free : code.calls = []) (calm : Calm code s)
    (e : VG.Exec observed code s l t) : ∃ m, d.run s l m t := by
  induction d generalizing s l t with
  | block => cases e with | block e => exact Steps.follow calm e
  | seq x y ihx ihy =>
    obtain ⟨fx, fy⟩ := List.append_eq_nil_iff.mp free
    cases e with
    | seq p q =>
      obtain ⟨_, p'⟩ := ihx fx (calm.keeps (fun h => (Bool.and_eq_true_iff.mp h).1) (.refl s)) p
      obtain ⟨_, q'⟩ := ihy fy (calm.keeps (fun h => (Bool.and_eq_true_iff.mp h).2) (Exec.keeps p)) q
      exact ⟨_, .mk p' q'⟩
  | ite _ _ x y ihx ihy =>
    obtain ⟨fx, fy⟩ := List.append_eq_nil_iff.mp free
    cases e with
    | iteT e p =>
      obtain ⟨_, p⟩ := ihx fx (calm.keeps (fun h => (Bool.and_eq_true_iff.mp h).1) (.refl s)) p
      exact ⟨_, .mk true e p⟩
    | iteF e p =>
      obtain ⟨_, p⟩ := ihy fy (calm.keeps (fun h => (Bool.and_eq_true_iff.mp h).2) (.refl s)) p
      exact ⟨_, .mk false e p⟩
  | @loop c x _ _ _ _ _ flip body _ ih =>
    change ∃ m, Laps c flip body.run s l m t
    generalize hc : VG.Code.loop x c = code at e
    induction e with
    | loopExit p e =>
      cases hc
      obtain ⟨_, p⟩ := ih free calm p
      exact ⟨_, .exit p e⟩
    | loopNext p e _ _ rest =>
      cases hc
      obtain ⟨_, p'⟩ := ih free calm p
      obtain ⟨_, rest⟩ := rest (calm.keeps id (Exec.keeps p)) rfl
      exact ⟨_, .again p' e rest⟩
    | _ => cases hc
  | call => cases free

/-- info: 'Rind.X86_64.Ground.Places.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Places.path

/-- info: 'Rind.X86_64.Ground.Places.follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Places.follow

end Rind.X86_64.Ground
