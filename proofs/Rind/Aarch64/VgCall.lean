module
public import Rind.Aarch64.VgCallLayout
public import Rind.CallDescProof
public import Rind.Leakage
@[expose] public section

/-!
# VG's contracts on Arm's Sail model

VG proves its contracts over its own instruction model. `VgRuns` is such a
contract about the machine: a loaded machine that a VG state describes runs to
its link and stops in a state the postcondition allows.
`Rind.Aarch64.VgCallSail` proves it from VG's own proof. `VgRuns.spec` turns
it into the result of the Rust call.
-/

open VG VG.AArch64 rind rind.abi Aeneas.Std
namespace ArmPilot.Routine

variable {α β : Type} [Layout β]

/-- The VG state that describes a machine, with the regions a contract names. -/
def describe (s : Running) (rd wr : List Region) : State where
  gpr := Machine.gpr s.cpu
  sp := s.cpu.sp
  nf := s.cpu.nzcv.getLsbD 3
  zf := s.cpu.nzcv.getLsbD 2
  c := s.cpu.nzcv.getLsbD 1
  vf := s.cpu.nzcv.getLsbD 0
  dit := s.cpu.dit
  v r := (s.cpu.z r.index).setWidth 128
  mem := s.cpu.mem
  rd := rd
  wr := wr
  syms := s.image.symbols

theorem describe_related (s : Running) (rd wr : List Region) : Related (describe s rd wr) s.cpu where
  gpr _ := rfl
  sp := rfl
  nzcv := by
    simp only [flags, describe]
    generalize s.cpu.nzcv = f
    decide +revert
  dit := rfl
  low _ := rfl
  mem := rfl

/-- The stack below `sp`, then what the contract may write. -/
abbrev owned (stack : Nat) (a : State) : List Region := ⟨a.sp - BitVec.ofNat 64 stack, stack⟩ :: a.wr

/-- Tables at their symbols that nothing the call owns overlaps. -/
def Tabled (ts : List (String × List (BitVec 64))) (stack : Nat) (a : State) : Prop :=
  ∀ t ∈ ts, (vgStatic t.2).At a.mem (a.syms t.1) ∧ (a.syms t.1).toNat + 8 * t.2.length ≤ 2 ^ 64 ∧
    ∀ w ∈ owned stack a, Region.Disjoint ⟨a.syms t.1, 8 * t.2.length⟩ w

/-- A contract of VG's `code`, on the Sail machine. -/
def VgRuns (code : Prog isa) (stack : Nat) (pre : State → Prop) (post : State → State → Prop) : Prop :=
  ∀ (s : Running) (a : State), LoadedVg s.image code s.cpu.pc → Related a s.cpu → a.syms = s.image.symbols →
    a.sp.toNat % 16 = 0 → Tabled (vgTables code) stack a → pre a →
    ∃ u b, VgRun code s [] u ∧ Related b u.cpu ∧ post a b ∧
      Preserves (fun p => InRegions (owned stack a) p 1) s.cpu u.cpu

/-- `VgEntry` read from the state that describes the machine. -/
structure Entered (statics : List (String × List (BitVec 64))) (d : Operands Reg β) (a : State) : Prop
    extends d.Passed a.gpr a.sp a.mem where
  rd : a.rd = refs d.args a.gpr ++ Abi.constRegions a.syms statics
  wr : a.wr = refMuts d.args a.gpr
  room : d.stack ≤ a.sp.toNat
  whole : ∀ r ∈ refs d.args a.gpr ++ refMuts d.args a.gpr, r.base.toNat + r.len ≤ 2 ^ 64
  static : Tabled statics d.stack a

theorem VgRuns.spec {rust : Aeneas.Std.Result α} {code : Prog isa} {d : Operands Reg β} {value : β → BitVec 64 → α}
    {statics : List (String × List (BitVec 64))} {pre : State → Prop} {post : State → State → Prop}
    (run : VgRuns code d.stack pre post) (call : Sound (vgCall rust code d value statics))
    (enter : ∀ a, Entered statics d a → pre a) :
    Aeneas.Std.WP.spec rust fun r => ∃ a b out, Entered statics d a ∧ post a b ∧
      d.Returned a.gpr b.mem out ∧ r = value out (b.gpr .x0) := by
  refine call _ fun s hs => ?_
  let a := describe s (refs d.args (Machine.gpr s.cpu) ++ Abi.constRegions s.image.symbols statics)
    (refMuts d.args (Machine.gpr s.cpu))
  have entered : Entered statics d a :=
    ⟨hs.toPassed, rfl, rfl, hs.room, hs.whole, fun t ht => hs.static t (List.mem_append_left _ ht)⟩
  obtain ⟨u, b, ran, related, post, frame⟩ := run s a hs.toLoadedVg (describe_related ..) rfl hs.aligned
    (fun t ht => hs.static t (List.mem_append_right _ ht)) (enter a entered)
  refine ⟨[], u, ran, frame, ?_⟩
  rintro r ⟨out, returned, rfl⟩
  exact ⟨a, b, out, entered, post, by rw [← related.mem]; exact returned, by rw [← related.gpr]; rfl⟩

/-! ## Reading a description -/

/-- The buffers in order, and whether the code may write each. -/
def buffers (args : List (Reg × Arg)) (gpr : Reg → Addr) : List (Region × Bool) := args.filterMap fun
  | (r, .ref bytes _) => some (⟨gpr r, bytes.length⟩, false)
  | (r, .refMut bytes _) => some (⟨gpr r, bytes.length⟩, true)
  | (r, .out size _) => some (⟨gpr r, size⟩, true)
  | _ => none

theorem refs_buffers (args : List (Reg × Arg)) (gpr : Reg → Addr) :
    refs args gpr = ((buffers args gpr).filter (!·.2)).map (·.1) := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    rcases a with ⟨r, _ | _ | _ | _⟩ <;> simpa [refs, buffers] using ih

theorem refMuts_buffers (args : List (Reg × Arg)) (gpr : Reg → Addr) :
    refMuts args gpr = ((buffers args gpr).filter (·.2)).map (·.1) := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    rcases a with ⟨r, _ | _ | _ | _⟩ <;> simpa [refMuts, buffers] using ih

theorem mem_buffers {args : List (Reg × Arg)} {gpr : Reg → Addr} {b : Region × Bool} (h : b ∈ buffers args gpr) :
    b.1 ∈ refs args gpr ++ refMuts args gpr ∧ (b.2 = true → b.1 ∈ refMuts args gpr) := by
  rw [refs_buffers, refMuts_buffers]
  rcases b with ⟨r, _ | _⟩
  · exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h, rfl⟩, rfl⟩), nofun⟩
  · have : r ∈ ((buffers args gpr).filter (·.2)).map (·.1) := List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
    exact ⟨List.mem_append_right _ this, fun _ => this⟩

private theorem apart_of {bs : List (Region × Bool)}
    (own : ((bs.filter (·.2)).map (·.1)).Pairwise Region.Disjoint)
    (shared : ∀ r ∈ (bs.filter (!·.2)).map (·.1), ∀ w ∈ (bs.filter (·.2)).map (·.1), r.Disjoint w) :
    bs.Pairwise fun a b => (a.2 || b.2) → a.1.Disjoint b.1 := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    have member (c : Region × Bool) (hc : c ∈ bs) (w : c.2 = true) : c.1 ∈ (bs.filter (·.2)).map (·.1) :=
      List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, w⟩, rfl⟩
    rcases b with ⟨r, _ | _⟩
    · simp only [List.filter_cons, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.map_cons,
        List.forall_mem_cons] at own shared
      exact .cons (fun c hc w => shared.1 _ (member c hc (by simpa using w))) (ih own shared.2)
    · simp only [List.filter_cons, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, List.map_cons,
        List.pairwise_cons, List.forall_mem_cons] at own shared
      refine .cons (fun c hc _ => ?_) (ih own.2 fun r hr w hw => (shared r hr).2 w hw)
      rcases c with ⟨c, _ | _⟩
      · exact fun x hr hc' => (shared c (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hc, rfl⟩, rfl⟩)).1 x hc' hr
      · exact own.1 c (member _ hc rfl)

section
variable {statics : List (String × List (BitVec 64))} {d : Operands Reg β} {a : State}

theorem Entered.stack (_ : Entered statics d a) {r : Region} (hr : r ∈ stackBelow a.sp d.stack) :
    r = ⟨a.sp - BitVec.ofNat 64 d.stack, d.stack⟩ := by
  revert hr
  cases d.stack with
  | zero => exact nofun
  | succ n => exact fun hr => List.mem_singleton.mp hr

/-- What a description must say to be of the function that `sig` declares:
it passes the buffers and meets the bounds that the signature names. -/
structure Describes (d : Operands Reg β) (sig : Sig) (pre : Curry (sig.words 64) (Mem → Prop)) (a : State) : Prop where
  regs : (sig.words 64).length ≤ 8
  lists : Sig.lists 64 a.mem sig.params ((argRegs.take (sig.words 64).length).map a.gpr) = []
  bufs : Sig.bufs sig.params ((argRegs.take (sig.words 64).length).map a.gpr) = buffers d.args a.gpr
  extra : Curry.apply _ pre ((argRegs.take (sig.words 64).length).map a.gpr) a.mem

variable {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)} {writeArgs : Bool}
  {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

/-- What every VG contract asks of a call without named tables. -/
private theorem Entered.common (h : Entered statics d a) (e : Describes d sig pre a) :
    (leakage.inputs abi d.stack sig pre leak writeArgs).pre { a with rd := refs d.args a.gpr } := by
  have few : (sig.words 64).length ≤ argRegs.length := e.regs
  have none : (sig.words 64).length - argRegs.length = 0 := by omega
  have own : (refMuts d.args a.gpr).Pairwise Region.Disjoint := (List.pairwise_cons.mp h.owned).2
  have shared : ∀ r ∈ refs d.args a.gpr, ∀ w ∈ refMuts d.args a.gpr, r.Disjoint w :=
    fun r hr w hw => h.shared r hr w (List.mem_cons_of_mem _ hw)
  simp only [leakage.inputs, Sig.contract, abi, List.length_map, few, ite_true, none, List.map_nil, List.append_nil, e.lists, e.bufs,
    e.extra, and_true, Bool.cond_false]
  refine ⟨?_, refs_buffers .., h.wr.trans (refMuts_buffers ..), ?_, fun r hr b hb => ?_, fun b hb => ?_⟩
  · split
    · trivial
    · exact h.room
  · rw [refMuts_buffers] at own shared
    rw [refs_buffers] at shared
    exact apart_of own shared
  · rw [h.stack hr]
    rcases List.mem_append.mp (mem_buffers hb).1 with hb | hb
    · exact fun x hs hb' => h.shared _ hb _ List.mem_cons_self x hb' hs
    · exact (List.pairwise_cons.mp h.owned).1 _ hb
  · exact h.whole _ (mem_buffers hb).1

theorem Entered.plain (h : Entered [] d a) (e : Describes d sig pre a) :
    (leakage.inputs abi d.stack sig pre leak writeArgs).pre a := by
  have := h.common (writeArgs := writeArgs) (leak := leak) e
  have rd : a.rd = refs d.args a.gpr := h.rd.trans (List.append_nil _)
  rwa [← rd] at this

theorem Entered.consts {c : String × List (BitVec 64)} {cs} (h : Entered (c :: cs) d a) (e : Describes d sig pre a) :
    (leakage.inputs (abi.withConsts (c :: cs)) d.stack sig pre leak writeArgs).pre a := by
  have few : (sig.words 64).length ≤ argRegs.length := e.regs
  have plain := h.common (writeArgs := writeArgs) (leak := leak) e
  have len : (Abi.constRegions a.syms (c :: cs)).length = (c :: cs).length := List.length_map ..
  have take : a.rd.take (a.rd.length - (c :: cs).length) = refs d.args a.gpr := by
    rw [h.rd, List.length_append, len, Nat.add_sub_cancel, List.take_left]
  have drop : a.rd.drop (a.rd.length - (c :: cs).length) = Abi.constRegions a.syms (c :: cs) := by
    rw [h.rd, List.length_append, len, Nat.add_sub_cancel, List.drop_left]
  simp only [leakage.inputs, Sig.contract, Abi.withConsts, abi, List.length_map, few, ite_true] at plain ⊢
  rw [take, drop]
  obtain ⟨wf, plain⟩ := plain
  refine ⟨⟨wf, rfl, ?_, ?_, ?_⟩, plain⟩
  · intro t ht i hi
    obtain ⟨held, _⟩ := h.static t ht
    have bytes := held.1
    rw [show (t.2.flatMap BitVec.toLEBytes).length = 8 * t.2.length from le_length (k := 8) t.2] at bytes
    exact (read_le (k := 8) (by decide) bytes i hi).trans (List.getElem_eq_getD ..)
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨_, fit, apart⟩ := h.static t ht
    refine ⟨fit, fun w hw => apart w (List.mem_cons_of_mem _ hw), fun w hw => ?_⟩
    rw [h.stack hw]
    exact apart _ List.mem_cons_self
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact (h.static t ht).1.2

theorem Entered.apart (h : Entered statics d a) : a.wr.Pairwise Region.Disjoint :=
  h.wr ▸ (List.pairwise_cons.mp h.owned).2

theorem Entered.reads (h : Entered [] d a) : ∀ r ∈ a.rd, ∀ w ∈ a.wr, r.Disjoint w := by
  rw [h.rd, h.wr]
  exact fun r hr w hw => h.shared r ((List.mem_append.mp hr).resolve_right nofun) w (.tail _ hw)

theorem Entered.value (h : Entered statics d a) {r : Reg} {v : BitVec 64} (mem : (r, .imm v) ∈ d.args) :
    a.gpr r = v := h.args _ mem

theorem Entered.ref (h : Entered statics d a) {r : Reg} {bs : List (BitVec 8)} {al : ℕ+}
    (mem : (r, .ref bs al) ∈ d.args) : memoryBytes a.mem (a.gpr r) bs.length = bs := (h.args _ mem).1

theorem Entered.refMut (h : Entered statics d a) {r : Reg} {bs : List (BitVec 8)} {al : ℕ+}
    (mem : (r, .refMut bs al) ∈ d.args) : memoryBytes a.mem (a.gpr r) bs.length = bs := (h.args _ mem).1
end

private theorem flat_u8 (xs : List U8) : xs.flatMap bytes = xs.map (·.bv) := by
  have one (b : BitVec 8) : b.toLEBytes = [b] := by revert b; decide +kernel
  exact (List.flatMap_congr fun x _ => one x.bv).trans List.map_eq_flatMap.symm

theorem bytes_slice (xs : Slice U8) : bytes xs = xs.val.map (·.bv) := flat_u8 _
theorem bytes_array {n} (xs : Aeneas.Std.Array U8 n) : bytes xs = xs.val.map (·.bv) := flat_u8 _

/-- The words that VG's specifications read are the ones whose bytes memory holds. -/
theorem words_u64 {m : Mem} {p : Addr} {n : Nat} {xs : List U64}
    (h : memoryBytes m p n = xs.flatMap bytes) :
    ((List.range xs.length).map fun i => m.readW (p + BitVec.ofNat 64 (8 * i)) 64) = xs.map (·.bv) :=
  List.ext_getElem (by simp) fun i _ hi => by
    rw [List.getElem_map, List.getElem_range, List.getElem_map]
    exact read_words h i (by simpa using hi)

end ArmPilot.Routine
