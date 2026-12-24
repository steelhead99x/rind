module
public import Rind.Aarch64.CallBoundary
public import Rind.Aarch64.VgCallLayout
public import Rind.Aarch64.VgListing
public import Rind.Aarch64.SailLink
public import Rind.CallDescProof
@[expose] public section

/-!
# Entry states of the VG calls

`Sound` transfers a postcondition shown from every entry state and for every
readback, so a call without either would transfer every postcondition, even
`False`. Every `vgCall` has both, if its program and tables link, and if
memory has room for the tables beside what `Operands.fits` counts.
-/

open VG VG.AArch64 rind rind.abi
open Rind.AArch64 (Reloc nopWord)
namespace ArmPilot.Routine
open Linked.Emission

/-! ## What a program links to -/

theorem one_addends {i ins w r} (h : one i ins = some (w, r)) : ∀ x ∈ r, x.addend = 0 := by
  cases ins
  case adrSym d sym =>
    simp only [one, Rind.AArch64.layoutInstr, Rind.AArch64.address, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  case align k =>
    simp only [one, Rind.AArch64.layoutInstr] at h
    split at h <;> cases h
    simp
  all_goals
    simp only [one, Rind.AArch64.layoutInstr, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, rfl⟩ := h
    simp

theorem emit_addends {is i ws rs} (h : emit is i = some (ws, rs)) : ∀ x ∈ rs, x.addend = 0 := by
  induction is generalizing i ws rs with
  | nil => cases h; simp
  | cons ins is ih =>
    simp only [emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨w, r, first, ws', rs', rest, rfl, rfl⟩ := h
    intro x hx
    exact (List.mem_append.mp hx).elim (one_addends first x) (ih rest x)

/-- A VG program names every table by its first byte, and calls every function at its entry. -/
theorem lower_addends (c : Prog isa) (i k : Nat) : ∀ f, lower i k c = some f → ∀ r ∈ f.relocs, r.addend = 0 := by
  fun_induction lower i k c
  all_goals
    intro f h
    try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at h
  · obtain ⟨ws, rs, code, rfl⟩ := h
    exact emit_addends (layoutBlock_eq _ _ ▸ code)
  · rename_i ih2 ih1
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact fun r hr => (List.mem_append.mp hr).elim (ih2 a ha r) (ih1 a b hb r)
  · rename_i ih
    obtain ⟨a, ha, _, _, rfl⟩ := h
    exact ih a ha
  · rename_i ih2 ih1
    obtain ⟨b, hb, a, ha, _, _, _, _, _, _, rfl⟩ := h
    exact fun r hr => (List.mem_append.mp hr).elim (ih2 b hb r) (ih1 b a ha r)
  · rename_i ih
    obtain ⟨b, hb, _, _, rfl⟩ := h
    exact ih b hb
  · rename_i ih2 ih1
    obtain ⟨b, hb, a, ha, _, _, _, _, rfl⟩ := h
    exact fun r hr => (List.mem_append.mp hr).elim (ih2 b hb r) (ih1 b a ha r)
  · rename_i ih
    obtain ⟨_, _, h⟩ := h
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact ih b hb
  · subst h
    simp
  · obtain ⟨_, _, h⟩ := h
    split at h <;> cases h
    simp
  · cases h

/-- Room for the words of `c`, its RET, its cold code and the padding. -/
def words (c : Prog isa) : Nat :=
  ((place c 0 (hotEnd 0 c + 1)).elim 0 (·.2)) + 63

theorem function_links {c : Prog isa} (ok : Linked.Emission.function c) :
    ∃ ws rs, (vgObject c).emitted = some (ws, rs) ∧ ws.length ≤ words c ∧ ∀ r ∈ rs, r.addend = 0 := by
  unfold Linked.Emission.function at ok
  split at ok <;> try contradiction
  next j t body =>
  obtain rfl := eq_of_beq ok
  obtain ⟨f, code, stop, len, _⟩ := places c body
  rw [Nat.zero_add] at stop
  refine ⟨_, _, emitted_eq code stop.symm, ?_, lower_addends c _ _ f code⟩
  have pad : Linked.Emission.alignment (f.hot ++ retWord :: f.cold).length 6 < 2 ^ (6 - 2) := Nat.mod_lt _ (by decide)
  simp only [words, body, Option.elim_some, List.length_append, List.length_cons, List.length_replicate] at pad ⊢
  omega

/-! ## The image -/

/-- Each table once. -/
def named (ts : List (String × List (BitVec 64))) : List (String × List (BitVec 64)) :=
  ts.foldr (fun t us => if us.any (·.1 == t.1) then us else t :: us) []

theorem named_nodup (ts : List (String × List (BitVec 64))) : ((named ts).map (·.1)).Nodup := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    change (List.map _ (if (named ts).any (·.1 == t.1) then named ts else t :: named ts)).Nodup
    split
    · exact ih
    · next fresh =>
      refine List.nodup_cons.mpr ⟨fun h => fresh ?_, ih⟩
      obtain ⟨u, hu, e⟩ := List.mem_map.mp h
      exact List.any_eq_true.mpr ⟨u, hu, beq_iff_eq.mpr e⟩

/-- What the kernel checks of a program's link: every function fits its slot,
no name has two meanings, and the tables take at most 16 MiB. -/
def vgLinks (c : Prog isa) (statics : List (String × List (BitVec 64))) : Bool :=
  let ts := named (statics ++ vgTables c)
  decide (c.calls.length < 1023) && decide (words c ≤ 8192) &&
    c.calls.all (fun x => decide (words x.2 ≤ 8192) && x.1 != "") &&
    ts.all (fun t => t.1 != "" && c.calls.all (·.1 != t.1)) &&
    (statics ++ vgTables c).all (fun t => ts.lookup t.1 == some t.2) &&
    decide ((ts.map fun t => 8 * t.2.length + 63).sum ≤ 2 ^ 24)

/-- Every call to one name is to one function. -/
def OneBody (c : Prog isa) : Prop :=
  (c.calls.map fun x => c.calls.lookup x.1) = c.calls.map fun x => some x.2

theorem lookup_index {β : Type} {l : List (String × β)} {f : String} {b : β} (h : l.lookup f = some b) :
    ∃ j : Nat, l.findIdx? (·.1 == f) = some j ∧ l[j]? = some (f, b) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases a with ⟨k, v⟩
    rw [List.lookup_cons] at h
    by_cases e : k = f
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at h
      exact ⟨0, by simp [List.findIdx?_cons], by rw [h]; rfl⟩
    · obtain ⟨j, at', eq⟩ := ih (by simpa [beq_eq_false_iff_ne.mpr (Ne.symm e)] using h)
      exact ⟨j + 1, by simp [List.findIdx?_cons, e, at'], eq⟩

theorem mem_of_lookup {β : Type} {l : List (String × β)} {f : String} {b : β} (h : l.lookup f = some b) : (f, b) ∈ l :=
  let ⟨_, _, at'⟩ := lookup_index h
  List.mem_of_getElem? at'

/-- A caller, then what it calls. -/
def linkObjects (c : Prog isa) : List (String × Object) :=
  ("", vgObject c) :: c.calls.map fun x => (x.1, vgObject x.2)

theorem links_symbol {c : Prog isa} {tables : String → Addr} {x : String × Prog isa} (hx : x ∈ c.calls)
    (named : x.1 ≠ "") (one : OneBody c) :
    ∃ j, symbol (linkObjects c) tables x.1 = loadAddr j ∧ (linkObjects c)[j]? = some (x.1, vgObject x.2) := by
  obtain ⟨j, index, at'⟩ := lookup_index (List.map_inj_left.mp one x hx)
  refine ⟨j + 1, ?_, ?_⟩
  · simp only [symbol, linkObjects, List.findIdx?_cons, beq_eq_false_iff_ne.mpr named.symm, Bool.false_eq_true,
      ite_false, List.findIdx?_map]
    change Option.elim (Option.map _ (c.calls.findIdx? (·.1 == x.1))) _ _ = _
    rw [index]
    rfl
  · simp [linkObjects, at']

/-! ## The machine -/

variable {α β : Type} [rind.abi.Layout β]

/-- The tables, then the arguments. -/
def tabled (ts : List (String × List (BitVec 64))) (args : List (Reg × Arg)) : List ((String ⊕ Reg) × Arg) :=
  ts.map (fun t => (.inl t.1, vgStatic t.2)) ++ args.map fun a => (.inr a.1, a.2)

variable {ts : List (String × List (BitVec 64))}

theorem tabled_refs (args : List (Reg × Arg)) (g : String ⊕ Reg → Addr) : refs (tabled ts args) g =
    ts.map (fun t => ⟨g (.inl t.1), (t.2.flatMap BitVec.toLEBytes).length⟩) ++ refs args (g ∘ .inr) := by
  rw [refs, tabled, List.filterMap_append, List.filterMap_map, List.filterMap_map]
  refine congrArg₂ (· ++ ·) (congrFun List.filterMap_eq_map ts) (List.filterMap_congr fun a _ => ?_)
  rcases a with ⟨r, _ | _ | _ | _ | _⟩ <;> rfl

theorem tabled_refMuts (args : List (Reg × Arg)) (g : String ⊕ Reg → Addr) :
    refMuts (tabled ts args) g = refMuts args (g ∘ .inr) := by
  rw [refMuts, tabled, List.filterMap_append, List.filterMap_map, List.filterMap_map]
  refine (congrArg₂ (· ++ ·) (List.filterMap_eq_nil_iff.mpr fun _ _ => rfl)
    (List.filterMap_congr fun a _ => ?_)).trans (List.nil_append _)
  rcases a with ⟨r, _ | _ | _ | _ | _⟩ <;> rfl

/-- `d` with the tables below its buffers. -/
def withTables (d : Operands Reg β) (ts : List (String × List (BitVec 64))) (distinct : (ts.map (·.1)).Nodup)
    (fit : d.stack + (ts.map fun t => (vgStatic t.2).room).sum + (d.args.map (·.2.room)).sum ≤ 2 ^ 64) :
    Operands (String ⊕ Reg) β where
  args := tabled ts d.args
  stack := d.stack
  clobbers := []
  regs := by
    simp only [tabled, List.map_append, List.map_map]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.map_map (g := Sum.inl) ▸ distinct.map Sum.inl_injective
    · exact List.map_map (g := Sum.inr) ▸ d.regs.map Sum.inr_injective
    · simp
  fits := by
    refine ⟨d.fits.1, ?_⟩
    simp only [tabled, List.map_append, List.map_map, Function.comp_def, List.sum_append]
    omega
  onto m g := (d.onto m (g ∘ .inr)).imp fun _ eq => eq.trans (congrArg (contents m) (tabled_refMuts d.args g).symm)

variable {rust : Aeneas.Std.Result α} {code : Prog isa} {d : Operands Reg β} {value : β → BitVec 64 → α}
  {statics : List (String × List (BitVec 64))} {stack : Nat}

/-- Some machine can enter the call, if its program and tables link and memory
has 32 MiB for the tables and the stack beside the buffers. -/
theorem vgCall_entry (ready : vgReady code stack) (links : vgLinks code statics) (one : OneBody code)
    (aligned : d.stack % 16 = 0) (small : d.stack ≤ 2 ^ 24)
    (room : (d.args.map (·.2.room)).sum ≤ 2 ^ 64 - 2 ^ 25) :
    ∃ s, (vgCall rust code d value statics).entry s := by
  simp only [vgReady, placeable, vgLinks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
    beq_iff_eq] at ready links
  obtain ⟨⟨⟨fn, fns⟩, _⟩, _⟩ := ready
  obtain ⟨⟨⟨⟨⟨count, size⟩, callees⟩, fresh⟩, same⟩, fit⟩ := links
  obtain ⟨ts, def'⟩ : ∃ ts, ts = named (statics ++ vgTables code) := ⟨_, rfl⟩
  rw [← def'] at fresh same fit
  have rooms : (ts.map fun t => (vgStatic t.2).room) = ts.map fun t => 8 * t.2.length + 63 := by
    refine List.map_congr_left fun t _ => ?_
    change (t.2.flatMap BitVec.toLEBytes).length + (64 - 1) = _
    rw [show (t.2.flatMap BitVec.toLEBytes).length = 8 * t.2.length from le_length (k := 8) t.2]
  have distinct : (ts.map (·.1)).Nodup := def' ▸ named_nodup _
  let e := withTables d ts distinct (by rw [rooms]; omega)
  obtain ⟨g, m, passed, whole, near⟩ := e.passed_near
  have mem : ∀ t ∈ ts, (Sum.inl t.1, vgStatic t.2) ∈ e.args := fun t ht =>
    List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have len (ws : List (BitVec 64)) : (ws.flatMap BitVec.toLEBytes).length = 8 * ws.length := le_length (k := 8) ws
  have region : ∀ t ∈ ts, (⟨g (.inl t.1), 8 * t.2.length⟩ : Region) ∈ refs e.args g := fun t ht => by
    rw [show e.args = tabled ts d.args from rfl, tabled_refs, ← len]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  let tables : String → Addr := fun f => if f ∈ ts.map (·.1) then g (.inl f) else 1024
  have placed : ∀ t ∈ ts, tables t.1 = g (.inl t.1) := fun t ht => ite_eq_left (List.mem_map_of_mem ht)
  have fits : Fits (linkObjects code) tables := by
    refine ⟨by simp only [linkObjects, List.length_cons, List.length_map]; omega, ?_, fun f => ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨ws, rs, eq, le, zero⟩ := function_links fn
        exact ⟨ws, rs, eq, by omega, fun r hr => by rw [zero r hr]; decide⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨ws, rs, eq, le, zero⟩ := function_links (fns y hy)
        have := (callees y hy).1
        exact ⟨ws, rs, eq, by omega, fun r hr => by rw [zero r hr]; decide⟩
    · by_cases h : f ∈ ts.map (·.1)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        rw [placed t ht]
        have at' : (g (.inl t.1)).toNat % 64 = 0 := (passed.args _ (mem t ht)).2
        have near := near (ts.map fun t => (.inl t.1, vgStatic t.2)) (d.args.map fun a => (.inr a.1, a.2)) rfl
          ⟨g (.inl t.1), (t.2.flatMap BitVec.toLEBytes).length⟩ (List.mem_append_left _ (by
            rw [refs, List.filterMap_map]
            exact List.mem_filterMap.mpr ⟨t, ht, rfl⟩))
        rw [List.map_map] at near
        change (g (.inl t.1)).toNat ≤ d.stack + (ts.map fun t => (vgStatic t.2).room).sum at near
        rw [rooms] at near
        omega
      · rw [show tables f = 1024 from ite_eq_right h]
        decide
  have symbols : ∀ t ∈ ts, symbol (linkObjects code) tables t.1 = g (.inl t.1) := fun t ht => by
    have none : (linkObjects code).findIdx? (·.1 == t.1) = none := by
      refine List.findIdx?_eq_none_iff.mpr fun x hx => beq_eq_false_iff_ne.mpr ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (fresh t ht).1.symm
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (fresh t ht).2 y hy
    rw [symbol, none, Option.elim_none, placed t ht]
  let s : Rind.AArch64.State :=
    { vg := { gpr := g ∘ .inr, sp := BitVec.ofNat 64 d.stack, mem := m, rd := [], wr := [] }, x29 := 0 }
  let a : Running := ⟨linked (linkObjects code) tables, machineAt 0 s⟩
  have related := machineAt_related 0 s
  have gpr : Machine.gpr a.cpu = g ∘ .inr := funext related.gpr
  have sp : a.cpu.sp = BitVec.ofNat 64 d.stack := related.sp
  have mem' : a.cpu.mem = m := related.mem
  have owned : d.owned (g ∘ .inr) (BitVec.ofNat 64 d.stack) = e.owned g (BitVec.ofNat 64 d.stack) :=
    congrArg (List.cons _) (tabled_refMuts d.args g).symm
  have refs' : ∀ r ∈ refs d.args (g ∘ .inr), r ∈ refs e.args g := fun r hr => by
    rw [show e.args = tabled ts d.args from rfl, tabled_refs]
    exact List.mem_append_right _ hr
  have top : (BitVec.ofNat 64 d.stack).toNat = d.stack := Nat.mod_eq_of_lt d.fits.1
  refine ⟨a, ⟨⟨linked_code fits (k := 0) rfl, fun x hx => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨j, eq, at'⟩ := links_symbol (tables := tables) hx (callees x hx).2 one
    rw [show a.image.symbols x.1 = _ from eq]
    exact linked_code fits at'
  · rw [gpr, sp, mem']
    refine ⟨fun b hb => passed.args (.inr b.1, b.2) (List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩)),
      owned ▸ passed.owned, fun r hr => owned ▸ passed.shared r (refs' r hr)⟩
  · rw [sp, top, aligned]
  · rw [sp, top]
  · rw [gpr]
    intro r hr
    refine whole r ((List.mem_append.mp hr).elim (fun h => List.mem_append_left _ (refs' r h)) fun h =>
      List.mem_append_right _ ?_)
    exact (tabled_refMuts d.args g).symm ▸ h
  · intro t ht
    have ht := mem_of_lookup (same t ht)
    rw [gpr, sp, mem', show a.image.symbols t.1 = _ from symbols t ht, owned]
    exact ⟨passed.args _ (mem t ht), whole _ (List.mem_append_left _ (region t ht)), passed.shared _ (region t ht)⟩

/-- That machine is loaded with the program, and every exit reads back as some result. -/
theorem vgCall_possible (ready : vgReady code stack) (links : vgLinks code statics) (one : OneBody code)
    (aligned : d.stack % 16 = 0) (small : d.stack ≤ 2 ^ 24)
    (room : (d.args.map (·.2.room)).sum ≤ 2 ^ 64 - 2 ^ 25) : Possible (vgCall rust code d value statics) :=
  ⟨(vgCall_entry ready links one aligned small room).imp fun _ s => ⟨s, s.toLoadedVg⟩, fun s u _ _ =>
    let ⟨b, h⟩ := d.onto u.cpu.mem (Machine.gpr s.cpu)
    ⟨_, b, h, rfl⟩⟩

end ArmPilot.Routine
