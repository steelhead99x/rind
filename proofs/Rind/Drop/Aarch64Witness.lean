module
public import Rind.Drop.Aarch64Code
public import Rind.Drop.HeapWitness
@[expose] public section

/-! `drops` holds vacuously of an image that loads nothing, an allocator that
breaks its contract or a machine no caller leaves, so here is an image that
loads every proven function, the wipe and a `__rust_dealloc`, and a machine that
is ready for each entry with a value that owns every block the entry may free. -/

namespace Rind.Drop.AArch64.Witness
open VG ArmPilot ArmPilot.Routine

def zero : Object := Rind.AArch64.Zero.prog

/-- A `__rust_dealloc` that only returns. -/
def deallocRet : Fun := { name := deallocName, words := [0xd65f03c0] }

def objects : List (String × Object) :=
  code.map (fun f => (f.name, f.object)) ++ [(zeroName, zero), (deallocName, deallocRet.object)]

/-- Each object has a page to itself. -/
def symbol (name : String) : Addr :=
  (objects.findIdx? (·.1 == name)).elim 0 fun k => BitVec.ofNat 64 (4096 * k)

/-- The branch field a linker leaves at `q`. -/
def field (q : Addr) (name : String) : BitVec 26 := ((symbol name - q) >>> 2).setWidth 26

/-- `BL` for a call, and `B` for a jump. -/
def opcode (r : Rind.AArch64.Reloc) : BitVec 6 := if r.type = "R_AARCH64_CALL26" then 0b100101 else 0b000101

def image : Image where
  symbols := symbol
  fetch q := (objects[q.toNat / 4096]?).bind fun x => (site x.2 (q.toNat % 4096 / 4)).map fun
    | (w, none) => .ofNat 32 w
    | (_, some r) => opcode r ++ field q r.sym
  veneerAt _ := none
  ip0 _ := 0
  ip1 _ := 0
  nzcv _ := 0

theorem code_linked : code.all (fun f => (List.range f.words.length).all fun i =>
    let q := wordPc (symbol f.name) i
    match site f.object i with
    | some (w, none) => image.fetch q == some (.ofNat 32 w)
    | some (_, some r) => image.fetch q == some (opcode r ++ field q r.sym) &&
        q + (field q r.sym ++ 0#2).signExtend 64 == symbol r.sym
    | none => false) = true := by decide +kernel

theorem zero_linked : zero.emitted.any (fun (ws, rs) => rs.isEmpty &&
    (List.range ws.length).all fun i =>
      image.fetch (wordPc (image.symbols zeroName) i) == ws[i]?.map (BitVec.ofNat 32)) = true := by decide +kernel

/-- An object with no relocations is loaded where its words are. -/
theorem loaded_plain {c : Object} {ws : List Nat} {p : Addr} (emitted : c.emitted = some (ws, []))
    (ok : ∀ i w, ws[i]? = some w → image.fetch (wordPc p i) = some (.ofNat 32 w)) : LoadedCode image c p where
  plain i w h := by
    simp only [site, emitted, Option.bind_eq_bind, Option.bind_some, List.find?_nil, Option.bind_eq_some_iff] at h
    obtain ⟨v, at', eq⟩ := h
    obtain rfl : v = w := congrArg Prod.fst (Option.some.inj eq)
    exact ok i v at'
  address i d name off h := by
    have h := h.1
    simp only [site, emitted, Option.bind_eq_bind, Option.bind_some, List.find?_nil, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, eq⟩ := h
    exact absurd (congrArg Prod.snd (Option.some.inj eq)) (by simp)

theorem loaded : Loaded image code where
  funs f hf := by
    have ok := List.all_eq_true.mp code_linked f hf
    have at' {i x} (h : site f.object i = some x) : i ∈ List.range f.words.length := by
      simp only [site, Fun.object, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
      exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp h.choose_spec.1).1
    constructor
    · intro i w h
      have := List.all_eq_true.mp ok i (at' h)
      simp only [h, beq_iff_eq] at this
      exact this
    all_goals
      intro i name h
      have := List.all_eq_true.mp ok i (at' h)
      simp only [h, Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨_, this⟩
  zero := by
    obtain ⟨⟨ws, rs⟩, emitted, ok⟩ := Option.any_eq_true _ _ |>.mp zero_linked
    simp only [Bool.and_eq_true, List.isEmpty_iff] at ok
    obtain ⟨rfl, ok⟩ := ok
    refine loaded_plain emitted fun i w at' => ?_
    have := List.all_eq_true.mp ok i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at').1)
    rw [at', Option.map_some, beq_iff_eq] at this
    exact this

/-- It never reuses a block, and needs no stack. -/
def env : Env := ⟨leaky, 0⟩

theorem frees : Frees image env := by
  intro a L c pc _ _ _ _ _ _ _ _ _
  have fetch : image.fetch a.pc = some 0xd65f03c0 := by
    rw [pc]
    decide +kernel
  obtain ⟨pcs, z, path, rfl⟩ := runs (.step a (· = { a with pc := a.x 30 }) ⟨_, _, fetch, step_ret rfl a, rfl⟩ fun _ h => .done _ h)
  exact ⟨pcs, _, path, ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, trivial, fun _ _ _ => rfl⟩

/-- A megabyte of stack below 0x300000, and the value at 0x100000, which owns `blocks`. -/
def machine (blocks : List Block) (pc : Addr) : Machine where
  x _ := valueAt
  sp := 0x300000
  pc := pc
  nzcv := 0
  dit := false
  vl := .b128
  z _ := 0
  mem := owned blocks

theorem ready {sh : Shape} {pc : Addr} {room : Nat} (ok : sh.placed = true) (small : room ≤ 4096) :
    Ready (machine sh.blocks pc) sh env (fun _ => False) room ∧ ∀ b ∈ sh.blocks, sh.Has (owned sh.blocks) valueAt b := by
  have := Shape.owned_ready (scratch := Below 0x300000 (room + 0)) (fun _ _ => rfl) ok rfl fun x hx => by
    unfold Below at hx
    unfold valueAt
    bv_omega
  exact ⟨⟨fun _ => (by decide : (0x300000 : BitVec 64).toNat % 16 = 0), this.1⟩, fun b hb => (this.2 b hb).1⟩

/-- Each entry's blocks can all be there. -/
theorem fits : entries.all (fun e => e.room ≤ 4096 && Rind.Drop.aarch64.all fun g =>
    g.name != e.glue || (shape e.glue g.size).placed) = true := by decide +kernel

/-- Each entry drops a value that owns every block the entry may free. -/
theorem dropped {e : Entry} (he : e ∈ entries) : ∃ g ∈ Rind.Drop.aarch64, g.name = e.glue ∧
    let sh := shape e.glue g.size
    let a := machine sh.blocks (symbol e.symbol)
    (∀ b ∈ sh.blocks, sh.Has a.mem valueAt b) ∧ ∃ pcs z, image.Runs a pcs z ∧ Dropped a sh env (fun _ => False) e.room g z := by
  obtain ⟨g, hg, name, drop⟩ := drops loaded frees (by decide) he
  have ok := List.all_eq_true.mp fits e he
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at ok
  have := ready (pc := symbol e.symbol) ((ok.2 g hg).resolve_left (· name)) ok.1
  exact ⟨g, hg, name, this.2, drop _ _ this.1 rfl⟩

end Rind.Drop.AArch64.Witness
