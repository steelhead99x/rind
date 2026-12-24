module
public import Rind.X86_64.Kraken.Unknowns

/-!
# Binding a routine to the text the linker places

A `Text` is a routine's machine code as pieces: its own instructions, and the
branches, fixed jumps and padding its layout adds. `Text.link` is that text
at one start address, with each displacement the one the linker writes for
the addresses it chose.

A `Site` is any program that holds the routine's text and, wherever the
linker put them, the text and return of each function it calls. Nothing about
it is checked but what a linker must ensure: each operand is within a 32-bit
displacement, each static is aligned, and each call goes to its function.

`walk` follows the source through the texts. It is one pass over closed
data, which the kernel evaluates, and `walk_sound` turns it into `Places` at
every site.
-/

@[expose] public section
namespace Rind.X86_64.Ground

/-- One piece of a text and the bytes it takes. -/
inductive Piece
  | instr (i : Instr) (size : Nat)
  | jcc (c : Cond) (to : String) (size : Nat)
  | jmp (to : String) (size : Nat)
  | nop (size : Nat)
  | label (name : String)
  | call (name : String) (size : Nat)
  deriving Repr

def Piece.size : Piece → Nat
  | .instr _ n | .jcc _ _ n | .jmp _ n | .nop n | .call _ n => max 1 n
  | .label _ => 0

def Piece.is (name : String) : Piece → Bool
  | .label n => n == name
  | _ => false

abbrev Text := List Piece

/-- The bytes before the piece `n`. -/
def Text.offset (T : Text) (n : Nat) : Nat := ((T.take n).map Piece.size).sum

/-- The functions a routine calls, by the names its calls give them. -/
abbrev Library := List (String × Text)

variable (L : Linkage)

/-- The address a RIP-relative operand names. -/
def target (i : Instr) : Option VG.Addr :=
  match symbol i, i with
  | some m, _ => some (L.addr m.name + .ofInt 64 m.disp)
  | none, .rip _ name _ => some (L.addr name)
  | none, _ => none

/-- The alignment an instruction's RIP-relative operand needs. -/
def alignment : Instr → Nat
  | .rip (.movdqa _) .. => 16
  | .rip (.vmovdqa64 _) .. => 32
  | _ => 1

/-- What the linker ensures of an instruction it places at `p` with the
displacement `disp`. -/
structure Reaches (p : Std.Rco Int64) (disp : BitVec 32) (i : Instr) : Prop where
  linked : ∀ a, target L i = some a → Linked p disp a
  aligned : ∀ a, target L i = some a → a.toNat % alignment i = 0

theorem translateLoad_target {i offset} {j : { j // SymbolLoad i j offset }}
    (_ : translateLoad offset i = some j) : ∃ m, symbol i = some m :=
  have ⟨m, h, _⟩ := j.property
  ⟨m, h⟩

theorem translateStatic_target {i offset read} (tr : translateStatic offset i = some read) :
    target L i = some (L.addr read.name) ∧ alignment i = read.align := by
  unfold translateStatic at tr
  split at tr <;> first
    | (cases tr; done)
    | (cases tr; exact ⟨rfl, rfl⟩)
    | (simp only [StaticRead.packed, Option.map_eq_some_iff] at tr
       obtain ⟨_, _, rfl⟩ := tr
       exact ⟨rfl, rfl⟩)

/-- An instruction's Kraken form with the displacement `disp`. -/
def form (disp : BitVec 32) (i : Instr) : Option _root_.Instr :=
  match translate i with
  | some j => some j.val
  | none => match translateUpdate i with
  | some j => some j.val
  | none => match translateStack i with
  | some j => some j.val
  | none => match translateTable i with
  | some read => some read.ast
  | none => match translateLoad disp i with
  | some j => some j.val
  | none => (translateStatic disp i).map StaticRead.ast

/-- Whether an instruction has a place, whatever its displacement. -/
def placeable (N : Needs) (i : Instr) : Bool :=
  match translate i with
  | some _ => true
  | none => match translateUpdate i with
  | some _ => true
  | none => match translateStack i with
  | some _ => N.stack
  | none => match translateTable i with
  | some read => decide ((read.name, read.words) ∈ N.statics)
  | none => match translateLoad 0 i with
  | some _ => (symbol i).any fun m => decide (m.name ∈ N.symbols)
  | none => (translateStatic 0 i).any fun read => decide ((read.name, read.words) ∈ N.statics)

theorem translateLoad_isSome (disp : BitVec 32) (i : Instr) :
    (translateLoad disp i).isSome = (translateLoad 0 i).isSome := by
  unfold translateLoad
  split <;> rfl

theorem translateStatic_image (disp : BitVec 32) (i : Instr) :
    (translateStatic disp i).map (fun r => (r.name, r.words)) =
      (translateStatic 0 i).map fun r => (r.name, r.words) := by
  unfold translateStatic
  split <;> try rfl
  rename_i op l d r name ws
  have := translateLoad_isSome disp (.vbinSym op l d r ⟨name, 0⟩)
  simp only [StaticRead.packed, Option.map_map, Function.comp_def]
  cases h : translateLoad disp (.vbinSym op l d r ⟨name, 0⟩) <;>
    cases h' : translateLoad 0 (.vbinSym op l d r ⟨name, 0⟩) <;> simp_all

variable {L} in
theorem form_placed {i : Instr} (h : placeable L.toNeeds i = true) (disp : BitVec 32) :
    ∃ j, form disp i = some j ∧ ∀ p, Reaches L p disp i → Placed L p i j := by
  unfold placeable at h
  unfold form
  split at h
  · exact ⟨_, rfl, fun _ _ => .plain ‹_›⟩
  split at h
  · exact ⟨_, rfl, fun _ _ => .update ‹_›⟩
  split at h
  · exact ⟨_, rfl, fun _ _ => .stack ‹_› h⟩
  split at h
  · exact ⟨_, rfl, fun _ _ => .table ‹_› (of_decide_eq_true h)⟩
  have load := translateLoad_isSome disp i
  split at h
  · rename_i tr
    rw [tr] at load
    obtain ⟨j, tr⟩ := Option.isSome_iff_exists.mp load
    obtain ⟨m, operand, named⟩ : ∃ m, symbol i = some m ∧ m.name ∈ L.symbols := by
      cases hm : symbol i with
      | none => rw [hm] at h; cases h
      | some m => rw [hm] at h; exact ⟨m, rfl, of_decide_eq_true h⟩
    rw [tr]
    exact ⟨_, rfl, fun _ r => .symbol tr operand named (r.linked _ (by simp only [target, operand]))⟩
  · rename_i tr
    rw [tr] at load
    have none : translateLoad disp i = none := Option.not_isSome_iff_eq_none.mp (by rw [load]; exact Bool.false_ne_true)
    rw [none]
    have image := translateStatic_image disp i
    cases tr' : translateStatic 0 i with
    | none => rw [tr'] at h; cases h
    | some read' =>
      rw [tr'] at h image
      obtain ⟨read, tr, same⟩ := Option.map_eq_some_iff.mp image
      rw [tr]
      obtain ⟨to, align⟩ := translateStatic_target L tr
      refine ⟨_, rfl, fun _ r => .static tr ?_ (r.linked _ to) (align ▸ r.aligned _ to)⟩
      rw [same]; exact of_decide_eq_true h

variable (T : Text)

/-- The address of the piece `n` when the text starts at `start`. -/
def Text.pc (start : Int64) (n : Nat) : Int64 := start + .ofNat (T.offset n)

/-- The displacement the linker writes into the instruction `i` at the piece `n`. -/
def Text.disp (start : Int64) (n : Nat) (i : Instr) : BitVec 32 :=
  match target L i with
  | some a => (a - (T.pc start (n + 1)).toBitVec).setWidth 32
  | none => 0

/-- A position in a text: the piece there and all after it. -/
abbrev Cursor := Nat × Text

def Text.find (to : String) : Option Cursor :=
  (T.findIdx? (·.is to)).map fun k => (k, T.drop k)

/-- What Kraken has no form for is data, which faults. -/
def data (size : Nat) : Directive := .byteArray ⟨Array.replicate (max 1 size) 0xCC⟩

/-- The Kraken directive for the piece `n`. -/
def Piece.directive (start : Int64) (n : Nat) : Piece → Directive
  | .instr i size => match form (T.disp L start n i) i with
    | some j => .instr j
    | none => data size
  | .jcc c to size => match cc c with
    | some code => .instr (.regular .W64 .W64 (.jcc code to))
    | none => data size
  | .jmp to _ => .instr (.regular .W64 .W64 (.jmp (.rel (.int64
      (T.pc start (((T.find to).map Prod.fst).getD 0) - T.pc start (n + 1))))))
  | .nop size => .instr (.regular .W64 .W64 (.nop size))
  | .label name => .label name
  | .call name _ => .instr (.regular .W64 .W64 (.call (.rel (.int64
      (.ofBitVec (L.addr name) - T.pc start (n + 1))))))

/-- The Kraken directives that the text linked at `start` is. -/
def Text.link (start : Int64) : Program := T.mapIdx fun n p => p.directive L T start n

/-- What the linker ensures of a text it starts at `start`: every RIP-relative
operand is within a 32-bit displacement, and every static loaded aligned is
aligned. -/
structure Linkable (start : Int64) : Prop where
  near : ∀ {n i size}, T[n]? = some (.instr i size) → ∀ a, target L i = some a →
    -2 ^ 31 ≤ (a - (T.pc start (n + 1)).toBitVec).toInt ∧ (a - (T.pc start (n + 1)).toBitVec).toInt < 2 ^ 31
  aligned : ∀ {i size}, .instr i size ∈ T → ∀ a, target L i = some a → a.toNat % alignment i = 0

/-- The linked program holds the text from its directive `k` on. -/
structure Sits (prog : Program) [Kraken.WellFormedLayout prog] (k : Nat) : Prop where
  here : ∀ {n p}, T[n]? = some p → prog[k + n]? = some (p.directive L T (span prog k).lower n)
  size : ∀ {n p}, T[n]? = some p → Kraken.Layout.size (p := prog) (k + n) = p.size
  linkable : Linkable L T (span prog k).lower

/-- The linked program holds a text from its directive `k` on, and a return
after it. -/
structure Whole (prog : Program) [Kraken.WellFormedLayout prog] (k : Nat) : Prop extends Sits L T prog k where
  ret : prog[k + T.length]? = some (.instr (.regular .W64 .W64 .ret))

/-- The linked program holds a whole function at the address of its name. -/
def Function (prog : Program) [Kraken.WellFormedLayout prog] (f : String × Text) : Prop :=
  ∃ k, Whole L f.2 prog k ∧ (span prog k).lower.toBitVec = L.addr f.1

/-- Where the linker put a text, the functions it calls and the names it uses,
in a program that may hold anything else. -/
structure Site (N : Needs) (lib : Library) (T : Text) where
  program : Program
  layout : Kraken.WellFormedLayout program
  addr : String → VG.Addr
  index : Nat
  sits : Sits { N with addr } T program index
  library : ∀ f ∈ lib, Function { N with addr } program f

variable {N : Needs} {T}

theorem disp32 {x : BitVec 64} (lo : -2 ^ 31 ≤ x.toInt) (hi : x.toInt < 2 ^ 31) :
    (x.setWidth 32).signExtend 64 = x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_setWidth]
  have := BitVec.toInt_eq_toNat_bmod x
  rw [Int.bmod_def] at this ⊢
  split at this <;> split <;> omega

namespace Sits
variable {L : Linkage} {prog : Program} [Kraken.WellFormedLayout prog] {k : Nat} (S : Sits L T prog k)

/-- The address of the piece `n`. -/
abbrev pc (_ : Sits L T prog k) (n : Nat) : Int64 := T.pc (span prog k).lower n

include S

theorem lower {n : Nat} (h : n ≤ T.length) : (span prog (k + n)).lower = S.pc n := by
  induction n with
  | zero => simp [Text.pc, Text.offset]
  | succ n ih =>
    have here : T[n]? = some T[n] := List.getElem?_eq_getElem h
    have ih := ih (Nat.le_of_succ_le h)
    have next : prog.toExecutable.program[k + n]? =
        some ⟨T[n].directive L T (span prog k).lower n, Kraken.Layout.size (p := prog) (k + n)⟩ := by
      simp only [Kraken.Layout.apply, List.getElem?_mapIdx, S.here here, Option.map_some]
    simp only [span] at ih ⊢
    rw [← Nat.add_assoc, Kraken.Executable.addrOf_succ _ next, ih, S.size here]
    simp only [Text.pc, Text.offset, List.take_add_one, here, Option.toList_some, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [Int64.ofNat_add, Int64.add_assoc]

theorem first : S.pc 0 = (span prog k).lower := by simp [pc, Text.pc, Text.offset]

theorem at_ {n : Nat} {p : Piece} (h : T[n]? = some p) :
    (span prog (k + n)).lower = S.pc n ∧
      (span prog (k + n)).upper = S.pc (n + 1) :=
  have ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
  ⟨S.lower (Nat.le_of_lt lt), S.lower (n := n + 1) lt⟩

omit S in
private theorem findLabel {prog : Program} (unique : (Kraken.Program.labels prog).Nodup) {n : Nat} {to : String}
    (h : prog[n]? = some (.label to)) : prog.findIdx? (·.isLabel to) = some n := by
  induction prog generalizing n with
  | nil => cases h
  | cons d prog ih =>
    rw [List.findIdx?_cons]
    cases n with
    | zero => cases h; rw [ite_eq_left (by simp)]
    | succ n =>
      have mem : to ∈ Kraken.Program.labels prog :=
        List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? h, rfl⟩
      have ⟨other, unique⟩ : ¬ d.isLabel to = true ∧ (Kraken.Program.labels prog).Nodup := by
        cases d with
        | label l =>
          have both := List.nodup_cons.mp (show (l :: Kraken.Program.labels prog).Nodup from unique)
          exact ⟨fun h => both.1 (by cases Kraken.Directive.isLabel_iff.mp h; exact mem), both.2⟩
        | _ => exact ⟨by simp, unique⟩
      rw [ite_eq_right other, ih unique h]; rfl

theorem label {to : String} {n : Nat} (h : T.findIdx? (·.is to) = some n) :
    prog.toExecutable.labels.label? to = some (S.pc n) := by
  obtain ⟨lt, is, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  have here : T[n]? = some (.label to) := by
    rw [List.getElem?_eq_getElem lt]
    unfold Piece.is at is
    split at is
    · rename_i eq; rw [eq, eq_of_beq is]
    · cases is
  rw [Kraken.label?_eq_some_addrOf (findLabel Kraken.WellFormedLayout.unique_labels (S.here here)), ← (S.at_ here).1]
  rfl

theorem step {n size : Nat} {i : Instr} {base : DataMem} {s t : State}
    (here : T[n]? = some (.instr i size)) (ok : placeable L.toNeeds i = true) (h : L.Holds base s)
    (e : exec i s = some t) (kept : isa.writesSp i = true → Kept s t) :
    Path base prog (S.pc n) s (L.expose i (leaks i s))
      (S.pc (n + 1)) t := by
  letI := prog.toExecutable.labels
  obtain ⟨j, hj, placed⟩ := form_placed ok (T.disp L (span prog k).lower n i)
  have atPC := S.here here
  simp only [Piece.directive, hj] at atPC
  obtain ⟨lower, upper⟩ := S.at_ here
  have reaches : Reaches L (span prog (k + n)) (T.disp L (span prog k).lower n i) i := by
    refine ⟨fun a ha => ?_, S.linkable.aligned (List.mem_of_getElem? here)⟩
    obtain ⟨lo, hi⟩ := S.linkable.near here a ha
    simp only [Linked, upper, Text.disp, ha]
    rw [disp32 lo hi, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← lower, ← upper]
  exact .one atPC ((placed _ reaches).edge h e kept)

end Sits

/-! ## The checker -/

/-- The steps a run of padding, labels and jumps may take before the checker
gives up. LLVM pads to 64 bytes with at most seven NOPs. -/
def fuel : Nat := 64

/-- Past the labels, padding and fixed jumps at a cursor. -/
def glide (T : Text) : Nat → Cursor → Cursor
  | 0, p => p
  | f + 1, p => match p with
    | (n, .label _ :: r) | (n, .nop _ :: r) => glide T f (n + 1, r)
    | (_, .jmp to _ :: _) => match T.find to with
      | some q => glide T f q
      | none => p
    | _ => p

def negate : Cond → Option Cond
  | .vg .e => some (.vg .ne) | .vg .ne => some (.vg .e)
  | .vg .b => some (.vg .ae) | .vg .ae => some (.vg .b)
  | .a => some .be | .be => some .a
  | .g => some .le | .le => some .g
  | .ge => some .l | .l => some .ge
  | .rcxz | .rcxnz => none

/-- The branch that decides `c` after a cursor: whether it is on `c`'s
complement, and where it goes if `c` holds and if not. -/
def branch (T : Text) (c : Cond) (p : Cursor) : Option (Bool × Cursor × Cursor) :=
  match glide T fuel p with
  | (n, .jcc c' to _ :: r) =>
    if (cc c').isSome then (T.find to).bind fun q =>
      if c' = c then some (false, q, (n + 1, r))
      else if negate c = some c' then some (true, (n + 1, r), q)
      else none
    else none
  | _ => none

/-- The source's own padding, which the text spells out as NOPs and jumps. -/
def pads : Instr → Bool
  | .align _ | .jmpAlign _ => true
  | _ => false

def walkBlock (N : Needs) (T : Text) : List Instr → Cursor → Option Cursor
  | [], p => some (glide T fuel p)
  | i :: is, p =>
    if pads i then walkBlock N T is p
    else match glide T fuel p with
      | (n, .instr i' _ :: r) => if i' = i ∧ placeable N i = true then walkBlock N T is (n + 1, r) else none
      | _ => none

/-- Whether a walk stops at the end of its text, where the return goes. -/
def ends (T : Text) (q : Option Cursor) : Bool := q.any (·.1 == T.length)

/-- Follow the source through the text from a cursor to the first piece after
it. Arms must meet, a loop must come back to its start, and a call must go to
a function whose own text runs the body the source gives it. -/
def walk (N : Needs) (lib : Library) : VG.Prog observed → Text → Cursor → Option Cursor
  | .block is, T, p => walkBlock N T is p
  | .seq x y, T, p => (walk N lib x T p).bind (walk N lib y T)
  | .ite c x y, T, p => (branch T c p).bind fun q => (walk N lib x T q.2.1).bind fun a =>
    (walk N lib y T q.2.2).bind fun b => if a.1 = b.1 then some a else none
  | .loop x c, T, p => (walk N lib x T (glide T fuel p)).bind fun m => (branch T c m).bind fun q =>
    if (glide T fuel q.2.1).1 = (glide T fuel p).1 then some (glide T fuel q.2.2) else none
  | .call name x, T, p => match glide T fuel p with
    | (n, .call name' _ :: r) =>
      if name' = name ∧ N.stack = true then (lib.lookup name).bind fun F =>
        if ends F (walk N lib x F (0, F)) then some (glide T fuel (n + 1, r)) else none
      else none
    | _ => none
  | _, _, _ => none

theorem negate_eval {c c' : Cond} (h : negate c = some c') {s : Cpu} {b : Bool}
    (e : eval c s = some b) : eval c' s = some (!b) := by
  cases c with
  | vg c =>
    cases c <;> cases h <;> simp only [eval, VG.X86_64.eval] at e ⊢
    all_goals first
      | (rw [e]; rfl)
      | (obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e; simpa using hv)
  | _ =>
    cases h
    all_goals
      simp only [eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      rcases e with ⟨x, hx, y, hy, hxy⟩
      first
      | (rcases hxy with rfl; simp only [eval, hx, hy]; cases x <;> cases y <;> rfl)
      | (obtain ⟨z, hz, rfl⟩ := hxy; simp only [eval, hx, hy, hz]; cases x <;> cases y <;> cases z <;> rfl)

section Sound
variable {L : Linkage} {prog : Program} [Kraken.WellFormedLayout prog] {k : Nat}

/-- A cursor's rest is the text from its index. -/
def Cursor.on (T : Text) (p : Cursor) : Prop := p.2 = T.drop p.1

theorem Cursor.on.head {n : Nat} {p : Piece} {r : Text} (h : Cursor.on T (n, p :: r)) :
    T[n]? = some p ∧ Cursor.on T (n + 1, r) := by
  have h : p :: r = T.drop n := h
  constructor
  · rw [← List.head?_drop, ← h]; rfl
  · change r = T.drop (n + 1)
    rw [← List.tail_drop, ← h]; rfl

theorem Text.find_on {to : String} {q : Cursor} (h : T.find to = some q) :
    Cursor.on T q ∧ T.findIdx? (·.is to) = some q.1 := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, hk⟩

theorem Glide.refl {a : Int64} : Glide prog a a := fun _ _ => .nil

theorem Glide.trans {a b c : Int64} (x : Glide prog a b) (y : Glide prog b c) : Glide prog a c :=
  fun base s => .seq (x base s) (y base s)

variable (S : Sits L T prog k)
include S

theorem glide_sound (f : Nat) : ∀ p, Cursor.on T p →
    Cursor.on T (glide T f p) ∧ Glide prog (S.pc p.1) (S.pc (glide T f p).1) := by
  letI := prog.toExecutable.labels
  induction f with
  | zero => exact fun p h => ⟨h, .refl⟩
  | succ f ih =>
    rintro ⟨n, ps⟩ h
    unfold glide
    split
    · rename_i eq; cases eq
      obtain ⟨here, rest⟩ := h.head
      obtain ⟨on, path⟩ := ih _ rest
      refine ⟨on, ?_⟩
      have same : S.pc (n + 1) = S.pc n := by
        simp only [Text.pc, Text.offset, List.take_add_one, here, Option.toList_some,
          List.map_append, List.sum_append, List.map_cons, List.map_nil, Piece.size,
          List.sum_cons, List.sum_nil, Nat.add_zero]
      exact same ▸ path
    · rename_i size _ eq; cases eq
      obtain ⟨here, rest⟩ := h.head
      obtain ⟨on, path⟩ := ih _ rest
      refine ⟨on, .trans (fun base s => ?_) path⟩
      obtain ⟨lower, upper⟩ := S.at_ here
      dsimp only
      rw [← lower, ← upper]
      exact .one (S.here here) (.nop s size)
    · rename_i to size _ eq; cases eq
      split
      · rename_i q found
        obtain ⟨here, _⟩ := h.head
        obtain ⟨on, _⟩ := Text.find_on found
        obtain ⟨on, path⟩ := ih _ on
        refine ⟨on, .trans (fun base s => ?_) path⟩
        have atPC := S.here here
        simp only [Piece.directive, found, Option.map_some, Option.getD_some] at atPC
        have jump := Path.one (base := base) atPC (.jump s _)
        obtain ⟨lower, upper⟩ := S.at_ here
        rw [lower, upper] at jump
        rwa [show S.pc (n + 1) + (S.pc q.1 - S.pc (n + 1)) = S.pc q.1 by
          rw [Int64.add_comm]; exact Int64.sub_add_cancel _ _] at jump
      · exact ⟨h, .refl⟩
    · exact ⟨h, .refl⟩

theorem branch_sound {c : Cond} {p : Cursor} (h : Cursor.on T p) {flip yes no}
    (ok : branch T c p = some (flip, yes, no)) :
    Cursor.on T yes ∧ Cursor.on T no ∧ Test prog c flip (S.pc p.1) (S.pc yes.1) (S.pc no.1) := by
  letI := prog.toExecutable.labels
  obtain ⟨on, path⟩ := glide_sound S fuel p h
  unfold branch at ok
  split at ok <;> try contradiction
  rename_i n c' to size r eq
  rw [eq] at on path
  obtain ⟨here, rest⟩ := on.head
  split at ok <;> try contradiction
  rename_i coded
  obtain ⟨code, hc⟩ := Option.isSome_iff_exists.mp coded
  obtain ⟨q, found, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨onq, k⟩ := Text.find_on found
  have atPC := S.here here
  simp only [Piece.directive, hc] at atPC
  have go (base : DataMem) (s : State) (bit : Bool) (e : eval c' s.vg = some bit) :
      Path base prog (S.pc p.1) s [.branch bit] (if bit then S.pc q.1 else S.pc (n + 1)) s := by
    have one := Path.one (base := base) atPC (.branch hc (S.label k) e)
    obtain ⟨lower, upper⟩ := S.at_ here
    rw [lower, upper] at one
    exact .seq (path base s) one
  split at ok
  · rename_i same
    cases ok; subst same
    exact ⟨onq, rest, fun base s bit e => by simpa using go base s bit e⟩
  split at ok <;> cases ok
  rename_i neg
  refine ⟨rest, onq, fun base s bit e => ?_⟩
  have := go base s (!bit) (negate_eval neg e)
  cases bit <;> simpa using this

theorem walkBlock_sound : ∀ (is : List Instr) (p : Cursor), Cursor.on T p → ∀ {q},
    walkBlock L.toNeeds T is p = some q → Cursor.on T q ∧ Block L prog (S.pc p.1) is (S.pc q.1) := by
  intro is
  induction is with
  | nil =>
    intro p h q ok
    cases ok
    obtain ⟨on, path⟩ := glide_sound S fuel p h
    exact ⟨on, fun _ r => by cases r; exact path _ _⟩
  | cons i is ih =>
    intro p h q ok
    unfold walkBlock at ok
    split at ok
    · rename_i pad
      obtain ⟨on, runs⟩ := ih p h ok
      refine ⟨on, fun holds r => ?_⟩
      cases r with
      | cons here kept rest =>
        unfold pads at pad
        split at pad <;> cases pad <;> cases here <;> exact runs holds rest
    split at ok <;> try contradiction
    rename_i n i' size r eq
    split at ok <;> try contradiction
    rename_i both
    obtain ⟨rfl, can⟩ := both
    obtain ⟨on, path⟩ := glide_sound S fuel p h
    rw [eq] at on path
    obtain ⟨here, rest⟩ := on.head
    obtain ⟨on, runs⟩ := ih _ rest ok
    refine ⟨on, fun holds r => ?_⟩
    cases r with
    | cons e kept tail =>
      have both := Path.seq (path _ _) (.seq (S.step here can holds e kept) (runs (holds.exec e) tail))
      exact both

omit S in
theorem lookup_mem {lib : Library} {name : String} {F : Text} (h : lib.lookup name = some F) : (name, F) ∈ lib := by
  induction lib with
  | nil => cases h
  | cons f lib ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i same; cases h; rw [eq_of_beq same]; exact .head _
    · exact .tail _ (ih h)

omit S in
/-- A walk that `ends` leaves the source its place from the start of the text to the end. -/
theorem ends_places {code : VG.Prog observed} {F : Text} {j : Nat} (G : Sits L F prog j) {q : Option Cursor}
    (ok : ends F q = true) (placed : ∀ {p}, q = some p → Nonempty (Places L prog code (G.pc 0) (G.pc p.1))) :
    Nonempty (Places L prog code (span prog j).lower (span prog (j + F.length)).lower) := by
  cases q with
  | none => cases ok
  | some p =>
    have placed := placed rfl
    rwa [beq_iff_eq.mp ok, ← G.lower (Nat.le_refl _), G.first] at placed

omit S in
/-- What the checker follows is the routine's place wherever the program holds
its text and its library. -/
theorem walk_sound {lib : Library} (library : ∀ f ∈ lib, Function L prog f) :
    ∀ (code : VG.Prog observed) {T k} (S : Sits L T prog k) (p : Cursor), Cursor.on T p → ∀ {q},
    walk L.toNeeds lib code T p = some q → Cursor.on T q ∧
      Nonempty (Places L prog code (S.pc p.1) (S.pc q.1)) := by
  intro code
  induction code with
  | block is =>
    intro T k S p h q ok
    obtain ⟨on, runs⟩ := walkBlock_sound S is p h ok
    exact ⟨on, ⟨.block runs⟩⟩
  | seq x y ihx ihy =>
    intro T k S p h q ok
    obtain ⟨m, okx, oky⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨on, ⟨dx⟩⟩ := ihx S p h okx
    obtain ⟨on, ⟨dy⟩⟩ := ihy S m on oky
    exact ⟨on, ⟨.seq dx dy⟩⟩
  | ite c x y ihx ihy =>
    intro T k S p h q ok
    obtain ⟨⟨flip, yes, no⟩, okc, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a, oka, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, okb, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> cases ok
    rename_i meet
    obtain ⟨onyes, onno, test⟩ := branch_sound S h okc
    obtain ⟨on, ⟨dx⟩⟩ := ihx S yes onyes oka
    obtain ⟨_, ⟨dy⟩⟩ := ihy S no onno okb
    exact ⟨on, ⟨.ite flip test dx (meet ▸ dy)⟩⟩
  | loop x c ih =>
    intro T k S p h q ok
    obtain ⟨m, okx, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨flip, yes, no⟩, okc, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i back
    cases ok
    obtain ⟨on, enter⟩ := glide_sound S fuel p h
    obtain ⟨onm, ⟨d⟩⟩ := ih S _ on okx
    obtain ⟨onyes, onno, test⟩ := branch_sound S onm okc
    obtain ⟨_, again⟩ := glide_sound S fuel yes onyes
    obtain ⟨on, leave⟩ := glide_sound S fuel no onno
    rw [back] at again
    refine ⟨on, ⟨.loop enter flip d fun base s bit e => ?_⟩⟩
    have t := test base s bit e
    cases bit
    · simpa using Path.seq t (leave base s)
    · simpa using Path.seq t (again base s)
  | call name x ih =>
    intro T k S p h q ok
    unfold walk at ok
    split at ok <;> try contradiction
    rename_i n name' size r eq
    split at ok <;> try contradiction
    rename_i both
    obtain ⟨rfl, stack⟩ := both
    obtain ⟨F, found, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i ends
    cases ok
    obtain ⟨on, enter⟩ := glide_sound S fuel p h
    rw [eq] at on enter
    obtain ⟨here, rest⟩ := on.head
    obtain ⟨on, exit⟩ := glide_sound S fuel _ rest
    obtain ⟨j, G, addr⟩ := library _ (lookup_mem found)
    obtain ⟨d⟩ := ends_places G.toSits ends fun runs => (ih G.toSits (0, F) rfl runs).2
    obtain ⟨lower, upper⟩ := S.at_ here
    refine ⟨on, ⟨.call (lower ▸ enter) (S.here here) G.ret stack upper.symm ?_ exit⟩⟩
    rwa [← addr, Int64.ofBitVec_toBitVec, Int64.add_comm, Int64.sub_add_cancel]
  | _ => intro _ _ _ _ _ _ ok; cases ok

end Sound

/-- Whether the text runs `code` and ends with it. -/
def Text.runs (T : Text) (N : Needs) (lib : Library) (code : VG.Prog observed) : Bool :=
  ends T (walk N lib code T (0, T))

namespace Site
variable {lib : Library} (S : Site N lib T)

instance : Kraken.WellFormedLayout S.program := S.layout

abbrev linkage : Linkage := { N with addr := S.addr }

/-- Where the text starts. -/
abbrev start : Int64 := (span S.program S.index).lower

/-- Where the text ends, and the routine's return goes. -/
abbrev stop : Int64 := (span S.program (S.index + T.length)).lower

/-- The routine's own return is there, as each of its functions' is. -/
abbrev Returns : Prop := Whole S.linkage T S.program S.index

end Site

theorem Text.places {lib : Library} {code} (runs : T.runs N lib code = true) (S : Site N lib T) :
    Nonempty (Places S.linkage S.program code S.start S.stop) :=
  ends_places S.sits runs fun ok => (walk_sound (L := S.linkage) S.library code S.sits (0, T) rfl ok).2

/-- Kraken runs a checked text at every site from every state in which the
source runs whatever the unknowns, and ends as one of its runs does. -/
theorem Text.correct {lib : Library} {code : VG.Prog isa} (runs : T.runs N lib code = true) (S : Site N lib T)
    {s : State} {k : MachineData} {Post : State → State → Prop} (h : Matches s.vg k)
    (link : S.linkage.Holds k.dmem s) (clear : code.calls ≠ [] → Clear s)
    (proven : ∀ U, ∃ l t, VG.Exec isa code (fed s U) l t ∧ Post (fed s U) t) :
    ∃ U, Eventually (step1 S.program.toExecutable)
      (fun out => ∃ t, Post (fed s U) t ∧ Result k t S.stop out) ⟨k, S.start⟩ := by
  obtain ⟨d⟩ := T.places runs S
  obtain ⟨U, _, _, t, run, post⟩ := d.follows clear proven
  exact ⟨U, eventually_weaken _ _ _ _ (fun _ r => ⟨t, post, r⟩)
    ((d.path (link.fed U) run).functional (fun _ => id) (h.fed U))⟩

/-- info: 'Rind.X86_64.Ground.Text.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Text.correct

end Rind.X86_64.Ground
