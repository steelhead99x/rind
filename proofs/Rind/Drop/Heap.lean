module
public import RindIsa.Drop
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# The heap blocks release drop glue wipes and frees

A `Shape` lists the blocks a type's value may own. `Owns` says what a drop
needs of them on entry, and `Heap` is all that is assumed of the allocator:
which blocks its state says are live. `__rust_dealloc`'s contract, one per ISA,
takes a live block from that state and is asked for nothing unless the block's
bytes are zero or public, so a proof that uses it shows that they are.

A path of the symbolic machines carries a `Trace`: what it found of the value
on entry, and its effects. `Trace.Holds` is what that says of memory. `wipe`,
`read` and `free` extend a trace where the shape allows it, and `Shape.done`
says that no block is left. Nothing here knows an ISA.
-/

namespace Rind.Drop
open VG

/-- The `n` bytes below `a`, where a stack grows. -/
def Below (a : Addr) (n : Nat) (x : Addr) : Prop := (x - (a - BitVec.ofNat 64 n)).toNat < n

theorem at_offset {p : Addr} {i : Nat} (h : i < 2 ^ 64) : (p + BitVec.ofNat 64 i - p).toNat = i := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A byte within `n` of `off` past `p` is within `off + n` of `p`. -/
theorem in_value {size off n : Nat} (fits : off + n ≤ size) {x p : Addr}
    (h : (x - (p + BitVec.ofNat 64 off)).toNat < n) : (x - p).toNat < size := by
  rw [← BitVec.sub_sub] at h
  generalize x - p = q at h ⊢
  have := q.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  omega

/-- A store of zero is a wipe. -/
theorem write_zero (m : Mem) (p : Addr) (n : Nat) : m.write p n 0 = Rind.Zero.wipe m p n := by
  funext x
  simp only [Mem.write, Rind.Zero.wipe, BitVec.ofNat_eq_ofNat, BitVec.extractLsb'_zero]

/-! ## What a path finds -/

/-- What a path found of the value's byte at `off` on entry: whether its bits
in `mask` are `k`. -/
structure Fact where
  off : Nat
  k : BitVec 8
  is : Bool
  mask : BitVec 8 := 0xff
  deriving DecidableEq

def Fact.on (f : Fact) (b : BitVec 8) : Bool := (b &&& f.mask == f.k) == f.is

theorem Fact.on_byte (off : Nat) (k : BitVec 8) (is : Bool) (b : BitVec 8) :
    Fact.on { off, k, is } b = ((b == k) == is) := by
  rw [Fact.on, show b &&& (0xff : BitVec 8) = b from BitVec.and_allOnes]

def Fact.not (f : Fact) : Fact := { f with is := !f.is }

theorem Fact.not_on (f : Fact) (b : BitVec 8) : f.not.on b = !f.on b := by
  simp only [Fact.not, Fact.on]
  cases b &&& f.mask == f.k <;> cases f.is <;> rfl

/-- What a path found on entry, and its effects: `nulls` says whether the
quadword that a base's last offset reads was zero, a pointer or a length. -/
structure Trace where
  facts : List Fact := []
  nulls : List (Base × Bool) := []
  effects : List Effect := []
  deriving DecidableEq

/-! ## Blocks -/

/-- Where the block at a base starts, by the pointers in `m`: `p` is the value. -/
def start (m : Mem) (p : Addr) : Base → Addr
  | [] => p
  | off :: b => start m (m.read (p + BitVec.ofNat 64 off) 8) b

theorem start_append (m : Mem) (off : Nat) : ∀ (b : Base) (p : Addr),
    start m p (b ++ [off]) = m.read (start m p b + BitVec.ofNat 64 off) 8
  | [], _ => rfl
  | _ :: b, _ => start_append m off b _

def Len.of (m : Mem) (p : Addr) : Len → Nat
  | .const n => n
  | .field b off width shift => (m.read (start m p b + BitVec.ofNat 64 off) width).toNat <<< shift

/-- The length in the quadword that a base's last offset reads, shifted left by `s`. -/
def Base.len (b : Base) (s : Nat) : Option Len := b.getLast?.map fun off => .field b.dropLast off 8 s

theorem Base.len_of {m : Mem} {p : Addr} {b : Base} {s : Nat} {l : Len} (is : Base.len b s = some l)
    (small : l.of m p < 2 ^ 64) : (start m p b <<< s).toNat = l.of m p := by
  obtain ⟨off, last, rfl⟩ := Option.map_eq_some_iff.mp is
  have whole : b.dropLast ++ [off] = b := by
    obtain ⟨ne, rfl⟩ := List.getLast?_eq_some_iff.mp last
    simp
  have quad := start_append m off b.dropLast p
  rw [whole] at quad
  simp only [Len.of] at small ⊢
  rw [quad, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt small]

/-- A block that a value may own. The value has it where its bytes hold the
`tags`, as an enum's variant would, its pointer is not null, or cannot be, and
its size is not zero, as Rust allocates nothing then. A `public` block holds
no secret, so its drop may leave it as it is. -/
structure Block where
  base : Base
  size : Len
  align : Nat
  null : Bool := true
  tags : List Fact := []
  «public» : Bool := false
  deriving DecidableEq

/-- A type's size and the blocks its value may own. -/
structure Shape where
  size : Nat
  blocks : List Block := []

def Block.Set (m : Mem) (p : Addr) (b : Block) : Prop :=
  (∀ f ∈ b.tags, f.on (m (p + BitVec.ofNat 64 f.off)) = true) ∧ (b.null = true → start m p b.base ≠ 0)

/-- The value at `p` owns `b`, and each block on the way to it. -/
structure Shape.Has (sh : Shape) (m : Mem) (p : Addr) (b : Block) : Prop where
  mem : b ∈ sh.blocks
  set : ∀ c ∈ sh.blocks, c.base <+: b.base → c.Set m p
  size : 0 < b.size.of m p

/-! ## The allocator -/

/-- A block the allocator gave out, with the layout it was given. -/
structure Cell where
  start : Addr
  size : Nat
  align : Nat
  «public» : Bool

def Cell.Has (c : Cell) (x : Addr) : Prop := (x - c.start).toNat < c.size

def Block.cell (m : Mem) (p : Addr) (b : Block) : Cell := ⟨Drop.start m p b.base, b.size.of m p, b.align, b.public⟩

/-- An allocator: the memory it hands out and keeps its state in, and which
blocks that state says are live. Its state is no byte of a live block. -/
structure Heap where
  own : Addr → Prop
  live : Mem → (Cell → Prop) → Prop
  keep : ∀ {m m' : Mem} {L : Cell → Prop}, live m L →
    (∀ x, own x → (∀ c, L c → ¬ c.Has x) → m' x = m x) → live m' L

/-- `x` is not the allocator's to change while the blocks `L` are live. -/
def Heap.Spares (h : Heap) (L : Cell → Prop) (x : Addr) : Prop := h.own x → ∃ c, L c ∧ c.Has x

theorem Heap.Spares.mono {h : Heap} {L L' : Cell → Prop} (sub : ∀ c, L c → L' c) {x : Addr} (s : h.Spares L x) :
    h.Spares L' x := fun o => have ⟨c, hc, hx⟩ := s o; ⟨c, sub c hc, hx⟩

/-- No allocator, for code that frees nothing. -/
def Heap.none : Heap := ⟨fun _ => False, fun _ L => ∀ c, ¬ L c, fun h _ => h⟩

/-- What a drop needs of the value at `p` in the memory `m`. `rest` are the
live blocks that are not the value's, such as one it is in, and `scratch` is
what the drop may write besides. -/
structure Shape.Owns (sh : Shape) (h : Heap) (rest : Cell → Prop) (scratch : Addr → Prop) (m : Mem) (p : Addr) : Prop where
  size : sh.size < 2 ^ 64
  /-- The blocks the value has are live, and its alone. -/
  live : h.live m fun c => rest c ∨ ∃ b, sh.Has m p b ∧ c = b.cell m p
  alone : ∀ b, sh.Has m p b → ¬ rest (b.cell m p)
  small : ∀ b, sh.Has m p b → b.size.of m p < 2 ^ 64
  /-- They are apart from each other, the value and the drop's scratch. -/
  apart : ∀ b c, sh.Has m p b → sh.Has m p c → b ≠ c → ∀ x, (b.cell m p).Has x → ¬ (c.cell m p).Has x
  clear : ∀ b, sh.Has m p b → ∀ x, (b.cell m p).Has x → ¬ (x - p).toNat < sh.size ∧ ¬ scratch x
  value : ∀ x, (x - p).toNat < sh.size → ¬ scratch x
  /-- The value and the scratch are not the allocator's. -/
  spared : ∀ x, (x - p).toNat < sh.size ∨ scratch x → h.Spares rest x

/-! ## What a path may do -/

def Trace.freed (t : Trace) (b : Base) : Bool :=
  t.effects.any fun
    | .free c _ | .release c _ => c = b
    | _ => false

/-- The path found the block's tags, and its pointer to be set. -/
def Block.sure (t : Trace) (b : Block) : Bool :=
  b.tags.all (· ∈ t.facts) && (!b.null || (b.base, false) ∈ t.nulls)

/-- The block at a base, if the path found that the value has it, or that it
is empty, and has not freed it. -/
def Shape.block (sh : Shape) (t : Trace) (b : Base) : Option Block :=
  (sh.blocks.find? (·.base = b)).filter fun _ =>
    (sh.blocks.all fun d => !d.base.isPrefixOf b || d.sure t) && !t.freed b

/-- `len` bytes at `off` in `b` are the value's or a block's: within a constant
size, or all of it. -/
def Shape.reaches (sh : Shape) (t : Trace) (b : Base) (off : Nat) (len : Len) : Bool :=
  if b = [] then
    match len with
    | .const n => off + n ≤ sh.size
    | .field .. => false
  else (sh.block t b).any fun c => (off = 0 ∧ len = c.size : Bool) ||
    match c.size, len with
    | .const n, .const k => off + k ≤ n
    | _, _ => false

/-- What a path branches on: a test whose outcome it knows, one of a byte of the
value on entry, or whether the quadword a base's last offset reads was zero. -/
inductive Cond where
  | known (z : Bool)
  | fact (f : Fact)
  | zero (b : Base)
  deriving DecidableEq

/-- The trace after each outcome of a test. -/
def Trace.fork (t : Trace) : Cond → List (Bool × Trace)
  | .known z => [(z, t)]
  | .fact f => [(true, { t with facts := f :: t.facts }), (false, { t with facts := f.not :: t.facts })]
  | .zero b => [(true, { t with nulls := (b, true) :: t.nulls }), (false, { t with nulls := (b, false) :: t.nulls })]

def Shape.wipe (sh : Shape) (t : Trace) (b : Base) (off : Nat) (len : Len) : Option Trace :=
  if sh.reaches t b off len then some { t with effects := t.effects ++ [.wipe b off len] } else none

theorem Shape.wipe_reaches {sh : Shape} {t t' : Trace} {b : Base} {off : Nat} {l : Len} (w : sh.wipe t b off l = some t') :
    sh.reaches t b off l = true := by
  unfold Shape.wipe at w
  split at w
  · assumption
  · cases w

/-- Whether the `n` bytes at `off` in `b` are all wiped or all as they were on
entry, after effects given latest first. -/
def look (b : Base) (off n : Nat) : List Effect → Option Bool
  | [] => some false
  | .wipe c o (.const k) :: es =>
    if c = b then
      if o ≤ off ∧ off + n ≤ o + k then some true
      else if off + n ≤ o ∨ o + k ≤ off then look b off n es
      else none
    else look b off n es
  | .wipe c _ (.field ..) :: es => if c = b then none else look b off n es
  | .free .. :: es | .release .. :: es => look b off n es
  | .clobber .. :: _ | .box _ :: _ => none

def Shape.read (sh : Shape) (t : Trace) (b : Base) (off n : Nat) : Option Bool :=
  if sh.reaches t b off (.const n) then look b off n t.effects.reverse else none

theorem Shape.read_reaches {sh : Shape} {t : Trace} {b : Base} {off n : Nat} {z : Bool} (r : sh.read t b off n = some z) :
    sh.reaches t b off (.const n) = true := by
  unfold Shape.read at r
  split at r
  · assumption
  · cases r

/-- The path found the block's size not to be zero. -/
def Block.sized (t : Trace) (b : Block) : Bool :=
  match b.size with
  | .const n => 0 < n
  | .field c off width _ => width = 8 ∧ (c ++ [off], false) ∈ t.nulls

/-- `__rust_dealloc` of the whole block at `b`, wiped unless it is public. -/
def Shape.free (sh : Shape) (t : Trace) (b : Base) (len : Len) (align : Nat) : Option Trace := do
  let c ← sh.block t b
  if len = c.size ∧ align = c.align ∧ c.sized t ∧ (c.public ∨ wipedBefore b len t.effects.reverse) then
    return { t with effects := t.effects ++ [if c.public then .release b len else .free b len] }
  else none

/-- The path freed the block, or found that the value does not have it. -/
def Shape.gone (sh : Shape) (t : Trace) (b : Block) : Bool :=
  t.freed b.base ||
  (sh.blocks.any fun d => d.base.isPrefixOf b.base &&
    (d.tags.any (·.not ∈ t.facts) || d.null && (d.base, true) ∈ t.nulls)) ||
  match b.size with
  | .field c off width _ => width = 8 ∧ (c ++ [off], true) ∈ t.nulls
  | .const _ => false

def Shape.done (sh : Shape) (t : Trace) : Bool := sh.blocks.all (sh.gone t)

/-! ## What it did -/

/-- Memory after effects given latest first. -/
def after (m : Mem) (p : Addr) : List Effect → Mem
  | [] => m
  | .wipe b off l :: es => Rind.Zero.wipe (after m p es) (start m p b + BitVec.ofNat 64 off) (l.of m p)
  | _ :: es => after m p es

/-- `x` is the value's, or in the block at `b`. -/
def Shape.In (sh : Shape) (m : Mem) (p : Addr) (b : Base) (x : Addr) : Prop :=
  if b = [] then (x - p).toNat < sh.size else ∃ c, sh.Has m p c ∧ c.base = b ∧ (c.cell m p).Has x

/-- A wipe is within the value or a block of it. -/
def Shape.Fits (sh : Shape) (m : Mem) (p : Addr) : Effect → Prop
  | .wipe b off l => (∀ x, (x - (start m p b + BitVec.ofNat 64 off)).toNat < l.of m p → sh.In m p b x) ∧
      (∀ k, l = .const k → off + k < 2 ^ 64) ∧ (b = [] → ∃ k, l = .const k)
  | .free .. | .release .. => True
  | .clobber .. | .box _ => False

/-- The blocks still live. -/
def Shape.live (sh : Shape) (rest : Cell → Prop) (m : Mem) (p : Addr) (t : Trace) (c : Cell) : Prop :=
  rest c ∨ ∃ b, sh.Has m p b ∧ t.freed b.base = false ∧ c = b.cell m p

/-- A wipe frees nothing. -/
theorem Shape.live_wipe {sh : Shape} {rest : Cell → Prop} {m : Mem} {p : Addr} {t t' : Trace} {b : Base} {off : Nat} {l : Len}
    (w : sh.wipe t b off l = some t') : sh.live rest m p t' = sh.live rest m p t := by
  unfold Shape.wipe at w
  split at w <;> cases w
  funext c
  simp only [Shape.live, Trace.freed, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

/-- What a trace says of the memory `m` on entry and `m'` now. -/
structure Trace.Holds (sh : Shape) (h : Heap) (rest : Cell → Prop) (scratch : Addr → Prop) (m : Mem) (p : Addr)
    (t : Trace) (m' : Mem) : Prop where
  facts : ∀ f ∈ t.facts, f.on (m (p + BitVec.ofNat 64 f.off)) = true
  nulls : ∀ b z, (b, z) ∈ t.nulls → (start m p b == 0) = z
  fits : ∀ e ∈ t.effects, sh.Fits m p e
  live : h.live m' (sh.live rest m p t)
  mem : ∀ x, ¬ scratch x → h.Spares (sh.live rest m p t) x → m' x = after m p t.effects.reverse x

variable {sh : Shape} {h : Heap} {rest : Cell → Prop} {scratch : Addr → Prop} {m m' m'' : Mem} {p : Addr} {t t' : Trace}

theorem after_wipe (b : Base) (off : Nat) (l : Len) (es : List Effect) (x : Addr) :
    after m p (.wipe b off l :: es) x = 0 ∨ after m p (.wipe b off l :: es) x = after m p es x := by
  simp only [after, Rind.Zero.wipe]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- A byte of one block is in no other. -/
theorem Shape.Owns.disjoint (own : sh.Owns h rest scratch m p) {b c : Base} (ne : b ≠ c) {x : Addr}
    (hb : sh.In m p b x) : ¬ sh.In m p c x := by
  intro hc
  simp only [Shape.In] at hb hc
  split at hb <;> split at hc
  · next h h' => exact ne (h.trans h'.symm)
  · obtain ⟨d, has, _, hx⟩ := hc
    exact (own.clear d has x hx).1 hb
  · obtain ⟨d, has, _, hx⟩ := hb
    exact (own.clear d has x hx).1 hc
  · obtain ⟨d, hd, rfl, dx⟩ := hb
    obtain ⟨e, he, rfl, ex⟩ := hc
    exact own.apart d e hd he (fun h => ne (congrArg _ h)) x dx ex

theorem Shape.Owns.in_clear (own : sh.Owns h rest scratch m p) {b : Base} {x : Addr} (hb : sh.In m p b x) :
    ¬ scratch x := by
  simp only [Shape.In] at hb
  split at hb
  · exact own.value x hb
  · obtain ⟨d, hd, _, dx⟩ := hb
    exact (own.clear d hd x dx).2

theorem Trace.Holds.block (ok : t.Holds sh h rest scratch m p m') {b : Base} {c : Block} (is : sh.block t b = some c) :
    c.base = b ∧ t.freed b = false ∧ (0 < c.size.of m p → sh.Has m p c) := by
  simp only [Shape.block, Option.filter_eq_some_iff, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at is
  obtain ⟨found, sure, live⟩ := is
  have base : c.base = b := by simpa using List.find?_some found
  refine ⟨base, live, fun pos => ⟨List.mem_of_find?_eq_some found, fun d hd pre => ?_, pos⟩⟩
  have s := sure d hd
  rw [base] at pre
  rw [List.isPrefixOf_iff_prefix.mpr pre, Bool.not_true, Bool.false_or] at s
  simp only [Block.sure, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at s
  refine ⟨fun f hf => ok.facts f (s.1 f hf), fun null z => ?_⟩
  have := ok.nulls _ _ (s.2.resolve_left (by simp [null]))
  simp [z] at this

/-- What `reaches` allows is within the value or a block. -/
theorem Trace.Holds.reaches (own : sh.Owns h rest scratch m p) (ok : t.Holds sh h rest scratch m p m') {b : Base} {off : Nat}
    {l : Len} (r : sh.reaches t b off l = true) : sh.Fits m p (.wipe b off l) := by
  unfold Shape.reaches at r
  split at r
  · next nil =>
    subst nil
    split at r <;> try contradiction
    next n =>
    have le := of_decide_eq_true r
    refine ⟨fun x hx => ?_, fun k e => ?_, fun _ => ⟨n, rfl⟩⟩
    · simp only [Shape.In, ↓reduceIte]
      exact in_value le hx
    · cases e
      exact Nat.lt_of_le_of_lt le own.size
  · next ne =>
    obtain ⟨c, is, r⟩ := Option.any_eq_true _ _ |>.mp r
    obtain ⟨base, _, has⟩ := ok.block is
    have within (n : Nat) (hn : off + n ≤ c.size.of m p) (x : Addr)
        (hx : (x - (start m p b + BitVec.ofNat 64 off)).toNat < n) : sh.In m p b x := by
      simp only [Shape.In, ne, ↓reduceIte]
      refine ⟨c, has (by omega), base, ?_⟩
      rw [Cell.Has, Block.cell, base]
      exact in_value hn hx
    have bound (n : Nat) (hn : off + n ≤ c.size.of m p) : off + n < 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos (c.size.of m p) with z | pos
      · omega
      · exact Nat.lt_of_le_of_lt hn (own.small c (has pos))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at r
    rcases r with ⟨rfl, rfl⟩ | r
    · exact ⟨within _ (Nat.le_of_eq (Nat.zero_add _)), fun k e => bound k (by rw [e]; simp [Len.of]), fun e => absurd e ne⟩
    · split at r <;> try contradiction
      next n k size _ =>
      have le : off + k ≤ c.size.of m p := by rw [size]; exact of_decide_eq_true r
      exact ⟨within k le, fun _ e => by cases e; exact bound k le, fun e => absurd e ne⟩

theorem look_sound (own : sh.Owns h rest scratch m p) {b : Base} {off n i : Nat} (hi : i < n) (small : off + n < 2 ^ 64)
    (inside : sh.In m p b (start m p b + BitVec.ofNat 64 (off + i))) {z : Bool} : ∀ {es : List Effect},
    (∀ e ∈ es, sh.Fits m p e) → look b off n es = some z →
    after m p es (start m p b + BitVec.ofNat 64 (off + i)) = if z then 0 else m (start m p b + BitVec.ofNat 64 (off + i))
  | [], _, e => by cases e; rfl
  | .wipe c o l :: es, fits, e => by
    have ih := look_sound own hi small inside (z := z) (es := es) fun e he => fits e (.tail _ he)
    have fit := fits _ (.head _)
    have other (ne : ¬ c = b) (e : look b off n es = some z) :
        after m p (.wipe c o l :: es) (start m p b + BitVec.ofNat 64 (off + i)) =
          if z then 0 else m (start m p b + BitVec.ofNat 64 (off + i)) := by
      refine (ite_eq_right fun hit => ?_).trans (ih e)
      exact own.disjoint ne (fit.1 _ hit) inside
    cases l with
    | field =>
      simp only [look] at e
      split at e
      · cases e
      · next ne => exact other ne e
    | const k =>
      simp only [look] at e
      split at e
      · next same =>
        subst same
        have hit := hit_iff (start m p c + BitVec.ofNat 64 (off + i)) (start m p c) o k (fit.2.1 k rfl)
        rw [at_offset (by omega)] at hit
        simp only [hits, decide_eq_true_eq] at hit
        split at e
        · next all =>
          cases e
          exact ite_eq_left (hit.mpr (by omega))
        split at e
        · next miss =>
          exact (ite_eq_right fun h => by have := hit.mp h; omega).trans (ih e)
        · cases e
      · next ne => exact other ne e
  | .free .. :: es, fits, e | .release .. :: es, fits, e =>
    look_sound own hi small inside (z := z) (es := es) (fun e he => fits e (.tail _ he)) e
  | .clobber .. :: _, _, e | .box _ :: _, _, e => by cases e

/-- Such a length is what a register holds, never cut short. -/
theorem Trace.Holds.small (own : sh.Owns h rest scratch m p) (ok : t.Holds sh h rest scratch m p m') {b : Base} {off : Nat}
    {l : Len} (r : sh.reaches t b off l = true) : l.of m p < 2 ^ 64 := by
  cases l with
  | const k => exact Nat.lt_of_le_of_lt (Nat.le_add_left k off) ((ok.reaches own r).2.1 k rfl)
  | field c o w s =>
    unfold Shape.reaches at r
    split at r
    · contradiction
    · obtain ⟨d, is, r⟩ := Option.any_eq_true _ _ |>.mp r
      obtain ⟨_, _, has⟩ := ok.block is
      have r : Len.field c o w s = d.size := by
        rcases Bool.or_eq_true _ _ |>.mp r with r | r
        · exact (of_decide_eq_true r).2
        · split at r <;> contradiction
      rcases Nat.eq_zero_or_pos (d.size.of m p) with z | pos
      · rw [r, z]; decide
      · exact r ▸ own.small d (has pos)

/-- What `reaches` allows is a part of the value, or of a block it has. -/
theorem Trace.Holds.within (ok : t.Holds sh h rest scratch m p m') {b : Base} {off : Nat} {l : Len}
    (r : sh.reaches t b off l = true) : l.of m p = 0 ∨ (b = [] ∧ off + l.of m p ≤ sh.size) ∨
      ∃ c, sh.Has m p c ∧ c.base = b ∧ off + l.of m p ≤ c.size.of m p := by
  unfold Shape.reaches at r
  split at r
  · next nil =>
    split at r <;> try contradiction
    exact .inr (.inl ⟨nil, of_decide_eq_true r⟩)
  · obtain ⟨c, is, r⟩ := Option.any_eq_true _ _ |>.mp r
    obtain ⟨base, _, has⟩ := ok.block is
    rcases Nat.eq_zero_or_pos (l.of m p) with zero | pos
    · exact .inl zero
    have le : off + l.of m p ≤ c.size.of m p := by
      rcases Bool.or_eq_true _ _ |>.mp r with r | r
      · obtain ⟨rfl, rfl⟩ := of_decide_eq_true r
        exact Nat.le_of_eq (Nat.zero_add _)
      · split at r <;> try contradiction
        next size _ _ => rw [size]; exact of_decide_eq_true r
    exact .inr (.inr ⟨c, has (by omega), base, le⟩)

/-- What a test finds, given its outcome. -/
def Cond.Is (m : Mem) (p : Addr) : Cond → Bool → Prop
  | .known w, z => w = z
  | .fact f, z => f.on (m (p + BitVec.ofNat 64 f.off)) = z
  | .zero b, z => (start m p b == 0) = z

/-- The bytes a read finds, wiped or as they were on entry. -/
theorem Trace.Holds.read (own : sh.Owns h rest scratch m p) (ok : t.Holds sh h rest scratch m p m') {b : Base} {off n : Nat}
    {z : Bool} (r : sh.read t b off n = some z) {i : Nat} (hi : i < n) :
    sh.In m p b (start m p b + BitVec.ofNat 64 off + BitVec.ofNat 64 i) ∧
    m' (start m p b + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      if z then 0 else m (start m p b + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  unfold Shape.read at r
  split at r <;> try contradiction
  next reach =>
  have fit := ok.reaches own reach
  have small := fit.2.1 n rfl
  have inside := fit.1 (start m p b + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
    (by rw [at_offset (by omega)]; exact hi)
  refine ⟨inside, ?_⟩
  have spared : h.Spares (sh.live rest m p t) (start m p b + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    have in' := inside
    simp only [Shape.In] at in'
    split at in'
    · exact (own.spared _ (.inl in')).mono fun _ => .inl
    · next ne =>
      intro _
      unfold Shape.reaches at reach
      rw [ite_eq_right ne] at reach
      obtain ⟨c, is, _⟩ := Option.any_eq_true _ _ |>.mp reach
      obtain ⟨d, has, base, dx⟩ := in'
      exact ⟨_, .inr ⟨d, has, base ▸ (ok.block is).2.1, rfl⟩, dx⟩
  rw [ok.mem _ (own.in_clear inside) spared]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at inside ⊢
  exact look_sound own hi small inside (fun e he => ok.fits e (List.mem_reverse.mp he)) r

/-- A quadword: zero, or the pointer or length it was on entry. -/
theorem Trace.Holds.quad (own : sh.Owns h rest scratch m p) (ok : t.Holds sh h rest scratch m p m') {b : Base} {off : Nat}
    {z : Bool} (r : sh.read t b off 8 = some z) :
    m'.read (start m p b + BitVec.ofNat 64 off) 8 = if z then 0 else start m p (b ++ [off]) := by
  rw [start_append]
  cases z with
  | false => exact Mem.read_congr fun i hi => (ok.read own r hi).2
  | true => exact Mem.read_eq_of_bytes fun i hi => by rw [(ok.read own r hi).2]; simp

/-- The scratch is no block's. -/
theorem Trace.Holds.write (own : sh.Owns h rest scratch m p) (ok : t.Holds sh h rest scratch m p m')
    (same : ∀ x, ¬ scratch x → m'' x = m' x) : t.Holds sh h rest scratch m p m'' :=
  { ok with
    live := h.keep ok.live fun x hx free => same x fun s =>
      have ⟨c, hc, cx⟩ := own.spared x (.inr s) hx
      free c (.inl hc) cx
    mem := fun x hx spared => (same x hx).trans (ok.mem x hx spared) }

theorem Trace.Holds.fact (ok : t.Holds sh h rest scratch m p m') {f : Fact}
    (is : f.on (m (p + BitVec.ofNat 64 f.off)) = true) : { t with facts := f :: t.facts }.Holds sh h rest scratch m p m' :=
  { ok with facts := fun g hg => (List.mem_cons.mp hg).elim (fun e => e ▸ is) (ok.facts g) }

theorem Trace.Holds.null (ok : t.Holds sh h rest scratch m p m') {b : Base} {z : Bool}
    (is : (start m p b == 0) = z) : { t with nulls := (b, z) :: t.nulls }.Holds sh h rest scratch m p m' :=
  { ok with nulls := fun c w hc => (List.mem_cons.mp hc).elim (fun e => by cases e; exact is) (ok.nulls c w) }

theorem Trace.Holds.fork (ok : t.Holds sh h rest scratch m p m') {c : Cond} {z : Bool} (is : c.Is m p z) :
    ∃ t', (z, t') ∈ t.fork c ∧ t'.Holds sh h rest scratch m p m' := by
  cases c with
  | known w => exact ⟨t, is ▸ .head _, ok⟩
  | fact f =>
    cases z with
    | true => exact ⟨_, .head _, ok.fact is⟩
    | false => exact ⟨_, .tail _ (.head _), ok.fact (f := f.not) (by rw [Fact.not_on]; exact congrArg not is)⟩
  | zero b =>
    cases z with
    | true => exact ⟨_, .head _, ok.null is⟩
    | false => exact ⟨_, .tail _ (.head _), ok.null is⟩

/-- A wipe or a store of zero. -/
theorem Trace.Holds.wipe (own : sh.Owns h rest scratch m p) (ok : t.Holds sh h rest scratch m p m') {b : Base} {off : Nat}
    {l : Len} (w : sh.wipe t b off l = some t') :
    (∀ x, (x - (start m p b + BitVec.ofNat 64 off)).toNat < l.of m p → sh.In m p b x) ∧
    t'.Holds sh h rest scratch m p (Rind.Zero.wipe m' (start m p b + BitVec.ofNat 64 off) (l.of m p)) := by
  have live := Shape.live_wipe (rest := rest) (m := m) (p := p) w
  unfold Shape.wipe at w
  split at w <;> cases w
  next reach =>
  have fit := ok.reaches own reach
  refine ⟨fit.1, { ok with fits := ?_, live := ?_, mem := ?_ }⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact ok.fits e he
    · cases List.mem_singleton.mp he
      exact fit
  · rw [live]
    refine h.keep ok.live fun x hx free => ite_eq_right fun c => ?_
    have in' := fit.1 x c
    simp only [Shape.In] at in'
    split at in'
    · obtain ⟨d, hd, dx⟩ := own.spared x (.inl in') hx
      exact free d (.inl hd) dx
    · next ne =>
      unfold Shape.reaches at reach
      rw [ite_eq_right ne] at reach
      obtain ⟨d, is, _⟩ := Option.any_eq_true _ _ |>.mp reach
      obtain ⟨e, has, base, ex⟩ := in'
      exact free _ (.inr ⟨e, has, base ▸ (ok.block is).2.1, rfl⟩) ex
  · intro x hx spared
    rw [live] at spared
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, after,
      Rind.Zero.wipe]
    split
    · rfl
    · exact ok.mem x hx spared

theorem mem_cut {o e i : Nat} (out : ¬ (o ≤ i ∧ i < e)) : ∀ {gaps : List (Nat × Nat)} {lo hi : Nat}, (lo, hi) ∈ gaps →
    lo ≤ i → i < hi → ∃ lo' hi', (lo', hi') ∈ cut o e gaps ∧ lo' ≤ i ∧ i < hi'
  | (lo, hi) :: gaps, _, _, .head _, le, lt => by
    simp only [cut, List.mem_append]
    rcases Nat.lt_or_ge i o with h | h
    · refine ⟨lo, min hi o, .inl (.inl ?_), le, by omega⟩
      rw [ite_eq_left (show lo < o by omega)]
      exact .head _
    · refine ⟨max lo e, hi, .inl (.inr ?_), by omega, lt⟩
      rw [ite_eq_left (show e < hi by omega)]
      exact .head _
  | (_, _) :: gaps, _, _, .tail _ mem, le, lt => by
    obtain ⟨lo', hi', mem', at'⟩ := mem_cut out mem le lt
    exact ⟨lo', hi', List.mem_append_right _ mem', at'⟩

theorem wipedFrom_sound (sh : Shape) {b : Base} {i : Nat} (small : i < 2 ^ 64) : ∀ {es : List Effect} {gaps : List (Nat × Nat)},
    (∀ e ∈ es, sh.Fits m p e) → wipedFrom b gaps es = true → ∀ {lo hi : Nat}, (lo, hi) ∈ gaps → lo ≤ i → i < hi →
    after m p es (start m p b + BitVec.ofNat 64 i) = 0
  | [], gaps, _, w, lo, hi, mem, _, _ => by
    simp only [wipedFrom, List.isEmpty_iff] at w
    rw [w] at mem
    cases mem
  | e :: es, gaps, fits, w, lo, hi, mem, le, lt => by
    have ih {gaps : List (Nat × Nat)} := wipedFrom_sound sh (b := b) (gaps := gaps) small (es := es) fun e he => fits e (.tail _ he)
    have some' : gaps.isEmpty = false := by cases gaps <;> simp_all
    have fit := fits _ (.head _)
    cases e with
    | wipe c o l =>
      refine (after_wipe c o l es _).elim id fun same => ?_
      cases l with
      | field =>
        simp only [wipedFrom, some', Bool.false_or] at w
        rw [same]
        exact ih w mem le lt
      | const k =>
        simp only [wipedFrom, some', Bool.false_or] at w
        split at w
        · next is =>
          obtain rfl := beq_iff_eq.mp is
          have hit := hit_iff (start m p c + BitVec.ofNat 64 i) (start m p c) o k (fit.2.1 k rfl)
          rw [at_offset small] at hit
          simp only [hits, decide_eq_true_eq] at hit
          by_cases inside : o ≤ i ∧ i < o + k
          · exact ite_eq_left (hit.mpr inside)
          · obtain ⟨lo', hi', mem', le', lt'⟩ := mem_cut inside mem le lt
            rw [same]
            exact ih w mem' le' lt'
        · rw [same]
          exact ih w mem le lt
    | free | release =>
      simp only [wipedFrom, some', Bool.false_or] at w
      exact ih w mem le lt
    | clobber | box => exact fit.elim

theorem lastFull_sound (sh : Shape) {b : Base} {l : Len} {i : Nat} (small : i < 2 ^ 64) (hi : i < l.of m p) : ∀ {es : List Effect},
    (∀ e ∈ es, sh.Fits m p e) → lastFull b l es = true → after m p es (start m p b + BitVec.ofNat 64 i) = 0
  | e :: es, fits, w => by
    have ih := lastFull_sound sh (b := b) small hi (es := es) fun e he => fits e (.tail _ he)
    have fit := fits _ (.head _)
    cases e with
    | wipe c o k =>
      simp only [lastFull] at w
      split at w
      · next is =>
        obtain rfl := beq_iff_eq.mp is
        simp only [Bool.and_eq_true, beq_iff_eq] at w
        obtain ⟨rfl, rfl⟩ := w
        refine ite_eq_left ?_
        rw [show start m p c + BitVec.ofNat 64 0 = start m p c from BitVec.add_zero _, at_offset small]
        exact hi
      · exact (after_wipe c o k es _).elim id fun same => same.trans (ih w)
    | free | release =>
      simp only [lastFull, Bool.and_eq_true] at w
      exact ih w.2
    | clobber | box => exact fit.elim

/-- A block that `wipedBefore` finds wiped is zero. -/
theorem wipedBefore_sound {b : Base} {l : Len} {es : List Effect} (fits : ∀ e ∈ es, sh.Fits m p e)
    (w : wipedBefore b l es = true) {i : Nat} (small : i < 2 ^ 64) (hi : i < l.of m p) :
    after m p es (start m p b + BitVec.ofNat 64 i) = 0 := by
  cases l with
  | field => exact lastFull_sound sh small hi fits w
  | const n =>
    simp only [wipedBefore, Bool.and_eq_true] at w
    replace hi : i < n := hi
    rw [ite_eq_right (show ¬ n = 0 by omega)] at w
    exact wipedFrom_sound sh small fits w.2 (.head _) (Nat.zero_le _) hi

/-- A block a path frees is live, whole and wiped unless public. Whatever the
allocator then does to it, the trace holds. -/
theorem Trace.Holds.free (own : sh.Owns h rest scratch m p) (ok : t.Holds sh h rest scratch m p m') {b : Base} {l : Len}
    {align : Nat} (w : sh.free t b l align = some t') : ∃ c : Cell, c.start = start m p b ∧ c.size = l.of m p ∧
      c.align = align ∧ sh.live rest m p t c ∧ 0 < c.size ∧ (∃ d, sh.Has m p d ∧ c = d.cell m p) ∧
      (c.public = false → ∀ x, c.Has x → m' x = 0) ∧
      (∀ d, rest d → sh.live rest m p t d ∧ d ≠ c) ∧
      ∀ m'', h.live m'' (fun d => sh.live rest m p t d ∧ d ≠ c) →
        (∀ x, ¬ scratch x → h.Spares (fun d => sh.live rest m p t d ∧ d ≠ c) x → m'' x = m' x) →
        t'.Holds sh h rest scratch m p m'' := by
  unfold Shape.free at w
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at w
  obtain ⟨c, is, w⟩ := w
  split at w <;> cases w
  next cond =>
  obtain ⟨rfl, rfl, sized, clean⟩ := cond
  obtain ⟨base, live, has⟩ := ok.block is
  have pos : 0 < c.size.of m p := by
    unfold Block.sized at sized
    split at sized
    · next n size => rw [size]; exact of_decide_eq_true sized
    · next d off width shift size =>
      obtain ⟨rfl, some'⟩ := of_decide_eq_true sized
      have := ok.nulls _ _ some'
      rw [start_append, beq_eq_false_iff_ne] at this
      rw [size]
      refine Nat.pos_of_ne_zero fun z => this ?_
      simp only [Len.of, Nat.shiftLeft_eq] at z
      exact BitVec.eq_of_toNat_eq ((Nat.mul_eq_zero.mp z).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos _)))
  have has := has pos
  have small := own.small c has
  have mine : sh.live rest m p t (c.cell m p) := .inr ⟨c, has, base ▸ live, rfl⟩
  have own' (e : Block) (he : sh.Has m p e) (eq : e.base = b) : e = c := by
    refine Decidable.by_contra fun ne => own.apart e c he has ne (start m p b) ?_ ?_
    · rw [Cell.Has, Block.cell, eq, BitVec.sub_self]; exact he.size
    · rw [Cell.Has, Block.cell, base, BitVec.sub_self]; exact pos
  let gone : Effect := if c.public then .release b c.size else .free b c.size
  have freed (d : Base) : { t with effects := t.effects ++ [gone] }.freed d = (t.freed d || decide (b = d)) := by
    simp only [Trace.freed, List.any_append, List.any_cons, List.any_nil, Bool.or_false, gone]
    cases c.public <;> rfl
  have live : sh.live rest m p { t with effects := t.effects ++ [gone] } = fun d => sh.live rest m p t d ∧ d ≠ c.cell m p := by
    funext d
    simp only [Shape.live, freed, Bool.or_eq_false_iff, decide_eq_false_iff_not, eq_iff_iff]
    constructor
    · rintro (hd | ⟨e, he, ⟨no, ne⟩, rfl⟩)
      · exact ⟨.inl hd, fun e => own.alone c has (e ▸ hd)⟩
      · refine ⟨.inr ⟨e, he, no, rfl⟩, fun eq => ?_⟩
        refine own.apart e c he has (fun same => ne (same ▸ base).symm) (start m p e.base) ?_ ?_
        · rw [Cell.Has, Block.cell, BitVec.sub_self]; exact he.size
        · rw [← eq, Cell.Has, Block.cell, BitVec.sub_self]; exact he.size
    · rintro ⟨hd | ⟨e, he, no, rfl⟩, ne⟩
      · exact .inl hd
      · exact .inr ⟨e, he, ⟨no, fun eq => ne (own' e he eq.symm ▸ rfl)⟩, rfl⟩
  refine ⟨c.cell m p, congrArg _ base, rfl, rfl, mine, pos, ⟨c, has, rfl⟩, fun secret x hx => ?_, fun d hd =>
    ⟨.inl hd, fun e => own.alone c has (e ▸ hd)⟩, fun m'' live'' same => ?_⟩
  · have wiped := clean.resolve_left (by rw [show c.public = false from secret]; decide)
    rw [ok.mem x (own.clear c has x hx).2 fun _ => ⟨_, mine, hx⟩]
    have := wipedBefore_sound (fun e he => ok.fits e (List.mem_reverse.mp he)) wiped
      (i := (x - start m p b).toNat) (BitVec.isLt _) (by rw [Cell.Has, Block.cell, base] at hx; exact hx)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · refine { ok with fits := fun e he => ?_, live := live ▸ live'', mem := fun x hx spared => ?_ }
    · rcases List.mem_append.mp he with he | he
      · exact ok.fits e he
      · cases List.mem_singleton.mp he
        cases c.public <;> exact trivial
    · rw [live] at spared
      rw [same x hx spared, ok.mem x hx (spared.mono fun _ h => h.1)]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      cases c.public <;> rfl

/-- A path that is done has left no block of the value's live. -/
theorem Trace.Holds.done (ok : t.Holds sh h rest scratch m p m') (all : sh.done t = true) : sh.live rest m p t = rest := by
  funext c
  simp only [Shape.live, eq_iff_iff]
  refine ⟨fun is => is.resolve_right ?_, .inl⟩
  rintro ⟨b, has, no, _⟩
  have gone := List.all_eq_true.mp all b has.mem
  simp only [Shape.gone, no, Bool.false_or, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at gone
  rcases gone with ⟨d, hd, pre, found⟩ | empty
  · have set := has.set d hd (List.isPrefixOf_iff_prefix.mp pre)
    rcases found with ⟨f, hf, no⟩ | ⟨null, no⟩
    · have := ok.facts _ no
      rw [Fact.not_on] at this
      have yes := set.1 f hf
      rw [show f.not.off = f.off from rfl, yes] at this
      cases this
    · exact set.2 null (beq_iff_eq.mp (ok.nulls _ _ no))
  · split at empty <;> try contradiction
    next d off width shift size =>
    obtain ⟨rfl, zero⟩ := of_decide_eq_true empty
    have zero := beq_iff_eq.mp (ok.nulls _ _ zero)
    rw [start_append] at zero
    have pos := has.size
    rw [size] at pos
    simp only [Len.of, zero] at pos
    simp at pos

/-- A byte that is no part of the value and in none of its blocks is as it was. -/
theorem after_other {x : Addr} (out : ∀ b, ¬ sh.In m p b x) : ∀ {es : List Effect}, (∀ e ∈ es, sh.Fits m p e) →
    after m p es x = m x
  | [], _ => rfl
  | e :: es, fits => by
    have ih := after_other out (es := es) fun e he => fits e (.tail _ he)
    have fit := fits _ (.head _)
    cases e with
    | wipe b off l => exact (ite_eq_right fun hit => out b (fit.1 x hit)).trans ih
    | free | release => exact ih
    | clobber | box => exact fit.elim

theorem Trace.Holds.other (ok : t.Holds sh h rest scratch m p m') {x : Addr} (hx : ¬ scratch x) (spared : h.Spares rest x)
    (out : ∀ b, ¬ sh.In m p b x) : m' x = m x :=
  (ok.mem x hx (spared.mono fun _ => .inl)).trans (after_other out fun e he => ok.fits e (List.mem_reverse.mp he))

/-- Off the value's blocks, memory is what `run` makes of the writes to the value. -/
theorem after_outside {v : Nat → Mem} {x : Addr} (out : ∀ b, sh.Has m p b → ¬ (b.cell m p).Has x) : ∀ {es : List Effect},
    (∀ e ∈ es, sh.Fits m p e) → after m p es x = runRev v p m es x
  | [], _ => rfl
  | e :: es, fits => by
    have ih := after_outside (v := v) out (es := es) fun e he => fits e (.tail _ he)
    have fit := fits _ (.head _)
    cases e with
    | wipe b off l =>
      cases b with
      | nil =>
        obtain ⟨k, rfl⟩ := fit.2.2 rfl
        simp only [after, runRev, apply, selfWrite, Rind.Zero.wipe, ih, start, Len.of, ↓reduceIte]
      | cons o b =>
        refine (ite_eq_right fun hit => ?_).trans ih
        obtain ⟨c, has, _, hx⟩ := (fit.1 x hit : sh.In m p (o :: b) x)
        exact out c has hx
    | free | release => exact ih
    | clobber | box => exact fit.elim

/-- What a path that covers the first `span` bytes of the value leaves, once it is done. -/
theorem Trace.Holds.covered (ok : t.Holds sh h rest scratch m p m') (all : sh.done t = true) {span : Nat}
    (covers : Covers sh.size span t.effects = true) : h.live m' rest ∧
      ∀ x, ¬ scratch x → h.Spares rest x → (∀ b, sh.Has m p b → ¬ (b.cell m p).Has x) →
        m' x = Rind.Zero.wipe m p span x := by
  have live := ok.live
  rw [ok.done all] at live
  refine ⟨live, fun x hx spared out => ?_⟩
  rw [ok.mem x hx (by rwa [ok.done all]),
    after_outside (v := fun _ _ => 0) out fun e he => ok.fits e (List.mem_reverse.mp he)]
  exact congrFun (run_eq (v := fun _ _ => 0) _ covers) x

/-- On entry a path has found nothing and done nothing. -/
theorem Trace.Holds.entry (own : sh.Owns h rest scratch m p) : ({} : Trace).Holds sh h rest scratch m p m where
  facts := nofun
  nulls := nofun
  fits := nofun
  live := by
    refine Eq.mp (congrArg (h.live m) (funext fun c => ?_)) own.live
    simp [Shape.live, Trace.freed]
  mem _ _ _ := rfl

end Rind.Drop
