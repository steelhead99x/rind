module
public import RindIsa.Zero
@[expose] public section

/-! The memory effects of each release drop glue, one list per path, in
execution order. A wipe has exactly the memory effect proved by the two
Zero.correct theorems, or is a store of zero. `Rind.Drop` proves each
architecture's certificate of the release machine code on Sail and Kraken, and
`rind-asm drops <arch>` prints it for admin/drop-cosim to check runs against. -/

namespace Rind.Drop
open VG Rind.Zero

/-- A block: [] is the value itself, and each offset reads the next block's
pointer, as it stood on entry, from the block before. -/
abbrev Base := List Nat

/-- A length: a constant, or the field of `width` bytes at `off` in `base`,
as it stood on entry, shifted left by `shift`. -/
inductive Len where
  | const (n : Nat)
  | field (base : Base) (off width shift : Nat)
  deriving DecidableEq

inductive Effect where
  /-- Zero `len` bytes at `off` in `base`. -/
  | wipe (base : Base) (off : Nat) (len : Len)
  /-- Write unknown bytes there. -/
  | clobber (base : Base) (off : Nat) (len : Len)
  /-- `__rust_dealloc` of the block, `len` bytes. -/
  | free (base : Base) (len : Len)
  /-- `__rust_dealloc` of a block of public bytes, which needs no wipe: one
  that `Rind.Drop.blocks` marks public, such as ML-DSA's public expansion. -/
  | release (base : Base) (len : Len)
  /-- A key table's `free` of the 8-byte box at `off` in the value: one of
  the certificate's `box` entries, which are every `ZeroableBox::free` whose
  address the release rlib takes, run on the box and its block as they stood
  on entry. -/
  | box (off : Nat)
  deriving DecidableEq

/-- What a drop must wipe. -/
inductive Wipes where
  /-- Every byte of the value. -/
  | whole
  /-- Only the block whose pointer the value holds at offset 0, which it
  frees: a `Boxed` wrapper's pointer is no secret, and its key is the block.
  The value itself is left as it was. -/
  | block
  /-- A key table's `free` of an 8-byte box: it writes nothing but the box
  and frees only blocks the box owns, each wiped unless public. -/
  | box
  deriving DecidableEq

def Wipes.str : Wipes → String
  | .whole => "whole"
  | .block => "block"
  | .box => "box"

structure Glue where
  name : String
  size : Nat
  wipes : Wipes
  paths : List (List Effect)

/-- The bytes of the value its drop must leave wiped. -/
def Glue.span (g : Glue) : Nat :=
  match g.wipes with
  | .whole => g.size
  | .block | .box => 0

def Base.str (b : Base) : String := "." ++ String.join (b.map fun o => s!"{o}.")

def Len.str : Len → String
  | .const n => toString n
  | .field b o w s => s!"[{Base.str b}{o}/{w}<<{s}]"

/-- What `rind-asm drops` prints and admin/drop-cosim reads. -/
def Effect.str : Effect → String
  | .wipe b o l => s!"w{Base.str b}{o}+{l.str}"
  | .clobber b o l => s!"c{Base.str b}{o}+{l.str}"
  | .free b l => s!"f{Base.str b}{l.str}"
  | .release b l => s!"r{Base.str b}{l.str}"
  | .box o => s!"k.{o}"

def hits (o n i : Nat) : Bool := decide (o ≤ i ∧ i < o + n)

/-! The value itself. -/

/-- A constant-length write to the value: offset, length, and whether it zeroes. -/
def selfWrite : Effect → Option (Nat × Nat × Bool)
  | .wipe [] o (.const n) => some (o, n, true)
  | .clobber [] o (.const n) => some (o, n, false)
  | .box o => some (o, 8, false)
  | _ => none

def onSelf : Effect → Bool
  | .wipe b _ _ | .clobber b _ _ | .free b _ | .release b _ => b.isEmpty
  | .box _ => true

def Effect.isBox : Effect → Bool
  | .box _ => true
  | _ => false

/-- Writes to the value stay within it and have constant lengths, and it is
never freed. -/
def selfBounded (size : Nat) (e : Effect) : Bool :=
  match selfWrite e with
  | some (o, n, _) => decide (o + n ≤ size)
  | none => !onSelf e

/-- The latest write to byte `i` of the value, scanning effects given latest
first: `some true` for a wipe. -/
def lastSelf (i : Nat) : List Effect → Option Bool
  | [] => none
  | e :: es =>
    match selfWrite e with
    | some (o, n, z) => if hits o n i then some z else lastSelf i es
    | none => lastSelf i es

/-- A write to the value stays within `[lo, hi)`. -/
def selfWithin (lo hi : Nat) (e : Effect) : Bool :=
  selfBounded hi e && match selfWrite e with
    | some (o, _, _) => decide (lo ≤ o)
    | none => true

/-- The intervals `[lo, hi)` less `[o, e)`. -/
def cut (o e : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (lo, hi) :: rest =>
    (if lo < o then [(lo, min hi o)] else []) ++ (if e < hi then [(max lo e, hi)] else []) ++ cut o e rest

/-- Whether a nonempty `[o, e)` meets one of the intervals. -/
def meets (o e : Nat) (open_ : List (Nat × Nat)) : Bool :=
  open_.any fun (lo, hi) => decide (o < e ∧ o < hi ∧ lo < e)

/-- Scanning the writes to the value from the latest, a wipe decides every byte
of the `open_` intervals before any clobber does. -/
def wipedSelf : List (Nat × Nat) → List Effect → Bool
  | open_, [] => open_.isEmpty
  | open_, e :: es => open_.isEmpty || match selfWrite e with
    | some (o, n, true) => wipedSelf (cut o (o + n) open_) es
    | some (o, n, false) => !meets o (o + n) open_ && wipedSelf open_ es
    | none => wipedSelf open_ es

/-- No write leaves the value or misses `[off, off + n)`: every byte of that
span, padding included, ends wiped, and nothing writes the rest. It compares
intervals, since the kernel took minutes over each byte of these certificates. -/
def CoversAt (size off n : Nat) (es : List Effect) : Bool :=
  decide (size < 2^64) && decide (off + n ≤ size) && es.all (selfWithin off (off + n)) &&
    wipedSelf (if n = 0 then [] else [(off, off + n)]) es.reverse

/-- The same of the value's first `span` bytes. -/
def Covers (size span : Nat) : List Effect → Bool := CoversAt size 0 span

/-! Heap blocks. -/

def touches (b : Base) : Effect → Bool
  | .wipe c _ _ | .clobber c _ _ | .free c _ | .release c _ => b.isPrefixOf c
  | .box o => b.isPrefixOf [o]

def symbolicOn (b : Base) : Effect → Bool
  | .wipe c _ (.field ..) | .clobber c _ (.field ..) => c == b
  | _ => false

/-- The latest write to `b`, scanning from the latest effect, wipes all `l`
bytes from its start, and `b` was not freed before. -/
def lastFull (b : Base) (l : Len) : List Effect → Bool
  | [] => false
  | .wipe c o l' :: es => if c == b then o == 0 && l' == l else lastFull b l es
  | .clobber c _ _ :: es => c != b && lastFull b l es
  | .free c _ :: es | .release c _ :: es => c != b && lastFull b l es
  | .box _ :: es => lastFull b l es

/-- A constant-length write to `b` ends within its first `n` bytes. -/
def within (b : Base) (n : Nat) : Effect → Bool
  | .wipe c o (.const k) | .clobber c o (.const k) => c != b || decide (o + k ≤ n)
  | _ => true

/-- Scanning `b`'s constant-length writes from the latest, every byte in the
`open_` intervals is decided by a wipe before any clobber decides it: each
byte's latest write is a wipe. -/
def wipedFrom (b : Base) : List (Nat × Nat) → List Effect → Bool
  | open_, [] => open_.isEmpty
  | open_, .wipe c o (.const k) :: es =>
    open_.isEmpty || if c == b then wipedFrom b (cut o (o + k) open_) es else wipedFrom b open_ es
  | open_, .clobber c o (.const k) :: es =>
    open_.isEmpty || !(c == b && meets o (o + k) open_) && wipedFrom b open_ es
  | open_, _ :: es => open_.isEmpty || wipedFrom b open_ es

/-- Every byte of `b` below `l` was last written by a wipe. For a constant
`l`, no write to `b` passes it. A symbolic `l` bounds only the last write. -/
def wipedBefore (b : Base) (l : Len) (seen : List Effect) : Bool :=
  match l with
  | .const n => !seen.any (symbolicOn b) && seen.all (within b n) &&
    wipedFrom b (if n = 0 then [] else [(0, n)]) seen
  | .field .. => lastFull b l seen

/-- Whether `e` writes the 8-byte box at `o` or anything its block owns. -/
def touchesBox (o : Nat) (e : Effect) : Bool :=
  touches [o] e || match selfWrite e with
    | some (o', n, _) => decide (o' < o + 8 ∧ o < o' + n)
    | none => false

/-- `__rust_dealloc`'s contract: every byte of its block is zero, unless it
is public. Nothing touches a block, or one whose pointer it held, after its
free. A box's free runs on the box as it stood on entry, so nothing writes
it or its block before, and nothing touches its block after. `seen` holds
the effects so far, latest first. -/
def heapSafe : List Effect → List Effect → Bool
  | _, [] => true
  | seen, e :: rest =>
    (match e with
     | .free b l => wipedBefore b l seen && !rest.any (touches b)
     | .release b _ => !rest.any (touches b)
     | .box o => !seen.any (touchesBox o) && !rest.any (touches [o])
     | _ => true) && heapSafe (e :: seen) rest

def frees (b : Base) : Effect → Bool
  | .free c _ => c == b
  | _ => false

/-- A path frees only wiped blocks. A drop's path covers the span, and a
`block` drop's frees its block. A box's path writes only within its 8 bytes
and calls no box of its own. -/
def Glue.pathOk (g : Glue) (es : List Effect) : Bool :=
  heapSafe [] es && match g.wipes with
    | .box => decide (g.size = 8) && es.all (selfBounded 8) && !es.any Effect.isBox
    | _ => Covers g.size g.span es && (g.wipes == .whole || es.any (frees [0]))

/-- There is a path, and every path is ok. -/
def Glue.ok (g : Glue) : Bool := !g.paths.isEmpty && g.paths.all g.pathOk

/-! Semantics of the writes to the value. Heap blocks are disjoint from it
and from each other by the allocator's contract, so their effects leave it
alone. Clobber number `k` writes the arbitrary bytes `v k`. -/

def apply (v : Nat → Mem) (p : Addr) (k : Nat) (m : Mem) (e : Effect) : Mem :=
  match selfWrite e with
  | some (o, n, z) => fun a =>
    if (a - (p + BitVec.ofNat 64 o)).toNat < n then (if z then 0 else v k a) else m a
  | none => m

/-- Runs effects given latest first. -/
def runRev (v : Nat → Mem) (p : Addr) (m : Mem) : List Effect → Mem
  | [] => m
  | e :: es => apply v p es.length (runRev v p m es) e

def run (v : Nat → Mem) (p : Addr) (m : Mem) (es : List Effect) : Mem := runRev v p m es.reverse

theorem hit_iff (a p : Addr) (o n : Nat) (h : o + n < 2^64) :
    (a - (p + BitVec.ofNat 64 o)).toNat < n ↔ hits o n (a - p).toNat := by
  rw [show a - (p + BitVec.ofNat 64 o) = (a - p) - BitVec.ofNat 64 o from
    (BitVec.sub_sub _ _ _).symm]
  generalize a - p = q
  have hq := q.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2^64 by omega)]
  simp only [hits, decide_eq_true_eq]
  constructor <;> intro h' <;> omega

variable {v : Nat → Mem} {p : Addr} {m : Mem} {size span : Nat}

theorem zero_of_last (hs : size < 2^64) (a : Addr) :
    ∀ rs : List Effect, (∀ e ∈ rs, selfBounded size e = true) →
      lastSelf (a - p).toNat rs = some true → runRev v p m rs a = 0
  | [], _, h => by simp [lastSelf] at h
  | e :: rs, hb, h => by
    have ih := zero_of_last hs a rs (fun e he => hb e (List.mem_cons_of_mem _ he))
    have he := hb e (List.mem_cons_self ..)
    simp only [lastSelf] at h
    simp only [runRev, apply]
    cases hw : selfWrite e with
    | none => simp only [hw] at h ⊢; exact ih h
    | some t =>
      obtain ⟨o, n, z⟩ := t
      simp only [selfBounded, hw, decide_eq_true_eq] at he
      simp only [hw, hit_iff a p o n (by omega)] at h ⊢
      split <;> simp_all

theorem same_of_none (hs : size < 2^64) (a : Addr) :
    ∀ rs : List Effect, (∀ e ∈ rs, selfBounded size e = true) →
      lastSelf (a - p).toNat rs = none → runRev v p m rs a = m a
  | [], _, _ => rfl
  | e :: rs, hb, h => by
    have ih := same_of_none hs a rs (fun e he => hb e (List.mem_cons_of_mem _ he))
    have he := hb e (List.mem_cons_self ..)
    simp only [lastSelf] at h
    simp only [runRev, apply]
    cases hw : selfWrite e with
    | none => simp only [hw] at h ⊢; exact ih h
    | some t =>
      obtain ⟨o, n, z⟩ := t
      simp only [selfBounded, hw, decide_eq_true_eq] at he
      simp only [hw, hit_iff a p o n (by omega)] at h ⊢
      split <;> simp_all

/-- No write within the value reaches a byte past its end. -/
theorem none_past (i : Nat) (hi : size ≤ i) :
    ∀ rs : List Effect, (∀ e ∈ rs, selfBounded size e = true) → lastSelf i rs = none
  | [], _ => rfl
  | e :: rs, hb => by
    have ih := none_past i hi rs (fun e he => hb e (List.mem_cons_of_mem _ he))
    have he := hb e (List.mem_cons_self ..)
    simp only [lastSelf]
    cases hw : selfWrite e with
    | none => simp only; exact ih
    | some t =>
      obtain ⟨o, n, z⟩ := t
      simp only [selfBounded, hw, decide_eq_true_eq] at he
      have : hits o n i = false := by simp only [hits, decide_eq_false_iff_not]; omega
      simp [this, ih]

/-- No write within `[lo, hi)` reaches a byte outside it. -/
theorem none_outside {lo hi : Nat} (i : Nat) (out : i < lo ∨ hi ≤ i) :
    ∀ rs : List Effect, (∀ e ∈ rs, selfWithin lo hi e = true) → lastSelf i rs = none
  | [], _ => rfl
  | e :: rs, hb => by
    have ih := none_outside i out rs (fun e he => hb e (List.mem_cons_of_mem _ he))
    have he := hb e (List.mem_cons_self ..)
    simp only [lastSelf]
    cases hw : selfWrite e with
    | none => simp only; exact ih
    | some t =>
      obtain ⟨o, n, z⟩ := t
      simp only [selfWithin, selfBounded, hw, Bool.and_eq_true, decide_eq_true_eq] at he
      have : hits o n i = false := by simp only [hits, decide_eq_false_iff_not]; omega
      simp [this, ih]

/-- Whether a byte is in one of the intervals. -/
def In (i : Nat) (open_ : List (Nat × Nat)) : Prop := ∃ r ∈ open_, r.1 ≤ i ∧ i < r.2

theorem in_cut {i o e : Nat} (out : ¬(o ≤ i ∧ i < e)) : ∀ {open_ : List (Nat × Nat)}, In i open_ → In i (cut o e open_)
  | (lo, hi) :: rest, ⟨r, hr, le, lt⟩ => by
    simp only [In, cut, List.mem_append]
    rcases List.mem_cons.mp hr with rfl | hr
    · simp only at le lt
      by_cases h : i < o
      · exact ⟨(lo, min hi o), .inl (.inl (by simp [show lo < o by omega])), le, by simp only; omega⟩
      · exact ⟨(max lo e, hi), .inl (.inr (by simp [show e < hi by omega])), by simp only; omega, lt⟩
    · obtain ⟨r, hr, h⟩ := in_cut out ⟨r, hr, le, lt⟩
      exact ⟨r, .inr hr, h⟩

/-- The last write to each byte of the intervals is a wipe. -/
theorem last_of_wiped (i : Nat) : ∀ (rs : List Effect) {open_ : List (Nat × Nat)},
    wipedSelf open_ rs = true → In i open_ → lastSelf i rs = some true
  | [], open_, h, ⟨r, hr, _⟩ => by
    rw [wipedSelf, List.isEmpty_iff] at h
    exact absurd (h ▸ hr) (List.not_mem_nil)
  | e :: rs, open_, h, hi => by
    have some_ : open_.isEmpty = false := by
      obtain ⟨r, hr, _⟩ := hi
      cases open_ with
      | nil => exact absurd hr List.not_mem_nil
      | cons => rfl
    simp only [wipedSelf, some_, Bool.false_or] at h
    simp only [lastSelf]
    cases hw : selfWrite e with
    | none => simp only [hw] at h ⊢; exact last_of_wiped i rs h hi
    | some t =>
      obtain ⟨o, n, z⟩ := t
      simp only [hw, hits] at h ⊢
      by_cases hit : o ≤ i ∧ i < o + n
      · cases z with
        | true => simp [hit]
        | false =>
          obtain ⟨r, hr, le, lt⟩ := hi
          simp only [Bool.and_eq_true, Bool.not_eq_true', meets, List.any_eq_false, decide_eq_true_eq] at h
          exact absurd (by omega) (h.1 r hr)
      · simp only [hit, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases z with
        | true => exact last_of_wiped i rs h (in_cut hit hi)
        | false => exact last_of_wiped i rs (Bool.and_eq_true .. ▸ h).2 hi

/-- Whatever the clobbers write, a path that covers `[off, off + n)` wipes
exactly the `n` bytes at `p + off`. `run` applies only the writes to the
value: heap wipes, stores and frees are not modelled. -/
theorem run_at (es : List Effect) {off n : Nat} (h : CoversAt size off n es = true) :
    run v p m es = wipe m (p + BitVec.ofNat 64 off) n := by
  simp only [CoversAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hs, hn⟩, hb⟩, hw⟩ := h
  have within : ∀ e ∈ es.reverse, selfWithin off (off + n) e = true := fun e he => hb e (List.mem_reverse.mp he)
  have bounded : ∀ e ∈ es.reverse, selfBounded (off + n) e = true :=
    fun e he => (Bool.and_eq_true .. ▸ within e he).1
  funext a
  simp only [run, wipe]
  have hit := hit_iff a p off n (by omega)
  simp only [hits, decide_eq_true_eq] at hit
  by_cases hj : (a - (p + BitVec.ofNat 64 off)).toNat < n
  · rw [ite_eq_left hj]
    refine zero_of_last (by omega) a _ bounded (last_of_wiped _ _ hw ?_)
    rw [ite_eq_right (by omega)]
    exact ⟨_, .head _, hit.mp hj⟩
  · rw [ite_eq_right hj]
    exact same_of_none (by omega) a _ bounded (none_outside _ (by omega) _ within)

/-- Whatever the clobbers write, a covering path's writes to the value leave
its span wiped and change nothing else. -/
theorem run_eq (es : List Effect) (h : Covers size span es = true) : run v p m es = wipe m p span := by
  rw [run_at es h, show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _]

theorem correct (g : Glue) (hg : g.ok = true) (hw : g.wipes ≠ .box) (es : List Effect)
    (he : es ∈ g.paths) (v : Nat → Mem) (p : Addr) (m : Mem) : run v p m es = wipe m p g.span := by
  simp only [Glue.ok, List.all_eq_true, Bool.and_eq_true] at hg
  have h := hg.2 es he
  simp only [Glue.pathOk, Bool.and_eq_true] at h
  cases hw' : g.wipes with
  | box => exact absurd hw' hw
  | whole | block => simp only [hw'] at h; exact run_eq es h.2.1

/-- A `block` drop leaves the value as it was. -/
theorem block_same (g : Glue) (hb : g.wipes = .block) (hg : g.ok = true) (es : List Effect)
    (he : es ∈ g.paths) (v : Nat → Mem) (p : Addr) (m : Mem) : run v p m es = m := by
  rw [correct g hg (by simp [hb]) es he v p m]
  funext a
  simp [wipe, Glue.span, hb]

/-! Enums with no drop of their own, such as `rind::KeyPair`: a caller may
move its key out, so the drop wipes only the payload of the variant its tag
names, and leaves the tag. -/

/-- One variant: the inclusive range of tag values on which rustc's own
`match` (an accessor admin/drop-glue.rs exports) finds it,
where its payload starts, its size, and what its drop must wipe: a key's
whole payload, or a `Boxed` key's block, whose pointer is the payload. -/
structure Variant where
  name : String
  lo : Nat
  hi : Nat
  off : Nat
  size : Nat
  wipes : Wipes

/-- An enum's drop: its size, the offset and width of the tag its variants'
ranges read, its variants, and each path with the inclusive range of tag
values on which it is taken. -/
structure Enum where
  name : String
  size : Nat
  tagOff : Nat
  tagWidth : Nat
  variants : List Variant
  paths : List (Nat × Nat × List Effect)

/-- What a path must do for the variant: wipe its whole payload and write
nothing else of the value, or leave the value alone and free the block its
payload points to. No variant is a box. -/
def Variant.ok (size : Nat) (v : Variant) (es : List Effect) : Bool :=
  match v.wipes with
  | .whole => CoversAt size v.off v.size es
  | .block => decide (v.size = 8) && CoversAt size 0 0 es && es.any (frees [v.off])
  | .box => false

/-- Each range follows the last. -/
def ascending : List Variant → Bool
  | v :: w :: vs => decide (v.hi < w.lo) && ascending (w :: vs)
  | _ => true

/-- The paths taken on `t`. -/
def Enum.on (e : Enum) (t : Nat) : List (List Effect) :=
  (e.paths.filter fun (lo, hi, _) => decide (lo ≤ t ∧ t ≤ hi)).map fun (_, _, es) => es

/-- Every path frees only wiped blocks, the variants' tag ranges are
disjoint and fit the tag, and on every value of each, some path is taken,
and every path taken does what the variant needs. -/
def Enum.ok (e : Enum) : Bool :=
  !e.variants.isEmpty && decide (e.tagOff + e.tagWidth ≤ e.size) && ascending e.variants &&
    e.paths.all (fun (_, _, es) => heapSafe [] es) &&
    e.variants.all fun v => decide (v.lo ≤ v.hi ∧ v.hi < 2^(8 * e.tagWidth)) &&
      (List.range (v.hi + 1 - v.lo)).all fun k =>
        !(e.on (v.lo + k)).isEmpty && (e.on (v.lo + k)).all (v.ok e.size)

/-- On a tag value of a variant, every path taken wipes the payload of a
key variant and changes nothing else in the value, and leaves a `Boxed`
variant's value as it was. -/
theorem Enum.correct (e : Enum) (he : e.ok = true) (v : Variant) (hv : v ∈ e.variants)
    (t : Nat) (ht : v.lo ≤ t ∧ t ≤ v.hi) (es : List Effect) (hes : es ∈ e.on t)
    (vs : Nat → Mem) (p : Addr) (m : Mem) :
    run vs p m es = (match v.wipes with
      | .whole => wipe m (p + BitVec.ofNat 64 v.off) v.size
      | .block | .box => m) := by
  simp only [Enum.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at he
  have hk := (he.2 v hv).2 (t - v.lo) (List.mem_range.mpr (by omega))
  rw [show v.lo + (t - v.lo) = t by omega] at hk
  have hok := hk.2 es hes
  unfold Variant.ok at hok
  cases hw : v.wipes with
  | whole => rw [hw] at hok; exact run_at es hok
  | block =>
    rw [hw] at hok
    simp only [Bool.and_eq_true] at hok
    rw [run_at es hok.1.2]
    funext a
    simp [wipe]
  | box => rw [hw] at hok; exact absurd hok (by simp)

-- The public field ends one byte early. The same checker must refuse it.
example : Covers 304 304 [.wipe [] 200 (.const 103), .wipe [] 0 (.const 200)] = false := by
  decide

-- The x86_64 Sealer's whole-value certificate must cover all 200 bytes.
example : Glue.ok ⟨"aead_sealer", 200, .whole, [[.wipe [] 0 (.const 192)]]⟩ = false := by
  decide

-- A `Boxed` wrapper wipes and frees its block and leaves its pointer. The
-- same path fails as a whole-value drop, and a block drop fails if it skips
-- the free or writes its value.
example : Glue.ok ⟨"b", 8, .block, [[.wipe [0] 0 (.const 32), .free [0] (.const 32)]]⟩ = true := by
  decide
example : Glue.ok ⟨"b", 8, .whole, [[.wipe [0] 0 (.const 32), .free [0] (.const 32)]]⟩ = false := by
  decide
example : Glue.ok ⟨"b", 8, .block, [[.wipe [0] 0 (.const 32)]]⟩ = false := by decide
example : Glue.ok ⟨"b", 8, .block,
    [[.wipe [] 0 (.const 8), .wipe [0] 0 (.const 32), .free [0] (.const 32)]]⟩ = false := by decide

-- A key table's box free writes only its 8 bytes and frees what it owns;
-- one that writes past its box, frees an unwiped block, or calls a box fails.
example : Glue.ok ⟨"k", 8, .box,
    [[.wipe [] 0 (.const 8), .wipe [0] 0 (.const 32), .free [0] (.const 32)], []]⟩ = true := by decide
example : Glue.ok ⟨"k", 8, .box, [[.wipe [] 0 (.const 16)]]⟩ = false := by decide
example : Glue.ok ⟨"k", 8, .box, [[.wipe [] 0 (.const 8), .free [0] (.const 32)]]⟩ = false := by decide
example : Glue.ok ⟨"k", 8, .box, [[.box 0]]⟩ = false := by decide
-- A drop that runs a box free leaves the box written, and must neither
-- write the box or its block before nor touch its block after.
example : Glue.ok ⟨"d", 16, .whole, [[.box 8, .wipe [] 0 (.const 16)]]⟩ = true := by decide
example : Glue.ok ⟨"d", 16, .whole, [[.wipe [] 0 (.const 16), .box 8]]⟩ = false := by decide
example : Glue.ok ⟨"d", 16, .whole, [[.wipe [] 12 (.const 4), .box 8, .wipe [] 0 (.const 16)]]⟩ = false := by
  decide
example : Glue.ok ⟨"d", 16, .whole,
    [[.wipe [8] 0 (.const 8), .box 8, .wipe [] 0 (.const 16)]]⟩ = false := by decide
example : Glue.ok ⟨"d", 16, .whole,
    [[.box 8, .wipe [8, 0] 0 (.const 8), .wipe [] 0 (.const 16)]]⟩ = false := by decide

-- An entry with no path proves nothing, so it fails.
example : Glue.ok ⟨"b", 8, .whole, []⟩ = false := by decide

-- A wipe or store past a block's constant freed length fails.
example : heapSafe [] [.wipe [8] 0 (.const 64), .free [8] (.const 32)] = false := by decide
example : heapSafe []
    [.clobber [8] 32 (.const 8), .wipe [8] 0 (.const 32), .free [8] (.const 32)] = false := by decide

-- A block freed before its wipe, or wiped short of its freed length, fails.
example : heapSafe [] [.free [8] (.const 32), .wipe [8] 0 (.const 32)] = false := by decide
example : heapSafe []
    [.wipe [8] 0 (.field [] 16 8 0), .free [8] (.field [] 24 8 0)] = false := by decide
example : heapSafe []
    [.wipe [8] 0 (.field [] 16 8 0), .free [8] (.field [] 16 8 0)] = true := by decide

-- A public block is freed unwiped, but nothing may touch it after.
example : heapSafe [] [.release [8] (.field [] 16 8 0)] = true := by decide
example : heapSafe [] [.release [8] (.const 32), .wipe [8] 0 (.const 32)] = false := by decide
example : Glue.ok ⟨"b", 8, .whole, [[.release [] (.const 8), .wipe [] 0 (.const 8)]]⟩ = false := by decide

-- A clobber the wipe does not cover, a clobber after it, or an uncovered
-- gap fails; a clobber before the wipe covers it does not.
example : heapSafe [] [.clobber [8] 0 (.const 8), .wipe [8] 0 (.const 32), .free [8] (.const 32)] = true := by
  decide
example : heapSafe [] [.wipe [8] 0 (.const 32), .clobber [8] 8 (.const 1), .free [8] (.const 32)] = false := by
  decide
example : heapSafe [] [.wipe [8] 0 (.const 15), .wipe [8] 16 (.const 16), .free [8] (.const 32)] = false := by
  decide
example : heapSafe [] [.wipe [8] 16 (.const 16), .wipe [8] 0 (.const 16), .free [8] (.const 32)] = true := by
  decide

-- An enum of a 4-byte key at offset 4 (tag 0) and a `Boxed` key (tag 1):
-- each path must do exactly its variant's part, and every tag of a variant
-- must have a path.
def pair (paths : List (Nat × Nat × List Effect)) : Enum :=
  ⟨"e", 16, 0, 1, [⟨"k", 0, 0, 4, 4, .whole⟩, ⟨"b", 1, 1, 8, 8, .block⟩], paths⟩
example : (pair [(0, 0, [.wipe [] 4 (.const 4)]),
    (1, 255, [.wipe [8] 0 (.const 32), .free [8] (.const 32)])]).ok = true := by decide
-- The tag wiped too, a path missing for tag 1, or the boxed path writing
-- its pointer, fails.
example : (pair [(0, 0, [.wipe [] 0 (.const 8)]),
    (1, 255, [.wipe [8] 0 (.const 32), .free [8] (.const 32)])]).ok = false := by decide
example : (pair [(0, 0, [.wipe [] 4 (.const 4)])]).ok = false := by decide
example : (pair [(0, 0, [.wipe [] 4 (.const 4)]),
    (1, 1, [.wipe [8] 0 (.const 32), .free [8] (.const 32), .wipe [] 8 (.const 8)])]).ok = false := by decide
-- One path over both tags must satisfy both variants, which no path can.
example : (pair [(0, 1, [.wipe [] 4 (.const 4), .wipe [8] 0 (.const 32), .free [8] (.const 32)])]).ok = false := by
  decide

/-! Certificates of the release object, by name. After a Rust or LLVM change,
`just prove drop-listings` writes them. -/

def x86_64 : List Glue :=
  [⟨"aead_key_aes_128_gcm", 832, .whole,
     [[.wipe [] 0 (.const 832)]]⟩,
   ⟨"aead_key_aes_192_gcm", 832, .whole,
     [[.wipe [] 0 (.const 832)]]⟩,
   ⟨"aead_key_aes_256_gcm", 832, .whole,
     [[.wipe [] 0 (.const 832)]]⟩,
   ⟨"aead_key_chacha20_poly1305", 32, .whole,
    [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"aead_nonce_counter", 32, .whole,
    [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"aead_randomized_nonce_key", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"aead_sealer_aes_128_gcm", 72, .whole,
    [[.wipe [] 0 (.const 72)]]⟩,
   ⟨"aead_sealer_aes_192_gcm", 72, .whole,
    [[.wipe [] 0 (.const 72)]]⟩,
   ⟨"aead_sealer_aes_256_gcm", 72, .whole,
    [[.wipe [] 0 (.const 72)]]⟩,
   ⟨"aead_sealer_chacha20_poly1305", 192, .whole,
    [[.wipe [] 0 (.const 192)]]⟩,
   ⟨"aes", 288, .whole,
     [[.wipe [] 0 (.const 288)]]⟩,
   ⟨"aes_cbc_decrypting_key", 288, .whole,
     [[.wipe [] 0 (.const 288)]]⟩,
   ⟨"aes_cbc_encrypting_key", 288, .whole,
     [[.wipe [] 0 (.const 288)]]⟩,
   ⟨"aes_ctr", 288, .whole,
     [[.wipe [] 0 (.const 288)]]⟩,
   ⟨"cipher_aes_ctr_stream", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"cipher_cha_cha20_stream", 104, .whole,
     [[.wipe [] 0 (.const 104)]]⟩,
   ⟨"aes_kek", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"agreement_scalar", 80, .whole,
     [[.wipe [] 0 (.const 80)]]⟩,
   ⟨"box_decapsulation_key_ml_kem1024", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 1568 (.const 72), .wipe [0] 0 (.const 1568), .wipe [0] 3240 (.const 8), .wipe [0] 1640 (.const 1616), .free [0] (.const 3256)],
      [.wipe [] 0 (.const 8), .wipe [0] 1568 (.const 72), .wipe [0] 0 (.const 1568), .wipe [0] 3240 (.const 8), .wipe [0, 3240] 8192 (.const 2048), .wipe [0, 3240] 0 (.const 8192), .free [0, 3240] (.const 10240), .wipe [0] 1640 (.const 1616), .free [0] (.const 3256)]]⟩,
   ⟨"box_decapsulation_key_ml_kem512", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 800 (.const 72), .wipe [0] 0 (.const 800), .wipe [0] 1704 (.const 8), .wipe [0] 872 (.const 848), .free [0] (.const 1720)],
      [.wipe [] 0 (.const 8), .wipe [0] 800 (.const 72), .wipe [0] 0 (.const 800), .wipe [0] 1704 (.const 8), .wipe [0, 1704] 2048 (.const 1024), .wipe [0, 1704] 0 (.const 2048), .free [0, 1704] (.const 3072), .wipe [0] 872 (.const 848), .free [0] (.const 1720)]]⟩,
   ⟨"box_decapsulation_key_ml_kem768", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 1184 (.const 72), .wipe [0] 0 (.const 1184), .wipe [0] 2472 (.const 8), .wipe [0] 1256 (.const 1232), .free [0] (.const 2488)],
      [.wipe [] 0 (.const 8), .wipe [0] 1184 (.const 72), .wipe [0] 0 (.const 1184), .wipe [0] 2472 (.const 8), .wipe [0, 2472] 0 (.const 1536), .wipe [0, 2472] 1536 (.const 4608), .free [0, 2472] (.const 6144), .wipe [0] 1256 (.const 1232), .free [0] (.const 2488)]]⟩,
   ⟨"box_decapsulation_key_xwing", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 1216 (.const 40), .wipe [0] 0 (.const 1216), .wipe [0] 32 (.const 1184), .wipe [0] 3720 (.const 8), .wipe [0] 1256 (.const 2480), .free [0] (.const 3736)],
      [.wipe [] 0 (.const 8), .wipe [0] 1216 (.const 40), .wipe [0] 0 (.const 1216), .wipe [0] 32 (.const 1184), .wipe [0] 3720 (.const 8), .wipe [0, 3720] 0 (.const 1536), .wipe [0, 3720] 1536 (.const 4608), .free [0, 3720] (.const 6144), .wipe [0] 1256 (.const 2480), .free [0] (.const 3736)]]⟩,
   ⟨"box_encapsulation_key_ml_kem1024", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 1600 (.const 8), .wipe [0] 0 (.const 1616), .free [0] (.const 1616)],
      [.wipe [] 0 (.const 8), .wipe [0] 1600 (.const 8), .wipe [0, 1600] 8192 (.const 2048), .wipe [0, 1600] 0 (.const 8192), .free [0, 1600] (.const 10240), .wipe [0] 0 (.const 1616), .free [0] (.const 1616)]]⟩,
   ⟨"box_encapsulation_key_ml_kem512", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 832 (.const 8), .wipe [0] 0 (.const 848), .free [0] (.const 848)],
      [.wipe [] 0 (.const 8), .wipe [0] 832 (.const 8), .wipe [0, 832] 2048 (.const 1024), .wipe [0, 832] 0 (.const 2048), .free [0, 832] (.const 3072), .wipe [0] 0 (.const 848), .free [0] (.const 848)]]⟩,
   ⟨"box_encapsulation_key_ml_kem768", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 1216 (.const 8), .wipe [0] 0 (.const 1232), .free [0] (.const 1232)],
      [.wipe [] 0 (.const 8), .wipe [0] 1216 (.const 8), .wipe [0, 1216] 0 (.const 1536), .wipe [0, 1216] 1536 (.const 4608), .free [0, 1216] (.const 6144), .wipe [0] 0 (.const 1232), .free [0] (.const 1232)]]⟩,
   ⟨"box_encapsulation_key_xwing", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 2464 (.const 8), .wipe [0] 0 (.const 2480), .free [0] (.const 2480)],
      [.wipe [] 0 (.const 8), .wipe [0] 2464 (.const 8), .wipe [0, 2464] 0 (.const 1536), .wipe [0, 2464] 1536 (.const 4608), .free [0, 2464] (.const 6144), .wipe [0] 0 (.const 2480), .free [0] (.const 2480)]]⟩,
   ⟨"boxed_ml_dsa_44", 8, .block,
     [[.release [0, 1376] (.field [0] 1384 8 10), .wipe [0] 1376 (.const 8), .wipe [0] 1392 (.const 4), .wipe [0] 0 (.const 1400), .wipe [0] 3960 (.const 8), .wipe [0] 1400 (.const 2616), .free [0] (.const 4016)],
      [.release [0, 1376] (.field [0] 1384 8 10), .wipe [0] 1376 (.const 8), .wipe [0] 1392 (.const 4), .wipe [0] 0 (.const 1400), .wipe [0] 3960 (.const 8), .wipe [0, 3960] 0 (.field [0] 3968 8 10), .free [0, 3960] (.field [0] 3968 8 10), .wipe [0] 1400 (.const 2616), .free [0] (.const 4016)],
      [.release [0, 1376] (.field [0] 1384 8 10), .wipe [0] 1376 (.const 8), .wipe [0] 1392 (.const 4), .wipe [0] 0 (.const 1400), .wipe [0] 3960 (.const 8), .wipe [0, 3960] 0 (.field [0] 3968 8 10), .wipe [0] 1400 (.const 2616), .free [0] (.const 4016)],
      [.wipe [0] 1376 (.const 8), .wipe [0] 1392 (.const 4), .wipe [0] 0 (.const 1400), .wipe [0] 3960 (.const 8), .wipe [0] 1400 (.const 2616), .free [0] (.const 4016)],
      [.wipe [0] 1376 (.const 8), .wipe [0] 1392 (.const 4), .wipe [0] 0 (.const 1400), .wipe [0] 3960 (.const 8), .wipe [0, 3960] 0 (.field [0] 3968 8 10), .free [0, 3960] (.field [0] 3968 8 10), .wipe [0] 1400 (.const 2616), .free [0] (.const 4016)],
      [.wipe [0] 1376 (.const 8), .wipe [0] 1392 (.const 4), .wipe [0] 0 (.const 1400), .wipe [0] 3960 (.const 8), .wipe [0, 3960] 0 (.field [0] 3968 8 10), .wipe [0] 1400 (.const 2616), .free [0] (.const 4016)]]⟩,
   ⟨"boxed_ml_dsa_65", 8, .block,
     [[.release [0, 2016] (.field [0] 2024 8 10), .wipe [0] 2016 (.const 8), .wipe [0] 2032 (.const 4), .wipe [0] 0 (.const 2040), .wipe [0] 6072 (.const 8), .wipe [0] 2040 (.const 4088), .free [0] (.const 6128)],
      [.release [0, 2016] (.field [0] 2024 8 10), .wipe [0] 2016 (.const 8), .wipe [0] 2032 (.const 4), .wipe [0] 0 (.const 2040), .wipe [0] 6072 (.const 8), .wipe [0, 6072] 0 (.field [0] 6080 8 10), .free [0, 6072] (.field [0] 6080 8 10), .wipe [0] 2040 (.const 4088), .free [0] (.const 6128)],
      [.release [0, 2016] (.field [0] 2024 8 10), .wipe [0] 2016 (.const 8), .wipe [0] 2032 (.const 4), .wipe [0] 0 (.const 2040), .wipe [0] 6072 (.const 8), .wipe [0, 6072] 0 (.field [0] 6080 8 10), .wipe [0] 2040 (.const 4088), .free [0] (.const 6128)],
      [.wipe [0] 2016 (.const 8), .wipe [0] 2032 (.const 4), .wipe [0] 0 (.const 2040), .wipe [0] 6072 (.const 8), .wipe [0] 2040 (.const 4088), .free [0] (.const 6128)],
      [.wipe [0] 2016 (.const 8), .wipe [0] 2032 (.const 4), .wipe [0] 0 (.const 2040), .wipe [0] 6072 (.const 8), .wipe [0, 6072] 0 (.field [0] 6080 8 10), .free [0, 6072] (.field [0] 6080 8 10), .wipe [0] 2040 (.const 4088), .free [0] (.const 6128)],
      [.wipe [0] 2016 (.const 8), .wipe [0] 2032 (.const 4), .wipe [0] 0 (.const 2040), .wipe [0] 6072 (.const 8), .wipe [0, 6072] 0 (.field [0] 6080 8 10), .wipe [0] 2040 (.const 4088), .free [0] (.const 6128)]]⟩,
   ⟨"boxed_ml_dsa_87", 8, .block,
     [[.release [0, 2656] (.field [0] 2664 8 10), .wipe [0] 2656 (.const 8), .wipe [0] 2672 (.const 4), .wipe [0] 0 (.const 2680), .wipe [0] 7576 (.const 8), .wipe [0] 2680 (.const 4952), .free [0] (.const 7632)],
      [.release [0, 2656] (.field [0] 2664 8 10), .wipe [0] 2656 (.const 8), .wipe [0] 2672 (.const 4), .wipe [0] 0 (.const 2680), .wipe [0] 7576 (.const 8), .wipe [0, 7576] 0 (.field [0] 7584 8 10), .free [0, 7576] (.field [0] 7584 8 10), .wipe [0] 2680 (.const 4952), .free [0] (.const 7632)],
      [.release [0, 2656] (.field [0] 2664 8 10), .wipe [0] 2656 (.const 8), .wipe [0] 2672 (.const 4), .wipe [0] 0 (.const 2680), .wipe [0] 7576 (.const 8), .wipe [0, 7576] 0 (.field [0] 7584 8 10), .wipe [0] 2680 (.const 4952), .free [0] (.const 7632)],
      [.wipe [0] 2656 (.const 8), .wipe [0] 2672 (.const 4), .wipe [0] 0 (.const 2680), .wipe [0] 7576 (.const 8), .wipe [0] 2680 (.const 4952), .free [0] (.const 7632)],
      [.wipe [0] 2656 (.const 8), .wipe [0] 2672 (.const 4), .wipe [0] 0 (.const 2680), .wipe [0] 7576 (.const 8), .wipe [0, 7576] 0 (.field [0] 7584 8 10), .free [0, 7576] (.field [0] 7584 8 10), .wipe [0] 2680 (.const 4952), .free [0] (.const 7632)],
      [.wipe [0] 2656 (.const 8), .wipe [0] 2672 (.const 4), .wipe [0] 0 (.const 2680), .wipe [0] 7576 (.const 8), .wipe [0, 7576] 0 (.field [0] 7584 8 10), .wipe [0] 2680 (.const 4952), .free [0] (.const 7632)]]⟩,
   ⟨"boxed_rsa_key_pair", 8, .block,
     [[.wipe [0] 9864 (.const 3176), .wipe [0] 7264 (.const 8), .wipe [0] 7272 (.const 8), .wipe [0] 7280 (.const 8), .wipe [0] 7288 (.const 8), .wipe [0] 0 (.const 2072), .wipe [0] 2072 (.const 520), .wipe [0] 2592 (.const 520), .wipe [0] 3112 (.const 1032), .wipe [0] 4144 (.const 520), .wipe [0] 4664 (.const 520), .wipe [0] 5184 (.const 520), .wipe [0] 5704 (.const 520), .wipe [0] 6224 (.const 520), .wipe [0] 6744 (.const 520), .wipe [0] 7296 (.const 2568), .free [0] (.const 13040)]]⟩,
   ⟨"chacha20", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"ecdsa_key_pair", 2872, .whole,
     [[.wipe [] 0 (.const 2872)]]⟩,
   ⟨"ecdsa_scalar", 80, .whole,
     [[.wipe [] 0 (.const 80)]]⟩,
   ⟨"ed25519", 304, .whole,
     [[.wipe [] 200 (.const 104), .wipe [] 0 (.const 200)]]⟩,
   ⟨"ed25519_seed", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"gcm_key_aes_128_gcm", 896, .whole,
     [[.wipe [] 0 (.const 896)]]⟩,
   ⟨"gcm_key_aes_192_gcm", 896, .whole,
     [[.wipe [] 0 (.const 896)]]⟩,
   ⟨"gcm_key_aes_256_gcm", 896, .whole,
     [[.wipe [] 0 (.const 896)]]⟩,
   ⟨"hkdf_prk", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"hkdf_salt", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"hmac", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"hmac_context", 384, .whole,
     [[.wipe [] 0 (.const 384)]]⟩,
   ⟨"hpke_exporter", 176, .whole,
     [[.wipe [] 0 (.const 176), .wipe [] 0 (.const 160)]]⟩,
   ⟨"hpke_private_key", 424, .whole,
     [[.wipe [] 0 (.const 424), .wipe [] 8 (.const 232)],
      [.box 256, .wipe [] 0 (.const 424), .wipe [] 8 (.const 232)],
      [.box 8, .wipe [] 0 (.const 424), .wipe [] 8 (.const 232)],
      [.box 8, .box 256, .wipe [] 0 (.const 424), .wipe [] 8 (.const 232)]]⟩,
   ⟨"hpke_private_key_bytes", 80, .whole,
     [[.wipe [] 0 (.const 80)]]⟩,
   ⟨"hpke_recipient", 1152, .whole,
     [[.wipe [] 0 (.const 1152), .wipe [] 0 (.const 960), .wipe [] 960 (.const 176), .wipe [] 960 (.const 160)]]⟩,
   ⟨"hpke_sender", 1152, .whole,
     [[.wipe [] 0 (.const 1152), .wipe [] 0 (.const 960), .wipe [] 960 (.const 176), .wipe [] 960 (.const 160)]]⟩,
   ⟨"kem_decapsulation_key_1024", 3256, .whole,
     [[.wipe [] 1568 (.const 72), .wipe [] 0 (.const 1568), .wipe [] 3240 (.const 8), .wipe [] 1640 (.const 1616)],
      [.wipe [] 1568 (.const 72), .wipe [] 0 (.const 1568), .wipe [] 3240 (.const 8), .wipe [3240] 8192 (.const 2048), .wipe [3240] 0 (.const 8192), .free [3240] (.const 10240), .wipe [] 1640 (.const 1616)]]⟩,
   ⟨"kem_decapsulation_key_512", 1720, .whole,
     [[.wipe [] 800 (.const 72), .wipe [] 0 (.const 800), .wipe [] 1704 (.const 8), .wipe [] 872 (.const 848)],
      [.wipe [] 800 (.const 72), .wipe [] 0 (.const 800), .wipe [] 1704 (.const 8), .wipe [1704] 2048 (.const 1024), .wipe [1704] 0 (.const 2048), .free [1704] (.const 3072), .wipe [] 872 (.const 848)]]⟩,
   ⟨"kem_decapsulation_key_768", 2488, .whole,
     [[.wipe [] 1184 (.const 72), .wipe [] 0 (.const 1184), .wipe [] 2472 (.const 8), .wipe [] 1256 (.const 1232)],
      [.wipe [] 1184 (.const 72), .wipe [] 0 (.const 1184), .wipe [] 2472 (.const 8), .wipe [2472] 0 (.const 1536), .wipe [2472] 1536 (.const 4608), .free [2472] (.const 6144), .wipe [] 1256 (.const 1232)]]⟩,
   ⟨"kem_decapsulation_key_bytes_1024", 3168, .whole,
     [[.wipe [] 0 (.const 3168)]]⟩,
   ⟨"kem_decapsulation_key_bytes_512", 1632, .whole,
     [[.wipe [] 0 (.const 1632)]]⟩,
   ⟨"kem_decapsulation_key_bytes_768", 2400, .whole,
     [[.wipe [] 0 (.const 2400)]]⟩,
   ⟨"kem_decapsulation_key_xwing", 3736, .whole,
     [[.wipe [] 1216 (.const 40), .wipe [] 0 (.const 1216), .wipe [] 32 (.const 1184), .wipe [] 3720 (.const 8), .wipe [] 1256 (.const 2480)],
      [.wipe [] 1216 (.const 40), .wipe [] 0 (.const 1216), .wipe [] 32 (.const 1184), .wipe [] 3720 (.const 8), .wipe [3720] 0 (.const 1536), .wipe [3720] 1536 (.const 4608), .free [3720] (.const 6144), .wipe [] 1256 (.const 2480)]]⟩,
   ⟨"kem_encapsulation_key_1024", 1616, .whole,
     [[.wipe [] 1600 (.const 8), .wipe [] 0 (.const 1616)],
      [.wipe [] 1600 (.const 8), .wipe [1600] 8192 (.const 2048), .wipe [1600] 0 (.const 8192), .free [1600] (.const 10240), .wipe [] 0 (.const 1616)]]⟩,
   ⟨"kem_encapsulation_key_512", 848, .whole,
     [[.wipe [] 832 (.const 8), .wipe [] 0 (.const 848)],
      [.wipe [] 832 (.const 8), .wipe [832] 2048 (.const 1024), .wipe [832] 0 (.const 2048), .free [832] (.const 3072), .wipe [] 0 (.const 848)]]⟩,
   ⟨"kem_encapsulation_key_768", 1232, .whole,
     [[.wipe [] 1216 (.const 8), .wipe [] 0 (.const 1232)],
      [.wipe [] 1216 (.const 8), .wipe [1216] 0 (.const 1536), .wipe [1216] 1536 (.const 4608), .free [1216] (.const 6144), .wipe [] 0 (.const 1232)]]⟩,
   ⟨"kem_encapsulation_key_xwing", 2480, .whole,
     [[.wipe [] 2464 (.const 8), .wipe [] 0 (.const 2480)],
      [.wipe [] 2464 (.const 8), .wipe [2464] 0 (.const 1536), .wipe [2464] 1536 (.const 4608), .free [2464] (.const 6144), .wipe [] 0 (.const 2480)]]⟩,
   ⟨"kem_seed_1024", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"kem_seed_512", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"kem_seed_768", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"kem_seed_xwing", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_1024", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_512", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_768", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_xwing", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"ml_dsa_key_pair_44", 4016, .whole,
     [[.release [1376] (.field [] 1384 8 10), .wipe [] 1376 (.const 8), .wipe [] 1392 (.const 4), .wipe [] 0 (.const 1400), .wipe [] 3960 (.const 8), .wipe [] 1400 (.const 2616)],
      [.release [1376] (.field [] 1384 8 10), .wipe [] 1376 (.const 8), .wipe [] 1392 (.const 4), .wipe [] 0 (.const 1400), .wipe [] 3960 (.const 8), .wipe [3960] 0 (.field [] 3968 8 10), .free [3960] (.field [] 3968 8 10), .wipe [] 1400 (.const 2616)],
      [.release [1376] (.field [] 1384 8 10), .wipe [] 1376 (.const 8), .wipe [] 1392 (.const 4), .wipe [] 0 (.const 1400), .wipe [] 3960 (.const 8), .wipe [3960] 0 (.field [] 3968 8 10), .wipe [] 1400 (.const 2616)],
      [.wipe [] 1376 (.const 8), .wipe [] 1392 (.const 4), .wipe [] 0 (.const 1400), .wipe [] 3960 (.const 8), .wipe [] 1400 (.const 2616)],
      [.wipe [] 1376 (.const 8), .wipe [] 1392 (.const 4), .wipe [] 0 (.const 1400), .wipe [] 3960 (.const 8), .wipe [3960] 0 (.field [] 3968 8 10), .free [3960] (.field [] 3968 8 10), .wipe [] 1400 (.const 2616)],
      [.wipe [] 1376 (.const 8), .wipe [] 1392 (.const 4), .wipe [] 0 (.const 1400), .wipe [] 3960 (.const 8), .wipe [3960] 0 (.field [] 3968 8 10), .wipe [] 1400 (.const 2616)]]⟩,
   ⟨"ml_dsa_key_pair_65", 6128, .whole,
     [[.release [2016] (.field [] 2024 8 10), .wipe [] 2016 (.const 8), .wipe [] 2032 (.const 4), .wipe [] 0 (.const 2040), .wipe [] 6072 (.const 8), .wipe [] 2040 (.const 4088)],
      [.release [2016] (.field [] 2024 8 10), .wipe [] 2016 (.const 8), .wipe [] 2032 (.const 4), .wipe [] 0 (.const 2040), .wipe [] 6072 (.const 8), .wipe [6072] 0 (.field [] 6080 8 10), .free [6072] (.field [] 6080 8 10), .wipe [] 2040 (.const 4088)],
      [.release [2016] (.field [] 2024 8 10), .wipe [] 2016 (.const 8), .wipe [] 2032 (.const 4), .wipe [] 0 (.const 2040), .wipe [] 6072 (.const 8), .wipe [6072] 0 (.field [] 6080 8 10), .wipe [] 2040 (.const 4088)],
      [.wipe [] 2016 (.const 8), .wipe [] 2032 (.const 4), .wipe [] 0 (.const 2040), .wipe [] 6072 (.const 8), .wipe [] 2040 (.const 4088)],
      [.wipe [] 2016 (.const 8), .wipe [] 2032 (.const 4), .wipe [] 0 (.const 2040), .wipe [] 6072 (.const 8), .wipe [6072] 0 (.field [] 6080 8 10), .free [6072] (.field [] 6080 8 10), .wipe [] 2040 (.const 4088)],
      [.wipe [] 2016 (.const 8), .wipe [] 2032 (.const 4), .wipe [] 0 (.const 2040), .wipe [] 6072 (.const 8), .wipe [6072] 0 (.field [] 6080 8 10), .wipe [] 2040 (.const 4088)]]⟩,
   ⟨"ml_dsa_key_pair_87", 7632, .whole,
     [[.release [2656] (.field [] 2664 8 10), .wipe [] 2656 (.const 8), .wipe [] 2672 (.const 4), .wipe [] 0 (.const 2680), .wipe [] 7576 (.const 8), .wipe [] 2680 (.const 4952)],
      [.release [2656] (.field [] 2664 8 10), .wipe [] 2656 (.const 8), .wipe [] 2672 (.const 4), .wipe [] 0 (.const 2680), .wipe [] 7576 (.const 8), .wipe [7576] 0 (.field [] 7584 8 10), .free [7576] (.field [] 7584 8 10), .wipe [] 2680 (.const 4952)],
      [.release [2656] (.field [] 2664 8 10), .wipe [] 2656 (.const 8), .wipe [] 2672 (.const 4), .wipe [] 0 (.const 2680), .wipe [] 7576 (.const 8), .wipe [7576] 0 (.field [] 7584 8 10), .wipe [] 2680 (.const 4952)],
      [.wipe [] 2656 (.const 8), .wipe [] 2672 (.const 4), .wipe [] 0 (.const 2680), .wipe [] 7576 (.const 8), .wipe [] 2680 (.const 4952)],
      [.wipe [] 2656 (.const 8), .wipe [] 2672 (.const 4), .wipe [] 0 (.const 2680), .wipe [] 7576 (.const 8), .wipe [7576] 0 (.field [] 7584 8 10), .free [7576] (.field [] 7584 8 10), .wipe [] 2680 (.const 4952)],
      [.wipe [] 2656 (.const 8), .wipe [] 2672 (.const 4), .wipe [] 0 (.const 2680), .wipe [] 7576 (.const 8), .wipe [7576] 0 (.field [] 7584 8 10), .wipe [] 2680 (.const 4952)]]⟩,
   ⟨"ml_dsa_seed", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"pbkdf2_secret", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"pkcs8", 16, .whole,
     [[.wipe [] 0 (.const 8), .wipe [] 0 (.const 16)],
      [.wipe [] 0 (.const 8), .wipe [0] 0 (.field [] 8 8 0), .free [0] (.field [] 8 8 0), .wipe [] 0 (.const 16)],
      [.wipe [] 0 (.const 8), .wipe [0] 0 (.field [] 8 8 0), .wipe [] 0 (.const 16)]]⟩,
   ⟨"private", 232, .whole,
     [[.wipe [] 0 (.const 232)]]⟩,
   ⟨"quic_header_protection_key_aes_128_gcm", 288, .whole,
    [[.wipe [] 0 (.const 288)]]⟩,
   ⟨"quic_header_protection_key_aes_256_gcm", 288, .whole,
    [[.wipe [] 0 (.const 288)]]⟩,
   ⟨"quic_header_protection_key_chacha20_poly1305", 32, .whole,
    [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"rsa_decrypting_key", 13040, .whole,
     [[.wipe [] 9864 (.const 3176), .wipe [] 7264 (.const 8), .wipe [] 7272 (.const 8), .wipe [] 7280 (.const 8), .wipe [] 7288 (.const 8), .wipe [] 0 (.const 2072), .wipe [] 2072 (.const 520), .wipe [] 2592 (.const 520), .wipe [] 3112 (.const 1032), .wipe [] 4144 (.const 520), .wipe [] 4664 (.const 520), .wipe [] 5184 (.const 520), .wipe [] 5704 (.const 520), .wipe [] 6224 (.const 520), .wipe [] 6744 (.const 520), .wipe [] 7296 (.const 2568)]]⟩,
   ⟨"rsa_key_pair", 13040, .whole,
     [[.wipe [] 9864 (.const 3176), .wipe [] 7264 (.const 8), .wipe [] 7272 (.const 8), .wipe [] 7280 (.const 8), .wipe [] 7288 (.const 8), .wipe [] 0 (.const 2072), .wipe [] 2072 (.const 520), .wipe [] 2592 (.const 520), .wipe [] 3112 (.const 1032), .wipe [] 4144 (.const 520), .wipe [] 4664 (.const 520), .wipe [] 5184 (.const 520), .wipe [] 5704 (.const 520), .wipe [] 6224 (.const 520), .wipe [] 6744 (.const 520), .wipe [] 7296 (.const 2568)]]⟩,
   ⟨"rsa_plaintext", 1032, .whole,
     [[.wipe [] 0 (.const 1032)]]⟩,
   ⟨"sec1", 336, .whole,
     [[.wipe [] 0 (.const 336)]]⟩,
   ⟨"secret", 67, .whole,
     [[.wipe [] 0 (.const 67)]]⟩]

def aarch64 : List Glue :=
  [⟨"aead_key_aes_128_gcm", 496, .whole,
     [[.wipe [] 0 (.const 496)]]⟩,
   ⟨"aead_key_aes_192_gcm", 496, .whole,
     [[.wipe [] 0 (.const 496)]]⟩,
   ⟨"aead_key_aes_256_gcm", 496, .whole,
     [[.wipe [] 0 (.const 496)]]⟩,
   ⟨"aead_key_chacha20_poly1305", 32, .whole,
    [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"aead_nonce_counter", 32, .whole,
    [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"aead_randomized_nonce_key", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"aead_sealer_aes_128_gcm", 72, .whole,
    [[.wipe [] 0 (.const 72)]]⟩,
   ⟨"aead_sealer_aes_192_gcm", 72, .whole,
    [[.wipe [] 0 (.const 72)]]⟩,
   ⟨"aead_sealer_aes_256_gcm", 72, .whole,
    [[.wipe [] 0 (.const 72)]]⟩,
   ⟨"aead_sealer_chacha20_poly1305", 184, .whole,
    [[.wipe [] 0 (.const 184)]]⟩,
   ⟨"aes", 272, .whole,
     [[.wipe [] 0 (.const 272)]]⟩,
   ⟨"aes_cbc_decrypting_key", 272, .whole,
     [[.wipe [] 0 (.const 272)]]⟩,
   ⟨"aes_cbc_encrypting_key", 272, .whole,
     [[.wipe [] 0 (.const 272)]]⟩,
   ⟨"aes_ctr", 272, .whole,
     [[.wipe [] 0 (.const 272)]]⟩,
   ⟨"cipher_aes_ctr_stream", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"cipher_cha_cha20_stream", 104, .whole,
     [[.wipe [] 0 (.const 104)]]⟩,
   ⟨"aes_kek", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"agreement_scalar", 80, .whole,
     [[.wipe [] 0 (.const 80)]]⟩,
   ⟨"box_decapsulation_key_ml_kem1024", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 1568 (.const 72), .wipe [0] 0 (.const 1568), .wipe [0] 3240 (.const 8), .wipe [0] 1640 (.const 1616), .free [0] (.const 3256)],
      [.wipe [] 0 (.const 8), .wipe [0] 1568 (.const 72), .wipe [0] 0 (.const 1568), .wipe [0] 3240 (.const 8), .wipe [0, 3240] 8192 (.const 2048), .wipe [0, 3240] 0 (.const 8192), .free [0, 3240] (.const 10240), .wipe [0] 1640 (.const 1616), .free [0] (.const 3256)]]⟩,
   ⟨"box_decapsulation_key_ml_kem512", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 800 (.const 72), .wipe [0] 0 (.const 800), .wipe [0] 1704 (.const 8), .wipe [0] 872 (.const 848), .free [0] (.const 1720)],
      [.wipe [] 0 (.const 8), .wipe [0] 800 (.const 72), .wipe [0] 0 (.const 800), .wipe [0] 1704 (.const 8), .wipe [0, 1704] 2048 (.const 1024), .wipe [0, 1704] 0 (.const 2048), .free [0, 1704] (.const 3072), .wipe [0] 872 (.const 848), .free [0] (.const 1720)]]⟩,
   ⟨"box_decapsulation_key_ml_kem768", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 1184 (.const 72), .wipe [0] 0 (.const 1184), .wipe [0] 2472 (.const 8), .wipe [0] 1256 (.const 1232), .free [0] (.const 2488)],
      [.wipe [] 0 (.const 8), .wipe [0] 1184 (.const 72), .wipe [0] 0 (.const 1184), .wipe [0] 2472 (.const 8), .wipe [0, 2472] 0 (.const 1536), .wipe [0, 2472] 1536 (.const 4608), .free [0, 2472] (.const 6144), .wipe [0] 1256 (.const 1232), .free [0] (.const 2488)]]⟩,
   ⟨"box_decapsulation_key_xwing", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 1216 (.const 40), .wipe [0] 0 (.const 1216), .wipe [0] 32 (.const 1184), .wipe [0] 3720 (.const 8), .wipe [0] 1256 (.const 2480), .free [0] (.const 3736)],
      [.wipe [] 0 (.const 8), .wipe [0] 1216 (.const 40), .wipe [0] 0 (.const 1216), .wipe [0] 32 (.const 1184), .wipe [0] 3720 (.const 8), .wipe [0, 3720] 0 (.const 1536), .wipe [0, 3720] 1536 (.const 4608), .free [0, 3720] (.const 6144), .wipe [0] 1256 (.const 2480), .free [0] (.const 3736)]]⟩,
   ⟨"box_encapsulation_key_ml_kem1024", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 1600 (.const 8), .wipe [0] 0 (.const 1616), .free [0] (.const 1616)],
      [.wipe [] 0 (.const 8), .wipe [0] 1600 (.const 8), .wipe [0, 1600] 8192 (.const 2048), .wipe [0, 1600] 0 (.const 8192), .free [0, 1600] (.const 10240), .wipe [0] 0 (.const 1616), .free [0] (.const 1616)]]⟩,
   ⟨"box_encapsulation_key_ml_kem512", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 832 (.const 8), .wipe [0] 0 (.const 848), .free [0] (.const 848)],
      [.wipe [] 0 (.const 8), .wipe [0] 832 (.const 8), .wipe [0, 832] 2048 (.const 1024), .wipe [0, 832] 0 (.const 2048), .free [0, 832] (.const 3072), .wipe [0] 0 (.const 848), .free [0] (.const 848)]]⟩,
   ⟨"box_encapsulation_key_ml_kem768", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 1216 (.const 8), .wipe [0] 0 (.const 1232), .free [0] (.const 1232)],
      [.wipe [] 0 (.const 8), .wipe [0] 1216 (.const 8), .wipe [0, 1216] 0 (.const 1536), .wipe [0, 1216] 1536 (.const 4608), .free [0, 1216] (.const 6144), .wipe [0] 0 (.const 1232), .free [0] (.const 1232)]]⟩,
   ⟨"box_encapsulation_key_xwing", 8, .box,
     [[.wipe [] 0 (.const 8)],
      [.wipe [] 0 (.const 8), .wipe [0] 2464 (.const 8), .wipe [0] 0 (.const 2480), .free [0] (.const 2480)],
      [.wipe [] 0 (.const 8), .wipe [0] 2464 (.const 8), .wipe [0, 2464] 0 (.const 1536), .wipe [0, 2464] 1536 (.const 4608), .free [0, 2464] (.const 6144), .wipe [0] 0 (.const 2480), .free [0] (.const 2480)]]⟩,
   ⟨"boxed_ml_dsa_44", 8, .block,
     [[.release [0, 1376] (.field [0] 1384 8 10), .wipe [0] 1376 (.const 8), .wipe [0] 1392 (.const 4), .wipe [0] 0 (.const 1400), .wipe [0] 3960 (.const 8), .wipe [0] 1400 (.const 2616), .free [0] (.const 4016)],
      [.release [0, 1376] (.field [0] 1384 8 10), .wipe [0] 1376 (.const 8), .wipe [0] 1392 (.const 4), .wipe [0] 0 (.const 1400), .wipe [0] 3960 (.const 8), .wipe [0, 3960] 0 (.field [0] 3968 8 10), .free [0, 3960] (.field [0] 3968 8 10), .wipe [0] 1400 (.const 2616), .free [0] (.const 4016)],
      [.release [0, 1376] (.field [0] 1384 8 10), .wipe [0] 1376 (.const 8), .wipe [0] 1392 (.const 4), .wipe [0] 0 (.const 1400), .wipe [0] 3960 (.const 8), .wipe [0, 3960] 0 (.field [0] 3968 8 10), .wipe [0] 1400 (.const 2616), .free [0] (.const 4016)],
      [.wipe [0] 1376 (.const 8), .wipe [0] 1392 (.const 4), .wipe [0] 0 (.const 1400), .wipe [0] 3960 (.const 8), .wipe [0] 1400 (.const 2616), .free [0] (.const 4016)],
      [.wipe [0] 1376 (.const 8), .wipe [0] 1392 (.const 4), .wipe [0] 0 (.const 1400), .wipe [0] 3960 (.const 8), .wipe [0, 3960] 0 (.field [0] 3968 8 10), .free [0, 3960] (.field [0] 3968 8 10), .wipe [0] 1400 (.const 2616), .free [0] (.const 4016)],
      [.wipe [0] 1376 (.const 8), .wipe [0] 1392 (.const 4), .wipe [0] 0 (.const 1400), .wipe [0] 3960 (.const 8), .wipe [0, 3960] 0 (.field [0] 3968 8 10), .wipe [0] 1400 (.const 2616), .free [0] (.const 4016)]]⟩,
   ⟨"boxed_ml_dsa_65", 8, .block,
     [[.release [0, 2016] (.field [0] 2024 8 10), .wipe [0] 2016 (.const 8), .wipe [0] 2032 (.const 4), .wipe [0] 0 (.const 2040), .wipe [0] 6072 (.const 8), .wipe [0] 2040 (.const 4088), .free [0] (.const 6128)],
      [.release [0, 2016] (.field [0] 2024 8 10), .wipe [0] 2016 (.const 8), .wipe [0] 2032 (.const 4), .wipe [0] 0 (.const 2040), .wipe [0] 6072 (.const 8), .wipe [0, 6072] 0 (.field [0] 6080 8 10), .free [0, 6072] (.field [0] 6080 8 10), .wipe [0] 2040 (.const 4088), .free [0] (.const 6128)],
      [.release [0, 2016] (.field [0] 2024 8 10), .wipe [0] 2016 (.const 8), .wipe [0] 2032 (.const 4), .wipe [0] 0 (.const 2040), .wipe [0] 6072 (.const 8), .wipe [0, 6072] 0 (.field [0] 6080 8 10), .wipe [0] 2040 (.const 4088), .free [0] (.const 6128)],
      [.wipe [0] 2016 (.const 8), .wipe [0] 2032 (.const 4), .wipe [0] 0 (.const 2040), .wipe [0] 6072 (.const 8), .wipe [0] 2040 (.const 4088), .free [0] (.const 6128)],
      [.wipe [0] 2016 (.const 8), .wipe [0] 2032 (.const 4), .wipe [0] 0 (.const 2040), .wipe [0] 6072 (.const 8), .wipe [0, 6072] 0 (.field [0] 6080 8 10), .free [0, 6072] (.field [0] 6080 8 10), .wipe [0] 2040 (.const 4088), .free [0] (.const 6128)],
      [.wipe [0] 2016 (.const 8), .wipe [0] 2032 (.const 4), .wipe [0] 0 (.const 2040), .wipe [0] 6072 (.const 8), .wipe [0, 6072] 0 (.field [0] 6080 8 10), .wipe [0] 2040 (.const 4088), .free [0] (.const 6128)]]⟩,
   ⟨"boxed_ml_dsa_87", 8, .block,
     [[.release [0, 2656] (.field [0] 2664 8 10), .wipe [0] 2656 (.const 8), .wipe [0] 2672 (.const 4), .wipe [0] 0 (.const 2680), .wipe [0] 7576 (.const 8), .wipe [0] 2680 (.const 4952), .free [0] (.const 7632)],
      [.release [0, 2656] (.field [0] 2664 8 10), .wipe [0] 2656 (.const 8), .wipe [0] 2672 (.const 4), .wipe [0] 0 (.const 2680), .wipe [0] 7576 (.const 8), .wipe [0, 7576] 0 (.field [0] 7584 8 10), .free [0, 7576] (.field [0] 7584 8 10), .wipe [0] 2680 (.const 4952), .free [0] (.const 7632)],
      [.release [0, 2656] (.field [0] 2664 8 10), .wipe [0] 2656 (.const 8), .wipe [0] 2672 (.const 4), .wipe [0] 0 (.const 2680), .wipe [0] 7576 (.const 8), .wipe [0, 7576] 0 (.field [0] 7584 8 10), .wipe [0] 2680 (.const 4952), .free [0] (.const 7632)],
      [.wipe [0] 2656 (.const 8), .wipe [0] 2672 (.const 4), .wipe [0] 0 (.const 2680), .wipe [0] 7576 (.const 8), .wipe [0] 2680 (.const 4952), .free [0] (.const 7632)],
      [.wipe [0] 2656 (.const 8), .wipe [0] 2672 (.const 4), .wipe [0] 0 (.const 2680), .wipe [0] 7576 (.const 8), .wipe [0, 7576] 0 (.field [0] 7584 8 10), .free [0, 7576] (.field [0] 7584 8 10), .wipe [0] 2680 (.const 4952), .free [0] (.const 7632)],
      [.wipe [0] 2656 (.const 8), .wipe [0] 2672 (.const 4), .wipe [0] 0 (.const 2680), .wipe [0] 7576 (.const 8), .wipe [0, 7576] 0 (.field [0] 7584 8 10), .wipe [0] 2680 (.const 4952), .free [0] (.const 7632)]]⟩,
   ⟨"boxed_rsa_key_pair", 8, .block,
     [[.wipe [0] 7296 (.const 3176), .wipe [0] 7264 (.const 8), .wipe [0] 7272 (.const 8), .wipe [0] 7280 (.const 8), .wipe [0] 7288 (.const 8), .wipe [0] 0 (.const 2072), .wipe [0] 2072 (.const 520), .wipe [0] 2592 (.const 520), .wipe [0] 3112 (.const 1032), .wipe [0] 4144 (.const 520), .wipe [0] 4664 (.const 520), .wipe [0] 5184 (.const 520), .wipe [0] 5704 (.const 520), .wipe [0] 6224 (.const 520), .wipe [0] 6744 (.const 520), .free [0] (.const 10472)]]⟩,
   ⟨"chacha20", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"ecdsa_key_pair", 2872, .whole,
     [[.wipe [] 0 (.const 2872)]]⟩,
   ⟨"ecdsa_scalar", 80, .whole,
     [[.wipe [] 0 (.const 80)]]⟩,
   ⟨"ed25519", 304, .whole,
     [[.wipe [] 200 (.const 104), .wipe [] 0 (.const 200)]]⟩,
   ⟨"ed25519_seed", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"gcm_key_aes_128_gcm", 512, .whole,
     [[.wipe [] 0 (.const 512)]]⟩,
   ⟨"gcm_key_aes_192_gcm", 512, .whole,
     [[.wipe [] 0 (.const 512)]]⟩,
   ⟨"gcm_key_aes_256_gcm", 512, .whole,
     [[.wipe [] 0 (.const 512)]]⟩,
   ⟨"hkdf_prk", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"hkdf_salt", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"hmac", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"hmac_context", 384, .whole,
     [[.wipe [] 0 (.const 384)]]⟩,
   ⟨"hpke_exporter", 176, .whole,
     [[.wipe [] 0 (.const 176), .wipe [] 0 (.const 160)]]⟩,
   ⟨"hpke_private_key", 424, .whole,
     [[.wipe [] 0 (.const 424), .wipe [] 8 (.const 232)],
      [.box 256, .wipe [] 0 (.const 424), .wipe [] 8 (.const 232)],
      [.box 8, .wipe [] 0 (.const 424), .wipe [] 8 (.const 232)],
      [.box 8, .box 256, .wipe [] 0 (.const 424), .wipe [] 8 (.const 232)]]⟩,
   ⟨"hpke_private_key_bytes", 80, .whole,
     [[.wipe [] 0 (.const 80)]]⟩,
   ⟨"hpke_recipient", 720, .whole,
     [[.wipe [] 0 (.const 720), .wipe [] 0 (.const 544), .wipe [] 544 (.const 176), .wipe [] 544 (.const 160)]]⟩,
   ⟨"hpke_sender", 720, .whole,
     [[.wipe [] 0 (.const 720), .wipe [] 0 (.const 544), .wipe [] 544 (.const 176), .wipe [] 544 (.const 160)]]⟩,
   ⟨"kem_decapsulation_key_1024", 3256, .whole,
     [[.wipe [] 1568 (.const 72), .wipe [] 0 (.const 1568), .wipe [] 3240 (.const 8), .wipe [] 1640 (.const 1616)],
      [.wipe [] 1568 (.const 72), .wipe [] 0 (.const 1568), .wipe [] 3240 (.const 8), .wipe [3240] 8192 (.const 2048), .wipe [3240] 0 (.const 8192), .free [3240] (.const 10240), .wipe [] 1640 (.const 1616)]]⟩,
   ⟨"kem_decapsulation_key_512", 1720, .whole,
     [[.wipe [] 800 (.const 72), .wipe [] 0 (.const 800), .wipe [] 1704 (.const 8), .wipe [] 872 (.const 848)],
      [.wipe [] 800 (.const 72), .wipe [] 0 (.const 800), .wipe [] 1704 (.const 8), .wipe [1704] 2048 (.const 1024), .wipe [1704] 0 (.const 2048), .free [1704] (.const 3072), .wipe [] 872 (.const 848)]]⟩,
   ⟨"kem_decapsulation_key_768", 2488, .whole,
     [[.wipe [] 1184 (.const 72), .wipe [] 0 (.const 1184), .wipe [] 2472 (.const 8), .wipe [] 1256 (.const 1232)],
      [.wipe [] 1184 (.const 72), .wipe [] 0 (.const 1184), .wipe [] 2472 (.const 8), .wipe [2472] 0 (.const 1536), .wipe [2472] 1536 (.const 4608), .free [2472] (.const 6144), .wipe [] 1256 (.const 1232)]]⟩,
   ⟨"kem_decapsulation_key_bytes_1024", 3168, .whole,
     [[.wipe [] 0 (.const 3168)]]⟩,
   ⟨"kem_decapsulation_key_bytes_512", 1632, .whole,
     [[.wipe [] 0 (.const 1632)]]⟩,
   ⟨"kem_decapsulation_key_bytes_768", 2400, .whole,
     [[.wipe [] 0 (.const 2400)]]⟩,
   ⟨"kem_decapsulation_key_xwing", 3736, .whole,
     [[.wipe [] 1216 (.const 40), .wipe [] 0 (.const 1216), .wipe [] 32 (.const 1184), .wipe [] 3720 (.const 8), .wipe [] 1256 (.const 2480)],
      [.wipe [] 1216 (.const 40), .wipe [] 0 (.const 1216), .wipe [] 32 (.const 1184), .wipe [] 3720 (.const 8), .wipe [3720] 0 (.const 1536), .wipe [3720] 1536 (.const 4608), .free [3720] (.const 6144), .wipe [] 1256 (.const 2480)]]⟩,
   ⟨"kem_encapsulation_key_1024", 1616, .whole,
     [[.wipe [] 1600 (.const 8), .wipe [] 0 (.const 1616)],
      [.wipe [] 1600 (.const 8), .wipe [1600] 8192 (.const 2048), .wipe [1600] 0 (.const 8192), .free [1600] (.const 10240), .wipe [] 0 (.const 1616)]]⟩,
   ⟨"kem_encapsulation_key_512", 848, .whole,
     [[.wipe [] 832 (.const 8), .wipe [] 0 (.const 848)],
      [.wipe [] 832 (.const 8), .wipe [832] 2048 (.const 1024), .wipe [832] 0 (.const 2048), .free [832] (.const 3072), .wipe [] 0 (.const 848)]]⟩,
   ⟨"kem_encapsulation_key_768", 1232, .whole,
     [[.wipe [] 1216 (.const 8), .wipe [] 0 (.const 1232)],
      [.wipe [] 1216 (.const 8), .wipe [1216] 0 (.const 1536), .wipe [1216] 1536 (.const 4608), .free [1216] (.const 6144), .wipe [] 0 (.const 1232)]]⟩,
   ⟨"kem_encapsulation_key_xwing", 2480, .whole,
     [[.wipe [] 2464 (.const 8), .wipe [] 0 (.const 2480)],
      [.wipe [] 2464 (.const 8), .wipe [2464] 0 (.const 1536), .wipe [2464] 1536 (.const 4608), .free [2464] (.const 6144), .wipe [] 0 (.const 2480)]]⟩,
   ⟨"kem_seed_1024", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"kem_seed_512", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"kem_seed_768", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"kem_seed_xwing", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_1024", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_512", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_768", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_xwing", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"ml_dsa_key_pair_44", 4016, .whole,
     [[.release [1376] (.field [] 1384 8 10), .wipe [] 1376 (.const 8), .wipe [] 1392 (.const 4), .wipe [] 0 (.const 1400), .wipe [] 3960 (.const 8), .wipe [] 1400 (.const 2616)],
      [.release [1376] (.field [] 1384 8 10), .wipe [] 1376 (.const 8), .wipe [] 1392 (.const 4), .wipe [] 0 (.const 1400), .wipe [] 3960 (.const 8), .wipe [3960] 0 (.field [] 3968 8 10), .free [3960] (.field [] 3968 8 10), .wipe [] 1400 (.const 2616)],
      [.release [1376] (.field [] 1384 8 10), .wipe [] 1376 (.const 8), .wipe [] 1392 (.const 4), .wipe [] 0 (.const 1400), .wipe [] 3960 (.const 8), .wipe [3960] 0 (.field [] 3968 8 10), .wipe [] 1400 (.const 2616)],
      [.wipe [] 1376 (.const 8), .wipe [] 1392 (.const 4), .wipe [] 0 (.const 1400), .wipe [] 3960 (.const 8), .wipe [] 1400 (.const 2616)],
      [.wipe [] 1376 (.const 8), .wipe [] 1392 (.const 4), .wipe [] 0 (.const 1400), .wipe [] 3960 (.const 8), .wipe [3960] 0 (.field [] 3968 8 10), .free [3960] (.field [] 3968 8 10), .wipe [] 1400 (.const 2616)],
      [.wipe [] 1376 (.const 8), .wipe [] 1392 (.const 4), .wipe [] 0 (.const 1400), .wipe [] 3960 (.const 8), .wipe [3960] 0 (.field [] 3968 8 10), .wipe [] 1400 (.const 2616)]]⟩,
   ⟨"ml_dsa_key_pair_65", 6128, .whole,
     [[.release [2016] (.field [] 2024 8 10), .wipe [] 2016 (.const 8), .wipe [] 2032 (.const 4), .wipe [] 0 (.const 2040), .wipe [] 6072 (.const 8), .wipe [] 2040 (.const 4088)],
      [.release [2016] (.field [] 2024 8 10), .wipe [] 2016 (.const 8), .wipe [] 2032 (.const 4), .wipe [] 0 (.const 2040), .wipe [] 6072 (.const 8), .wipe [6072] 0 (.field [] 6080 8 10), .free [6072] (.field [] 6080 8 10), .wipe [] 2040 (.const 4088)],
      [.release [2016] (.field [] 2024 8 10), .wipe [] 2016 (.const 8), .wipe [] 2032 (.const 4), .wipe [] 0 (.const 2040), .wipe [] 6072 (.const 8), .wipe [6072] 0 (.field [] 6080 8 10), .wipe [] 2040 (.const 4088)],
      [.wipe [] 2016 (.const 8), .wipe [] 2032 (.const 4), .wipe [] 0 (.const 2040), .wipe [] 6072 (.const 8), .wipe [] 2040 (.const 4088)],
      [.wipe [] 2016 (.const 8), .wipe [] 2032 (.const 4), .wipe [] 0 (.const 2040), .wipe [] 6072 (.const 8), .wipe [6072] 0 (.field [] 6080 8 10), .free [6072] (.field [] 6080 8 10), .wipe [] 2040 (.const 4088)],
      [.wipe [] 2016 (.const 8), .wipe [] 2032 (.const 4), .wipe [] 0 (.const 2040), .wipe [] 6072 (.const 8), .wipe [6072] 0 (.field [] 6080 8 10), .wipe [] 2040 (.const 4088)]]⟩,
   ⟨"ml_dsa_key_pair_87", 7632, .whole,
     [[.release [2656] (.field [] 2664 8 10), .wipe [] 2656 (.const 8), .wipe [] 2672 (.const 4), .wipe [] 0 (.const 2680), .wipe [] 7576 (.const 8), .wipe [] 2680 (.const 4952)],
      [.release [2656] (.field [] 2664 8 10), .wipe [] 2656 (.const 8), .wipe [] 2672 (.const 4), .wipe [] 0 (.const 2680), .wipe [] 7576 (.const 8), .wipe [7576] 0 (.field [] 7584 8 10), .free [7576] (.field [] 7584 8 10), .wipe [] 2680 (.const 4952)],
      [.release [2656] (.field [] 2664 8 10), .wipe [] 2656 (.const 8), .wipe [] 2672 (.const 4), .wipe [] 0 (.const 2680), .wipe [] 7576 (.const 8), .wipe [7576] 0 (.field [] 7584 8 10), .wipe [] 2680 (.const 4952)],
      [.wipe [] 2656 (.const 8), .wipe [] 2672 (.const 4), .wipe [] 0 (.const 2680), .wipe [] 7576 (.const 8), .wipe [] 2680 (.const 4952)],
      [.wipe [] 2656 (.const 8), .wipe [] 2672 (.const 4), .wipe [] 0 (.const 2680), .wipe [] 7576 (.const 8), .wipe [7576] 0 (.field [] 7584 8 10), .free [7576] (.field [] 7584 8 10), .wipe [] 2680 (.const 4952)],
      [.wipe [] 2656 (.const 8), .wipe [] 2672 (.const 4), .wipe [] 0 (.const 2680), .wipe [] 7576 (.const 8), .wipe [7576] 0 (.field [] 7584 8 10), .wipe [] 2680 (.const 4952)]]⟩,
   ⟨"ml_dsa_seed", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"pbkdf2_secret", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"pkcs8", 16, .whole,
     [[.wipe [] 0 (.const 8), .wipe [] 0 (.const 16)],
      [.wipe [] 0 (.const 8), .wipe [0] 0 (.field [] 8 8 0), .free [0] (.field [] 8 8 0), .wipe [] 0 (.const 16)],
      [.wipe [] 0 (.const 8), .wipe [0] 0 (.field [] 8 8 0), .wipe [] 0 (.const 16)]]⟩,
   ⟨"private", 232, .whole,
     [[.wipe [] 0 (.const 232)]]⟩,
   ⟨"quic_header_protection_key_aes_128_gcm", 272, .whole,
    [[.wipe [] 0 (.const 272)]]⟩,
   ⟨"quic_header_protection_key_aes_256_gcm", 272, .whole,
    [[.wipe [] 0 (.const 272)]]⟩,
   ⟨"quic_header_protection_key_chacha20_poly1305", 32, .whole,
    [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"rsa_decrypting_key", 10472, .whole,
     [[.wipe [] 7296 (.const 3176), .wipe [] 7264 (.const 8), .wipe [] 7272 (.const 8), .wipe [] 7280 (.const 8), .wipe [] 7288 (.const 8), .wipe [] 0 (.const 2072), .wipe [] 2072 (.const 520), .wipe [] 2592 (.const 520), .wipe [] 3112 (.const 1032), .wipe [] 4144 (.const 520), .wipe [] 4664 (.const 520), .wipe [] 5184 (.const 520), .wipe [] 5704 (.const 520), .wipe [] 6224 (.const 520), .wipe [] 6744 (.const 520)]]⟩,
   ⟨"rsa_key_pair", 10472, .whole,
     [[.wipe [] 7296 (.const 3176), .wipe [] 7264 (.const 8), .wipe [] 7272 (.const 8), .wipe [] 7280 (.const 8), .wipe [] 7288 (.const 8), .wipe [] 0 (.const 2072), .wipe [] 2072 (.const 520), .wipe [] 2592 (.const 520), .wipe [] 3112 (.const 1032), .wipe [] 4144 (.const 520), .wipe [] 4664 (.const 520), .wipe [] 5184 (.const 520), .wipe [] 5704 (.const 520), .wipe [] 6224 (.const 520), .wipe [] 6744 (.const 520)]]⟩,
   ⟨"rsa_plaintext", 1032, .whole,
     [[.wipe [] 0 (.const 1032)]]⟩,
   ⟨"sec1", 336, .whole,
     [[.wipe [] 0 (.const 336)]]⟩,
   ⟨"secret", 67, .whole,
     [[.wipe [] 0 (.const 67)]]⟩]

def x86_64Enums : List Enum :=
  [⟨"key_pair", 2880, 0, 8,
     [⟨"ecdsa_p256", 0, 0, 8, 2872, .whole⟩,
      ⟨"ecdsa_p384", 1, 1, 8, 2872, .whole⟩,
      ⟨"ecdsa_p521", 2, 2, 8, 2872, .whole⟩,
      ⟨"ed25519", 3, 3, 8, 304, .whole⟩,
      ⟨"rsa", 4, 4, 8, 8, .block⟩,
      ⟨"ml_dsa_44", 5, 5, 8, 8, .block⟩,
      ⟨"ml_dsa_65", 6, 6, 8, 8, .block⟩,
      ⟨"ml_dsa_87", 7, 7, 8, 8, .block⟩],
     [(0, 0, [.wipe [] 8 (.const 2872)]),
      (1, 1, [.wipe [] 8 (.const 2872)]),
      (2, 2, [.wipe [] 8 (.const 2872)]),
      (3, 3, [.wipe [] 208 (.const 104), .wipe [] 8 (.const 200)]),
      (4, 4, [.wipe [8] 9864 (.const 3176), .wipe [8] 7264 (.const 8), .wipe [8] 7272 (.const 8), .wipe [8] 7280 (.const 8), .wipe [8] 7288 (.const 8), .wipe [8] 0 (.const 2072), .wipe [8] 2072 (.const 520), .wipe [8] 2592 (.const 520), .wipe [8] 3112 (.const 1032), .wipe [8] 4144 (.const 520), .wipe [8] 4664 (.const 520), .wipe [8] 5184 (.const 520), .wipe [8] 5704 (.const 520), .wipe [8] 6224 (.const 520), .wipe [8] 6744 (.const 520), .wipe [8] 7296 (.const 2568), .free [8] (.const 13040)]),
      (5, 5, [.release [8, 1376] (.field [8] 1384 8 10), .wipe [8] 1376 (.const 8), .wipe [8] 1392 (.const 4), .wipe [8] 0 (.const 1400), .wipe [8] 3960 (.const 8), .wipe [8] 1400 (.const 2616), .free [8] (.const 4016)]),
      (5, 5, [.release [8, 1376] (.field [8] 1384 8 10), .wipe [8] 1376 (.const 8), .wipe [8] 1392 (.const 4), .wipe [8] 0 (.const 1400), .wipe [8] 3960 (.const 8), .wipe [8, 3960] 0 (.field [8] 3968 8 10), .free [8, 3960] (.field [8] 3968 8 10), .wipe [8] 1400 (.const 2616), .free [8] (.const 4016)]),
      (5, 5, [.release [8, 1376] (.field [8] 1384 8 10), .wipe [8] 1376 (.const 8), .wipe [8] 1392 (.const 4), .wipe [8] 0 (.const 1400), .wipe [8] 3960 (.const 8), .wipe [8, 3960] 0 (.field [8] 3968 8 10), .wipe [8] 1400 (.const 2616), .free [8] (.const 4016)]),
      (5, 5, [.wipe [8] 1376 (.const 8), .wipe [8] 1392 (.const 4), .wipe [8] 0 (.const 1400), .wipe [8] 3960 (.const 8), .wipe [8] 1400 (.const 2616), .free [8] (.const 4016)]),
      (5, 5, [.wipe [8] 1376 (.const 8), .wipe [8] 1392 (.const 4), .wipe [8] 0 (.const 1400), .wipe [8] 3960 (.const 8), .wipe [8, 3960] 0 (.field [8] 3968 8 10), .free [8, 3960] (.field [8] 3968 8 10), .wipe [8] 1400 (.const 2616), .free [8] (.const 4016)]),
      (5, 5, [.wipe [8] 1376 (.const 8), .wipe [8] 1392 (.const 4), .wipe [8] 0 (.const 1400), .wipe [8] 3960 (.const 8), .wipe [8, 3960] 0 (.field [8] 3968 8 10), .wipe [8] 1400 (.const 2616), .free [8] (.const 4016)]),
      (6, 6, [.release [8, 2016] (.field [8] 2024 8 10), .wipe [8] 2016 (.const 8), .wipe [8] 2032 (.const 4), .wipe [8] 0 (.const 2040), .wipe [8] 6072 (.const 8), .wipe [8] 2040 (.const 4088), .free [8] (.const 6128)]),
      (6, 6, [.release [8, 2016] (.field [8] 2024 8 10), .wipe [8] 2016 (.const 8), .wipe [8] 2032 (.const 4), .wipe [8] 0 (.const 2040), .wipe [8] 6072 (.const 8), .wipe [8, 6072] 0 (.field [8] 6080 8 10), .free [8, 6072] (.field [8] 6080 8 10), .wipe [8] 2040 (.const 4088), .free [8] (.const 6128)]),
      (6, 6, [.release [8, 2016] (.field [8] 2024 8 10), .wipe [8] 2016 (.const 8), .wipe [8] 2032 (.const 4), .wipe [8] 0 (.const 2040), .wipe [8] 6072 (.const 8), .wipe [8, 6072] 0 (.field [8] 6080 8 10), .wipe [8] 2040 (.const 4088), .free [8] (.const 6128)]),
      (6, 6, [.wipe [8] 2016 (.const 8), .wipe [8] 2032 (.const 4), .wipe [8] 0 (.const 2040), .wipe [8] 6072 (.const 8), .wipe [8] 2040 (.const 4088), .free [8] (.const 6128)]),
      (6, 6, [.wipe [8] 2016 (.const 8), .wipe [8] 2032 (.const 4), .wipe [8] 0 (.const 2040), .wipe [8] 6072 (.const 8), .wipe [8, 6072] 0 (.field [8] 6080 8 10), .free [8, 6072] (.field [8] 6080 8 10), .wipe [8] 2040 (.const 4088), .free [8] (.const 6128)]),
      (6, 6, [.wipe [8] 2016 (.const 8), .wipe [8] 2032 (.const 4), .wipe [8] 0 (.const 2040), .wipe [8] 6072 (.const 8), .wipe [8, 6072] 0 (.field [8] 6080 8 10), .wipe [8] 2040 (.const 4088), .free [8] (.const 6128)]),
      (7, 7, [.release [8, 2656] (.field [8] 2664 8 10), .wipe [8] 2656 (.const 8), .wipe [8] 2672 (.const 4), .wipe [8] 0 (.const 2680), .wipe [8] 7576 (.const 8), .wipe [8] 2680 (.const 4952), .free [8] (.const 7632)]),
      (7, 7, [.release [8, 2656] (.field [8] 2664 8 10), .wipe [8] 2656 (.const 8), .wipe [8] 2672 (.const 4), .wipe [8] 0 (.const 2680), .wipe [8] 7576 (.const 8), .wipe [8, 7576] 0 (.field [8] 7584 8 10), .free [8, 7576] (.field [8] 7584 8 10), .wipe [8] 2680 (.const 4952), .free [8] (.const 7632)]),
      (7, 7, [.release [8, 2656] (.field [8] 2664 8 10), .wipe [8] 2656 (.const 8), .wipe [8] 2672 (.const 4), .wipe [8] 0 (.const 2680), .wipe [8] 7576 (.const 8), .wipe [8, 7576] 0 (.field [8] 7584 8 10), .wipe [8] 2680 (.const 4952), .free [8] (.const 7632)]),
      (7, 7, [.wipe [8] 2656 (.const 8), .wipe [8] 2672 (.const 4), .wipe [8] 0 (.const 2680), .wipe [8] 7576 (.const 8), .wipe [8] 2680 (.const 4952), .free [8] (.const 7632)]),
      (7, 7, [.wipe [8] 2656 (.const 8), .wipe [8] 2672 (.const 4), .wipe [8] 0 (.const 2680), .wipe [8] 7576 (.const 8), .wipe [8, 7576] 0 (.field [8] 7584 8 10), .free [8, 7576] (.field [8] 7584 8 10), .wipe [8] 2680 (.const 4952), .free [8] (.const 7632)]),
      (7, 7, [.wipe [8] 2656 (.const 8), .wipe [8] 2672 (.const 4), .wipe [8] 0 (.const 2680), .wipe [8] 7576 (.const 8), .wipe [8, 7576] 0 (.field [8] 7584 8 10), .wipe [8] 2680 (.const 4952), .free [8] (.const 7632)])]⟩]

def aarch64Enums : List Enum :=
  [⟨"key_pair", 2880, 0, 8,
     [⟨"ecdsa_p256", 0, 0, 8, 2872, .whole⟩,
      ⟨"ecdsa_p384", 1, 1, 8, 2872, .whole⟩,
      ⟨"ecdsa_p521", 2, 2, 8, 2872, .whole⟩,
      ⟨"ed25519", 3, 3, 8, 304, .whole⟩,
      ⟨"rsa", 4, 4, 8, 8, .block⟩,
      ⟨"ml_dsa_44", 5, 5, 8, 8, .block⟩,
      ⟨"ml_dsa_65", 6, 6, 8, 8, .block⟩,
      ⟨"ml_dsa_87", 7, 7, 8, 8, .block⟩],
     [(0, 0, [.wipe [] 8 (.const 2872)]),
      (1, 1, [.wipe [] 8 (.const 2872)]),
      (2, 2, [.wipe [] 8 (.const 2872)]),
      (3, 3, [.wipe [] 208 (.const 104), .wipe [] 8 (.const 200)]),
      (4, 4, [.wipe [8] 7296 (.const 3176), .wipe [8] 7264 (.const 8), .wipe [8] 7272 (.const 8), .wipe [8] 7280 (.const 8), .wipe [8] 7288 (.const 8), .wipe [8] 0 (.const 2072), .wipe [8] 2072 (.const 520), .wipe [8] 2592 (.const 520), .wipe [8] 3112 (.const 1032), .wipe [8] 4144 (.const 520), .wipe [8] 4664 (.const 520), .wipe [8] 5184 (.const 520), .wipe [8] 5704 (.const 520), .wipe [8] 6224 (.const 520), .wipe [8] 6744 (.const 520), .free [8] (.const 10472)]),
      (5, 5, [.release [8, 1376] (.field [8] 1384 8 10), .wipe [8] 1376 (.const 8), .wipe [8] 1392 (.const 4), .wipe [8] 0 (.const 1400), .wipe [8] 3960 (.const 8), .wipe [8] 1400 (.const 2616), .free [8] (.const 4016)]),
      (5, 5, [.release [8, 1376] (.field [8] 1384 8 10), .wipe [8] 1376 (.const 8), .wipe [8] 1392 (.const 4), .wipe [8] 0 (.const 1400), .wipe [8] 3960 (.const 8), .wipe [8, 3960] 0 (.field [8] 3968 8 10), .free [8, 3960] (.field [8] 3968 8 10), .wipe [8] 1400 (.const 2616), .free [8] (.const 4016)]),
      (5, 5, [.release [8, 1376] (.field [8] 1384 8 10), .wipe [8] 1376 (.const 8), .wipe [8] 1392 (.const 4), .wipe [8] 0 (.const 1400), .wipe [8] 3960 (.const 8), .wipe [8, 3960] 0 (.field [8] 3968 8 10), .wipe [8] 1400 (.const 2616), .free [8] (.const 4016)]),
      (5, 5, [.wipe [8] 1376 (.const 8), .wipe [8] 1392 (.const 4), .wipe [8] 0 (.const 1400), .wipe [8] 3960 (.const 8), .wipe [8] 1400 (.const 2616), .free [8] (.const 4016)]),
      (5, 5, [.wipe [8] 1376 (.const 8), .wipe [8] 1392 (.const 4), .wipe [8] 0 (.const 1400), .wipe [8] 3960 (.const 8), .wipe [8, 3960] 0 (.field [8] 3968 8 10), .free [8, 3960] (.field [8] 3968 8 10), .wipe [8] 1400 (.const 2616), .free [8] (.const 4016)]),
      (5, 5, [.wipe [8] 1376 (.const 8), .wipe [8] 1392 (.const 4), .wipe [8] 0 (.const 1400), .wipe [8] 3960 (.const 8), .wipe [8, 3960] 0 (.field [8] 3968 8 10), .wipe [8] 1400 (.const 2616), .free [8] (.const 4016)]),
      (6, 6, [.release [8, 2016] (.field [8] 2024 8 10), .wipe [8] 2016 (.const 8), .wipe [8] 2032 (.const 4), .wipe [8] 0 (.const 2040), .wipe [8] 6072 (.const 8), .wipe [8] 2040 (.const 4088), .free [8] (.const 6128)]),
      (6, 6, [.release [8, 2016] (.field [8] 2024 8 10), .wipe [8] 2016 (.const 8), .wipe [8] 2032 (.const 4), .wipe [8] 0 (.const 2040), .wipe [8] 6072 (.const 8), .wipe [8, 6072] 0 (.field [8] 6080 8 10), .free [8, 6072] (.field [8] 6080 8 10), .wipe [8] 2040 (.const 4088), .free [8] (.const 6128)]),
      (6, 6, [.release [8, 2016] (.field [8] 2024 8 10), .wipe [8] 2016 (.const 8), .wipe [8] 2032 (.const 4), .wipe [8] 0 (.const 2040), .wipe [8] 6072 (.const 8), .wipe [8, 6072] 0 (.field [8] 6080 8 10), .wipe [8] 2040 (.const 4088), .free [8] (.const 6128)]),
      (6, 6, [.wipe [8] 2016 (.const 8), .wipe [8] 2032 (.const 4), .wipe [8] 0 (.const 2040), .wipe [8] 6072 (.const 8), .wipe [8] 2040 (.const 4088), .free [8] (.const 6128)]),
      (6, 6, [.wipe [8] 2016 (.const 8), .wipe [8] 2032 (.const 4), .wipe [8] 0 (.const 2040), .wipe [8] 6072 (.const 8), .wipe [8, 6072] 0 (.field [8] 6080 8 10), .free [8, 6072] (.field [8] 6080 8 10), .wipe [8] 2040 (.const 4088), .free [8] (.const 6128)]),
      (6, 6, [.wipe [8] 2016 (.const 8), .wipe [8] 2032 (.const 4), .wipe [8] 0 (.const 2040), .wipe [8] 6072 (.const 8), .wipe [8, 6072] 0 (.field [8] 6080 8 10), .wipe [8] 2040 (.const 4088), .free [8] (.const 6128)]),
      (7, 7, [.release [8, 2656] (.field [8] 2664 8 10), .wipe [8] 2656 (.const 8), .wipe [8] 2672 (.const 4), .wipe [8] 0 (.const 2680), .wipe [8] 7576 (.const 8), .wipe [8] 2680 (.const 4952), .free [8] (.const 7632)]),
      (7, 7, [.release [8, 2656] (.field [8] 2664 8 10), .wipe [8] 2656 (.const 8), .wipe [8] 2672 (.const 4), .wipe [8] 0 (.const 2680), .wipe [8] 7576 (.const 8), .wipe [8, 7576] 0 (.field [8] 7584 8 10), .free [8, 7576] (.field [8] 7584 8 10), .wipe [8] 2680 (.const 4952), .free [8] (.const 7632)]),
      (7, 7, [.release [8, 2656] (.field [8] 2664 8 10), .wipe [8] 2656 (.const 8), .wipe [8] 2672 (.const 4), .wipe [8] 0 (.const 2680), .wipe [8] 7576 (.const 8), .wipe [8, 7576] 0 (.field [8] 7584 8 10), .wipe [8] 2680 (.const 4952), .free [8] (.const 7632)]),
      (7, 7, [.wipe [8] 2656 (.const 8), .wipe [8] 2672 (.const 4), .wipe [8] 0 (.const 2680), .wipe [8] 7576 (.const 8), .wipe [8] 2680 (.const 4952), .free [8] (.const 7632)]),
      (7, 7, [.wipe [8] 2656 (.const 8), .wipe [8] 2672 (.const 4), .wipe [8] 0 (.const 2680), .wipe [8] 7576 (.const 8), .wipe [8, 7576] 0 (.field [8] 7584 8 10), .free [8, 7576] (.field [8] 7584 8 10), .wipe [8] 2680 (.const 4952), .free [8] (.const 7632)]),
      (7, 7, [.wipe [8] 2656 (.const 8), .wipe [8] 2672 (.const 4), .wipe [8] 0 (.const 2680), .wipe [8] 7576 (.const 8), .wipe [8, 7576] 0 (.field [8] 7584 8 10), .wipe [8] 2680 (.const 4952), .free [8] (.const 7632)])]⟩]

theorem x86_64_ok : x86_64.all Glue.ok = true := by decide +kernel
theorem aarch64_ok : aarch64.all Glue.ok = true := by decide +kernel
theorem x86_64_enums_ok : x86_64Enums.all Enum.ok = true := by decide +kernel
theorem aarch64_enums_ok : aarch64Enums.all Enum.ok = true := by decide +kernel

end Rind.Drop
