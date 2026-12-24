module
public import Rind.Aarch64.VgCallLayout
public import Rind.Aarch64.VgImage
public import Rind.Aarch64.RindPlacement
@[expose] public section

/-!
# VG programs placed by their listing

An image that holds the words and relocations `listing` gives a function holds
the structured program VG's proofs are about, branch by branch. The induction
covers every program `lower` accepts, so a routine only has to show that its
listing exists and that Arm's Sail model covers its instructions.
-/

namespace ArmPilot.Routine.Linked.Emission
open VG VG.AArch64
open Rind.AArch64 (Reloc nopWord branchWord jumpWord layoutBlock layoutInstr)

variable {im : Image} {tables : Tables} {o : Object} {p : Addr}

/-! ## Blocks, one instruction at a time -/

/-- The words and relocations of one instruction at word `i`. -/
def one (i : Nat) (ins : Instr) : Option (List Nat × List Reloc) := layoutInstr i ([], []) (.vg ins)

/-- `layoutBlock` without its accumulator, which costs the kernel one pass and not the square. -/
def emit : List Instr → Nat → Option (List Nat × List Reloc)
  | [], _ => some ([], [])
  | ins :: is, i => do
    let (w, r) ← one i ins
    let (ws, rs) ← emit is (i + w.length)
    return (w ++ ws, r ++ rs)

theorem layoutInstr_acc (i : Nat) (ws : List Nat) (rs : List Reloc) (ins : Instr) :
    layoutInstr i (ws, rs) (.vg ins) = (one (i + ws.length) ins).map fun (w, r) => (ws ++ w, rs ++ r) := by
  cases ins <;> simp [one, layoutInstr, Rind.AArch64.address, Function.comp_def]

theorem layoutBlock_eq (is : List Instr) (i : Nat) : layoutBlock (is.map .vg) i = emit is i := by
  suffices ∀ (ws : List Nat) (rs : List Reloc), (is.map Rind.AArch64.Instr.vg).foldlM (layoutInstr i) (ws, rs) =
      (emit is (i + ws.length)).map fun (w, r) => (ws ++ w, rs ++ r) by
    simpa [layoutBlock] using this [] []
  induction is with
  | nil => simp [emit]
  | cons ins is ih =>
    intro ws rs
    rw [List.map_cons, List.foldlM_cons, layoutInstr_acc, emit]
    cases one (i + ws.length) ins with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ih, List.length_append, Nat.add_assoc]
      cases emit is (i + (ws.length + x.1.length)) <;> simp

/-! ## Relocations stay in their fragment -/

/-- Every relocation is at one of `h` words from `i` or `c` words from `k`. -/
def Within (rs : List Reloc) (i h k c : Nat) : Prop :=
  ∀ r ∈ rs, ∃ n, r.off = 4 * n ∧ (i ≤ n ∧ n < i + h ∨ k ≤ n ∧ n < k + c)

theorem one_within {i ins w r} (h : one i ins = some (w, r)) : Within r i w.length 0 0 := by
  cases ins
  case adrSym d sym =>
    simp only [one, layoutInstr, Rind.AArch64.address, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro r hr
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨i, by simp, .inl (by simp)⟩
    · exact ⟨i + 1, by simp; omega, .inl (by simp)⟩
  case align k =>
    simp only [one, layoutInstr] at h
    split at h <;> cases h
    simp [Within]
  all_goals
    simp only [one, layoutInstr, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, rfl⟩ := h
    simp [Within]

theorem emit_within {is i ws rs} (h : emit is i = some (ws, rs)) : Within rs i ws.length 0 0 := by
  induction is generalizing i ws rs with
  | nil => cases h; simp [Within]
  | cons ins is ih =>
    simp only [emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨w, r, first, ws', rs', rest, rfl, rfl⟩ := h
    intro x hx
    rw [List.length_append]
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨n, e, h⟩ := one_within first x hx
      exact ⟨n, e, by omega⟩
    · obtain ⟨n, e, h⟩ := ih rest x hx
      exact ⟨n, e, by omega⟩

/-! ## Words read back from the image -/

/-- `ws` from word `i` on, each with the relocation `rs` gives its offset. -/
def Holds (S : Nat → Option (Nat × Option Reloc)) (rs : List Reloc) (i : Nat) (ws : List Nat) : Prop :=
  ∀ j w, ws[j]? = some w → S (i + j) = some (w, rs.find? (·.off == 4 * (i + j)))

theorem Within.apart {rs : List Reloc} {i h k c n : Nat} (within : Within rs i h k c)
    (out : ¬ (i ≤ n ∧ n < i + h) ∧ ¬ (k ≤ n ∧ n < k + c)) : ∀ r ∈ rs, r.off ≠ 4 * n := by
  intro r hr e
  obtain ⟨m, e', h⟩ := within r hr
  omega

theorem find_left {a b : List Reloc} {n : Nat} (h : ∀ r ∈ b, r.off ≠ 4 * n) :
    (a ++ b).find? (·.off == 4 * n) = a.find? (·.off == 4 * n) := by
  have none : b.find? (·.off == 4 * n) = none := List.find?_eq_none.mpr (by simpa using h)
  rw [List.find?_append, none, Option.or_none]

theorem find_right {a b : List Reloc} {n : Nat} (h : ∀ r ∈ a, r.off ≠ 4 * n) :
    (a ++ b).find? (·.off == 4 * n) = b.find? (·.off == 4 * n) := by
  have none : a.find? (·.off == 4 * n) = none := List.find?_eq_none.mpr (by simpa using h)
  rw [List.find?_append, none, Option.none_or]

variable {S : Nat → Option (Nat × Option Reloc)} {rs rs' : List Reloc} {ws ws' : List Nat} {i i' : Nat}

/-- Part of a run of words, with the relocations that fall in it. -/
theorem Holds.part (h : Holds S rs i ws) (d : Nat) (at' : i' = i + d)
    (words : ∀ j w, ws'[j]? = some w → ws[d + j]? = some w)
    (same : ∀ n, i' ≤ n → n < i' + ws'.length → rs.find? (·.off == 4 * n) = rs'.find? (·.off == 4 * n)) :
    Holds S rs' i' ws' := by
  intro j w hw
  have hj := (List.getElem?_eq_some_iff.mp hw).1
  have := h _ _ (words j w hw)
  rw [show i + (d + j) = i' + j by omega, same (i' + j) (by omega) (by omega)] at this
  exact this

theorem Holds.fetch (h : Holds (site o) rs i ws) (loaded : LinkedCode im o p) {j w : Nat}
    (at' : ws[j]? = some w) (plain : ∀ r ∈ rs, r.off ≠ 4 * (i + j)) :
    im.fetch (wordPc p (i + j)) = some (.ofNat 32 w) :=
  loaded.plain _ _ (by rw [h j w at', List.find?_eq_none.mpr (by simpa using plain)])

theorem Holds.at (h : Holds (site o) rs i ws) (loaded : LinkedCode im o p) {j : Nat} {w : BitVec 32} {ins : Instr}
    (enc : ins.encode = some [w.toNat]) (at' : ws[j]? = some w.toNat) (plain : ∀ r ∈ rs, r.off ≠ 4 * (i + j)) :
    At im (wordPc p (i + j)) ins :=
  ⟨w, enc, by rw [h.fetch loaded at' plain, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

/-! ## Straight-line code -/

/-- The word after a block at word `i`, if Arm's Sail model covers each instruction. -/
def span : List Instr → Nat → Option Nat
  | [], i => some i
  | ins :: is, i => match ins with
    | .align a => if 4 ≤ a ∧ a ≤ 6 then span is (i + alignment i a) else none
    | .adrSym .. => span is (i + 2)
    | .ldrTbl sz t n off sym ws => if Legal (.ldrTbl sz t n off sym ws) then span is (i + 1) else none
    | .ldrqTbl t n off sym ws => if Legal (.ldrqTbl t n off sym ws) then span is (i + 1) else none
    | x => if covered x ∧ Legal x then span is (i + 1) else none

theorem one_plain {i : Nat} {ins : Instr} {w : Nat} (enc : ins.encode = some [w])
    (adr : ∀ d n, ins ≠ .adrSym d n) (al : ∀ k, ins ≠ .align k) : one i ins = some ([w], []) := by
  unfold one layoutInstr
  dsimp only
  split
  · next h => cases h; exact (adr _ _ rfl).elim
  · next h => cases h
  · next h => cases h; exact (al _ rfl).elim
  · change (ins.encode.map _) = _
    rw [enc]; rfl

/-- What `span` proves of a block, wherever its words are held. -/
def Spanned (is : List Instr) (i j : Nat) : Prop :=
  ∃ ws rs, emit is i = some (ws, rs) ∧ j = i + ws.length ∧
    ∀ {im : Image} {tables : Tables} {o : Object} {p : Addr}, LinkedCode im o p → Holds (site o) rs i ws →
      (∀ t ∈ is.flatMap printer.tables, tables t.1 t.2) → Words im tables is (wordPc p i) (wordPc p j)

/-- One plain word before a block. -/
theorem Spanned.cons {ins : Instr} {is : List Instr} {i j : Nat} {w : BitVec 32} (rest : Spanned is (i + 1) j)
    (enc : ins.encode = some [w.toNat]) (adr : ∀ d n, ins ≠ .adrSym d n) (al : ∀ k, ins ≠ .align k)
    (go : ∀ {im : Image} {tables : Tables} {p r}, At im p ins → (∀ t ∈ printer.tables ins, tables t.1 t.2) →
      Words im tables is (p + 4) r → Words im tables (ins :: is) p r) : Spanned (ins :: is) i j := by
  obtain ⟨ws, rs, code, len, place⟩ := rest
  have within := emit_within code
  refine ⟨w.toNat :: ws, rs, by simp [emit, one_plain enc adr al, code], by simp; omega, ?_⟩
  intro im tables o p loaded held present
  rw [List.flatMap_cons] at present
  refine go (held.at loaded (j := 0) enc rfl (within.apart (by omega))) (fun t ht => present t (List.mem_append_left _ ht))
    (place loaded ?_ fun t ht => present t (List.mem_append_right _ ht))
  exact held.part 1 rfl (fun j v hv => by rw [Nat.add_comm]; exact hv) fun _ _ _ => rfl

theorem spanned {is : List Instr} {i j : Nat} (ok : span is i = some j) : Spanned is i j := by
  induction is generalizing i with
  | nil =>
    cases ok
    exact ⟨[], [], rfl, rfl, fun _ _ _ => .nil _⟩
  | cons ins is ih =>
    unfold span at ok
    split at ok
    · next a =>
      split at ok <;> try contradiction
      next legal =>
      obtain ⟨ws, rs, code, len, place⟩ := ih ok
      have within := emit_within code
      refine ⟨List.replicate (alignment i a) nopWord ++ ws, rs, ?_, by simp; omega, ?_⟩
      · have : one i (.align a) = some (List.replicate (alignment i a) nopWord, []) := by
          simp [one, layoutInstr, legal, alignment]
        simp [emit, this, code]
      intro im tables o p loaded held present
      have pad : ∀ n m, m + n = alignment i a →
          ∃ pcs, Padding im (wordPc p (i + m)) n (wordPc p (i + alignment i a)) pcs := by
        intro n
        induction n with
        | zero => intro m e; rw [show m = alignment i a by omega]; exact ⟨_, .nil _⟩
        | succ n ih =>
          intro m e
          obtain ⟨_, rest⟩ := ih (m + 1) (by omega)
          refine ⟨_, .cons ?_ rest⟩
          exact held.fetch loaded (w := nopWord) (by simp [List.getElem?_append, show m < alignment i a by omega])
            (within.apart (by omega))
      obtain ⟨_, pad⟩ := pad (alignment i a) 0 (by omega)
      refine .align legal pad (place loaded (held.part (alignment i a) rfl (fun j v hv => ?_) fun _ _ _ => rfl) present)
      simpa [List.getElem?_append] using hv
    · next d sym =>
      obtain ⟨ws, rs, code, len, place⟩ := ih ok
      have within := emit_within code
      have first : one i (.adrSym d sym) = some ([0x90000000 ||| d.index, 0x91000000 ||| d.index <<< 5 ||| d.index],
          [⟨4 * i, "R_AARCH64_ADR_PREL_PG_HI21", sym, 0⟩, ⟨4 * i + 4, "R_AARCH64_ADD_ABS_LO12_NC", sym, 0⟩]) := by
        simp [one, layoutInstr, Rind.AArch64.address]
      refine ⟨_, _, by simp only [emit, first, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
        code, Option.bind_eq_bind, Option.bind_some]; rfl, by simp; omega, ?_⟩
      intro im tables o p loaded held present
      obtain ⟨_, _, words, hi, lo⟩ := loaded.address i d sym 0
        ⟨by have := held 0 _ rfl; simpa using this, by
          have := held 1 _ rfl
          rw [this]
          simp [Nat.mul_add]⟩
      rw [BitVec.add_zero] at words
      refine .address words hi lo ?_
      have rest := place loaded (held.part 2 rfl (fun j v hv => by rw [Nat.add_comm]; exact hv) fun n lo hi => ?_) present
      · simp only [wordPc, BitVec.add_assoc] at rest
        exact rest
      · exact find_right (a := [_, _]) (by simp; omega)
    · next sz t n off sym ws =>
      split at ok <;> try contradiction
      next legal =>
      obtain ⟨_, enc, _⟩ := scalar_table sz t n off sym ws legal
      exact (ih ok).cons enc (by simp) (by simp) fun a present rest => .scalar legal (present (sym, ws) (by simp [printer])) a rest
    · next t n off sym ws =>
      split at ok <;> try contradiction
      next legal =>
      obtain ⟨_, enc, _⟩ := quad_table t n off sym ws legal
      exact (ih ok).cons enc (by simp) (by simp) fun a present rest => .quad legal (present (sym, ws) (by simp [printer])) a rest
    · next al adr _ _ =>
      split at ok <;> try contradiction
      next legal =>
      obtain ⟨_, enc, _⟩ := (pilot ins legal.1 legal.2).1
      exact (ih ok).cons enc (fun d n e => adr d n e) (fun k e => al k e) fun a _ rest => .word legal.1 legal.2 a rest

/-! ## Structured code -/

/-- Only the first arm of an indirect call is printed, so the others must be calls through the same register. -/
def alternative (reg : Reg) : Prog isa → Bool
  | .icall (.blr other) .. => reg == other
  | _ => false

/-- The words after the hot code at `i` and the cold code at `k`, if Arm's
Sail model covers every instruction and every branch reaches. `placed` proves
that `lower` succeeds wherever this does, at a fraction of its cost. -/
def place : Prog isa → Nat → Nat → Option (Nat × Nat)
  | .block is, i, k => (span is i).map (·, k)
  | .seq a b, i, k => (place a i k).bind fun (j, t) => place b j t
  | .loop a _, i, k => (place a i k).bind fun (j, t) =>
    if -2^18 ≤ (i : Int) - j ∧ (i : Int) - j < 2^18 then some (j + 1, t) else none
  | .ite _ (.seq (.seq (.block []) (.block [])) x) y, i, k => (place y (i + 1) k).bind fun (j, t) =>
    (place x t (hotEnd t x + 1)).bind fun (stop, u) =>
      if stop = hotEnd t x ∧ (-2^18 ≤ (t : Int) - i ∧ (t : Int) - i < 2^18) ∧
        -2^25 ≤ (j : Int) - stop ∧ (j : Int) - stop < 2^25 then some (j, u) else none
  | .ite _ (.block []) y, i, k => (place y (i + 1) k).bind fun (j, t) =>
    if -2^18 ≤ (j : Int) - i ∧ (j : Int) - i < 2^18 then some (j, t) else none
  | .ite _ x y, i, k => (place y (i + 1) k).bind fun (j, t) => (place x (j + 1) t).bind fun (r, u) =>
    if (-2^18 ≤ ((j + 1 : Nat) : Int) - i ∧ ((j + 1 : Nat) : Int) - i < 2^18) ∧
      -2^25 ≤ (r : Int) - j ∧ (r : Int) - j < 2^25 then some (r, u) else none
  | .frame (.push _) x (.pop _), i, k => (place x (i + 1) k).map fun (j, t) => (j + 1, t)
  | .frame (.alloc n) x (.free m), i, k =>
    if n = m ∧ n < 4096 then (place x (i + 1) k).map fun (j, t) => (j + 1, t) else none
  | .call .., i, k => some (i + 1, k)
  | .icall (.blr _) _ _ (.block []), i, k => some (i + 1, k)
  | .icall (.blr reg) _ _ rest, i, k => if alternative reg rest then place rest i k else none
  | _, _, _ => none

/-- `place` for a whole function, with its RET where `listing` predicts it. -/
def function (c : Prog isa) : Bool :=
  match place c 0 (hotEnd 0 c + 1) with
  | some (j, _) => j == hotEnd 0 c
  | none => false

/-- What `c` calls is linked, placeable, and reads tables the image holds. -/
def Callees (im : Image) (tables : Tables) (c : Prog isa) : Prop :=
  ∀ x ∈ c.calls, LinkedCode im (vgObject x.2) (im.symbols x.1) ∧ function x.2 ∧
    ∀ t ∈ printer.codeTables x.2, tables t.1 t.2

def Places (c : Prog isa) : Prop :=
  ∀ ⦃i k j t⦄, place c i k = some (j, t) → ∃ f, lower i k c = some f ∧ j = i + f.hot.length ∧
    t = k + f.cold.length ∧ (j ≤ k → Within f.relocs i f.hot.length k f.cold.length ∧
      ∀ {im : Image} {tables : Tables} {o : Object} {p : Addr}, LinkedCode im o p → Holds (site o) f.relocs i f.hot →
        Holds (site o) f.relocs k f.cold → (∀ t ∈ printer.codeTables c, tables t.1 t.2) → Callees im tables c →
        Placed im tables c (wordPc p i) (wordPc p j))

theorem Places.block (is : List Instr) : Places (.block is) := by
  intro i k j t ok
  simp only [place, Option.map_eq_some_iff, Prod.mk.injEq] at ok
  obtain ⟨_, ok, rfl, rfl⟩ := ok
  obtain ⟨ws, rs, code, len, go⟩ := spanned ok
  refine ⟨{ hot := ws, relocs := rs }, by simp [lower, layoutBlock_eq, code], len, rfl, fun _ => ⟨?_, ?_⟩⟩
  · intro r hr
    obtain ⟨n, e, h⟩ := emit_within code r hr
    exact ⟨n, e, .inl (by simpa using h)⟩
  · intro im tables o p loaded hot _ present _
    exact .block (go loaded hot present)

/-- The words and relocations of the first of two fragments, and of the second. -/
theorem Holds.append {a b : List Nat} {ra rb : List Reloc} (h : Holds S (ra ++ rb) i (a ++ b))
    (left : ∀ n, i ≤ n → n < i + a.length → ∀ r ∈ rb, r.off ≠ 4 * n)
    (right : ∀ n, i + a.length ≤ n → n < i + a.length + b.length → ∀ r ∈ ra, r.off ≠ 4 * n) :
    Holds S ra i a ∧ Holds S rb (i + a.length) b :=
  ⟨h.part 0 rfl (fun j w hw => by
      rw [Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hw).1]; exact hw)
    fun n lo hi => find_left (left n lo hi),
   h.part a.length rfl (fun j w hw => by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hw)
    fun n lo hi => find_right (right n lo hi)⟩

theorem Places.seq {a b : Prog isa} (ha : Places a) (hb : Places b) : Places (.seq a b) := by
  intro i k r u ok
  simp only [place, Option.bind_eq_some_iff, Prod.exists] at ok
  obtain ⟨j, t, first, second⟩ := ok
  obtain ⟨f, codeF, rfl, rfl, goF⟩ := ha first
  obtain ⟨g, codeG, rfl, rfl, goG⟩ := hb second
  refine ⟨⟨f.hot ++ g.hot, f.cold ++ g.cold, f.relocs ++ g.relocs⟩, by simp [lower, codeF, codeG],
    by simp; omega, by simp; omega, fun le => ?_⟩
  obtain ⟨wf, goF⟩ := goF (by omega)
  obtain ⟨wg, goG⟩ := goG (by omega)
  constructor
  · intro x hx
    simp only [List.length_append]
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨n, e, h⟩ := wf x hx; exact ⟨n, e, by omega⟩
    · obtain ⟨n, e, h⟩ := wg x hx; exact ⟨n, e, by omega⟩
  · intro im tables o p loaded hot cold present calls
    obtain ⟨hf, hg⟩ := hot.append (fun n _ _ => wg.apart (by omega)) fun n _ _ => wf.apart (by omega)
    obtain ⟨cf, cg⟩ := cold.append (fun n _ _ => wg.apart (by omega)) fun n _ _ => wf.apart (by omega)
    exact .seq
      (goF loaded hf cf (fun t ht => present t (List.mem_append_left _ ht)) fun x hx => calls x (List.mem_append_left _ hx))
      (goG loaded hg cg (fun t ht => present t (List.mem_append_right _ ht)) fun x hx => calls x (List.mem_append_right _ hx))

/-- A branch word that reaches its target, and the word itself. -/
theorem test_word (c : Rind.AArch64.Cond) {off : Int} (r : -2^18 ≤ off ∧ off < 2^18) :
    ∃ w, branchWord c off = some w := ⟨_, by rw [branchWord, ite_eq_left r]⟩

theorem jump_word' {off : Int} (r : -2^25 ≤ off ∧ off < 2^25) : ∃ w, jumpWord off = some w :=
  ⟨_, by rw [jumpWord, ite_eq_left r]⟩

def Holds.test (h : Holds (site o) rs i ws) (loaded : LinkedCode im o p) {j n t w : Nat} {c : Cond}
    (at' : ws[j]? = some w) (plain : ∀ r ∈ rs, r.off ≠ 4 * (i + j)) (e : n = i + j)
    (reach : -2^18 ≤ (t : Int) - n ∧ (t : Int) - n < 2^18) (word : branchWord (.vg c) ((t : Int) - n) = some w) :
    Test im (.vg c) (wordPc p n) (wordPc p t) := by
  subst e
  exact ⟨_, reach, by rw [h.fetch loaded at' plain, word]; rfl, wordPc_dest _ _ _⟩

def Holds.edge (h : Holds (site o) rs i ws) (loaded : LinkedCode im o p) {j n t w : Nat}
    (at' : ws[j]? = some w) (plain : ∀ r ∈ rs, r.off ≠ 4 * (i + j)) (e : n = i + j)
    (reach : -2^25 ≤ (t : Int) - n ∧ (t : Int) - n < 2^25) (word : jumpWord ((t : Int) - n) = some w) :
    Edge im (wordPc p n) (wordPc p t) := by
  subst e
  exact ⟨_, reach, by rw [h.fetch loaded at' plain, word]; rfl, wordPc_dest _ _ _⟩

theorem Places.loop {a : Prog isa} (ha : Places a) (c : Cond) : Places (.loop a c) := by
  intro i k r u ok
  simp only [place, Option.bind_eq_some_iff, Prod.exists] at ok
  obtain ⟨j, t, first, ok⟩ := ok
  split at ok <;> cases ok
  next reach =>
  obtain ⟨f, code, rfl, rfl, go⟩ := ha first
  obtain ⟨w, word⟩ := test_word (.vg c) reach
  rw [show (i : Int) - (i + f.hot.length : Nat) = -(f.hot.length : Int) by omega] at word
  refine ⟨{ f with hot := f.hot ++ [w] }, by simp [lower, code, word], by simp; omega, rfl, fun le => ?_⟩
  obtain ⟨within, go⟩ := go (by omega)
  constructor
  · intro x hx
    obtain ⟨n, e, h⟩ := within x hx
    exact ⟨n, e, by simp only [List.length_append, List.length_singleton]; omega⟩
  · intro im tables o p loaded hot cold present calls
    refine .loop (go loaded (hot.part 0 rfl (fun j w hw => ?_) fun _ _ _ => rfl) cold present calls)
      (hot.test loaded (j := f.hot.length) (w := w) (by simp) (within.apart (by omega)) rfl reach ?_)
    · rw [Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hw).1]; exact hw
    · rw [show (i : Int) - (i + f.hot.length : Nat) = -(f.hot.length : Int) by omega]; exact word

/-- The arm printed after the function's return. -/
theorem Places.cold {x y : Prog isa} (hx : Places x) (hy : Places y) (c : Cond) : Places (.iteCold c x y) := by
  intro i k r u ok
  simp only [Code.iteCold, place, Option.bind_eq_some_iff, Prod.exists] at ok
  obtain ⟨j, t, second, stop, v, first, ok⟩ := ok
  split at ok <;> cases ok
  next good =>
  obtain ⟨rfl, reach, leave⟩ := good
  obtain ⟨g, codeG, rfl, rfl, goG⟩ := hy second
  obtain ⟨f, codeF, stops, rfl, goF⟩ := hx first
  obtain ⟨w, word⟩ := test_word (.vg c) reach
  obtain ⟨v, back⟩ := jump_word' leave
  refine ⟨⟨w :: g.hot, g.cold ++ f.hot ++ [v] ++ f.cold, g.relocs ++ f.relocs⟩, ?_, by simp; omega, by simp; omega,
    fun le => ?_⟩
  · have word' : branchWord (.vg c) (((k + g.cold.length : Nat) : Int) - i) = some w := word
    have back' : jumpWord ((i : Int) + 1 + g.hot.length - hotEnd (k + g.cold.length) x) = some v := by
      rw [← back]; exact congrArg _ (by omega)
    simp only [Code.iteCold, lower, codeG, Option.bind_eq_bind, Option.bind_some, codeF, ← stops, beq_self_eq_true,
      guard, ite_true, Option.pure_def, word', back']
  obtain ⟨wg, goG⟩ := goG (by omega)
  obtain ⟨wf, goF⟩ := goF (by omega)
  constructor
  · intro r hr
    simp only [List.length_cons, List.length_append, List.length_nil]
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨n, e, h⟩ := wg r hr; exact ⟨n, e, by omega⟩
    · obtain ⟨n, e, h⟩ := wf r hr; exact ⟨n, e, by omega⟩
  · intro im tables o p loaded hot cold present calls
    have gHot : Holds (site o) g.relocs (i + 1) g.hot := hot.part 1 rfl
      (fun j w hw => by rw [Nat.add_comm]; exact hw) fun n _ _ => find_left (wf.apart (by omega))
    have gCold : Holds (site o) g.relocs k g.cold := cold.part 0 rfl
      (fun j w hw => by
        have := (List.getElem?_eq_some_iff.mp hw).1
        simpa [List.getElem?_append, this] using hw) fun n _ _ => find_left (wf.apart (by omega))
    have fHot : Holds (site o) f.relocs (k + g.cold.length) f.hot := cold.part g.cold.length rfl
      (fun j w hw => by
        have := (List.getElem?_eq_some_iff.mp hw).1
        simpa [List.getElem?_append, this] using hw) fun n _ _ => find_right (wg.apart (by omega))
    have fCold : Holds (site o) f.relocs (hotEnd (k + g.cold.length) x + 1) f.cold :=
      cold.part (g.cold.length + f.hot.length + 1) (by omega)
      (fun j w hw => by
        rw [List.getElem?_append_right (by simp; omega)]
        simpa [show g.cold.length + f.hot.length + 1 + j - (g.cold.length + (f.hot.length + 1)) = j by omega] using hw)
        fun n _ _ => find_right (wg.apart (by omega))
    have apart (n : Nat) (out : n = i ∨ n = hotEnd (k + g.cold.length) x) : ∀ r ∈ g.relocs ++ f.relocs, r.off ≠ 4 * n := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact wg.apart (by omega) r hr
      · exact wf.apart (by omega) r hr
    exact .branch (hot.test loaded (j := 0) rfl (apart _ (.inl rfl)) rfl reach word)
      (.exit (.seq (.seq (.block (.nil _)) (.block (.nil _)))
        (goF loaded fHot fCold (fun t ht => present t (List.mem_append_left _ ht))
          fun x hx => calls x (List.mem_append_left _ hx)))
        (cold.edge loaded (j := g.cold.length + f.hot.length) (by simp)
          (apart _ (.inr (by omega))) (by omega) leave back))
      (goG loaded gHot gCold (fun t ht => present t (List.mem_append_right _ ht))
        fun x hx => calls x (List.mem_append_right _ hx))

theorem place_ite {x y : Prog isa} {c : Cond} {i k : Nat}
    (hot : ∀ z, x ≠ .seq (.seq (.block []) (.block [])) z) (full : x ≠ .block []) :
    place (.ite c x y) i k = (place y (i + 1) k).bind fun (j, t) => (place x (j + 1) t).bind fun (r, u) =>
      if (-2^18 ≤ ((j + 1 : Nat) : Int) - i ∧ ((j + 1 : Nat) : Int) - i < 2^18) ∧
        -2^25 ≤ (r : Int) - j ∧ (r : Int) - j < 2^25 then some (r, u) else none := by
  rw [place]
  · exact fun z h => hot z h
  · exact fun h => full h

theorem lower_ite {x y : Prog isa} {c : Cond} {i k : Nat}
    (hot : ∀ z, x ≠ .seq (.seq (.block []) (.block [])) z) (full : x ≠ .block []) :
    lower i k (.ite c x y) = (lower (i + 1) k y).bind fun b =>
      (lower (i + b.hot.length + 2) (k + b.cold.length) x).bind fun a =>
      (branchWord (.vg c) (b.hot.length + 2 : Nat)).bind fun w => (jumpWord (a.hot.length + 1 : Nat)).bind fun j =>
        some ⟨w :: b.hot ++ j :: a.hot, b.cold ++ a.cold, b.relocs ++ a.relocs⟩ := by
  rw [lower]
  · rfl
  · exact fun z h => hot z h
  · exact fun h => full h

theorem lower_skip {y : Prog isa} {c : Cond} {i k : Nat} : lower i k (.ite c (.block []) y) =
    (lower (i + 1) k y).bind fun b => (branchWord (.vg c) (b.hot.length + 1 : Nat)).bind fun w =>
      some { b with hot := w :: b.hot } := by
  rw [lower]; rfl

theorem Places.skip {y : Prog isa} (hy : Places y) (c : Cond) : Places (.ite c (.block []) y) := by
  intro i k r u ok
  simp only [place, Option.bind_eq_some_iff, Prod.exists] at ok
  obtain ⟨j, t, second, ok⟩ := ok
  split at ok <;> cases ok
  next reach =>
  obtain ⟨g, code, rfl, rfl, go⟩ := hy second
  obtain ⟨w, word⟩ := test_word (.vg c) reach
  have word' : branchWord (.vg c) ((g.hot.length + 1 : Nat) : Int) = some w := by
    rw [← word]; exact congrArg _ (by omega)
  refine ⟨{ g with hot := w :: g.hot }, by rw [lower_skip, code, Option.bind_some, word', Option.bind_some],
    by simp only [List.length_cons]; omega, rfl, fun le => ?_⟩
  obtain ⟨within, go⟩ := go (by omega)
  constructor
  · intro r hr
    obtain ⟨n, e, h⟩ := within r hr
    exact ⟨n, e, by simp only [List.length_cons]; omega⟩
  · intro im tables o p loaded hot cold present calls
    exact .branch (hot.test loaded (j := 0) rfl (within.apart (by omega)) rfl reach word) (.block (.nil _))
      (go loaded (hot.part 1 rfl (fun j w hw => by rw [Nat.add_comm]; exact hw) fun _ _ _ => rfl) cold
        (fun t ht => present t (List.mem_append_right _ ht)) calls)

theorem Places.ite {x y : Prog isa} (hx : Places x) (hy : Places y) (c : Cond)
    (hot : ∀ z, x ≠ .seq (.seq (.block []) (.block [])) z) (full : x ≠ .block []) : Places (.ite c x y) := by
  intro i k r u ok
  simp only [place_ite hot full, Option.bind_eq_some_iff, Prod.exists] at ok
  obtain ⟨j, t, second, stop, v, first, ok⟩ := ok
  split at ok <;> cases ok
  next good =>
  obtain ⟨reach, leave⟩ := good
  obtain ⟨g, codeG, rfl, rfl, goG⟩ := hy second
  obtain ⟨f, codeF, rfl, rfl, goF⟩ := hx first
  obtain ⟨w, word⟩ := test_word (.vg c) reach
  obtain ⟨v, over⟩ := jump_word' leave
  have word' : branchWord (.vg c) ((g.hot.length + 2 : Nat) : Int) = some w := by
    rw [← word]; exact congrArg _ (by omega)
  have over' : jumpWord ((f.hot.length + 1 : Nat) : Int) = some v := by
    rw [← over]; exact congrArg _ (by omega)
  rw [show i + 1 + g.hot.length + 1 = i + g.hot.length + 2 by omega] at codeF
  refine ⟨_, by rw [lower_ite hot full, codeG, Option.bind_some, codeF, Option.bind_some, word', Option.bind_some,
    over', Option.bind_some], by simp; omega, by simp; omega, fun le => ?_⟩
  obtain ⟨wg, goG⟩ := goG (by omega)
  obtain ⟨wf, goF⟩ := goF (by omega)
  constructor
  · intro r hr
    simp only [List.length_cons, List.length_append]
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨n, e, h⟩ := wg r hr; exact ⟨n, e, by omega⟩
    · obtain ⟨n, e, h⟩ := wf r hr; exact ⟨n, e, by omega⟩
  · intro im tables o p loaded hold cold present calls
    have gHot : Holds (site o) g.relocs (i + 1) g.hot := hold.part 1 rfl
      (fun j w hw => by
        have := (List.getElem?_eq_some_iff.mp hw).1
        rw [Nat.add_comm, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left this]; exact hw)
      fun n _ _ => find_left (wf.apart (by omega))
    have fHot : Holds (site o) f.relocs (i + 1 + g.hot.length + 1) f.hot := hold.part (g.hot.length + 2) (by omega)
      (fun j w hw => by
        rw [List.getElem?_append_right (by simp; omega), List.length_cons,
          show g.hot.length + 2 + j - (g.hot.length + 1) = j + 1 by omega, List.getElem?_cons_succ]; exact hw)
      fun n _ _ => find_right (wg.apart (by omega))
    obtain ⟨gCold, fCold⟩ := cold.append (fun n _ _ => wf.apart (by omega)) fun n _ _ => wg.apart (by omega)
    have apart (n : Nat) (out : n = i ∨ n = i + 1 + g.hot.length) : ∀ r ∈ g.relocs ++ f.relocs, r.off ≠ 4 * n := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact wg.apart (by omega) r hr
      · exact wf.apart (by omega) r hr
    exact .branch (hold.test loaded (j := 0) rfl (apart _ (.inl rfl)) rfl reach word)
      (goF loaded fHot fCold (fun t ht => present t (List.mem_append_left _ ht))
        fun x hx => calls x (List.mem_append_left _ hx))
      (.exit (goG loaded gHot gCold (fun t ht => present t (List.mem_append_right _ ht))
          fun x hx => calls x (List.mem_append_right _ hx))
        (hold.edge loaded (j := g.hot.length + 1) (w := v) (by simp) (apart _ (.inr (by omega))) (by omega) leave over))

/-- An instruction before a body and one after it, each a single plain word. -/
theorem Places.around {a b : Instr} {c : Prog isa} (hc : Places c) {u v : BitVec 32}
    (first : a.encode = some [u.toNat]) (last : b.encode = some [v.toNat])
    (at' : ∀ {i k j t}, place (.frame a c b) i k = some (j, t) → ∃ n, place c (i + 1) k = some (n, t) ∧ j = n + 1)
    (make : ∀ {im : Image} {tables : Tables} {p q}, At im p a → Placed im tables c (p + 4) q → At im q b →
      Placed im tables (.frame a c b) p (q + 4)) : Places (.frame a c b) := by
  intro i k j t ok
  obtain ⟨n, body, rfl⟩ := at' ok
  obtain ⟨f, code, rfl, rfl, go⟩ := hc body
  refine ⟨{ f with hot := u.toNat :: f.hot ++ [v.toNat] }, by simp only [lower, first, last, code,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def], by simp; omega, rfl, fun le => ?_⟩
  obtain ⟨within, go⟩ := go (by omega)
  constructor
  · intro r hr
    obtain ⟨n, e, h⟩ := within r hr
    exact ⟨n, e, by simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil]; omega⟩
  · intro im tables o p loaded hot cold present calls
    refine make (hot.at loaded (j := 0) first rfl (within.apart (by omega)))
      (go loaded (hot.part 1 rfl (fun j w hw => ?_) fun _ _ _ => rfl) cold
        (fun t ht => present t (List.mem_append_left _ (List.mem_append_right _ ht))) calls) ?_
    · have := (List.getElem?_eq_some_iff.mp hw).1
      rw [Nat.add_comm, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left this]; exact hw
    · have := hot.at loaded (j := f.hot.length + 1) last (by simp) (within.apart (by omega))
      rwa [show i + (f.hot.length + 1) = i + 1 + f.hot.length by omega] at this

theorem Places.save {c : Prog isa} (hc : Places c) (a b : Reg) : Places (.frame (.push a) c (.pop b)) := by
  obtain ⟨u, first, _⟩ := push_refines a
  obtain ⟨v, last, _⟩ := pop_refines b
  refine hc.around first last (fun ok => ?_) fun x y z => .save x y z
  simp only [place, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at ok
  obtain ⟨n, _, body, rfl, rfl⟩ := ok
  exact ⟨n, body, rfl⟩

theorem Places.alloc {c : Prog isa} (hc : Places c) {n : Nat} (lt : n < 4096) :
    Places (.frame (.alloc n) c (.free n)) := by
  obtain ⟨u, first, _⟩ := alloc_refines n lt
  obtain ⟨v, last, _⟩ := free_refines n lt
  refine hc.around first last (fun ok => ?_) fun x y z => .alloc lt x y z
  simp only [place, lt, and_self, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at ok
  obtain ⟨n, _, body, rfl, rfl⟩ := ok
  exact ⟨n, body, rfl⟩

/-! ## Whole functions -/

/-- `c` placed at `p`, with its RET. -/
def Function (im : Image) (tables : Tables) (c : Prog isa) (p : Addr) : Prop :=
  ∃ r, Placed im tables c p r ∧ im.fetch r = some (.ofNat 32 retWord)

/-- The words and relocations that `listing` gives a function that `lower` accepts. -/
theorem emitted_eq {c : Prog isa} {f : Fragment} (code : lower 0 (hotEnd 0 c + 1) c = some f)
    (stop : f.hot.length = hotEnd 0 c) : (vgObject c).emitted = some ((f.hot ++ retWord :: f.cold) ++
      List.replicate (alignment (f.hot ++ retWord :: f.cold).length 6) nopWord, f.relocs) := by
  simp only [vgObject, listing, code, Option.bind_eq_bind, Option.bind_some, stop, beq_self_eq_true, guard,
    ite_true, Option.pure_def, Option.map_some]

theorem Places.function {c : Prog isa} (hc : Places c) (ok : Emission.function c)
    (loaded : LinkedCode im (vgObject c) p) (present : ∀ t ∈ printer.codeTables c, tables t.1 t.2)
    (calls : Callees im tables c) : Function im tables c p := by
  unfold Emission.function at ok
  split at ok <;> try contradiction
  next j t body =>
  obtain rfl := eq_of_beq ok
  obtain ⟨f, code, stop, rfl, go⟩ := hc body
  rw [Nat.zero_add] at stop
  obtain ⟨within, go⟩ := go (by omega)
  have obj := emitted_eq code stop.symm
  generalize alignment (f.hot ++ retWord :: f.cold).length 6 = pad at obj
  have whole : Holds (site (vgObject c)) f.relocs 0 ((f.hot ++ retWord :: f.cold) ++ List.replicate pad nopWord) := by
    intro j w hw
    simp only [site, obj, Option.bind_eq_bind, Option.bind_some, Nat.zero_add, hw, Option.pure_def]
  have hot : Holds (site (vgObject c)) f.relocs 0 f.hot := whole.part 0 rfl (fun j w hw => by
    have := (List.getElem?_eq_some_iff.mp hw).1
    rw [Nat.zero_add, List.append_assoc, List.getElem?_append_left this]; exact hw) fun _ _ _ => rfl
  have cold : Holds (site (vgObject c)) f.relocs (hotEnd 0 c + 1) f.cold :=
    whole.part (f.hot.length + 1) (by omega) (fun j w hw => by
      have := (List.getElem?_eq_some_iff.mp hw).1
      rw [List.append_assoc, List.getElem?_append_right (by omega),
        show f.hot.length + 1 + j - f.hot.length = j + 1 by omega, List.cons_append, List.getElem?_cons_succ,
        List.getElem?_append_left this]; exact hw) fun _ _ _ => rfl
  refine ⟨_, go loaded hot cold present calls, ?_⟩
  have := whole.fetch loaded (j := f.hot.length) (w := retWord) (by simp) (within.apart (by omega))
  rwa [Nat.zero_add, ← stop] at this

theorem Callees.head {sym : String} {c : Prog isa} {rest : List (String × Prog isa)} (hc : Places c)
    (calls : ∀ x ∈ (sym, c) :: c.calls ++ rest, LinkedCode im (vgObject x.2) (im.symbols x.1) ∧
      Emission.function x.2 ∧ ∀ t ∈ printer.codeTables x.2, tables t.1 t.2) :
    Function im tables c (im.symbols sym) := by
  obtain ⟨loaded, ok, present⟩ := calls (sym, c) (by simp)
  exact hc.function ok loaded present fun x hx => calls x (by simp [hx])

theorem Places.call {c : Prog isa} (hc : Places c) (sym : String) : Places (.call sym c) := by
  intro i k j t ok
  cases ok
  refine ⟨_, rfl, rfl, rfl, fun _ => ⟨?_, ?_⟩⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨i, rfl, .inl (by simp)⟩
  · intro im tables o p loaded hot _ _ calls
    obtain ⟨r, body, stop⟩ := Callees.head (rest := []) hc (by rw [List.append_nil]; exact calls)
    have word := hot 0 _ rfl
    obtain ⟨off, lo, hi, fetch, target⟩ := loaded.branch (i := i) (by simpa using word)
    exact .call ⟨lo, hi⟩ fetch target body stop

/-- An indirect call's later arms share its one BLR. -/
theorem Places.icall {c rest : Prog isa} (hc : Places c) (hr : Places rest) (reg : Reg) (sym : String) :
    Places (.icall (.blr reg) sym c rest) := by
  obtain ⟨w, enc, _⟩ := indirect reg
  have single {i k} : lower i k (.icall (.blr reg) sym c rest) = some { hot := [w.toNat] } := by
    simp only [lower, enc, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  intro i k j t ok
  by_cases last : rest = .block []
  · subst last
    cases ok
    refine ⟨_, single, rfl, rfl, fun _ => ⟨by simp [Within], ?_⟩⟩
    intro im tables o p loaded hot _ _ calls
    obtain ⟨r, body, stop⟩ := Callees.head hc calls
    exact .last (hot.at loaded (j := 0) enc rfl (by simp)) body stop
  · rw [place] at ok
    · split at ok <;> try contradiction
      next same =>
      obtain ⟨other, nm, d, next, rfl⟩ : ∃ other nm d next, rest = .icall (.blr other) nm d next := by
        unfold alternative at same
        split at same
        · exact ⟨_, _, _, _, rfl⟩
        · contradiction
      obtain rfl : reg = other := eq_of_beq same
      obtain ⟨f, code, rfl, rfl, go⟩ := hr ok
      obtain rfl : f = { hot := [w.toNat] } := by
        simp only [lower, enc, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at code
        exact code.symm
      refine ⟨_, single, rfl, rfl, fun le => ⟨by simp [Within], ?_⟩⟩
      intro im tables o p loaded hot cold present calls
      obtain ⟨r, body, stop⟩ := Callees.head hc calls
      exact .dispatch (hot.at loaded (j := 0) enc rfl (by simp)) body stop
        ((go le).2 loaded hot cold (by simpa [Printer.codeTables] using present)
          fun x hx => calls x (List.mem_append_right _ hx))
    · exact fun h => last h

theorem Places.frame {c : Prog isa} (hc : Places c) (a b : Instr) : Places (.frame a c b) := by
  intro i k j t ok
  have whole := ok
  unfold place at ok
  split at ok <;> try contradiction
  all_goals rename_i eq; cases eq
  · exact hc.save _ _ whole
  · split at ok <;> try contradiction
    next good =>
    obtain ⟨rfl, lt⟩ := good
    exact hc.alloc lt whole

theorem Places.indirect {c rest : Prog isa} (hc : Places c) (hr : Places rest) (a : Instr) (sym : String) :
    Places (.icall a sym c rest) := by
  intro i k j t ok
  have whole := ok
  unfold place at ok
  split at ok <;> try contradiction
  all_goals rename_i eq; cases eq
  · exact hc.icall hr _ _ whole
  · exact hc.icall hr _ _ whole

theorem places (c : Prog isa) : Places c := by
  suffices Places c ∧ ∀ z, c = .seq (.seq (.block []) (.block [])) z → Places z from this.1
  induction c with
  | block is => exact ⟨Places.block is, nofun⟩
  | seq a b ha hb => exact ⟨ha.1.seq hb.1, fun z e => by cases e; exact hb.1⟩
  | loop a c ha => exact ⟨ha.1.loop c, nofun⟩
  | call sym c hc => exact ⟨hc.1.call sym, nofun⟩
  | ite c x y hx hy =>
    refine ⟨?_, nofun⟩
    by_cases empty : x = .block []
    · subst empty; exact hy.1.skip c
    by_cases cold : ∃ z, x = .seq (.seq (.block []) (.block [])) z
    · obtain ⟨z, rfl⟩ := cold
      exact (hx.2 z rfl).cold hy.1 c
    · exact hx.1.ite hy.1 c (fun z e => cold ⟨z, e⟩) empty
  | frame a c b hc => exact ⟨hc.1.frame a b, nofun⟩
  | icall i sym c rest hc hr => exact ⟨hc.1.indirect hr.1 i sym, nofun⟩

/-- A function whose listing exists is placed, wherever it and its callees are linked. -/
theorem listed {c : Prog isa} (ok : Emission.function c) (loaded : LinkedCode im (vgObject c) p)
    (present : ∀ t ∈ printer.codeTables c, tables t.1 t.2) (calls : Callees im tables c) :
    Function im tables c p :=
  (places c).function ok loaded present calls

end ArmPilot.Routine.Linked.Emission

namespace ArmPilot.Routine
open VG VG.AArch64

/-- Arm's Sail model covers a program and what it calls, and every branch reaches. -/
def placeable (c : Prog isa) : Bool :=
  Linked.Emission.function c && c.calls.all (Linked.Emission.function ·.2)

/-- What the kernel checks of a program: it is placeable, its frames fit `stack`, and it leaves DIT. -/
def vgReady (c : Prog isa) (stack : Nat) : Bool :=
  placeable c && decide (16 * c.aarch64Depth ≤ stack) && c.all (!·.writesDit)

end ArmPilot.Routine
