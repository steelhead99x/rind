module
public import Rind.Aarch64.SailImage

/-! # Placement of RindIsa functions from emitted words and ELF relocations -/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

theorem pc_eq (p : Addr) (i : Nat) : wordPc p i = p + BitVec.ofNat 64 (4*i) := by
  induction i with
  | zero => simp [wordPc]
  | succ i ih => rw [wordPc, ih, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]; rfl

theorem wordPc_dest (p : Addr) (i j : Nat) :
    wordPc p i + BitVec.ofInt 64 (4 * ((j : Int) - i)) = wordPc p j := by
  rw [pc_eq, pc_eq, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add,
    show ((4 * i : Nat) : Int) + 4 * ((j : Int) - i) = ((4 * j : Nat) : Int) by omega,
    BitVec.ofInt_natCast]

instance : Coe (Prog isa) Object := ⟨fun c => ⟨function c⟩⟩

def inlineObject (c : Prog isa) : Object := ⟨layout c 0⟩

variable {im : Image} {c : Object} {p r : Addr}

theorem LoadedCode.word (h : LoadedCode im c p) {i : Nat} {ins : Instr} {is : List Instr} {w : Nat}
    (enc : ins.encode = some [w]) (fits : w < 2^32) (obj : site c i = some (w, none))
    (rest : Placed im is (wordPc p (i+1)) r) : Placed im (ins :: is) (wordPc p i) r :=
  .word (by rw [enc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]) (h.plain i w obj) rest

def LoadedCode.test (h : LoadedCode im c p) (cond : Cond) (i j : Nat)
    (reach : -2^18 ≤ (j : Int) - i ∧ (j : Int) - i < 2^18)
    (obj : site c i = (branchWord cond ((j : Int) - i)).map (·, none)) :
    Linked.Test im cond (wordPc p i) (wordPc p j) := by
  refine ⟨_, reach, ?_, wordPc_dest p i j⟩
  simp only [branchWord, ite_eq_left reach, Option.map_some] at obj ⊢
  exact h.plain _ _ obj

def LoadedCode.edge (h : LoadedCode im c p) (i j : Nat)
    (reach : -2^25 ≤ (j : Int) - i ∧ (j : Int) - i < 2^25)
    (obj : site c i = (jumpWord ((j : Int) - i)).map (·, none)) :
    Linked.Edge im (wordPc p i) (wordPc p j) := by
  refine ⟨_, reach, ?_, wordPc_dest p i j⟩
  simp only [jumpWord, ite_eq_left reach, Option.map_some] at obj ⊢
  exact h.plain _ _ obj

theorem LoadedCode.adr (h : LoadedCode im c p) {i d name off is}
    (obj : AddressAt c i d name off) (rest : Placed im is (wordPc p (i+2)) r) :
    Placed im (.adrOffset d name off :: is) (wordPc p i) r := by
  obtain ⟨_, _, words, hi, lo⟩ := h.address i d name off obj
  exact .address words hi lo (by rw [wordPc, wordPc, BitVec.add_assoc] at rest; exact rest)

theorem LoadedCode.sym (h : LoadedCode im c p) {i d name is}
    (obj : AddressAt c i d name 0) (rest : Placed im is (wordPc p (i+2)) r) :
    Placed im (.vg (.adrSym d name) :: is) (wordPc p i) r := by
  obtain ⟨_, _, words, hi, lo⟩ := h.address i d name 0 obj
  rw [BitVec.add_zero] at words
  exact .symbol words hi lo (by rw [wordPc, wordPc, BitVec.add_assoc] at rest; exact rest)

/-- `n` NOP words from word `i`, none relocated. -/
def padAt (c : Object) (i : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (site c i = some (nopWord, none)) && padAt c (i+1) n

theorem LoadedCode.pad (h : LoadedCode im c p) {i n : Nat} (ok : padAt c i n) :
    ∃ pcs, Padding im (wordPc p i) n (wordPc p (i+n)) pcs := by
  induction n generalizing i with
  | zero => exact ⟨[], .nil _⟩
  | succ n ih =>
    simp only [padAt, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨pcs, rest⟩ := ih ok.2
    rw [show i + 1 + n = i + (n+1) by omega] at rest
    exact ⟨_, .cons (h.plain i nopWord ok.1) rest⟩

/-- The word after a block checked against the object, including both sites
of each ADRP/ADD address load and the NOPs each `align` pads with, counted
from the function entry. Single words must fit and have no relocation. -/
def blockEnd (c : Object) : List Instr → Nat → Option Nat
  | [], i => some i
  | ins :: is, i =>
    match ins with
    | .vg (.adrSym d name) => if AddressAt c i d name 0 then blockEnd c is (i+2) else none
    | .adrOffset d name off => if AddressAt c i d name off then blockEnd c is (i+2) else none
    | .vg (.align k) =>
      if 4 ≤ k ∧ k ≤ 6 ∧ padAt c i (padding i k) then blockEnd c is (i + padding i k) else none
    | _ =>
      match ins.encode with
      | some [w] => if w < 2^32 ∧ site c i = some (w, none) then blockEnd c is (i+1) else none
      | _ => none

theorem LoadedCode.words (h : LoadedCode im c p) {is : List Instr} {i j : Nat}
    (ok : blockEnd c is i = some j) : Placed im is (wordPc p i) (wordPc p j) := by
  induction is generalizing i with
  | nil =>
    simp only [blockEnd, Option.some.injEq] at ok
    subst ok
    exact .nil _
  | cons ins is ih =>
    unfold blockEnd at ok
    split at ok
    · split at ok
      · next obj => exact h.sym obj (ih ok)
      · contradiction
    · split at ok
      · next obj => exact h.adr obj (ih ok)
      · contradiction
    · split at ok
      · next legal =>
        obtain ⟨_, pad⟩ := h.pad legal.2.2
        exact .align ⟨legal.1, legal.2.1⟩ pad (ih ok)
      · contradiction
    · split at ok
      · rename_i w enc
        split at ok
        · next fits => exact h.word enc fits.1 fits.2 (ih ok)
        · contradiction
      · contradiction

theorem LoadedCode.block (h : LoadedCode im c p) {is : List Instr} {i j : Nat}
    (ok : blockEnd c is i = some j) : Layout im (.block is) (wordPc p i) (wordPc p j) :=
  .block (h.words ok)

def FunctionAt (im : Image) (c : Prog isa) (p : Addr) : Prop :=
  ∃ r, Layout im c p r ∧ im.fetch r = some (.ofNat 32 AArch64.retWord)

theorem LoadedCode.finish {c : Prog isa} (h : LoadedCode im c p) (i : Nat)
    (obj : site c i = some (AArch64.retWord, none))
    (body : Layout im c (wordPc p 0) (wordPc p i)) : FunctionAt im c p :=
  ⟨_, body, h.plain _ _ obj⟩

/-- A conditional branch at word `i` to word `j`. -/
def testAt (c : Object) (cond : Cond) (i j : Nat) : Bool :=
  decide (-2^18 ≤ (j : Int) - i ∧ (j : Int) - i < 2^18) &&
    decide (site c i = (branchWord cond ((j : Int) - i)).map (·, none))

/-- An unconditional jump at word `i` to word `j`. -/
def edgeAt (c : Object) (i j : Nat) : Bool :=
  decide (-2^25 ≤ (j : Int) - i ∧ (j : Int) - i < 2^25) &&
    decide (site c i = (jumpWord ((j : Int) - i)).map (·, none))

/-- The empty arm of a conditional skip. -/
def skips : Prog isa → Bool
  | .block [] => true
  | _ => false

/-- The word after rounds sharing their entry, from word `i`: B to the
entry, NOPs to a 16-byte boundary that nothing executes, the body, the entry
and the test back to the body. Both copies of the entry and both tests must
agree. -/
def roundsAt (c : Object) : Prog isa → Prog isa → Nat → Option Nat
  | .block entry, .ite cond (.loop (.seq (.block body) (.block tail)) test) (.block []), i =>
    if entry = tail ∧ cond = test then
      let start := i + 1 + pad16 (i + 1)
      (blockEnd c body start).bind fun shared => (blockEnd c entry shared).bind fun t =>
        if edgeAt c i shared && testAt c cond t start then some (t + 1) else none
    else none
  | _, _, _ => none

theorem LoadedCode.rounds (h : LoadedCode im c p) {a b : Prog isa} {i j : Nat}
    (ok : roundsAt c a b i = some j) : Layout im (.seq a b) (wordPc p i) (wordPc p j) := by
  unfold roundsAt at ok
  split at ok
  · next entry cond body tail test =>
    split at ok
    · next same =>
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨shared, round, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨t, step, ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · next checks =>
        obtain rfl := Option.some.inj ok
        simp only [testAt, edgeAt, Bool.and_eq_true, decide_eq_true_eq] at checks
        have back := h.test cond t _ checks.2.1 checks.2.2
        have step := h.block step
        exact .jump (h.edge i shared checks.1.1 checks.1.2)
          (.seq step (.branch back (.loop (.seq (h.block round) step) back) (.block (.nil _))))
      · contradiction
    · contradiction
  · contradiction

/-- The word after a call-free subprogram placed at word `i` of the emitted
object `c`: blocks, loops tested at their tail, rounds sharing their entry,
branches skipping one arm, and two-armed branches with the taken arm last,
whose branch skips any NOPs that align the taken arm. Calls fail. -/
def placeAt (c : Object) : Prog isa → Nat → Option Nat
  | .block is, i => blockEnd c is i
  | .seq a b, i => (roundsAt c a b i).or ((placeAt c a i).bind (placeAt c b))
  | .loop body cond, i => (placeAt c body i).bind fun k =>
    if testAt c cond k i then some (k + 1) else none
  | .ite cond t e, i => (placeAt c e (i + 1)).bind fun k =>
    if skips t then (if testAt c cond i k then some k else none)
    else (placeAt c t (k + 1 + blockPadding t (k + 1))).bind fun j =>
      if testAt c cond i (k + 1 + blockPadding t (k + 1)) && edgeAt c k j then some j else none
  | _, _ => none

theorem LoadedCode.place (h : LoadedCode im c p) {d : Prog isa} {i j : Nat}
    (ok : placeAt c d i = some j) : Layout im d (wordPc p i) (wordPc p j) := by
  induction d generalizing i j with
  | block is => exact h.block ok
  | seq a b left right =>
    cases shared : roundsAt c a b i with
    | some j' =>
      rw [placeAt, shared, Option.some_or] at ok
      exact Option.some.inj ok ▸ h.rounds shared
    | none =>
      rw [placeAt, shared, Option.none_or] at ok
      obtain ⟨k, l, r⟩ := Option.bind_eq_some_iff.mp ok
      exact .seq (left l) (right r)
  | loop body cond inner =>
    obtain ⟨k, run, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · next test =>
      obtain rfl := Option.some.inj ok
      simp only [testAt, Bool.and_eq_true, decide_eq_true_eq] at test
      exact .loop (inner run) (h.test cond k i test.1 test.2)
    · contradiction
  | ite cond t e taken other =>
    replace ok := Option.bind_eq_some_iff.mp ok
    obtain ⟨k, run, ok⟩ := ok
    have rest : Layout im e (wordPc p (i + 1)) (wordPc p k) := other run
    split at ok
    · next skip =>
      obtain rfl : t = .block [] := by
        cases t with
        | block is => cases is <;> simp_all [skips]
        | _ => simp [skips] at skip
      split at ok
      · next test =>
        obtain rfl := Option.some.inj ok
        simp only [testAt, Bool.and_eq_true, decide_eq_true_eq] at test
        exact .branch (h.test cond i k test.1 test.2) (.block (.nil _)) rest
      · contradiction
    · obtain ⟨j', arm, ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · next checks =>
        obtain rfl := Option.some.inj ok
        simp only [testAt, edgeAt, Bool.and_eq_true, decide_eq_true_eq] at checks
        exact .branch (h.test cond i _ checks.1.1 checks.1.2) (taken arm)
          (.exit rest (h.edge k j' checks.2.1 checks.2.2))
      · contradiction
  | call | frame | icall => simp [placeAt] at ok

/-- The emitted function places `c` and ends in RET. -/
def placed (c : Prog isa) : Bool :=
  match placeAt c c 0 with
  | some n => decide (site c n = some (AArch64.retWord, none))
  | none => false

theorem LoadedCode.function {c : Prog isa} (h : LoadedCode im c p) (ok : placed c) : FunctionAt im c p := by
  unfold placed at ok
  split at ok
  · next n body => exact h.finish n (of_decide_eq_true ok) (h.place body)
  · contradiction

end ArmPilot.Routine
