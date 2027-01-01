module
public import Rind.CallBoundary
public import Aeneas.Std.Scalar.Notations
public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.Spec.Sha512
@[expose] public section

/-! `#check_spec_boundary` refuses a calling rule unless a theorem shows every
call it covers possible. The rules here are stated, never assumed: the two
over impossible calls prove `False` (kixel-ai/rind#2552). -/

open Lean VG Aeneas Aeneas.Std

namespace rind.boundary.test

instance : rind.abi.Represents (Exec X86_64.isa) := ⟨fun _ _ => True⟩

abbrev Call (α : Type) := rind.abi.Call X86_64.isa α

/-- A routine that does nothing and may change nothing. -/
def call (rust : Result Bool) (entry : X86_64.State → Prop) (output : Bool → Prop) : Call Bool :=
  ⟨rust, .block [], entry, fun s u => u = s, fun _ _ r => output r⟩

inductive Good : {α : Type} → Call α → Prop
  | first (rust) : Good (call rust (fun _ => True) (· = true))
  | second (rust) : Good (call rust (fun _ => True) (· = false))
inductive NoEntry : {α : Type} → Call α → Prop
  | only (rust) : NoEntry (call rust (fun _ => False) (· = true))
inductive NoOutput : {α : Type} → Call α → Prop
  | only (rust) : NoOutput (call rust (fun _ => True) (fun _ => False))

def GoodRule : Prop := ∀ {α} {c : Call α}, Good c → rind.abi.Sound c
def NoEntryRule : Prop := ∀ {α} {c : Call α}, NoEntry c → rind.abi.Sound c
def NoOutputRule : Prop := ∀ {α} {c : Call α}, NoOutput c → rind.abi.Sound c

def start : X86_64.State where
  gpr _ := 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := []
  wr := []

theorem stays (s : X86_64.State) : Exec X86_64.isa (.block []) s [] s := .block rfl

/-- Neither rule over an impossible call can be assumed. -/
theorem noEntry_absurd (rule : NoEntryRule) : False := by
  obtain ⟨_, h⟩ := WP.spec_exists (rule (.only (.ok true)) (fun _ => False) nofun)
  exact h
theorem noOutput_absurd (rule : NoOutputRule) : False := by
  obtain ⟨_, h⟩ := WP.spec_exists (rule (.only (.ok true)) (fun _ => False)
    fun s _ => ⟨_, s, stays s, rfl, nofun⟩)
  exact h

/-- So neither has a witness to name. -/
example : ¬ ∀ {α} {c : Call α}, NoEntry c → rind.abi.Possible c :=
  fun h => (h (.only (.ok true))).1.elim fun _ s => s.1
example : ¬ ∀ {α} {c : Call α}, NoOutput c → rind.abi.Possible c :=
  fun h => ((h (.only (.ok true))).2 start start trivial rfl).elim fun _ r => r

theorem good {α} {c : Call α} (h : Good c) : rind.abi.Possible c := by
  cases h <;> exact ⟨⟨start, trivial, trivial⟩, fun _ _ _ _ => ⟨_, rfl⟩⟩

#check_spec_boundary GoodRule using good

/-- A constant-time theorem may not lean on VG's specification either, even on a table of constants. -/
theorem specTable : VG.Spec.Sha512.Ks = VG.Spec.Sha512.Ks := rfl

/-- error: rind.boundary.test.specTable depends on VG specification VG.Spec.Sha512.Ks -/
#guard_msgs in
#check_spec_boundary GoodRule using good timed [specTable]

/--
error: rind.boundary.test.GoodRule needs a theorem that every call it covers is `rind.abi.Possible`, named after `using`
-/
#guard_msgs in
#check_spec_boundary GoodRule

-- Half a witness is none. The other half is what each impossible call lacks.
theorem goodEntry {α} {c : Call α} (h : Good c) : ∃ s, c.entry s := by cases h <;> exact ⟨start, trivial⟩
theorem noEntryOutput {α} {c : Call α} (h : NoEntry c) : ∀ s u, c.entry s → c.frame s u → ∃ r, c.output s u r := by
  cases h; exact fun _ _ h => h.elim
theorem noOutputEntry {α} {c : Call α} (h : NoOutput c) : ∃ s, c.entry s := by cases h; exact ⟨start, trivial⟩

/--
error: rind.boundary.test.goodEntry shows
  ∀ {α : Type} {c : Call α}, Good c → ∃ s, c.entry s
not that every call is possible,
  ∀ {α : Type} {c : Call α}, Good c → abi.Possible c
-/
#guard_msgs in
#check_spec_boundary GoodRule using goodEntry

/--
error: rind.boundary.test.noEntryOutput shows
  ∀ {α : Type} {c : Call α}, NoEntry c → ∀ (s u : X86_64.isa.State), c.entry s → c.frame s u → ∃ r, c.output s u r
not that every call is possible,
  ∀ {α : Type} {c : Call α}, NoEntry c → abi.Possible c
-/
#guard_msgs in
#check_spec_boundary NoEntryRule using noEntryOutput

/--
error: rind.boundary.test.noOutputEntry shows
  ∀ {α : Type} {c : Call α}, NoOutput c → ∃ s, c.entry s
not that every call is possible,
  ∀ {α : Type} {c : Call α}, NoOutput c → abi.Possible c
-/
#guard_msgs in
#check_spec_boundary NoOutputRule using noOutputEntry

-- Nor does another family's witness serve.
/--
error: rind.boundary.test.good shows
  ∀ {α : Type} {c : Call α}, Good c → abi.Possible c
not that every call is possible,
  ∀ {α : Type} {c : Call α}, NoEntry c → abi.Possible c
-/
#guard_msgs in
#check_spec_boundary NoEntryRule using good

/-- error: rind.boundary.test.good is not a calling rule, so it takes no witness -/
#guard_msgs in
#check_spec_boundary good using good

-- `ct_compare_16`'s result once had to equal a 64-bit register. A 32-bit `usize`
-- cannot, so that rule proved the platform's width and has no witness without it.
def compare (rust : Result Usize) (output : BitVec 64 → Usize → Prop) :
    Call Usize :=
  ⟨rust, .block [], fun _ => True, fun s u => u = s, fun _ u r => output (u.gpr .rax) r⟩

inductive Whole : {α : Type} → Call α → Prop
  | only (rust) : Whole (compare rust fun x r => x.toNat = r.val)
def WholeRule : Prop := ∀ {α} {c : Call α}, Whole c → rind.abi.Sound c

theorem whole_width (h : ∀ {α} {c : Call α}, Whole c → rind.abi.Possible c) : System.Platform.numBits = 64 := by
  let s := { start with gpr := fun _ => 4294967296 }
  obtain ⟨r, hr⟩ := (h (.only (.ok 0#usize))).2 s s trivial rfl
  refine System.Platform.numBits_eq.resolve_left fun narrow => ?_
  have lt : r.val < 2 ^ 32 := lt_of_lt_of_eq r.bv.isLt (congrArg (2 ^ ·) narrow)
  exact absurd (lt_of_eq_of_lt hr lt) (by decide)

theorem whole (wide : System.Platform.numBits = 64) {α} {c : Call α} (h : Whole c) : rind.abi.Possible c := by
  cases h
  refine ⟨⟨start, trivial, trivial⟩, fun _ u _ _ => ⟨⟨(u.gpr .rax).setWidth _⟩, ?_⟩⟩
  exact (BitVec.toNat_setWidth_of_le (le_of_eq wide.symm)).symm

/--
error: rind.boundary.test.whole shows
  System.Platform.numBits = 64 → ∀ {α : Type} {c : Call α}, Whole c → abi.Possible c
not that every call is possible,
  ∀ {α : Type} {c : Call α}, Whole c → abi.Possible c
-/
#guard_msgs in
#check_spec_boundary WholeRule using whole

-- Reading only whether it is zero, as the comparison's specification does, needs no width.
inductive Zero : {α : Type} → Call α → Prop
  | only (rust) : Zero (compare rust fun x r => (x.toNat = 0) = (r.val = 0))
def ZeroRule : Prop := ∀ {α} {c : Call α}, Zero c → rind.abi.Sound c

theorem zero {α} {c : Call α} (h : Zero c) : rind.abi.Possible c := by
  cases h
  refine ⟨⟨start, trivial, trivial⟩, fun _ u _ _ => ?_⟩
  by_cases zero : (u.gpr .rax).toNat = 0
  · exact ⟨0#usize, propext (iff_of_true zero rfl)⟩
  · exact ⟨1#usize, propext (iff_of_false zero (by simp))⟩

#check_spec_boundary ZeroRule using zero

-- An exemption covers only the calls it counts, and ends with a witness or its rule.
run_meta requirePossible [⟨``GoodRule, 2, ""⟩] ``GoodRule none

/-- error: rind.boundary.test.GoodRule covers 2 calls and is exempt for 1: prove the new ones possible -/
#guard_msgs in
run_meta requirePossible [⟨``GoodRule, 1, ""⟩] ``GoodRule none

/-- error: rind.boundary.test.GoodRule has a witness, so remove its exemption -/
#guard_msgs in
run_meta requirePossible [⟨``GoodRule, 2, ""⟩] ``GoodRule ``good

/-- error: rind.boundary.test.Gone is gone, so remove its exemption -/
#guard_msgs in
run_meta checkExemptions [⟨`rind.boundary.test.Gone, 1, ""⟩] `rind.boundary.test

-- A rule in another shape would escape the check, so it is refused.
def UnfoldedRule : Prop := ∀ {α} {c : Call α}, Good c → ∀ Q : α → Prop,
  (∀ s, c.entry s → ∃ t u, Exec X86_64.isa c.code s t u ∧ c.frame s u ∧ ∀ r, c.output s u r → Q r) →
    WP.spec c.rust Q
def OpenRule : Prop := ∀ {α} {c : Call α}, c.rust = c.rust → rind.abi.Sound c
inductive AnyRun : {σ ω α Code : Type} → {run : Code → σ → ω → σ → Prop} →
    rind.abi.Invocation σ ω α Code run → Prop
  | only (rust) : AnyRun (call rust (fun _ => True) (· = true))
def AnyRunRule : Prop := ∀ {σ ω α Code run} {c : rind.abi.Invocation σ ω α Code run}, AnyRun c → rind.abi.Sound c

/-- error: rind.boundary.test.UnfoldedRule assumes something of a call other than `Linked c → Sound c` -/
#guard_msgs in
#check_spec_boundary UnfoldedRule

/-- error: rind.boundary.test.OpenRule takes c.rust = c.rust, which does not bind the call c -/
#guard_msgs in
#check_spec_boundary OpenRule

/--
error: no `rind.abi.Represents` instance for run: fix rind.boundary.test.AnyRunRule to one run relation and say which entry states it describes
-/
#guard_msgs in
#check_spec_boundary AnyRunRule using good

end rind.boundary.test
