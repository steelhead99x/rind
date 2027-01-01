module
public import Rind.PanicFree
@[expose] public section

/-!
What `admin/panic-guard.lean` must read, and must not, in compiled theorems.
Before `admin/panic-guard` trusts a report, it compiles this file and compares
the report on it with its `FIXTURE`. Every theorem is about `f` or `g`.
-/

namespace rind.x86_64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Aeneas.Std Result

def f (n : Usize) : Result Usize := ok n
def g (n m : Usize) : Result Usize := ok (if n = m then n else m)
def fails (_ : Usize) : Result Usize := fail .panic

theorem direct_panic_free (n : Usize) : PanicFree (f n) := by intro e; simp [f]

/-- A premise is part of the claim. -/
theorem bounded_panic_free (n : Usize) (h : n.val < 4) : PanicFree (f n) := direct_panic_free n

/-- One inside a definition is too, so weakening the definition shows. -/
def Alias (n : Usize) : Prop := 2 < n.val → PanicFree (f n)
theorem alias_panic_free (n : Usize) : Alias n := fun _ => direct_panic_free n

-- So is one that a `variable` adds.
section
variable (n : Usize) (h : n.val < 5)
include h
theorem variable_panic_free : PanicFree (f n) := direct_panic_free n
end

/-- A named argument and a dotted name are nothing special. -/
theorem Dotted.named_panic_free (n : Usize) : PanicFree (g (m := 4#usize) n) := by intro e; simp [g]

/-- Nor is an argument that has a variable but is not one, or has one again. -/
def even (n : Usize) : Usize := if n.val % 2 = 0 then n else 0#usize
theorem partial_panic_free (n : Usize) : PanicFree (f (even n)) := direct_panic_free _
theorem twice_panic_free (n : Usize) : PanicFree (g n n) := by intro e; simp [g]

/-- A `do` block's calls are named in full, a method's too. -/
structure Key where
  n : Usize
def Key.use (k : Key) (m : Usize) : Result Usize := g k.n m
theorem method_panic_free (k : Key) (n : Usize) : PanicFree (do let m ← f n; k.use m) := by
  intro e; simp [f, g, Key.use]

/-- It runs what it binds, in a block of its own or not, and its last step. -/
theorem block_panic_free (n : Usize) : PanicFree (do let m ← (do let a ← f n; g a n); g m m) := by
  intro e; simp [f, g]

/-- It does not run a function that it only returns. -/
theorem returned_panic_free (n : Usize) : PanicFree (do let m ← f n; ok (m, g)) := by intro e; simp [f]

/-- Nor can this tell what it runs where that is a variable. -/
theorem variable_call_panic_free (n : Usize) : PanicFree (do let h ← ok f; h n) := by intro e; simp [f]

theorem f_spec (n : Usize) : WP.spec (f n) fun r => r = n := by simp [f, WP.spec_ok]
theorem f_dspec (n : Usize) : WP.dspec (f n) fun r => r = n := by simp [f]

/-- Both sides of an `And`, and what a postcondition says of the value. -/
theorem nested_panic_free (n : Usize) :
    PanicFree (f n) ∧ WP.spec (f n) fun r => ∀ m, m = r → PanicFree (g m r) :=
  ⟨direct_panic_free n, by simp [f, WP.spec_ok, g, PanicFree]⟩

/-- An assumption that `f` returns proves nothing of `f`, said outright or not. -/
theorem circular_panic_free (n : Usize) (h : PanicFree (f n)) : PanicFree (f n) := h
def Returns : Prop := ∀ n, ∃ r, f n = ok r
theorem hidden_panic_free (n : Usize) (_ : Returns) : PanicFree (f n) := direct_panic_free n

/-- These claim no such thing of `f`, and their names say that they do. -/
theorem either_panic_free (n : Usize) : PanicFree (f n) ∨ True := .inr trivial
theorem negated_panic_free (n : Usize) : ¬ PanicFree (fails n) := fun h => h .panic rfl
theorem premise_panic_free (n : Usize) (_ : PanicFree (f n)) : True := trivial
theorem weakened_panic_free (n : Usize) : f n ≠ fail .panic := by simp [f]

/-- That a call never returns is about where it runs forever, not that it is safe. -/
def loops (n : Usize) : Result Usize := div
theorem loops_dspec (n : Usize) : WP.dspec (loops n) fun _ => False := by simp [loops]

/- theorem comment_panic_free (n : Usize) : PanicFree (f n) := direct_panic_free n -/

private theorem private_panic_free (n : Usize) : PanicFree (f n) := direct_panic_free n

end rind.x86_64
