module
public import Aeneas
@[expose] public section

/-!
Panic freedom over Aeneas's translation. A `Result` is a return (`Ok` or
`Err` alike), a divergence, or a failure, which is how Aeneas translates every
Rust panic: `.panic` (`panic!`, `unwrap`, `expect`), `.arrayOutOfBounds`,
`.integerOverflow`, `.divisionByZero`, `.undef`, and the rest of `Error`.
`PanicFree` rules out every failure and allows the rest.

A hostile-input entry point's theorem states `PanicFree` for every input of
its translated parameter types, under only the outside facts its other
theorems take (`Runs`, `Held`, a CPU check's return) and, for a method, the
invariant its type's constructors establish, and for a message hashed in
one call, rind's hash input bound `maxInput` (`mid::sha2`'s deliberate
`expect` past `2^61 - 1` bytes). A total-correctness theorem `m ⦃ P ⦄` or a
partial one `WP.dspec m P` gives it at once, by `of_spec` and `of_dspec`.
-/

namespace rind

open Aeneas.Std

/-- `m` ends in no Aeneas failure: it returns or diverges. -/
def PanicFree {α : Type u} (m : Result α) : Prop := ∀ e, m ≠ Result.fail e

/-- A computation meeting a total-correctness post returns, so never fails. -/
theorem PanicFree.of_spec {α : Type u} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    PanicFree m := by
  intro e he
  subst he
  exact (WP.spec_fail e).mp h

/-- A computation meeting a partial-correctness post returns or diverges, so
never fails. -/
theorem PanicFree.of_dspec {α : Type u} {m : Result α} {P : α → Prop} (h : WP.dspec m P) :
    PanicFree m := by
  intro e he
  subst he
  exact (WP.dspec_fail e).mp h

/-- The predicate is not vacuous: every failure, a panic or an out-of-bounds
index alike, breaks it. -/
theorem PanicFree.not_fail {α : Type u} (e : Error) : ¬ PanicFree (Result.fail e : Result α) :=
  fun h => h e rfl

end rind
