module
public import Rind.Spec
@[expose] public section
open Aeneas Aeneas.Std

namespace rind.x86_64

/-- A slice's length fits in a System V word. -/
theorem length_lt_word (s : Slice U8) : s.length < 2 ^ 64 := by
  have h : s.length ≤ Usize.max := by scalar_tac
  apply lt_of_le_of_lt h
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]

/-- Reassemble the eight words read by the SHA postconditions. -/
theorem shaStateWords {w : Nat} (xs : List (BitVec w)) (h : xs.length = 8) :
    (List.range 8).map (fun i => xs[i]!) = xs := by
  apply List.ext_getElem (by simp [h])
  intro i hi hi'
  rw [List.getElem_map, List.getElem_range, getElem!_pos xs i hi']

end rind.x86_64
