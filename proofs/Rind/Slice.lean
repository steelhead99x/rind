module
public import Aeneas
open Aeneas Aeneas.Std
public section

/-- Returning an unmodified mutable slice restores its original array. -/
theorem Aeneas.Std.Array.from_slice_self {α : Type u} {n : Usize} (a : Std.Array α n) :
    Std.Array.from_slice a a.to_slice = a := by
  apply Std.Array.ext
  simp [Std.Array.from_slice, Std.Array.to_slice, a.property]
