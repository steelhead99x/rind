module
public import Aeneas
open Aeneas Aeneas.Std
public section

/-- Returning an unmodified mutable slice restores its original array. -/
theorem Aeneas.Std.Array.from_slice_self {α : Type u} {n : Usize} (a : Std.Array α n) :
    Std.Array.from_slice a a.to_slice = a := by
  apply Std.Array.ext
  simp [Std.Array.from_slice, Std.Array.to_slice, a.property]

namespace rind.spec

open Result

theorem setSlice!_at {α : Type _} (X R S : List α) (i : Nat) (hX : X.length = i)
    (h : S.length ≤ R.length) : (X ++ R).setSlice! i S = X ++ S ++ R.drop S.length := by
  simp only [List.setSlice!, ← hX, List.drop_append]
  simp [min_eq_left h]

/-- `[u8] == [u8]`. -/
@[step]
theorem slice_eq_spec (s t : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s t ⦃ b => b ↔ s.val = t.val ⦄ := by
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ s t
    (fun x y => by simp [liftFun2]))
  intro b hb
  rw [hb, Slice.eq_iff]

/-- `<[T; N]>::try_from(&[T])` of a slice of `N` elements. -/
theorem try_from_copy_ok {T : Type} (N : Usize) (inst : core.marker.Copy T) (s : Slice T)
    (h : s.length = N.val) :
    core.array.TryFromArrayCopySlice.try_from N inst s ⦃ r => ∃ a, r = .Ok a ∧ a.val = s.val ⦄ := by
  apply WP.spec_mono (core.array.TryFromArrayCopySlice.try_from.step N inst s)
  rintro (a | e) hr
  · exact ⟨a, rfl, hr.1⟩
  · exact absurd h hr

/-- `<&[T; N]>::try_from(&[T])`, as Aeneas's library states the copying one. -/
theorem try_from_shared_spec {T : Type} (N : Usize) (s : Slice T) :
    core.array.TryFromSharedArraySlice.try_from N s
      ⦃ (r : core.result.Result (Std.Array T N) core.array.TryFromSliceError) =>
        match r with
        | .Ok a => a.val = s.val ∧ a.length = N
        | .Err () => s.length ≠ N ⦄ := by
  unfold core.array.TryFromSharedArraySlice.try_from
  split
  · simp [WP.spec_ok]
  · rename_i h
    rw [WP.spec_ok]
    intro e
    exact h (UScalar.eq_of_val_eq (by rw [Slice.len_val, e]))

end rind.spec
