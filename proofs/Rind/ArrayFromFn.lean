module
public import Rind.Core
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind

/-- `foldlM` of a step that appends one value a call, leaving its state. -/
theorem foldlM_append_spec {α β S : Type} (φ : List β × S → α → Result (List β × S)) (s : S)
    (P : α → β → Prop) (hφ : ∀ acc a, φ (acc, s) a ⦃ r => ∃ y, r = (acc ++ [y], s) ∧ P a y ⦄)
    (l : List α) (acc : List β) :
    l.foldlM φ (acc, s) ⦃ r => ∃ ys, r = (acc ++ ys, s) ∧ List.Forall₂ P l ys ⦄ := by
  induction l generalizing acc with
  | nil => exact (WP.spec_ok (acc, s)).mpr ⟨[], by simp, List.Forall₂.nil⟩
  | cons a l ih =>
    rw [List.foldlM_cons]
    apply WP.spec_bind (hφ acc a)
    rintro r ⟨y, rfl, hy⟩
    apply WP.spec_mono (ih (acc ++ [y]))
    rintro r ⟨ys, rfl, hys⟩
    exact ⟨y :: ys, by simp, List.Forall₂.cons hy hys⟩

/-- `core::array::from_fn` of a closure that leaves its state: element `k`
is what the closure returns for `k`. -/
theorem from_fn_spec {T F : Type} [Inhabited T] (N : Usize) (n : Nat) (hn : N.val = n)
    (inst : core.ops.function.FnMut F Usize T) (f : F) (P : Nat → T → Prop)
    (hcall : ∀ i : Usize, i.val < n → inst.call_mut f i ⦃ r => r.2 = f ∧ P i.val r.1 ⦄) :
    core.array.from_fn N inst f ⦃ a => ∀ k < n, P k a.val[k]! ⦄ := by
  subst hn
  unfold core.array.from_fn
  apply WP.spec_bind (foldlM_append_spec _ f (fun a y => P a.val y) ?_ _ [])
  · rintro r ⟨ys, rfl, hys⟩
    obtain ⟨hl, hget⟩ := List.forall₂_iff_get.mp hys
    simp only [List.length_attach, List.length_range] at hl
    change (if h : ys.length = N.val then ok (Std.Array.from ys h) else fail .panic) ⦃ a => ∀ k < N.val, P k a.val[k]! ⦄
    rw [dite_eq_left hl.symm, WP.spec_ok]
    intro k hk
    have := hget k (by simp; omega) (by omega)
    simpa [getElem!_pos ys k (by omega)] using this
  · rintro acc ⟨i, hi⟩
    have hiN : i < N.val := List.mem_range.mp hi
    dsimp only
    apply WP.spec_bind (hcall _ (by simpa using hiN))
    rintro ⟨y, f'⟩ ⟨hf, hy⟩
    subst hf
    refine (WP.spec_ok _).mpr ⟨y, rfl, ?_⟩
    simpa using hy

end rind
