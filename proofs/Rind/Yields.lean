module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# What a search returns, if it does

`Yields m P` is weaker than Aeneas's partial correctness, `WP.dspec m P`,
which also claims `m` does not fail. RSA key generation takes it: nothing
bounds its retries, and nothing is claimed of the opaque primality test it
calls, not even that it does not panic.
-/

namespace rind

/-- Whatever `m` returns satisfies `P`. It may also diverge or panic. -/
def Yields {α : Type} (m : Result α) (P : α → Prop) : Prop := ∀ a, m = ok a → P a

section
open Aeneas.Data.Coinductive Lean.Order
unseal Result

/-- The weakest precondition that lets a program panic. -/
@[reducible] private def anyEffect : EffectWP RustEffect where
  State := Unit
  wp _ _ _ := True

private instance : EffectWP.Monotonic anyEffect where
  wp_monotonic _ := id

private instance : EffectWP.Conjunctive anyEffect where
  wp_conj := fun _ _ _ => trivial

private theorem yields_iff {α : Type} (m : Result α) (P : α → Prop) :
    Yields m P ↔ DWLP anyEffect m (fun a _ => P a) () := by
  constructor
  · intro h
    cases m using Result.cases with
    | ret a => exact DWLP.ret_iff.mpr (h a rfl)
    | vis e k => exact DWLP.vis (θ := anyEffect) trivial
    | div => exact DWLP.div
  · rintro h a rfl
    exact DWLP.ret_iff.mp h

/-- What a loop returns is what its body last returned. -/
theorem yields_loop {α β : Type} (body : α → Result (ControlFlow α β)) (P : β → Prop)
    (h : ∀ x, Yields (body x) fun r => ∀ y, r = .done y → P y) (x : α) : Yields (loop body x) P := by
  simp only [yields_iff] at h ⊢
  revert x
  apply loop.fixpoint_induct (body := body)
    (motive := fun f => ∀ x, DWLP anyEffect (f x) (fun a _ => P a) ())
  · exact admissible_pi _ fun x => admissible_apply (fun _ m => DWLP anyEffect m (fun a _ => P a) ()) x
      (DWLP.admissible anyEffect _ ())
  · intro f ih x
    refine DWLP.bind (h x) fun r _ hr => ?_
    cases r with
    | cont y => exact ih y
    | done y => exact DWLP.ret_iff.mpr (hr y rfl)
end

theorem Yields.bind {α β : Type} {m : Result α} {f : α → Result β} {Q : α → Prop} {P : β → Prop}
    (hm : Yields m Q) (hf : ∀ a, Q a → Yields (f a) P) : Yields (Std.bind m f) P := by
  intro b hb
  cases m using Result.cases with
  | ret a => exact hf a (hm a rfl) b (by simpa using hb)
  | vis e k => simp at hb
  | div => simp at hb

theorem Yields.of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : Yields m P := by
  rintro a rfl
  simpa using h

theorem Yields.any {α : Type} (m : Result α) : Yields m fun _ => True := fun _ _ => trivial

theorem Yields.ok {α : Type} {a : α} {P : α → Prop} (h : P a) : Yields (ok a) P :=
  fun b hb => by cases Result.ok_injective hb; exact h

end rind
