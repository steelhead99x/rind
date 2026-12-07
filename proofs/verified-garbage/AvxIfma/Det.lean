import VerifiedGarbage.TCB.Code

/-!
# The semantics is deterministic

Each part of an ISA's semantics is a function, so a program has at most one
run from a state, and one trace.
-/

namespace AvxIfma

open VG

theorem execBlock_det {M : ISA} {is : List M.Instr} {s : M.State} {p q : M.State × List Leak}
    (h₁ : execBlock M is s = some p) (h₂ : execBlock M is s = some q) : p = q := by
  rw [h₁] at h₂; exact Option.some.inj h₂

theorem Exec.det {M : ISA} {c : Prog M} {s : M.State} {t₁ t₂ : List Leak} {s₁ s₂ : M.State}
    (h₁ : Exec M c s t₁ s₁) (h₂ : Exec M c s t₂ s₂) : t₁ = t₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing t₂ s₂ with
  | block h => cases h₂ with
    | block h' => have := execBlock_det h h'; cases this; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ => cases h₂ with
    | seq e₁ e₂ =>
      obtain ⟨rfl, rfl⟩ := ih₁ e₁
      obtain ⟨rfl, rfl⟩ := ih₂ e₂
      exact ⟨rfl, rfl⟩
  | iteT hc _ ih => cases h₂ with
    | iteT _ e => obtain ⟨rfl, rfl⟩ := ih e; exact ⟨rfl, rfl⟩
    | iteF hc' _ => rw [hc] at hc'; cases hc'
  | iteF hc _ ih => cases h₂ with
    | iteT hc' _ => rw [hc] at hc'; cases hc'
    | iteF _ e => obtain ⟨rfl, rfl⟩ := ih e; exact ⟨rfl, rfl⟩
  | loopExit _ hc ih => cases h₂ with
    | loopExit e _ => obtain ⟨rfl, rfl⟩ := ih e; exact ⟨rfl, rfl⟩
    | loopNext e hc' _ => obtain ⟨rfl, rfl⟩ := ih e; rw [hc] at hc'; cases hc'
  | loopNext _ hc _ ihb ihr => cases h₂ with
    | loopExit e hc' => obtain ⟨rfl, rfl⟩ := ihb e; rw [hc] at hc'; cases hc'
    | loopNext e _ e' =>
      obtain ⟨rfl, rfl⟩ := ihb e
      obtain ⟨rfl, rfl⟩ := ihr e'
      exact ⟨rfl, rfl⟩
  | call hc _ hr ih => cases h₂ with
    | call hc' e hr' =>
      rw [hc] at hc'; cases hc'
      obtain ⟨rfl, rfl⟩ := ih e
      rw [hr] at hr'; cases hr'
      exact ⟨rfl, rfl⟩
  | frame hp _ hq ih => cases h₂ with
    | frame hp' e hq' =>
      rw [hp] at hp'; cases hp'
      obtain ⟨rfl, rfl⟩ := ih e
      rw [hq] at hq'; cases hq'
      exact ⟨rfl, rfl⟩
  | icall ha hc _ hr ih => cases h₂ with
    | icall _ hc' e hr' =>
      rw [hc] at hc'; cases hc'
      obtain ⟨rfl, rfl⟩ := ih e
      rw [hr] at hr'; cases hr'
      exact ⟨rfl, rfl⟩
    | icallNext ha' hne _ => rw [ha] at ha'; cases ha'; exact absurd rfl hne
  | icallNext ha hne _ ih => cases h₂ with
    | icall ha' _ _ _ => rw [ha] at ha'; cases ha'; exact absurd rfl hne
    | icallNext _ _ e => exact ih e

end AvxIfma
