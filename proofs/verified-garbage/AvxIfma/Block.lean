import AvxIfma.Step

/-!
# Blocks

A block the checker accepts runs on the re-encoded code's machine whenever
the original's does, keeping `Rel`, and accesses what the original's does,
with the slots of the frame between (`txBlock`, a function of the original's
accesses alone).
-/

namespace AvxIfma

open VG VG.X86_64

/-- A state, to count an instruction's accesses by. -/
def dummy : State :=
  { gpr := fun _ => 0, cf := none, zf := none, sf := none, of := none, mem := fun _ => 0,
    rd := [], wr := [] }

/-- How many addresses an instruction accesses, whatever the state. -/
def nAddrs (i : Instr) : Nat := (addrs i dummy).length

theorem addrs_length (i : Instr) (s : State) : (addrs i s).length = nAddrs i := by
  unfold nAddrs
  cases i <;> (try (rename_i src; cases src)) <;> simp [addrs, srcAddrs]

/-- The original block's accesses: `nAddrs` of each instruction. -/
def blockLen (is : List Instr) : Nat := (is.map nAddrs).sum

theorem execBlock_length : ∀ (is : List Instr) (s s₁ : State) (l : List Leak),
    execBlock isa is s = some (s₁, l) → l.length = blockLen is
  | [], s, s₁, l, h => by simp [execBlock] at h; obtain ⟨-, rfl⟩ := h; rfl
  | i :: is, s, s₁, l, h => by
    simp only [execBlock] at h
    split at h
    · cases h
    · next s' hs =>
      obtain ⟨⟨s₂, l₂⟩, h₂, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      simp only [List.length_append, List.length_map, blockLen, List.map_cons, List.sum_cons]
      rw [addrs_length, execBlock_length is s' _ l₂ h₂]; rfl

theorem execBlock_cons {i : Instr} {is : List Instr} {s s' s₂ : State} {l : List Leak}
    (h : exec i s = some s') (h₂ : execBlock isa is s' = some (s₂, l)) :
    execBlock isa (i :: is) s = some (s₂, (addrs i s).map .addr ++ l) := by
  simp only [execBlock]
  rw [h]; simp only [h₂, Option.map_some]

/-- The re-encoded block's accesses, of the original's `l`. -/
def txBlock (σ : Addr) : Nat → Abs → List Instr → List Instr → List Leak → List Leak
  | _, _, [], [], _ => []
  | 0, _, _, _, _ => []
  | n + 1, A, i :: is, j :: js, l =>
    match step A i j with
    | some A' => l.take (nAddrs i) ++ txBlock σ n A' is js (l.drop (nAddrs i))
    | none =>
      match vexOnly A j with
      | some A' => (vexAddrs σ j).map .addr ++ txBlock σ n A' (i :: is) js l
      | none =>
        match vgOnly A i with
        | some A' => txBlock σ n A' is (j :: js) l
        | none => []
  | n + 1, A, [], j :: js, l =>
    match vexOnly A j with
    | some A' => (vexAddrs σ j).map .addr ++ txBlock σ n A' [] js l
    | none => []
  | n + 1, A, i :: is, [], l =>
    match vgOnly A i with
    | some A' => txBlock σ n A' is [] l
    | none => []

theorem block_sim {F : Region} : ∀ (n : Nat) (A A' : Abs) (is js : List Instr) (s t s₁ : State)
    (l : List Leak), chkBlock n A is js = some A' → Rel F A s t → execBlock isa is s = some (s₁, l) →
    ∃ t₁ l', execBlock isa js t = some (t₁, l') ∧ Rel F A' s₁ t₁ ∧ l' = txBlock F.base n A is js l ∧
      s₁.wr = s.wr
  | _, A, A', [], [], s, t, s₁, l, hc, h, he => by
    simp only [chkBlock, Option.some.injEq] at hc; subst hc
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    exact ⟨t, [], rfl, h, by simp [txBlock], rfl⟩
  | 0, A, A', i :: is, js, s, t, s₁, l, hc, h, he => by simp [chkBlock] at hc
  | 0, A, A', [], j :: js, s, t, s₁, l, hc, h, he => by simp [chkBlock] at hc
  | n + 1, A, A', i :: is, j :: js, s, t, s₁, l, hc, h, he => by
    simp only [chkBlock] at hc
    simp only [execBlock] at he
    split at he
    · cases he
    · next sa hsa =>
      obtain ⟨⟨s₂, l₂⟩, he₂, hl⟩ := Option.map_eq_some_iff.1 he
      cases hl
      split at hc
      · next B hB =>
        obtain ⟨ta, hta, hR, ha, hw⟩ := step_sound hB h hsa
        obtain ⟨t₁, l', he', hR', hl', hw'⟩ := block_sim n B A' is js sa ta s₂ l₂ hc hR he₂
        refine ⟨t₁, (addrs j t).map .addr ++ l', ?_, hR', ?_, hw'.trans hw⟩
        · exact execBlock_cons hta he'
        · simp only [txBlock, hB]
          have hn : nAddrs i = ((addrs i s).map Leak.addr).length := by simp [addrs_length]
          rw [ha, hl', hn, List.take_left, List.drop_left]
      · next hB =>
        split at hc
        · next B hV =>
          obtain ⟨ta, hta, hR, ha⟩ := vexOnly_sound hV h
          have he1 := execBlock_cons hsa he₂
          obtain ⟨t₁, l', he', hR', hl', hw'⟩ := block_sim n B A' (i :: is) js s ta s₂ _ hc hR he1
          refine ⟨t₁, (addrs j t).map .addr ++ l', ?_, hR', ?_, hw'⟩
          · exact execBlock_cons hta he'
          · simp only [txBlock, hB, hV]
            rw [ha, hl']
        · next hV =>
          split at hc
          · next B hG =>
            obtain ⟨hR, ha, hw⟩ := vgOnly_sound hG h hsa
            obtain ⟨t₁, l', he', hR', hl', hw'⟩ := block_sim n B A' is (j :: js) sa t s₂ l₂ hc hR he₂
            refine ⟨t₁, l', he', hR', ?_, hw'.trans hw⟩
            simp only [txBlock, hB, hV, hG, ha, List.map_nil, List.nil_append]
            exact hl'
          · cases hc
  | n + 1, A, A', [], j :: js, s, t, s₁, l, hc, h, he => by
    simp only [chkBlock] at hc
    obtain ⟨B, hV, hc⟩ := Option.bind_eq_some_iff.1 hc
    obtain ⟨ta, hta, hR, ha⟩ := vexOnly_sound hV h
    obtain ⟨t₁, l', he', hR', hl', hw'⟩ := block_sim n B A' [] js s ta s₁ l hc hR he
    refine ⟨t₁, (addrs j t).map .addr ++ l', ?_, hR', ?_, hw'⟩
    · exact execBlock_cons hta he'
    · simp only [txBlock, hV]; rw [ha, hl']
  | n + 1, A, A', i :: is, [], s, t, s₁, l, hc, h, he => by
    simp only [chkBlock] at hc
    obtain ⟨B, hG, hc⟩ := Option.bind_eq_some_iff.1 hc
    simp only [execBlock] at he
    split at he
    · cases he
    · next sa hsa =>
      obtain ⟨⟨s₂, l₂⟩, he₂, hl⟩ := Option.map_eq_some_iff.1 he
      cases hl
      obtain ⟨hR, ha, hw⟩ := vgOnly_sound hG h hsa
      obtain ⟨t₁, l', he', hR', hl', hw'⟩ := block_sim n B A' is [] sa t s₂ l₂ hc hR he₂
      refine ⟨t₁, l', he', hR', ?_, hw'.trans hw⟩
      simp only [txBlock, hG, ha, List.map_nil, List.nil_append]
      exact hl'

end AvxIfma
