module
public import VerifiedGarbage.Spec.MlDsa
@[expose] public section

/-!
# FIPS 204's `RejNTTPoly` and `RejBoundedPoly`, in closed form

`RejNTTPoly` (Algorithm 30) keeps the first 256 coefficients its 3-byte
groups accept (`accepted`), or fails if its bytes hold fewer
(`rejNTTLoop_eq`). The groups of a longer output extend those of a shorter
one (`accepted_take_prefix`), so any output long enough gives the same
polynomial. `RejBoundedPoly` (Algorithm 31) does the same with the nibbles
each byte's `CoeffFromHalfByte` accepts, low first (`etaAccepted`,
`rejBoundedLoop_eq`).
-/

open VG VG.Spec.MlDsa

namespace rind.spec.mldsa

/-- The coefficients `CoeffFromThreeBytes` accepts from `out`'s whole 3-byte
groups, in order. -/
def accepted : List Byte → List Zq
  | s₀ :: s₁ :: s₂ :: out => (coeffFromThreeBytes s₀ s₁ s₂).toList ++ accepted out
  | _ => []

theorem accepted_short (l : List Byte) (h : l.length < 3) : accepted l = [] := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl

theorem rejNTTLoop_short (a : List Zq) (out : List Byte) (h : out.length < 3) :
    rejNTTLoop a out = if a.length ≥ n then some a else none := by
  match out, h with
  | [], _ => simp [rejNTTLoop]
  | [_], _ => simp [rejNTTLoop]
  | [_, _], _ => simp [rejNTTLoop]

/-- `RejNTTPoly`'s loop, from `a` coefficients so far, keeps the first 256 of
those and the ones `out` adds, if there are that many. -/
theorem rejNTTLoop_eq : ∀ (out : List Byte) (a : List Zq), a.length ≤ 256 →
    rejNTTLoop a out = if 256 ≤ (a ++ accepted out).length then some ((a ++ accepted out).take 256) else none
  | s₀ :: s₁ :: s₂ :: out, a, ha => by
    rw [rejNTTLoop]
    by_cases h : a.length ≥ n
    · rw [ite_eq_left h]
      have h256 : a.length = 256 := by simp only [n] at h; omega
      rw [ite_eq_left (by simp; omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    · rw [ite_eq_right h, accepted]
      simp only [n] at h
      cases hcf : coeffFromThreeBytes s₀ s₁ s₂ with
      | none =>
        simp only [Option.toList_none, List.nil_append]
        exact rejNTTLoop_eq out a (by omega)
      | some c =>
        simp only [Option.toList_some, ← List.append_assoc]
        exact rejNTTLoop_eq out (a ++ [c]) (by simp; omega)
  | [], a, ha => by
    rw [rejNTTLoop_short a [] (by simp), accepted_short [] (by simp), List.append_nil]
    by_cases h : 256 ≤ a.length
    · rw [ite_eq_left (by simp only [n]; omega), ite_eq_left h, List.take_of_length_le (by omega)]
    · rw [ite_eq_right (by simp only [n]; omega), ite_eq_right h]
  | [x], a, ha => by
    rw [rejNTTLoop_short a [x] (by simp), accepted_short [x] (by simp), List.append_nil]
    by_cases h : 256 ≤ a.length
    · rw [ite_eq_left (by simp only [n]; omega), ite_eq_left h, List.take_of_length_le (by omega)]
    · rw [ite_eq_right (by simp only [n]; omega), ite_eq_right h]
  | [x, y], a, ha => by
    rw [rejNTTLoop_short a [x, y] (by simp), accepted_short [x, y] (by simp), List.append_nil]
    by_cases h : 256 ≤ a.length
    · rw [ite_eq_left (by simp only [n]; omega), ite_eq_left h, List.take_of_length_le (by omega)]
    · rw [ite_eq_right (by simp only [n]; omega), ite_eq_right h]

/-- Whole groups, then more bytes: the coefficients of each, in turn. -/
theorem accepted_append : ∀ (A B : List Byte), A.length % 3 = 0 →
    accepted (A ++ B) = accepted A ++ accepted B
  | s₀ :: s₁ :: s₂ :: A, B, h => by
    simp only [List.cons_append, accepted]
    rw [accepted_append A B (by simp at h; omega), List.append_assoc]
  | [], B, _ => by simp [accepted]
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h

/-- A shorter output's groups are the first of a longer one's. -/
theorem accepted_take_prefix : ∀ (S : List Byte) (L L' : Nat), L ≤ L' →
    accepted (S.take L) <+: accepted (S.take L')
  | s₀ :: s₁ :: s₂ :: S, L, L', h => by
    by_cases hL : L < 3
    · rw [accepted_short _ (by simp; omega)]
      exact List.nil_prefix
    · obtain ⟨M, rfl⟩ : ∃ M, L = M + 3 := ⟨L - 3, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', L' = M' + 3 := ⟨L' - 3, by omega⟩
      simp only [List.take_succ_cons, accepted]
      exact List.prefix_append_right_inj _ |>.2 (accepted_take_prefix S M M' (by omega))
  | [], _, _, _ => by simp [accepted]
  | [x], L, _, _ => by rw [accepted_short _ (by simp; omega)]; exact List.nil_prefix
  | [x, y], L, _, _ => by rw [accepted_short _ (by simp; omega)]; exact List.nil_prefix

/-- `RejNTTPoly`'s loop, run on enough output, is the first 256 coefficients of
any longer output. -/
theorem rejNTTLoop_take (S : List Byte) (bound L : Nat) (hL : bound ≤ L) (a : List Zq)
    (h : rejNTTLoop [] (S.take bound) = some a) :
    256 ≤ (accepted (S.take L)).length ∧ a = (accepted (S.take L)).take 256 := by
  rw [rejNTTLoop_eq _ [] (by simp), List.nil_append] at h
  by_cases h256 : 256 ≤ (accepted (S.take bound)).length
  · simp only [h256, ite_true, Option.some.injEq] at h
    subst h
    obtain ⟨T, hT⟩ := accepted_take_prefix S bound L hL
    rw [← hT]
    exact ⟨by simp; omega, by rw [List.take_append_of_le_length h256]⟩
  · simp only [h256, ite_false, reduceCtorEq] at h

/-- Any output with 256 accepted coefficients gives `RejNTTPoly`'s loop's
result, whether shorter or longer than the bound it ran within. -/
theorem rejNTTLoop_any (S : List Byte) (bound L : Nat) (a : List Zq)
    (h : rejNTTLoop [] (S.take bound) = some a) (hL : 256 ≤ (accepted (S.take L)).length) :
    a = (accepted (S.take L)).take 256 := by
  by_cases hbl : bound ≤ L
  · exact (rejNTTLoop_take S bound L hbl a h).2
  · rw [rejNTTLoop_eq _ [] (by simp), List.nil_append] at h
    by_cases h256 : 256 ≤ (accepted (S.take bound)).length
    · simp only [h256, ite_true, Option.some.injEq] at h
      subst h
      obtain ⟨T, hT⟩ := accepted_take_prefix S L bound (by omega)
      rw [← hT, List.take_append_of_le_length hL]
    · simp only [h256, ite_false, reduceCtorEq] at h

/-! ## `RejBoundedPoly` -/

/-- The coefficients `CoeffFromHalfByte` accepts from each byte of `out`, low
nibble first. -/
def etaAccepted (η : Nat) (out : List Byte) : List Int :=
  out.flatMap fun z => (coeffFromHalfByte η (z.toNat % 16)).toList ++ (coeffFromHalfByte η (z.toNat / 16)).toList

theorem etaAccepted_cons (η : Nat) (z : Byte) (out : List Byte) :
    etaAccepted η (z :: out) = (coeffFromHalfByte η (z.toNat % 16)).toList ++
      (coeffFromHalfByte η (z.toNat / 16)).toList ++ etaAccepted η out := by
  simp [etaAccepted]

theorem etaAccepted_append (η : Nat) (A B : List Byte) :
    etaAccepted η (A ++ B) = etaAccepted η A ++ etaAccepted η B := by
  simp [etaAccepted]

/-- Once 256 coefficients are in, more do not change the first 256. -/
theorem take_full {α : Type} (X Y : List α) (hX : 256 ≤ X.length) :
    (if 256 ≤ (X ++ Y).length then some ((X ++ Y).take 256) else none) = some (X.take 256) := by
  rw [ite_eq_left (by simp; omega), List.take_append_of_le_length hX]

/-- `RejBoundedPoly`'s loop, from `a` coefficients so far, keeps the first 256
of those and the ones `out` adds, if there are that many. -/
theorem rejBoundedLoop_eq (η : Nat) : ∀ (out : List Byte) (a : List Int), a.length ≤ 256 →
    rejBoundedLoop η a out =
      if 256 ≤ (a ++ etaAccepted η out).length then some ((a ++ etaAccepted η out).take 256) else none
  | [], a, ha => by
    simp only [rejBoundedLoop, etaAccepted, List.flatMap_nil, List.append_nil]
    by_cases h : 256 ≤ a.length
    · rw [ite_eq_left (by simp only [n]; omega), ite_eq_left h, List.take_of_length_le (by omega)]
    · rw [ite_eq_right (by simp only [n]; omega), ite_eq_right h]
  | z :: out, a, ha => by
    rw [rejBoundedLoop]
    by_cases h : a.length ≥ n
    · rw [ite_eq_left h]
      have h256 : a.length = 256 := by simp only [n] at h; omega
      rw [take_full _ _ (by omega), List.take_of_length_le (by omega)]
    · rw [ite_eq_right h, etaAccepted_cons]
      simp only [n] at h
      cases h0 : coeffFromHalfByte η (z.toNat % 16) with
      | none =>
        cases h1 : coeffFromHalfByte η (z.toNat / 16) with
        | none =>
          simp only [Option.toList_none, List.nil_append]
          exact rejBoundedLoop_eq η out a (by omega)
        | some y =>
          simp only [Option.toList_none, Option.toList_some, List.nil_append, n,
            ite_eq_left (show a.length < 256 by omega), ← List.append_assoc]
          exact rejBoundedLoop_eq η out (a ++ [y]) (by simp; omega)
      | some x =>
        cases h1 : coeffFromHalfByte η (z.toNat / 16) with
        | none =>
          simp only [Option.toList_none, Option.toList_some, List.append_nil, ← List.append_assoc]
          exact rejBoundedLoop_eq η out (a ++ [x]) (by simp; omega)
        | some y =>
          simp only [Option.toList_some, n]
          by_cases hl : (a ++ [x]).length < 256
          · rw [ite_eq_left hl]
            simp only [← List.append_assoc]
            exact rejBoundedLoop_eq η out (a ++ [x] ++ [y]) (by simp at hl ⊢; omega)
          · rw [ite_eq_right hl, rejBoundedLoop_eq η out (a ++ [x]) (by simp; omega),
              take_full _ _ (by simp at hl ⊢; omega)]
            have e : a ++ ([x] ++ [y] ++ etaAccepted η out) = (a ++ [x]) ++ ([y] ++ etaAccepted η out) := by
              simp
            simp only [e]
            rw [take_full _ _ (by simp at hl ⊢; omega)]

/-- A shorter output's coefficients are the first of a longer one's. -/
theorem etaAccepted_take_prefix (η : Nat) (S : List Byte) (L L' : Nat) (h : L ≤ L') :
    etaAccepted η (S.take L) <+: etaAccepted η (S.take L') := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, etaAccepted_append]
  exact List.prefix_append _ _

/-- `RejBoundedPoly`'s loop, run on enough output, is the first 256
coefficients of any longer output. -/
theorem rejBoundedLoop_take (η : Nat) (S : List Byte) (bound L : Nat) (hL : bound ≤ L) (a : List Int)
    (h : rejBoundedLoop η [] (S.take bound) = some a) :
    256 ≤ (etaAccepted η (S.take L)).length ∧ a = (etaAccepted η (S.take L)).take 256 := by
  rw [rejBoundedLoop_eq _ _ [] (by simp), List.nil_append] at h
  by_cases h256 : 256 ≤ (etaAccepted η (S.take bound)).length
  · simp only [h256, ite_true, Option.some.injEq] at h
    subst h
    obtain ⟨T, hT⟩ := etaAccepted_take_prefix η S bound L hL
    rw [← hT]
    exact ⟨by simp; omega, by rw [List.take_append_of_le_length h256]⟩
  · simp only [h256, ite_false, reduceCtorEq] at h

/-- Any output with 256 accepted coefficients gives `RejBoundedPoly`'s loop's
result, whether shorter or longer than the bound it ran within. -/
theorem rejBoundedLoop_any (η : Nat) (S : List Byte) (bound L : Nat) (a : List Int)
    (h : rejBoundedLoop η [] (S.take bound) = some a) (hL : 256 ≤ (etaAccepted η (S.take L)).length) :
    a = (etaAccepted η (S.take L)).take 256 := by
  by_cases hbl : bound ≤ L
  · exact (rejBoundedLoop_take η S bound L hbl a h).2
  · rw [rejBoundedLoop_eq _ _ [] (by simp), List.nil_append] at h
    by_cases h256 : 256 ≤ (etaAccepted η (S.take bound)).length
    · simp only [h256, ite_true, Option.some.injEq] at h
      subst h
      obtain ⟨T, hT⟩ := etaAccepted_take_prefix η S L bound (by omega)
      rw [← hT, List.take_append_of_le_length hL]
    · simp only [h256, ite_false, reduceCtorEq] at h

/-- `RejBoundedPoly`'s coefficients are its loop's. -/
theorem rejBoundedPoly_some (η bound : Nat) (ρ : List Byte) (p : IPoly) (h : rejBoundedPoly η bound ρ = some p) :
    ∃ A, rejBoundedLoop η [] (H ρ bound) = some A ∧ ∀ k < 256, p[k]! = A[k]! := by
  unfold rejBoundedPoly at h
  cases hA : rejBoundedLoop η [] (H ρ bound) with
  | none => rw [hA] at h; cases h
  | some A =>
    rw [hA] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have hlen : 256 ≤ A.length := by
      rw [rejBoundedLoop_eq _ _ [] (by simp), List.nil_append] at hA
      by_cases h256 : 256 ≤ (etaAccepted η (H ρ bound)).length
      · simp only [h256, ite_true, Option.some.injEq] at hA
        subst hA
        simp; omega
      · simp only [h256, ite_false, reduceCtorEq] at hA
    refine ⟨A, rfl, fun k hk => ?_⟩
    rw [getElem!_pos _ k (by simpa [n] using hk), getElem!_pos A k (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < A.length by omega)]

/-- `CoeffFromHalfByte`'s coefficients lie in `[-η, η]`. -/
theorem etaAccepted_bound (η : Nat) (hη : η = 2 ∨ η = 4) (out : List Byte) :
    ∀ x ∈ etaAccepted η out, -(η : Int) ≤ x ∧ x ≤ η := by
  have half : ∀ b x, x ∈ (coeffFromHalfByte η b).toList → -(η : Int) ≤ x ∧ x ≤ η := by
    intro b x hx
    rcases hη with rfl | rfl
    · by_cases h : b < 15
      · simp [coeffFromHalfByte, h] at hx; omega
      · simp [coeffFromHalfByte, h] at hx
    · by_cases h : b < 9
      · simp [coeffFromHalfByte, h] at hx; omega
      · simp [coeffFromHalfByte, h] at hx
  intro x hx
  simp only [etaAccepted, List.mem_flatMap, List.mem_append] at hx
  obtain ⟨z, _, hz | hz⟩ := hx
  · exact half _ _ hz
  · exact half _ _ hz

/-- `RejBoundedPoly`'s coefficients lie in `[-η, η]`. -/
theorem rejBoundedPoly_bound (η bound : Nat) (hη : η = 2 ∨ η = 4) (ρ : List Byte) (p : IPoly)
    (h : rejBoundedPoly η bound ρ = some p) : ∀ k < 256, -(η : Int) ≤ p[k]! ∧ p[k]! ≤ (η : Int) := by
  obtain ⟨A, hA, hp⟩ := rejBoundedPoly_some η bound ρ p h
  rw [rejBoundedLoop_eq _ _ [] (by simp), List.nil_append] at hA
  by_cases h256 : 256 ≤ (etaAccepted η (H ρ bound)).length
  · simp only [h256, ite_true, Option.some.injEq] at hA
    intro k hk
    rw [hp k hk, ← hA, getElem!_pos _ k (by simp; omega)]
    exact etaAccepted_bound η hη _ _ (List.mem_of_mem_take (List.getElem_mem _))
  · simp only [h256, ite_false, reduceCtorEq] at hA

end rind.spec.mldsa
