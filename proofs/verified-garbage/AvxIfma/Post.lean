import AvxIfma.Rel

/-!
# After the frame

After the frame (`Mode.post`), the two machines agree on everything but the
vector registers. Calls, returns and frames read none, so they keep that.
-/

namespace AvxIfma

open VG VG.X86_64

/-- `s` with `v`'s vector registers. -/
def withVec (s v : State) : State :=
  { s with xmm := v.xmm, ymmHi := v.ymmHi, zmmHi := v.zmmHi, ymmH := v.ymmH, zmmHiH := v.zmmHiH }

theorem withVec_self (s : State) : withVec s s = s := rfl

theorem pushRegs_withVec (v : State) : ∀ (s : State) (rs : List Reg),
    pushRegs (withVec s v) rs = withVec (pushRegs s rs) v
  | _, [] => rfl
  | s, r :: rs => pushRegs_withVec v { s.setReg .rsp (s.gpr .rsp - 8) with
      mem := s.mem.writeW (s.gpr .rsp - 8) (s.gpr r) } rs

theorem popReg_withVec (v : State) (r : Reg) : ∀ (s : State) (k : Nat),
    popReg (withVec s v) r k = withVec (popReg s r k) v
  | _, 0 => rfl
  | s, k + 1 => popReg_withVec v r
      ((s.setReg r (s.mem.readW (s.gpr .rsp) 64)).setReg .rsp (s.gpr .rsp + 8)) k

theorem push_withVec (i : Instr) (s v : State) : push i (withVec s v) = (push i s).map (withVec · v) := by
  cases i <;> try rfl
  case alloc bytes =>
    simp only [push, withVec]
    split <;> rename_i h
    · exact if_pos h
    · exact if_neg h
  case push rs =>
    simp only [push]
    rw [pushRegs_withVec]
    simp only [withVec]
    split <;> rename_i h
    · exact if_pos h
    · exact if_neg h

theorem pop_withVec (j : Instr) (s₁ s₂ v₁ v₂ : State) :
    pop j (withVec s₁ v₁) (withVec s₂ v₂) = (pop j s₁ s₂).map (withVec · v₂) := by
  cases j <;> try rfl
  case pop r k =>
    simp only [pop]
    rw [popReg_withVec]
    simp only [withVec]
    split <;> rename_i h
    · exact if_pos h
    · exact if_neg h
  case free bytes =>
    simp only [pop, withVec]
    split <;> rename_i h
    · exact if_pos h
    · exact if_neg h

theorem call_withVec (s v : State) : call (withVec s v) = (call s).map (withVec · v) := rfl

theorem ret_withVec (s₁ s₂ v₁ v₂ : State) :
    ret (withVec s₁ v₁) (withVec s₂ v₂) = (ret s₁ s₂).map (withVec · v₂) := by
  simp only [ret, withVec]
  split <;> rename_i h
  · exact if_pos h
  · exact if_neg h

/-- A return reads the state it returns from only for its stack pointer and
return address. -/
theorem ret_congr {s₁ t₁ : State} (s₂ : State) (hr : t₁.gpr .rsp = s₁.gpr .rsp)
    (ha : t₁.mem.readW (t₁.gpr .rsp) 64 = s₁.mem.readW (s₁.gpr .rsp) 64) : ret t₁ s₂ = ret s₁ s₂ := by
  unfold ret; rw [ha, hr]

/-- A pop reads the state after its push only for its stack pointer and
writable regions. -/
theorem pop_congr {s₁ t₁ : State} (j : Instr) (s₂ : State) (hr : t₁.gpr .rsp = s₁.gpr .rsp)
    (hw : t₁.wr = s₁.wr) : pop j t₁ s₂ = pop j s₁ s₂ := by
  cases j <;> try rfl
  all_goals simp only [pop, hr, hw]

theorem addrs_withVec (i : Instr) (s v : State) : addrs i (withVec s v) = addrs i s := by
  cases i <;> (try (rename_i src; cases src)) <;> rfl

/-- What a push leaves of the writable regions. -/
theorem push_wr {i : Instr} {s s₁ : State} (h : push i s = some s₁) : s₁.wr.tail = s.wr := by
  cases i <;> simp only [push, reduceCtorEq] at h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · cases h

theorem pop_wr {j : Instr} {s₁ s₂ s' : State} (h : pop j s₁ s₂ = some s') : s'.wr = s₂.wr.tail := by
  cases j <;> simp only [pop, reduceCtorEq] at h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · cases h

theorem pop_rsp {j : Instr} {s₁ s₂ s' : State} (h : pop j s₁ s₂ = some s') :
    s₂.gpr .rsp = s₁.gpr .rsp ∧ s₂.wr = s₁.wr := by
  cases j <;> simp only [pop, reduceCtorEq] at h
  · split at h
    · next hc => exact ⟨hc.2.2.1, hc.2.2.2.1⟩
    · cases h
  · split at h
    · next hc => exact ⟨hc.2.2.2.1, hc.2.2.2.2.1⟩
    · cases h

variable {F : Region} {A : Abs} {s t : State}

theorem Rel.post_srel (h : Rel F A s t) (hm : A.mode = .post) :
    t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.wr = s.wr ∧ t.rd = s.rd := by
  have sr := h.srel
  rw [hm] at sr
  simp only [Fof, δof, Wof, List.nil_append] at sr
  refine ⟨funext fun r => sr.gpr' (Or.inl rfl), funext fun x => sr.mem x ?_, sr.wr, sr.rd⟩
  simp [Region.Contains]

/-- After the frame, the machines differ only in their vector registers. -/
theorem Rel.post_eq (h : Rel F A s t) (hm : A.mode = .post) : t = withVec s t := by
  obtain ⟨hg, hmem, hw, hrd⟩ := h.post_srel hm
  have sr := h.srel
  have hu := h.unkPost hm
  have hmx := h.mxcsr
  have hsy := h.syms
  obtain ⟨_, _, hcf, hzf, hsf, hof, _, _, _, _⟩ := sr
  cases t; cases s
  simp only [withVec, State.mk.injEq] at *
  subst_vars
  simp

theorem Val.get_withVec (s v : State) (hv : withVec s v = s) (w : Val) : w.get s = w.get v := by
  rw [← hv]; cases w with
  | reg r => cases r <;> rfl
  | zero => rfl

/-- After the frame, an instruction that does not touch the vector
registers keeps the relation. -/
theorem Rel.post_step (h : Rel F A s t) (hm : A.mode = .post) (s₁ : State) (hv : withVec s₁ s = s₁) :
    Rel F A s₁ (withVec s₁ t) := by
  have hsl := h.slotsLen
  rw [hm] at hsl
  simp only [reduceCtorEq, ite_false, List.length_eq_zero_iff] at hsl
  refine ⟨?_, rfl, rfl, fun e => absurd hm e, fun e => absurd hm e, fun e => absurd hm e,
    fun _ => rfl, h.regsLen, by rw [hm, hsl]; rfl, ?_, ?_⟩
  · rw [hm]
    simp only [Fof, δof, Wof, List.nil_append]
    refine ⟨fun _ _ => rfl, by simp [withVec], rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
    intro _ _ _ _; simp [Region.Contains]
  · intro p w hw
    rw [Val.get_withVec s₁ s hv]
    exact h.vreg p w hw
  · intro k w hw
    simp [Abs.slot, hsl] at hw

end AvxIfma
