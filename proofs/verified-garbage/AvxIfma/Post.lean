import AvxIfma.Rel

/-!
# After the frame

After the frame (`Mode.post`), the two machines agree on everything but the
vector registers and the bytes of the released frame that nothing has
written since, `A.dlen` of them from its base, which the original's regions
miss. Calls, returns and frames read neither: a call's return address may
overwrite the top of those bytes, and a frame's push lies above them.
-/

namespace AvxIfma

open VG VG.X86_64

/-- `s` with `v`'s vector registers. -/
def withVec (s v : State) : State :=
  { s with xmm := v.xmm, ymmHi := v.ymmHi, zmmHi := v.zmmHi, ymmH := v.ymmH, zmmHiH := v.zmmHiH }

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

/-- `s` with `v`'s vector registers and the memory `m`. -/
def mixed (s v : State) (m : Mem) : State := { withVec s v with mem := m }

theorem lose_congr {m m' : Mem} {a x : Addr} {n : Nat} {u : Nat → BitVec 64} (h : m x = m' x) :
    lose m a n u x = lose m' a n u x := by
  unfold lose; simp only [h]

theorem lose_out {m : Mem} {a x : Addr} {n : Nat} {u : Nat → BitVec 64} (h : ¬ (x - a).toNat < n) :
    lose m a n u x = m x := by
  unfold lose; dsimp only; rw [if_neg h]

variable {F : Region} {A : Abs} {s t : State}

/-- After the frame, what the machines agree on, and that the original's
regions miss the bytes they may not. -/
theorem Rel.post_srel (h : Rel F A s t) (hm : A.mode = .post) :
    t.gpr = s.gpr ∧ (∀ x, ¬ Region.Contains ⟨F.base, A.dlen⟩ x 1 → t.mem x = s.mem x) ∧
      t.wr = s.wr ∧ t.rd = s.rd ∧
      ∀ r ∈ s.rd ++ s.wr, ∀ x, r.Contains x 1 → ¬ Region.Contains ⟨F.base, A.dlen⟩ x 1 := by
  have sr := h.srel
  have hF : Fof F A = ⟨F.base, A.dlen⟩ := by simp [Fof, hm]
  rw [hF, hm] at sr
  simp only [δof, Wof] at sr
  exact ⟨funext fun r => sr.gpr' (Or.inl rfl), sr.mem, sr.wr, sr.rd, sr.sep⟩

/-- After the frame, the machines differ only in their vector registers and
memory. -/
theorem Rel.post_eq (h : Rel F A s t) (hm : A.mode = .post) : t = mixed s t t.mem := by
  obtain ⟨hg, -, hw, hrd, -⟩ := h.post_srel hm
  have sr := h.srel
  have hu := h.unkPost hm
  have hmx := h.mxcsr
  have hsy := h.syms
  obtain ⟨_, _, hcf, hzf, hsf, hof, _, _, _, _⟩ := sr
  cases t; cases s
  simp only [mixed, withVec, State.mk.injEq] at *
  subst_vars
  simp

theorem Val.get_withVec (s v : State) (hv : withVec s v = s) (w : Val) : w.get s = w.get v := by
  rw [← hv]; cases w with
  | reg r => cases r <;> rfl

/-- After the frame, a state of the original's that has its vector
registers, and one of the re-encoded code's that is it but for the vector
registers, `t`'s, and memory, which differs only in the `A'.dlen` bytes from
`F`'s base, are related as `A'` says, if the original's regions miss those
bytes and its stack pointer is `A'.top` above `F`'s base. -/
theorem Rel.mkPost (h : Rel F A s t) (hm : A.mode = .post) {A' : Abs} {s₁ : State} {m : Mem}
    (hm' : A'.mode = .post) (hr : A'.regs = A.regs) (hsl : A'.slots = A.slots)
    (hs : withVec s₁ s = s₁)
    (hmem : ∀ x, ¬ Region.Contains ⟨F.base, A'.dlen⟩ x 1 → m x = s₁.mem x)
    (hsep : ∀ r ∈ s₁.rd ++ s₁.wr, ∀ x, r.Contains x 1 → ¬ Region.Contains ⟨F.base, A'.dlen⟩ x 1)
    (hst : F.base.toNat + A'.top = (s₁.gpr .rsp).toNat) (hle : A'.dlen ≤ A'.top) :
    Rel F A' s₁ (mixed s₁ t m) := by
  have hsl0 := h.slotsLen
  rw [hm] at hsl0
  simp only [reduceCtorEq, ite_false, List.length_eq_zero_iff] at hsl0
  have hF : Fof F A' = ⟨F.base, A'.dlen⟩ := by simp [Fof, hm']
  refine ⟨?_, rfl, rfl, fun e => absurd hm' e, fun _ => ⟨hst, hle⟩, fun e => absurd hm' e,
    fun _ => rfl, by rw [hr]; exact h.regsLen, by rw [hm', hsl, hsl0]; rfl, ?_, ?_⟩
  · rw [hF, hm']
    exact ⟨fun _ _ => rfl, by simp [mixed, withVec, δof], rfl, rfl, rfl, rfl, rfl,
      by simp [mixed, withVec, Wof], hmem, hsep⟩
  · intro p w hw
    rw [Val.get_withVec s₁ s hs]
    have e : A'.reg p = A.reg p := by simp [Abs.reg, hr]
    exact h.vreg p w (e ▸ hw)
  · intro k w hw
    simp [Abs.slot, hsl, hsl0] at hw

/-- After the frame, a call: its return address, in the 8 bytes below the
stack pointer, is the same on both, and they are outside the bytes the
machines may disagree on from then on. -/
theorem Rel.callPost (h : Rel F A s t) (hm : A.mode = .post) (h8 : 8 ≤ A.top) {sc : State}
    (hc : call s = some sc) :
    ∃ tc, call t = some tc ∧ Rel F A.callee sc tc ∧ tc.gpr .rsp = sc.gpr .rsp ∧
      tc.mem.readW (tc.gpr .rsp) 64 = sc.mem.readW (sc.gpr .rsp) 64 := by
  obtain ⟨-, hmem, -, -, hsep⟩ := h.post_srel hm
  obtain ⟨hst, hle⟩ := h.stack hm
  have ht := h.post_eq hm
  have hsc := (Option.some.inj hc).symm
  refine ⟨mixed sc t (t.mem.writeW (s.gpr .rsp - 8) (s.unknowns 0)), ?_, ?_, by rw [hsc]; rfl, ?_⟩
  · conv => lhs; rw [ht]
    rw [hsc]; rfl
  · subst hsc
    refine h.mkPost hm hm rfl rfl rfl (fun x hx => ?_) (fun r hr x hx => ?_) ?_ ?_
    · simp only [Abs.callee] at hx
      simp only [Mem.writeW, write_apply]
      split
      · rfl
      · next hn =>
        refine hmem x fun hc => hx ?_
        simp only [Region.Contains] at hc hn ⊢
        have : (s.gpr .rsp).toNat ≥ 8 := by omega
        refine Nat.le_min.2 ⟨hc, ?_⟩
        bv_omega
    · simp only [Abs.callee, Region.Contains] at hx ⊢
      have := hsep r hr x hx
      simp only [Region.Contains] at this
      omega
    · simp only [Abs.callee, State.setReg, ↓reduceIte]
      bv_omega
    · simp only [Abs.callee]; omega
  · subst hsc
    refine readW_congr fun k hk => ?_
    simp only [mixed, withVec, Mem.writeW, write_apply, State.setReg, ↓reduceIte]
    have hk' : k < 8 := hk
    repeat' split
    all_goals first | rfl | (exfalso; bv_omega)

/-- After the frame, a return, from the state `sc` and `tc` the call left,
which hold the same return address: the 8 bytes above the stack pointer
are outside the bytes the machines may disagree on. -/
theorem Rel.retPost (h : Rel F A s t) (hm : A.mode = .post) {sc tc s₁ : State}
    (hr : tc.gpr .rsp = sc.gpr .rsp) (ha : tc.mem.readW (tc.gpr .rsp) 64 = sc.mem.readW (sc.gpr .rsp) 64)
    (hret : ret sc s = some s₁) {T : Nat} (hT : F.base.toNat + T = (s₁.gpr .rsp).toNat)
    (hT' : A.top + 8 = T) :
    ∃ t₁, ret tc t = some t₁ ∧ Rel F { A with top := T } s₁ t₁ := by
  obtain ⟨hg, hmem, -, -, hsep⟩ := h.post_srel hm
  obtain ⟨hst, hle⟩ := h.stack hm
  unfold X86_64.ret at hret
  split at hret
  · next hc =>
    cases hret
    obtain ⟨hrs, hra⟩ := hc
    have hst' := hT
    simp only [State.setReg, ↓reduceIte] at hst'
    have ht := h.post_eq hm
    refine ⟨mixed (s.setReg .rsp (s.gpr .rsp + 8)) t t.mem, ?_, ?_⟩
    · unfold X86_64.ret
      have htr : t.gpr .rsp = s.gpr .rsp := by rw [hg]
      have hra' : t.mem.readW (t.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64 := by
        rw [htr]
        refine readW_congr fun k hk => hmem _ fun hc => ?_
        simp only [Region.Contains] at hc
        bv_omega
      rw [if_pos ⟨by rw [htr, hrs, hr], by rw [hra', hra, ha]⟩]
      conv => lhs; rw [ht]
      rfl
    · refine h.mkPost hm hm rfl rfl rfl (fun x hx => hmem x hx) hsep hT (by show A.dlen ≤ T; omega)
  · cases hret

/-- After the frame, the push of a frame of `n` bytes below the bytes the
machines may disagree on. -/
theorem Rel.allocPost (h : Rel F A s t) (hm : A.mode = .post) {n : Nat} {sp : State}
    (hp : push (.alloc n) s = some sp) (hn : A.dlen + n ≤ A.top) :
    ∃ tp, push (.alloc n) t = some tp ∧ Rel F { A with top := A.top - n } sp tp ∧
      tp.gpr .rsp = sp.gpr .rsp ∧ tp.wr = sp.wr := by
  obtain ⟨hg, hmem, hw, -, hsep⟩ := h.post_srel hm
  obtain ⟨hst, hle⟩ := h.stack hm
  have ht := h.post_eq hm
  simp only [push] at hp
  split at hp
  · next hc =>
    have hsp := (Option.some.inj hp).symm
    refine ⟨mixed sp t t.mem, ?_, ?_, by rw [hsp]; rfl, by rw [hsp]; rfl⟩
    · conv => lhs; rw [ht]
      simp only [push]
      split
      · rw [hsp]; rfl
      · next hn => exact absurd hc hn
    · subst hsp
      refine h.mkPost hm hm rfl rfl rfl hmem (fun r hr x hx => ?_) ?_ (by show A.dlen ≤ A.top - n; omega)
      · simp only [List.mem_append, List.mem_cons] at hr
        rcases hr with hr | hr | hr
        · exact hsep r (List.mem_append_left _ hr) x hx
        · subst hr
          simp only [Region.Contains] at hx ⊢
          have := hc.2.2.2
          bv_omega
        · exact hsep r (List.mem_append_right _ hr) x hx
      · show F.base.toNat + (A.top - n) = _
        simp only [State.setReg, ↓reduceIte]
        have := hc.2.2.2
        bv_omega
  · cases hp

/-- After the frame, the release of a frame of `n` bytes: both lose the same
bytes of it, which agree. -/
theorem Rel.freePost (h : Rel F A s t) (hm : A.mode = .post) {n : Nat} {sp tp s₁ : State}
    (hr : tp.gpr .rsp = sp.gpr .rsp) (hw : tp.wr = sp.wr)
    (hpop : pop (.free n) sp s = some s₁) {T : Nat} (hT : F.base.toNat + T = (s₁.gpr .rsp).toNat)
    (hT' : A.top ≤ T) :
    ∃ t₁, pop (.free n) tp t = some t₁ ∧ Rel F { A with top := T } s₁ t₁ := by
  obtain ⟨hg, hmem, hwr, -, hsep⟩ := h.post_srel hm
  obtain ⟨hst, hle⟩ := h.stack hm
  have ht := h.post_eq hm
  simp only [pop] at hpop
  split at hpop
  · next hc =>
    have hs₁ := (Option.some.inj hpop).symm
    refine ⟨mixed s₁ t (lose t.mem (s.gpr .rsp) n s.unknowns), ?_, ?_⟩
    · have htr : t.gpr .rsp = s.gpr .rsp := by rw [hg]
      simp only [pop]
      rw [if_pos ⟨hc.1, hc.2.1, hc.2.2.1, by rw [htr, hr, hc.2.2.2.1], by rw [hwr, hw, hc.2.2.2.2.1],
        by rw [hr, hw]; exact hc.2.2.2.2.2⟩]
      conv => lhs; rw [ht]
      rw [hs₁]; rfl
    · subst hs₁
      refine h.mkPost hm hm rfl rfl rfl (fun x hx => lose_congr (hmem x hx))
        (fun r hr x hx => hsep r ?_ x hx) hT (by show A.dlen ≤ T; omega)
      simp only [List.mem_append] at hr ⊢
      rcases hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr (List.mem_of_mem_tail hr)
  · cases hpop

/-- After the frame, the pop of one register from a frame of 8 bytes: both
read the same bytes, which agree, and lose the same bytes of it. -/
theorem Rel.pop1Post (h : Rel F A s t) (hm : A.mode = .post) {r : Reg} {sp tp s₁ : State}
    (hr : tp.gpr .rsp = sp.gpr .rsp) (hw : tp.wr = sp.wr)
    (hpop : pop (.pop r 1) sp s = some s₁) {T : Nat} (hT : F.base.toNat + T = (s₁.gpr .rsp).toNat)
    (hT' : A.top ≤ T) :
    ∃ t₁, pop (.pop r 1) tp t = some t₁ ∧ Rel F { A with top := T } s₁ t₁ := by
  obtain ⟨hg, hmem, hwr, -, hsep⟩ := h.post_srel hm
  obtain ⟨hst, hle⟩ := h.stack hm
  have ht := h.post_eq hm
  have htr : t.gpr .rsp = s.gpr .rsp := by rw [hg]
  simp only [pop] at hpop
  split at hpop
  · next hc =>
    have hs₁ := (Option.some.inj hpop).symm
    have hhd : s.wr.head? = some ⟨s.gpr .rsp, 8⟩ := by
      rw [hc.2.2.2.1, hc.2.2.1]; exact hc.2.2.2.2
    have hrd : t.mem.readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64 := by
      refine readW_congr fun k hk => hmem _ (hsep ⟨s.gpr .rsp, 8⟩
        (List.mem_append_right _ (List.mem_of_mem_head? hhd)) _ ?_)
      have hk' : k < 8 := hk
      simp only [Region.Contains]
      bv_omega
    refine ⟨mixed s₁ t (lose t.mem (s.gpr .rsp) 8 s.unknowns), ?_, ?_⟩
    · simp only [pop]
      rw [if_pos ⟨hc.1, hc.2.1, by rw [htr, hr, hc.2.2.1], by rw [hwr, hw, hc.2.2.2.1],
        by rw [hr, hw]; exact hc.2.2.2.2⟩]
      rw [hs₁]
      conv => lhs; rw [ht]
      simp only [popReg, mixed, withVec, State.setReg]
      rw [hrd]
    · subst hs₁
      refine h.mkPost hm hm rfl rfl rfl (fun x hx => lose_congr (hmem x hx))
        (fun r hr x hx => hsep r ?_ x hx) hT (by show A.dlen ≤ T; omega)
      simp only [List.mem_append] at hr ⊢
      rcases hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr (List.mem_of_mem_tail hr)
  · cases hpop

/-- A frame `alloc`ed and then `free`d leaves the stack pointer where it was. -/
theorem alloc_free_rsp {n m : Nat} {s sp s₂ s₁ : State} (hp : push (.alloc n) s = some sp)
    (hq : pop (.free m) sp s₂ = some s₁) : s₁.gpr .rsp = s.gpr .rsp := by
  simp only [push] at hp
  split at hp
  · cases hp
    simp only [pop] at hq
    split at hq
    · next hc =>
      cases hq
      obtain ⟨-, -, -, hr, -, hh⟩ := hc
      have hnm : n = m := (Region.mk.inj (Option.some.inj (show some _ = some _ from hh))).2
      subst hnm
      show s₂.gpr .rsp + BitVec.ofNat 64 n = s.gpr .rsp
      rw [hr]
      show s.gpr .rsp - BitVec.ofNat 64 n + BitVec.ofNat 64 n = s.gpr .rsp
      bv_omega
    · cases hq
  · cases hp

end AvxIfma
