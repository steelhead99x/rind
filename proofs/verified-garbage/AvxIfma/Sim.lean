import AvxIfma.Block
import AvxIfma.Post

/-!
# Code the checker accepts

If `chkCode c A c' = some A'`, then from states `Rel` relates as `A` says,
whenever the original `c` runs, the re-encoded `c'` runs too, ending in states
related as `A'` says (`sim`). Its trace is the original's with the frame's
slots' addresses between, as `TR` says, a relation that determines the
re-encoded code's trace from the original's (`TR.det`): so if the original is
constant time, so is the re-encoded code.
-/

namespace AvxIfma

open VG VG.X86_64

/-! ## Loops -/

theorem loopFix_spec {f : Abs → Option Abs} : ∀ {n : Nat} {A I : Abs}, loopFix f n A = some I →
    ∃ O, f I = some O ∧ O.le I = true
  | 0, _, _, h => by simp [loopFix] at h
  | n + 1, A, I, h => by
    simp only [loopFix] at h
    obtain ⟨O, hO, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · next hle => cases h; exact ⟨O, hO, hle⟩
    · exact loopFix_spec h

theorem le_getD : ∀ {l m : List (Option Val)}, l.length = m.length →
    (List.zip l m).all (fun (a, b) => b.isNone || a == b) = true →
    ∀ (i : Nat) (v : Val), m.getD i none = some v → l.getD i none = some v
  | [], [], _, _, i, v, hv => by simp at hv
  | [], _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _ => by simp at hl
  | a :: l, b :: m, hl, h, i, v, hv => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Bool.or_eq_true,
      Option.isNone_iff_eq_none, beq_iff_eq] at h
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at hv ⊢
      rcases h.1 with h1 | h1
      · rw [h1] at hv; cases hv
      · rw [h1]; exact hv
    | succ i =>
      simp only [List.getD_cons_succ] at hv ⊢
      exact le_getD (by simpa using hl) h.2 i v hv

variable {F : Region}

/-- Knowing less keeps the relation. -/
theorem Rel.weaken {A B : Abs} {s t : State} (h : Rel F A s t) (hle : A.le B = true) : Rel F B s t := by
  simp only [Abs.le, Bool.and_eq_true, beq_iff_eq] at hle
  obtain ⟨⟨⟨⟨⟨⟨hm, hd⟩, htp⟩, hr⟩, hsl⟩, hra⟩, hsa⟩ := hle
  have hF : Fof F A = Fof F B := by simp only [Fof, hm, hd]
  obtain ⟨srel, mx, sy, floc, stk, unk, unkP, rl, sl, vr, vs⟩ := h
  rw [hF, hm] at srel
  rw [hm] at floc unk unkP sl
  rw [hm, hd, htp] at stk
  exact ⟨srel, mx, sy, floc, stk, unk, unkP, by rw [← hr]; exact rl, by rw [← hsl]; exact sl,
    fun p v hv => vr p v (le_getD hr hra _ v hv), fun k v hv => vs k v (le_getD hsl hsa _ v hv)⟩

theorem Rel.eval_eq {A : Abs} {s t : State} (h : Rel F A s t) (c : Cond) :
    isa.eval c t = isa.eval c s := by
  show eval c t = eval c s
  cases c <;> simp only [eval, h.srel.zf, h.srel.cf]

/-! ## Traces -/

/-- The traces of a loop's runs, each body's related by `P`. -/
inductive Iter (P : List Leak → List Leak → Prop) : List Leak → List Leak → Prop
  | exit {l l' : List Leak} : P l l' → Iter P (l ++ [.branch false]) (l' ++ [.branch false])
  | next {l l' r r' : List Leak} : P l l' → Iter P r r' →
      Iter P (l ++ .branch true :: r) (l' ++ .branch true :: r')

/-- How the re-encoded code's trace follows from the original's, where the
frame is at `σ`. -/
def TR (σ : Addr) : Prog isa → Abs → Prog isa → List Leak → List Leak → Prop
  | .block is, A, .block js, l, l' =>
    l.length = blockLen is ∧ l' = txBlock σ (is.length + js.length) A is js l
  | .seq a b, A, .seq a' b', l, l' => ∃ A₁ la lb la' lb', chkCode a A a' = some A₁ ∧
    l = la ++ lb ∧ l' = la' ++ lb' ∧ TR σ a A a' la la' ∧ TR σ b A₁ b' lb lb'
  | .loop b _, A, .loop b' _, l, l' =>
    ∃ I, loopFix (fun I => chkCode b I b') 4 A = some I ∧ Iter (TR σ b I b') l l'
  | .loop b _, A, .frame _ body _, l, l' => ∃ b' x I, body = .loop b' x ∧
    loopFix (fun I => chkCode b I b') 4 A.enter = some I ∧ Iter (TR σ b I b') l l'
  | .call _ b, A, .call _ b', l, l' =>
    ∃ a r m m', l = a :: (m ++ [r]) ∧ l' = a :: (m' ++ [r]) ∧ TR σ b A.callee b' m m'
  | .frame i b j, A, .frame _ b' _, l, l' => ∃ p q m m', l = p ++ m ++ q ∧ l' = p ++ m' ++ q ∧
    p.length = nAddrs i ∧ q.length = nAddrs j ∧ TR σ b (A.down (allocLen i)) b' m m'
  | _, _, _, _, _ => False

theorem Iter.det {P : List Leak → List Leak → Prop}
    (hP : ∀ {l₁ l₁' l₂ l₂' r₁ r₂}, P l₁ l₁' → P l₂ l₂' → l₁ ++ r₁ = l₂ ++ r₂ → l₁ = l₂ ∧ l₁' = l₂') :
    ∀ {l₁ l₁' l₂ l₂' r₁ r₂}, Iter P l₁ l₁' → Iter P l₂ l₂' → l₁ ++ r₁ = l₂ ++ r₂ →
      l₁ = l₂ ∧ l₁' = l₂' := by
  intro l₁ l₁' l₂ l₂' r₁ r₂ h₁ h₂ he
  induction h₁ generalizing l₂ l₂' r₁ r₂ with
  | exit p₁ =>
    cases h₂ with
    | exit p₂ =>
      simp only [List.append_assoc, List.singleton_append] at he
      obtain ⟨rfl, rfl⟩ := hP p₁ p₂ he
      exact ⟨rfl, rfl⟩
    | next p₂ _ =>
      simp only [List.append_assoc, List.singleton_append, List.cons_append] at he
      obtain ⟨rfl, -⟩ := hP p₁ p₂ he
      simp at he
  | next p₁ _ ih =>
    cases h₂ with
    | exit p₂ =>
      simp only [List.append_assoc, List.singleton_append, List.cons_append] at he
      obtain ⟨rfl, -⟩ := hP p₁ p₂ he
      simp at he
    | next p₂ i₂ =>
      simp only [List.append_assoc, List.cons_append] at he
      obtain ⟨rfl, rfl⟩ := hP p₁ p₂ he
      simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at he
      obtain ⟨rfl, rfl⟩ := ih i₂ he
      exact ⟨rfl, rfl⟩

/-- The original's trace determines the re-encoded code's. -/
theorem TR.det (σ : Addr) : ∀ (c : Prog isa) (A : Abs) (c' : Prog isa) {l₁ l₁' l₂ l₂' r₁ r₂ : List Leak},
    TR σ c A c' l₁ l₁' → TR σ c A c' l₂ l₂' → l₁ ++ r₁ = l₂ ++ r₂ → l₁ = l₂ ∧ l₁' = l₂' := by
  intro c
  induction c with
  | block is =>
    intro A c' l₁ l₁' l₂ l₂' r₁ r₂ h₁ h₂ he
    cases c' <;> simp only [TR] at h₁ h₂
    obtain ⟨hl₁, rfl⟩ := h₁
    obtain ⟨hl₂, rfl⟩ := h₂
    obtain ⟨rfl, -⟩ := List.append_inj he (hl₁.trans hl₂.symm)
    exact ⟨rfl, rfl⟩
  | seq a b iha ihb =>
    intro A c' l₁ l₁' l₂ l₂' r₁ r₂ h₁ h₂ he
    cases c' <;> simp only [TR] at h₁ h₂
    rename_i a' b'
    obtain ⟨A₁, la₁, lb₁, la₁', lb₁', hA₁, rfl, rfl, ta₁, tb₁⟩ := h₁
    obtain ⟨A₂, la₂, lb₂, la₂', lb₂', hA₂, rfl, rfl, ta₂, tb₂⟩ := h₂
    rw [hA₁] at hA₂; cases hA₂
    simp only [List.append_assoc] at he
    obtain ⟨rfl, rfl⟩ := iha A a' ta₁ ta₂ he
    simp only [List.append_cancel_left_eq] at he
    obtain ⟨rfl, rfl⟩ := ihb A₁ b' tb₁ tb₂ he
    exact ⟨rfl, rfl⟩
  | ite _ _ _ _ _ =>
    intro A c' l₁ l₁' l₂ l₂' r₁ r₂ h₁
    cases c' <;> simp only [TR] at h₁
  | loop b x ihb =>
    intro A c' l₁ l₁' l₂ l₂' r₁ r₂ h₁ h₂ he
    cases c' <;> simp only [TR] at h₁ h₂
    · obtain ⟨I, hI, i₁⟩ := h₁
      obtain ⟨I', hI', i₂⟩ := h₂
      rw [hI] at hI'; cases hI'
      exact Iter.det (fun p₁ p₂ he => ihb I _ p₁ p₂ he) i₁ i₂ he
    · obtain ⟨b', x', I, hbody, hI, i₁⟩ := h₁
      obtain ⟨b₂, x₂, I₂, hbody₂, hI₂, i₂⟩ := h₂
      subst hbody; cases hbody₂
      rw [hI] at hI₂; cases hI₂
      exact Iter.det (fun p₁ p₂ he => ihb I _ p₁ p₂ he) i₁ i₂ he
  | call n b ihb =>
    intro A c' l₁ l₁' l₂ l₂' r₁ r₂ h₁ h₂ he
    cases c' <;> simp only [TR] at h₁ h₂
    obtain ⟨a₁, q₁, m₁, m₁', rfl, rfl, t₁⟩ := h₁
    obtain ⟨a₂, q₂, m₂, m₂', rfl, rfl, t₂⟩ := h₂
    simp only [List.cons_append, List.cons.injEq, List.append_assoc, List.singleton_append] at he
    obtain ⟨rfl, he⟩ := he
    obtain ⟨rfl, rfl⟩ := ihb A.callee _ t₁ t₂ he
    simp only [List.append_cancel_left_eq, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact ⟨rfl, rfl⟩
  | frame i b j ihb =>
    intro A c' l₁ l₁' l₂ l₂' r₁ r₂ h₁ h₂ he
    cases c' <;> simp only [TR] at h₁ h₂
    obtain ⟨p₁, q₁, m₁, m₁', rfl, rfl, hp₁, hq₁, t₁⟩ := h₁
    obtain ⟨p₂, q₂, m₂, m₂', rfl, rfl, hp₂, hq₂, t₂⟩ := h₂
    simp only [List.append_assoc] at he
    obtain ⟨rfl, he₁⟩ := List.append_inj he (hp₁.trans hp₂.symm)
    obtain ⟨rfl, rfl⟩ := ihb _ _ t₁ t₂ he₁
    simp only [List.append_cancel_left_eq] at he₁
    obtain ⟨rfl, -⟩ := List.append_inj he₁ (hq₁.trans hq₂.symm)
    exact ⟨rfl, rfl⟩
  | icall _ _ _ _ _ _ =>
    intro A c' l₁ l₁' l₂ l₂' r₁ r₂ h₁
    cases c' <;> simp only [TR] at h₁

/-! ## The frame -/

theorem Rel.enter {A : Abs} {s t : State} (h : Rel F A s t) (hm : A.mode = .pre) :
    ∃ t₀, push (.alloc planFrame) t = some t₀ ∧ Rel F A.enter s t₀ ∧
      t₀.gpr .rsp = t.gpr .rsp - BitVec.ofNat 64 planFrame ∧ t₀.wr = F :: t.wr := by
  have hnp : A.mode ≠ .post := by rw [hm]; decide
  obtain ⟨hF, hle⟩ := h.floc hnp
  obtain ⟨sr, mx, sy, floc, -, unk, -, rl, -, vr, -⟩ := h
  rw [hm] at floc unk
  simp only [Fof, hm, δof, Wof, List.nil_append] at sr
  have hrsp : t.gpr .rsp = s.gpr .rsp := by rw [sr.rsp]; simp
  refine ⟨{ t.setReg .rsp (t.gpr .rsp - BitVec.ofNat 64 planFrame) with
    wr := ⟨t.gpr .rsp - BitVec.ofNat 64 planFrame, planFrame⟩ :: t.wr }, ?_, ?_, ?_, ?_⟩
  · simp only [push]
    split
    · rfl
    · next hn => exact (hn ⟨by decide, by decide, by decide, hrsp ▸ hle⟩).elim
  · refine ⟨⟨fun r hr => ?_, ?_, sr.cf, sr.zf, sr.sf, sr.of, sr.rd, ?_, sr.mem, sr.sep⟩, mx, sy,
      fun _ => ⟨hF, hle⟩, fun e => by simp [Abs.enter] at e, fun _ => unk (by decide),
      fun e => by simp [Abs.enter] at e,
      rl, by simp [Abs.enter], fun p v hv => vr p v hv, fun k v hv => ?_⟩
    · simp only [State.setReg, if_neg hr]; exact sr.gpr r hr
    · simp [State.setReg, hrsp, δof, Abs.enter]
    · simp only [Wof, Abs.enter, List.cons_append, List.nil_append, sr.wr, hF, hrsp]
    · have h0 : (List.replicate (planFrame / 32) (none : Option Val)).getD k none = none := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
      change (List.replicate (planFrame / 32) none).getD k none = some v at hv
      rw [h0] at hv; cases hv
  · simp [State.setReg]
  · simp only [sr.wr, hF, hrsp]

/-- The frame's release: what the re-encoded code saved in it stays there,
the bytes the machines may disagree on from then on. -/
theorem Rel.leave {W : Abs} {s t t₀ : State} (h : Rel F W s t) (hm : W.mode = .frame)
    (hr : t.gpr .rsp = t₀.gpr .rsp) (hwr : t.wr = t₀.wr)
    (hh : t₀.wr.head? = some ⟨t₀.gpr .rsp, planFrame⟩) :
    ∃ t₁, pop (.free planFrame) t₀ t = some t₁ ∧ Rel F W.leave s t₁ := by
  have hnp : W.mode ≠ .post := by rw [hm]; decide
  have hF := h.base hm
  obtain ⟨hFl, hle⟩ := h.floc hnp
  obtain ⟨sr, mx, sy, -, -, unk, -, rl, -, vr, -⟩ := h
  rw [hm] at unk
  simp only [Fof, hm, δof, Wof] at sr
  refine ⟨{ t.setReg .rsp (t.gpr .rsp + BitVec.ofNat 64 planFrame) with
    wr := t.wr.tail, mem := lose t.mem (t.gpr .rsp) planFrame t.unknowns,
    unknowns := fun n => t.unknowns (n + planFrame / 4) }, ?_, ?_⟩
  · simp only [pop]
    split
    · rfl
    · next hn => exact (hn ⟨by decide, by decide, by decide, hr, hwr, hh⟩).elim
  · have hD : Fof F W.leave = F := by rw [hFl]; rfl
    refine ⟨⟨fun r hr' => ?_, ?_, sr.cf, sr.zf, sr.sf, sr.of, sr.rd, ?_, fun x hx => ?_,
      fun r hr' x hx => ?_⟩, mx, sy,
      fun e => absurd rfl e, fun _ => ⟨?_, ?_⟩, fun e => absurd rfl e, fun _ => ?_,
      rl, by simp [Abs.leave], fun p v hv => vr p v hv, fun k v hv => ?_⟩
    · simp only [State.setReg, if_neg hr']; exact sr.gpr r hr'
    · simp [State.setReg, sr.rsp, δof, Abs.leave]; bv_omega
    · simp only [sr.wr, Wof, Abs.leave, List.cons_append, List.nil_append, List.tail_cons]
    · rw [hD] at hx
      show lose t.mem (t.gpr .rsp) planFrame t.unknowns x = s.mem x
      rw [lose_out, sr.mem x hx]
      rw [hF] at hx; simp only [Region.Contains, planFrame] at hx ⊢; omega
    · rw [hD]; exact sr.sep r hr' x hx
    · rw [hFl]; simp only [Abs.leave, planFrame] at hle ⊢; bv_omega
    · simp [Abs.leave]
    · funext n; exact (unk (by decide) n).symm
    · simp [Abs.slot, Abs.leave] at hv

/-! ## Code -/

theorem loop_sim {b b' : Prog isa} {x : Cond} {I O : Abs}
    (ihb : ∀ s t s₁ l, Rel F I s t → Exec isa b s l s₁ →
      ∃ t₁ l', Exec isa b' t l' t₁ ∧ Rel F O s₁ t₁ ∧ TR F.base b I b' l l' ∧ s₁.wr = s.wr)
    (hle : O.le I = true) :
    ∀ {s t s₁ l}, Rel F I s t → Exec isa (.loop b x) s l s₁ →
      ∃ t₁ l', Exec isa (.loop b' x) t l' t₁ ∧ Rel F O s₁ t₁ ∧ Iter (TR F.base b I b') l l' ∧
        s₁.wr = s.wr := by
  intro s t s₁ l h he
  generalize hc : Code.loop b x = c at he
  induction he generalizing t with
  | loopExit e hx _ =>
    cases hc
    obtain ⟨t₁, l', e', hR, tr, hw⟩ := ihb _ _ _ _ h e
    exact ⟨t₁, _, .loopExit e' (by rw [hR.eval_eq]; exact hx), hR, .exit tr, hw⟩
  | loopNext e hx er _ ihr =>
    cases hc
    obtain ⟨t₂, l', e', hR, tr, hw⟩ := ihb _ _ _ _ h e
    obtain ⟨t₁, l'', er', hR', it, hw'⟩ := ihr (hR.weaken hle) rfl
    exact ⟨t₁, _, .loopNext e' (by rw [hR.eval_eq]; exact hx) er', hR', .next tr it, hw'.trans hw⟩
  | _ => cases hc

theorem sim : ∀ (c : Prog isa) (A : Abs) (c' : Prog isa) (A' : Abs) (s t s₁ : State) (l : List Leak),
    chkCode c A c' = some A' → Rel F A s t → Exec isa c s l s₁ →
    ∃ t₁ l', Exec isa c' t l' t₁ ∧ Rel F A' s₁ t₁ ∧ TR F.base c A c' l l' ∧ s₁.wr = s.wr := by
  intro c
  induction c with
  | block is =>
    intro A c' A' s t s₁ l hc h he
    cases c' <;> simp only [chkCode, reduceCtorEq] at hc
    rename_i js
    cases he with
    | block he =>
      obtain ⟨t₁, l', he', hR, hl, hw⟩ := block_sim _ A A' is js s t s₁ l hc h he
      exact ⟨t₁, l', .block he', hR, ⟨execBlock_length is s s₁ l he, hl⟩, hw⟩
  | seq a b iha ihb =>
    intro A c' A' s t s₁ l hc h he
    cases c' <;> simp only [chkCode, reduceCtorEq] at hc
    rename_i a' b'
    obtain ⟨A₁, hA₁, hc⟩ := Option.bind_eq_some_iff.1 hc
    cases he with
    | seq e₁ e₂ =>
      obtain ⟨t₂, la', ea, hR₁, ta, hw₁⟩ := iha A a' A₁ _ _ _ _ hA₁ h e₁
      obtain ⟨t₁, lb', eb, hR₂, tb, hw₂⟩ := ihb A₁ b' A' _ _ _ _ hc hR₁ e₂
      exact ⟨t₁, la' ++ lb', .seq ea eb, hR₂, ⟨A₁, _, _, _, _, hA₁, rfl, rfl, ta, tb⟩, hw₂.trans hw₁⟩
  | ite _ _ _ _ _ =>
    intro A c' A' s t s₁ l hc
    cases c' <;> simp only [chkCode, reduceCtorEq] at hc
  | loop b x ihb =>
    intro A c' A' s t s₁ l hc h he
    cases c' <;> simp only [chkCode, reduceCtorEq] at hc
    · rename_i b' x'
      split at hc
      · next hx =>
        subst hx
        obtain ⟨I, hI, hc⟩ := Option.bind_eq_some_iff.1 hc
        split at hc
        · next hle =>
          obtain ⟨O, hO, hOI⟩ := loopFix_spec hI
          have hA := Option.some.inj (hO.symm.trans hc); subst hA
          obtain ⟨t₁, l', e', hR, it, hw⟩ :=
            loop_sim (fun s t s₁ l h e => ihb I b' O s t s₁ l hO h e) hOI (h.weaken hle) he
          exact ⟨t₁, l', e', hR, ⟨I, hI, it⟩, hw⟩
        · cases hc
      · cases hc
    · rename_i i body j
      split at hc
      · rename_i b' x'
        split at hc
        · next hcond =>
          obtain ⟨hm, rfl, rfl, rfl⟩ := hcond
          obtain ⟨I, hI, hc⟩ := Option.bind_eq_some_iff.1 hc
          split at hc
          · next hle =>
            obtain ⟨O, hO, hc⟩ := Option.bind_eq_some_iff.1 hc
            split at hc
            · next hOm =>
              cases hc
              obtain ⟨O', hO', hOI⟩ := loopFix_spec hI
              have hOO := Option.some.inj (hO.symm.trans hO'); subst hOO
              obtain ⟨t₀, hpush, hR₀, hr₀, hw₀⟩ := h.enter hm
              obtain ⟨t₂, l'', e', hR₂, it, hw₂⟩ :=
                loop_sim (fun s t s₁ l h e => ihb I b' O s t s₁ l hO h e) hOI (hR₀.weaken hle) he
              have hF := (h.floc (by rw [hm]; decide)).1
              have hF₂ := (hR₂.floc (by rw [hOm]; decide)).1
              have hsr := h.srel
              simp only [Fof, hm, δof, Wof, List.nil_append] at hsr
              have hsr₂ := hR₂.srel
              simp only [Fof, hOm, δof, Wof] at hsr₂
              have hs₁ : s₁.gpr .rsp = s.gpr .rsp := by
                rw [hF] at hF₂
                simp only [Region.mk.injEq, and_true] at hF₂
                bv_omega
              obtain ⟨t₄, hpop, hR₄⟩ := hR₂.leave hOm (t₀ := t₀)
                (by rw [hsr₂.rsp, hr₀, hsr.rsp, hs₁]; simp)
                (by rw [hsr₂.wr, hw₀, hsr.wr, hw₂]; rfl)
                (by rw [hw₀, hr₀, hsr.rsp, hF]; simp)
              refine ⟨t₄, _, .frame hpush e' hpop, hR₄, ⟨b', x, I, rfl, hI, ?_⟩, hw₂⟩
              simpa [addrs] using it
            · cases hc
          · cases hc
        · cases hc
      · cases hc
  | call n b ihb =>
    intro A c' A' s t s₁ l hc h he
    cases c' <;> simp only [chkCode, reduceCtorEq] at hc
    rename_i n' b'
    split at hc
    · next hcond =>
      obtain ⟨hm, h8, rfl⟩ := hcond
      obtain ⟨A₁, hA₁, hc⟩ := Option.bind_eq_some_iff.1 hc
      split at hc
      · next hm₁ =>
        obtain ⟨hm₁, htop₁⟩ := hm₁
        cases hc
        cases he with
        | @call _ _ _ sc s₂ _ m hcall e hret =>
          have hcall₀ : X86_64.call s = some sc := hcall
          have hret₀ : X86_64.ret sc s₂ = some s₁ := hret
          obtain ⟨tc, hcall', hRc, hrc, hac⟩ := h.callPost hm h8 hcall₀
          obtain ⟨t₂, m', e', hR₂, tr, hw⟩ := ihb A.callee b' A₁ _ _ _ _ hA₁ hRc e
          have hst := (h.stack hm).1
          have hsc : sc.gpr .rsp = s.gpr .rsp - 8 := by
            unfold X86_64.call at hcall₀; cases hcall₀; simp [State.setReg]
          have hs₁ : s₁.gpr .rsp = s.gpr .rsp := by
            have hr2 := hret₀
            unfold X86_64.ret at hr2
            split at hr2
            · next hc2 =>
              cases hr2
              simp only [State.setReg, ↓reduceIte]
              rw [hc2.1, hsc]; bv_omega
            · cases hr2
          have hm₁' : A.callee.mode = .post := hm
          have hmA₁ : A₁.mode = .post := hm₁
          obtain ⟨t₁, hret', hR₁⟩ := hR₂.retPost hmA₁ hrc hac hret₀ (T := A.top)
            (by rw [hs₁]; exact hst) (by rw [htop₁]; omega)
          refine ⟨t₁, _, .call hcall' e' hret', hR₁, ?_, ?_⟩
          · refine ⟨.addr (s.gpr .rsp - 8), .addr (s₂.gpr .rsp), _, _, by simp, ?_, tr⟩
            have hg := (h.post_srel hm).1
            have hg₂ := (hR₂.post_srel hmA₁).1
            show List.map Leak.addr [t.gpr .rsp - 8] ++ m' ++ List.map Leak.addr [t₂.gpr .rsp] = _
            rw [hg, hg₂]; simp
          · have h1 : s₁.wr = s₂.wr := by
              have hr2 := hret₀
              unfold X86_64.ret at hr2
              split at hr2
              · cases hr2; rfl
              · cases hr2
            have h2 : sc.wr = s.wr := by
              have hc2 := hcall₀
              unfold X86_64.call at hc2; cases hc2; rfl
            rw [h1, hw, h2]
      · cases hc
    · cases hc
  | frame i b j ihb =>
    intro A c' A' s t s₁ l hc h he
    cases c' <;> simp only [chkCode, reduceCtorEq] at hc
    rename_i i' b' j'
    split at hc
    · rename_i n m
      split at hc
      · next hcond =>
        obtain ⟨hm, rfl, rfl, hn⟩ := hcond
        obtain ⟨A₁, hA₁, hc⟩ := Option.bind_eq_some_iff.1 hc
        split at hc
        · next hm₁ =>
          obtain ⟨hmA₁, htop₁⟩ := hm₁
          cases hc
          cases he with
          | @frame _ _ _ _ sp s₂ _ lm hpush e hpop =>
            have hpush₀ : push (.alloc n) s = some sp := hpush
            have hpop₀ : pop (.free m) sp s₂ = some s₁ := hpop
            obtain ⟨tp, hpush', hRp, hrp, hwp⟩ := h.allocPost hm hpush₀ hn
            obtain ⟨t₂, m', e', hR₂, tr, hw⟩ := ihb (A.down n) b' A₁ _ _ _ _ hA₁ hRp e
            have hst := (h.stack hm).1
            have hs₁ := alloc_free_rsp hpush₀ hpop₀
            obtain ⟨t₁, hpop', hR₁⟩ := hR₂.freePost hmA₁ hrp hwp hpop₀ (T := A.top)
              (by rw [hs₁]; exact hst) (by rw [htop₁]; exact Nat.sub_le _ _)
            have hg := (h.post_srel hm).1
            have hg₂ := (hR₂.post_srel hmA₁).1
            refine ⟨t₁, _, .frame hpush' e' hpop', hR₁, ?_, ?_⟩
            · refine ⟨_, _, _, _, rfl, rfl, by simp [addrs, nAddrs], by simp [addrs, nAddrs], tr⟩
            · rw [pop_wr hpop₀, hw, push_wr hpush₀]
        · cases hc
      · cases hc
    · cases hc
  | icall _ _ _ _ _ _ =>
    intro A c' A' s t s₁ l hc
    cases c' <;> simp only [chkCode, reduceCtorEq] at hc

end AvxIfma
