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
  obtain ⟨⟨⟨⟨hm, hr⟩, hsl⟩, hra⟩, hsa⟩ := hle
  obtain ⟨srel, mx, sy, floc, fmem, unk, unkP, rl, sl, vr, vs⟩ := h
  rw [hm] at srel floc fmem unk unkP sl
  exact ⟨srel, mx, sy, floc, fmem, unk, unkP, by rw [← hr]; exact rl, by rw [← hsl]; exact sl,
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
  | .loop b _, A, .frame _ body _, l, l' => ∃ b' x w I O l'', body = .seq (.loop b' x) (.block w) ∧
    loopFix (fun I => chkCode b I b') 4 A.enter = some I ∧ chkCode b I b' = some O ∧
    Iter (TR σ b I b') l l'' ∧ l' = l'' ++ txBlock σ w.length O [] w []
  | .call _ b, A, .call _ b', l, l' =>
    ∃ a r m m', l = a :: (m ++ [r]) ∧ l' = a :: (m' ++ [r]) ∧ TR σ b A b' m m'
  | .frame i b j, A, .frame _ b' _, l, l' => ∃ p q m m', l = p ++ m ++ q ∧ l' = p ++ m' ++ q ∧
    p.length = nAddrs i ∧ q.length = nAddrs j ∧ TR σ b A b' m m'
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
    · obtain ⟨b', x', w, I, O, l₁'', hbody, hI, hO, i₁, rfl⟩ := h₁
      obtain ⟨b₂, x₂, w₂, I₂, O₂, l₂'', hbody₂, hI₂, hO₂, i₂, rfl⟩ := h₂
      subst hbody; cases hbody₂
      rw [hI] at hI₂; cases hI₂
      rw [hO] at hO₂; cases hO₂
      obtain ⟨rfl, rfl⟩ := Iter.det (fun p₁ p₂ he => ihb I _ p₁ p₂ he) i₁ i₂ he
      exact ⟨rfl, rfl⟩
  | call n b ihb =>
    intro A c' l₁ l₁' l₂ l₂' r₁ r₂ h₁ h₂ he
    cases c' <;> simp only [TR] at h₁ h₂
    obtain ⟨a₁, q₁, m₁, m₁', rfl, rfl, t₁⟩ := h₁
    obtain ⟨a₂, q₂, m₂, m₂', rfl, rfl, t₂⟩ := h₂
    simp only [List.cons_append, List.cons.injEq, List.append_assoc, List.singleton_append] at he
    obtain ⟨rfl, he⟩ := he
    obtain ⟨rfl, rfl⟩ := ihb A _ t₁ t₂ he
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
    obtain ⟨rfl, rfl⟩ := ihb A _ t₁ t₂ he₁
    simp only [List.append_cancel_left_eq] at he₁
    obtain ⟨rfl, -⟩ := List.append_inj he₁ (hq₁.trans hq₂.symm)
    exact ⟨rfl, rfl⟩
  | icall _ _ _ _ _ _ =>
    intro A c' l₁ l₁' l₂ l₂' r₁ r₂ h₁
    cases c' <;> simp only [TR] at h₁

/-! ## The frame -/

theorem lose_congr {m m' : Mem} {a x : Addr} {n : Nat} {u : Nat → BitVec 64} (h : m x = m' x) :
    lose m a n u x = lose m' a n u x := by
  unfold lose; simp only [h]

theorem lose_out {m : Mem} {a x : Addr} {n : Nat} {u : Nat → BitVec 64} (h : ¬ (x - a).toNat < n) :
    lose m a n u x = m x := by
  unfold lose; dsimp only; rw [if_neg h]

theorem Rel.enter {A : Abs} {s t : State} (h : Rel F A s t) (hm : A.mode = .pre) :
    ∃ t₀, push (.alloc planFrame) t = some t₀ ∧ Rel F A.enter s t₀ ∧
      t₀.gpr .rsp = t.gpr .rsp - BitVec.ofNat 64 planFrame ∧ t₀.wr = F :: t.wr := by
  have hnp : A.mode ≠ .post := by rw [hm]; decide
  obtain ⟨hF, hle⟩ := h.floc hnp
  obtain ⟨sr, mx, sy, floc, fmem, unk, -, rl, -, vr, -⟩ := h
  rw [hm] at sr floc fmem unk
  simp only [Fof, δof, Wof, List.nil_append] at sr
  have hrsp : t.gpr .rsp = s.gpr .rsp := by rw [sr.rsp]; simp
  refine ⟨{ t.setReg .rsp (t.gpr .rsp - BitVec.ofNat 64 planFrame) with
    wr := ⟨t.gpr .rsp - BitVec.ofNat 64 planFrame, planFrame⟩ :: t.wr }, ?_, ?_, ?_, ?_⟩
  · simp only [push]
    split
    · rfl
    · next hn => exact (hn ⟨by decide, by decide, by decide, hrsp ▸ hle⟩).elim
  · refine ⟨⟨fun r hr => ?_, ?_, sr.cf, sr.zf, sr.sf, sr.of, sr.rd, ?_, sr.mem, sr.sep⟩, mx, sy,
      fun _ => ⟨hF, hle⟩, fun _ => fmem (by decide), fun _ => unk (by decide),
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

theorem Rel.wiped_zero {W : Abs} {s t : State} (h : Rel F W s t) (hm : W.mode = .frame)
    (hw : wiped W = true) {x : Addr} (hx : F.Contains x 1) : t.mem x = 0 := by
  have hF := h.base hm
  have hsl := h.slotsLen
  simp only [hm, ite_true] at hsl
  rw [hF] at hx
  simp only [Region.Contains] at hx
  generalize hd : (x - t.gpr .rsp).toNat = d at hx
  have hk : d / 32 < W.slots.length := by rw [hsl]; simp [planFrame] at hx ⊢; omega
  have hz : W.slot (d / 32) = some .zero := by
    unfold Abs.slot
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have := List.all_eq_true.1 hw _ (List.getElem_mem hk)
    simpa using this
  have hv := h.vslot (d / 32) .zero hz (d % 32) (Nat.mod_lt _ (by omega))
  have e : t.gpr .rsp + BitVec.ofNat 64 (32 * (d / 32) + d % 32) = x := by
    rw [Nat.div_add_mod, ← hd]; bv_omega
  rw [e] at hv
  rw [hv]; simp [Val.get, BitVec.extractLsb']

theorem Rel.leave {W : Abs} {s t t₀ : State} (h : Rel F W s t) (hm : W.mode = .frame) (hw : wiped W = true)
    (hr : t.gpr .rsp = t₀.gpr .rsp) (hwr : t.wr = t₀.wr)
    (hh : t₀.wr.head? = some ⟨t₀.gpr .rsp, planFrame⟩) :
    ∃ t₁, pop (.free planFrame) t₀ t = some t₁ ∧ Rel F W.leave s t₁ := by
  have hnp : W.mode ≠ .post := by rw [hm]; decide
  have hF := h.base hm
  have hz := @Rel.wiped_zero F W s t h hm hw
  obtain ⟨sr, mx, sy, floc, fmem, unk, -, rl, -, vr, -⟩ := h
  rw [hm] at sr unk fmem
  simp only [Fof, δof, Wof] at sr
  refine ⟨{ t.setReg .rsp (t.gpr .rsp + BitVec.ofNat 64 planFrame) with
    wr := t.wr.tail, mem := lose t.mem (t.gpr .rsp) planFrame t.unknowns,
    unknowns := fun n => t.unknowns (n + planFrame / 4) }, ?_, ?_⟩
  · simp only [pop]
    split
    · rfl
    · next hn => exact (hn ⟨by decide, by decide, by decide, hr, hwr, hh⟩).elim
  · refine ⟨⟨fun r hr' => ?_, ?_, sr.cf, sr.zf, sr.sf, sr.of, sr.rd, ?_, fun x _ => ?_,
      fun _ _ _ _ => by simp [Fof, Abs.leave, Region.Contains]⟩, mx, sy,
      fun e => absurd rfl e, fun e => absurd rfl e, fun e => absurd rfl e, fun _ => ?_,
      rl, by simp [Abs.leave], fun p v hv => vr p v hv, fun k v hv => ?_⟩
    · simp only [State.setReg, if_neg hr']; exact sr.gpr r hr'
    · simp [State.setReg, sr.rsp, δof, Abs.leave]; bv_omega
    · simp only [sr.wr, Wof, Abs.leave, List.cons_append, List.nil_append, List.tail_cons]
    · show lose t.mem (t.gpr .rsp) planFrame t.unknowns x = s.mem x
      by_cases hx : F.Contains x 1
      · rw [fmem (by decide) x hx, lose_congr (m' := fun _ => 0) (hz hx), hF]
      · rw [lose_out, sr.mem x hx]
        rw [hF] at hx; simp only [Region.Contains, planFrame] at hx ⊢; omega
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
      · rename_i b' x' w
        split at hc
        · next hcond =>
          obtain ⟨hm, rfl, rfl, rfl⟩ := hcond
          obtain ⟨I, hI, hc⟩ := Option.bind_eq_some_iff.1 hc
          split at hc
          · next hle =>
            obtain ⟨O, hO, hc⟩ := Option.bind_eq_some_iff.1 hc
            obtain ⟨W, hW, hc⟩ := Option.bind_eq_some_iff.1 hc
            split at hc
            · next hw =>
              cases hc
              obtain ⟨O', hO', hOI⟩ := loopFix_spec hI
              have hOO := Option.some.inj (hO.symm.trans hO'); subst hOO
              obtain ⟨t₀, hpush, hR₀, hr₀, hw₀⟩ := h.enter hm
              obtain ⟨t₂, l'', e', hR₂, it, hw₂⟩ :=
                loop_sim (fun s t s₁ l h e => ihb I b' O s t s₁ l hO h e) hOI (hR₀.weaken hle) he
              obtain ⟨t₃, lw, ew, hR₃, hlw, -⟩ :=
                block_sim w.length O W [] w s₁ t₂ s₁ [] hW hR₂ rfl
              have hF := (h.floc (by rw [hm]; decide)).1
              have hF₃ := (hR₃.floc (by rw [hw.2]; decide)).1
              have hsr := h.srel
              rw [hm] at hsr
              simp only [Fof, δof, Wof, List.nil_append] at hsr
              have hsr₃ := hR₃.srel
              rw [hw.2] at hsr₃
              simp only [Fof, δof, Wof] at hsr₃
              have hs₁ : s₁.gpr .rsp = s.gpr .rsp := by
                rw [hF] at hF₃
                simp only [Region.mk.injEq, and_true] at hF₃
                bv_omega
              obtain ⟨t₄, hpop, hR₄⟩ := hR₃.leave hw.2 hw.1 (t₀ := t₀)
                (by rw [hsr₃.rsp, hr₀, hsr.rsp, hs₁]; simp)
                (by rw [hsr₃.wr, hw₀, hsr.wr, hw₂]; rfl)
                (by rw [hw₀, hr₀, hsr.rsp, hF]; simp)
              refine ⟨t₄, _, .frame hpush (.seq e' (.block ew)) hpop, hR₄,
                ⟨b', x, w, I, O, l'', rfl, hI, hO, it, ?_⟩, hw₂⟩
              simp [addrs, hlw]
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
      obtain ⟨hm, rfl⟩ := hcond
      obtain ⟨A₁, hA₁, hc⟩ := Option.bind_eq_some_iff.1 hc
      split at hc
      · next hm₁ =>
        cases hc
        cases he with
        | @call _ _ _ sc s₂ _ m hcall e hret =>
          have ht := h.post_eq hm
          have hcall' : call t = some (withVec sc t) := by
            have := call_withVec s t
            rw [← ht] at this
            rw [this, show call s = some sc from hcall]; rfl
          have hvc : withVec sc s = sc := by
            have := call_withVec s s
            rw [withVec_self, show call s = some sc from hcall] at this
            exact (Option.some.inj this).symm
          have hRc := h.post_step hm sc hvc
          obtain ⟨t₂, m', e', hR₂, tr, hw⟩ := ihb A b' A' _ _ _ _ hA₁ hRc e
          have ht₂ := hR₂.post_eq hm₁
          have hret' : ret (withVec sc t) t₂ = some (withVec s₁ t₂) := by
            have := ret_withVec sc s₂ t t₂
            rw [← ht₂] at this
            rw [this, show ret sc s₂ = some s₁ from hret]; rfl
          have hvr : withVec s₁ s₂ = s₁ := by
            have := ret_withVec sc s₂ sc s₂
            rw [withVec_self, withVec_self, show ret sc s₂ = some s₁ from hret] at this
            exact (Option.some.inj this).symm
          refine ⟨withVec s₁ t₂, _, .call hcall' e' hret', hR₂.post_step hm₁ s₁ hvr, ?_, ?_⟩
          · refine ⟨.addr (s.gpr .rsp - 8), .addr (s₂.gpr .rsp), _, _, by simp, ?_, tr⟩
            have hg := (h.post_srel hm).1
            have hg₂ := (hR₂.post_srel hm₁).1
            show List.map Leak.addr [t.gpr .rsp - 8] ++ m' ++ List.map Leak.addr [t₂.gpr .rsp] = _
            rw [hg, hg₂]; simp
          · have h1 : s₁.wr = s₂.wr := by
              have hr2 : ret sc s₂ = some s₁ := hret
              unfold ret at hr2
              split at hr2
              · cases hr2; rfl
              · cases hr2
            have h2 : sc.wr = s.wr := by
              have hc2 : call s = some sc := hcall
              unfold call at hc2; cases hc2; rfl
            rw [h1, hw, h2]
      · cases hc
    · cases hc
  | frame i b j ihb =>
    intro A c' A' s t s₁ l hc h he
    cases c' <;> simp only [chkCode, reduceCtorEq] at hc
    rename_i i' b' j'
    split at hc
    · next hcond =>
      obtain ⟨hm, rfl, rfl⟩ := hcond
      obtain ⟨A₁, hA₁, hc⟩ := Option.bind_eq_some_iff.1 hc
      split at hc
      · next hm₁ =>
        cases hc
        cases he with
        | @frame _ _ _ _ sp s₂ _ m hpush e hpop =>
          have ht := h.post_eq hm
          have hpush' : push i t = some (withVec sp t) := by
            have := push_withVec i s t
            rw [← ht] at this
            rw [this, show push i s = some sp from hpush]; rfl
          have hvp : withVec sp s = sp := by
            have := push_withVec i s s
            rw [withVec_self, show push i s = some sp from hpush] at this
            exact (Option.some.inj this).symm
          have hRp := h.post_step hm sp hvp
          obtain ⟨t₂, m', e', hR₂, tr, hw⟩ := ihb A b' A' _ _ _ _ hA₁ hRp e
          have ht₂ := hR₂.post_eq hm₁
          have hpop' : pop j (withVec sp t) t₂ = some (withVec s₁ t₂) := by
            have := pop_withVec j sp s₂ t t₂
            rw [← ht₂] at this
            rw [this, show pop j sp s₂ = some s₁ from hpop]; rfl
          have hvq : withVec s₁ s₂ = s₁ := by
            have := pop_withVec j sp s₂ sp s₂
            rw [withVec_self, withVec_self, show pop j sp s₂ = some s₁ from hpop] at this
            exact (Option.some.inj this).symm
          refine ⟨withVec s₁ t₂, _, .frame hpush' e' hpop', hR₂.post_step hm₁ s₁ hvq, ?_, ?_⟩
          · refine ⟨_, _, _, _, rfl, ?_, by simp [addrs_length], by simp [addrs_length], tr⟩
            show List.map Leak.addr (addrs i t) ++ m' ++ List.map Leak.addr (addrs j t₂) = _
            rw [ht, ht₂, addrs_withVec, addrs_withVec]
          · rw [pop_wr (show pop j sp s₂ = some s₁ from hpop), hw,
              push_wr (show push i s = some sp from hpush)]
      · cases hc
    · cases hc
  | icall _ _ _ _ _ _ =>
    intro A c' A' s t s₁ l hc
    cases c' <;> simp only [chkCode, reduceCtorEq] at hc

end AvxIfma
