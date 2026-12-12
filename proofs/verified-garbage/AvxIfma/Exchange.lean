import AvxIfma.Sim
import AvxIfma.Det
import AvxIfma.Contract
import AvxIfma.Progs

/-!
# `vg_x25519_exchange_ifma`, re-encoded, meets its contract

From VG's theorem that its `vg_x25519_exchange_ifma` meets
`Spec.X25519.exchangeContract` with 24 bytes of stack, the code rind runs
(`AvxIfma.exchange`) meets it with 120 (`exchange_verified`).

From the re-encoded code's entry state `t`, VG's code runs from `vgState t`:
`t` but for the unknowns, of which the release of the frame the re-encoded
code adds, `frameOf t`, takes 24. The checker (`chkCode`) accepts the
function `vg_x25519_ifma` from the state after the call, and the rest of the
exchange from the state after the return and the pop (`chkAll_ok`), so each
run of VG's code gives one of the re-encoded code, ending in the same state
but the vector registers and the bytes of `frameOf t`, which nothing wipes
once it is freed, whose trace follows from VG's (`TX`): so two runs of the
re-encoded code that VG's precondition and public data relate have the same
trace, as VG's constant time gives the two runs of its own.
-/

namespace AvxIfma

open VG VG.X86_64 VG.Spec.X25519

/-! ## The programs -/

/-- The code after an exchange's call of the ladder: its check, and the
clearing. -/
def tails : Prog isa → Prog isa × Prog isa
  | .seq (.seq _ r₁) r₂ => (r₁, r₂)
  | c => (c, c)

abbrev vgExchange : Prog isa := Cosim.ProgsX86_64.exchangeIfma

theorem vg_shape : vgExchange = .seq (.seq (.frame (.push [.rdi])
    (.call "vg_x25519_ifma" Impl.X25519.X86_64.x25519Ifma) (.pop .rdx 1)) (tails vgExchange).1)
    (tails vgExchange).2 := rfl

theorem vex_shape : exchange = .seq (.seq (.frame (.push [.rdi]) (.call "vg_x25519_ifma" x25519)
    (.pop .rdx 1)) (tails exchange).1) (tails exchange).2 := rfl

def vgRest : Prog isa := .seq (tails vgExchange).1 (tails vgExchange).2
def vexRest : Prog isa := .seq (tails exchange).1 (tails exchange).2

/-- `A` with the stack pointer `n` bytes higher. -/
def Abs.up (A : Abs) (n : Nat) : Abs := { A with top := A.top + n }

/-- The checker's run over both: the state after the ladder's function, and
at the end, after the exchange's return and pop, 16 bytes higher, where the
bytes the machines may disagree on are within the frame. -/
def chkAll : Option (Abs × Abs) :=
  (chkCode Impl.X25519.X86_64.x25519Ifma Abs.init x25519).bind fun A₁ =>
    if A₁.mode = .post then
      (chkCode vgRest (A₁.up 16) vexRest).bind fun Af =>
        if Af.mode = .post ∧ Af.dlen ≤ planFrame then some (A₁, Af) else none
    else none

set_option maxRecDepth 100000 in
theorem chkAll_ok : chkAll.isSome = true := by decide

set_option maxRecDepth 100000 in
theorem chkAll_spec : ∃ A₁ Af, chkCode Impl.X25519.X86_64.x25519Ifma Abs.init x25519 = some A₁ ∧
    A₁.mode = .post ∧ chkCode vgRest (A₁.up 16) vexRest = some Af ∧ Af.mode = .post ∧
      Af.dlen ≤ planFrame := by
  have h := chkAll_ok
  unfold chkAll at h
  cases h₁ : chkCode Impl.X25519.X86_64.x25519Ifma Abs.init x25519 with
  | none => rw [h₁] at h; cases h
  | some A₁ =>
    rw [h₁, Option.bind_some] at h
    split at h
    · next hm =>
      cases h₂ : chkCode vgRest (A₁.up 16) vexRest with
      | none => rw [h₂] at h; cases h
      | some Af =>
        rw [h₂, Option.bind_some] at h
        split at h
        · next hm₂ => exact ⟨A₁, Af, by first | rfl | exact h₁, hm, by first | rfl | exact h₂, hm₂.1, hm₂.2⟩
        · cases h
    · cases h

/-! ## VG's state -/

/-- The frame the re-encoded code adds, for the entry state `t`: below the
return addresses of the exchange's push and call. -/
def frameOf (t : State) : Region := ⟨t.gpr .rsp - 112, planFrame⟩

/-- VG's entry state for the re-encoded code's `t`. -/
def vgState (t : State) : State :=
  { t with unknowns := fun n => if n = 0 then t.unknowns 0 else t.unknowns (n + planFrame / 4) }

/-- The frame lies in the 120 bytes below the stack pointer. -/
theorem frame_below {t : State} {x : Addr} (h : (frameOf t).Contains x 1) :
    Region.Contains ⟨t.gpr .rsp - BitVec.ofNat 64 120, 120⟩ x 1 := by
  simp only [frameOf, Region.Contains, planFrame] at h ⊢
  bv_omega

theorem stack_frame {t : State} {n : Nat} (hpre : (exchangeContract VG.X86_64.abi n).pre t)
    (hn : n = 120) {r : Region} (hr : r ∈ t.rd ++ t.wr) {x : Addr} (hx : r.Contains x 1) :
    ¬ (frameOf t).Contains x 1 := by
  subst hn
  intro hF
  exact (exchange_pre_parts hpre).2.1 ⟨t.gpr .rsp - BitVec.ofNat 64 120, 120⟩ (by simp [stackBelow])
    r hr x (frame_below hF) hx

/-! ## The exchange's push and call -/

theorem vgState_gpr (t : State) : (vgState t).gpr = t.gpr := rfl
theorem vgState_rd (t : State) : (vgState t).rd = t.rd := rfl
theorem vgState_wr (t : State) : (vgState t).wr = t.wr := rfl

/-- The state after the exchange's push. -/
def pushed (s : State) : State :=
  { pushRegs s [.rdi] with wr := ⟨s.gpr .rsp - BitVec.ofNat 64 8, 8⟩ :: s.wr }

/-- The state after the exchange's push and call. -/
def pushCall (s : State) : State :=
  { (pushed s).setReg .rsp ((pushed s).gpr .rsp - 8) with
    mem := (pushed s).mem.writeW ((pushed s).gpr .rsp - 8) ((pushed s).unknowns 0)
    unknowns := fun n => (pushed s).unknowns (n + 1) }

theorem push_rdi (s : State) (h : 8 ≤ (s.gpr .rsp).toNat) : push (.push [.rdi]) s = some (pushed s) := by
  simp only [push]
  split
  · rfl
  · next hn => exact (hn ⟨by simp, by simp, by simpa using h⟩).elim

theorem call_pushed (s : State) : call (pushed s) = some (pushCall s) := rfl

theorem pushed_gpr (s : State) (r : Reg) :
    (pushed s).gpr r = if r = .rsp then s.gpr .rsp - 8 else s.gpr r := rfl

theorem pushCall_gpr (s : State) (r : Reg) :
    (pushCall s).gpr r = if r = .rsp then s.gpr .rsp - 8 - 8 else s.gpr r := by
  show (if r = .rsp then (pushed s).gpr .rsp - 8 else (pushed s).gpr r) = _
  rw [pushed_gpr, pushed_gpr]
  by_cases h : r = .rsp <;> simp [h]

theorem pushCall_mem (s : State) : (pushCall s).mem =
    (s.mem.writeW (s.gpr .rsp - 8) (s.gpr .rdi)).writeW (s.gpr .rsp - 8 - 8) (s.unknowns 0) := by
  show (pushed s).mem.writeW ((pushed s).gpr .rsp - 8) ((pushed s).unknowns 0) = _
  rw [pushed_gpr, if_pos rfl]
  rfl

theorem pushCall_rd (s : State) : (pushCall s).rd = s.rd := rfl
theorem pushCall_wr (s : State) : (pushCall s).wr = ⟨s.gpr .rsp - BitVec.ofNat 64 8, 8⟩ :: s.wr := rfl
theorem pushCall_unknowns (s : State) (n : Nat) : (pushCall s).unknowns n = s.unknowns (n + 1) := rfl

theorem init_reg (p : XReg) : Abs.init.reg p = some (.reg (.lo p)) := by cases p <;> rfl

theorem rel_init {t : State} (hpre : (exchangeContract VG.X86_64.abi 120).pre t) :
    Rel (frameOf t) Abs.init (pushCall (vgState t)) (pushCall t) := by
  have hE : 120 ≤ (t.gpr .rsp).toNat := (exchange_pre_parts hpre).1 (by decide)
  refine ⟨⟨fun r _ => rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_, fun r hr x hxr => ?_⟩,
    rfl, rfl, fun _ => ⟨?_, ?_⟩, fun h => by simp [Abs.init] at h, fun _ n => ?_,
    fun h => by simp [Abs.init] at h,
    by decide, by decide, fun p v hv => ?_, fun k v hv => by simp [Abs.slot, Abs.init] at hv⟩
  · show _ = _ - 0
    rw [pushCall_gpr, pushCall_gpr, vgState_gpr]
    simp
  · rfl
  · simp only [pushCall_rd, pushCall_wr, vgState_rd, vgState_wr, vgState_gpr, List.mem_append,
      List.mem_cons] at hr
    rcases hr with hr | hr | hr
    · exact stack_frame hpre rfl (List.mem_append_left _ hr) hxr
    · subst hr
      show ¬ (frameOf t).Contains x 1
      simp only [Region.Contains, frameOf, planFrame] at hxr ⊢
      bv_omega
    · exact stack_frame hpre rfl (List.mem_append_right _ hr) hxr
  · rw [pushCall_gpr, if_pos rfl, vgState_gpr]
    simp only [frameOf, Region.mk.injEq, and_true, planFrame]
    bv_omega
  · rw [pushCall_gpr, if_pos rfl, vgState_gpr]
    simp only [planFrame]
    bv_omega
  · rw [pushCall_unknowns, pushCall_unknowns]
    show (if n + 1 = 0 then t.unknowns 0 else t.unknowns (n + 1 + planFrame / 4)) =
      t.unknowns (n + planFrame / 4 + 1)
    rw [if_neg (by omega)]
    congr 1
  · rw [init_reg] at hv; cases hv; rfl

/-! ## The trace -/

/-- How the re-encoded exchange's trace follows from VG's, where the frame
is at `σ`, the checker's state after the ladder's function being `A₁`. -/
def TX (σ : Addr) (A₁ : Abs) (L T : List Leak) : Prop :=
  ∃ p a lx b q lr lx' lr', L = p ++ a :: (lx ++ b :: (q ++ lr)) ∧
    T = p ++ a :: (lx' ++ b :: (q ++ lr')) ∧ p.length = 1 ∧ q.length = 1 ∧
    TR σ Impl.X25519.X86_64.x25519Ifma Abs.init x25519 lx lx' ∧ TR σ vgRest (A₁.up 16) vexRest lr lr'

theorem TX.det {σ : Addr} {A₁ : Abs} {L T₁ T₂ : List Leak} (h₁ : TX σ A₁ L T₁) (h₂ : TX σ A₁ L T₂) :
    T₁ = T₂ := by
  obtain ⟨p, a, lx, b, q, lr, lx', lr', hL, rfl, hp, hq, t₁, t₂⟩ := h₁
  obtain ⟨p₂, a₂, lx₂, b₂, q₂, lr₂, lx₂', lr₂', hL₂, rfl, hp₂, hq₂, u₁, u₂⟩ := h₂
  rw [hL] at hL₂
  obtain ⟨rfl, h₃⟩ := List.append_inj hL₂ (hp.trans hp₂.symm)
  simp only [List.cons.injEq] at h₃
  obtain ⟨rfl, h₄⟩ := h₃
  obtain ⟨rfl, rfl⟩ := TR.det σ _ _ _ t₁ u₁ h₄
  simp only [List.append_cancel_left_eq, List.cons.injEq] at h₄
  obtain ⟨rfl, h₅⟩ := h₄
  obtain ⟨rfl, h₆⟩ := List.append_inj h₅ (hq.trans hq₂.symm)
  obtain ⟨-, rfl⟩ := TR.det σ _ _ _ t₂ u₂ (r₁ := []) (r₂ := []) (by rw [h₆])
  rfl

/-! ## The simulation -/

theorem exchange_sim {t : State} (hpre : (exchangeContract VG.X86_64.abi 120).pre t) {A₁ Af : Abs}
    (hc₁ : chkCode Impl.X25519.X86_64.x25519Ifma Abs.init x25519 = some A₁) (hm₁ : A₁.mode = .post)
    (hc₂ : chkCode vgRest (A₁.up 16) vexRest = some Af) (hm₂ : Af.mode = .post)
    (hd : Af.dlen ≤ planFrame)
    {L : List Leak} {sf : State} (he : Exec isa vgExchange (vgState t) L sf) :
    ∃ T tf, Exec isa exchange t T tf ∧ tf.gpr = sf.gpr ∧ tf.mxcsr = sf.mxcsr ∧
      (∀ x, ¬ (frameOf t).Contains x 1 → tf.mem x = sf.mem x) ∧ TX (frameOf t).base A₁ L T := by
  have hE : 120 ≤ (t.gpr .rsp).toNat := (exchange_pre_parts hpre).1 (by decide)
  have h8 : 8 ≤ (t.gpr .rsp).toNat := by omega
  rw [vg_shape] at he
  cases he with
  | seq e12 e3 =>
  cases e12 with
  | @seq _ _ _ sb _ _ _ ef e1 =>
  cases ef with
  | @frame _ _ _ _ p1 p2 _ lc hpush ec hpop =>
  cases ec with
  | @call _ _ _ c1 c2 _ lx hcall ex hret =>
  have hp1 : push (.push [.rdi]) (vgState t) = some p1 := hpush
  rw [push_rdi (vgState t) h8] at hp1
  cases hp1
  have hcl : call (pushed (vgState t)) = some c1 := hcall
  rw [call_pushed] at hcl
  cases hcl
  have hR1 := rel_init hpre
  obtain ⟨d2, lx', ex', hR2, tr1, -⟩ := sim _ _ _ _ _ _ _ _ hc₁ hR1 ex
  -- the return
  have hrsp1 : (pushCall t).gpr .rsp = (pushCall (vgState t)).gpr .rsp := rfl
  have hra : (pushCall t).mem.readW ((pushCall t).gpr .rsp) 64 =
      (pushCall (vgState t)).mem.readW ((pushCall (vgState t)).gpr .rsp) 64 := rfl
  have hret₁ : ret (pushCall (vgState t)) c2 = some p2 := hret
  have hpc : (pushCall (vgState t)).gpr .rsp = t.gpr .rsp - 8 - 8 := by
    rw [pushCall_gpr, if_pos rfl, vgState_gpr]
  have hc2r : c2.gpr .rsp = (pushCall (vgState t)).gpr .rsp ∧ p2.gpr .rsp = c2.gpr .rsp + 8 := by
    have h' := hret₁
    unfold X86_64.ret at h'
    split at h'
    · next hc => cases h'; exact ⟨hc.1, by simp [State.setReg]⟩
    · cases h'
  have hst2 := (hR2.stack hm₁).1
  rw [hc2r.1, hpc] at hst2
  simp only [frameOf] at hst2
  have htop : A₁.top = 96 := by bv_omega
  obtain ⟨p2', hret', hR3⟩ := hR2.retPost hm₁ hrsp1 hra hret₁ (T := A₁.top + 8)
    (by rw [hc2r.2, hc2r.1, hpc, htop]; simp only [frameOf]; bv_omega) rfl
  -- the pop
  have hpop₁ : pop (.pop .rdx 1) (pushed (vgState t)) p2 = some sb := hpop
  have hsb : sb.gpr .rsp = p2.gpr .rsp + 8 := by
    have h' := hpop₁
    simp only [pop] at h'
    split at h'
    · cases h'; simp [popReg, State.setReg]
    · cases h'
  obtain ⟨tf₀, hpop', hR4⟩ := hR3.pop1Post hm₁ (sp := pushed (vgState t)) (tp := pushed t) rfl rfl
    hpop₁ (T := A₁.top + 16)
    (by rw [hsb, hc2r.2, hc2r.1, hpc, htop]; simp only [frameOf]; bv_omega)
    (by show A₁.top + 8 ≤ A₁.top + 16; omega)
  have hgp := (hR3.post_srel hm₁).1
  -- the rest
  obtain ⟨tf, lr', er', hRf, tr2, -⟩ := sim _ _ _ _ _ _ _ _ hc₂ hR4 (Exec.seq e1 e3)
  unfold vexRest at er'
  cases er' with
  | seq e1' e3' =>
  have ev : Exec isa (.seq (.seq (.frame (.push [.rdi]) (.call "vg_x25519_ifma" x25519) (.pop .rdx 1))
      (tails exchange).1) (tails exchange).2) t _ tf :=
    .seq (.seq (.frame (push_rdi t h8) (.call (call_pushed t) ex' hret') hpop') e1') e3'
  rw [← vex_shape] at ev
  obtain ⟨hgf, hmf, -, -, -⟩ := hRf.post_srel hm₂
  refine ⟨_, tf, ev, hgf, hRf.mxcsr, fun x hx => hmf x fun hc => hx ?_, ?_⟩
  · simp only [Region.Contains, frameOf] at hc ⊢
    omega
  · have hb : isa.retAddrs d2 = [c2.gpr .rsp] := by
      show [d2.gpr .rsp] = _
      rw [(hR2.post_srel hm₁).1]
    have hq : isa.addrs (.pop .rdx 1) p2' = isa.addrs (.pop .rdx 1) p2 := by
      simp [addrs, hgp]
    refine ⟨List.map Leak.addr (isa.addrs (.push [.rdi]) (vgState t)),
      .addr ((pushed (vgState t)).gpr .rsp - 8), lx, .addr (c2.gpr .rsp),
      List.map Leak.addr (isa.addrs (.pop .rdx 1) p2), _, lx', _, ?_, ?_,
      by simp [isa, addrs], by simp [isa, addrs], tr1, tr2⟩
    · simp only [List.append_assoc]
      rfl
    · rw [hb, hq]
      simp only [List.append_assoc]
      rfl

/-! ## The theorem -/

theorem exchange_pub_rsp {s₁ s₂ : State} (h : (exchangeContract VG.X86_64.abi 120).pub s₁ s₂) :
    s₁.gpr .rsp = s₂.gpr .rsp := by
  simp only [exchangeContract, Sig.contract] at h
  split at h
  · exact h.elim
  · exact h.1.1

theorem exchange_verified
    (hvg : Verified VG.X86_64.target vgExchange (exchangeContract VG.X86_64.abi 24)) :
    Verified VG.X86_64.target exchange (exchangeContract VG.X86_64.abi 120) := by
  obtain ⟨A₁, Af, hc₁, hm₁, hc₂, hm₂, hd⟩ := chkAll_spec
  obtain ⟨hfun, hct, -⟩ := hvg
  have hpre' : ∀ t, (exchangeContract VG.X86_64.abi 120).pre t →
      (exchangeContract VG.X86_64.abi 24).pre (vgState t) :=
    fun t h => exchange_pre_transfer (n := 120) (n' := 24) (by decide) rfl rfl rfl h
  refine ⟨fun t ht => ?_, fun t₁ t₂ T₁ T₂ t₁' t₂' h₁ h₂ hp e₁ e₂ => ?_, ⟨witness, witness_pre⟩⟩
  · obtain ⟨L, sf, he, habi, hpost⟩ := hfun _ (hpre' t ht)
    obtain ⟨T, tf, et, hg, hx, hmem, -⟩ := exchange_sim ht hc₁ hm₁ hc₂ hm₂ hd he
    obtain ⟨-, -, -, -, -, hrdi⟩ := exchange_pre_parts ht
    refine ⟨T, tf, et, ⟨fun r hr => by rw [hg]; exact habi.1 r hr, ?_, by rw [hx]; exact habi.2.2⟩, ?_⟩
    · refine Eq.trans (readW_congr fun k hk => hmem _ ?_) habi.2.1
      intro hF
      simp only [Region.Contains, frameOf, planFrame, vgState_gpr] at hF
      bv_omega
    · rw [exchange_post] at hpost ⊢
      have hb : bytesAt tf.mem (t.gpr .rdi) 32 = bytesAt sf.mem (t.gpr .rdi) 32 := by
        unfold bytesAt
        refine List.map_congr_left fun i hi => hmem _ (stack_frame ht rfl
          (List.mem_append_right _ hrdi) ?_)
        simp only [List.mem_range] at hi
        simp only [Region.Contains]
        bv_omega
      rw [hb, hg]
      exact hpost
  · obtain ⟨L₁, sf₁, he₁, -, -⟩ := hfun _ (hpre' _ h₁)
    obtain ⟨L₂, sf₂, he₂, -, -⟩ := hfun _ (hpre' _ h₂)
    have hL := hct _ _ _ _ _ _ (hpre' _ h₁) (hpre' _ h₂)
      (exchange_pub_transfer (n := 120) (n' := 24) (s₁ := t₁) (s₂ := t₂) rfl rfl rfl rfl hp) he₁ he₂
    obtain ⟨T₁', u₁, e₁', -, -, -, tx₁⟩ := exchange_sim h₁ hc₁ hm₁ hc₂ hm₂ hd he₁
    obtain ⟨T₂', u₂, e₂', -, -, -, tx₂⟩ := exchange_sim h₂ hc₁ hm₁ hc₂ hm₂ hd he₂
    rw [(Exec.det e₁ e₁').1, (Exec.det e₂ e₂').1]
    have hσ : (frameOf t₁).base = (frameOf t₂).base := by
      simp only [frameOf, exchange_pub_rsp hp]
    rw [hL, hσ] at tx₁
    exact TX.det tx₁ tx₂

end AvxIfma
