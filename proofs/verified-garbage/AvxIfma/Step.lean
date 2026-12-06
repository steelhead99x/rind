import AvxIfma.Rel

/-!
# Each step of the checker is sound

`step_sound`, `vexOnly_sound`, `vgOnly_sound`: what the checker accepts of
one instruction of the original (and its counterpart) keeps `Rel`, and the
re-encoded code's accesses are the original's, but for the slots of its
frame, whose addresses `vexAddrs` gives.
-/

namespace AvxIfma

open VG VG.X86_64

variable {F : Region} {A A' : Abs} {s t s₁ : State}

theorem noRsp_ok {A : Abs} {rs : List Reg} (h : noRsp A rs = true) : RspOK (δof A.mode) rs := by
  unfold noRsp at h
  by_cases hm : A.mode = .frame
  · right; simp [hm] at h; exact h
  · left; cases e : A.mode <;> simp_all [δof]

theorem Val.get_same {s s₁ : State} (h : Same s s₁) (v : Val) : v.get s₁ = v.get s := by
  cases v with
  | reg r => cases r <;> simp [Val.get, State.vy, State.ymm, h.xmm, h.ymmHi, h.ymmH]
  | zero => rfl

theorem Rel.slot_lt (h : Rel F A s t) {k : Nat} {v : Val} (hs : A.slot k = some v) :
    A.mode = .frame ∧ k < planFrame / 32 := by
  have hk : k < A.slots.length := by
    unfold Abs.slot at hs
    rcases Nat.lt_or_ge k A.slots.length with hk | hk
    · exact hk
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk] at hs
      cases hs
  have := h.slotsLen
  by_cases hm : A.mode = .frame
  · simp [hm] at this; exact ⟨hm, this ▸ hk⟩
  · rw [if_neg hm] at this; omega

theorem Rel.base (h : Rel F A s t) (hm : A.mode = .frame) : F = ⟨t.gpr .rsp, planFrame⟩ := by
  have hf := (h.floc (by simp [hm])).1
  have hr := h.srel.rsp
  simp only [hm, δof] at hr
  rw [hf, hr]

theorem Rel.slot_in (h : Rel F A s t) (hm : A.mode = .frame) {j : Nat} (hj : j < planFrame) :
    F.Contains (t.gpr .rsp + BitVec.ofNat 64 j) 1 := by
  rw [h.base hm]
  unfold Region.Contains
  have e : t.gpr .rsp + BitVec.ofNat 64 j - t.gpr .rsp = BitVec.ofNat 64 j := by bv_omega
  simp only [e, BitVec.toNat_ofNat]
  simp [planFrame] at hj ⊢; omega

theorem Fof_frame (hm : A.mode = .frame) : Fof F A.mode = F := by simp [hm, Fof]

/-- After a general-purpose instruction. -/
theorem Rel.ofOut {t₁ : State} (h : Rel F A s t)
    (o : Out (Fof F A.mode) (δof A.mode) (Wof F A.mode) s s₁ t t₁) : Rel F A s₁ t₁ where
  srel := o.rel
  mxcsr := by rw [o.tS.mxcsr, o.sS.mxcsr]; exact h.mxcsr
  syms := by rw [o.tS.syms, o.sS.syms]; exact h.syms
  floc hm := by rw [o.sR]; exact h.floc hm
  fmem hm x hx := by
    have hF : Fof F A.mode = F := by cases e : A.mode <;> simp_all [Fof]
    rw [o.sF x (by rw [hF]; exact hx), o.tS.unknowns]; exact h.fmem hm x hx
  unk hm n := by rw [o.sS.unknowns, o.tS.unknowns]; exact h.unk hm n
  unkPost hm := by rw [o.sS.unknowns, o.tS.unknowns]; exact h.unkPost hm
  regsLen := h.regsLen
  slotsLen := h.slotsLen
  vreg p v hv := by
    rw [Val.get_same o.sS]
    simp only [State.ymm, o.tS.xmm, o.tS.ymmHi]
    exact h.vreg p v hv
  vslot k v hv i hi := by
    obtain ⟨hm, hk⟩ := h.slot_lt hv
    rw [Val.get_same o.sS, o.tR,
      o.tF _ ((Fof_frame hm).symm ▸ h.slot_in hm (by simp [planFrame] at hk ⊢; omega))]
    exact h.vslot k v hv i hi

/-- The registers of `ymm0`–`ymm15` a re-encoded instruction reads hold the
original's sources. -/
theorem srcsHeld_vals (h : Rel F A s t) (rs : List VReg) :
    ∀ (ps : List VReg), srcsHeld A rs ps = true → ps.map t.vy = rs.map s.vy := by
  induction rs with
  | nil => intro ps hh; cases ps with
    | nil => simp
    | cons => simp [srcsHeld] at hh
  | cons r rs ih =>
    intro ps hh
    match ps, hh with
    | .lo p :: ps, hh =>
      simp only [srcsHeld, Bool.and_eq_true, beq_iff_eq] at hh
      simp only [List.map_cons, ih ps hh.2, List.cons.injEq, and_true]
      exact h.vreg p _ hh.1
    | [], hh => simp [srcsHeld] at hh
    | .hi _ :: _, hh => simp [srcsHeld] at hh

theorem pxor_lanes (x : BitVec 256) : lanes256 XBinOp.pxor.eval x x = 0 := by
  have e : ∀ a : BitVec 128, XBinOp.eval .pxor a a = 0 := fun a => BitVec.xor_self (x := a)
  simp only [lanes256, e]
  decide

theorem zeroIdiom_ev {vi : VI} (hz : zeroIdiom vi = true) (f : VReg → BitVec 256)
    (gs : List (BitVec 64)) : ev vi.k vi.len (vi.srcs.map f) gs = 0 := by
  rcases vi with ⟨d, srcs, g, k, len⟩
  unfold zeroIdiom at hz
  simp only [Bool.and_eq_true] at hz
  obtain ⟨hk, hs⟩ := hz
  have hk' : k = .bin .pxor := by simpa using hk
  subst hk'
  rcases srcs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hs
  subst hs
  cases len <;> simp only [ev, evFull, List.map_cons, List.map_nil, pxor_lanes]
  decide

theorem stepVec_sound (hst : stepVec A i j = some A') (h : Rel F A s t) (hs : exec i s = some s₁) :
    ∃ t₁, exec j t = some t₁ ∧ Rel F A' s₁ t₁ ∧ addrs j t = addrs i s ∧ s₁.wr = s.wr := by
  unfold stepVec at hst
  split at hst
  · next vi vj hvi hvj =>
    split at hst
    · next p hp =>
      split at hst
      · next hc =>
        cases hst
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hc
        obtain ⟨⟨⟨⟨hk, hl⟩, hg⟩, hr⟩, hsrc⟩ := hc
        obtain ⟨hi, hai⟩ := exec_vinfo hvi s
        obtain ⟨hj, haj⟩ := exec_vinfo hvj t
        rw [hi] at hs; cases hs
        rw [hp] at hj
        have hval : ev vj.k vj.len (vj.srcs.map t.vy) (vj.gs.map t.gpr) =
            ev vi.k vi.len (vi.srcs.map s.vy) (vi.gs.map s.gpr) := by
          have hgs : vj.gs.map t.gpr = vi.gs.map s.gpr := by
            rw [← hg]; exact List.map_congr_left fun r hr' =>
              h.srel.gpr_of (noRsp_ok hr) (hg ▸ hr')
          rcases hsrc with ⟨hz1, hz2⟩ | hsrc
          · rw [zeroIdiom_ev hz1, zeroIdiom_ev hz2]
          · rw [srcsHeld_vals h _ _ hsrc, hk, hl, hgs]
        refine ⟨_, hj, ?_, by rw [hai, haj], (VecOnly.setVy _ _ _).wr⟩
        have h1 := h.vgWrite
          (VecOnly.setVy s vi.d (ev vi.k vi.len (vi.srcs.map s.vy) (vi.gs.map s.gpr))) vi.d
          fun r hr' => by
          rw [vy_setVy, if_neg hr']
        refine h1.vexWrite
          (VecOnly.setVy t _ (ev vj.k vj.len (vj.srcs.map t.vy) (vj.gs.map t.gpr))) p (fun q hq => by rw [ymm_setVy, if_neg hq]) _ ?_
        intro w hw; cases hw
        rw [ymm_setVy, if_pos rfl, hval]
        simp [Val.get, vy_setVy]
      · cases hst
    · cases hst
  · cases hst

theorem stepScalar_sound (hst : stepScalar A i j = some A') (h : Rel F A s t)
    (hs : exec i s = some s₁) : ∃ t₁, exec j t = some t₁ ∧ Rel F A' s₁ t₁ ∧ addrs j t = addrs i s ∧ s₁.wr = s.wr := by
  unfold stepScalar at hst
  split at hst
  · next rd wr hi =>
    split at hst
    · next hc =>
      cases hst
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨hij, hr⟩, hw⟩ := hc
      subst hij
      have hw' : Reg.rsp ∉ wr := by simpa using hw
      obtain ⟨t₁, ht, o, ha⟩ := scalar_sim hi (noRsp_ok hr) hw' h.srel hs
      exact ⟨t₁, ht, h.ofOut o, ha, o.sS.wr⟩
    · cases hst
  · cases hst

/-- The vector registers change, with what `A'` says of them. -/
theorem Rel.vec {B : Abs} {t₁ : State} (h : Rel F A s t) (hs : VecOnly s s₁) (ht : VecOnly t t₁)
    (hm : B.mode = A.mode) (hrl : B.regs.length = 16) (hsl : B.slots.length = A.slots.length)
    (hreg : ∀ p v, B.reg p = some v → t₁.ymm p = v.get s₁)
    (hslot : ∀ k v, B.slot k = some v → A.slot k = some v ∧ v.get s₁ = v.get s) :
    Rel F B s₁ t₁ := by
  obtain ⟨⟨g, rs, cf, zf, sf, of, rd, wr, mem, sep⟩, mx, sy, floc, fmem, unk, unkP, rl, sl, vr, vs⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [hm, hs.gpr, hs.cf, hs.zf, hs.sf, hs.of, hs.mem, hs.rd, hs.wr,
    hs.unknowns, hs.mxcsr, hs.syms, ht.gpr, ht.cf, ht.zf, ht.sf, ht.of, ht.mem, ht.rd, ht.wr,
    ht.unknowns, ht.mxcsr, ht.syms, hrl, hsl]
  all_goals first | assumption | skip
  · intro k v hv i hi
    obtain ⟨ha, hg⟩ := hslot k v hv
    rw [hg]; exact vs k v ha i hi

theorem getD_map_none (l : List (Option Val)) (f : Option Val → Option Val) (hf : f none = none)
    (i : Nat) : (l.map f).getD i none = f (l.getD i none) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [hf]

theorem VecOnly.setXmm (s : State) (d : XReg) (v : BitVec 128) : VecOnly s (s.setXmm d v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ymm_eq_parts {s t : State} {p r : XReg} (h : t.ymm p = s.ymm r) :
    t.xmm p = s.xmm r ∧ t.ymmHi p = s.ymmHi r := by
  constructor
  · rw [xmm_ymm t, xmm_ymm s, h]
  · have := congrArg (fun x : BitVec 256 => x.extractLsb' 128 128) h
    simpa [State.ymm, ex_hi] using this

theorem stepMem_sound (hst : stepMem A i j = some A') (h : Rel F A s t) (hs : exec i s = some s₁) :
    ∃ t₁, exec j t = some t₁ ∧ Rel F A' s₁ t₁ ∧ addrs j t = addrs i s ∧ s₁.wr = s.wr := by
  unfold stepMem at hst
  split at hst
  · -- vmovdquLoad
    next d m p m' =>
    split at hst
    · next hc =>
      cases hst
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hr⟩ := hc
      have he := h.srel.ea (noRsp_ok hr)
      simp only [exec, addrs] at hs ⊢
      obtain ⟨v, hl, rfl⟩ := Option.map_eq_some_iff.1 hs
      rw [he, load256_eq h.srel hl]
      refine ⟨_, rfl, ?_, rfl, rfl⟩
      simp only [setV256, join256]
      have h1 := h.vgWrite (VecOnly.setVy s (.lo d) v) (.lo d) fun r hr' => by
        rw [vy_setVy, if_neg hr']
      refine h1.vexWrite (VecOnly.setVy t _ v) p (fun q hq => by rw [ymm_setVy, if_neg hq]) _ ?_
      intro w hw; cases hw
      rw [ymm_setVy, if_pos rfl]
      simp [Val.get, vy_setVy]
    · cases hst
  · -- vmovdquStore
    next m r m' p =>
    split at hst
    · next hc =>
      cases hst
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, hr⟩, hp⟩ := hc
      have he := h.srel.ea (noRsp_ok hr)
      simp only [exec, addrs] at hs ⊢
      rw [he, h.vreg p _ hp]
      obtain ⟨t₁, ht, o⟩ := store256_eq h.srel hs
      exact ⟨t₁, ht, h.ofOut o, rfl, o.sS.wr⟩
    · cases hst
  · -- movdquStore
    next m r m' p =>
    split at hst
    · next hc =>
      cases hst
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, hr⟩, hp⟩ := hc
      have he := h.srel.ea (noRsp_ok hr)
      simp only [exec, addrs] at hs ⊢
      rw [he, (ymm_eq_parts (h.vreg p _ hp)).1]
      obtain ⟨t₁, ht, o⟩ := store128_eq h.srel hs
      exact ⟨t₁, ht, h.ofOut o, rfl, o.sS.wr⟩
    · cases hst
  · -- movqR
    next d r d' p =>
    split at hst
    · next hc =>
      cases hst
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨rfl, hd⟩, hp⟩ := hc
      simp only [exec, addrs, Option.some.injEq] at hs ⊢
      subst hs
      rw [(ymm_eq_parts (h.vreg p _ hp)).1]
      exact ⟨_, rfl, h.ofOut ((Out.refl h.srel).setReg hd _), by first | rfl | trivial, rfl⟩
    · cases hst
  · -- xop movq
    next d g d' g' =>
    split at hst
    · next hc =>
      cases hst
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, hr⟩ := hc
      have hg := h.srel.gpr_of (noRsp_ok hr) (List.mem_singleton_self g)
      simp only [exec, addrs, XOp.exec, Option.some.injEq] at hs ⊢
      subst hs
      rw [hg]
      refine ⟨_, rfl, ?_, by first | rfl | trivial, rfl⟩
      have h1 := h.vgWrite (VecOnly.setXmm s d ((0 : BitVec 64) ++ s.gpr g)) (.lo d) fun r hr' => by
        cases r with
        | lo q =>
          have : q ≠ d := fun e => hr' (e ▸ rfl)
          simp [State.vy, State.ymm, State.setXmm, this]
        | hi q => rfl
      refine h1.vexWrite (VecOnly.setXmm t d ((0 : BitVec 64) ++ s.gpr g)) d (fun q hq => by
        simp [State.ymm, State.setXmm, hq]) _ ?_
      intro w hw
      split at hw
      · next hd =>
        cases hw
        have := (ymm_eq_parts (h.vreg d _ (by simpa using hd))).2
        simp [Val.get, State.vy, State.ymm, State.setXmm, this]
      · cases hw
    · cases hst
  · -- vzeroupper
    cases hst
    simp only [exec, addrs, VOp.exec, Option.some.injEq] at hs ⊢
    subst hs
    refine ⟨_, rfl, ?_, by first | rfl | trivial, rfl⟩
    refine h.vec ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp [h.regsLen]) (by simp)
      ?_ ?_
    · intro q w hw
      simp only [Abs.reg] at hw
      rw [getD_map_none _ _ rfl] at hw
      change _ = some w at hw
      cases ha : A.reg q with
      | none => simp only [Abs.reg] at ha; rw [ha] at hw; cases hw
      | some a =>
        have hv := h.vreg q a ha
        simp only [Abs.reg] at ha
        rw [ha] at hw
        match a, hw with
        | .reg (.lo r), hw =>
          cases hw
          have := (ymm_eq_parts hv).1
          simp [Val.get, State.vy, State.ymm, this]
        | .zero, hw =>
          cases hw
          have h0 : t.xmm q = 0 := by rw [xmm_ymm, hv]; rfl
          simp [Val.get, State.ymm, h0]
        | .reg (.hi _), hw => cases hw
    · intro k w hw
      simp only [Abs.slot] at hw
      rw [getD_map_none _ _ rfl] at hw
      cases ha : A.slots.getD k none with
      | none => rw [ha] at hw; cases hw
      | some a =>
        rw [ha] at hw
        match a, hw with
        | .reg (.lo r), hw => cases hw
        | .reg (.hi r), hw => cases hw; exact ⟨ha, rfl⟩
        | .zero, hw => cases hw; exact ⟨ha, rfl⟩
  · cases hst

theorem step_sound (hst : step A i j = some A') (h : Rel F A s t) (hs : exec i s = some s₁) :
    ∃ t₁, exec j t = some t₁ ∧ Rel F A' s₁ t₁ ∧ addrs j t = addrs i s ∧ s₁.wr = s.wr := by
  unfold step at hst
  cases h1 : stepVec A i j with
  | some B => simp only [h1, Option.orElse, Option.some.injEq] at hst; subst hst; exact stepVec_sound h1 h hs
  | none =>
    cases h2 : stepMem A i j with
    | some B =>
      simp only [h1, h2, Option.orElse, Option.some.injEq] at hst; subst hst
      exact stepMem_sound h2 h hs
    | none =>
      simp only [h1, h2, Option.orElse] at hst
      exact stepScalar_sound hst h hs

/-- The addresses an instruction of the re-encoded code alone accesses: a
slot of its frame, whose base is `σ`. -/
def vexAddrs (σ : Addr) : Instr → List Addr
  | .vmovdquStore _ m _ => [σ + BitVec.ofInt 64 m.disp]
  | .vmovdquLoad _ _ m => [σ + BitVec.ofInt 64 m.disp]
  | _ => []

theorem slotOf_some {m : MemOp} {k : Nat} (h : slotOf m = some k) :
    m.base = .rsp ∧ m.index = none ∧ BitVec.ofInt 64 m.disp = BitVec.ofNat 64 (32 * k) ∧
      k < planFrame / 32 := by
  unfold slotOf at h
  split at h
  · next hc =>
    cases h
    obtain ⟨hb, hi, h0, hm, hk⟩ := hc
    refine ⟨hb, hi, ?_, hk⟩
    have e : BitVec.ofInt 64 m.disp = BitVec.ofNat 64 m.disp.toNat := by
      rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0]
    rw [e]; congr 1; omega
  · cases h

theorem slot_ea {m : MemOp} {k : Nat} (h : slotOf m = some k) (t : State) :
    t.ea m = t.gpr .rsp + BitVec.ofNat 64 (32 * k) := by
  obtain ⟨hb, hi, hd, -⟩ := slotOf_some h
  simp [State.ea, hi, hb, hd]

theorem slot_byte (r : Addr) {k i : Nat} :
    r + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 i = r + BitVec.ofNat 64 (32 * k + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem vexOnly_sound (hst : vexOnly A j = some A') (h : Rel F A s t) :
    ∃ t₁, exec j t = some t₁ ∧ Rel F A' s t₁ ∧ addrs j t = vexAddrs F.base j := by
  unfold vexOnly at hst
  split at hst
  · -- a save to a slot
    next m p =>
    split at hst
    · next k hm hk =>
      cases hst
      have hk3 := (slotOf_some hk).2.2.2
      have hea := slot_ea hk t
      have hbase := h.base hm
      have hwr : t.wr = F :: s.wr := by rw [h.srel.wr, hm]; rfl
      have hin : F.Contains (t.ea m) 32 := by
        rw [hbase, hea]; unfold Region.Contains
        have e : t.gpr .rsp + BitVec.ofNat 64 (32 * k) - t.gpr .rsp = BitVec.ofNat 64 (32 * k) := by
          bv_omega
        simp only [e, BitVec.toNat_ofNat]
        simp [planFrame] at hk3 ⊢; omega
      simp only [exec, State.store256, vexAddrs, addrs]
      rw [if_pos ⟨F, by rw [hwr]; exact List.mem_cons_self .., hin⟩]
      refine ⟨_, rfl, ?_, by rw [slot_ea hk t, (slotOf_some hk).2.2.1, hbase]⟩
      obtain ⟨⟨g, rs, cf, zf, sf, of, rd, wr, mem, sep⟩, mx, sy, floc, fmem, unk, unkP, rl, sl, vr, vs⟩ := h
      have hF : Fof F A.mode = F := Fof_frame hm
      refine ⟨⟨g, rs, cf, zf, sf, of, rd, wr, fun x hx => ?_, sep⟩, mx, sy, floc, fmem, unk, unkP, rl,
        by simp only [Abs.setSlot_slots_length, Abs.setSlot_mode]; exact sl, vr, ?_⟩
      · simp only [Abs.setSlot_mode, hF] at hx ⊢
        simp only [Mem.writeW, write_apply]
        split
        · next hlt => exact absurd (contains_of_written hin hlt) hx
        · exact mem x (by rw [hF]; exact hx)
      · intro k' w hw i hi
        have hkl : k < A.slots.length := by rw [sl, if_pos hm]; exact hk3
        rw [Abs.slot_setSlot _ _ _ hkl] at hw
        split at hw
        · next e =>
          subst e
          have := writeW_byte t.mem (t.ea m) (t.ymm p) hi
          rw [hea, slot_byte] at this
          dsimp only
          rw [hea, this, vr p w hw]
        · next e =>
          obtain ⟨-, hk'⟩ := Rel.slot_lt ⟨⟨g, rs, cf, zf, sf, of, rd, wr, mem, sep⟩, mx, sy, floc, fmem,
            unk, unkP, rl, sl, vr, vs⟩ hw
          dsimp only
          simp only [Mem.writeW, write_apply]
          rw [if_neg (by rw [hea]; simp [planFrame] at hk' hk3; bv_omega)]
          exact vs k' w hw i hi
    · cases hst
  · -- a restore from a slot
    next p m =>
    split at hst
    · next k hm hk =>
      cases hst
      have hk3 := (slotOf_some hk).2.2.2
      have hea := slot_ea hk t
      have hbase := h.base hm
      have hwr : t.wr = F :: s.wr := by rw [h.srel.wr, hm]; rfl
      have hin : F.Contains (t.ea m) 32 := by
        rw [hbase, hea]; unfold Region.Contains
        have e : t.gpr .rsp + BitVec.ofNat 64 (32 * k) - t.gpr .rsp = BitVec.ofNat 64 (32 * k) := by
          bv_omega
        simp only [e, BitVec.toNat_ofNat]
        simp [planFrame] at hk3 ⊢; omega
      simp only [exec, State.load256, vexAddrs, addrs]
      rw [if_pos ⟨F, by rw [hwr]; exact List.mem_append_right _ (List.mem_cons_self ..), hin⟩]
      refine ⟨_, rfl, ?_, by rw [slot_ea hk t, (slotOf_some hk).2.2.1, hbase]⟩
      simp only [Option.map_some, setV256, join256]
      refine h.vexWrite (VecOnly.setVy t _ _) p (fun q hq => by rw [ymm_setVy, if_neg hq]) _ ?_
      intro w hw
      rw [ymm_setVy, if_pos rfl]
      apply readW_of_bytes
      intro i hi
      rw [hea, slot_byte]
      exact h.vslot k w hw i hi
    · cases hst
  · -- a zeroing
    next len p a b =>
    split at hst
    · next hc =>
      cases hst
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨ha, hb⟩ := hc
      rw [ha, hb]
      have hv : vinfo (.vop (.vbin .vpxor len p p p)) =
          some ⟨.lo p, [.lo p, .lo p], [], .bin .pxor, len⟩ := rfl
      obtain ⟨hj, haj⟩ := exec_vinfo hv t
      refine ⟨_, hj, ?_, by rw [haj]; rfl⟩
      have hz : ev (.bin .pxor) len ([VReg.lo p, VReg.lo p].map t.vy) ([].map t.gpr) = 0 :=
        zeroIdiom_ev (vi := ⟨.lo p, [.lo p, .lo p], [], .bin .pxor, len⟩) (by simp [zeroIdiom]) t.vy []
      refine h.vexWrite (VecOnly.setVy t _ _) p (fun q hq => by rw [ymm_setVy, if_neg hq]) _ ?_
      intro w hw; cases hw
      rw [ymm_setVy, if_pos rfl]
      exact hz
    · cases hst
  · cases hst

theorem vy_setVz (s : State) (d r : VReg) (hr : r ≠ d) (l0 l1 l2 l3 : BitVec 128) :
    (s.setVz d l0 l1 l2 l3).vy r = s.vy r := by
  cases d <;> cases r <;> simp_all [State.setVz, State.setZ, State.setZH, State.vy, State.ymm]

theorem vgOnly_sound (hst : vgOnly A i = some A') (h : Rel F A s t) (hs : exec i s = some s₁) :
    Rel F A' s₁ t ∧ addrs i s = [] ∧ s₁.wr = s.wr := by
  unfold vgOnly at hst
  split at hst
  · next op d a b =>
    cases hst
    simp only [exec, Option.some.injEq, E5Op.exec] at hs
    subst hs
    refine ⟨h.vgWrite ?_ d fun r hr => vy_setVz s d r hr _ _ _ _, rfl, by cases d <;> rfl⟩
    cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split at hst
    · next vi hvi =>
      split at hst
      · cases hst
        obtain ⟨hi, ha⟩ := exec_vinfo hvi s
        rw [hi] at hs; cases hs
        exact ⟨h.vgWrite (VecOnly.setVy _ _ _) vi.d fun r hr => by rw [vy_setVy, if_neg hr], ha,
          (VecOnly.setVy _ _ _).wr⟩
      · cases hst
    · cases hst

end AvxIfma
