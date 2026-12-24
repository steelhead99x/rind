module

public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Pair
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Constants
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Offset
import Std.Tactic.BVDecide.Normalize.Prop
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Pair
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.PairTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Constants
meta import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Proof.Framework.Offset
meta import Std.Tactic.BVDecide.Normalize.Prop
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Squeeze
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Squeeze
meta import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.StepTiming
public import VerifiedGarbage.Proof.Framework.AArch64.TaintEraseOff
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.StepTiming
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintEraseOff
public import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCT

/-! ### `MlKem.AArch64.Kem16P.SlotTiming`, which this module and modules that import it used -/

section

/-!
# A PRF slot leaks only public pointers

As `Hybrid.step3_relCT`: the PRF's padded block (`prfBlock`) by the taint
analysis from `x28`, the call by `Hybrid.x3call_relCT`, and the squeeze's tail
with the copy of the PRF output (`prfOut`) by the taint analysis from `x19`,
`x20`, `x21` and `x28`. Each piece differs from one output to another only in
immediates and offsets, which the analysis does not read: it checks one copy
without them (`Code.eraseOff`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P
variable {sha3 : Bool}

open VG VG.AArch64 VG.Proof.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon (PairAt pairR)
open VG.Proof.Sha3.AArch64.Neon.X2 (callR)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.MlKem.AArch64.Hybrid (CallLay x3call_relCT regEq)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Spec.Sha3 (stateAt)

theorem prfWords_eraseOff (sd : Nat) (dst : Reg) (off : Nat → Nat) (N : Nat) :
    (Impl.MlKem.AArch64.Kem16P.prfWords sd dst off N).map Instr.eraseOff =
      (Impl.MlKem.AArch64.Kem16P.prfWords 0 dst (fun _ => 0) 0).map Instr.eraseOff := by
  simp only [Impl.MlKem.AArch64.Kem16P.prfWords, List.map_flatMap]
  refine congrArg (List.flatMap · (List.range 25)) (funext fun k => ?_)
  simp only [Impl.MlKem.AArch64.Kem16P.prfWord, Impl.MlKem.AArch64.Kem16P.prfWordBy]
  split <;> (try split) <;> (try split) <;> simp only [List.map_cons, List.map_nil, Instr.eraseOff]

/-- The call of `prfBlock` leaks only its public pointers. -/
theorem prfBlockCall_relCT (sd N : Nat) {σ₁ σ₂ : State} (sp : σ₁.sp = σ₂.sp)
    (h19 : σ₁.gpr .x19 = σ₂.gpr .x19) (h28 : σ₁.gpr .x28 = σ₂.gpr .x28) :
    RelCT isa (Eq2 σ₁ σ₂) (Impl.MlKem.AArch64.Kem16P.prfBlockCall sd N) TT := by
  have hr : ∀ r ∈ [Reg.x19, .x28], σ₁.gpr r = σ₂.gpr r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h19
    · exact h28
  by_cases hs : sd < 4096
  · obtain ⟨hc, h⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x28])
        (Code.eraseOff (Impl.MlKem.AArch64.Kem16P.prfBlockCall 0 0)) hc).isSome = true := ⟨_, by taint_decide⟩
    exact rel_taint [.x19, .x28] sp hr ⟨hc, VG.AArch64.Taint.isSome_check_of_eraseOff (by
      simp only [Impl.MlKem.AArch64.Kem16P.prfBlockCall, Code.eraseOff, Impl.MlKem.AArch64.ptrTo, ite_eq_left hs,
        ite_eq_left (show (0 : Nat) < 4096 by decide), List.map_append, List.map_cons, List.map_nil, Instr.eraseOff]) h⟩
  · obtain ⟨hc, h⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x28])
        (Code.eraseOff (Impl.MlKem.AArch64.Kem16P.prfBlockCall 4096 0)) hc).isSome = true := ⟨_, by taint_decide⟩
    exact rel_taint [.x19, .x28] sp hr ⟨hc, VG.AArch64.Taint.isSome_check_of_eraseOff (by
      simp only [Impl.MlKem.AArch64.Kem16P.prfBlockCall, Code.eraseOff, Impl.MlKem.AArch64.ptrTo, ite_eq_right hs,
        ite_eq_right (show ¬ (4096 : Nat) < 4096 by decide), List.map_append, List.map_cons, List.map_nil, Instr.eraseOff]) h⟩

/-- The call of `prfOut` leaks only its public pointers. -/
theorem prfOutCall_relCT (bt N : Nat) (h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff bt N) {σ₁ σ₂ : State}
    (sp : σ₁.sp = σ₂.sp) (h19 : σ₁.gpr .x19 = σ₂.gpr .x19) (h28 : σ₁.gpr .x28 = σ₂.gpr .x28) :
    RelCT isa (Eq2 σ₁ σ₂) (Impl.MlKem.AArch64.Kem16P.prfOutCall bt N) TT := by
  have hs : ¬ Impl.MlKem.AArch64.Kem16P.bufOff bt N < 4096 := Nat.not_lt.mpr h4
  obtain ⟨hc, h⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x28])
      (Code.eraseOff (Impl.MlKem.AArch64.Kem16P.prfOutCall 4096 0)) hc).isSome = true := ⟨_, by taint_decide⟩
  exact rel_taint [.x19, .x28] sp (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h19
      · exact h28) ⟨hc, VG.AArch64.Taint.isSome_check_of_eraseOff (by
    simp only [Impl.MlKem.AArch64.Kem16P.prfOutCall, Code.eraseOff, Impl.MlKem.AArch64.ptrTo, ite_eq_right hs,
      ite_eq_right (show ¬ Impl.MlKem.AArch64.Kem16P.bufOff 4096 0 < 4096 by decide),
      List.map_cons, List.map_nil, Instr.eraseOff]) h⟩

theorem SlotLay.callLay {p a b st R Bf : Addr} {s : State} (h : SlotLay p a b st R Bf s) :
    CallLay p (p + 1536) st s :=
  ⟨rfl, h.dPS, h.dPC, h.dSC, h.fC, h.cov⟩

/-- **A PRF slot** leaks only its public pointers. -/
theorem slotPrf_relCT (sd bt : Nat) {N : Nat} (hN : N < 256)
    (h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff bt N) {σ₁ σ₂ : State} {p a b st R Bf : Addr}
    (h19₁ : σ₁.gpr .x19 = p) (h20₁ : σ₁.gpr .x20 = a) (h21₁ : σ₁.gpr .x21 = b) (h28₁ : σ₁.gpr .x28 = st)
    (h19₂ : σ₂.gpr .x19 = p) (h20₂ : σ₂.gpr .x20 = a) (h21₂ : σ₂.gpr .x21 = b) (h28₂ : σ₂.gpr .x28 = st)
    (sp : σ₁.sp = σ₂.sp) (hR : st + BitVec.ofNat 64 sd = R) (hsd' : sd + 32 ≤ 32768)
    {A₁ B₁ A₂ B₂ : Spec.Sha3.State} (pair₁ : PairAt σ₁.mem p A₁ B₁) (pair₂ : PairAt σ₂.mem p A₂ B₂)
    (hl₁ : SlotLay p a b st R Bf σ₁) (hl₂ : SlotLay p a b st R Bf σ₂) :
    RelCT isa (Eq2 σ₁ σ₂) (Impl.MlKem.AArch64.Kem16P.slotPrf sha3 sd bt N) TT := by
  unfold Impl.MlKem.AArch64.Kem16P.slotPrf
  refine rel_seq (prfBlockCall_relCT sd N sp (h19₁.trans h19₂.symm) (h28₁.trans h28₂.symm))
    (prfBlockCall_ok hN h19₁ h28₁ hR hsd' (Hybrid.covers_mono hl₁.cov (by simp))
      (Hybrid.covers_mono hl₁.cov (by simp)) hl₁.dSR hl₁.dSC hl₁.dCR hl₁.rin)
    (prfBlockCall_ok hN h19₂ h28₂ hR hsd' (Hybrid.covers_mono hl₂.cov (by simp))
      (Hybrid.covers_mono hl₂.cov (by simp)) hl₂.dSR hl₂.dSC hl₂.dCR hl₂.rin)
    fun u₁ u₂ ⟨ku₁, fu₁, su₁⟩ ⟨ku₂, fu₂, su₂⟩ => ?_
  have pu₁ : PairAt u₁.mem p A₁ B₁ :=
    VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pair₁ fu₁ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl; exact hl₁.dPS; exact hl₁.dPC)
  have pu₂ : PairAt u₂.mem p A₂ B₂ :=
    VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pair₂ fu₂ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl; exact hl₂.dPS; exact hl₂.dPC)
  have c₁ := hl₁.callLay.frame ku₁.wr ku₁.sp
  have c₂ := hl₂.callLay.frame ku₂.wr ku₂.sp
  have u19₁ : u₁.gpr .x19 = p := by rw [ku₁.get .x19, h19₁]
  have u19₂ : u₂.gpr .x19 = p := by rw [ku₂.get .x19, h19₂]
  have u28₁ : u₁.gpr .x28 = st := by rw [ku₁.get .x28, h28₁]
  have u28₂ : u₂.gpr .x28 = st := by rw [ku₂.get .x28, h28₂]
  refine rel_seq (x3call_relCT (sha3 := sha3) c₁ c₂ u19₁ u19₂ u28₁ u28₂ (by rw [ku₁.sp, ku₂.sp, sp]))
    (Hybrid.x3call_ok (sha3 := sha3) (S := stateAt u₁.mem st) u19₁ c₁.hq u28₁ pu₁ rfl c₁.d01 c₁.d02 c₁.d12 c₁.f2 c₁.cov)
    (Hybrid.x3call_ok (sha3 := sha3) (S := stateAt u₂.mem st) u19₂ c₂.hq u28₂ pu₂ rfl c₂.d01 c₂.d02 c₂.d12 c₂.f2 c₂.cov)
    fun v₁ v₂ ⟨kv₁, _, pv₁, _⟩ ⟨kv₂, _, pv₂, _⟩ => ?_
  have k₁ := ku₁.trans kv₁
  have k₂ := ku₂.trans kv₂
  refine rel_seq (Hybrid.squeezeTailCall_relCT (by rw [k₁.sp, k₂.sp, sp])
      (by rw [k₁.get .x19 (by simp [Hybrid.clobbered]), k₂.get .x19 (by simp [Hybrid.clobbered]), h19₁, h19₂])
      (by rw [k₁.get .x20 (by simp [Hybrid.clobbered]), k₂.get .x20 (by simp [Hybrid.clobbered]), h20₁, h20₂])
      (by rw [k₁.get .x21 (by simp [Hybrid.clobbered]), k₂.get .x21 (by simp [Hybrid.clobbered]), h21₁, h21₂]))
    (Paired.squeezeTailCall_ok (by rw [k₁.get .x19, h19₁]) (by rw [k₁.get .x20, h20₁])
      (by rw [k₁.get .x21, h21₁]) pv₁ (fun i hi => by rw [k₁.rd, k₁.wr]; exact hl₁.hin i hi)
      (fun i hi => by rw [k₁.wr]; exact hl₁.hwa i hi) (fun i hi => by rw [k₁.wr]; exact hl₁.hwb i hi)
      hl₁.dAB hl₁.dPA hl₁.dPB hl₁.dPC hl₁.dCA hl₁.dCB
      (by rw [k₁.wr]; exact Hybrid.covers_mono hl₁.cov (by simp)))
    (Paired.squeezeTailCall_ok (by rw [k₂.get .x19, h19₂]) (by rw [k₂.get .x20, h20₂])
      (by rw [k₂.get .x21, h21₂]) pv₂ (fun i hi => by rw [k₂.rd, k₂.wr]; exact hl₂.hin i hi)
      (fun i hi => by rw [k₂.wr]; exact hl₂.hwa i hi) (fun i hi => by rw [k₂.wr]; exact hl₂.hwb i hi)
      hl₂.dAB hl₂.dPA hl₂.dPB hl₂.dPC hl₂.dCA hl₂.dCB
      (by rw [k₂.wr]; exact Hybrid.covers_mono hl₂.cov (by simp)))
    fun w₁ w₂ ⟨kw₁, _⟩ ⟨kw₂, _⟩ => ?_
  exact prfOutCall_relCT bt N h4 (by rw [kw₁.sp, kw₂.sp, k₁.sp, k₂.sp, sp])
    (by rw [kw₁.get .x19, kw₂.get .x19, k₁.get .x19 (by simp [Hybrid.clobbered]),
      k₂.get .x19 (by simp [Hybrid.clobbered]), h19₁, h19₂])
    (by rw [kw₁.get .x28, kw₂.get .x28, k₁.get .x28 (by simp [Hybrid.clobbered]),
      k₂.get .x28 (by simp [Hybrid.clobbered]), h28₁, h28₂])

end VG.Proof.MlKem.AArch64.Kem16P

end

end

/-!
# A pair computing PRF outputs leaks only public pointers and the public seed

As `Hybrid.pairMCode_relCT`, with the main squeezes of `Kem16P.stepP`
(`squeezeP_relCT`: a PRF slot by `slotPrf_relCT`, the others by
`Hybrid.plainStep_relCT`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P
variable {sha3 : Bool}

open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Impl.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon (PairAt pairR)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.MlKem.AArch64.Paired (Context stepWrites accepted seedState shakeStream BeginInput
  ParseReady finishCode finish_relCT parse_relCT exec_post seq_parts blockAt)
open VG.Proof.MlKem.AArch64.Hybrid (Prepared3 plainStep_relCT startRegs3 frame)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Spec.Sha3 (stateAt bytesAt)
open VG.Proof.Sha3 (iterF)

/-- One of the three main squeezes leaks only public pointers. -/
theorem pstep_relCT (sd bt : Nat) {init₁ init₂ s₁ s₂ : State} {p st R B₀ : Addr}
    {A₁ B₁ A₂ B₂ : Spec.Sha3.State} {N₀ m k : Nat} (hk : k < 3) (hN : N₀ + 2 < 256)
    (h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff bt N₀)
    (hl₁ : SqLayP p st R B₀ init₁) (hl₂ : SqLayP p st R B₀ init₂)
    (e28₁ : init₁.gpr .x28 = st) (e28₂ : init₂.gpr .x28 = st) (sp : init₁.sp = init₂.sp)
    (hR : st + BitVec.ofNat 64 sd = R) (hsd' : sd + 32 ≤ 32768)
    (h₁ : SInvP init₁ p st R B₀ A₁ B₁ N₀ m k s₁) (h₂ : SInvP init₂ p st R B₀ A₂ B₂ N₀ m k s₂) :
    RelCT isa (Eq2 s₁ s₂) (Impl.MlKem.AArch64.Kem16P.stepP sha3 sd bt N₀ m k) TT := by
  unfold Impl.MlKem.AArch64.Kem16P.stepP
  split
  · exact slotPrf_relCT (sha3 := sha3) sd bt (N := N₀ + k) (by omega_using [hk, hN])
      (by simp only [Impl.MlKem.AArch64.Kem16P.bufOff] at h4 ⊢; omega_using [h4])
      h₁.ptr h₁.pa h₁.pb (by rw [h₁.keep.get .x28]; exact e28₁)
      h₂.ptr h₂.pa h₂.pb (by rw [h₂.keep.get .x28]; exact e28₂)
      (by rw [h₁.keep.sp, h₂.keep.sp, sp]) hR hsd' h₁.pair h₂.pair
      ((hl₁.frame h₁.keep.rd h₁.keep.wr h₁.keep.sp).slotLay hk)
      ((hl₂.frame h₂.keep.rd h₂.keep.wr h₂.keep.sp).slotLay hk)
  · exact plainStep_relCT (sha3 := sha3) (by rw [h₁.keep.sp, h₂.keep.sp, sp]) (by rw [h₁.ptr, h₂.ptr])
      (by rw [h₁.pa, h₂.pa]) (by rw [h₁.pb, h₂.pb])

theorem sinvP_zero {s : State} {p st R B₀ : Addr} {A B : Spec.Sha3.State} {N₀ m : Nat}
    (h19 : s.gpr .x19 = p) (h20 : s.gpr .x20 = p + 400) (h21 : s.gpr .x21 = p + 904)
    (pair : PairAt s.mem p A B) : SInvP s p st R B₀ A B N₀ m 0 s :=
  ⟨Keep.refl _ _, pair, h19, by rw [h20]; exact (BitVec.add_zero _).symm,
    by rw [h21]; exact (BitVec.add_zero _).symm, Frame.refl _ _,
    fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
    fun j hj => absurd hj (by simp)⟩

/-- **The three main squeezes** leak only public pointers. -/
theorem squeezeP_relCT (sd bt : Nat) {s₁ s₂ : State} {p st R B₀ : Addr}
    {A₁ B₁ A₂ B₂ : Spec.Sha3.State} {N₀ m : Nat} (hN : N₀ + 2 < 256)
    (hbo : Impl.MlKem.AArch64.Kem16P.bufOff bt (N₀ + 2) < 65536)
    (h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff bt N₀)
    (hl₁ : SqLayP p st R B₀ s₁) (hl₂ : SqLayP p st R B₀ s₂)
    (e28₁ : s₁.gpr .x28 = st) (e28₂ : s₂.gpr .x28 = st) (sp : s₁.sp = s₂.sp)
    (hR : st + BitVec.ofNat 64 sd = R) (hsd' : sd + 32 ≤ 32768)
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff bt N₀) = B₀)
    (h₁ : SInvP s₁ p st R B₀ A₁ B₁ N₀ m 0 s₁) (h₂ : SInvP s₂ p st R B₀ A₂ B₂ N₀ m 0 s₂) :
    RelCT isa (Eq2 s₁ s₂) (.seq (Impl.MlKem.AArch64.Kem16P.stepP sha3 sd bt N₀ m 0)
      (.seq (Impl.MlKem.AArch64.Kem16P.stepP sha3 sd bt N₀ m 1) (Impl.MlKem.AArch64.Kem16P.stepP sha3 sd bt N₀ m 2))) TT := by
  refine rel_seq (pstep_relCT (sha3 := sha3) sd bt (k := 0) (by decide) hN h4 hl₁ hl₂ e28₁ e28₂ sp hR hsd' h₁ h₂)
    (pstep_ok (sha3 := sha3) sd bt (k := 0) (by decide) hN hbo hl₁ e28₁ hR hsd' hB h₁)
    (pstep_ok (sha3 := sha3) sd bt (k := 0) (by decide) hN hbo hl₂ e28₂ hR hsd' hB h₂) fun t₁ t₂ ht₁ ht₂ => ?_
  refine rel_seq (pstep_relCT (sha3 := sha3) sd bt (k := 1) (by decide) hN h4 hl₁ hl₂ e28₁ e28₂ sp hR hsd' ht₁ ht₂)
    (pstep_ok (sha3 := sha3) sd bt (k := 1) (by decide) hN hbo hl₁ e28₁ hR hsd' hB ht₁)
    (pstep_ok (sha3 := sha3) sd bt (k := 1) (by decide) hN hbo hl₂ e28₂ hR hsd' hB ht₂) fun u₁ u₂ hu₁ hu₂ => ?_
  exact pstep_relCT (sha3 := sha3) sd bt (k := 2) (by decide) hN h4 hl₁ hl₂ e28₁ e28₂ sp hR hsd' hu₁ hu₂

def prepareP (sha3 : Bool) (L : KemLay) (sd bt sb ss a b N₀ m : Nat) : Prog isa :=
  .seq (Impl.MlKem.AArch64.Paired.initCall sb ss a b L.k)
    (.seq (Impl.MlKem.AArch64.Kem16P.stepP sha3 sd bt N₀ m 0)
      (.seq (Impl.MlKem.AArch64.Kem16P.stepP sha3 sd bt N₀ m 1) (Impl.MlKem.AArch64.Kem16P.stepP sha3 sd bt N₀ m 2)))

theorem prepareP_ok (L : KemLay) (sd bt : Nat) {s : State} {p seed outA outB table st R B₀ : Addr}
    {sb ss a b N₀ m oa ob : Nat} (hN : N₀ + 2 < 256)
    (hbo : Impl.MlKem.AArch64.Kem16P.bufOff bt (N₀ + 2) < 65536)
    (hss : ss < 65536) (hsb : sb + 32 ≤ 32768)
    (h : BeginInput sb ss oa ob p seed outA outB table s) (hh : PrfInput p outA outB table st R B₀ s)
    (hR : st + BitVec.ofNat 64 sd = R) (hsd' : sd + 32 ≤ 32768)
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff bt N₀) = B₀) :
    WP isa (prepareP sha3 L sd bt sb ss a b N₀ m) s
      (Prepared3 (seedState s.mem seed a L.k) (seedState s.mem seed b L.k) oa ob p outA outB table s) := by
  refine WP.mono_syms (startP_ok (sha3 := sha3) (a := a) (b := b) (m := m) L sd bt hN hbo hss hsb h.ptr h.seedPtr
    h.readable h.separate hh.lay hh.h28 hR hsd' hB) fun u ⟨ku, fu, _, u19, _, buA, buB, _⟩ sy => ?_
  exact ⟨ku, Context.frameP h.context ku.rd ku.wr fu hh.tS hh.tF hh.tB, u19, by rw [ku.get .x28 (by decide)]; exact h.outLeft,
    by rw [ku.get .x28 (by decide)]; exact h.outRight, by rw [sy]; exact h.symbol, fun i hi => buA.byte hi,
    fun i hi => buB.byte hi⟩

/-- The start of a PRF pair. -/
theorem prepareP_relCT (L : KemLay) (sd bt : Nat) {σ₁ σ₂ : State} {p seed outA outB table st R B₀ : Addr}
    {sb ss a b N₀ m oa ob : Nat} (hN : N₀ + 2 < 256)
    (hbo : Impl.MlKem.AArch64.Kem16P.bufOff bt (N₀ + 2) < 65536)
    (h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff bt N₀)
    (hss : ss < 65536) (hsb : sb + 32 ≤ 32768)
    (h₁ : BeginInput sb ss oa ob p seed outA outB table σ₁) (hh₁ : PrfInput p outA outB table st R B₀ σ₁)
    (h₂ : BeginInput sb ss oa ob p seed outA outB table σ₂) (hh₂ : PrfInput p outA outB table st R B₀ σ₂)
    (hR : st + BitVec.ofNat 64 sd = R) (hsd' : sd + 32 ≤ 32768)
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff bt N₀) = B₀)
    (sp : σ₁.sp = σ₂.sp) :
    RelCT isa (Eq2 σ₁ σ₂) (prepareP sha3 L sd bt sb ss a b N₀ m) TT := by
  have b28 : σ₁.gpr .x28 = σ₂.gpr .x28 := by rw [hh₁.h28, hh₂.h28]
  have initCT : RelCT isa (Eq2 σ₁ σ₂) (Impl.MlKem.AArch64.Paired.initCall sb ss a b L.k) TT := by
    intro t v tr ur t' v' hh et ev
    obtain ⟨rfl, rfl⟩ := hh
    exact ⟨Paired.initCall_ct sb ss a b L.k _ _ _ _ _ _ trivial trivial
      (agree_of sp (by intro r hr; rw [List.mem_singleton.mp hr]; exact b28)) et ev, trivial⟩
  refine rel_seq initCT
    (Paired.initCall_ok (a := a) (b := b) (k := L.k) hss hsb h₁.ptr h₁.seedPtr h₁.readable
      hh₁.lay.scratch h₁.separate)
    (Paired.initCall_ok (a := a) (b := b) (k := L.k) hss hsb h₂.ptr h₂.seedPtr h₂.readable
      hh₂.lay.scratch h₂.separate)
    fun u₁ u₂ ⟨ku₁, _, _, h19₁, h20₁, h21₁, _, pair₁⟩ ⟨ku₂, _, _, h19₂, h20₂, h21₂, _, pair₂⟩ => ?_
  · exact squeezeP_relCT (sha3 := sha3) sd bt hN hbo h4 (hh₁.lay.frame ku₁.rd ku₁.wr ku₁.sp) (hh₂.lay.frame ku₂.rd ku₂.wr ku₂.sp)
      (by rw [ku₁.get .x28]; exact hh₁.h28) (by rw [ku₂.get .x28]; exact hh₂.h28)
      (by rw [ku₁.sp, ku₂.sp, sp]) hR hsd' hB
      (sinvP_zero h19₁ h20₁ h21₁ pair₁) (sinvP_zero h19₂ h20₂ h21₂ pair₂)

theorem beginP_relCT {w16 : Bool} (L : KemLay) (sd bt : Nat) {σ₁ σ₂ : State} {p seed outA outB table st R B₀ : Addr}
    {sb ss a b N₀ m oa ob : Nat} (hN : N₀ + 2 < 256)
    (hbo : Impl.MlKem.AArch64.Kem16P.bufOff bt (N₀ + 2) < 65536)
    (h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff bt N₀)
    (hss : ss < 65536) (hsb : sb + 32 ≤ 32768) (hoa : oa < 65536) (hob : ob < 65536)
    (h₁ : BeginInput sb ss oa ob p seed outA outB table σ₁) (hh₁ : PrfInput p outA outB table st R B₀ σ₁)
    (h₂ : BeginInput sb ss oa ob p seed outA outB table σ₂) (hh₂ : PrfInput p outA outB table st R B₀ σ₂)
    (hR : st + BitVec.ofNat 64 sd = R) (hsd' : sd + 32 ≤ 32768)
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff bt N₀) = B₀)
    (sp : σ₁.sp = σ₂.sp)
    (seedA : seedState σ₁.mem seed a L.k = seedState σ₂.mem seed a L.k)
    (seedB : seedState σ₁.mem seed b L.k = seedState σ₂.mem seed b L.k) :
    RelCT isa (fun t v => t = σ₁ ∧ v = σ₂) (beginPCode sha3 L sd bt sb ss a b N₀ m oa ob w16)
      (fun t v => BeginPPostW w16 (seedState σ₁.mem seed a L.k) (seedState σ₁.mem seed b L.k) p outA outB
          table st R B₀ N₀ m σ₁ t ∧
        BeginPPostW w16 (seedState σ₂.mem seed a L.k) (seedState σ₂.mem seed b L.k) p outA outB
          table st R B₀ N₀ m σ₂ v) := by
  let R' := fun t v : State => Prepared3 (seedState σ₁.mem seed a L.k) (seedState σ₁.mem seed b L.k) oa ob p outA outB table σ₁ t ∧
    Prepared3 (seedState σ₂.mem seed a L.k) (seedState σ₂.mem seed b L.k) oa ob p outA outB table σ₂ v
  have start : RelCT isa (fun t v => t = σ₁ ∧ v = σ₂) (prepareP sha3 L sd bt sb ss a b N₀ m) R' := by
    intro t v tr ur t' v' h et ev
    rcases h with ⟨ht, hv⟩; subst t; subst v
    exact ⟨(prepareP_relCT (sha3 := sha3) L sd bt hN hbo h4 hss hsb h₁ hh₁ h₂ hh₂ hR hsd' hB sp _ _ _ _ _ _ ⟨rfl, rfl⟩ et ev).1,
      exec_post (prepareP_ok (sha3 := sha3) L sd bt hN hbo hss hsb h₁ hh₁ hR hsd' hB) et,
      exec_post (prepareP_ok (sha3 := sha3) L sd bt hN hbo hss hsb h₂ hh₂ hR hsd' hB) ev⟩
  have grouped : RelCT isa (fun t v => t = σ₁ ∧ v = σ₂)
      (.seq (prepareP sha3 L sd bt sb ss a b N₀ m) (Impl.MlKem.AArch64.Paired.rejectBoth oa ob w16)) (fun _ _ => True) := by
    refine RelCT.seq start ?_
    intro t v tr ur t' v' h et ev
    exact parse_relCT hoa hob h.1.ready (by rw [seedA, seedB]; exact h.2.ready)
      (h.1.keep.sp.trans (sp.trans h.2.keep.sp.symm)) t v tr ur t' v' ⟨rfl, rfl⟩ et ev
  have trace : RelCT isa (fun t v => t = σ₁ ∧ v = σ₂) (beginPCode sha3 L sd bt sb ss a b N₀ m oa ob w16)
      (fun _ _ => True) :=
    RelCT.assoc grouped
  intro t v tr ur t' v' h et ev
  rcases h with ⟨ht, hv⟩; subst t; subst v
  exact ⟨(trace σ₁ σ₂ tr ur t' v' ⟨rfl, rfl⟩ et ev).1,
    exec_post (beginP_ok (sha3 := sha3) L sd bt hN hbo hss hsb hoa hob h₁ hh₁ hR hsd' hB) et,
    exec_post (beginP_ok (sha3 := sha3) L sd bt hN hbo hss hsb hoa hob h₂ hh₂ hR hsd' hB) ev⟩

/-- **A pair computing PRF outputs** leaks only public pointers and the public seed. -/
theorem pairPCode_relCT {w16 : Bool} (L : KemLay) (sd bt : Nat) {σ₁ σ₂ : State} {p seed outA outB table st R B₀ : Addr}
    {sb ss a N₀ m oa ob : Nat} (hN : N₀ + 2 < 256)
    (hbo : Impl.MlKem.AArch64.Kem16P.bufOff bt (N₀ + 2) < 65536)
    (h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff bt N₀)
    (hss : ss < 65536) (hsb : sb + 32 ≤ 32768) (hoa : oa < 65536) (hob : ob < 65536)
    (h₁ : BeginInput sb ss oa ob p seed outA outB table σ₁) (hh₁ : PrfInput p outA outB table st R B₀ σ₁)
    (h₂ : BeginInput sb ss oa ob p seed outA outB table σ₂) (hh₂ : PrfInput p outA outB table st R B₀ σ₂)
    (hR : st + BitVec.ofNat 64 sd = R) (hsd' : sd + 32 ≤ 32768)
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff bt N₀) = B₀)
    (sp : σ₁.sp = σ₂.sp)
    (seedA : seedState σ₁.mem seed a L.k = seedState σ₂.mem seed a L.k)
    (seedB : seedState σ₁.mem seed (a+1) L.k = seedState σ₂.mem seed (a+1) L.k) :
    RelCT isa (fun t v => t = σ₁ ∧ v = σ₂)
      (.seq (beginPCode sha3 L sd bt sb ss a (a+1) N₀ m oa ob w16) (finishCode sha3 w16)) (fun _ _ => True) := by
  let R' := fun t v : State =>
    BeginPPostW w16 (seedState σ₁.mem seed a L.k) (seedState σ₁.mem seed (a+1) L.k) p outA outB table st R B₀
      N₀ m σ₁ t ∧
    BeginPPostW w16 (seedState σ₂.mem seed a L.k) (seedState σ₂.mem seed (a+1) L.k) p outA outB table st R B₀
      N₀ m σ₂ v ∧
    t.syms = σ₁.syms ∧ v.syms = σ₂.syms
  have start : RelCT isa (fun t v => t = σ₁ ∧ v = σ₂) (beginPCode sha3 L sd bt sb ss a (a+1) N₀ m oa ob w16) R' := by
    intro t v tr ur t' v' h et ev
    rcases h with ⟨ht, hv⟩; subst t; subst v
    have hh := beginP_relCT (sha3 := sha3) L sd bt hN hbo h4 hss hsb hoa hob h₁ hh₁ h₂ hh₂ hR hsd' hB sp seedA seedB
      σ₁ σ₂ tr ur t' v' ⟨rfl, rfl⟩ et ev
    exact ⟨hh.1, hh.2.1, hh.2.2, Exec.syms et, Exec.syms ev⟩
  refine RelCT.seq start ?_
  intro t v tr ur t' v' h et ev
  exact finish_relCT (sha3 := sha3) h.1.progress (by rw [seedA, seedB]; exact h.2.1.progress)
    (by rw [h.2.2.1]; exact h₁.symbol) (by rw [h.2.2.2]; exact h₂.symbol)
    h.1.flag (by rw [seedA, seedB]; exact h.2.1.flag)
    (h.1.keep.sp.trans (sp.trans h.2.1.keep.sp.symm)) t v tr ur t' v' ⟨rfl, rfl⟩ et ev

theorem pairP_exec {sb ss off sd bt : Nat} {L : KemLay} {a N₀ m : Nat} {s t : State} {tr : List Leak}
    (h : Exec isa (Impl.MlKem.AArch64.Kem16P.pairP sha3 sb ss off sd bt L a N₀ m) s tr t) :
    Exec isa (.seq (beginPCode sha3 L sd bt sb ss a (a+1) N₀ m (off+1024*a) (off+1024*(a+1)) true)
      (finishCode sha3 true)) s tr t := by
  simp only [Impl.MlKem.AArch64.Kem16P.pairP, seqs] at h
  obtain ⟨_,_,_,rfl,ei,h⟩ := seq_parts h
  obtain ⟨_,_,_,rfl,es,h⟩ := seq_parts h
  obtain ⟨_,_,_,rfl,ea,h⟩ := seq_parts h
  obtain ⟨_,_,_,rfl,ex,er⟩ := seq_parts h
  have ee := Exec.seq (Exec.seq ei (Exec.seq es ea)) (Exec.seq ex er)
  simpa only [beginPCode,finishCode,seqs,List.append_assoc] using ee

end VG.Proof.MlKem.AArch64.Kem16P
