module

public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Begin
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Finish
import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.StepTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Constants
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import Std.Tactic.BVDecide.Normalize.Prop
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Begin
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Finish
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.StepTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Constants
meta import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import Std.Tactic.BVDecide.Normalize.Prop
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Offset

/-!
# A hashing pair leaks only public pointers and the public seed

As `Paired.pairCode_relCT`: the start (`prepare3_relCT`: the
initialization by the taint analysis, the main squeezes by
`squeezeM_relCT`, the rejection constants by the taint analysis), the first
parse (`Paired.initial_relCT`) and the rest (`Paired.finish_relCT`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Hybrid
variable {sha3 : Bool}

open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Impl.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.MlKem.AArch64.Paired (Context stepWrites accepted seedState shakeStream BeginInput
  ParseReady finishCode finish_relCT parse_relCT exec_post seq_parts)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Spec.Sha3 (stateAt bytesAt)
open VG.Proof.Sha3 (iterF)

def prepareMCode (sha3 : Bool) (L : KemLay) (S : Impl.MlKem.AArch64.Hybrid.HSrc) (sb ss a b j m : Nat) : Prog isa :=
  .seq (Impl.MlKem.AArch64.Paired.initCall sb ss a b L.k) (Impl.MlKem.AArch64.Hybrid.squeezeM sha3 S j m)

structure Prepared3 (A B : Spec.Sha3.State) (oa ob : Nat) (p outA outB table : Addr) (s t : State) : Prop where
  keep : Keep startRegs3 s t
  ready : ParseReady A B oa ob p outA outB table t

theorem prepareM_ok (L : KemLay) (S : Impl.MlKem.AArch64.Hybrid.HSrc) (hS : SrcOk S) {s : State} {p seed outA outB table e st : Addr} {E : List Byte}
    {sb ss a b j m oa ob : Nat} (hss : ss < 65536) (hsb : sb + 32 ≤ 32768)
    (h : BeginInput sb ss oa ob p seed outA outB table s) (hh : HashInput S p outA outB table e st s)
    (hb : ∀ k < m, k < 3 → 136 * (j + k) < S.len)
    (hash : stateAt s.mem st = hstate E j (dB S)) (hE : bytesAt s.mem e S.len = E) :
    WP isa (prepareMCode sha3 L S sb ss a b j m) s
      (Prepared3 (seedState s.mem seed a L.k) (seedState s.mem seed b L.k) oa ob p outA outB table s) := by
  refine WP.mono_syms (startM_ok (sha3 := sha3) (a := a) (b := b) L S hS hss hsb h.ptr h.seedPtr h.readable h.separate
    hh.lay hh.h25 hh.h28 hb hash hE) fun u ⟨ku, fu, _, u19, _, buA, buB, _, _⟩ sy => ?_
  exact ⟨ku, Context.frame3 h.context ku.rd ku.wr fu hh.tS hh.tF, u19, by rw [ku.get .x28 (by decide)]; exact h.outLeft,
    by rw [ku.get .x28 (by decide)]; exact h.outRight, by rw [sy]; exact h.symbol, fun i hi => buA.byte hi,
    fun i hi => buB.byte hi⟩

/-- The start of a hashing pair. -/
theorem prepareM_relCT (L : KemLay) (S : Impl.MlKem.AArch64.Hybrid.HSrc) (hS : SrcOk S) {σ₁ σ₂ : State} {p seed outA outB table e st : Addr}
    {E₁ E₂ : List Byte} {sb ss a b j m oa ob : Nat}
    (hss : ss < 65536) (hsb : sb + 32 ≤ 32768)
    (h₁ : BeginInput sb ss oa ob p seed outA outB table σ₁) (hh₁ : HashInput S p outA outB table e st σ₁)
    (h₂ : BeginInput sb ss oa ob p seed outA outB table σ₂) (hh₂ : HashInput S p outA outB table e st σ₂)
    (hb : ∀ k < m, k < 3 → 136 * (j + k) < S.len)
    (hash₁ : stateAt σ₁.mem st = hstate E₁ j (dB S)) (hE₁ : bytesAt σ₁.mem e S.len = E₁)
    (hash₂ : stateAt σ₂.mem st = hstate E₂ j (dB S)) (hE₂ : bytesAt σ₂.mem e S.len = E₂)
    (sp : σ₁.sp = σ₂.sp)
    (habs : ∀ blk, 136 * blk < S.len → ∃ h, (taint.check (Taint.ofRegs [S.r, .x28])
      (.block (Impl.MlKem.AArch64.Hybrid.absorbBlock S blk)) h).isSome = true) :
    RelCT isa (Eq2 σ₁ σ₂) (prepareMCode sha3 L S sb ss a b j m) TT := by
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
    fun u₁ u₂ ⟨ku₁, fi₁, _, h19₁, h20₁, h21₁, _, pair₁⟩ ⟨ku₂, fi₂, _, h19₂, h20₂, h21₂, _, pair₂⟩ => ?_
  · have hs₁ : stateAt u₁.mem st = hstate E₁ j (dB S) := by
      rw [VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame fi₁ (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact hh₁.lay.dSP), hash₁]
    have hs₂ : stateAt u₂.mem st = hstate E₂ j (dB S) := by
      rw [VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame fi₂ (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact hh₂.lay.dSP), hash₂]
    have he₁ : bytesAt u₁.mem e S.len = E₁ := by
      rw [VG.Proof.MlKem.bytesAt_frame fi₁ (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact hh₁.lay.dEP) (by have := hS.lim; omega_using [this]), hE₁]
    have he₂ : bytesAt u₂.mem e S.len = E₂ := by
      rw [VG.Proof.MlKem.bytesAt_frame fi₂ (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact hh₂.lay.dEP) (by have := hS.lim; omega_using [this]), hE₂]
    exact squeezeM_relCT (sha3 := sha3) S hS hb (hh₁.lay.frame ku₁.rd ku₁.wr ku₁.sp) (hh₂.lay.frame ku₂.rd ku₂.wr ku₂.sp)
      (by rw [hS.keep ku₁ (by decide) (by decide)]; exact hh₁.h25) (by rw [ku₁.get .x28]; exact hh₁.h28)
      (by rw [hS.keep ku₂ (by decide) (by decide)]; exact hh₂.h25) (by rw [ku₂.get .x28]; exact hh₂.h28)
      (by rw [ku₁.sp, ku₂.sp, sp])
      (sinvM_zero S h19₁ h20₁ h21₁ pair₁ hs₁ he₁) (sinvM_zero S h19₂ h20₂ h21₂ pair₂ hs₂ he₂) habs

theorem beginM_relCT {w16 : Bool} (L : KemLay) (S : Impl.MlKem.AArch64.Hybrid.HSrc) (hS : SrcOk S) {σ₁ σ₂ : State} {p seed outA outB table e st : Addr}
    {E₁ E₂ : List Byte} {sb ss a b j m oa ob : Nat}
    (hss : ss < 65536) (hsb : sb + 32 ≤ 32768) (hoa : oa < 65536) (hob : ob < 65536)
    (h₁ : BeginInput sb ss oa ob p seed outA outB table σ₁) (hh₁ : HashInput S p outA outB table e st σ₁)
    (h₂ : BeginInput sb ss oa ob p seed outA outB table σ₂) (hh₂ : HashInput S p outA outB table e st σ₂)
    (hb : ∀ k < m, k < 3 → 136 * (j + k) < S.len)
    (hash₁ : stateAt σ₁.mem st = hstate E₁ j (dB S)) (hE₁ : bytesAt σ₁.mem e S.len = E₁)
    (hash₂ : stateAt σ₂.mem st = hstate E₂ j (dB S)) (hE₂ : bytesAt σ₂.mem e S.len = E₂)
    (sp : σ₁.sp = σ₂.sp)
    (seedA : seedState σ₁.mem seed a L.k = seedState σ₂.mem seed a L.k)
    (seedB : seedState σ₁.mem seed b L.k = seedState σ₂.mem seed b L.k)
    (habs : ∀ blk, 136 * blk < S.len → ∃ h, (taint.check (Taint.ofRegs [S.r, .x28])
      (.block (Impl.MlKem.AArch64.Hybrid.absorbBlock S blk)) h).isSome = true) :
    RelCT isa (fun t v => t = σ₁ ∧ v = σ₂) (beginMCode sha3 L S sb ss a b j m oa ob w16)
      (fun t v => BeginMPostW w16 S (seedState σ₁.mem seed a L.k) (seedState σ₁.mem seed b L.k) p outA outB table e st E₁ j m σ₁ t ∧
        BeginMPostW w16 S (seedState σ₂.mem seed a L.k) (seedState σ₂.mem seed b L.k) p outA outB table e st E₂ j m σ₂ v) := by
  let R := fun t v : State => Prepared3 (seedState σ₁.mem seed a L.k) (seedState σ₁.mem seed b L.k) oa ob p outA outB table σ₁ t ∧
    Prepared3 (seedState σ₂.mem seed a L.k) (seedState σ₂.mem seed b L.k) oa ob p outA outB table σ₂ v
  have start : RelCT isa (fun t v => t = σ₁ ∧ v = σ₂) (prepareMCode sha3 L S sb ss a b j m) R := by
    intro t v tr ur t' v' h et ev
    rcases h with ⟨ht, hv⟩; subst t; subst v
    exact ⟨(prepareM_relCT (sha3 := sha3) L S hS hss hsb h₁ hh₁ h₂ hh₂ hb hash₁ hE₁ hash₂ hE₂ sp habs
        _ _ _ _ _ _ ⟨rfl, rfl⟩ et ev).1,
      exec_post (prepareM_ok (sha3 := sha3) L S hS hss hsb h₁ hh₁ hb hash₁ hE₁) et,
      exec_post (prepareM_ok (sha3 := sha3) L S hS hss hsb h₂ hh₂ hb hash₂ hE₂) ev⟩
  have grouped : RelCT isa (fun t v => t = σ₁ ∧ v = σ₂)
      (.seq (prepareMCode sha3 L S sb ss a b j m) (Paired.rejectBoth oa ob w16)) (fun _ _ => True) := by
    refine RelCT.seq start ?_
    intro t v tr ur t' v' h et ev
    exact parse_relCT hoa hob h.1.ready (by rw [seedA, seedB]; exact h.2.ready)
      (h.1.keep.sp.trans (sp.trans h.2.keep.sp.symm)) t v tr ur t' v' ⟨rfl, rfl⟩ et ev
  have trace : RelCT isa (fun t v => t = σ₁ ∧ v = σ₂) (beginMCode sha3 L S sb ss a b j m oa ob w16) (fun _ _ => True) :=
    RelCT.assoc grouped
  intro t v tr ur t' v' h et ev
  rcases h with ⟨ht, hv⟩; subst t; subst v
  exact ⟨(trace σ₁ σ₂ tr ur t' v' ⟨rfl, rfl⟩ et ev).1,
    exec_post (beginM_ok (sha3 := sha3) L S hS hss hsb hoa hob h₁ hh₁ hb hash₁ hE₁) et,
    exec_post (beginM_ok (sha3 := sha3) L S hS hss hsb hoa hob h₂ hh₂ hb hash₂ hE₂) ev⟩

theorem pairMCode_relCT {w16 : Bool} (L : KemLay) (S : Impl.MlKem.AArch64.Hybrid.HSrc) (hS : SrcOk S) {σ₁ σ₂ : State} {p seed outA outB table e st : Addr}
    {E₁ E₂ : List Byte} {sb ss a j m oa ob : Nat}
    (hss : ss < 65536) (hsb : sb + 32 ≤ 32768) (hoa : oa < 65536) (hob : ob < 65536)
    (h₁ : BeginInput sb ss oa ob p seed outA outB table σ₁)
    (hh₁ : HashInput S p outA outB table e st σ₁)
    (h₂ : BeginInput sb ss oa ob p seed outA outB table σ₂)
    (hh₂ : HashInput S p outA outB table e st σ₂)
    (hb : ∀ k < m, k < 3 → 136 * (j + k) < S.len)
    (hash₁ : stateAt σ₁.mem st = hstate E₁ j (dB S)) (hE₁ : bytesAt σ₁.mem e S.len = E₁)
    (hash₂ : stateAt σ₂.mem st = hstate E₂ j (dB S)) (hE₂ : bytesAt σ₂.mem e S.len = E₂)
    (sp : σ₁.sp = σ₂.sp)
    (seedA : seedState σ₁.mem seed a L.k = seedState σ₂.mem seed a L.k)
    (seedB : seedState σ₁.mem seed (a+1) L.k = seedState σ₂.mem seed (a+1) L.k)
    (habs : ∀ blk, 136 * blk < S.len → ∃ h, (taint.check (Taint.ofRegs [S.r, .x28])
      (.block (Impl.MlKem.AArch64.Hybrid.absorbBlock S blk)) h).isSome = true) :
    RelCT isa (fun t v => t = σ₁ ∧ v = σ₂)
      (.seq (beginMCode sha3 L S sb ss a (a+1) j m oa ob w16) (finishCode sha3 w16))
      (fun _ _ => True) := by
  let R := fun t v : State =>
    BeginMPostW w16 S (seedState σ₁.mem seed a L.k) (seedState σ₁.mem seed (a+1) L.k) p outA outB table e st E₁ j m σ₁ t ∧
    BeginMPostW w16 S (seedState σ₂.mem seed a L.k) (seedState σ₂.mem seed (a+1) L.k) p outA outB table e st E₂ j m σ₂ v ∧
    t.syms = σ₁.syms ∧ v.syms = σ₂.syms
  have start : RelCT isa (fun t v => t = σ₁ ∧ v = σ₂)
      (beginMCode sha3 L S sb ss a (a+1) j m oa ob w16) R := by
    intro t v tr ur t' v' h et ev
    rcases h with ⟨ht, hv⟩; subst t; subst v
    have hh := beginM_relCT (sha3 := sha3) L S hS hss hsb hoa hob h₁ hh₁ h₂ hh₂ hb hash₁ hE₁ hash₂ hE₂
      sp seedA seedB habs σ₁ σ₂ tr ur t' v' ⟨rfl, rfl⟩ et ev
    exact ⟨hh.1, hh.2.1, hh.2.2, Exec.syms et, Exec.syms ev⟩
  refine RelCT.seq start ?_
  intro t v tr ur t' v' h et ev
  exact finish_relCT (sha3 := sha3) h.1.progress (by rw [seedA, seedB]; exact h.2.1.progress)
    (by rw [h.2.2.1]; exact h₁.symbol) (by rw [h.2.2.2]; exact h₂.symbol)
    h.1.flag (by rw [seedA, seedB]; exact h.2.1.flag)
    (h.1.keep.sp.trans (sp.trans h.2.1.keep.sp.symm)) t v tr ur t' v' ⟨rfl, rfl⟩ et ev

theorem pairM_exec {w16 : Bool} {sb ss off : Nat} {L : KemLay} {S : Impl.MlKem.AArch64.Hybrid.HSrc} {a j m : Nat}
    {s t : State} {tr : List Leak}
    (h : Exec isa (Impl.MlKem.AArch64.Hybrid.pairM sha3 sb ss off L S a j m w16) s tr t) :
    Exec isa (.seq (beginMCode sha3 L S sb ss a (a+1) j m (off+1024*a) (off+1024*(a+1)) w16) (finishCode sha3 w16))
      s tr t := by
  simp only [Impl.MlKem.AArch64.Hybrid.pairM, seqs] at h
  obtain ⟨_,_,_,rfl,ei,h⟩ := seq_parts h
  obtain ⟨_,_,_,rfl,es,h⟩ := seq_parts h
  obtain ⟨_,_,_,rfl,ea,h⟩ := seq_parts h
  obtain ⟨_,_,_,rfl,ex,er⟩ := seq_parts h
  have ee := Exec.seq (Exec.seq ei (Exec.seq es ea)) (Exec.seq ex er)
  simpa only [beginMCode,finishCode,seqs,List.append_assoc] using ee

end VG.Proof.MlKem.AArch64.Hybrid
