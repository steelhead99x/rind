module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64.Avx2
public import VerifiedGarbage.Proof.Fe48.X86_64.P384CombAvx2
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedIfma
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.P384.Comb7
import VerifiedGarbage.Proof.P384.Comb7Shape
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.P384.Order
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Impl.Ecdsa.P384.X86_64.Avx2
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.P384.Prime
meta import VerifiedGarbage.Proof.P384.Point
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# ECDSA over P-384 on x86-64 with AVX2: `Verified`

The signature's proof (`sign_okP`) takes any program that computes `[k]G`
(`GMul`): here the comb in AVX2 vectors, between saving and restoring the
callee-saved registers, which it keeps past `1 / R`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P384

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64.P384 (Cv)
open VG.Proof.Weierstrass.OddComb (Hyp)
open VG.Proof.Fe48.X86_64.P384.Comb (MP tm Tab)
open VG.Proof.Fe48.X86_64.P384.Avx2.Comb (fW comb_ok)
open VG.Spec.P384 (p)

attribute [local irreducible] VG.Spec.P384.p

/-- What `vg_p384_mul_base_avx2` writes: the comb's, and where it keeps the callee-saved registers. -/
abbrev mbWA : List (Nat × Nat) := (6080, 48) :: fW

theorem fixed_mbWA : FixedOk p384x mbWA := by unfold FixedOk; decide

theorem saved_atA : ∀ q ∈ mulBaseSavedP384Avx2, 6080 ≤ q.2 ∧ q.2 + 8 ≤ 6128 := by decide

theorem slotsA : Spill.Slots mulBaseSavedP384Avx2 := by decide

theorem mulBaseAvx2_gMul (hI : InvSounds) (hL : Law Spec.P384.curve)
    (hT : CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start) :
    GMul p384x true mulBaseP384Avx2.inline mbWA := by
  have hc := (p384x_ok hI).toBaseCfgOk
  refine ⟨fixed_mbWA, by decide, fun {hs s₀} hp {s} hS => ?_⟩
  obtain ⟨hTM, hout⟩ := tbl_of (d := p384d) (by rw [p384x_comb]; rfl) hp hS.rd hS.unch
  rw [← hS.syms] at hTM hout
  generalize hb : s₀.gpr .r8 = base at *
  have hs := hS.scr
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  show WP isa (.seq (.block (Spill.saveCode .rdi mulBaseSavedP384Avx2)) (.seq (Impl.Fe48.X86_64.P384.Avx2.Comb.comb p384x.MP').inline
    (.block (Spill.restoreCode .rdi mulBaseSavedP384Avx2)))) s _
  refine WP.seq (WP.mono_syms (Spill.save_ok .rdi mulBaseSavedP384Avx2 s fun q hq => ?_) fun s₁ ⟨g₁, rd₁, wr₁, m₁⟩ sy₁ => ?_)
  · rw [hs.rdi]
    have := saved_atA q hq
    exact ⟨_, hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  rw [hs.rdi] at m₁
  have U₁ : Unch base [(6080, 48)] s.mem s₁.mem := m₁ ▸ saveMem_unch_of _ _ _ _ _ fun q hq => by
    have := saved_atA q hq
    exact ⟨_, List.mem_singleton_self _, this.1, by dsimp only; omega_using [this], by dsimp only; omega_using []⟩
  have sv₁ : Spill.Saved s₁.mem base s.gpr mulBaseSavedP384Avx2 := m₁ ▸ Spill.saveMem_saved _ _ _ _ slotsA
  have hs₁ : Scr s₁ base size := ⟨by rw [g₁]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hn⟩
  have F₁ := hS.fixed.unch hc.n10 hn (by unfold FixedOk; decide) U₁
  have hTM₁ := hTM.of_unch (s' := s₁) (by rw [rd₁, wr₁]) U₁ (by decide) hout
  have hlen : (p384.combWords p384d).length = 42240 := p384W_length
  rw [words6 rfl rfl p384d] at hlen
  rw [words6 n6 cp p384d] at hTM₁ hout
  have hk : wordsVal s₁.mem base 1552 6 = kv p384x s₀ := (U₁.wordsVal (by decide) (by decide)).trans hS.k
  refine WP.seq (WP.mono_syms (comb_ok ⟨rfl, rfl, rfl⟩ hs₁ (modP_of hc F₁.mp) F₁.zero
    (tab_of (by rw [sy₁]) (by decide +kernel) (p_lt6 (n := p384x.n) (m := p384x.C.p) rfl rfl hc.p_lt) hTM₁ hlen hout)
    (fun k' h h' => hyp_of hL hT (p384x_ok hI).am3 h h') hk) fun s₂ ⟨K₂, U₂, M₂, L₂, R₂⟩ sy₂ => ?_)
  have sv₂ : Spill.Saved s₂.mem base s.gpr mulBaseSavedP384Avx2 := fun q hq => by
    have := saved_atA q hq
    refine (U₂.word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans (sv₁ q hq)
    have ap : 6128 ≤ w.1 ∨ w.1 + w.2 ≤ 6080 := (by decide : ∀ w ∈ fW, 6128 ≤ w.1 ∨ w.1 + w.2 ≤ 6080) w hw
    omega_using [ap, this]
  have rdi₂ : s₂.gpr .rdi = base := by rw [K₂.gpr _ (by decide), g₁, hs.rdi]
  refine WP.mono_syms (Spill.restore_ok .rdi mulBaseSavedP384Avx2 s.gpr s₂ (by decide) (fun q hq => ?_) (by rw [rdi₂]; exact sv₂))
    fun s' ⟨gs, go, ms, rds, wrs⟩ sy' => ?_
  · rw [rdi₂, K₂.wr, wr₁]
    have := saved_atA q hq
    exact ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  refine ⟨⟨fun r hr => ?_, by rw [rds, K₂.rd, rd₁], by rw [wrs, K₂.wr, wr₁]⟩, by rw [ms]; exact U₁.trans U₂, by rw [ms]; exact M₂, by rw [ms]; exact L₂, fun h h' => ?_⟩
  · by_cases h : r ∈ mulBaseSavedP384Avx2.map Prod.fst
    · exact gs r h
    · rw [go r h, K₂.gpr r hr, g₁]
  · have := R₂ h h'
    rw [← ms, ← tm6 (s := s') n6, ← tm6 (s := s') n6, ← tm6 (s := s') n6] at this
    exact this
theorem sign_inlineAll_avx2 : signP384Avx2.inlineAll = signP p384x mulBaseP384Avx2.inline := by kernel_rfl

end VG.Proof.Ecdsa.X86_64.P384

