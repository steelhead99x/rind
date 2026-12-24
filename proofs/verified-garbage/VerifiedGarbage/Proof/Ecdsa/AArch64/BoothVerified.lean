module
public import VerifiedGarbage.Impl.EcKey.P256.AArch64
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Ecdsa.AArch64.BoothLit
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.EcKey.P256
public import VerifiedGarbage.Spec.Ecdsa.P256

import VerifiedGarbage.Proof.Ecdsa.AArch64.BoothContract
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombCall
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombJP
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.CombProduction
import VerifiedGarbage.Proof.P256.Order
import VerifiedGarbage.Proof.Ecdsa.AArch64.Verified
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64

/-- The pipelined comb's code: its addition scalar code storing within the
working space, apart from the tables its selection reads. -/
theorem booth_checks : JPChecks Impl.P256.CombArithmetic.K 8192 Impl.P256.Booth.mixed := by
  refine ⟨by decide, by decide, by decide, ?_, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  · rw [Impl.P256.Booth.mixed_lit]; decide +kernel
  · rw [Impl.P256.Booth.mixed_lit]; decide +kernel

/-- The measured secret comb satisfies the existing scalar-multiplication interface. -/
theorem booth_body_correct (hL : Law Spec.P256.curve) (hI : InvSounds)
    (hT : CombOkW Spec.P256.curve 7 37 Impl.P256.p256Comb7 Impl.P256.p256Comb7Start) :
    CombCorrect p256 Impl.P256.Booth.combBody := by
  intro base k T s hs hm hf _
  have hc := p256_ok hI
  exact WP.mono (tcombJP_ok (tcombLay hc.toBaseCfgOk) (combA hc.toBaseCfgOk)
    ((Forward.CombArithmetic.compiler_correct (by decide)).on _ _)
    (fun _ h => absurd h List.not_mem_nil) (by decide) hL hc.am3 hc.onG
    (tcombVals hc.toBaseCfgOk hL hT) hc.p_lt (by decide) (Proof.P256.booth hL) hf.k_lt
    Impl.P256.Booth.program_mixed booth_checks hs hm hf)
    fun _ ⟨K, U, M, L, R⟩ =>
      ⟨K, U.mono fun w hw => List.mem_append_left _ (List.mem_append_left _ hw), M, L, fun _ _ => R⟩

/-- So does a call of `vg_p256_comb` (`combCorrect_call`). -/
theorem booth_comb_correct (hL : Law Spec.P256.curve) (hI : InvSounds)
    (hT : CombOkW Spec.P256.curve 7 37 Impl.P256.p256Comb7 Impl.P256.p256Comb7Start) :
    CombCorrect p256 Impl.P256.Booth.comb :=
  combCorrect_call (booth_body_correct hL hI hT) (by lit_decide)

end VG.Proof.Ecdsa.AArch64

namespace VG.Proof.EcKey.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64

theorem booth_pk_verified (hL : Law Spec.P256.curve) (hI : InvSounds)
    (hT : CombOkW Spec.P256.curve 7 37 Impl.P256.p256Comb7 Impl.P256.p256Comb7Start) :
    Verified AArch64.target Impl.P256.Booth.publicKey
      (Spec.EcKey.P256.inst.publicKeyContract (AArch64.abi.withConsts p256.combConsts)) :=
  booth_pk_verified_of_comb hL hI (Ecdsa.AArch64.booth_comb_correct hL hI hT)

/-- `vg_ec_p256_public_key` as it is emitted, its cleanup included
(`Impl.EcKey.AArch64.Fn.publicKeyP256`), meets its contract in constant time and
returns without secret residue. -/
theorem booth_pk_scrubbed (hL : Law Spec.P256.curve) (hI : InvSounds)
    (hT : CombOkW Spec.P256.curve 7 37 Impl.P256.p256Comb7 Impl.P256.p256Comb7Start) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.publicKeyP256
      (Spec.EcKey.P256.inst.publicKeyContract (AArch64.abi.withConsts p256.combConsts)) 32 :=
  AArch64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P256.publicKeyApi)
    { code := Impl.P256.Booth.publicKey, verified := booth_pk_verified hL hI hT } _
    (Proof.EcKey.AArch64.Scrub.publicKeyOk_consts _ _ _) (by dsimp only; lit_decide)

end VG.Proof.EcKey.AArch64
