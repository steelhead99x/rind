module

public import VerifiedGarbage.Spec.Ecdsa.Verify.P256
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Spec.Ecdsa.P256
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Impl.Ecdsa.Verify.P256.X86_64.Joint
public import VerifiedGarbage.Proof.Weierstrass.CombW
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointAbi
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointErased
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointLit
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointChecks
import VerifiedGarbage.Proof.Ecdsa.X86_64.VerifiedAdx
import VerifiedGarbage.Proof.P256.X86_64.JointLayout
import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
meta import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
meta import VerifiedGarbage.Spec.Ecdsa.P256
meta import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
meta import VerifiedGarbage.Impl.Ecdsa.Verify.P256.X86_64.Joint
meta import VerifiedGarbage.Proof.Weierstrass.CombW
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointAbi
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointErased
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointLit
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointChecks
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.VerifiedAdx
meta import VerifiedGarbage.Proof.P256.X86_64.JointLayout
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified

/-! The joint implementation satisfies the unchanged shared verification contract. -/

-- Formerly `VerifiedGarbage/Proof/Ecdsa/Verify/X86_64/JointCT.lean`, which only this module imported.
section

/-! Whole-function timing follows the public-input contract for baseline and ADX. -/

section

namespace VG.Proof.Ecdsa.Verify.X86_64
open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.P256.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.P256.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64

section
variable (hL : Law Spec.P256.curve)
    (hT : CombOkW Spec.P256.curve 9 1 Impl.P256.p256G9 Impl.P256.p256G9Start)
    (hI : InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve)
include hL hT hI hO

theorem jointVerify_p256_public_ct :
    ConstantTime isa (VPre p256v) (JointPublic p256v p256GTab)
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerify p256v publicJoint (jointDouble publicJoint.K)).inline := by
  have hc := p256v_ok hI
  refine jointVerify_ct_of_points hc joint_before_ct ?_ joint_after_ct
  intro s₀ t₀ ps pt pub
  exact jointPoints_relCT hc.toBaseCfgOk hL (hc.jdbl hL) (.ofGTab rfl hT (by decide) (by decide) rfl rfl rfl) rfl (by decide +kernel)
    joint_add_layout joint_init_layout joint_prep_layout (joint_doubler hc hL) joint_mul_checks
    (fun _ => ⟨hO,by decide,hc.am3⟩) ps pt pub

theorem jointVerify_p256_adx_public_ct :
    ConstantTime isa (VPre p256vx) (JointPublic p256vx p256GTab)
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p256vx
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointPoints p256vx publicJointAdx (jointDouble publicJointAdx.K))).inline := by
  have hc := p256vx_ok hI
  refine jointVerify_ct_of_points hc joint_adx_before_ct ?_ joint_adx_after_ct
  intro s₀ t₀ ps pt pub
  exact jointPoints_relCT hc.toBaseCfgOk hL (hc.jdbl hL) (.ofGTab rfl hT (by decide) (by decide) rfl rfl rfl) rfl (by decide +kernel)
    joint_adx_add_layout joint_adx_init_layout joint_adx_prep_layout (joint_adx_doubler hc hL)
    joint_adx_mul_checks (fun _ => ⟨hO,by decide,hc.am3⟩) ps pt pub

theorem jointVerify_ct :
    ConstantTime isa
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst (X86_64.abi.withConsts p256v.combConsts)).pre
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst (X86_64.abi.withConsts p256v.combConsts)).pub
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerify p256v publicJoint (jointDouble publicJoint.K)).inline := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  exact jointVerify_p256_public_ct hL hT hI hO _ _ _ _ _ _ (preG_of (impliesG.pre _ pre₁))
    (preG_of (impliesG.pre _ pre₂)) (jointPublic_of_spec pub) e₁ e₂

theorem jointVerify_adx_ct :
    ConstantTime isa
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst (X86_64.abi.withConsts p256v.combConsts)).pre
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst (X86_64.abi.withConsts p256v.combConsts)).pub
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p256vx
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointPoints p256vx publicJointAdx (jointDouble publicJointAdx.K))).inline := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  exact jointVerify_p256_adx_public_ct hL hT hI hO _ _ _ _ _ _
    (show VPre p256vx s₁ from { preG_of (impliesG.pre _ pre₁) with })
    (show VPre p256vx s₂ from { preG_of (impliesG.pre _ pre₂) with })
    (show JointPublic p256vx p256GTab s₁ s₂ from { jointPublic_of_spec pub with }) e₁ e₂

end
end VG.Proof.Ecdsa.Verify.X86_64
end

end

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64
open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdsa.Verify.X86_64
open VG.Impl.P256.X86_64 (p256v)

section
variable (hL : Weierstrass.Law Spec.P256.curve)
    (hT : Weierstrass.CombOkW Spec.P256.curve 9 1 Impl.P256.p256G9 Impl.P256.p256G9Start)
    (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve)
include hL hT hI hO

theorem jointVerify_verified : Verified X86_64.target jointVerifyP256
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst (X86_64.abi.withConsts p256v.combConsts) 16) :=
  Verified.of_inlineAll (k₀ := verifyGK₀) jointVerifyP256_inlineOk (by decide)
    (fun s hs => jointVerify_x86 hL hT hI hO s (impliesG.pre _ hs))
    (by rw [jointVerifyP256_inlineAll]; exact jointVerify_ct hL hT hI hO) impliesG16
    (fun _ h => Sig.clearN_of_pre_consts (d := 1) h) (fun _ _ _ _ _ hp => hp)
    fun s₁ s₂ h₁ h₂ hp => (impliesG.pub s₁ s₂ (Sig.pre_stack0_16 h₁) (Sig.pre_stack0_16 h₂) hp).1

theorem jointVerify_verified_adx : Verified X86_64.target jointVerifyP256Adx
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P256.inst (X86_64.abi.withConsts p256v.combConsts) 24) :=
  Verified.of_inlineAll (k₀ := verifyGK₀) jointVerifyP256Adx_inlineOk (by decide)
    (fun s hs => jointVerify_x86_adx hL hT hI hO s (impliesG.pre _ hs))
    (by rw [jointVerifyP256Adx_inlineAll]; exact jointVerify_adx_ct hL hT hI hO) impliesG24
    (fun _ h => Sig.clearN_of_pre_consts (d := 2) h) (fun _ _ _ _ _ hp => hp)
    fun s₁ s₂ h₁ h₂ hp => (impliesG.pub s₁ s₂ (Sig.pre_stack0_le h₁) (Sig.pre_stack0_le h₂) hp).1

/-- `vg_ecdsa_p256_verify`, taking the hash function's output: `jointVerify_verified`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P256.inst.curve.len false jointVerifyP256)
    (Spec.Ecdsa.P256.inst.verifyHashContract (X86_64.abi.withConsts p256v.combConsts) 104) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p256_len (by decide) (jointVerify_verified hL hT hI hO)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by taint_decide)
    (Hash.hashSat_cons (by decide) satG_spec16 (by decide) fun r hr => by
      simp only [satStateG, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

/-- `vg_ecdsa_p256_verify_adx`, taking the hash function's output: `jointVerify_verified_adx`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified_adx : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P256.inst.curve.len false jointVerifyP256Adx)
    (Spec.Ecdsa.P256.inst.verifyHashContract (X86_64.abi.withConsts p256v.combConsts) 112) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p256_len (by decide) (jointVerify_verified_adx hL hT hI hO)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by taint_decide)
    (Hash.hashSat_cons (by decide) satG_spec24 (by decide) fun r hr => by
      simp only [satStateG, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

omit hL hT hI hO in
theorem verifyHash_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P256.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP256).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdsa_p256_verify` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHash_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.P256.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP256 104)
      (Spec.Ecdsa.P256.verifyHashApi.contract (X86_64.abi.withConsts Impl.P256.X86_64.p256v.combConsts) 104) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P256.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P256.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP256
      stack := 104
      verified := verifyHash_verified hL hT hI hO
      spSafe := verifyHash_codeSp } .sse (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 104 Spec.Ecdsa.P256.inst Impl.P256.X86_64.p256v.combConsts)

omit hL hT hI hO in
theorem verifyHash_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.P256.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP256 104).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe verifyHash_codeSp

omit hL hT hI hO in
theorem verifyHashAdx_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P256.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP256Adx).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdsa_p256_verify_adx` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHashAdx_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.P256.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP256Adx 112)
      (Spec.Ecdsa.P256.verifyHashApi.contract (X86_64.abi.withConsts Impl.P256.X86_64.p256v.combConsts) 112) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P256.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P256.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP256Adx
      stack := 112
      verified := verifyHash_verified_adx hL hT hI hO
      spSafe := verifyHashAdx_codeSp } .sse (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 112 Spec.Ecdsa.P256.inst Impl.P256.X86_64.p256v.combConsts)

omit hL hT hI hO in
theorem verifyHashAdx_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.P256.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP256Adx 112).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe verifyHashAdx_codeSp

end
end VG.Proof.Ecdsa.Verify.X86_64
