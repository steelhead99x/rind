-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P256
public import VerifiedGarbage.Impl.Ecdsa.X86_64.VerifyHash
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointVerified
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointIfmaVerified
import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.P256.X86_64.Law
public import VerifiedGarbage.Proof.P256.GTable9

namespace rind.vg.x86_64
open VG
open VG.Proof.P256.X86_64 (hasLaw)

/-- The checked registration for `vg_ecdsa_p256_verify_ifma`. -/
@[expose] public def vg_ecdsa_p256_verify_ifma.artifact :=
  Spec.Ecdsa.P256.verifyHashApi.artifact X86_64.target
    { suffix := "_ifma"
      code := Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P256.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP256Ifma 112
      verified := Proof.Ecdsa.Verify.X86_64.verifyHashIfma_scrubbed hasLaw.law (Proof.P256.gtabOk9 hasLaw.law) hasLaw.inv hasLaw.prime
      spSafe := Proof.Ecdsa.Verify.X86_64.verifyHashIfma_spSafe }

/-- The checked registration for `vg_ecdsa_p256_verify_adx`. -/
@[expose] public def vg_ecdsa_p256_verify_adx.artifact :=
  Spec.Ecdsa.P256.verifyHashApi.artifact X86_64.target
    { suffix := "_adx"
      code := Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.P256.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP256Adx 112
      verified := Proof.Ecdsa.Verify.X86_64.verifyHashAdx_scrubbed hasLaw.law (Proof.P256.gtabOk9 hasLaw.law) hasLaw.inv hasLaw.prime
      spSafe := Proof.Ecdsa.Verify.X86_64.verifyHashAdx_spSafe }

end rind.vg.x86_64
