-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.Impl.Ecdsa.X86_64.VerifyHash
public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointIfmaVerified
import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.P384.X86_64.Law
public import VerifiedGarbage.Proof.P384.GTable9

namespace rind.vg.x86_64
open VG
open VG.Proof.P384.X86_64 (hasLaw)

/-- The checked registration for `vg_ecdsa_p384_verify_avx2`. -/
@[expose] public def vg_ecdsa_p384_verify_avx2.artifact :=
  Spec.Ecdsa.P384.verifyHashApi.artifact X86_64.target
    { suffix := "_avx2"
      code := Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Avx2 120
      verified := Proof.Ecdsa.Verify.X86_64.P384.verifyHashAvx2_scrubbed hasLaw.law (Proof.P384.gtabOk9 hasLaw.law) hasLaw.inv hasLaw.prime
      spSafe := Proof.Ecdsa.Verify.X86_64.P384.verifyHashAvx2_spSafe }

end rind.vg.x86_64
