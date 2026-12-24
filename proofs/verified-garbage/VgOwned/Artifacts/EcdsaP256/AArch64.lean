-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P256
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Allocated
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedVerified
import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.P256.AArch64.Law
public import VerifiedGarbage.Proof.P256.GTable9

namespace rind.vg.aarch64
open VG
open VG.Proof.P256.AArch64 (hasLaw)

/-- The checked registration for `vg_ecdsa_p256_verify`. -/
@[expose] public def vg_ecdsa_p256_verify.artifact :=
  Spec.Ecdsa.P256.verifyHashApi.artifact AArch64.target {
    code := Impl.Ecdsa.Verify.AArch64.P256Allocated.Fn.verifyHash
    verified := Proof.Ecdsa.Verify.AArch64.allocatedVerifyHash_scrubbed hasLaw.law hasLaw.prime hasLaw.inv hasLaw.invToM (Proof.P256.gtabOk9 hasLaw.law) }

end rind.vg.aarch64
