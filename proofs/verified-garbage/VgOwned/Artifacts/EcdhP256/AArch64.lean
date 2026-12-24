-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdh.P256
public import VerifiedGarbage.Impl.P256.EcdhJac
public import VerifiedGarbage.Proof.P256.EcdhJac.Verified
import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.P256.AArch64.Law

namespace rind.vg.aarch64
open VG
open VG.Proof.P256.AArch64 (hasLaw)

/-- The checked registration for `vg_ecdh_p256`. -/
@[expose] public def vg_ecdh_p256.artifact :=
  Spec.Ecdh.P256.exchangeApi.artifact AArch64.target {
    code := Impl.Ecdh.AArch64.Fn.exchangeP256
    verified := Proof.P256.EcdhJac.exchange_scrubbed hasLaw.law hasLaw.inv hasLaw.prime }

end rind.vg.aarch64
