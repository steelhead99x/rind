-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Impl.EcKey.P384.AArch64
public import VerifiedGarbage.Proof.EcKey.AArch64.P384.Verified
import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.P384.AArch64.Law
public import VerifiedGarbage.Proof.P384.Comb7

namespace rind.vg.aarch64
open VG
open VG.Proof.P384.AArch64 (hasLaw)

/-- The checked registration for `vg_ec_p384_public_key`. -/
@[expose] public def vg_ec_p384_public_key.artifact :=
  Spec.EcKey.P384.publicKeyApi.artifact AArch64.target {
    code := Impl.EcKey.AArch64.Fn.publicKeyP384
    verified := Proof.EcKey.AArch64.P384.pk_scrubbed hasLaw.law hasLaw.prime hasLaw.inv (Proof.P384.combOk7 hasLaw.law) }

end rind.vg.aarch64
