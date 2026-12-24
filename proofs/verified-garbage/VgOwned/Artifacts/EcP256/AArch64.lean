-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.P256
public import VerifiedGarbage.Impl.EcKey.P256.AArch64
public import VerifiedGarbage.Proof.Ecdsa.AArch64.BoothVerified
import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.P256.AArch64.Law
public import VerifiedGarbage.Proof.P256.Comb7

namespace rind.vg.aarch64
open VG
open VG.Proof.P256.AArch64 (hasLaw)

/-- The checked registration for `vg_ec_p256_public_key`. -/
@[expose] public def vg_ec_p256_public_key.artifact :=
  Spec.EcKey.P256.publicKeyApi.artifact AArch64.target {
    code := Impl.EcKey.AArch64.Fn.publicKeyP256
    verified := Proof.EcKey.AArch64.booth_pk_scrubbed hasLaw.law hasLaw.inv (Proof.P256.combOk7 hasLaw.law) }

end rind.vg.aarch64
