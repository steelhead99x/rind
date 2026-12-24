-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.P256
public import VerifiedGarbage.Impl.EcKey.P256.X86_64
public import VerifiedGarbage.Proof.EcKey.X86_64.VerifiedAdx
import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.P256.X86_64.Law
public import VerifiedGarbage.Proof.P256.Comb7

namespace rind.vg.x86_64
open VG
open VG.Proof.P256.X86_64 (hasLaw)

/-- The checked registration for `vg_ec_p256_public_key_adx`. -/
@[expose] public def vg_ec_p256_public_key_adx.artifact :=
  Spec.EcKey.P256.publicKeyApi.artifact X86_64.target
    { suffix := "_adx"
      code := Impl.EcKey.X86_64.Fn.publicKeyP256Adx
      verified := Proof.EcKey.X86_64.publicKeyAdx_scrubbed hasLaw.law (Proof.P256.combOk7 hasLaw.law) hasLaw.inv
      spSafe := Proof.EcKey.X86_64.publicKeyAdx_spSafe }

end rind.vg.x86_64
