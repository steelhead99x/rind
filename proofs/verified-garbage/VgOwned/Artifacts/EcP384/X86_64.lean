-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Impl.EcKey.P384.X86_64
public import VerifiedGarbage.Impl.EcKey.P384.X86_64.Avx2
public import VerifiedGarbage.Proof.EcKey.X86_64.P384.Verified
public import VerifiedGarbage.Proof.EcKey.X86_64.P384.VerifiedAvx2
import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.P384.X86_64.Law
public import VerifiedGarbage.Proof.P384.Comb7

namespace rind.vg.x86_64
open VG
open VG.Proof.P384.X86_64 (hasLaw)

/-- The checked registration for `vg_ec_p384_public_key_avx2`. -/
@[expose] public def vg_ec_p384_public_key_avx2.artifact :=
  Spec.EcKey.P384.publicKeyApi.artifact X86_64.target
    { suffix := "_avx2"
      code := Impl.EcKey.X86_64.Fn.publicKeyP384Avx2
      verified := Proof.EcKey.X86_64.P384.publicKeyAvx2_scrubbed hasLaw.law (Proof.P384.combOk7 hasLaw.law) hasLaw.inv
      spSafe := Proof.EcKey.X86_64.P384.publicKeyAvx2_spSafe }

/-- The checked registration for `vg_ec_p384_public_key`. -/
@[expose] public def vg_ec_p384_public_key.artifact :=
  Spec.EcKey.P384.publicKeyApi.artifact X86_64.target
    { code := Impl.EcKey.X86_64.Fn.publicKeyP384
      verified := Proof.EcKey.X86_64.P384.publicKey_scrubbed hasLaw.law (Proof.P384.combOk7 hasLaw.law) hasLaw.inv
      spSafe := Proof.EcKey.X86_64.P384.publicKey_spSafe }

end rind.vg.x86_64
