-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P384.Verified
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.P384.AArch64.Law
public import VerifiedGarbage.Proof.P384.GTable9

namespace rind.vg.aarch64
open VG
open VG.Proof.P384.AArch64 (hasLaw)

-- Cleanup from Proof/Ecdsa/Rfc6979/AArch64/P384, independent of signing.
public theorem p384Verify (hL : Proof.Weierstrass.Law Spec.P384.curve) (hO : Proof.Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Proof.Weierstrass.AArch64.InvSounds)
    (hT : Proof.Weierstrass.CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) :
    VerifiedScrubbed AArch64.target Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP384
      (Spec.Ecdsa.P384.inst.verifyHashContract (AArch64.abi.withConsts Impl.Ecdsa.Verify.AArch64.P384Joint.consts) 80) 32 :=
  AArch64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P384.verifyHashApi)
    { code := Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false
        Impl.Ecdsa.Verify.AArch64.verifyP384
      verified := Proof.Ecdsa.Verify.AArch64.P384.verifyHash_verified hL hO hI hT } _
    (Proof.EcKey.AArch64.Scrub.verifyHashOk_consts _ _ _) (by dsimp only; lit_decide)

/-- The checked registration for `vg_ecdsa_p384_verify`. -/
@[expose] public def vg_ecdsa_p384_verify.artifact :=
  Spec.Ecdsa.P384.verifyHashApi.artifact AArch64.target {
    code := Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP384
    verified := p384Verify hasLaw.law hasLaw.prime hasLaw.inv (Proof.P384.gtabOk9 hasLaw.law) }

end rind.vg.aarch64
