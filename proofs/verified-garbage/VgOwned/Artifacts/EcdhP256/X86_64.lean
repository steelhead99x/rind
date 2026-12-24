-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdh.P256
public import VerifiedGarbage.Impl.Ecdh.P256.X86_64
public import VerifiedGarbage.Impl.Ecdh.P256.X86_64.Ifma
public import VerifiedGarbage.Proof.Ecdh.X86_64.VerifiedAdx
public import VerifiedGarbage.Proof.Ecdh.X86_64.VerifiedIfma
import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.P256.X86_64.Law

namespace rind.vg.x86_64
open VG
open VG.Proof.P256.X86_64 (hasLaw)

/-- The checked registration for `vg_ecdh_p256_ifma`. -/
@[expose] public def vg_ecdh_p256_ifma.artifact :=
  Spec.Ecdh.P256.exchangeApi.artifact X86_64.target
    { suffix := "_ifma"
      code := Impl.Ecdh.X86_64.Fn.exchangeP256Ifma
      verified := Proof.Ecdh.X86_64.exchangeIfma_scrubbed hasLaw.law hasLaw.inv hasLaw.prime hasLaw.killed
      spSafe := Proof.Ecdh.X86_64.exchangeIfma_spSafe }

/-- The checked registration for `vg_ecdh_p256_adx`. -/
@[expose] public def vg_ecdh_p256_adx.artifact :=
  Spec.Ecdh.P256.exchangeApi.artifact X86_64.target
    { suffix := "_adx"
      code := Impl.Ecdh.X86_64.Fn.exchangeP256Adx
      verified := Proof.Ecdh.X86_64.exchangeAdx_scrubbed hasLaw.law hasLaw.inv hasLaw.prime hasLaw.killed
      spSafe := Proof.Ecdh.X86_64.exchangeAdx_spSafe }

end rind.vg.x86_64
