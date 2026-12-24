-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.X25519.Contract
public import VerifiedGarbage.Proof.X25519.X86_64.Scrub
public import VerifiedGarbage.Proof.X25519.X86_64.Divstep.Sound
import VerifiedGarbage.Proof.Framework.Registration

namespace rind.vg.x86_64
open VG

@[expose] public def vg_x25519_exchange_ifma.artifact :=
  Spec.X25519.exchangeApi.artifact X86_64.target
    { suffix := "_ifma"
      code := Impl.Xdh.X86_64.Fn.exchangeEvex "vg_x25519_ifma" Impl.X25519.X86_64.x25519Ifma 32
      verified := Proof.X25519.X86_64.Scrub.exchangeIfma_scrubbed
      spSafe := Proof.X25519.X86_64.Scrub.exchangeIfma_spSafe }

@[expose] public def vg_x25519_base_ifma.artifact :=
  Spec.X25519.x25519BaseApi.artifact X86_64.target
    { suffix := "_ifma"
      code := Impl.X25519.X86_64.Base.Fn.x25519BaseIfma
      verified := Proof.X25519.X86_64.Scrub.baseIfma_scrubbed
      spSafe := Proof.X25519.X86_64.Scrub.baseIfma_spSafe }

end rind.vg.x86_64
