-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ctr.Contract
public import VerifiedGarbage.Impl.AesCtr.X86_64.Fn
public import VgOwned.Proof.Aes.X86_64.CtrScrub
public import VerifiedGarbage.Proof.Variants.AesCtr32.X86_64
import VerifiedGarbage.Proof.Framework.Registration

namespace rind.vg.x86_64
open VG

@[expose] public def vg_aes_ctr_vaes.artifact :=
  let v := Proof.Variants.AesCtr32.X86_64.vaes
  Spec.Ctr.aesApi.artifact X86_64.target {
    suffix := v.suffix
    code := Impl.AesCtr.X86_64.Fn.ctr v.level v.callee
    verified := Proof.Aes.X86_64.CtrScrub.ctr_scrubbed v
    spSafe := Proof.Aes.X86_64.CtrScrub.ctr_spSafeFn v }

end rind.vg.x86_64
