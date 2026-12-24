-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Poly1305.Contract
public import VerifiedGarbage.Proof.Variants.Poly1305Blocks.X86_64
public import VerifiedGarbage.Impl.Poly1305.X86_64.Fn
public import VerifiedGarbage.Proof.Poly1305.X86_64.Scrub
import VerifiedGarbage.Proof.Framework.Registration

namespace rind.vg.x86_64
open VG
open VG.Proof.Variants.Poly1305Blocks.X86_64

@[expose] public def polyUpdate (v : Proof.Poly1305.X86_64.BlocksImpl) :=
  Spec.Poly1305.updateApi.artifact X86_64.target {
    suffix := v.suffix
    code := Impl.Poly1305.X86_64.Fn.update v.upd.level v.upd.runs v.name v.code
    verified := Proof.Poly1305.X86_64.update_scrubbed v
    spSafe := Proof.Poly1305.X86_64.updateFn_spSafe v }

@[expose] public def vg_poly1305_update_avx2.artifact :=
  polyUpdate avx2

@[expose] public def vg_poly1305_update_ifma.artifact :=
  polyUpdate ifma

end rind.vg.x86_64
