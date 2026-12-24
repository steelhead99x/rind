-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.ChaCha20.Contract
public import VerifiedGarbage.Proof.Variants.ChaCha20Xor.X86_64
public import VerifiedGarbage.Impl.ChaCha20.X86_64.Fn
public import VerifiedGarbage.Proof.ChaCha20.X86_64.Scrub
public import VerifiedGarbage.Proof.ChaCha20.X86_64.ScrubInit
import VerifiedGarbage.Proof.Framework.Registration

namespace rind.vg.x86_64
open VG
open VG.Proof.Variants.ChaCha20Xor.X86_64

@[expose] public def vg_chacha20_init.artifact :=
  Spec.ChaCha20.initApi.artifact X86_64.target {
    code := Impl.ChaCha20.X86_64.Fn.init
    verified := Proof.ChaCha20.X86_64.Scrub.init_scrubbed
    spSafe := Proof.ChaCha20.X86_64.Scrub.init_spSafeFn }

@[expose] public def streamApply (v : Proof.ChaCha20.X86_64.XorImpl) :=
  Spec.ChaCha20.applyApi.artifact X86_64.target {
    suffix := v.suffix
    code := Impl.ChaCha20.X86_64.Fn.apply v.level v.callee
    verified := Proof.ChaCha20.X86_64.Scrub.apply_scrubbed v
    spSafe := Proof.ChaCha20.X86_64.Scrub.apply_spSafeFn v }

@[expose] public def vg_chacha20_apply_avx2.artifact :=
  streamApply avx2

@[expose] public def vg_chacha20_apply_avx512vl.artifact :=
  streamApply avx512Vl

end rind.vg.x86_64
