-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.ChaCha20.Contract
public import VerifiedGarbage.Proof.Variants.ChaCha20Xor.AArch64
public import VerifiedGarbage.Impl.ChaCha20.AArch64.Stream
public import VerifiedGarbage.Proof.ChaCha20.AArch64.Stream.Scrub
public import VerifiedGarbage.Proof.ChaCha20.AArch64.Stream.Init
import VerifiedGarbage.Proof.Framework.Registration

namespace rind.vg.aarch64
open VG
open VG.Proof.Variants.ChaCha20Xor.AArch64

@[expose] public def vg_chacha20_init.artifact :=
  Spec.ChaCha20.initApi.artifact AArch64.target {
    code := Impl.ChaCha20.AArch64.Fn.init
    verified := Proof.ChaCha20.AArch64.Stream.init_scrubbed }

@[expose] public def streamApply (v : Proof.ChaCha20.AArch64.XorImpl) :=
  Spec.ChaCha20.applyApi.artifact AArch64.target {
    suffix := v.callee.suffix
    code := Impl.ChaCha20.AArch64.Fn.apply v.callee
    verified := Proof.ChaCha20.AArch64.Fn.apply v }

@[expose] public def vg_chacha20_apply_neon.artifact :=
  streamApply neon

@[expose] public def vg_chacha20_apply_sve2.artifact :=
  streamApply sve2

end rind.vg.aarch64
