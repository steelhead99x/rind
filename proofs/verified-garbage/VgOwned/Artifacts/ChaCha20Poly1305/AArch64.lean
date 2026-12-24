-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.ChaCha20Poly1305.Contract
public import VerifiedGarbage.Proof.Variants.ChaCha20Xor.AArch64
public import VerifiedGarbage.Impl.ChaCha20Poly1305.AArch64.SealGather
public import VerifiedGarbage.Proof.ChaCha20Poly1305.AArch64.Scrub
import VerifiedGarbage.Proof.Framework.Registration

namespace rind.vg.aarch64
open VG
open VG.Proof.Variants.ChaCha20Xor.AArch64

@[expose] public def sealWhole (v : Proof.ChaCha20.AArch64.XorImpl) :=
  Spec.ChaCha20Poly1305.sealApi.artifact AArch64.target {
    suffix := v.callee.suffix
    code := Impl.ChaCha20Poly1305.AArch64.Fn.sealWhole v.callee v.stitched
    verified := Proof.ChaCha20Poly1305.AArch64.Fn.sealWhole v }

@[expose] public def vg_chacha20_poly1305_seal_neon.artifact :=
  sealWhole neon

@[expose] public def vg_chacha20_poly1305_seal_sve2.artifact :=
  sealWhole sve2

@[expose] public def openZeroWhole (v : Proof.ChaCha20.AArch64.XorImpl) :=
  Spec.ChaCha20Poly1305.openZeroApi.artifact AArch64.target {
    suffix := v.callee.suffix
    code := Impl.ChaCha20Poly1305.AArch64.Fn.openZero v.callee v.stitched
    verified := Proof.ChaCha20Poly1305.AArch64.Fn.openZero v }

@[expose] public def vg_chacha20_poly1305_open_neon.artifact :=
  openZeroWhole neon

@[expose] public def vg_chacha20_poly1305_open_sve2.artifact :=
  openZeroWhole sve2

end rind.vg.aarch64
