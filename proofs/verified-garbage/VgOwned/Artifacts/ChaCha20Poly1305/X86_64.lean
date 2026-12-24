-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.ChaCha20Poly1305.Contract
public import VerifiedGarbage.Proof.Variants.ChaCha20Xor.X86_64
public import VerifiedGarbage.Impl.ChaCha20Poly1305.X86_64.Fn
public import VerifiedGarbage.Proof.ChaCha20Poly1305.X86_64.ScrubFn
import VerifiedGarbage.Proof.Framework.Registration

namespace rind.vg.x86_64
open VG
open VG.Proof.Variants.ChaCha20Xor.X86_64
open VG.Proof.ChaCha20Poly1305.X86_64

@[expose] public def vg_chacha20_poly1305_seal_ifma.artifact :=
  let v := ifma
  Spec.ChaCha20Poly1305.sealApi.artifact X86_64.target {
    suffix := v.suffix
    code := Impl.ChaCha20Poly1305.X86_64.Fn.seal (ScrubFn.cpLevel v) v.callee v.poly
    verified := Proof.ChaCha20Poly1305.X86_64.ScrubFn.seal_scrubbed v
    spSafe := Proof.ChaCha20Poly1305.X86_64.ScrubFn.seal_spSafeFn v }

@[expose] public def vg_chacha20_poly1305_open_ifma.artifact :=
  let v := ifma
  Spec.ChaCha20Poly1305.openZeroApi.artifact X86_64.target {
    suffix := v.suffix
    code := Impl.ChaCha20Poly1305.X86_64.Fn.open (ScrubFn.cpLevel v) v.callee v.poly
    verified := Proof.ChaCha20Poly1305.X86_64.ScrubFn.open_scrubbed v
    spSafe := Proof.ChaCha20Poly1305.X86_64.ScrubFn.open_spSafeFn v }

end rind.vg.x86_64
