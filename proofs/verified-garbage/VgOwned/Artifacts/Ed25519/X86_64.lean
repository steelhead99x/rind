-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ed25519.Contract
public import VerifiedGarbage.Proof.Ed25519.X86_64.VerifyMessage.EqCodes
public import VerifiedGarbage.Proof.Ed25519.X86_64.Scrub
public import VerifiedGarbage.Proof.Sha512.X86_64.Variant
public import VerifiedGarbage.Proof.X25519.X86_64.Divstep.Sound
import VerifiedGarbage.Proof.Framework.Registration

namespace rind.vg.x86_64
open VG
open VG.Proof.Ed25519.X86_64

@[expose] public def vg_ed25519_verify_avx2_ifma.artifact :=
  let c := Proof.Sha512.X86_64.Compress.avx2
  Spec.Ed25519.verifyApi.artifact X86_64.target
    { suffix := c.suffix ++ "_ifma"
      code := Impl.Ed25519.X86_64.VerifyMessage.Fn.verify (c.level.join .avx) Impl.X25519.X86_64.adx Impl.Ed25519.X86_64.Ifma.windows "_ifma" c.callee c.suffix
      verified := Proof.Ed25519.X86_64.Scrub.verify_scrubbed c VerifyCode.ifma_eq .avx Scrub.verify_stub_ifma
      spSafe := Proof.Ed25519.X86_64.Scrub.verify_spSafe c VerifyCode.ifma_eq _ }

@[expose] public def vg_ed25519_sign_expanded_avx2_ifma.artifact :=
  let c := Proof.Sha512.X86_64.Compress.avx2
  Spec.Ed25519.signExpandedApi.artifact X86_64.target
    { suffix := c.suffix ++ "_ifma"
      code := Impl.Ed25519.X86_64.SignCached.Fn.signExpanded (c.level.join .avx) Impl.Ed25519.X86_64.scalarBase_ifma "_ifma" c.callee c.suffix
      verified := Proof.Ed25519.X86_64.Scrub.signExpanded_scrubbed c .avx Scrub.sign_stub_ifma
      spSafe := Proof.Ed25519.X86_64.Scrub.signExpanded_spSafe c _ }

@[expose] public def vg_ed25519_key_pair_avx2_ifma.artifact :=
  let c := Proof.Sha512.X86_64.Compress.avx2
  Spec.Ed25519.keyPairApi.artifact X86_64.target
    { suffix := c.suffix ++ "_ifma"
      code := Impl.Ed25519.X86_64.KeyPair.Fn.keyPair (c.level.join .avx)
        (Spec.Sha512.digest512Api.name ++ c.suffix ++ "_core") (Proof.Ed25519.X86_64.KeyPair.dgCode c)
        ("vg_ed25519_public_key_expanded" ++ "_ifma") (Impl.Ed25519.X86_64.publicKeyExpanded Impl.Ed25519.X86_64.scalarBase_ifma "_ifma")
      verified := Proof.Ed25519.X86_64.Scrub.keyPair_scrubbed c .avx Scrub.keyPair_stub_ifma
      spSafe := Proof.Ed25519.X86_64.Scrub.keyPair_spSafe c _ }

end rind.vg.x86_64
