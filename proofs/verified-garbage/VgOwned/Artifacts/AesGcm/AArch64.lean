-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Gcm.Contiguous
public import VerifiedGarbage.Spec.Gcm.Prepared
public import VerifiedGarbage.Impl.AesGcm.AArch64.Prepare
public import VerifiedGarbage.Proof.AesGcm.AArch64.Prepare
public import VerifiedGarbage.Proof.AesGcm.AArch64.PreparedPw
public import VerifiedGarbage.Proof.Variants.AesGcm.AArch64
import VerifiedGarbage.Proof.Framework.Registration

namespace rind.vg.aarch64
open VG
open VG.Proof.AesGcm.AArch64

@[expose] public def vg_aes_gcm_prepare_aes.artifact :=
  (Spec.Gcm.prepareApi .narrow).artifact AArch64.target {
    suffix := "_aes"
    code := Impl.AesGcm.AArch64.Prepare.prepareAes
    verified := Proof.AesGcm.AArch64.Prepare.prepareAes_scrubbed }

@[expose] public def vg_aes_gcm_seal_contiguous_prepared_aes.artifact :=
  let g := Proof.Variants.AesGcm.AArch64.aes
  (Spec.Gcm.sealContiguousPreparedApi .narrow).artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Prepare.sealContiguousPrepared g.calls GhashWithImpl.aes.fn
    verified := Proof.AesGcm.AArch64.PreparedPw.sealContiguousPrepared_scrubbed g }

@[expose] public def vg_aes_gcm_open_prepared_aes.artifact :=
  let g := Proof.Variants.AesGcm.AArch64.aes
  let w := GhashWithImpl.aes
  (Spec.Gcm.openPreparedApi .narrow).artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcm.AArch64.Prepare.openPrepared g.calls w.fn
    verified := Proof.AesGcm.AArch64.PreparedPw.openPrepared_scrubbed g w }

end rind.vg.aarch64
