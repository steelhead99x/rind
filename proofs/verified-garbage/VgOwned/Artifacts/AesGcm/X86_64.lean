-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Gcm.Contiguous
public import VerifiedGarbage.Spec.Gcm.Prepared
public import VerifiedGarbage.Proof.AesGcm.X86_64.Leaves
public import VerifiedGarbage.Proof.Gcm.X86_64.PrepareScrub
public import VerifiedGarbage.Proof.Variants.AesGcm.X86_64.VaesVpclmulAvx512
import VerifiedGarbage.Proof.Framework.Registration

namespace rind.vg.x86_64
open VG
open VG.Proof.AesGcm.X86_64
open VG.Proof.Variants.AesGcm.X86_64.VaesVpclmulAvx512 (variant)

@[expose] public def vg_aes_gcm_prepare_vpclmul_avx512.artifact :=
  Spec.Gcm.prepareApi.artifact X86_64.target {
    suffix := "_vpclmul_avx512"
    code := Impl.Gcm.X86_64.Fn.prepareZ
    verified := Proof.Gcm.X86_64.PrepareScrub.z_scrubbed
    spSafe := Proof.Gcm.X86_64.PrepareScrub.z_spSafeFn }

@[expose] public def vg_aes_gcm_open_prepared_vaes_vpclmul_avx512.artifact :=
  let v := variant
  Spec.Gcm.openPreparedApi.artifact X86_64.target {
    suffix := v.impl.suffix
    code := Impl.AesGcm.X86_64.Fn.openP v.lvA 48 v.impl.short (v.impl.withBlk (blkR v)) v.impl.callees
    verified := Proof.AesGcm.X86_64.openR_scrubbed v
    spSafe := Proof.AesGcm.X86_64.openR_spSafeFn v }

@[expose] public def vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512.artifact :=
  let v := variant
  let b := (sealLeafR v).get (by decide +kernel)
  let cert := ContiguousSeal.stitched48 v (b := b) rfl (by decide +kernel)
  Spec.Gcm.sealContiguousPreparedApi.artifact X86_64.target {
    suffix := v.impl.suffix
    code := Impl.AesGcm.X86_64.Contiguous.prepared v.lvT false true 48 v.impl.callees (DirectGather.ctrFn v) (some b.fn)
    verified := Proof.AesGcm.X86_64.ContiguousSeal.verified cert
    spSafe := Proof.AesGcm.X86_64.ContiguousSeal.spSafe cert }

end rind.vg.x86_64
