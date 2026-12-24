-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Proof.MlKem.AArch64.Scrub
public import VerifiedGarbage.Proof.MlKem.AArch64.Residue
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Inst
public import VerifiedGarbage.Proof.Framework.QualifiedName
import VerifiedGarbage.Proof.Framework.Registration

namespace rind.vg.aarch64
open VG
open VG.Proof.MlKem.AArch64.FixedHash.Inst (parts)
open VG.Proof.Variants

@[expose] public def vg_mlkem768_check_ek.artifact :=
  Spec.MlKem.checkEkApi.artifact AArch64.target {
    code := Impl.MlKem.AArch64.Fn.checkEk
    verified := Proof.MlKem.AArch64.Residue.checkEk_scrubbed }

@[expose] public def encaps (v : Proof.Sha3.AArch64.Permutation) :=
  let x2 := KeccakX2.AArch64.sha3
  Spec.MlKem.encapsApi.artifact AArch64.target {
    suffix := qualifiedName "" (parts x2 v)
    vendor := v.vendor
    code := Impl.MlKem.AArch64.Fn.encaps (qualifiedName "" (parts x2 v)) x2.sha3 v.callee
    verified := Proof.MlKem.AArch64.Scrub.encaps_scrubbed x2 v
    publicOutOk := Proof.MlKem.AArch64.Scrub.encaps_public x2 v }

@[expose] public def vg_mlkem768_encaps_x2_sha3_keccak_sha3.artifact :=
  encaps Keccak.AArch64.sha3

@[expose] public def encapsH (v : Proof.Sha3.AArch64.Permutation) :=
  let x2 := KeccakX2.AArch64.sha3
  Spec.MlKem.encapsHApi.artifact AArch64.target {
    suffix := qualifiedName "" (parts x2 v)
    vendor := v.vendor
    code := Impl.MlKem.AArch64.Fn.encapsH (qualifiedName "" (parts x2 v)) x2.sha3 v.callee
    verified := Proof.MlKem.AArch64.Scrub.encapsH_scrubbed x2 v
    publicOutOk := Proof.MlKem.AArch64.Scrub.encapsH_public x2 v }

@[expose] public def vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.artifact :=
  encapsH Keccak.AArch64.sha3

end rind.vg.aarch64
