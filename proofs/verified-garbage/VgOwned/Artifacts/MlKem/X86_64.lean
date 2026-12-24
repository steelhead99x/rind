-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Impl.MlKem.X86_64.Fn
public import VerifiedGarbage.Proof.MlKem.X86_64.CheckEkScrub
public import VerifiedGarbage.Proof.MlKem.X86_64.KemScrub
public import VerifiedGarbage.Proof.Variants.MlKemSample4.X86_64
public import VerifiedGarbage.Proof.Variants.Zeroize.X86_64
import VerifiedGarbage.Proof.Framework.Registration

namespace rind.vg.x86_64
open VG
open VG.Proof.Variants.MlKemSample4.X86_64 (withKeccak)

@[expose] public def vg_mlkem768_check_ek.artifact :=
  Spec.MlKem.checkEkApi.artifact X86_64.target {
    code := Impl.MlKem.X86_64.Fn.checkEk
    verified := Proof.MlKem.X86_64.Scrub.checkEk_scrubbed
    spSafe := Proof.MlKem.X86_64.Scrub.checkEk_spSafe }

@[expose] public def vg_mlkem768_check_ek_avx2.artifact :=
  Spec.MlKem.checkEkApi.artifact X86_64.target {
    suffix := "_avx2"
    code := Impl.MlKem.X86_64.Fn.checkEkAvx2
    verified := Proof.MlKem.X86_64.Scrub.checkEkAvx2_scrubbed
    spSafe := Proof.MlKem.X86_64.Scrub.checkEkAvx2_spSafe }

@[expose] public def vg_mlkem768_keygen_avx512.artifact :=
  let v := withKeccak .avx512
  let z := Proof.Variants.Zeroize.X86_64.avx
  Spec.MlKem.keyGenApi.artifact X86_64.target {
    suffix := Proof.MlKem.X86_64.Wipe.suffix v z
    code := Impl.MlKem.X86_64.Fn.keyGen (Proof.MlKem.X86_64.KemScrub.level v z) v.callee v.suffix z.name z.code
    verified := Proof.MlKem.X86_64.KemScrub.keyGen_scrubbed v z
    publicOutOk := Proof.MlKem.X86_64.KemScrub.keyGen_public v z
    spSafe := Proof.MlKem.X86_64.KemScrub.keyGen_spSafe v z }

@[expose] public def vg_mlkem768_decaps_avx512.artifact :=
  let v := withKeccak .avx512
  let z := Proof.Variants.Zeroize.X86_64.avx
  Spec.MlKem.decapsApi.artifact X86_64.target {
    suffix := Proof.MlKem.X86_64.Wipe.suffix v z
    code := Impl.MlKem.X86_64.Fn.decaps (Proof.MlKem.X86_64.KemScrub.level v z) v.callee v.suffix z.name z.code
    verified := Proof.MlKem.X86_64.KemScrub.decaps_scrubbed v z
    publicOutOk := Proof.MlKem.X86_64.KemScrub.decaps_public v z
    spSafe := Proof.MlKem.X86_64.KemScrub.decaps_spSafe v z }

@[expose] public def encaps (v : Proof.MlKem.X86_64.Sample4Impl) (z : Proof.Zeroize.X86_64.ZeroizeImpl) :=
  Spec.MlKem.encapsApi.artifact X86_64.target {
    suffix := Proof.MlKem.X86_64.Wipe.suffix v z
    code := Impl.MlKem.X86_64.Fn.encaps (Proof.MlKem.X86_64.KemScrub.level v z) v.callee v.suffix z.name z.code
    verified := Proof.MlKem.X86_64.KemScrub.encaps_scrubbed v z
    publicOutOk := Proof.MlKem.X86_64.KemScrub.encaps_public v z
    spSafe := Proof.MlKem.X86_64.KemScrub.encaps_spSafe v z }

@[expose] public def vg_mlkem768_encaps.artifact :=
  encaps (withKeccak .scalar) .scalar

@[expose] public def vg_mlkem768_encaps_avx.artifact :=
  encaps (withKeccak .scalar) .avx

@[expose] public def vg_mlkem768_encaps_avx2.artifact :=
  encaps (withKeccak .avx2) .avx

@[expose] public def vg_mlkem768_encaps_avx512.artifact :=
  encaps (withKeccak .avx512) .avx

@[expose] public def encapsH (v : Proof.MlKem.X86_64.Sample4Impl) (z : Proof.Zeroize.X86_64.ZeroizeImpl) :=
  Spec.MlKem.encapsHApi.artifact X86_64.target {
    suffix := Proof.MlKem.X86_64.Wipe.suffix v z
    code := Impl.MlKem.X86_64.Fn.encapsH (Proof.MlKem.X86_64.KemScrub.level v z) v.callee v.suffix z.name z.code
    verified := Proof.MlKem.X86_64.KemScrub.encapsH_scrubbed v z
    publicOutOk := Proof.MlKem.X86_64.KemScrub.encapsH_public v z
    spSafe := Proof.MlKem.X86_64.KemScrub.encapsH_spSafe v z }

@[expose] public def vg_mlkem768_encaps_h.artifact :=
  encapsH (withKeccak .scalar) .scalar

@[expose] public def vg_mlkem768_encaps_h_avx.artifact :=
  encapsH (withKeccak .scalar) .avx

@[expose] public def vg_mlkem768_encaps_h_avx2.artifact :=
  encapsH (withKeccak .avx2) .avx

@[expose] public def vg_mlkem768_encaps_h_avx512.artifact :=
  encapsH (withKeccak .avx512) .avx

end rind.vg.x86_64
