-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.Rsa.X86_64.Fn
public import VerifiedGarbage.Spec.Rsa.Contract
import VerifiedGarbage.Proof.Bignum.X86_64.MontFnAdxMont
import VerifiedGarbage.Proof.Bignum.X86_64.R2Impl
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Rsa.X86_64.CallMont
import VerifiedGarbage.Proof.Rsa.X86_64.Calls
import VgOwned.Rsa.Words

/- Adapted from Proof/Rsa/X86_64/{Scrub,Instances} at the assembly pin. -/
namespace rind.vg.x86_64.vg_rsa_public_precompute_adx
open VG VG.X86_64 VG.X86_64.Scrub VG.Impl.Rsa.X86_64

private theorem publicPrecomputeOut (stack : Nat) :
    PostOut (Spec.Rsa.publicPrecomputeContract abi stack) (Spec.Rsa.publicPrecomputeSig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [pre, preLen, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Rsa.publicPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have len : (preLen.setWidth abi.ptrBits).toNat = preLen.toNat :=
        congrArg BitVec.toNat (BitVec.setWidth_eq preLen)
      rw [len, wordsAt_of hb.1]
      exact h

private theorem precomputeAdx_verified :
    Verified target (Impl.Rsa.X86_64.Precompute.code Proof.Rsa.X86_64.CallMont.adx.mm
      (Impl.Bignum.X86_64.R2Adx.choice Proof.Rsa.X86_64.CallMont.adx.mm))
      (Spec.Rsa.publicPrecomputeContract abi 8) :=
  Proof.Rsa.X86_64.pc_call_verified Proof.Bignum.X86_64.Mont.fnAdx (Proof.Bignum.X86_64.R2Impl.adx _)
    (by decide +kernel) rfl (by decide +kernel)

public theorem publicPrecomputeAdx_codeSp :
    (Precompute.code Fn.mmAdx (Impl.Bignum.X86_64.R2Adx.choice Fn.mmAdx)).all (fun i => !isa.writesSp i) = true := by
  sp_safe

public theorem scrubbed :
    VerifiedScrubbed target Fn.publicPrecomputeAdx (Spec.Rsa.publicPrecomputeApi.contract X86_64.abi 8) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.publicPrecomputeApi)
    { code := Precompute.code Fn.mmAdx (Impl.Bignum.X86_64.R2Adx.choice Fn.mmAdx), stack := 8
      verified := precomputeAdx_verified, spSafe := publicPrecomputeAdx_codeSp }
    .sse (publicPrecomputeOut 8)

/-- ADX precomputation with the stack and register cleanup checked. -/
@[expose] public def artifact :=
  Spec.Rsa.publicPrecomputeApi.artifact target {
    suffix := "_adx"
    code := Fn.publicPrecomputeAdx
    verified := scrubbed
    spSafe := scrubKs_spSafe publicPrecomputeAdx_codeSp }

end rind.vg.x86_64.vg_rsa_public_precompute_adx
