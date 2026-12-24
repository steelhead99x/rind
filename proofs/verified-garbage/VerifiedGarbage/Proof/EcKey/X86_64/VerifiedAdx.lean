module

public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Ecdsa.X86_64.VerifiedAdx
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
import VerifiedGarbage.Proof.EcKey.X86_64.LitAdx
public import VerifiedGarbage.Impl.EcKey.P256.X86_64
public import VerifiedGarbage.Proof.EcKey.X86_64.Verified
import VerifiedGarbage.Proof.Framework.LitShare
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Proof.Weierstrass.CombW
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.VerifiedAdx
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
meta import VerifiedGarbage.Proof.EcKey.X86_64.LitAdx
meta import VerifiedGarbage.Proof.EcKey.X86_64.Verified
meta import VerifiedGarbage.Impl.EcKey.P256.X86_64
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
meta import VerifiedGarbage.Proof.Weierstrass.CombW
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# P-256 public keys on x86-64 with BMI2 and ADX: `Verified`

As `Verified.lean`, for `p256x` (`p256` multiplying with BMI2 and ADX): the
same curve, so the same precondition and postcondition.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.EcKey.X86_64
open VG.Proof.Ecdsa.X86_64

/-- `publicKeyP256Adx` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`), and its checks of every
instruction (`Proof/Weierstrass/X86_64/CodeErase.lean`). -/
def publicKeyP256AdxErased : Prog isa := Code.erase publicKeyP256Adx

materialize_shared publicKeyP256AdxErased

/-- `InlineOkN`, calls nested two deep (`vg_p256_mul_base_adx` calls the
products), checked once for every theorem that needs it. -/
theorem pk_inlineOk_adx : publicKeyP256Adx.InlineOkN 2 = true := by lit_decide

/-- The public key inlined at every depth is the code the proofs run. -/
theorem pk_inlineAll_adx : publicKeyP256Adx.inlineAll = publicKeyI p256x := by kernel_rfl

theorem pk_x86_adx (hL : Weierstrass.Law Spec.P256.curve)
    (hT : Weierstrass.CombOkW Spec.P256.curve 7 37 Impl.P256.p256Comb7 Impl.P256.p256Comb7Start)
    (hI : Weierstrass.X86_64.InvSounds)
    (s : State) (hs : pkX86_64.pre s) :
    ∃ t s', Exec isa publicKeyP256Adx.inlineAll s t s' ∧ abiPreserved s s' ∧ pkX86_64.post s s' :=
  pk_x86_of (p256x_ok hI) hL (p256_tbls hL hT) p256x_mulBase (fun _ h => { pre_of h with }) (fun _ _ => post_of rfl) pk_inlineAll_adx
    pk_inlineOk_adx (by
      rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [loadsMxcsr_erase]]
      show publicKeyP256AdxErased.allInstrs _ = true
      lit_decide) s hs


theorem pk_ct_adx : ConstantTime isa pkX86_64.pre pkX86_64.pub publicKeyP256Adx :=
  VG.Taint.constantTime_mapBlocks (c' := publicKeyP256AdxErased) (taintSym_eraseInv ["VG_P256_COMB"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) rfl
    (fun _ _ _ _ ⟨h0, h1, h2, h3, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩)
    rfl (by taint_decide)

theorem pk_verified_adx (hL : Weierstrass.Law Spec.P256.curve)
    (hT : Weierstrass.CombOkW Spec.P256.curve 7 37 Impl.P256.p256Comb7 Impl.P256.p256Comb7Start)
    (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target publicKeyP256Adx
      (Spec.EcKey.P256.inst.publicKeyContract (X86_64.abi.withConsts p256.combConsts) 16) :=
  Verified.of_inlineAll_ct pk_inlineOk_adx (by decide) (pk_x86_adx hL hT hI) pk_ct_adx implies16
    (fun _ h => Sig.clearN_of_pre_consts (d := 1) h) pk_patch


theorem publicKeyAdx_codeSp : (publicKeyP256Adx).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ec_p256_public_key_adx` as emitted (`Impl.EcKey.X86_64.Fn.publicKeyP256Adx`), its cleanup included, meets its contract in
constant time and returns without secret residue. -/
theorem publicKeyAdx_scrubbed (hL : Weierstrass.Law Spec.P256.curve)
    (hT : Weierstrass.CombOkW Spec.P256.curve 7 37 Impl.P256.p256Comb7 Impl.P256.p256Comb7Start)
    (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP256Adx
      (Spec.EcKey.P256.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p256.combConsts) 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P256.publicKeyApi)
    { code := publicKeyP256Adx
      stack := 16
      verified := pk_verified_adx hL hT hI
      spSafe := publicKeyAdx_codeSp } .avx (EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P256.inst 16 Impl.Ecdsa.X86_64.p256.combConsts)

theorem publicKeyAdx_spSafe : Impl.EcKey.X86_64.Fn.publicKeyP256Adx.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe publicKeyAdx_codeSp

end VG.Proof.EcKey.X86_64
