module

public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.P256.Prime
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
import VerifiedGarbage.Proof.Framework.LitShare
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.P256.Prime
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# ECDSA over P-256 on x86-64 with BMI2 and ADX: `Verified`

`p256x` is `p256` multiplying with BMI2 and ADX (`Mod.adx`), which the proof
of `sign_ok` covers as it covers any multiplication (`Proof/Mont/X86_64/Rounds.lean`):
the same curve, so the same facts (`p256x_ok`, from `p256_ok` but for the
inversions' constants, decided again) and the same precondition.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

theorem p256x_ok (hI : InvSounds) : CfgOk p256x :=
  have h := p256_ok hI
  { h with
    comb := fun d h => by cases h; exact ⟨by decide, by decide, by decide, by decide +kernel, by decide⟩
    inv := fun _ => ⟨by decide, @hI _ p256.C.p_ne_zero Proof.P256.p_prime,
      InvOk.ofMod (by decide +kernel) (by decide)⟩
    inv_n := fun _ => ⟨@hI _ p256.C.n_ne_zero Proof.P256.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩ }

/-- `[k]G` is a call of `vg_p256_mul_base_adx`, which calls the products
of its last addition. -/
theorem p256x_mulBase : MulBaseOkI p256x :=
  ⟨fun _ => ⟨_, rfl, by decide⟩, fun h => absurd h (by decide)⟩

/-- The signature inlined at every depth is the code the proofs run. -/
theorem sign_inlineAll_adx : signP256Adx.inlineAll = signI p256x := by kernel_rfl

end VG.Proof.Ecdsa.X86_64
