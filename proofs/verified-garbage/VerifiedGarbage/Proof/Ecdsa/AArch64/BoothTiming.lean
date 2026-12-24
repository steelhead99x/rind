module

public import VerifiedGarbage.Proof.EcKey.AArch64.Contract
public import VerifiedGarbage.Spec.Ecdsa.P256
import VerifiedGarbage.Impl.EcKey.P256.AArch64
meta import VerifiedGarbage.Impl.EcKey.P256.AArch64
meta import VerifiedGarbage.Spec.Ecdsa.P256
import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
import VerifiedGarbage.Proof.Ecdsa.AArch64.BoothLit
public import VerifiedGarbage.Impl.P256.Booth
import Aesop.BuiltinRules
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
meta import VerifiedGarbage.Proof.EcKey.AArch64.Contract
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.BoothLit
meta import VerifiedGarbage.Impl.P256.Booth
meta import Aesop.BuiltinRules
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb

@[expose] public section

namespace VG.Proof.EcKey.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
theorem booth_pk_ct : ConstantTime isa pkAArch64.pre pkAArch64.pub Impl.P256.Booth.publicKey :=
  VG.Taint.constantTime (A := taintS [p256.tsym]) (Taint.ofRegs [.x0, .x1, .x2])
    (fun _ _ _ _ ⟨h0, h1, h2, hsp, hsy⟩ => ⟨⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2⟩, fun n hn => by
      simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩) (by taint_decide)

end VG.Proof.EcKey.AArch64
