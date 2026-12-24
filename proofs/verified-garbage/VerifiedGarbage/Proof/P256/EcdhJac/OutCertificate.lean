module

public import VerifiedGarbage.Proof.P256.EcdhJac.FieldCase
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.OptimizeK
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.P256.EcdhJac.FieldCase
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.OptimizeK
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
meta import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub

@[expose] public section

namespace VG.Proof.P256.EcdhJac.Out
open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Weierstrass.AArch64.Forward

def original := fprog VG.Impl.P256.EcdhJac.K.M VG.Impl.P256.EcdhJac.tc.outOps
def optimized := VG.Impl.Weierstrass.AArch64.Forward.optimize original
materialize_value leftCode := original
forward_state rightCode.lit := optimized
theorem rightCode.lit_eq : optimized=rightCode.lit := optimize_of_lit leftCode.lit_eq (by kernel_rfl)
theorem original_lit : original=leftCode.lit := leftCode.lit_eq
theorem optimized_lit : optimized=rightCode.lit := rightCode.lit_eq

theorem wf : wfK 8192 original (RegSet.empty,false)=true := by
  rw [original_lit]; decide +kernel

theorem leftBound : ∀ i∈original,instrBound i≤8192 := by
  rw [original_lit]; exact bound_of_listAllK (by decide +kernel)

private theorem rightOk : listAllK (instrOkK 8192 (RegSet.ofList (VG.Proof.Mont.AArch64.clob 4))
    [(0,8192)]) rightCode.lit=true := by decide +kernel

theorem rightBound : ∀ i∈optimized,instrBound i≤8192 := by
  rw [optimized_lit]; exact bound_of_instrOk rightOk

theorem clob : ∀ r∈optimized.flatMap instrClob,r∈VG.Proof.Mont.AArch64.clob 4 := by
  rw [optimized_lit]; exact clob_of_instrOk rightOk

theorem checked : OptChecked 8192 original optimized :=
  ⟨rfl,wf,writes_of_bound leftBound,writes_of_bound rightBound⟩

theorem caseProof : FieldCase VG.Impl.P256.EcdhJac.tc.outOps where
  checked := checked
  leftBound := leftBound
  rightBound := rightBound
  clob := clob

end VG.Proof.P256.EcdhJac.Out
