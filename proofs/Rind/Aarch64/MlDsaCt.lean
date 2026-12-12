module
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.MlDsa
@[expose] public section

open VG Rind.AArch64.MlDsa rind.aarch64.taint

namespace rind.aarch64.MlDsaCt

/-- Public x0 (output), x1 and x2 (inputs), and sp. The two read-only
inputs may overlap. No memory contents or initial loop counter are public. -/
def PointwisePublic := Agree [] ⟨7, false⟩

/-- Identical branch and address traces for any two completed `mldsa_pointwise_acc_l4` blocks. -/
theorem pointwise_acc_l4_ct : ConstantTime Rind.AArch64.isa (fun _ => True) PointwisePublic (pointwiseAcc 4) := by
  apply constantTime_of_check (a' := ⟨15, true⟩)
  decide +kernel

/-- Identical branch and address traces for any two completed `mldsa_pointwise_acc_l5` blocks. -/
theorem pointwise_acc_l5_ct : ConstantTime Rind.AArch64.isa (fun _ => True) PointwisePublic (pointwiseAcc 5) := by
  apply constantTime_of_check (a' := ⟨15, true⟩)
  decide +kernel

/-- Identical branch and address traces for any two completed `mldsa_pointwise_acc_l7` blocks. -/
theorem pointwise_acc_l7_ct : ConstantTime Rind.AArch64.isa (fun _ => True) PointwisePublic (pointwiseAcc 7) := by
  apply constantTime_of_check (a' := ⟨15, true⟩)
  decide +kernel

end rind.aarch64.MlDsaCt
