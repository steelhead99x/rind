module
public import Rind.X86_64.Taint
public import RindIsa.X86_64.MlDsa
@[expose] public section

open VG Rind.X86_64.MlDsa rind.x86_64.taint

namespace rind.x86_64.MlDsaCt

/-! Only the pointer arguments are public. Neither memory nor the
initial loop counter need agree. In particular the two read-only inputs
may overlap, as the Rust wrappers' shared borrows permit. -/

/-- rdi points to the polynomial and rsi to qdata. -/
def TransformPublic := Agree [] ⟨0xc0, false, false, 0⟩

/-- Only rdi, the polynomial pointer. -/
def ReducePublic := Agree [] ⟨0x80, false, false, 0⟩

/-- rdi points to the output, rsi and rdx to the inputs and rcx to qdata. -/
def PointwisePublic := Agree [] ⟨0xc6, false, false, 0⟩

/-- Identical branch and address traces for any two completed `mldsa_ntt` blocks. -/
theorem ntt_ct : ConstantTime Rind.X86_64.isa (fun _ => True) TransformPublic ntt := by
  apply constantTime_of_check (a' := ⟨0xc0, false, false, 0⟩)
  decide +kernel

/-- Identical branch and address traces for any two completed `mldsa_intt` blocks. -/
theorem intt_ct : ConstantTime Rind.X86_64.isa (fun _ => True) TransformPublic intt := by
  apply constantTime_of_check (a' := ⟨0xc0, false, false, 0⟩)
  decide +kernel

/-- Identical branch and address traces for any two completed `mldsa_reduce` blocks. -/
theorem reduce_ct : ConstantTime Rind.X86_64.isa (fun _ => True) ReducePublic reduce := by
  apply constantTime_of_check (a' := ⟨0x81, false, false, 0⟩)
  decide +kernel

/-- Identical branch and address traces for any two completed `mldsa_pointwise` blocks. -/
theorem pointwise_ct : ConstantTime Rind.X86_64.isa (fun _ => True) PointwisePublic pointwise := by
  apply constantTime_of_check (a' := ⟨0xc7, true, true, 0⟩)
  decide +kernel

/-- Identical branch and address traces for any two completed `mldsa_pointwise_acc_l4` blocks. -/
theorem pointwise_acc_l4_ct : ConstantTime Rind.X86_64.isa (fun _ => True) PointwisePublic (pointwiseAcc 4) := by
  apply constantTime_of_check (a' := ⟨0xc7, true, true, 0⟩)
  decide +kernel

/-- Identical branch and address traces for any two completed `mldsa_pointwise_acc_l5` blocks. -/
theorem pointwise_acc_l5_ct : ConstantTime Rind.X86_64.isa (fun _ => True) PointwisePublic (pointwiseAcc 5) := by
  apply constantTime_of_check (a' := ⟨0xc7, true, true, 0⟩)
  decide +kernel

/-- Identical branch and address traces for any two completed `mldsa_pointwise_acc_l7` blocks. -/
theorem pointwise_acc_l7_ct : ConstantTime Rind.X86_64.isa (fun _ => True) PointwisePublic (pointwiseAcc 7) := by
  apply constantTime_of_check (a' := ⟨0xc7, true, true, 0⟩)
  decide +kernel

end rind.x86_64.MlDsaCt
