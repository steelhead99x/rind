module
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.MlKemCompress
@[expose] public section

open VG Rind.AArch64.MlKemCompress rind.aarch64.taint

namespace rind.aarch64.MlKemCompress

/-- X0 (output), X1 (input) and SP. Every memory byte may differ. -/
def Public := Agree [] ⟨0x3, false⟩

/-- The 5-bit routine also takes a table pointer in X2. -/
def PublicTable := Agree [] ⟨0x7, false⟩

/-- 4-bit compression has the same branch and address trace for all coefficients. -/
theorem d4_constant_time : ConstantTime Rind.AArch64.isa (fun _ => True) Public d4 := by
  apply constantTime_of_check (a' := ⟨0xf, true⟩)
  decide +kernel

/-- 5-bit compression has the same branch and address trace for all coefficients. -/
theorem d5_constant_time : ConstantTime Rind.AArch64.isa (fun _ => True) PublicTable d5 := by
  apply constantTime_of_check (a' := ⟨0xf, true⟩)
  decide +kernel

/-- 10-bit compression has the same branch and address trace for all coefficients. -/
theorem d10_constant_time : ConstantTime Rind.AArch64.isa (fun _ => True) Public d10 := by
  apply constantTime_of_check (a' := ⟨0x1b, false⟩)
  decide +kernel

/-- 11-bit compression has the same branch and address trace for all coefficients. -/
theorem d11_constant_time : ConstantTime Rind.AArch64.isa (fun _ => True) Public d11 := by
  apply constantTime_of_check (a' := ⟨0xb, false⟩)
  decide +kernel

end rind.aarch64.MlKemCompress
