module
public import Rind.X86_64.Taint
public import RindIsa.X86_64.MlKemCompress
@[expose] public section

open VG Rind.X86_64.MlKemCompress rind.x86_64.taint

namespace rind.x86_64.MlKemCompress

/-- RDX (table), RSI (input), RDI (output). Every memory byte may differ. -/
def Public := Agree [] ⟨0xc4, false, false, 0⟩

/-- 4-bit compression has the same branch and address trace for all coefficients. -/
theorem d4_constant_time : ConstantTime Rind.X86_64.isa (fun _ => True) Public d4 := by
  apply constantTime_of_check (a' := ⟨0xc5, false, false, 0⟩)
  decide +kernel

/-- 5-bit compression has the same branch and address trace for all coefficients. -/
theorem d5_constant_time : ConstantTime Rind.X86_64.isa (fun _ => True) Public d5 := by
  apply constantTime_of_check (a' := ⟨0xc5, false, false, 0⟩)
  decide +kernel

/-- 10-bit compression has the same branch and address trace for all coefficients. -/
theorem d10_constant_time : ConstantTime Rind.X86_64.isa (fun _ => True) Public d10 := by
  apply constantTime_of_check (a' := ⟨0xc5, false, false, 0⟩)
  decide +kernel

/-- 11-bit compression has the same branch and address trace for all coefficients. -/
theorem d11_constant_time : ConstantTime Rind.X86_64.isa (fun _ => True) Public d11 := by
  apply constantTime_of_check (a' := ⟨0xc5, false, false, 0⟩)
  decide +kernel

end rind.x86_64.MlKemCompress
