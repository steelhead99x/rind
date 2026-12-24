module
public import Rind.X86_64.Sha2Interleave
import Rind.X86_64.Mxcsr
@[expose] public section

/-! # The SHA-2 programs never load MXCSR -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

theorem control_unchanged {p : Path} {s u : S} {t : List Leak} (e : Exec I (prog p) s t u) :
    u.vg.mxcsr = s.vg.mxcsr := by
  apply mxcsr.kept _ _ e <;> cases p <;> decide +kernel

end rind.x86_64.sha2asm
