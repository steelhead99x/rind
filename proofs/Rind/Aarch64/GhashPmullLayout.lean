module
public import Rind.Aarch64.GhashNeonLayout
public import RindIsa.AArch64.GhashPmull
@[expose] public section

/-! Entry condition of PMULL GHASH's key setup, which the ABI's closed call
table imports without the execution proofs. -/

open VG VG.AArch64 rind.aarch64.asm

namespace rind.aarch64.ghashPmull

/-- The key is readable and the table writable. The two may overlap. -/
def InitPre (s : S) : Prop :=
  InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 16 ∧ InRegions s.vg.wr (s.vg.gpr .x0) 192

end rind.aarch64.ghashPmull
