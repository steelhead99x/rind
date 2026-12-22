module
public import Rind.Aarch64.BnMontSailLayout
public import Rind.Aarch64.RindPlacement
import all ArmPilot.Scope

/-! Placement of the entire aws-lc graph, including the shared loop entries.
Offsets are word indices in the same flat image checked against assembly. -/

@[expose] public section
namespace ArmPilot.Routine.Mont
open VG Rind.AArch64 Rind.AArch64.BnMulMont

def exitAt (n : Nat) : Exit → Bool
  | .ret => decide (site object n = some (AArch64.retWord, none))
  | .go l => decide (l.pc = n) || edgeAt object n l.pc
  | .branch c t f => decide (f.pc = n+1) && testAt object c n t.pc

def checked (l : Label) : Bool :=
  let (is, e) := piece l
  is.all supportedWord && decide (blockEnd object is l.pc = some (l.pc + is.length)) && exitAt (l.pc + is.length) e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem all_checked : order.all checked := by decide +kernel

end ArmPilot.Routine.Mont
