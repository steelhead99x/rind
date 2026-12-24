module
import all ArmPilot.Scope
public import Rind.Aarch64.PointSelectAsm
public import Rind.Aarch64.SailCall
@[expose] public section

/-! # P-521's comb row select on Arm's Sail model, from the loaded words through RET -/

open ArmPilot.Routine Rind.AArch64.PointSelect
namespace rind.aarch64.pointSelect

/-- The select, for any index and table. The output and table addresses are
public. The index and every byte of the table are secret, so no fetched PC or
data address depends on them. -/
theorem sail : SailContract prog Pub (fun _ : Unit => Pre) fun _ => Post :=
  sailContract (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => correct)
    (fun _ _ _ post => post.frame.gpr .x30 (by decide)) constant_time

end rind.aarch64.pointSelect
