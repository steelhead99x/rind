module
public import Rind.Portable.Funs
public import Rind.Portable.MlKem.Types
-- The guard unfolds the trait default's unexposed body.
import all Aeneas.Std.Core.Cmp
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.portable.mlkem

/-! The parent translation supplies SHA-3, the entry guard and compares.
Only drops use the opaque wipes. No API proof observes them. -/

opaque low.generic.zeroise.zeroise {T : Type _} (inst : low.generic.zeroise.Zeroable T) :
  Slice T → Result (Slice T)

opaque low.generic.zeroise.zeroise_value {T : Type} (inst : low.generic.zeroise.Zeroable T) :
  T → Result T

/-- Aeneas's explicit slice inequality is the target dictionary's default.
    `admin/prove` checks the explicit field's text before dropping it. -/
private theorem slice_ne_uses_default {T U : Type _} (elem : core.cmp.PartialEq T U) :
    let inst := rind.portable.Slice.Insts.CoreCmpPartialEqSlice elem
    inst.ne = core.cmp.PartialEq.ne.trait_default inst := rfl

/-- `sha3::SHAKE_PAD_BYTE`, the target's. -/
@[global_simps] def mid.sha3.SHAKE_PAD_BYTE : Result Std.U8 :=
  ok rind.portable.mid.sha3.SHAKE_PAD_BYTE

/-- Reading it gives the target's byte. -/
@[step] theorem mid.sha3.SHAKE_PAD_BYTE.spec :
    mid.sha3.SHAKE_PAD_BYTE ⦃ b => b = rind.portable.mid.sha3.SHAKE_PAD_BYTE ⦄ := by
  unfold mid.sha3.SHAKE_PAD_BYTE
  exact (WP.spec_ok _).2 rfl

end rind.portable.mlkem
