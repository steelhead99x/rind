module
public import Rind.X86_64.MlKem.AssemblyExternal
-- The guard unfolds the trait default's unexposed body.
import all Aeneas.Std.Core.Cmp
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The functions the x86_64 ML-KEM translation leaves opaque, which it
reaches as the target's translation, `Rind.X86_64.FunsExternal`, and
`Rind.X86_64.MlKem.AssemblyExternal` define them, in the namespace above its
own: SHA-3, the constant-time markers, compare, and wipes, the polynomial
routines and the rejection sampler's table, and pyca/verified-garbage's
ML-KEM-768. Here is
only the SHAKE padding byte, a constant the target reads as a value and this
translation, which leaves it opaque, as a computation. -/

namespace rind.x86_64.mlkem

/-- Aeneas's explicit slice inequality is the target dictionary's default.
    `admin/prove` checks the explicit field's text before dropping it. -/
private theorem slice_ne_uses_default {T U : Type _} (elem : core.cmp.PartialEq T U) :
    let inst := rind.x86_64.Slice.Insts.CoreCmpPartialEqSlice elem
    inst.ne = core.cmp.PartialEq.ne.trait_default inst := rfl

/-- `sha3::SHAKE_PAD_BYTE`, the target's. -/
@[global_simps] def mid.sha3.SHAKE_PAD_BYTE : Result Std.U8 :=
  ok rind.x86_64.mid.sha3.SHAKE_PAD_BYTE

/-- Reading it gives the target's byte. -/
@[step] theorem mid.sha3.SHAKE_PAD_BYTE.spec :
    mid.sha3.SHAKE_PAD_BYTE ⦃ b => b = rind.x86_64.mid.sha3.SHAKE_PAD_BYTE ⦄ := by
  unfold mid.sha3.SHAKE_PAD_BYTE
  exact (WP.spec_ok _).2 rfl

end rind.x86_64.mlkem
