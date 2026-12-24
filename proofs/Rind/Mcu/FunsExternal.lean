module
public import Aeneas
public import Rind.Mcu.DerLink
public import Rind.Mcu.Compare
public import Rind.Hide
public import Rind.Mcu.WordCast
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The functions the translation for 32-bit microcontrollers leaves opaque,
beside the compares `Rind.Mcu.Compare` models and Poly1305's word cast
`Rind.Mcu.WordCast` models. No proof assumes anything about them beyond
what each theorem takes as a hypothesis.
-/

namespace rind.mcu

/-- The empty assembly passes its input register through unchanged. -/
abbrev low.generic.hide.hide := rind.hide

/-- `low::ct::opaque_u64`, the value barrier `low::ct::opaque` runs: an empty
inline assembly block, or `core::hint::black_box` where rind has none, that
hides its operand from the compiler and returns it unchanged, so the identity
here. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

/-! The entry guard, which reads no input. The values here only let
`Rind.SpecTest.McuCheck` run the models; no proof can see an `opaque`'s. -/

opaque low.entry.Entry.new_secret : Result low.entry.Entry := ok {}
opaque low.entry.Entry.new_public : Result low.entry.Entry := ok {}

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit := ok ()

/-- The wipe in Poly1305's drop. Aeneas ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T

/-! SHA-3, whose sponge this translation leaves out. -/

opaque mid.sha3.Sha3Context.new
  (R : Std.Usize) (OUT : Std.Usize) : Result (mid.sha3.Sha3Context R OUT)

opaque mid.sha3.Sha3Context.update {R : Std.Usize} {OUT : Std.Usize}
  : mid.sha3.Sha3Context R OUT → Slice Std.U8 → Result (mid.sha3.Sha3Context R OUT)

opaque mid.sha3.Sha3Context.finish {R : Std.Usize} {OUT : Std.Usize}
  : mid.sha3.Sha3Context R OUT → Result (Array Std.U8 OUT)

end rind.mcu
