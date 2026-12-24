module
public import Rind.Armv7.Funs
public import Rind.Armv7.ChaCha20.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.armv7.chacha20

/-- Two equal input pointers multiply a lane by itself into a separate output. -/
opaque low.arm.poly1305_arm.square (out x : low.arm.poly1305_arm.Fe1305x2) :
  Result low.arm.poly1305_arm.Fe1305x2

/-- The in-place call aliases the accumulator with the first input. -/
opaque low.arm.poly1305_arm.addmulmod (h y c : low.arm.poly1305_arm.Fe1305x2) :
  Result low.arm.poly1305_arm.Fe1305x2

/-- The assembly call returns the bytes it left and the updated accumulator. -/
opaque low.arm.poly1305_arm.neon2_blocks (h : low.arm.poly1305_arm.Fe1305x2)
    (precomp : Array low.arm.poly1305_arm.Fe1305x2 2#usize) (input : Slice U8) (len : Usize) :
  Result (Usize × low.arm.poly1305_arm.Fe1305x2)

/-- The last addition of the sealer's 26-bit Poly1305, whose loop zips a
mutable iterator, which Aeneas does not translate. No proof reads it. -/
opaque low.generic.poly1305_32.add_s_wide (words s : Array U32 4#usize) :
  Result (Array U8 16#usize)

/-! The in-place integer and NEON assembly calls in `chacha-armv4`. -/

opaque low.arm.chacha_armv4.cipher_nohw
  : Array U32 16#usize → Slice U8 → Result (Slice U8)

opaque low.arm.chacha_armv4.cipher_neon
  : low.arm.cpu.HaveNeon → Array U32 16#usize → Slice U8 → Result (Slice U8)

end rind.armv7.chacha20
