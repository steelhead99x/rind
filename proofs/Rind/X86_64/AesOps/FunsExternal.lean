module
public import Rind.X86_64.Funs
public import Rind.X86_64.AesOps.KeyBits
public import Rind.X86_64.AesOps.Types
public import Rind.X86_64.AesModesCpu
public import Rind.X86_64.Simd
public import Rind.X86_64.VpaesModel
@[expose] public section
open Aeneas Aeneas.Std Result
open rind.vale
set_option linter.dupNamespace false

namespace rind.x86_64

/-- aws-lc's AES-NI CTR32 routine on whole blocks; `Rind.X86_64.AesModesLow`
restates its HOL Light theorem. -/
opaque low.x86_64.aes_ctr.hw_ctr32
  : low.x86_64.aes.HwKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

def vgCtrRounds : low.x86_64.aes.HwKey → Nat
  | .Aes128 _ => 10
  | .Aes192 _ => 12
  | .Aes256 _ => 14

/-- Read a stored AES or GHASH block in x86 lane order. -/
def decodeKeyBlock (block : Std.Array U8 16#usize) : Quad32 :=
  leBytesToQuad32 (block.val.map U8.bv)

def vgSchedule : low.x86_64.aes.HwKey → List (BitVec 128)
  | .Aes128 k => k.round_keys.val.map decodeKeyBlock
  | .Aes192 k => k.round_keys.val.map decodeKeyBlock
  | .Aes256 k => k.round_keys.val.map decodeKeyBlock

opaque low.x86_64.aes_ctr.vgRun
  : List (BitVec 128) → Nat → low.x86_64.cpu.HaveVaesForVgAesCtr → Std.Array Std.U8 16#usize →
    Slice (Std.Array Std.U8 16#usize) → Result (Slice (Std.Array Std.U8 16#usize))

/-- The quoted schedule selection in VgAesCtr. The counter is a local copy. -/
def low.x86_64.aes_ctr.vg_ctr128 (k : low.x86_64.aes.HwKey) :=
  low.x86_64.aes_ctr.vgRun (vgSchedule k) (vgCtrRounds k)

end rind.x86_64
