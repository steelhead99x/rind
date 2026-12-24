module

public import VerifiedGarbage.Impl.Ed25519.X86_64.FieldMemory
public import VerifiedGarbage.Impl.Ed25519.X86_64.PointPowers

/-! Descend through checkpoint batches with a public counter in scratch. -/

@[expose] public section

namespace VG.Impl.Ed25519.X86_64

open VG.X86_64
open VG.Impl.X25519.X86_64 (sc)

/-- Decrement the remaining batch count, retaining it across table generation. -/
def batchBegin : List Instr :=
  [.mov .rbx (.mem (sc 56)), .alu .sub .rbx (.imm 1), .store (sc 56) .rbx]

def batchTest : List Instr := [.mov .rbx (.mem (sc 56)), .alu .test .rbx (.reg .rbx)]

def mulCounterInit (count : Nat) : List Instr :=
  [.movImm64 .rax (BitVec.ofNat 64 count), .store (sc 56) .rax]

end VG.Impl.Ed25519.X86_64
