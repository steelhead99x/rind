module

public import VerifiedGarbage.Impl.Ed25519.X86_64.PointTable
public import VerifiedGarbage.Impl.Ed25519.X86_64.Field

/-! Public loops generating exact powers of two of a point. -/

@[expose] public section

namespace VG.Impl.Ed25519.X86_64

open VG.X86_64

def powersNext (count : Nat) : List Instr :=
  [.alu .add .rbx (.imm 1), .movImm64 .rax (BitVec.ofNat 64 count), .alu .cmp .rbx (.reg .rax)]

end VG.Impl.Ed25519.X86_64
