module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.AsmLayout
public import Rind.Aarch64.SailCallLayout
public import Rind.Argon2.Types
public import RindIsa.AArch64.Argon2
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

open VG VG.AArch64 Rind.AArch64.Argon2 rind.aarch64.asm
open rind.argon2.low.generic.argon2
namespace rind.aarch64.argon2

def top (sha : Bool) (s : S) := if sha then s.vg.sp else s.vg.sp - 80
def base (sha : Bool) (s : S) := top sha s - 2048

def bytes (m : Mem) (p : Addr) (b : Argon2Block) :=
  ∀ i < 128, m.read (p + BitVec.ofNat 64 (8*i)) 8 = b.val[i]!.bv

/-- The two immutable inputs may alias. Set does not require initialized output. -/
structure Layout (sha : Bool) (x y : Argon2Block) (out : Option Argon2Block) (s : S) : Prop where
  left : bytes s.vg.mem (s.vg.gpr .x1) x
  right : bytes s.vg.mem (s.vg.gpr .x2) y
  dst : ∀ b, out = some b → bytes s.vg.mem (s.vg.gpr .x0) b
  mode : s.vg.gpr .x3 = if out.isSome then 1 else 0
  inputs : ∀ r ∈ [Reg.x1, .x2], InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr r) 1024
  output : InRegions s.vg.wr (s.vg.gpr .x0) 1024
  stack : InRegions s.vg.wr (base sha s) (if sha then 2048 else 2128)
  separate : ∀ r ∈ [Reg.x0, .x1, .x2],
    Region.Disjoint ⟨base sha s, if sha then 2048 else 2128⟩ ⟨s.vg.gpr r,1024⟩
  align : s.vg.sp.toNat % 16 = 0

opaque compress (sha : Bool) (x y : Argon2Block) (out : Option Argon2Block) :
  Aeneas.Std.Result Argon2Block

def invocation (sha : Bool) (x y : Argon2Block) (out : Option Argon2Block) :
    ArmPilot.Routine.SailCall Argon2Block where
  rust := compress sha x y out
  code := prog sha
  entry := Layout sha x y out
  frame := fun s t => abiPreserved s.vg t.vg ∧ t.x29 = s.x29 ∧
    abi.Outside [⟨base sha s, if sha then 2048 else 2128⟩, ⟨s.vg.gpr .x0,1024⟩] s.vg.mem t.vg.mem
  output := fun s t r => bytes t.vg.mem (s.vg.gpr .x0) r

end rind.aarch64.argon2
