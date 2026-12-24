module
public import Rind.CallDesc
public import Rind.X86_64.AsmLayout
@[expose] public section

/-!
# How Rust calls x86_64 assembly

**Trusted.** A `CallDesc` lists what one Rust call passes, may change and
returns. This file and `Rind.CallDesc` say what that means for the machine:
`Entry` holds when the routine starts, Rust relies on `Frame` once it ends, and
`Operands.Returned` is how Rust reads the result. A call is a System V function
or an inline block, whose operands and clobbers name their registers.

`admin/assembly-wrapper-bindings` writes each description from the Rust.
`Rind.X86_64.SysVProof` proves that every description has an entry state and a
result, so no rule over them is vacuous (https://github.com/kixel-ai/rind/issues/2552).
-/

open Aeneas.Std VG VG.X86_64
namespace rind.x86_64.sysv
open abi
open asm (S I)

/-- One call of a Rust function. -/
structure CallDesc (α : Type) [Layout α] extends Operands Reg α where
  /-- Whether it may change `zmm0`–`zmm15`. -/
  low : Bool := false
  /-- Whether it may change `zmm16`–`zmm31`. -/
  high : Bool := false
  /-- Whether it may change `k1`–`k7`. -/
  masks : Bool := false
  rsp : ∀ a ∈ args, a.1 ≠ .rsp := by simp

/-- The registers a System V function may change. -/
def volatile : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

variable {α : Type} [Layout α] (d : CallDesc α)

/-- `rd` and `wr` let the code access exactly its buffers and, by moving
`rsp`, its stack. -/
structure Entry (s : S) : Prop extends d.Passed s.vg.gpr (s.vg.gpr .rsp) s.vg.mem where
  stack : s.lo.toNat + d.stack ≤ (s.vg.gpr .rsp).toNat
  rd : s.vg.rd = refs d.args s.vg.gpr
  wr : s.vg.wr = (if d.stack = 0 then [] else [⟨s.vg.gpr .rsp, 0⟩]) ++ refMuts d.args s.vg.gpr

structure Frame (s u : S) : Prop where
  gpr : ∀ r ∉ d.clobbers, u.vg.gpr r = s.vg.gpr r
  low : d.low = false → (u.vg.xmm, u.vg.ymmHi, u.vg.zmmHi) = (s.vg.xmm, s.vg.ymmHi, s.vg.zmmHi)
  high : d.high = false → (u.vg.ymmH, u.vg.zmmHiH) = (s.vg.ymmH, s.vg.zmmHiH)
  masks : d.masks = false → u.k = s.k
  mxcsr : u.vg.mxcsr = s.vg.mxcsr
  mem : Outside (d.owned s.vg.gpr (s.vg.gpr .rsp)) s.vg.mem u.vg.mem

/-- Rust's `rust` runs `code` as described. -/
def CallDesc.call (rust : Result α) (code : Prog I) (d : CallDesc α) : Call I α :=
  ⟨rust, code, Entry d, Frame d, fun s u => d.Returned s.vg.gpr u.vg.mem⟩

/-- `CallDesc.call` for code that writes no buffer and returns `reg`. This says
only whether the result is zero: Lean allows a 32-bit `usize`, which cannot
equal every register. -/
def CallDesc.usize (rust : Result Usize) (code : Prog I) (reg : Reg) (d : CallDesc Unit) : Call I Usize :=
  ⟨rust, code, Entry d, Frame d, fun _ u r => r.val = 0 ↔ u.vg.gpr reg = 0⟩

end rind.x86_64.sysv
