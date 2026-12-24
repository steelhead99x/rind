module
public import Rind.CallDesc
public import Rind.Aarch64.AsmLayout
public import Rind.Aarch64.SailCallLayout
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

/-!
# How Rust calls aarch64 assembly

**Trusted.** A `CallDesc` lists what one Rust call passes, may change and
returns. This file and `Rind.CallDesc` say what that means for the machine:
`Entry` holds when the routine starts, Rust relies on `Frame` once it ends, and
`Operands.Returned` is how Rust reads the result. A call is an AAPCS64 function
or an inline block, whose operands and clobbers name their registers.

`admin/assembly-wrapper-bindings` writes each description from the Rust.
`Rind.Aarch64.Aapcs64Proof` proves that every description has an entry state, a
machine loaded with its code and a result, so no rule over them is vacuous
(https://github.com/kixel-ai/rind/issues/2552).
-/

open Aeneas.Std VG VG.AArch64
namespace rind.aarch64.aapcs64
open abi
open asm (S I)

/-- One call of a Rust function, whose code uses no stack. -/
structure CallDesc (α : Type) [Layout α] extends Operands Reg α where
  /-- The vector registers the code may change: `volatileV` for a function. -/
  vectors : List VReg
  noStack : stack = 0 := by rfl

/-- The general registers an AAPCS64 function may change. The model has no
`x18`, so no code changes it, and a function must also keep its link, `x30`. -/
def volatile : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14,
  .x15, .x16, .x17]

/-- The vector registers an AAPCS64 function may change. `Frame.low` keeps half of `v8`–`v15`. -/
def volatileV : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14,
  .v15, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31]

variable {α : Type} [Layout α] (d : CallDesc α)

/-- `rd` and `wr` let the code access exactly its buffers. No proof may assume
that `sp` is aligned or that it leaves any room. -/
structure Entry (s : S) : Prop extends d.Passed s.vg.gpr s.vg.sp s.vg.mem where
  rd : s.vg.rd = refs d.args s.vg.gpr
  wr : s.vg.wr = refMuts d.args s.vg.gpr

/-- The model also lacks FPCR, so no code changes it. -/
structure Frame (s u : S) : Prop where
  gpr : ∀ r ∉ d.clobbers, u.vg.gpr r = s.vg.gpr r
  v : ∀ r ∉ d.vectors, u.vg.v r = s.vg.v r
  low : ∀ r ∈ preservedV, (u.vg.v r).extractLsb' 0 64 = (s.vg.v r).extractLsb' 0 64
  rest : (u.vg.sp, u.x29, u.vg.dit) = (s.vg.sp, s.x29, s.vg.dit)
  mem : Outside (d.owned s.vg.gpr s.vg.sp) s.vg.mem u.vg.mem

/-- A machine can hold the code: it assembles to words that need no linking.
If none could, `SailRun` and `SailBlock` would hold of every state. -/
abbrev Loads (code : ArmPilot.Routine.Object) : Prop :=
  code.emitted.any (fun (ws, rs) => rs.isEmpty && ws.length < 2 ^ 62) = true

/-- Rust's `rust` calls the function `code` as described, on Arm's Sail model from its loaded words through RET. -/
def CallDesc.sail (rust : Result α) (code : Prog I) (d : CallDesc α) (_ : Loads code := by decide +kernel) :
    ArmPilot.Routine.SailCall α :=
  ⟨rust, code, Entry d, Frame d, fun s u => d.Returned s.vg.gpr u.vg.mem⟩

/-- `CallDesc.sail` for an inline block, which has no RET and ends at the word after it. -/
def CallDesc.sailBlock (rust : Result α) (code : Prog I) (d : CallDesc α)
    (_ : Loads (ArmPilot.Routine.inlineObject code) := by decide +kernel) : ArmPilot.Routine.SailBlockCall α :=
  ⟨rust, code, Entry d, Frame d, fun s u => d.Returned s.vg.gpr u.vg.mem⟩

end rind.aarch64.aapcs64
