import VerifiedGarbage.TCB.X86_64.Isa

/-!
# Applying `admin/avx-ifma/convert.py`'s plan to VG's code

The converter re-encodes pyca/verified-garbage's (VG's) EVEX instructions on
`ymm` registers as their VEX forms. An EVEX instruction of VG's model
(`EOp`) becomes the VEX instruction of the model that computes the same
(`VOp`), on `ymm0`–`ymm15`; where it names one of `ymm16`–`ymm31`, which
only EVEX can, the plan's step for it gives the register of `ymm0`–`ymm15`
that holds it there, and the registers the converter saves to the stack
around the range it holds it in. `AvxIfma.Progs` applies the plan
(`Plan.lean`, which the converter writes) to the one loop that has one; the
proofs check the result, not this.
-/

namespace AvxIfma

open VG VG.X86_64

/-- One instruction of a loop's body the plan changes: its index, the
registers `ymm16`–`ymm31` it names (by their index from 16) and the register
of `ymm0`–`ymm15` it names in their place, the registers saved before it and
restored after it, each with its slot's offset from the stack pointer. -/
structure Step where
  idx : Nat
  ren : List (Nat × Nat)
  save : List (Nat × Nat)
  restore : List (Nat × Nat)

/-- `xmm i` (`ymm i`), for `i` below 16. -/
def xr : Nat → XReg
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3
  | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6 | 7 => .xmm7
  | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11
  | 12 => .xmm12 | 13 => .xmm13 | 14 => .xmm14 | _ => .xmm15

/-- The index of `xmm16`–`xmm31`, from 16. -/
def hnum : HReg → Nat
  | .xmm16 => 0 | .xmm17 => 1 | .xmm18 => 2 | .xmm19 => 3 | .xmm20 => 4 | .xmm21 => 5
  | .xmm22 => 6 | .xmm23 => 7 | .xmm24 => 8 | .xmm25 => 9 | .xmm26 => 10 | .xmm27 => 11
  | .xmm28 => 12 | .xmm29 => 13 | .xmm30 => 14 | .xmm31 => 15

/-- The register of `ymm0`–`ymm15` a step names in place of `r` (`xmm0` for a
register of `ymm16`–`ymm31` it does not rename, which the proofs refuse). -/
def place (ren : List (Nat × Nat)) : VReg → XReg
  | .lo r => r
  | .hi h => xr ((ren.lookup (hnum h)).getD 0)

/-- `[rsp + off]`. -/
def slot (off : Nat) : MemOp := { base := .rsp, disp := (off : Int) }

/-- The VEX instruction for an EVEX one, its registers placed by `ren`;
any other instruction as it is. -/
def vexOf (ren : List (Nat × Nat)) : Instr → Instr
  | .eop (.bin op d a b) =>
    let op' : VBinOp := match op with
      | .vpaddq => .vpaddq | .vpsubq => .vpsubq | .vpxorq => .vpxor | .vpandq => .vpand
      | .vporq => .vpor
    .vop (.vbin op' .l256 (place ren d) (place ren a) (place ren b))
  | .eop (.shift op d a n) => .vop (.vshift op.sse .l256 (place ren d) (place ren a) n)
  | .eop (.vpmadd52 false d a b) => .vop (.vpmadd52luq .l256 (place ren d) (place ren a) (place ren b))
  | .eop (.vpmadd52 true d a b) => .vop (.vpmadd52huq .l256 (place ren d) (place ren a) (place ren b))
  | i => i

/-- A loop body with the plan's steps applied: each instruction re-encoded
(`vexOf`), with its step's saves before it and restores after it. -/
def applyPlan (plan : List Step) (body : List Instr) : List Instr :=
  (body.zipIdx).flatMap fun (i, k) =>
    match plan.find? (·.idx == k) with
    | none => [vexOf [] i]
    | some st =>
      st.save.map (fun (p, off) => .vmovdquStore .l256 (slot off) (xr p)) ++ [vexOf st.ren i] ++
        st.restore.map (fun (p, off) => .vmovdquLoad .l256 (xr p) (slot off))

end AvxIfma
