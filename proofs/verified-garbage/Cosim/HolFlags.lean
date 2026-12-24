import Cosim.X86_64
import RindIsa.X86_64

namespace Cosim.HolFlags

open VG.X86_64
open Cosim.X86_64 (regs)

private abbrev Insn := Rind.X86_64.Instr

-- The names identify forms shared with the pinned upstream HOL decoder.
-- Width is the GPR operand width, or 0 for operandless instructions.
private def forms : List (String × Nat × Nat × Insn) := Id.run do
  let d := Reg.rax
  let r := Reg.rbx
  let src := Src.reg r
  let mut forms := []
  for (name, op) in [("ADD", AluOp.add), ("ADC", .adc), ("SUB", .sub), ("SBB", .sbb),
      ("AND", .and), ("OR", .or), ("XOR", .xor), ("CMP", .cmp), ("TEST", .test)] do
    forms := forms ++ [(name, 32, 0, .vg (.alu32 op d src)), (name, 64, 0, .vg (.alu op d src))]
  for (name, op) in [("ROR", ShiftOp.ror), ("SHR", .shr), ("SHL", .shl)] do
    for n in [0, 1, 2] do
      forms := forms ++ [(name, 32, n, .vg (.shift32 op d n)), (name, 64, n, .vg (.shift op d n))]
  for n in [0, 1, 2] do
    forms := forms ++ [
      ("SHL", 64, n, .vg (.shiftCl .shl d)), ("SHR", 64, n, .vg (.shiftCl .shr d)),
      ("SAR", 64, n, .vg (.shiftCl .sar d)), ("SAR", 64, n, .sar d n),
      ("ROL", 64, n, .rol d n), ("ROL", 32, n, .rol32 d n), ("SHLD", 64, n, .vg (.shld d r n)),
      ("SHRD", 64, n, .shrd d r n), ("SHRD", 32, n, .shrd32Self d n)]
  for cc in [Cond.e, .ne, .b, .ae] do
    forms := forms ++ [("CMOV", 64, 0, .vg (.cmov cc d src))]
  for cc in [Rind.X86_64.Cond.a, .be, .g, .ge, .l, .le] do
    forms := forms ++ [("CMOV", 64, 0, .cmov cc d r)]
  return forms ++ [
    ("MOV", 32, 0, .vg (.mov32 d src)), ("MOV", 64, 0, .vg (.mov d src)),
    ("MOV", 64, 0, .vg (.movImm64 d 0x0123456789abcdef)), ("MOVZX", 32, 0, .movzx8Reg d r),
    ("BT", 64, 0, .bt d 0), ("POPCNT", 64, 0, .vg (.popcnt d r)),
    ("BSWAP", 32, 0, .vg (.bswap32 d)), ("BSWAP", 64, 0, .vg (.bswap d)),
    ("BTR", 64, 0, .vg (.btr d 0)), ("ADCX", 64, 0, .vg (.adcx d src)),
    ("ADOX", 64, 0, .vg (.adox d src)), ("MUL2", 64, 0, .vg (.mul r)),
    ("MULX4", 64, 0, .vg (.mulx .r8 d src)), ("IMUL", 64, 0, .vg (.imul d r)),
    ("IMUL3", 64, 0, .vg (.imul3 d r 2)), ("DEC", 32, 0, .dec32 d),
    ("DEC", 64, 0, .dec d), ("INC", 64, 0, .inc d), ("NEG", 64, 0, .neg d),
    ("NOT", 64, 0, .notReg d), ("XCHG", 64, 0, .xchg d r),
    ("STC", 0, 0, .stc), ("CMC", 0, 0, .cmc), ("ENDBR64", 0, 0, .endbr64)]

private def state (a b count flags : Nat) : Rind.X86_64.State :=
  let bit := flags.testBit
  { lo := 0
    vg := { gpr := fun r => BitVec.ofNat 64 (match r with
              | .rax => a | .rbx => b | .rcx => count | .rdx => a | _ => r.idx + 16)
            cf := some (bit 0), zf := some (bit 1), sf := some (bit 2), of := some (bit 3)
            mem := fun _ => 0, rd := [], wr := [] } }

private def gprs (s : State) : String :=
  " ".intercalate (regs.map fun r => toString (s.gpr r).toNat)

/-- Write fixed register-only cases for the independent HOL Light job. -/
def write (path : String) : IO Unit := do
  let mut lines := #[]
  let mut faults := 0
  -- Each form sees zero, a small product, signed overflow and unsigned
  -- overflow. For 32-bit forms, the last input also tests upper-half clearing.
  for (name, width, count, instr) in forms do
    let sign := 2 ^ (max 32 width - 1)
    for (a, b, flags) in [(0, 0, 0), (1, 2, 5), (sign - 1, sign - 1, 10), (2^64 - 1, 2, 15)] do
      let before := state a b count flags
      let some after := Rind.X86_64.exec instr before | faults := faults + 1; continue
      let some code := instr.encode 0 | throw (IO.userError s!"cannot encode {name}/{width}")
      let (mask, values) := ([after.vg.cf, after.vg.zf, after.vg.sf, after.vg.of].zipIdx).foldl
        (fun (mask, values) (flag, idx) =>
          match flag with
          | none => (mask, values)
          | some b => (mask + 2^idx, values + if b then 2^idx else 0)) (0, 0)
      let bytes := " ".intercalate (code.map toString)
      lines := lines.push s!"{name}\t{width}\t{bytes}\t{gprs before.vg}\t{flags}\t{gprs after.vg}\t{mask}\t{values}"
  IO.FS.writeFile path ("\n".intercalate lines.toList ++ "\n")
  IO.eprintln s!"vg-cosim: {lines.size} HOL cases, {faults} model faults"

end Cosim.HolFlags
