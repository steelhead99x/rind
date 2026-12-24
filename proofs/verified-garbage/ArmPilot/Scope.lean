module
public import RindIsa.AArch64

@[expose] public section
namespace ArmPilot
open VG.AArch64

/-- Straight-line VG instructions, including their RindIsa embedding. -/
def covered : Instr → Bool
  | .addImm .. | .subImm .. | .addSp .. | .add .. | .sub .. | .adds .. | .subs ..
  | .adc .. | .adcs .. | .sbc .. | .sbcs ..
  | .ldr .. | .str .. | .ldrSp .. | .strSp ..
  | .csel .. | .cselc .. | .csneg .. | .ccmp .. | .tst ..
  | .mul .. | .madd .. | .umulh .. | .umull .. | .clz .. | .movk .. | .movz .. | .movn .. | .rev .. | .rev32 ..
  | .logic .. | .logicRor .. | .bicRor .. | .ror .. | .extr ..
  | .ldrb .. | .strb .. | .ldrq .. | .strq .. | .umov ..
  | .vop (.add ..) | .vop (.sub ..) | .vop (.mul ..) | .vop (.mla ..) | .vop (.mls ..)
  | .vop (.not ..) | .vop (.ext ..)
  | .vop (.mov ..) | .vop (.logic ..) | .vop (.bsel ..)
  | .vop (.eor3 ..) | .vop (.bcax ..) | .vop (.rax1 ..) | .vop (.xar ..)
  | .vop (.aese ..) | .vop (.aesd ..) | .vop (.xarS ..)
  | .ldp .. | .stp .. | .stpq ..
  | .vop (.sha1 ..) | .vop (.sha1h ..) | .vop (.sha1su0 ..) | .vop (.sha1su1 ..)
  | .vop (.sha256h ..) | .vop (.sha256h2 ..) | .vop (.sha256su0 ..) | .vop (.sha256su1 ..)
  | .vop (.sha512h ..) | .vop (.sha512h2 ..) | .vop (.sha512su0 ..) | .vop (.sha512su1 ..)
  | .lsl .. | .lsr ..
  | .vop (.movi0 ..) | .vop (.dup ..) | .vop (.ins ..) | .vop (.dupS ..) | .vop (.dupE ..) | .vop (.insE ..)
  | .vop (.cmeq ..) | .vop (.cmp ..) | .vop (.umin ..) | .vop (.addv ..) | .vop (.uaddlv ..)
  | .vop (.shift ..) | .vop (.rev ..) | .vop (.perm ..) | .vop (.tbl ..) | .vop (.tblN ..)
  | .vop (.umull ..) | .vop (.umlal ..) | .vop (.umlalH ..) | .vop (.sqdmulh ..) | .vop (.mulH ..) | .vop (.mulHE ..)
  | .vop (.pmull ..) | .vop (.pmull8 ..) | .vop (.aesmc ..) | .vop (.aesimc ..) => true
  | _ => false

/-- VG runs frame instructions through push and pop, never through exec. -/
def frame : Instr → Bool
  | .push .. | .pop .. | .alloc .. | .free .. => true
  | _ => false

/-- Operand restrictions, independent of instruction encoding or execution. -/
def Legal : Instr → Prop
  | .addImm _ _ _ imm | .subImm _ _ _ imm | .addSp _ imm => imm < 4096
  | .ldr sz _ _ off | .str sz _ _ off | .ldrTbl sz _ _ off .. => off % sz.bytes = 0 ∧ off / sz.bytes < 4096
  | .ldp t u _ off => t ≠ u ∧ off % 8 = 0 ∧ off ≤ 504
  | .stp _ _ _ off => off % 8 = 0 ∧ off ≤ 504
  | .stpq _ _ _ off => off % 16 = 0 ∧ off ≤ 1008
  | .ldrSp _ off | .strSp _ off => off % 8 = 0 ∧ off / 8 < 4096
  | .alloc n | .free n => 0 < n ∧ n < 4096 ∧ n % 16 = 0
  | .ccmp _ _ imm nzcv _ => imm < 32 ∧ nzcv < 16
  | .movk sz _ _ hw | .movz sz _ _ hw | .movn sz _ _ hw => 16 * hw < sz.bits
  | .lsl sz _ _ sh | .lsr sz _ _ sh
  | .logicRor _ sz _ _ _ sh | .bicRor sz _ _ _ sh | .ror sz _ _ sh | .extr sz _ _ _ sh => sh < sz.bits
  | .ldrb _ _ off | .strb _ _ off => off < 4096
  | .ldrq _ _ off | .strq _ _ off | .ldrqTbl _ _ off .. => off % 16 = 0 ∧ off / 16 < 4096
  | .umov sz _ _ i => i * sz.bits < 128
  | .align k => 4 ≤ k ∧ k ≤ 6
  | .vop (.ins a _ i _) | .vop (.dupE a _ _ i) => i < 128 / a.esize
  | .vop (.insE a _ i _ j) => i < 128 / a.esize ∧ j < 128 / a.esize
  | .vop (.dupS _ _ i) => i < 4
  | .vop (.addv a ..) | .vop (.uaddlv a ..) => a ≠ .d2
  -- Only VG's unimported P-521 uses USRA. Reject any import of it
  -- until the Sail slice includes accumulating right shifts.
  | .vop (.shift op a _ _ sh) => op ≠ .usra ∧ op.ok a.esize sh
  | .vop (.tblN _ len ..) => 1 ≤ len ∧ len ≤ 4
  | .vop (.mulHE _ _ _ m i) => m.index < 16 ∧ i < 8
  | .vop (.ext _ _ _ i) => i < 16
  | .vop (.xar _ _ _ imm) => imm < 64
  | .vop (.xarS _ _ rot) => 1 ≤ rot ∧ rot ≤ 32
  | _ => True

instance (i : Instr) : Decidable (Legal i) := by
  unfold Legal
  split <;> infer_instance

/-- RindIsa's own constructors. Embedded VG instructions use covered. -/
def rindCovered : Rind.AArch64.Instr → Bool
  | .movFp | .ldrFp | .cmpImm .. | .cmpReg .. | .addsImm .. | .subsImm .. | .neg .. | .addLsr ..
  | .adcZr .. | .eor8 .. | .cselZr .. | .movReg .. | .mvnZr .. | .lsrv .. | .lslv ..
  | .ldrbReg .. | .ldrbPreDec .. | .strbPostInc .. | .ldrD .. | .ldrQPost .. | .strQPost .. | .umovB .. | .ext8 ..
  | .ldpPost .. | .stpZr .. | .stpFrame
  | .ldpD .. | .ldpDPost .. | .stpD .. | .stpDPre ..
  | .ldpQ .. | .ldpQPost .. | .stpQPost ..
  | .addFromSp .. | .subFromSp .. | .ldrPre .. | .strPost .. | .ldur .. | .stur .. | .stpPost ..
  | .ld1 .. | .st1 .. | .ld1D .. | .st1B8Post .. | .ld2Post .. | .ld4r ..
  | .andImm .. | .moviB .. | .moviZero8 .. | .smulLong .. | .sqrdmulhS ..
  | .bicW .. | .eorLsrW .. | .addLsl .. | .cmpImmW .. | .eorImm .. | .tstBit ..
  | .ldrWPost .. | .ldpW .. | .ldpWPost .. | .stpW ..
  | .ldrFrame .. | .strFrame .. | .ldpFrame .. | .stpFrameAt ..
  | .saveFrame128 | .restoreFrame128 | .restoreFrame16 | .subSp16 | .addSp16
  | .subSp .. | .addSp .. | .ldpSp .. | .stpSp .. | .savePair .. | .restorePair ..
  | .addsLsl .. | .movMask .. | .movn .. | .csetCs .. | .adcZero .. | .csetmCc .. | .cselZeroLeft ..
  | .adcsZr .. | .sbcsZr .. | .sbcZr .. | .sbcsFlags .. | .cmpZr ..
  | .tstLow .. | .nop | .saveFp .. | .loadFp .. | .movSp .. | .subToSp .. | .cmpFp ..
  | .adcsZeroLeft .. | .extrZeroLeft .. | .ldrPost .. | .stpBack .. | .stpZeros ..
  | .stpQ .. | .negW .. | .ldrbSp .. | .ldrSSp .. | .ubfxW .. | .andImmW ..
  | .strQRegShl .. | .ld1S .. | .subhnS ..
  | .csetEq .. | .csetCc .. | .sbcsCmp .. | .sbcsCmpZeroLeft ..
  | .addsZr .. | .addsZeros .. | .subsZeros .. | .mvnReg ..
  | .ldrRegShl .. | .strRegShl .. | .strReg .. | .ldrReg .. | .movZero ..
  | .adcZeroLeft .. | .csetmCs .. | .strZeroRegShl ..
  | .ccmpReg .. | .csetmNe .. | .addsFlags .. | .negs .. => true
  | _ => false

def RindLegal : Rind.AArch64.Instr → Prop
  -- Elf64_Rela stores a signed 64-bit addend. RindIsa uses nonnegative offsets.
  | .adrOffset _ _ off => off < 2^63
  | .ldrbPreDec t n | .strbPostInc t n | .ldrWPost t n | .ldrPost t n _ => t ≠ n
  | .ldrPre t n _ | .strPost t n _ => t ≠ n
  | .ldur .. | .stur .. => True
  | .stpPost t u n _ => t ≠ n ∧ u ≠ n
  | .ldpW t u .. | .ldpFrame t u .. | .ldpSp t u .. | .restorePair t u => t ≠ u
  | .ldpWPost t u n => t ≠ u ∧ t ≠ n ∧ u ≠ n
  | .ldpPost t u n off => t ≠ u ∧ t ≠ n ∧ u ≠ n ∧ off % 8 = 0 ∧ off < 512
  | .stpZr _ off | .stpD _ _ off => off % 8 = 0 ∧ off < 512
  | .ldpD t u off => t ≠ u ∧ off % 8 = 0 ∧ off < 512
  | .ldpDPost t u off => t ≠ u ∧ off % 16 = 0 ∧ off < 512
  | .stpDPre _ _ off => off % 16 = 0 ∧ 0 < off ∧ off ≤ 512
  | .ldpQ t u _ off => t ≠ u ∧ off % 16 = 0 ∧ -1024 ≤ off ∧ off < 1024
  | .ldpQPost t u _ off => t ≠ u ∧ off % 16 = 0 ∧ off < 1024
  | .stpQPost _ _ _ off => off % 16 = 0 ∧ off < 1024
  | .ld1 k .. | .st1 k .. => 1 ≤ k ∧ k ≤ 4
  | .umovB _ _ i => i < 16
  | .andImm _ _ ones rot | .eorImm _ _ ones rot => 0 < ones ∧ ones < 64 ∧ rot < 64
  | .cmpImm _ imm | .addsImm _ _ imm | .subsImm _ _ imm => imm < 4096
  | _ => True

instance (i : Rind.AArch64.Instr) : Decidable (RindLegal i) := by
  unfold RindLegal
  split <;> infer_instance

/-- The ELF CALL26 relocation encodes a signed offset in words. -/
def callWord (off : Int) : Option Nat :=
  if -2^25 ≤ off ∧ off < 2^25 then some (0x94000000 ||| (off % 2^26).toNat) else none

end ArmPilot
