import Rind.X86_64.Kraken.Emit
import Rind.X86_64.Kraken.Leakage
import Rind.X86_64.Kraken.Routines
import RindIsa.Proven
import Cosim.ProgsX86_64Roots
import Cosim.RindX86_64
import AvxIfma.Progs
import Kraken.X64.Parser

/-!
Decode the bytes fed to the RindIsa object checks and require the same
Kraken AST as the proof. GNU objdump supplies instruction boundaries and
AT&T syntax, Kraken's parser resolves operand widths and register numbers.

Then link each routine with a `Grounded` proof and the functions it calls,
and require Kraken's reading of the linked text to be the program that proof
runs.
-/

open Cosim.X86_64 (regs xregs vregs)
open Rind.X86_64.Ground

open Rind.X86_64 in
/-- Lock the physical layouts to the inline assembly bytes that admin/prove
checks in the object. The shared header's JE skips 26 bytes and the final
short JMP returns 32 bytes to the start. -/
example : (layout Compare.bytes 0).map Prod.fst = some [
    0x48, 0x83, 0xfa, 0x00, 0x74, 0x1a, 0x0f, 0xb6, 0x0f, 0x44, 0x0f, 0xb6, 0x06, 0x44, 0x31, 0xc1,
    0x09, 0xc8, 0x48, 0x83, 0xc7, 0x01, 0x48, 0x83, 0xc6, 0x01, 0x48, 0x83, 0xea, 0x01, 0xeb, 0xe0] := by
  decide +kernel

/-- `NOT` and `OR` of memory, byte `CMP` and `SUB`, and the one-off stores and loads. -/
private def oneOffs (base : VG.X86_64.Reg) (m : MemOp) : Array Rind.X86_64.Instr :=
  #[.notMem m, .orMem m base, .orMem m .r9, .cmpByteZero m, .storeImm m 0, .storeImm m 0x7fffffff,
    .storeImm m 0x80000001, .vstoreQ false m .xmm3, .vstoreQ false m .xmm15,
    .vmovdquLoadD32 .xmm4 m, .vmovdquLoadD32 .xmm14 m, .sub8Mem .r10 m] ++
    (if base = .rsp then #[] else #[.sub8Mem base m]) ++
    -- Its encoder takes no index.
    if m.index.isSome then #[] else #[.mulxD32 base .rax m, .mulxD32 .r12 base m]

private def stackMoves : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for r in regs do
    is := is.push (.movRsp r)
    if r != .rsp then is := is ++ #[.push r, .pop r]
    for disp in [0, 8, 127, 128, -128, -129, 2147483647, -2147483648] do
      is := is.push (.leaRsp { base := r, disp })
    is := is.push (.leaRsp { base := r, index := some .r12, disp := 32, scale := 8 })
  for op in [VG.X86_64.AluOp.add, .sub, .and] do
    for v in [0#32, 8, 127, 128, 0x7fffffff, 0x80000000, 0xffffff80, 0xffffffc0, 0xffffffff] do
      is := is.push (.aluRsp op v)
  return is

private def packedReads (m : Rind.X86_64.Mem) : Array Rind.X86_64.Instr :=
  #[.xload .pandn .xmm12 m, .xload .paddd .xmm15 m, .xload .paddw .xmm6 m, .xload .pxor .xmm7 m,
    .xload .por .xmm10 m, .xload .pand .xmm11 m, .xload .pshufb .xmm2 m,
    vbinRead .vpaddd .l128 .xmm1 .xmm8 m, vbinRead .vpaddd .l256 .xmm9 .xmm9 m,
    vbinRead .vpor .l128 .xmm2 .xmm7 m, vbinRead .vpor .l256 .xmm10 .xmm10 m,
    vbinRead .vpand .l128 .xmm3 .xmm8 m, vbinRead .vpand .l256 .xmm11 .xmm11 m,
    vbinRead .vpandn .l128 .xmm4 .xmm9 m, vbinRead .vpandn .l256 .xmm12 .xmm12 m,
    vbinRead .vpshufb .l128 .xmm8 .xmm8 m, vbinRead .vpshufb .l256 .xmm15 .xmm0 m]

private def packedReadsQ (m : Rind.X86_64.Mem) : Array Rind.X86_64.Instr :=
  #[vbinRead .vpaddq .l128 .xmm3 .xmm10 m, vbinRead .vpaddq .l256 .xmm11 .xmm11 m]

private def packedReadsW (m : Rind.X86_64.Mem) : Array Rind.X86_64.Instr :=
  #[vbinRead .vpaddw .l128 .xmm4 .xmm12 m, vbinRead .vpaddw .l256 .xmm13 .xmm13 m]

private def packedReadsXor (m : Rind.X86_64.Mem) : Array Rind.X86_64.Instr :=
  #[vbinRead .vpxor .l128 .xmm5 .xmm14 m, vbinRead .vpxor .l256 .xmm15 .xmm15 m]

private def vexOps : List VG.X86_64.VBinOp :=
  [.vpaddd, .vpaddq, .vpaddw, .vpxor, .vpor, .vpand, .vpandn, .vpshufb,
    .vpunpckldq, .vpunpckhdq, .vpunpcklqdq, .vpunpckhqdq, .vpunpcklwd, .vpunpckhwd]
private def zOps : List VG.X86_64.ZBinOp :=
  [.vpaddd, .vpaddq, .vpaddw, .vpshufb, .vpunpckldq, .vpunpckhdq, .vpunpcklqdq, .vpunpckhqdq]
private def sseOps : List VG.X86_64.XBinOp :=
  [.movdqa, .paddd, .paddq, .paddw, .pxor, .por, .pand, .pandn, .pshufb, .sha256msg1, .sha256msg2,
    .punpckldq, .punpckhdq, .punpcklqdq, .punpckhqdq, .punpcklwd, .punpckhwd]
private def vexShifts : List VG.X86_64.XShiftOp := [.pslld, .psrld, .psllq, .psrlq, .psllw, .psrlw]

/-- Scalar register forms, with every shift count. -/
private def scalars : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in regs do
    for n in [1:64] do
      is := is ++ #[.sar d n, .vg (.shld d .r9 n), .vg (.shld .rcx d n)]
      if d != .rsp then is := is.push (.rol d n)
      if d != .rsp && n < 32 then is := is.push (.rol32 d n)
      if n < 32 then is := is.push (.shrd32Self d n)
    is := is ++ #[.inc d, .dec d, .dec32 d]
    for r in xregs do is := is.push (.vmovqR d r)
    if d != .rsp then is := is ++ #[.leaSym d ⟨"static", 0⟩, .movSym d ⟨"static", 0⟩]
  return is

private def permutes : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in xregs do
    for r in xregs do
      is := is ++ #[.vg (.vop (.vperm2i128 d r .xmm9 0x20)), .vg (.vop (.vperm2i128 d .xmm9 r 0x31))]
  for n in [0:256] do
    is := is.push (.vg (.vop (.vperm2i128 .xmm7 .xmm8 .xmm15 (.ofNat 8 n))))
  return is

/-- EVEX.512 forms that reach `zmm16`–`zmm31`. -/
private def highZmm : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in vregs do
    for r in vregs do
      for op in zOps do
        is := is ++ #[.zv (.bin op d r (.hi .xmm25)), .zv (.bin op d (.lo .xmm6) r)]
      is := is ++ #[.zv (.vpternlogd d r (.hi .xmm20) 0x96), .zv (.vpternlogd d (.lo .xmm5) r 0xca)]
    if let .hi b := d then
      for a in xregs do
        is := is ++ #[.vg (.zop (.zbinH .vpaddd a .xmm9 b)), .vg (.zop (.zbinH .vpaddd .xmm1 a b))]
  for n in [0:256] do
    is := is.push (.zv (.vpternlogd (.hi .xmm17) (.lo .xmm3) (.hi .xmm28) (.ofNat 8 n)))
  return is

/-- Memory operands: every base, the displacement encodings and every scale. -/
private def memories : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  let words := [0#64, 1, 2, 3, 4, 5, 6, 7]
  for base in regs do
    for disp in [0, 127, 128, 512, 576, 2147483647, -128, -129, -2147483648] do
      let m : MemOp := { base, disp }
      is := is ++ #[.lea .rax m, .lea32 .r9 m, .mulMem m, .imulMem .r10 m,
        .prefetcht0 m, .vg (.vmovqLoad .xmm14 m),
        .vg (.vmovdqu32Load .xmm3 m),
        .vg (.vmovdqu32Store m .xmm12), .vg (.e5InsertLoad (.hi .xmm31) (.lo .xmm9) m 0)]
      is := is ++ oneOffs base m
      is := is ++ #[.movdqaLoad .xmm3 m, .movdqaStore m .xmm12, .xload .movdqa .xmm11 (.op m),
        .vmovdqaLoad .l128 .xmm3 (.op m), .vmovdqaStore .l128 m .xmm12,
        .vmovdqaLoad .l256 .xmm3 (.op m), .vmovdqaStore .l256 m .xmm12]
      is := is ++ packedReads (.op m)
      is := is ++ packedReadsQ (.op m)
      is := is ++ packedReadsW (.op m)
      is := is ++ packedReadsXor (.op m)
      for r in xregs do
        is := is ++ #[.vmovdStore m r, .ps (.movdquLoad r m), .ps (.movdquStore m r)]
      for d in vregs do
        is := is ++ #[.vg (.evLoad d m), .vg (.evStore m d), .vg (.e5Load d m), .vg (.e5Store m d)]
    for scale in [1, 2, 4, 8] do
      let m : MemOp := { base, index := some .r12, disp := 32, scale }
      is := is ++ #[.vg (.movdquTbl .xmm15 m "table" words),
        .vg (.vmovdquTbl .xmm8 m "table" words), .vg (.vmovdqu32Tbl .xmm0 m "table" words)]
      is := is ++ oneOffs base m
      is := is ++ #[.lea .r15 m, .lea32 .rbx m, .mulMem m, .imulMem base m, .prefetcht0 m, .vg (.adcx base (.mem m)), .vg (.adox base (.mem m)),
        .vg (.e5InsertLoad (.lo .xmm1) (.hi .xmm16) m 0xff),
        .vg (.mulx .rdx base (.mem m)), .vg (.cmov .b base (.mem m)), .vg (.vmovqLoad .xmm14 m),
        .vg (.vmovdqu32Load .xmm15 m), .vg (.vmovdqu32Store m .xmm8),
        .movdqaLoad .xmm3 m, .movdqaStore m .xmm12, .xload .movdqa .xmm11 (.op m),
        .vmovdqaLoad .l128 .xmm3 (.op m), .vmovdqaStore .l128 m .xmm12,
        .vmovdqaLoad .l256 .xmm3 (.op m), .vmovdqaStore .l256 m .xmm12]
      is := is ++ packedReads (.op m)
      is := is ++ packedReadsQ (.op m)
      is := is ++ packedReadsW (.op m)
      is := is ++ packedReadsXor (.op m)
      for r in xregs do
        is := is ++ #[.vmovdStore m r, .ps (.movdquLoad r m), .ps (.movdquStore m r)]
      for d in vregs do
        is := is ++ #[.vg (.evLoad d m), .vg (.evStore m d), .vg (.e5Load d m), .vg (.e5Store m d)]
      for op in Cosim.X86_64.aluOps do
        is := is ++ #[.vg (.alu op base (.mem m)), .vg (.alu32 op base (.mem m)),
          .vg (.aluTbl op base m "table" words)]
  return is

/-- Immediate shifts and rotates by every count. -/
private def shifts : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in regs do
    for op in [VG.X86_64.VarShiftOp.shl, .shr, .sar] do is := is.push (.vg (.shiftCl op d))
    for op in [VG.X86_64.ShiftOp.ror, .shl, .shr] do is := is.push (.shift0 op d)
  for n in [1:64] do
    for op in [VG.X86_64.ShiftOp.ror, .shl, .shr] do
      is := is.push (.vg (.shift op .r14 n))
      if n < 32 then is := is.push (.vg (.shift32 op .rax n))
    is := is.push (.vg (.rorx .r14 .rax n))
    if n < 32 then is := is.push (.vg (.rorx32 .rax .r14 n))
  return is

/-- Register and immediate forms of the general-purpose instructions. -/
private def gprs : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in regs do
    for v in [0#32, 127, 128, 0x7fffffff, 0x80000000, 0xffffff7f, 0xffffff80, 0xffffffff] do
      is := is ++ #[.vg (.imul3 d .rax v), .vg (.mov d (.imm v)), .vg (.mov32 d (.imm v)),
        .vg (.movImm64 d (v.setWidth 64)), .vg (.movImm64 d (v ++ v))]
      for op in Cosim.X86_64.aluOps do
        is := is ++ #[.vg (.alu op d (.imm v)), .vg (.alu32 op d (.imm v))]
    is := is ++ #[.vg (.mul d), .vg (.bswap d), .vg (.bswap32 d)]
    if d != .rsp then is := is.push (.notReg d)
    for r in regs do
      is := is ++ #[.vg (.mov d (.reg r)), .vg (.mov32 d (.reg r)),
        .vg (.imul d r), .imul32 d r, .vg (.adcx d (.reg r)), .vg (.adox d (.reg r)), .vg (.popcnt d r)]
      for op in Cosim.X86_64.aluOps do
        is := is ++ #[.vg (.alu op d (.reg r)), .vg (.alu32 op d (.reg r))]
      for c in Cosim.X86_64.conds do
        is := is ++ #[.vg (.cmov c d (.reg r)), .cmov (.vg c) d r]
      for c in [Rind.X86_64.Cond.a, .be, .g, .ge, .l, .le] do
        is := is.push (.cmov c d r)
      if d != .rsp then
        is := is.push (.movzx8Reg d r)
        if r != .rsp then is := is.push (.xchg d r)
      for c in regs do
        is := is ++ #[.vg (.shiftx .shlx d r c), .vg (.shiftx .shrx d r c),
          .vg (.mulx d r (.reg c))]
  return is

/-- Symbol reads and forms without a register sweep. -/
private def symbols : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  is := is ++ packedReads (.sym ⟨"static", 0⟩)
  is := is.push (.vg (.vop .vzeroupper))
  for d in xregs do
    is := is ++ #[.rip (.movdqa d) "static" [], .rip (.vmovdqu .l128 d) "static" [],
      .rip (.vmovdqu .l256 d) "static" []]
    for op in [VG.X86_64.VBinOp.vpaddd, .vpaddw, .vpxor, .vpor, .vpand, .vpandn, .vpshufb] do
      is := is ++ #[.rip (.vbin op .l128 d .xmm9) "static" [], .rip (.vbin op .l256 .xmm7 d) "static" []]
  for d in vregs do is := is.push (.rip (.vmovdqa64 d) "static" [])
  for imm in [0#8, 1, 15, 16, 17, 31, 32, 128, 255] do
    is := is ++ #[.vg (.xop (.palignr .xmm0 .xmm15 imm)), .vg (.xop (.pblendw .xmm2 .xmm2 imm))]
  return is

/-- Every pair of `xmm0`–`xmm15` and their wider views. -/
private def xmms : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in xregs do
    let sym := Rind.X86_64.Mem.sym ⟨"static", 0⟩
    is := is ++ #[.xload .movdqa d sym, .vmovdqaLoad .l128 d sym, .vmovdqaLoad .l256 d sym]
    for r in regs do is := is ++ #[.vmovd d r, .vg (.vop (.vmovq d r))]
    for op in vexShifts do is := is.push (.vg (.xop (.shift op d 5)))
    for n in [0#8, 0x96, 0xca, 0xe8, 0xff] do
      is := is ++ #[.vg (.vop (.vpternlogd .l128 d .xmm7 .xmm9 n)),
        .vg (.vop (.vpternlogd .l256 d .xmm9 .xmm7 n)), .vg (.zop (.vpternlogd d .xmm9 .xmm7 n))]
    for r in xregs do
      -- `xmm0, r` and `r, xmm9` take both sides of the encoder's VEX swap.
      for op in vexOps do
        is := is ++ #[.vg (.vop (.vbin op .l128 d .xmm0 r)), .vg (.vop (.vbin op .l256 d r .xmm9))]
      for l in [VG.X86_64.VLen.l128, .l256] do
        is := is ++ #[.vg (.vop (.vbin .vpshufb l d r d)), .vg (.vop (.vprorq l d r 63))]
        for op in vexShifts do
          is := is.push (.vg (.vop (.vshift op l d r 31)))
      for op in zOps do
        is := is ++ #[.vg (.zop (.zbin op d r .xmm9)), .vg (.zop (.zbin op d .xmm9 r))]
      for op in sseOps do
        is := is.push (.vg (.xop (.bin op d r)))
      is := is ++ #[.vg (.xop (.pshufd d r 0xe4)), .vg (.xop (.sha256rnds2 d r)),
        .vg (.zop (.vmovdqa64 d r)), .vg (.zop (.vshift .vpsllq d r 1)),
        .vg (.zop (.vshift .vpsrlq d r 1)), .vg (.zop (.vprorq d r 1)),
        .vg (.vop (.vmovdqa .l128 d r)), .vg (.vop (.vmovdqa .l256 d r)), .vmovdqu d r]
  return is

/-- Every vector immediate. -/
private def immediates : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for n in [0:256] do
    let n := BitVec.ofNat 8 n
    for op in vexShifts do
      is := is.push (.vg (.xop (.shift op .xmm9 n)))
      for l in [VG.X86_64.VLen.l128, .l256] do
        is := is.push (.vg (.vop (.vshift op l .xmm15 .xmm8 n)))
    for l in [VG.X86_64.VLen.l128, .l256] do
      is := is.push (.vg (.vop (.vprorq l .xmm7 .xmm8 n)))
    is := is ++ #[.vg (.zop (.vshift .vpsllq .xmm1 .xmm14 n)), .vg (.zop (.vshift .vpsrlq .xmm14 .xmm1 n)),
      .vg (.zop (.vprorq .xmm8 .xmm7 n)), .vg (.e5op (.shift .vpsllq (.hi .xmm16) (.lo .xmm8) n)),
      .vg (.e5op (.shift .vpsrlq (.lo .xmm7) (.hi .xmm31) n)), .vg (.e5op (.vprorq (.hi .xmm24) (.hi .xmm23) n)),
      .vg (.eop (.shift .vpsllq (.lo .xmm3) (.lo .xmm12) n)), .vg (.eop (.shift .vpsrlq (.hi .xmm19) (.lo .xmm2) n)),
      .vg (.eop (.vprorq (.lo .xmm5) (.hi .xmm30) n))]
    is := is.push (.vg (.e5op (.vinserti64x4 (.hi .xmm17) (.lo .xmm9) (.hi .xmm31) n)))
  return is

/-- Every pair of EVEX registers. -/
private def evexes : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in vregs do
    is := is ++ #[.vg (.e5op (.vinserti64x4 d d (.lo .xmm0) 0)),
      .vg (.e5op (.vinserti64x4 d (.hi .xmm30) d 1))]
    for r in vregs do
      is := is ++ #[.vg (.e5op (.shift .vpsllq d r 7)), .vg (.e5op (.shift .vpsrlq d r 7)),
        .vg (.e5op (.vprorq d r 7)), .vg (.eop (.shift .vpsllq d r 9)),
        .vg (.eop (.shift .vpsrlq d r 9)), .vg (.eop (.vprorq d r 9))]
      -- `lo xmm0, r` and `r, lo xmm9` take both sides of the VEX swap when all are low.
      for op in [VG.X86_64.EBinOp.vpaddq, .vpshufb] do
        is := is ++ #[.vg (.e5op (.bin op d r (.hi .xmm25))), .vg (.e5op (.bin op d (.lo .xmm6) r)),
          .vg (.eop (.bin op d (.lo .xmm0) r)), .vg (.eop (.bin op d r (.lo .xmm9)))]
    for r in regs do is := is.push (.vg (.eop (.vmovq d r)))
    for r in vregs do
      is := is ++ #[.vg (.eop (.vmovdqa64 d r)), .vg (.e5op (.vmovdqa64 d r)),
        .vg (.eop (.vmovqx d r))]
  return is

/-- Elaboration time grows steeply with the length of a `do` block, so each
family has its own definition. -/
private def instructions : Array Rind.X86_64.Instr :=
  memories ++ shifts ++ gprs ++ scalars ++ symbols ++ xmms ++ permutes ++ immediates ++ evexes ++ highZmm ++ stackMoves

/-- The extension families with no Kraken proof must stay outside the
translator even when their operands fit in the low sixteen registers. -/
example [Kraken.Labels] (k : MachineData) (p : Std.Rco Int64) (a : AddrExpr) :
    X86Observer.before k p (.regular .W64 .W64 (.call (.mem a))) = none := by rfl
example (op : VG.X86_64.ZOp) : (translate (.vg (.zop op))).isSome =
    (match op with
      | .zbin .vpaddd .. | .zbin .vpaddq .. | .zbin .vpaddw .. | .zbin .vpshufb ..
      | .zbin .vpunpckldq .. | .zbin .vpunpckhdq .. | .zbin .vpunpcklqdq .. | .zbin .vpunpckhqdq ..
      | .zbinH .vpaddd .. | .vshift .. | .vprorq .. | .vpternlogd .. | .vmovdqa64 .. => true
      | _ => false) := by
  cases op <;> first | rfl | (rename_i o _ _ _; cases o <;> rfl)
example (op : Rind.X86_64.ZVOp) : (translate (.zv op)).isSome =
    (match op with
      | .bin .vpaddd .. | .bin .vpaddq .. | .bin .vpaddw .. | .bin .vpshufb .. | .bin .vpunpckldq ..
      | .bin .vpunpckhdq .. | .bin .vpunpcklqdq .. | .bin .vpunpckhqdq .. | .vpternlogd .. => true
      | _ => false) := by
  cases op <;> first | rfl | (rename_i o _ _ _; cases o <;> rfl)
example (op : VG.X86_64.EOp) : (translate (.vg (.eop op))).isSome =
    (match op with
      | .bin .vpaddq .. | .bin .vpshufb .. | .shift .. | .vprorq .. | .vmovq .. | .vmovqx ..
      | .vmovdqa64 .. => true
      | _ => false) := by
  cases op <;> first | rfl | (rename_i o _ _ _; cases o <;> rfl)
example (op : VG.X86_64.E5Op) : (translate (.vg (.e5op op))).isSome =
    (match op with
      | .bin .vpaddq .. | .bin .vpshufb .. | .shift .. | .vprorq .. | .vinserti64x4 ..
      | .vmovdqa64 .. => true
      | _ => false) := by
  cases op <;> first | rfl | (rename_i o _ _ _; cases o <;> rfl)
example (op : VG.X86_64.XOp) : (translate (.vg (.xop op))).isSome =
    (match op with
      | .bin .movdqa .. | .bin .paddd .. | .bin .paddq .. | .bin .paddw .. | .bin .pxor ..
      | .bin .por .. | .bin .pand .. | .bin .pandn .. | .bin .pshufb .. | .bin .sha256msg1 ..
      | .bin .sha256msg2 .. | .bin .punpckldq .. | .bin .punpckhdq .. | .bin .punpcklqdq ..
      | .bin .punpckhqdq .. | .bin .punpcklwd .. | .bin .punpckhwd ..
      | .shift .pslld .. | .shift .psrld .. | .shift .psllq .. | .shift .psrlq .. | .shift .psllw ..
      | .shift .psrlw .. | .pshufd .. | .palignr .. | .pblendw .. | .sha256rnds2 .. => true
      | _ => false) := by
  cases op <;> first | rfl | (rename_i o _ _; cases o <;> rfl)
example (op : VG.X86_64.VOp) : (translate (.vg (.vop op))).isSome =
    (match op with
      | .vbin .vpaddd .. | .vbin .vpaddq .. | .vbin .vpaddw .. | .vbin .vpxor .. | .vbin .vpor ..
      | .vbin .vpand .. | .vbin .vpandn .. | .vbin .vpshufb .. | .vbin .vpunpckldq ..
      | .vbin .vpunpckhdq .. | .vbin .vpunpcklqdq .. | .vbin .vpunpckhqdq .. | .vbin .vpunpcklwd ..
      | .vbin .vpunpckhwd .. | .vshift .pslld .. | .vshift .psrld .. | .vshift .psllq ..
      | .vshift .psrlq .. | .vshift .psllw .. | .vshift .psrlw .. | .vprorq .. | .vpternlogd ..
      | .vmovdqa .. | .vmovq .. | .vzeroupper | .vperm2i128 .. => true
      | _ => false) := by
  cases op <;> first | rfl | (rename_i o _ _ _ _; cases o <;> rfl)
example (m r n) : translate (.vg (.e5ExtractStore m r n)) = none := by rfl
example (d k r) : translate (.vg (.vpcompressw d k r)) = none := by rfl
example (d k m) : translate (.vmovdqu8LoadZ d k m) = none := by rfl
example (k r) : translate (.kmovq k r) = none := by rfl

/-- Walk the same straight-line instructions as vg-print and vg-cosim.
A missing proof leaves the instruction under the existing hardware/SDE
checks. No hardware result can supply a proof. -/
private def corpus : List Rind.X86_64.Instr :=
  let vg := Cosim.ProgsX86_64.x86_64Routines ++ AvxIfma.vexRoutines
  (vg.flatMap fun (_, p) => (Cosim.RindX86_64.parts p).1.map .vg) ++
    Cosim.RindX86_64.programs.flatMap fun p => (Cosim.RindX86_64.parts p).1

/-- The encoder leaves a zero disp32 for the linker. Only the encoding check
uses that placeholder, the step proof requires the actual displacement. -/
private def encodingAst : Rind.X86_64.Instr → Option _root_.Instr := form 0

/-- The line VG emits for its symbol LEA, whose operand `SymPart.ripRel`
defines as `[rip + <sym>]`. -/
private def leaText (d : VG.X86_64.Reg) (name : String) : IO String := do
  let some [.sym text .ripRel sym] := VG.X86_64.printer.symLines (.leaSym d name) |
    throw (.userError s!"a symbol address of {name} is not one RIP-relative line")
  return s!"{text}[rip + {sym}]"

/-- VG prints its symbol LEA as text and leaves the encoding to the
assembler, so the check runs that text through GNU `as`. The bytes a build
links come from its own assembler, as the disp32 of any relocation does. -/
private def assembled (texts : Array String) : IO ByteArray :=
  IO.FS.withTempDir fun dir => do
    let path name := (dir / name).toString
    IO.FS.writeFile (path "text.s") (texts.foldl (· ++ · ++ "\n") ".intel_syntax noprefix\n")
    discard <| IO.Process.run { cmd := "as", args := #["--64", "-o", path "text.o", path "text.s"] }
    discard <| IO.Process.run
      { cmd := "objcopy", args := #["-O", "binary", "-j", ".text", path "text.o", path "text.bin"] }
    IO.FS.readBinFile (path "text.bin")

/-- What Kraken's parser rejects or its semantics lack has no witness of any kind. -/
example (n i) : encodingAst (.pad n i) = none := by rfl
example (m r) : encodingAst (.vstoreQ true m r) = none := by rfl
example (d m) : encodingAst (.movdMem d m) = none := by rfl
/-- The witness without premises must not cover a form that moves the stack or accesses
memory twice. -/
example (r) : translate (.push r) = none := by rfl
example (r) : translate (.pop r) = none := by rfl
example (op v) : translate (.aluRsp op v) = none := by rfl
example (m) : translate (.leaRsp m) = none := by rfl
example (r) : translate (.movRsp r) = none := by rfl
/-- VG's frames run as none in RindIsa, so a refinement of one would be vacuous. -/
example (r) : encodingAst (.vg (.push r)) = none := by rfl
example (r k) : encodingAst (.vg (.pop r k)) = none := by rfl
example (m) : translate (.notMem m) = none := by rfl
example (m r) : translate (.orMem m r) = none := by rfl
example (op d m) : translate (.xload op d (.sym m)) = none := by cases op <;> rfl
example (op l d r m) : translate (.vbinSym op l d r m) = none := by rfl
example (l d m) : translate (.vmovdqaLoad l d (.sym m)) = none := by rfl
example (op d m n ws) : translate (.vg (.aluTbl op d m n ws)) = none := by rfl
example (d m n ws) : translate (.vg (.movdquTbl d m n ws)) = none := by rfl
example (d m n ws) : translate (.vg (.vmovdquTbl d m n ws)) = none := by rfl
example (d m n ws) : translate (.vg (.vmovdqu32Tbl d m n ws)) = none := by rfl

/-- The address, size and AT&T text of each instruction objdump prints. -/
private def disassemble (args : Array String) : IO (Array (Nat × Nat × String)) := do
  let output ← IO.Process.run { cmd := "objdump", args := #["-z", "--insn-width=16"] ++ args }
  (output.splitOn "\n").toArray.filterMapM fun line => do
    let [address, raw, asm] := line.splitOn "\t" | return none
    return some (← hex (address.trimAscii.toString.takeWhile (· != ':')).toString,
      (raw.trimAscii.toString.splitOn " ").length, asm.trimAscii.toString)
where
  hex (digits : String) : IO Nat := digits.toList.foldlM (init := 0) fun n c => do
    let some d := "0123456789abcdef".toList.idxOf? c |
      throw (.userError s!"{digits} is not an address")
    return 16 * n + d

/-- Require Kraken's parser to read each line as the instruction beside it. -/
private def requireParsed (rows : Array (String × _root_.Instr)) : IO Unit := do
  -- Bound the size of the expression elaborated by the parser.
  for off in [0:rows.size:64] do
    let chunk := (rows.extract off (off + 64)).toList
    let parsed ← Kraken.X64.Parser.parse (String.intercalate "\n" (chunk.map Prod.fst) ++ "\n")
    if parsed.length != chunk.length then throw (.userError "wrong directive count")
    for (asm, ast) in chunk, actual in parsed do
      unless decide (actual = .instr ast) do throw (.userError s!"{asm} differs from {repr ast}")

/-- A routine's symbol, which other routines' calls name. -/
private def Rind.X86_64.Ground.Routine.symbol (b : Routine) : String := "rind::low::x86_64::" ++ b.path

/-- The bytes `admin/prove bytes` compares with rind's build, the program first
and then its return, with the relocations against the names it uses. -/
private def objectBytes (b : Routine) : IO (List Nat × List Nat × List Rind.X86_64.Reloc) := do
  let path := b.symbol
  let some (prog, ret) := (Rind.X86_64.proven.find? (·.path == path)).map (fun p => (p.prog, p.ret)) <|>
      (Rind.X86_64.provenBlocks.lookup path).map (·, []) | throw (.userError s!"no object check of {path}")
  let some (bytes, relocs) := Rind.X86_64.layout prog 0 | throw (.userError s!"{path} has no layout")
  unless (text b.code).encode = some bytes do
    throw (.userError s!"the bound text of {path} is not its object's")
  return (bytes, ret, relocs)

/-- What the linked text holds that Kraken's parser has to read, and how many
of its displacements the linker chose. -/
private structure Linked where
  rows : Array (String × _root_.Instr) := #[]
  branches : Nat := 0
  operands : Nat := 0
  calls : Nat := 0
  returns : Nat := 0

/-- Require the linked bytes at `start` to be `T.link L start`, and then the
routine's return unless it is a block. -/
private def checkText (lines : Array (Nat × Nat × String)) (path : String) (T : Text) (L : Linkage) (start : Nat)
    (ret : List Nat) (seen : Linked) : IO Linked := do
  let start := Int64.ofNat start
  let mut k := (lines.findIdx? (·.1 == start.toBitVec.toNat)).getD lines.size
  let mut seen := seen
  let goesTo (asm : String) (dest : Int64) : Option String :=
    match asm.splitOn " " |>.filter (· != "") with
    | mnemonic :: target :: _ =>
      if target = String.ofList (Nat.toDigits 16 dest.toBitVec.toNat) then some mnemonic else none
    | _ => none
  for piece in T, directive in T.link L start, i in [0:T.length] do
    if let .label _ := piece then continue
    let (address, size, asm) := lines.getD k (0, 0, "")
    k := k + 1
    let wrong := IO.userError s!"{path}: {asm} at {address} is not {repr piece}"
    unless address = (T.pc start i).toBitVec.toNat ∧ size = piece.size do throw wrong
    match directive with
    | .instr (.regular .W64 .W64 (.nop _)) =>
      unless ["nop", "xchg"].any fun nop => (asm.splitOn nop).length = 2 do throw wrong
    | .instr (.regular .W64 .W64 (.jmp (.rel (.int64 distance)))) =>
      unless goesTo asm (T.pc start (i + 1) + distance) = some "jmp" do throw wrong
    | .instr (.regular .W64 .W64 (.call (.rel (.int64 distance)))) =>
      unless goesTo asm (T.pc start (i + 1) + distance) = some "call" do throw wrong
      seen := { seen with calls := seen.calls + 1 }
    | .instr (.regular .W64 .W64 (.jcc code label)) =>
      let some mnemonic := (T.find label).bind fun q => goesTo asm (T.pc start q.1) | throw wrong
      seen := { seen with branches := seen.branches + 1
                          rows := seen.rows.push (s!"{mnemonic} target", .regular .W64 .W64 (.jcc code "target")) }
    | .instr ast =>
      if let .instr j _ := piece then
        if (target L j).isSome then seen := { seen with operands := seen.operands + 1 }
      seen := { seen with rows := seen.rows.push (asm, ast) }
    | _ => throw wrong
  if ret.isEmpty then return seen
  let some mnemonic := [(Rind.X86_64.plainRet, "ret"), (Rind.X86_64.repRet, "repz ret")].lookup ret |
    throw (.userError s!"{path} ends with {ret}, not a return")
  let (address, size, asm) := lines.getD k (0, 0, "")
  unless address = (T.pc start T.length).toBitVec.toNat ∧ size = ret.length ∧ asm = mnemonic do
    throw (.userError s!"{path} ends at {address} with {asm}, not its return")
  return { seen with returns := seen.returns + 1 }

/-- Link the bound routines' object bytes with GNU `ld`, which places the
statics and the routines and writes the displacements, and read the result
back. `Text.link` at the addresses the linker chose must be what Kraken reads
there, for a routine and for each function its `Site` holds. -/
private def checkLinked : IO Unit := IO.FS.withTempDir fun dir => do
  let path file := (dir / file).toString
  let run cmd args := IO.Process.run { cmd, args }
  let objects ← routines.mapM fun b => return (b, ← objectBytes b)
  let mut source := ".text\n"
  for (b, bytes, ret, relocs) in objects do
    source := source ++ s!".balign 64\n\"{b.symbol}\":\n"
    for b in bytes ++ ret do source := source ++ s!".byte {b}\n"
    for r in relocs do
      source := source ++ s!".reloc \"{b.symbol}\" + {r.off}, {r.type}, \"{r.sym}\" + {r.addend}\n"
  let functions := routines.map (·.symbol)
  let statics := (objects.flatMap fun (_, _, _, relocs) => relocs.map (·.sym)).eraseDups.filter (!functions.contains ·)
  source := source ++ ".section .rodata\n"
  for sym in statics do source := source ++ s!".balign 64\n{sym}: .zero 64\n"
  IO.FS.writeFile (path "text.s") source
  discard <| run "as" #["--64", "-o", path "text.o", path "text.s"]
  discard <| run "ld" #["-e", "0", "-o", path "text", path "text.o"]
  let symbols ← (← run "nm" #[path "text"]).splitOn "\n" |>.filterMapM fun line => do
    let [address, _, sym] := line.splitOn " " | return none
    return some (sym, ← disassemble.hex address)
  let address (sym : String) : IO Nat := match symbols.lookup sym with
    | some a => pure a
    | none => throw (.userError s!"the linker placed no {sym}")
  let lines ← disassemble #["-d", "-j", ".text", path "text"]
  let mut seen : Linked := {}
  let mut functions := 0
  for (b, _, ret, _) in objects do
    let L : Linkage := { b.needs with addr := fun sym => ((symbols.lookup sym).map (.ofNat 64)).getD 0 }
    seen ← checkText lines b.path (text b.code) L (← address b.symbol) ret seen
    for (name, F) in library b.code do
      let some (_, _, ret, _) := objects.find? (·.1.symbol == name)
        | throw (.userError s!"{b.path} calls {name}, which is not bound")
      if ret.isEmpty then throw (.userError s!"{b.path} calls {name}, which has no return")
      seen ← checkText lines s!"{b.path}: {name}" F L (← address name) ret seen
      functions := functions + 1
  requireParsed seen.rows
  let count := (routines.map fun b => (text b.code).countP fun | .instr .. => true | _ => false).sum
  IO.println s!"linked {routines.length} bound routines of {count} instructions, with the {functions} functions their sites hold: {seen.branches} branches, {seen.calls} calls, {seen.returns} returns, {seen.operands} RIP-relative operands"

def main : IO Unit := do
  let mut included := #[]
  let mut unseen := 0
  let mut covered := 0
  let mut linked := 0
  let mut tables := 0
  let mut texts := #[]
  let mut seen : Std.HashMap (List Nat) _root_.Instr := {}
  for i in corpus do
    let some j := encodingAst i | do
      unseen := unseen + 1
      continue
    covered := covered + 1
    if (symbol i).isSome || (translateStatic 0 i).isSome then linked := linked + 1
    if (translateTable i).isSome then tables := tables + 1
    if let .vg (.leaSym d name) := i then
      texts := texts.push (d, name)
      continue
    let some bs := i.encode 0 | throw (.userError s!"no encoding for {repr i}")
    if let some ast := seen[bs]? then
      unless ast = j do throw (.userError s!"conflicting interpretations for {repr i}")
    else
      included := included.push i
      seen := seen.insert bs j
  IO.println s!"Kraken covers {covered} program instructions ({included.size} encodings), {unseen} unproved"
  IO.println s!"{texts.size} covered symbol addresses are text the assembler encodes"
  IO.println s!"{linked} covered RIP-relative operands require a linked displacement"
  IO.println s!"{tables} covered reads require a table image"
  let mut code := ByteArray.empty
  let mut expected := #[]
  let mut proved := #[]
  for i in included ++ instructions do
    let some j := encodingAst i | throw (.userError s!"missing proof for {repr i}")
    proved := proved.push (i, j)
  for (i, j) in proved do
    let some bytes := i.encode 0 | throw (.userError s!"no encoding for {repr i}")
    expected := expected.push (bytes.length, j)
    for b in bytes do
      if b > 255 then throw (.userError s!"invalid byte {b}")
      code := code.push b.toUInt8
  let mut leas := #[]
  for d in regs do
    for (_, name) in #[(d, "static")] ++ texts.filter (·.1 = d) do
      unless leas.contains (d, name) do leas := leas.push (d, name)
  let bytes ← assembled (← leas.mapM fun (d, name) => leaText d name)
  if bytes.size != 7 * leas.size then throw (.userError "a symbol address is not one 7-byte LEA")
  code := code ++ bytes
  for (d, name) in leas do
    let some j := encodingAst (.vg (.leaSym d name)) | throw (.userError "missing symbol address proof")
    expected := expected.push (7, j)
  let lines ← IO.FS.withTempFile fun h path => do
    h.write code
    h.flush
    disassemble #["-D", "-b", "binary", "-m", "i386:x86-64", path.toString]
  if lines.size != expected.size then throw (.userError "wrong instruction count")
  for (_, size, asm) in lines, (width, ast) in expected do
    if size != width then throw (.userError s!"{asm} ({size} bytes) differs from {repr ast} ({width} bytes)")
  requireParsed (lines.zipWith (fun (_, _, asm) (_, ast) => (asm, ast)) expected)
  IO.println s!"checked {expected.size} x86_64 encodings against Kraken"
  checkLinked
