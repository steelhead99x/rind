module

public import Rind.X86_64.Kraken.Address
public import Rind.X86_64.Kraken.Alu
public import Rind.X86_64.Kraken.Cmov
public import Rind.X86_64.Kraken.Gpr
public import Rind.X86_64.Kraken.Adx
public import Rind.X86_64.Kraken.Evex
public import Rind.X86_64.Kraken.Multiply
public import Rind.X86_64.Kraken.Scalar
public import Rind.X86_64.Kraken.Shift
public import Rind.X86_64.Kraken.Read

@[expose] public section
namespace Rind.X86_64.Ground

def scale (n : Nat) : Option { w : Width // w.bytes = n } :=
  match n with
  | 1 => some ⟨.W8, rfl⟩
  | 2 => some ⟨.W16, rfl⟩
  | 4 => some ⟨.W32, rfl⟩
  | 8 => some ⟨.W64, rfl⟩
  | _ => none

/-- The general-purpose and legacy SSE register forms. -/
def legacyRegisters : (i : Instr) → Option { j : _root_.Instr // RindRefines i j }
  | .vg (.alu op d (.reg r)) => some ⟨_, (aluInput true op d (.reg r)).lift⟩
  | .vg (.alu32 op d (.reg r)) => some ⟨_, (aluInput false op d (.reg r)).lift⟩
  | .vg (.alu op d (.imm v)) => some ⟨_, (aluInput true op d (.imm v)).lift⟩
  | .vg (.alu32 op d (.imm v)) => some ⟨_, (aluInput false op d (.imm v)).lift⟩
  | .vg (.mov d (.imm v)) => some ⟨_, (movImm d v).lift⟩
  | .vg (.mov32 d (.imm v)) => some ⟨_, (movImm32 d v).lift⟩
  | .vg (.movImm64 d v) => some ⟨_, (movImm64 d v).lift⟩
  | .vg (.mov d (.reg r)) => some ⟨_, (mov d r).lift⟩
  | .vg (.mov32 d (.reg r)) => some ⟨_, (mov32 d r).lift⟩
  | .movzx8Reg d r => some ⟨_, movzx8Reg d r⟩
  | .lea d m => (scale m.scale).map fun w => ⟨_, lea d m w.val w.property⟩
  | .prefetcht0 m => (scale m.scale).map fun w => ⟨_, prefetcht0 m w.val⟩
  | .vg (.cmov c d (.reg r)) => some ⟨_, (vgCmov c d r).lift⟩
  | .cmov c d r =>
    match h : cc c with
    | some j => some ⟨_, cmov c j h d r⟩
    | none => none
  | .notReg d => some ⟨_, notReg d⟩
  | .neg d => some ⟨_, neg d⟩
  | .shrd d r n =>
    if h : 1 ≤ n ∧ n ≤ 63 then some ⟨_, shrd d r n h⟩ else none
  | .xchg a b => some ⟨_, xchg a b⟩
  | .vg (.bswap d) => some ⟨_, (bswap d).lift⟩
  | .vg (.bswap32 d) => some ⟨_, (bswap32 d).lift⟩
  | .vg (.mul r) => some ⟨_, (mul r).lift⟩
  | .vg (.imul d r) => some ⟨_, (imul d r).lift⟩
  | .vg (.imul3 d r v) => some ⟨_, (imul3 d r v).lift⟩
  | .vg (.shift op d n) => some ⟨_, (shiftImm true op d n).lift⟩
  | .vg (.shift32 op d n) => some ⟨_, (shiftImm false op d n).lift⟩
  | .vg (.xop (.bin .paddd d r)) => some ⟨_, (@Packed.add d r).refines.lift⟩
  | .vg (.xop (.bin .paddq d r)) => some ⟨_, (@Packed.addQ d r).refines.lift⟩
  | .vg (.xop (.bin .paddw d r)) => some ⟨_, (@Packed.addW d r).refines.lift⟩
  | .vg (.xop (.bin .pxor d r)) => some ⟨_, (@Packed.xor d r).refines.lift⟩
  | .vg (.xop (.bin .por d r)) => some ⟨_, (@Packed.or d r).refines.lift⟩
  | .vg (.xop (.bin .pand d r)) => some ⟨_, (@Packed.and d r).refines.lift⟩
  | .vg (.xop (.bin .pandn d r)) => some ⟨_, (@Packed.andn d r).refines.lift⟩
  | .vg (.xop (.bin .punpckldq d r)) => some ⟨_, (@Packed.lowD d r).refines.lift⟩
  | .vg (.xop (.bin .punpckhdq d r)) => some ⟨_, (@Packed.highD d r).refines.lift⟩
  | .vg (.xop (.bin .punpcklqdq d r)) => some ⟨_, (@Packed.lowQ d r).refines.lift⟩
  | .vg (.xop (.bin .punpckhqdq d r)) => some ⟨_, (@Packed.highQ d r).refines.lift⟩
  | .vg (.xop (.bin .punpcklwd d r)) => some ⟨_, (@Packed.lowW d r).refines.lift⟩
  | .vg (.xop (.bin .punpckhwd d r)) => some ⟨_, (@Packed.highW d r).refines.lift⟩
  | .vg (.xop (.shift .pslld d n)) => some ⟨_, (@Shifted.leftD d n).refines.lift⟩
  | .vg (.xop (.shift .psrld d n)) => some ⟨_, (@Shifted.rightD d n).refines.lift⟩
  | .vg (.xop (.shift .psllq d n)) => some ⟨_, (@Shifted.leftQ d n).refines.lift⟩
  | .vg (.xop (.shift .psrlq d n)) => some ⟨_, (@Shifted.rightQ d n).refines.lift⟩
  | .vg (.xop (.shift .psllw d n)) => some ⟨_, (@Shifted.leftW d n).refines.lift⟩
  | .vg (.xop (.shift .psrlw d n)) => some ⟨_, (@Shifted.rightW d n).refines.lift⟩
  | .vg (.xop (.pshufd d r v)) => some ⟨_, (@Packed.shuffle d r v).refines.lift⟩
  | .vg (.xop (.bin .pshufb d r)) => some ⟨_, (@Packed.bytes d r).refines.lift⟩
  | .vg (.xop (.palignr d r v)) => some ⟨_, (@Packed.align d r v).refines.lift⟩
  | .vg (.xop (.pblendw d r v)) => some ⟨_, (@Packed.blend d r v).refines.lift⟩
  | .vg (.popcnt d r) => some ⟨_, (popcnt d r).lift⟩
  | .vg (.rorx d r n) => some ⟨_, (rorx d r n).lift⟩
  | .vg (.rorx32 d r n) => some ⟨_, (rorx32 d r n).lift⟩
  | .vg (.shiftx op d r c) => some ⟨_, (shiftx op d r c).lift⟩
  | .vg (.adcx d (.reg r)) => some ⟨_, (adcx d r).lift⟩
  | .vg (.adox d (.reg r)) => some ⟨_, (adox d r).lift⟩
  | .vg (.mulx hi lo (.reg r)) => some ⟨_, (mulx hi lo r).lift⟩
  | .vg (.xop (.bin .sha256msg1 d r)) => some ⟨_, (sha256msg1 d r).lift⟩
  | .vg (.xop (.bin .sha256msg2 d r)) => some ⟨_, (sha256msg2 d r).lift⟩
  | .vg (.xop (.sha256rnds2 d r)) => some ⟨_, (sha256rnds2 d r).lift⟩
  | .vg (.xop (.bin .movdqa d r)) => some ⟨_, (movdqa d r).lift⟩
  | .vg (.shld d r n) => some ⟨_, (shld d r n).lift⟩
  | .inc d => some ⟨_, inc d⟩
  | .dec d => some ⟨_, dec d⟩
  | .dec32 d => some ⟨_, dec32 d⟩
  | .rol d n => some ⟨_, rol d n⟩
  | .rol32 d n => some ⟨_, rol32 d n⟩
  | .sar d n => some ⟨_, sar d n⟩
  | .shrd32Self d n => some ⟨_, shrd32Self d n⟩
  | .lea32 d m => (scale m.scale).map fun w => ⟨_, lea32 d m w.val w.property⟩
  | .imul32 d r => some ⟨_, imul32 d r⟩
  | .shift0 op d => some ⟨_, shift0 op d⟩
  | .vg (.shiftCl op d) => some ⟨_, (shiftClRefines op d).lift⟩
  | _ => none

/-- The VEX and EVEX register forms. -/
def avxRegisters : (i : Instr) → Option { j : _root_.Instr // RindRefines i j }
  | .vg (.vop .vzeroupper) => some ⟨_, vzeroupper.lift⟩
  | .vg (.vop (.vbin .vpaddd _ _ _ _)) => some ⟨_, (VexBin.encoded (fun _ _ => ⟨_, .addD⟩) paddd_comm).lift⟩
  | .vg (.vop (.vbin .vpaddq _ _ _ _)) => some ⟨_, (VexBin.encoded (fun _ _ => ⟨_, .addQ⟩) paddq_comm).lift⟩
  | .vg (.vop (.vbin .vpaddw _ _ _ _)) => some ⟨_, (VexBin.encoded (fun _ _ => ⟨_, .addW⟩) paddw_comm).lift⟩
  | .vg (.vop (.vbin .vpxor _ _ _ _)) => some ⟨_, (VexBin.encoded (fun _ _ => ⟨_, .xor⟩) pxor_comm).lift⟩
  | .vg (.vop (.vbin .vpor _ _ _ _)) => some ⟨_, (VexBin.encoded (fun _ _ => ⟨_, .or⟩) por_comm).lift⟩
  | .vg (.vop (.vbin .vpand _ _ _ _)) => some ⟨_, (VexBin.encoded (fun _ _ => ⟨_, .and⟩) pand_comm).lift⟩
  | .vg (.vop (.vbin .vpandn l d a b)) => some ⟨_, (@VexBin.andn l d a b).refines.lift⟩
  | .vg (.vop (.vbin .vpshufb l d a b)) => some ⟨_, (@VexBin.bytes l d a b).refines.lift⟩
  | .vg (.vop (.vbin .vpunpckldq l d a b)) => some ⟨_, (@VexBin.lowD l d a b).refines.lift⟩
  | .vg (.vop (.vbin .vpunpckhdq l d a b)) => some ⟨_, (@VexBin.highD l d a b).refines.lift⟩
  | .vg (.vop (.vbin .vpunpcklqdq l d a b)) => some ⟨_, (@VexBin.lowQ l d a b).refines.lift⟩
  | .vg (.vop (.vbin .vpunpckhqdq l d a b)) => some ⟨_, (@VexBin.highQ l d a b).refines.lift⟩
  | .vg (.vop (.vbin .vpunpcklwd l d a b)) => some ⟨_, (@VexBin.lowW l d a b).refines.lift⟩
  | .vg (.vop (.vbin .vpunpckhwd l d a b)) => some ⟨_, (@VexBin.highW l d a b).refines.lift⟩
  | .vg (.vop (.vshift .pslld l d r n)) => some ⟨_, (@VexShift.leftD l d r n).refines.lift⟩
  | .vg (.vop (.vshift .psrld l d r n)) => some ⟨_, (@VexShift.rightD l d r n).refines.lift⟩
  | .vg (.vop (.vshift .psllq l d r n)) => some ⟨_, (@VexShift.leftQ l d r n).refines.lift⟩
  | .vg (.vop (.vshift .psrlq l d r n)) => some ⟨_, (@VexShift.rightQ l d r n).refines.lift⟩
  | .vg (.vop (.vshift .psllw l d r n)) => some ⟨_, (@VexShift.leftW l d r n).refines.lift⟩
  | .vg (.vop (.vshift .psrlw l d r n)) => some ⟨_, (@VexShift.rightW l d r n).refines.lift⟩
  | .vg (.vop (.vprorq l d r n)) => some ⟨_, (vprorq l d r n).lift⟩
  | .vg (.vop (.vpternlogd l d a b n)) => some ⟨_, (vpternlogd l d a b n).lift⟩
  | .vg (.vop (.vmovq d r)) => some ⟨_, (vmovq d r).lift⟩
  | .vg (.eop (.vmovq d r)) => some ⟨_, (evmovq d r).lift⟩
  | .vg (.eop (.vmovqx d r)) => some ⟨_, (vmovqx d r).lift⟩
  | .vg (.eop (.vmovdqa64 d r)) => some ⟨_, (vmovdqa64 d r).lift⟩
  | .vg (.e5op (.vmovdqa64 d r)) => some ⟨_, (vmovdqa64Z d r).lift⟩
  | .vg (.zop (.vmovdqa64 d r)) => some ⟨_, (zmovdqa64 d r).lift⟩
  | .vg (.e5op (.vinserti64x4 d a b n)) => some ⟨_, (vinserti64x4 d a b n).lift⟩
  | .vg (.zop (.zbin .vpaddd d a b)) => some ⟨_, (@ZBin.addD (.lo d) (.lo a) (.lo b)).zop.lift⟩
  | .vg (.zop (.zbin .vpaddq d a b)) => some ⟨_, (@ZBin.addQ (.lo d) (.lo a) (.lo b)).zop.lift⟩
  | .vg (.zop (.zbin .vpaddw d a b)) => some ⟨_, (@ZBin.addW (.lo d) (.lo a) (.lo b)).zop.lift⟩
  | .vg (.zop (.zbin .vpshufb d a b)) => some ⟨_, (@ZBin.bytes (.lo d) (.lo a) (.lo b)).zop.lift⟩
  | .vg (.zop (.zbin .vpunpckldq d a b)) => some ⟨_, (@ZBin.lowD (.lo d) (.lo a) (.lo b)).zop.lift⟩
  | .vg (.zop (.zbin .vpunpckhdq d a b)) => some ⟨_, (@ZBin.highD (.lo d) (.lo a) (.lo b)).zop.lift⟩
  | .vg (.zop (.zbin .vpunpcklqdq d a b)) => some ⟨_, (@ZBin.lowQ (.lo d) (.lo a) (.lo b)).zop.lift⟩
  | .vg (.zop (.zbin .vpunpckhqdq d a b)) => some ⟨_, (@ZBin.highQ (.lo d) (.lo a) (.lo b)).zop.lift⟩
  | .vg (.zop (.vshift .vpsllq d r n)) => some ⟨_, (ZShift.left.refines d r n).lift⟩
  | .vg (.zop (.vshift .vpsrlq d r n)) => some ⟨_, (ZShift.right.refines d r n).lift⟩
  | .vg (.zop (.vprorq d r n)) => some ⟨_, (zprorq d r n).lift⟩
  | .vg (.eop (.bin .vpaddq _ _ _)) => some ⟨_, (EBin.encoded (fun _ _ => ⟨_, .addQ⟩) paddq_comm).lift⟩
  | .vg (.eop (.bin .vpshufb d a b)) => some ⟨_, (@EBin.bytes d a b).refines.lift⟩
  | .vg (.eop (.shift .vpsllq d r n)) => some ⟨_, (EShift.left.refines d r n).lift⟩
  | .vg (.eop (.shift .vpsrlq d r n)) => some ⟨_, (EShift.right.refines d r n).lift⟩
  | .vg (.eop (.vprorq d r n)) => some ⟨_, (eprorq d r n).lift⟩
  | .vg (.e5op (.bin .vpaddq d a b)) => some ⟨_, (ZBin.e5op (op' := .vpaddq) rfl (@ZBin.addQ d a b)).lift⟩
  | .vg (.e5op (.bin .vpshufb d a b)) => some ⟨_, (ZBin.e5op (op' := .vpshufb) rfl (@ZBin.bytes d a b)).lift⟩
  | .vg (.e5op (.shift .vpsllq d r n)) => some ⟨_, (ZShift.left.e5refines d r n).lift⟩
  | .vg (.e5op (.shift .vpsrlq d r n)) => some ⟨_, (ZShift.right.e5refines d r n).lift⟩
  | .vg (.e5op (.vprorq d r n)) => some ⟨_, (e5prorq d r n).lift⟩
  | .vg (.zop (.vpternlogd d a b n)) => some ⟨_, (zpternlogd d a b n).lift⟩
  | .vg (.vop (.vmovdqa l d r)) => some ⟨_, (vmovdqa l d r).lift⟩
  | .vg (.zop (.zbinH .vpaddd d a b)) =>
    some ⟨_, (ZBin.zopH (op' := .vpaddd) rfl (@ZBin.addD (.lo d) (.lo a) (.hi b))).lift⟩
  | .zv (.bin .vpaddd d a b) => some ⟨_, (@ZBin.addD d a b).zv⟩
  | .zv (.bin .vpaddq d a b) => some ⟨_, (@ZBin.addQ d a b).zv⟩
  | .zv (.bin .vpaddw d a b) => some ⟨_, (@ZBin.addW d a b).zv⟩
  | .zv (.bin .vpshufb d a b) => some ⟨_, (@ZBin.bytes d a b).zv⟩
  | .zv (.bin .vpunpckldq d a b) => some ⟨_, (@ZBin.lowD d a b).zv⟩
  | .zv (.bin .vpunpckhdq d a b) => some ⟨_, (@ZBin.highD d a b).zv⟩
  | .zv (.bin .vpunpcklqdq d a b) => some ⟨_, (@ZBin.lowQ d a b).zv⟩
  | .zv (.bin .vpunpckhqdq d a b) => some ⟨_, (@ZBin.highQ d a b).zv⟩
  | .zv (.vpternlogd d a b n) => some ⟨_, zvpternlogd d a b n⟩
  | .vg (.vop (.vperm2i128 d a b n)) => some ⟨_, (vperm2i128 d a b n).lift⟩
  | .vmovqR d r => some ⟨_, vmovqR d r⟩
  | .vmovdqu d r => some ⟨_, vmovdqu d r⟩
  | .vmovd d r => some ⟨_, vmovd d r⟩
  | _ => none

/-- Only return a Kraken instruction together with the proof about that
exact AST. No instruction outside the proved subset gets a witness. -/
def registers (i : Instr) : Option { j : _root_.Instr // RindRefines i j } :=
  (legacyRegisters i).or (avxRegisters i)

inductive MemoryForm (m : MemOp) (a : AddrExpr) (i : VG.X86_64.Instr) (j : _root_.Instr) : Prop
  | move (form : Move m a i j)
  | evMove (form : EvMove m a i j)
  | read (form : Read m a i j)

inductive IsaMemoryForm (m : MemOp) (a : AddrExpr) (i : Instr) (j : _root_.Instr) : Prop
  | move (form : IsaMove m a i j)
  | packed (form : PackedRead (.op m) a i j)
  | vload (form : IsaRead m a i j)

theorem MemoryForm.access {m : MemOp} {w : Width} {i j}
    (form : MemoryForm m (address m w) i j) (hw : w.bytes = m.scale) : Access i j := by
  cases form with
  | move f => exact f.access hw
  | evMove f => exact f.access hw
  | read f => exact f.access hw

theorem IsaMemoryForm.access {m : MemOp} {w : Width} {i j}
    (form : IsaMemoryForm m (address m w) i j) (hw : w.bytes = m.scale) : ExtensionAccess i j := by
  cases form with
  | move f => exact f.access hw
  | packed f =>
    intro s t k h e _ p
    exact ⟨_, f.addrs s, f.transfer h e (h.ea m w hw p)⟩
  | vload f => exact f.access hw

inductive Witness : Instr → _root_.Instr → Prop
  | register {i j} {proof : RindRefines i j} (eq : registers i = some ⟨j, proof⟩) : Witness i j
  | memory {i j m w} (form : MemoryForm m (address m w) i j) (hs : w.bytes = m.scale) : Witness (.vg i) j
  | isaMemory {i j m w} (form : IsaMemoryForm m (address m w) i j) (hs : w.bytes = m.scale) : Witness i j
  | extension {i j m w} (form : AlignedExtension m (address m w) i j) (hs : w.bytes = m.scale) : Witness i j

def memory (m : MemOp) {i : VG.X86_64.Instr}
    (form : ∀ a, { j // MemoryForm m a i j }) : Option { j // Witness (.vg i) j } :=
  (scale m.scale).map fun w =>
    let j := form (address m w.val)
    ⟨j.val, .memory j.property w.property⟩

def isaMemory (m : MemOp) {i : Instr}
    (form : ∀ a, { j // IsaMemoryForm m a i j }) : Option { j // Witness i j } :=
  (scale m.scale).map fun w =>
    let j := form (address m w.val)
    ⟨j.val, .isaMemory j.property w.property⟩

def extension (m : MemOp) {i : Instr}
    (form : ∀ a, { j // AlignedExtension m a i j }) : Option { j // Witness i j } :=
  (scale m.scale).map fun w =>
    let j := form (address m w.val)
    ⟨j.val, .extension j.property w.property⟩

/-- One public translator supplies both functional and leakage proofs. -/
def translate (i : Instr) : Option { j // Witness i j } :=
  match h : registers i with
  | some j => some ⟨j.val, .register h⟩
  | none =>
    match i with
    | .vg (.alu op d (.mem m)) => memory m fun _ => ⟨_, .read (.alu op d)⟩
    | .vg (.alu32 op d (.mem m)) => memory m fun _ => ⟨_, .read (.alu32 op d)⟩
    | .vg (.adcx d (.mem m)) => memory m fun _ => ⟨_, .read (.adcx d)⟩
    | .vg (.adox d (.mem m)) => memory m fun _ => ⟨_, .read (.adox d)⟩
    | .vg (.mulx hi lo (.mem m)) => memory m fun _ => ⟨_, .read (.mulx hi lo)⟩
    | .vg (.cmov c d (.mem m)) => memory m fun _ => ⟨_, .read (.cmov c d)⟩
    | .vg (.vmovqLoad d m) => memory m fun _ => ⟨_, .read (.vmovq d)⟩
    | .vload .vmovq d m => isaMemory m fun _ => ⟨_, .vload (.vmovq d)⟩
    | .mulMem m => isaMemory m fun _ => ⟨_, .vload .mul⟩
    | .imulMem d m => isaMemory m fun _ => ⟨_, .vload (.imul d)⟩
    | .cmpByteZero m => isaMemory m fun _ => ⟨_, .vload .cmpZero⟩
    | .sub8Mem d m => isaMemory m fun _ => ⟨_, .vload (.sub8 d)⟩
    | .mulxD32 hi lo m => isaMemory m fun _ => ⟨_, .vload (.mulxD32 hi lo)⟩
    | .vmovdquLoadD32 d m => isaMemory m fun _ => ⟨_, .vload (.vmovdquD32 d)⟩
    | .storeImm m v => isaMemory m fun _ => ⟨_, .move (.imm v)⟩
    | .vstoreQ false m r => isaMemory m fun _ => ⟨_, .move (.vmovqStore r)⟩
    | .vg (.mov d (.mem m)) => memory m fun _ => ⟨_, .move (.load d)⟩
    | .vg (.mov32 d (.mem m)) => memory m fun _ => ⟨_, .move (.load32 d)⟩
    | .vg (.movzx8 d m) => memory m fun _ => ⟨_, .move (.load8 d)⟩
    | .vg (.movzx16 d m) => memory m fun _ => ⟨_, .move (.load16 d)⟩
    | .vg (.movdquLoad d m) => memory m fun _ => ⟨_, .move (.loadX d)⟩
    | .vg (.vmovdquLoad .l128 d m) => memory m fun _ => ⟨_, .move (.loadV d)⟩
    | .vg (.vmovdquLoad .l256 d m) => memory m fun _ => ⟨_, .move (.loadY d)⟩
    | .vg (.store m r) => memory m fun _ => ⟨_, .move (.store r)⟩
    | .vg (.store32 m r) => memory m fun _ => ⟨_, .move (.store32 r)⟩
    | .vg (.store8 m r) => memory m fun _ => ⟨_, .move (.store8 r)⟩
    | .vg (.store16 m r) => memory m fun _ => ⟨_, .move (.store16 r)⟩
    | .vg (.movdquStore m r) => memory m fun _ => ⟨_, .move (.storeX r)⟩
    | .vg (.vmovdquStore .l128 m r) => memory m fun _ => ⟨_, .move (.storeV r)⟩
    | .vg (.vmovdquStore .l256 m r) => memory m fun _ => ⟨_, .move (.storeY r)⟩
    | .vg (.vmovdqu32Load d m) => memory m fun _ => ⟨_, .move (.loadZ d)⟩
    | .vg (.vmovdqu32Store m r) => memory m fun _ => ⟨_, .move (.storeZ r)⟩
    | .vg (.evLoad d m) => memory m fun _ => ⟨_, .evMove (.load d)⟩
    | .vg (.evStore m r) => memory m fun _ => ⟨_, .evMove (.store r)⟩
    | .vg (.e5Load d m) => memory m fun _ => ⟨_, .evMove (.loadZ d)⟩
    | .vg (.e5Store m r) => memory m fun _ => ⟨_, .evMove (.storeZ r)⟩
    | .vg (.e5InsertLoad d r m n) => memory m fun _ => ⟨_, .evMove (.insert d r n)⟩
    | .movdqaLoad d m => extension m fun _ => ⟨_, .load d⟩
    | .xload .movdqa d (.op m) => extension m fun _ => ⟨_, .xload d⟩
    | .xload .paddd d (.op m) => isaMemory m fun _ => ⟨_, .packed (.add d)⟩
    | .xload .paddw d (.op m) => isaMemory m fun _ => ⟨_, .packed (.addW d)⟩
    | .xload .pxor d (.op m) => isaMemory m fun _ => ⟨_, .packed (.xor d)⟩
    | .xload .por d (.op m) => isaMemory m fun _ => ⟨_, .packed (.or d)⟩
    | .xload .pand d (.op m) => isaMemory m fun _ => ⟨_, .packed (.and d)⟩
    | .xload .pandn d (.op m) => isaMemory m fun _ => ⟨_, .packed (.andn d)⟩
    | .xload .pshufb d (.op m) => isaMemory m fun _ => ⟨_, .packed (.shuffle d)⟩
    | .vg (.vbinLoad .vpaddd l d r m) => isaMemory m fun _ => ⟨_, .packed (.vadd l d r)⟩
    | .vg (.vbinLoad .vpaddq l d r m) => isaMemory m fun _ => ⟨_, .packed (.vaddQ l d r)⟩
    | .vg (.vbinLoad .vpaddw l d r m) => isaMemory m fun _ => ⟨_, .packed (.vaddW l d r)⟩
    | .vg (.vbinLoad .vpxor l d r m) => isaMemory m fun _ => ⟨_, .packed (.vxor l d r)⟩
    | .vg (.vbinLoad .vpor l d r m) => isaMemory m fun _ => ⟨_, .packed (.vor l d r)⟩
    | .vg (.vbinLoad .vpand l d r m) => isaMemory m fun _ => ⟨_, .packed (.vand l d r)⟩
    | .vg (.vbinLoad .vpandn l d r m) => isaMemory m fun _ => ⟨_, .packed (.vandn l d r)⟩
    | .vg (.vbinLoad .vpshufb l d r m) => isaMemory m fun _ => ⟨_, .packed (.vshuffle l d r)⟩
    | .movdqaStore m r => extension m fun _ => ⟨_, .store r⟩
    | .vmovdqaLoad l d (.op m) => extension m fun _ => ⟨_, .loadV l d⟩
    | .vmovdqaStore l m r => extension m fun _ => ⟨_, .storeV l r⟩
    | .ps (.movdquLoad d m) => isaMemory m fun _ => ⟨_, .move (.movupsLoad d)⟩
    | .ps (.movdquStore m r) => isaMemory m fun _ => ⟨_, .move (.movupsStore r)⟩
    | .vmovdStore m r => isaMemory m fun _ => ⟨_, .move (.vmovdStore r)⟩
    | _ => none

/-- info: 'Rind.X86_64.Ground.translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms translate

theorem weaken {e : Effects} {P Q : MachineState → Prop} (h : e.All P)
    (f : ∀ a, P a → Q a) : e.All Q := by
  induction e <;> simp only [Kraken.Effects.All] at * <;> first
    | exact f _ h
    | exact h
    | rename_i ih; exact fun v => ih v (h v)
    | rename_i ih; exact ih () h

/-- Functional refinement has no dependency on the leakage policy. -/
theorem Witness.step [Kraken.Labels] {i j} (w : Witness i j) {s t : State} {k}
    (h : Matches s.vg k) (e : exec i s = some t) (p : Std.Rco Int64) :
    (run j k p).All (Result k t p.upper) := by
  cases w with
  | @register _ _ proof _ =>
    obtain ⟨_, _, frame, _, step⟩ := proof h.toRelated e
    obtain ⟨mem, rd, wr⟩ := by simpa only [Prod.mk.injEq] using frame
    apply weaken (step p)
    rintro out ⟨pc, dm, df, rel⟩
    refine ⟨pc, df, ?_, rel, ?_, ?_⟩
    · rw [dm]; exact fun _ => id
    · rw [mem, dm]; exact h.bytes
    · unfold Regions
      rw [rd, wr, dm]
      exact h.regions
  | memory form hs =>
    simp only [exec, Option.map_eq_some_iff] at e
    obtain ⟨_, e, rfl⟩ := e
    obtain ⟨_, _, transfer⟩ := form.access hs h e p
    exact transfer.functional
  | isaMemory form hs =>
    obtain ⟨_, _, transfer⟩ := form.access hs h e p
    exact transfer.functional
  | extension form hs =>
    obtain ⟨_, _, transfer⟩ := form.access hs h e p
    exact transfer.functional

end Rind.X86_64.Ground
