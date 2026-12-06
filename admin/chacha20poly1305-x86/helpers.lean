/-- `[b + d]` -/
def m (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

/-- `[b + i + d]` -/
def mi (b i : Reg) (d : Int) : MemOp := { base := b, index := some i, disp := d }

/-- `d` bytes past the static of constants, RIP-relative. -/
def k (d : Int) : SymOp := { name := constsName, disp := d }

/-- An SSE instruction. -/
def x (o : XOp) : Instr := .vg (.xop o)

/-- An AVX instruction. -/
def v (o : VOp) : Instr := .vg (.vop o)

/-- The programs in order. -/
def seqs : List (Prog isa) → Prog isa
  | [] => .block []
  | [a] => a
  | a :: r => .seq a (seqs r)

/-- Multiply the accumulator by `r`, the words at `rbp`, with `mulx`, into
`(r13, r14, r15, r9)`, then add five times all of it above bit 130 to the
rest: aws-lc's `poly_mul_mulx`, as `PolyHashAd.mul` is its `poly_mul`. -/
def polyMulx : List Instr :=
  [.vg (.mov .rdx (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rdx)),
   .vg (.mulx .r14 .r13 (.reg .r10)),
   .vg (.mulx .rdx .rax (.reg .r11)),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   .vg (.mov .rdx (.mem (m .rbp 8))),
   .vg (.mulx .rax .r10 (.reg .r10)),
   .vg (.alu .add .r14 (.reg .r10)),
   .vg (.mulx .r9 .r11 (.reg .r11)),
   .vg (.alu .adc .r15 (.reg .r11)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.imul .rdx .r12),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0))]

