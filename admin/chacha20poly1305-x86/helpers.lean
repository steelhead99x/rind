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

/-- ChaCha20's column round on the block whose rows are `a`, `b`, `c`, and
`d`, one quarter round to each 32-bit lane, then its rows turned so that
the next round's quarter rounds take its diagonals, as the SSE4.1 halves
run it: `t` is scratch for the rotations by 12 and 7, and the `pshufb`
masks rotate by 16 and 8. -/
def colSse (a b c d t : XReg) : List Instr :=
  [x (.bin .paddd a b),
   x (.bin .pxor d a),
   .xload .pshufb d (.sym (k 64)),
   x (.bin .paddd c d),
   x (.bin .pxor b c),
   x (.bin .movdqa t b),
   x (.shift .pslld t 12),
   x (.shift .psrld b 20),
   x (.bin .pxor b t),
   x (.bin .paddd a b),
   x (.bin .pxor d a),
   .xload .pshufb d (.sym (k 32)),
   x (.bin .paddd c d),
   x (.bin .pxor b c),
   x (.bin .movdqa t b),
   x (.shift .pslld t 7),
   x (.shift .psrld b 25),
   x (.bin .pxor b t),
   x (.palignr b b 4),
   x (.palignr c c 8),
   x (.palignr d d 12)]

/-- ChaCha20's diagonal round on a block whose rows `colSse` turned, then
its rows turned back. -/
def diagSse (a b c d t : XReg) : List Instr :=
  [x (.bin .paddd a b),
   x (.bin .pxor d a),
   .xload .pshufb d (.sym (k 64)),
   x (.bin .paddd c d),
   x (.bin .pxor b c),
   x (.bin .movdqa t b),
   x (.shift .pslld t 12),
   x (.shift .psrld b 20),
   x (.bin .pxor b t),
   x (.bin .paddd a b),
   x (.bin .pxor d a),
   .xload .pshufb d (.sym (k 32)),
   x (.bin .paddd c d),
   x (.bin .pxor b c),
   x (.bin .movdqa t b),
   x (.shift .pslld t 7),
   x (.shift .psrld b 25),
   x (.bin .pxor b t),
   x (.palignr b b 12),
   x (.palignr c c 8),
   x (.palignr d d 4)]

/-- `colSse` as the AVX2 halves run it, on two blocks at once, one in each
128-bit lane of the `ymm` registers. -/
def colAvx2 (a b c d t : XReg) : List Instr :=
  [v (.vbin .vpaddd .l256 a a b),
   v (.vbin .vpxor .l256 d d a),
   .vbinSym .vpshufb .l256 d d (k 64),
   v (.vbin .vpaddd .l256 c c d),
   v (.vbin .vpxor .l256 b b c),
   v (.vshift .psrld .l256 t b 20),
   v (.vshift .pslld .l256 b b 12),
   v (.vbin .vpxor .l256 b b t),
   v (.vbin .vpaddd .l256 a a b),
   v (.vbin .vpxor .l256 d d a),
   .vbinSym .vpshufb .l256 d d (k 32),
   v (.vbin .vpaddd .l256 c c d),
   v (.vbin .vpxor .l256 b b c),
   v (.vshift .pslld .l256 t b 7),
   v (.vshift .psrld .l256 b b 25),
   v (.vbin .vpxor .l256 b b t),
   v (.vpalignr .l256 d d d 12),
   v (.vpalignr .l256 c c c 8),
   v (.vpalignr .l256 b b b 4)]

/-- `diagSse` as the AVX2 halves run it. -/
def diagAvx2 (a b c d t : XReg) : List Instr :=
  [v (.vbin .vpaddd .l256 a a b),
   v (.vbin .vpxor .l256 d d a),
   .vbinSym .vpshufb .l256 d d (k 64),
   v (.vbin .vpaddd .l256 c c d),
   v (.vbin .vpxor .l256 b b c),
   v (.vshift .psrld .l256 t b 20),
   v (.vshift .pslld .l256 b b 12),
   v (.vbin .vpxor .l256 b b t),
   v (.vbin .vpaddd .l256 a a b),
   v (.vbin .vpxor .l256 d d a),
   .vbinSym .vpshufb .l256 d d (k 32),
   v (.vbin .vpaddd .l256 c c d),
   v (.vbin .vpxor .l256 b b c),
   v (.vshift .pslld .l256 t b 7),
   v (.vshift .psrld .l256 b b 25),
   v (.vbin .vpxor .l256 b b t),
   v (.vpalignr .l256 d d d 4),
   v (.vpalignr .l256 c c c 8),
   v (.vpalignr .l256 b b b 12)]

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

