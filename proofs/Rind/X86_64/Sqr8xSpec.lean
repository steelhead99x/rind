module
public import Rind.X86_64.Sqr8xAsm
public import Rind.X86_64.Sqrx8xSpec
@[expose] public section

/-! # bn_sqr8x_internal's contract, and its phases'

The internal routine runs on its caller's frame, at `fp`, its stack pointer, laid out as `bn_sqrx8x_internal`'s
(`Sqrx8xSpec`): the return address at word 0, slots at words 1 to 6, `n0` at slot 5, and from word 7, byte 56,
`t`'s `2k + 2` words. The routine writes slots 1 and 2 and `t`. It squares `a`'s `k` words into `t`'s `2k`, then
reduces them by `n` eight words at a time, keeping each pass's eight multipliers in `t`'s first eight words, which
it no longer needs: `t`'s upper `k` words and `rax` are then `(a² + Q·n) / 2^(64k)` for some `Q < 2^(64k)`.

Its phases: the triangle of products `a_i·a_j`, `i < j`, two rows at a time (`entry`, `first`, `firstEnd`, the
passes, and `triEndA`, `triEnd` up to its last store of them); the shift and add of the squares (`triEndB`, the
rest of `triEnd`, `shift`'s loop, and `shiftEnd`); and the reduction (`redPass`'s loop). The phases' contracts
are `TriPost`, `RedPre`, and `RedPost`; each is relative to the routine's entry state `s₀`, so that they chain. -/

open VG VG.X86_64 Rind.X86_64.Mul4x rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.sqrx8x

namespace rind.x86_64.sqr8x

/-- `triEnd` up to its last store of the triangle: the last two row pairs' products, and `t`'s top word zero. -/
def triEndA : List Rind.X86_64.Instr :=
  [.vg (.mov .r14 (.mem (m .rsi (-32)))),
   .lea .rdi (mx .rsp .r9 2 56),
   .vg (.mov .rax (.mem (m .rsi (-24)))),
   .lea .rdi (mx .rdi .rbp 1 (-32)),
   .vg (.mov .rbx (.mem (m .rsi (-16)))),
   .vg (.mov .r15 (.reg .rax)),
   .vg (.mul .r14),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.mul .r14),
   .vg (.alu .add .r11 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.store (m .rdi (-24)) .r10),
   .vg (.mov .r10 (.reg .rdx)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.alu .add .r11 (.reg .r13)),
   .vg (.mov .rbx (.mem (m .rsi (-8)))),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.mul .r15),
   .vg (.alu .add .r12 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.store (m .rdi (-16)) .r11),
   .vg (.mov .r13 (.reg .rdx)),
   .vg (.alu .adc .r13 (.imm 0)),
   .vg (.mul .r14),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.alu .add .r10 (.reg .r12)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.store (m .rdi (-8)) .r10),
   .vg (.mul .r15),
   .vg (.alu .add .r13 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rsi (-16)))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r13 (.reg .r11)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.store (m .rdi 0) .r13),
   .vg (.mov .r12 (.reg .rdx)),
   .vg (.store (m .rdi 8) .rdx),
   .vg (.mul .rbx),
   .vg (.alu .add .rbp (.imm 16)),
   .vg (.alu .xor .r14 (.reg .r14)),
   .vg (.alu .sub .rbp (.reg .r9)),
   .vg (.alu .xor .r15 (.reg .r15)),
   .vg (.alu .add .rax (.reg .r12)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.store (m .rdi 8) .rax),
   .vg (.store (m .rdi 16) .rdx),
   .vg (.store (m .rdi 24) .r15)]

/-- The rest of `triEnd`: `t`'s first four words doubled plus the squares of `a`'s first two words, loading `a`'s
third for the shift loop. It takes word 0 as zero rather than reading it, since the triangle starts at word 1. -/
def triEndB : List Rind.X86_64.Instr :=
  [.vg (.mov .rax (.mem (mx .rsi .rbp 1 (-16)))),
   .lea .rdi (m .rsp 56),
   .vg (.alu .xor .r10 (.reg .r10)),
   .vg (.mov .r11 (.mem (m .rdi 8))),
   .lea .r12 (mx .r14 .r10 2 0),
   .vg (.shift .shr .r10 63),
   .lea .r13 (mx .rcx .r11 2 0),
   .vg (.shift .shr .r11 63),
   .vg (.alu .or .r13 (.reg .r10)),
   .vg (.mov .r10 (.mem (m .rdi 16))),
   .vg (.mov .r14 (.reg .r11)),
   .vg (.mul .rax),
   .neg .r15,
   .vg (.mov .r11 (.mem (m .rdi 24))),
   .vg (.alu .adc .r12 (.reg .rax)),
   .vg (.mov .rax (.mem (mx .rsi .rbp 1 (-8)))),
   .vg (.store (m .rdi 0) .r12),
   .vg (.alu .adc .r13 (.reg .rdx)),
   .lea .rbx (mx .r14 .r10 2 0),
   .vg (.store (m .rdi 8) .r13),
   .vg (.alu .sbb .r15 (.reg .r15)),
   .vg (.shift .shr .r10 63),
   .lea .r8 (mx .rcx .r11 2 0),
   .vg (.shift .shr .r11 63),
   .vg (.alu .or .r8 (.reg .r10)),
   .vg (.mov .r10 (.mem (m .rdi 32))),
   .vg (.mov .r14 (.reg .r11)),
   .vg (.mul .rax),
   .neg .r15,
   .vg (.mov .r11 (.mem (m .rdi 40))),
   .vg (.alu .adc .rbx (.reg .rax)),
   .vg (.mov .rax (.mem (mx .rsi .rbp 1 0))),
   .vg (.store (m .rdi 16) .rbx),
   .vg (.alu .adc .r8 (.reg .rdx)),
   .lea .rbp (m .rbp 16),
   .vg (.store (m .rdi 24) .r8),
   .vg (.alu .sbb .r15 (.reg .r15)),
   .lea .rdi (m .rdi 64),
   .jmpAlign 32]

theorem triEnd_split : Rind.X86_64.Sqr8x.triEnd = triEndA ++ triEndB := rfl

/-- The registers the routine may change: all the general-purpose ones but `rsp`. -/
abbrev allRegs : List Reg :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- The routine's entry: its caller's `call` leaves the stack pointer at `fp`, `ap` in `rsi`, `8k` in `r9`, and
`-8k` in `r10`, with `Sqrx8xSpec`'s `Ctx`: `k` a multiple of eight from eight, below `2^29`; the arrays and the
frame apart; `a`'s and `n`'s words; `n0 = -n⁻¹ mod 2^64` at slot 5; `n`'s and `-8k`'s in `xmm2` and `xmm3`; and `n`
ending below the top of the address space, as no Rust slice's end is null, since the reduction compares a pointer
into `n` with its end. -/
structure InPre (s : S) (k : Nat) (ap np fp : Addr) (a n : Nat → BitVec 64) (n0 : BitVec 64) : Prop where
  ctx : Ctx s k ap np fp a n n0
  rsp : s.vg.gpr .rsp = fp
  rsi : s.vg.gpr .rsi = ap
  r9 : s.vg.gpr .r9 = BitVec.ofNat 64 (8 * k)
  r10 : s.vg.gpr .r10 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)
  nEnd : np.toNat + 8 * k < 2 ^ 64

/-- The routine's result: `t`'s upper `k` words and `rax`, a bit, times `2^(64k)` are `a² + Q·n` for some
`Q < 2^(64k)`; `rdi` is the end of `t`'s `2k` words, `r9` `-8k`, and `rbp` `np`, which its callers read; memory is
as it was but in slots 1 to 4 and `t`; and the stack pointer, the XMM registers, and the regions are as they
were. -/
structure InPost (s s' : S) (k : Nat) (np fp : Addr) (a n : Nat → BitVec 64) : Prop where
  mont : ∃ Q, Q < 2 ^ (64 * k) ∧
    (val (fun i => tw s'.vg.mem fp (k + i)) k + (s'.vg.gpr .rax).toNat * 2 ^ (64 * k)) * 2 ^ (64 * k) =
      val a k * val a k + Q * val n k
  rax : (s'.vg.gpr .rax).toNat ≤ 1
  rdi : s'.vg.gpr .rdi = wa fp (2 * k + 7)
  r9 : s'.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)
  rbp : s'.vg.gpr .rbp = np
  keeps : Keeps s.vg.mem s'.vg.mem fp k
  frame : Frame s s' allRegs

/-! ## The triangle's contract -/

/-- Row `i` of the triangle: `a_i` times the words of `a` above it, `∑ j > i, a_j·2^(64(j - i - 1))`. -/
def rowT (a : Nat → BitVec 64) (k i : Nat) : Nat := (a i).toNat * val (fun j => a (i + 1 + j)) (k - i - 1)

/-- The first `r` rows of the triangle, each at its weight: `∑ i < r, ∑ j, i < j < k, a_i·a_j·2^(64(i + j))`. -/
def crossTo (a : Nat → BitVec 64) (k : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => crossTo a k r + rowT a k r * 2 ^ (64 * (2 * r + 1))

/-- The triangle's products, `∑ i < j < k, a_i·a_j·2^(64(i + j))`. -/
abbrev cross (a : Nat → BitVec 64) (k : Nat) : Nat := crossTo a k k

/-- The triangle's result, where the shift and add starts, which `triEndA` leaves: `t`'s words 1 to `2k - 2`
are the triangle's products over `2^64`, its word `2k - 1` zero; `rsi` at `a`'s end, `rbp` `16 - 8k`, `rcx`,
`r14`, and `r15` zero, `r9` `8k`; and memory and the registers as `Keeps` and `Frame` allow. -/
structure TriPost (s₀ s : S) (k : Nat) (ap np fp : Addr) (a n : Nat → BitVec 64) (n0 : BitVec 64) : Prop where
  ctx : Ctx s k ap np fp a n n0
  rsp : s.vg.gpr .rsp = fp
  rsi : s.vg.gpr .rsi = wa ap k
  rbp : s.vg.gpr .rbp = BitVec.ofNat 64 (2 ^ 64 - 8 * k + 16)
  rcx : s.vg.gpr .rcx = 0
  r9 : s.vg.gpr .r9 = BitVec.ofNat 64 (8 * k)
  r14 : s.vg.gpr .r14 = 0
  r15 : s.vg.gpr .r15 = 0
  tri : val (fun i => tw s.vg.mem fp (1 + i)) (2 * k - 2) * 2 ^ 64 = cross a k
  top : tw s.vg.mem fp (2 * k - 1) = 0
  keeps : Keeps s₀.vg.mem s.vg.mem fp k
  frame : Frame s₀ s allRegs

/-! ## The reduction's contract -/

/-- The reduction's entry, which the shift and add leaves: `t`'s `2k` words are `A`; `rdi` at `t`'s upper half,
`rdx` at its end, `r9` `-8k`, `rbp` at `n`, `rax` zero; slot 1 `n`'s end, and slot 2 `t`'s end; and memory and the
registers as `Keeps` and `Frame` allow. -/
structure RedPre (s₀ s : S) (k : Nat) (ap np fp : Addr) (a n : Nat → BitVec 64) (n0 : BitVec 64) (A : Nat) : Prop
    where
  ctx : Ctx s k ap np fp a n n0
  rsp : s.vg.gpr .rsp = fp
  rdi : s.vg.gpr .rdi = wa fp (k + 7)
  rdx : s.vg.gpr .rdx = wa fp (2 * k + 7)
  r9 : s.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)
  rbp : s.vg.gpr .rbp = np
  rax : s.vg.gpr .rax = 0
  s1 : s.vg.mem.readW (wa fp 1) 64 = wa np k
  s2 : s.vg.mem.readW (wa fp 2) 64 = wa fp (2 * k + 7)
  val : val (tw s.vg.mem fp) (2 * k) = A
  keeps : Keeps s₀.vg.mem s.vg.mem fp k
  frame : Frame s₀ s allRegs

/-- The reduction's result, as `InPost`'s, of `A` for `a²`. -/
structure RedPost (s₀ s' : S) (k : Nat) (np fp : Addr) (n : Nat → BitVec 64) (A : Nat) : Prop where
  mont : ∃ Q, Q < 2 ^ (64 * k) ∧
    (val (fun i => tw s'.vg.mem fp (k + i)) k + (s'.vg.gpr .rax).toNat * 2 ^ (64 * k)) * 2 ^ (64 * k) =
      A + Q * val n k
  rax : (s'.vg.gpr .rax).toNat ≤ 1
  rdi : s'.vg.gpr .rdi = wa fp (2 * k + 7)
  r9 : s'.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)
  rbp : s'.vg.gpr .rbp = np
  keeps : Keeps s₀.vg.mem s'.vg.mem fp k
  frame : Frame s₀ s' allRegs

end rind.x86_64.sqr8x
