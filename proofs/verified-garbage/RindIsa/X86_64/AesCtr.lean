-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.X86_64.Vpaes
@[expose] public section

/-!
# The AES-NI counter mode of `aes_ctr.rs`

`prog n` is `xor_ctr5` for `n` 5 and `xor_ctr8` for `n` 8. The `n` blocks of
data are at RDI, the RCX round keys at RSI, and the counter block in RAX and
RDX, its first eight bytes in RAX. Block `i` of the keystream is in XMM`i`.

XMM9 reverses the bytes of each half of a register, which puts the counter's
last four bytes in a doubleword that `paddd` adds XMM10's one to. XMM8 holds
the counter, then each round key and each block of data.
-/

namespace Rind.X86_64.AesCtr
open VG VG.X86_64
open Rind.X86_64.Vpaes (m x)

def alu (op : AluOp) (d : Reg) (src : Src) : Instr := .vg (.alu op d src)

/-- The register of block `i`, below 8. -/
def lane : Nat → XReg
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6 | _ => .xmm7

/-- The rounds of the loop in RCX, the two constants, and the first counter
block, in XMM0 as it is and in XMM8 with its halves reversed. -/
def enter : List Instr :=
  [alu .sub .rcx (.imm 2),
   .vg (.movImm64 .r8 0x0001020304050607), .vg (.xop (.movq .xmm9 .r8)),
   .vg (.movImm64 .r8 0x08090a0b0c0d0e0f), .vg (.xop (.movq .xmm8 .r8)), x .punpcklqdq .xmm9 .xmm8,
   .vg (.mov32 .r8 (.imm 1)), .vg (.xop (.movq .xmm8 .r8)), x .pxor .xmm10 .xmm10, x .punpcklqdq .xmm10 .xmm8,
   .vg (.xop (.movq .xmm0 .rax)), .vg (.xop (.movq .xmm8 .rdx)), x .punpcklqdq .xmm0 .xmm8,
   x .movdqa .xmm8 .xmm0, x .pshufb .xmm8 .xmm9]

/-- Counter blocks 1 to `n`. -/
def counts : Nat → List Instr
  | 0 => []
  | i + 1 => counts i ++ [x .paddd .xmm8 .xmm10, x .movdqa (lane (i + 1)) .xmm8, x .pshufb (lane (i + 1)) .xmm9]

/-- Load block `i` at `r` to XMM8. -/
def load (r : Reg) (i : Nat) : Instr := .vg (.movdquLoad .xmm8 (m r (16 * i)))

/-- `op` with XMM8 on the first `n` blocks. -/
def each (op : XBinOp) : Nat → List Instr
  | 0 => []
  | i + 1 => each op i ++ [x op (lane i) .xmm8]

/-- The next round, and whether another one follows. -/
def round (n : Nat) : List Instr :=
  alu .add .rsi (.imm 16) :: load .rsi 0 :: (each .aesenc n ++ [alu .sub .rcx (.imm 1)])

/-- The first `n` blocks of data, each with its keystream added. -/
def outputs : Nat → List Instr
  | 0 => []
  | i + 1 => outputs i ++ [load .rdi i, x .pxor (lane i) .xmm8, .vg (.movdquStore (m .rdi (16 * i)) (lane i))]

def prog (n : Nat) : Prog isa :=
  .seq (.block (enter ++ (counts (n - 1) ++ load .rsi 0 :: each .pxor n))) <|
  .seq (.loop (.block (round n)) (.vg .ne)) <|
  .block (load .rsi 1 :: (each .aesenclast n ++ outputs n))

end Rind.X86_64.AesCtr
