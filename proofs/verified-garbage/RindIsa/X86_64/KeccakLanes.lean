-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# The blocks of `sha3_keccak_lanes`

Four or eight Keccak-f[1600] states, lane `k` of each in one vector register or one row of memory.

`round` is one round on registers 0 to 24, with 25 to 31 as scratch, which `permute4` and `permute8`
run 24 times at their own widths. The other blocks only move 64-bit words: `digests4` and `digests8`
write out each state's first four lanes, and `interleave` and `deinterleave` transpose eight states.
Each ends in `vzeroupper`.
-/

namespace Rind.X86_64.KeccakLanes

open VG VG.X86_64

/-- `zmm0`–`zmm15` by number. -/
def x : Nat → XReg
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5
  | 6 => .xmm6 | 7 => .xmm7 | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11
  | 12 => .xmm12 | 13 => .xmm13 | 14 => .xmm14 | _ => .xmm15

/-- `zmm0`–`zmm31` by number. -/
def v : Nat → VReg
  | 16 => .hi .xmm16 | 17 => .hi .xmm17 | 18 => .hi .xmm18 | 19 => .hi .xmm19
  | 20 => .hi .xmm20 | 21 => .hi .xmm21 | 22 => .hi .xmm22 | 23 => .hi .xmm23
  | 24 => .hi .xmm24 | 25 => .hi .xmm25 | 26 => .hi .xmm26 | 27 => .hi .xmm27
  | 28 => .hi .xmm28 | 29 => .hi .xmm29 | 30 => .hi .xmm30 | 31 => .hi .xmm31
  | n => .lo (x n)

def m (r : Reg) (disp : Nat) : MemOp := { base := r, disp := disp }

/-! ## The round -/

/-- What a round's instructions do to each 64-bit element, their operands numbering registers. -/
inductive Op
  /-- `d := a` -/
  | mov (d a : Nat)
  /-- `d := a ^ b` -/
  | xor (d a b : Nat)
  /-- `d := d ^ a ^ b` -/
  | xor3 (d a b : Nat)
  /-- `d := d ^ (!a & b)` -/
  | chi (d a b : Nat)
  /-- `d := a` rotated right by `n` -/
  | ror (d a n : Nat)
  /-- `d :=` the round constant, which RSI points at four of -/
  | rc (d : Nat)
  deriving DecidableEq, Repr

/-- θ, ρ, χ and ι in place, the steps interleaved, then π as one cycle of 24 moves. -/
def round : List Op := [
  .mov 25 0, .xor3 25 5 10, .mov 27 2, .xor3 27 7 12, .mov 26 1, .xor3 26 6 11, .mov 29 4,
  .xor3 29 9 14, .mov 28 3, .xor3 28 8 13, .xor3 25 15 20, .xor3 27 17 22, .xor3 26 16 21,
  .xor3 29 19 24, .xor3 28 18 23, .ror 30 29 63, .xor3 3 27 30, .xor3 8 27 30, .xor3 18 27 30,
  .ror 3 3 36, .ror 8 8 9, .ror 18 18 43, .xor3 13 27 30, .xor3 23 27 30, .ror 13 13 39,
  .ror 27 27 63, .ror 23 23 8, .xor3 16 25 27, .ror 16 16 19, .xor3 21 25 27, .ror 21 21 62,
  .xor3 6 25 27, .xor3 1 25 27, .xor3 11 25 27, .ror 6 6 20, .ror 25 25 63, .xor3 9 28 25,
  .xor3 14 28 25, .xor3 24 28 25, .xor3 19 28 25, .xor3 4 28 25, .ror 28 28 63, .ror 9 9 44,
  .xor3 22 26 28, .ror 22 22 3, .xor3 2 26 28, .ror 14 14 25, .xor3 12 26 28, .ror 2 2 2,
  .xor3 7 26 28, .xor3 17 26 28, .ror 26 26 63, .xor3 10 29 26, .xor3 15 29 26, .xor3 0 29 26,
  .xor3 20 29 26, .xor3 5 29 26, .ror 10 10 61, .mov 30 3, .mov 31 9, .chi 3 9 10, .chi 9 10 16,
  .chi 10 16 22, .chi 16 22 30, .chi 22 30 31, .ror 15 15 23, .ror 24 24 50, .mov 30 2, .mov 31 8,
  .chi 2 8 14, .chi 8 14 15, .chi 14 15 21, .chi 15 21 30, .chi 21 30 31, .ror 12 12 21, .mov 30 0,
  .mov 31 6, .chi 0 6 12, .chi 6 12 18, .chi 12 18 24, .chi 18 24 30, .chi 24 30 31, .rc 31,
  .xor 0 0 31, .ror 1 1 63, .ror 19 19 56, .ror 7 7 58, .ror 20 20 46, .mov 30 1, .mov 31 7,
  .chi 1 7 13, .chi 7 13 19, .chi 13 19 20, .chi 19 20 30, .chi 20 30 31, .ror 11 11 54,
  .ror 4 4 37, .ror 17 17 49, .ror 5 5 28, .mov 30 4, .mov 31 5, .chi 4 5 11, .chi 5 11 17,
  .chi 11 17 23, .chi 17 23 30, .chi 23 30 31, .mov 30 1, .mov 1 6, .mov 6 9, .mov 9 22,
  .mov 22 14, .mov 14 20, .mov 20 2, .mov 2 12, .mov 12 13, .mov 13 19, .mov 19 23, .mov 23 15,
  .mov 15 4, .mov 4 24, .mov 24 21, .mov 21 8, .mov 8 16, .mov 16 5, .mov 5 3, .mov 3 18,
  .mov 18 17, .mov 17 11, .mov 11 7, .mov 7 10, .mov 10 30]

/-- The two vector widths: four states in YMM registers, and eight in ZMM. -/
inductive Width | y | z
  deriving DecidableEq, Repr

/-- The states a register holds a lane of. -/
def Width.states : Width → Nat | .y => 4 | .z => 8

def Width.op : Width → Op → Instr
  | .y, .mov d a => .vg (.eop (.vmovdqa64 (v d) (v a)))
  | .z, .mov d a => .vg (.e5op (.vmovdqa64 (v d) (v a)))
  | .y, .xor d a b => .vg (.eop (.bin .vpxorq (v d) (v a) (v b)))
  | .z, .xor d a b => .vg (.e5op (.bin .vpxorq (v d) (v a) (v b)))
  | .y, .xor3 d a b => .vg (.eop (.vpternlogq (v d) (v a) (v b) 0x96))
  | .z, .xor3 d a b => .vg (.e5op (.vpternlogq (v d) (v a) (v b) 0x96))
  | .y, .chi d a b => .vg (.eop (.vpternlogq (v d) (v a) (v b) 0xD2))
  | .z, .chi d a b => .vg (.e5op (.vpternlogq (v d) (v a) (v b) 0xD2))
  | .y, .ror d a n => .vg (.eop (.vprorq (v d) (v a) (BitVec.ofNat 8 n)))
  | .z, .ror d a n => .vg (.e5op (.vprorq (v d) (v a) (BitVec.ofNat 8 n)))
  | .y, .rc d => .vg (.evLoad (v d) (m .rsi 0))
  | .z, .rc d => .vg (.e5Broadcast (v d) (m .rsi 0))

/-- Load register `k` from row `k` at RDI. -/
def Width.load : Width → Nat → Instr
  | .y, k => .vg (.evLoad (v k) (m .rdi (32 * k)))
  | .z, k => .vg (.e5Load (v k) (m .rdi (64 * k)))

/-- Store register `k` to row `k` at RDI. -/
def Width.store : Width → Nat → Instr
  | .y, k => .vg (.evStore (m .rdi (32 * k)) (v k))
  | .z, k => .vg (.e5Store (m .rdi (64 * k)) (v k))

/-- Load the first `i` lanes and zero the others. -/
def loads (w : Width) (i : Nat) : List Instr :=
  (List.range i).map w.load ++ (List.range' i (25 - i)).map fun k => w.op (.xor k k k)

/-- Store the first `o` lanes. -/
def stores (w : Width) (o : Nat) : List Instr :=
  (List.range o).map w.store ++ [.vg (.vop .vzeroupper)]

/-- Skip the byte shuffles before the round constants, and count 24 rounds. -/
def enter : List Instr := [.vg (.alu .add .rsi (.imm 64)), .vg (.mov32 .rax (.imm 24))]

def pass (w : Width) : List Instr :=
  round.map w.op ++ [.vg (.alu .add .rsi (.imm 32)), .vg (.alu32 .sub .rax (.imm 1))]

/-- The permutation at width `w` of states whose first `i` lanes are at RDI and the rest zero, whose
first `o` lanes it writes back. -/
def prog (w : Width) (i o : Nat) : Prog isa :=
  .seq (.block (loads w i ++ enter)) (.seq (.loop (.block (pass w)) (.vg .ne)) (.block (stores w o)))

def permute4 : Prog isa := prog .y 25 25
def permute8 : Prog isa := prog .z 25 25
def absorb8 : Prog isa := prog .z 17 4

/-! ## Moving words -/

/-- Pair adjacent states within each half, then join corresponding halves. -/
def transposeOps : List VOp := [
  .vbin .vpunpcklqdq .l256 .xmm4 .xmm0 .xmm1,
  .vbin .vpunpckhqdq .l256 .xmm5 .xmm0 .xmm1,
  .vbin .vpunpcklqdq .l256 .xmm6 .xmm2 .xmm3,
  .vbin .vpunpckhqdq .l256 .xmm7 .xmm2 .xmm3,
  .vperm2i128 .xmm0 .xmm4 .xmm6 0x20,
  .vperm2i128 .xmm1 .xmm5 .xmm7 0x20,
  .vperm2i128 .xmm2 .xmm4 .xmm6 0x31,
  .vperm2i128 .xmm3 .xmm5 .xmm7 0x31]

/-- Transpose the four words at RSI plus `at_ j`, for `j` from 0 to 3, into digests at RDI. -/
def digests (at_ : Nat → Nat) (out : Nat) : List Instr :=
  (List.range 4).map (fun j => .vg (.vmovdquLoad .l256 (x j) (m .rsi (at_ j)))) ++
    transposeOps.map (fun op => .vg (.vop op)) ++
    (List.range 4).map fun j => .vg (.vmovdquStore .l256 (m .rdi (out + 32 * j)) (x j))

def digests4 : Prog isa := .block (digests (32 * ·) 0 ++ [.vg (.vop .vzeroupper)])

def digests8 : Prog isa :=
  .block (digests (64 * ·) 0 ++ digests (64 * · + 32) 128 ++ [.vg (.vop .vzeroupper)])

/-- The 8x8 transpose of `zmm0`–`zmm7` into `zmm8`–`zmm15`: pair adjacent registers' words, then
transpose the 4x4 matrices of 128-bit pairs in two steps. -/
def transpose : List Instr :=
  let lo (d a b : Nat) : Instr := .zv (.bin .vpunpcklqdq (v d) (v a) (v b))
  let hi (d a b : Nat) : Instr := .zv (.bin .vpunpckhqdq (v d) (v a) (v b))
  let sh (d a b : Nat) (n : BitVec 8) : Instr := .vshufi64x2 (x d) (x a) (x b) n
  [lo 8 0 1, hi 9 0 1, lo 10 2 3, hi 11 2 3, lo 12 4 5, hi 13 4 5, lo 14 6 7, hi 15 6 7,
   sh 0 8 10 0x44, sh 1 8 10 0xEE, sh 2 12 14 0x44, sh 3 12 14 0xEE,
   sh 4 9 11 0x44, sh 5 9 11 0xEE, sh 6 13 15 0x44, sh 7 13 15 0xEE,
   sh 8 0 2 0x88, sh 9 4 6 0x88, sh 10 0 2 0xDD, sh 11 4 6 0xDD,
   sh 12 1 3 0x88, sh 13 5 7 0x88, sh 14 1 3 0xDD, sh 15 5 7 0xDD]

/-- Transpose eight rows of eight words at RSI, row `j` at `src j`, to `dst j` at RDI. -/
def square (src dst : Nat → Nat) : List Instr :=
  (List.range 8).map (fun j => .vg (.e5Load (v j) (m .rsi (src j)))) ++ transpose ++
    (List.range 8).map fun j => .vg (.e5Store (m .rdi (dst j)) (v (8 + j)))

/-- Copy words `src j` at RSI to `dst j` at RDI. -/
def copy (src dst : Nat → Nat) : List Instr :=
  (List.range 8).flatMap fun j =>
    [.vg (.mov .rax (.mem (m .rsi (src j)))), .vg (.store (m .rdi (dst j)) .rax)]

def interleave : Prog isa :=
  .block (((List.range 3).flatMap fun g => square (fun j => 200 * j + 64 * g) fun i => 512 * g + 64 * i) ++
    copy (fun j => 200 * j + 192) (fun j => 1536 + 8 * j) ++ [.vg (.vop .vzeroupper)])

def deinterleave : Prog isa :=
  .block (((List.range 3).flatMap fun g => square (fun i => 512 * g + 64 * i) fun j => 200 * j + 64 * g) ++
    copy (fun j => 1536 + 8 * j) (fun j => 200 * j + 192) ++ [.vg (.vop .vzeroupper)])

end Rind.X86_64.KeccakLanes
