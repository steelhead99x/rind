-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

module
public import RindIsa.X86_64
@[expose] public section

/-! The AVX2 inline assembly in `low::x86_64::mldsa_*`, following the macros
in s2n-bignum's x86/mldsa. XReg names the full YMM register at length l256.
The block includes ENDBR64 and VZEROUPPER. Rust supplies the return. -/

namespace Rind.X86_64.MlDsa

open VG VG.X86_64

def load (d : XReg) (base : Reg) (off : Nat) : Instr :=
  .vmovdqaLoad .l256 d (.op { base, disp := off })

def store (off : Nat) (r : XReg) : Instr :=
  .vmovdqaStore .l256 { base := .rdi, disp := off } r

def v (op : VOp) : Instr := .vg (.vop op)
def bin (op : VBinOp) (d a b : XReg) := v (.vbin op .l256 d a b)
def mul := Instr.mulD .vpmuldq
def dupHi := Instr.vmovsdup true
def shr (d r : XReg) := v (.vshift .psrlq .l256 d r 32)
def blend (d a b : XReg) := v (.vpblendd .l256 d a b 0xaa)

def regs : List XReg := [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]
def loads (off stride : Nat) : List Instr :=
  regs.zipIdx.map fun (r, i) => load r .rdi (off + stride * i)
def stores (off stride : Nat) (rs : List XReg) : List Instr :=
  rs.zipIdx.map fun (r, i) => store (off + stride * i) r

/-! ## NTT and inverse NTT -/

def shuffle8 (a b c : XReg) : List Instr :=
  [v (.vperm2i128 c a b 0x20), v (.vperm2i128 b a b 0x31)]

def shuffle4 (a b c : XReg) : List Instr :=
  [bin .vpunpcklqdq c a b, bin .vpunpckhqdq b a b]

def shuffle2 (a b c : XReg) : List Instr :=
  [.vmovsdup false c b, blend c a c, shr a a, blend b a b]

/-- The two parallel tables start at words 32 and 328 in qdata. -/
def broadcast (i : Nat) : List Instr :=
  [.vpbroadcastdLoad .xmm1 { base := .rsi, disp := 4 * (32 + i) },
   .vpbroadcastdLoad .xmm2 { base := .rsi, disp := 4 * (328 + i) }]

def zetas (i : Nat) : List Instr :=
  [load .xmm1 .rsi (4 * (32 + i)), load .xmm2 .rsi (4 * (328 + i))]

def splitZetas (i : Nat) : List Instr :=
  zetas i ++ [shr .xmm10 .xmm1, dupHi .xmm15 .xmm2]

def butterfly (l h : XReg) (oddLo : XReg := .xmm1) (oddHi : XReg := .xmm2) : List Instr :=
  [mul .xmm13 h .xmm1, dupHi .xmm12 h, mul .xmm14 .xmm12 oddLo,
   mul h h .xmm2, mul .xmm12 .xmm12 oddHi, mul .xmm13 .xmm13 .xmm0, mul .xmm14 .xmm14 .xmm0,
   dupHi h h, blend h h .xmm12, bin .vpsubd .xmm12 l h, bin .vpaddd l l h,
   dupHi .xmm13 .xmm13, blend .xmm13 .xmm13 .xmm14,
   bin .vpaddd h .xmm12 .xmm13, bin .vpsubd l l .xmm13]

def firstLayer : List Instr :=
  butterfly .xmm4 .xmm8 ++ butterfly .xmm5 .xmm9 ++
  butterfly .xmm6 .xmm10 ++ butterfly .xmm7 .xmm11

def levels0t1 (i : Nat) : List Instr :=
  broadcast 1 ++ loads (32 * i) 128 ++ firstLayer ++
  broadcast 2 ++ butterfly .xmm4 .xmm6 ++ butterfly .xmm5 .xmm7 ++
  broadcast 3 ++ butterfly .xmm8 .xmm10 ++ butterfly .xmm9 .xmm11 ++ stores (32 * i) 128 regs

def levels2t7 (i : Nat) : List Instr :=
  let k := 8 * i
  let bf := fun l h => butterfly l h .xmm10 .xmm15
  loads (256 * i) 32 ++ broadcast (4 + i) ++ firstLayer ++
  shuffle8 .xmm4 .xmm8 .xmm3 ++ shuffle8 .xmm5 .xmm9 .xmm4 ++
  shuffle8 .xmm6 .xmm10 .xmm5 ++ shuffle8 .xmm7 .xmm11 .xmm6 ++
  zetas (8 + k) ++ butterfly .xmm3 .xmm5 ++ butterfly .xmm8 .xmm10 ++
  butterfly .xmm4 .xmm6 ++ butterfly .xmm9 .xmm11 ++
  shuffle4 .xmm3 .xmm5 .xmm7 ++ shuffle4 .xmm8 .xmm10 .xmm3 ++
  shuffle4 .xmm4 .xmm6 .xmm8 ++ shuffle4 .xmm9 .xmm11 .xmm4 ++
  zetas (40 + k) ++ butterfly .xmm7 .xmm8 ++ butterfly .xmm5 .xmm6 ++
  butterfly .xmm3 .xmm4 ++ butterfly .xmm10 .xmm11 ++
  shuffle2 .xmm7 .xmm8 .xmm9 ++ shuffle2 .xmm5 .xmm6 .xmm7 ++
  shuffle2 .xmm3 .xmm4 .xmm5 ++ shuffle2 .xmm10 .xmm11 .xmm3 ++
  splitZetas (72 + k) ++ bf .xmm9 .xmm5 ++ bf .xmm8 .xmm4 ++ bf .xmm7 .xmm3 ++ bf .xmm6 .xmm11 ++
  splitZetas (104 + k) ++ bf .xmm9 .xmm7 ++ bf .xmm8 .xmm6 ++
  splitZetas (136 + k) ++ bf .xmm5 .xmm3 ++ bf .xmm4 .xmm11 ++
  splitZetas (168 + k) ++ bf .xmm9 .xmm8 ++ splitZetas (200 + k) ++ bf .xmm7 .xmm6 ++
  splitZetas (232 + k) ++ bf .xmm5 .xmm4 ++ splitZetas (264 + k) ++ bf .xmm3 .xmm11 ++
  stores (256 * i) 32 [.xmm9, .xmm8, .xmm7, .xmm6, .xmm5, .xmm4, .xmm3, .xmm11]

def invZetas (i : Nat) (lo hi : XReg) : List Instr :=
  [.vpermqLoad lo { base := .rsi, disp := 4 * (32 + i) } 0x1b,
   .vpermqLoad hi { base := .rsi, disp := 4 * (328 + i) } 0x1b]

def invSplit (i : Nat) : List Instr :=
  invZetas i .xmm3 .xmm15 ++ [dupHi .xmm1 .xmm3, dupHi .xmm2 .xmm15]

def inverse (l h : XReg) (oddLo : XReg := .xmm1) (oddHi : XReg := .xmm2) : List Instr :=
  [bin .vpsubd .xmm12 h l, bin .vpaddd l h l,
   mul .xmm13 .xmm12 .xmm1, dupHi h .xmm12, mul .xmm14 h oddLo, mul .xmm12 .xmm12 .xmm2,
   mul h h oddHi, mul .xmm13 .xmm13 .xmm0, mul .xmm14 .xmm14 .xmm0,
   bin .vpsubd .xmm12 .xmm12 .xmm13, bin .vpsubd h h .xmm14,
   dupHi .xmm12 .xmm12, blend h .xmm12 h]

def levels0t5 (i : Nat) : List Instr :=
  let k := 8 * i
  let bf := fun l h => inverse l h .xmm3 .xmm15
  loads (256 * i) 32 ++
  invSplit (288 - k) ++ bf .xmm4 .xmm5 ++ invSplit (256 - k) ++ bf .xmm6 .xmm7 ++
  invSplit (224 - k) ++ bf .xmm8 .xmm9 ++ invSplit (192 - k) ++ bf .xmm10 .xmm11 ++
  invSplit (160 - k) ++ bf .xmm4 .xmm6 ++ bf .xmm5 .xmm7 ++
  invSplit (128 - k) ++ bf .xmm8 .xmm10 ++ bf .xmm9 .xmm11 ++
  invSplit (96 - k) ++ bf .xmm4 .xmm8 ++ bf .xmm5 .xmm9 ++ bf .xmm6 .xmm10 ++ bf .xmm7 .xmm11 ++
  shuffle2 .xmm4 .xmm5 .xmm3 ++ shuffle2 .xmm6 .xmm7 .xmm4 ++
  shuffle2 .xmm8 .xmm9 .xmm6 ++ shuffle2 .xmm10 .xmm11 .xmm8 ++
  invZetas (64 - k) .xmm1 .xmm2 ++ inverse .xmm3 .xmm5 ++ inverse .xmm4 .xmm7 ++
  inverse .xmm6 .xmm9 ++ inverse .xmm8 .xmm11 ++
  shuffle4 .xmm3 .xmm4 .xmm10 ++ shuffle4 .xmm6 .xmm8 .xmm3 ++
  shuffle4 .xmm5 .xmm7 .xmm6 ++ shuffle4 .xmm9 .xmm11 .xmm5 ++
  invZetas (32 - k) .xmm1 .xmm2 ++ inverse .xmm10 .xmm4 ++ inverse .xmm3 .xmm8 ++
  inverse .xmm6 .xmm7 ++ inverse .xmm5 .xmm11 ++
  shuffle8 .xmm10 .xmm3 .xmm9 ++ shuffle8 .xmm6 .xmm5 .xmm10 ++
  shuffle8 .xmm4 .xmm8 .xmm6 ++ shuffle8 .xmm7 .xmm11 .xmm4 ++
  broadcast (7 - i) ++ inverse .xmm9 .xmm3 ++ inverse .xmm10 .xmm5 ++
  inverse .xmm6 .xmm8 ++ inverse .xmm4 .xmm11 ++
  stores (256 * i) 32 [.xmm9, .xmm10, .xmm6, .xmm4, .xmm3, .xmm5, .xmm8, .xmm11]

def scale (a b : XReg) : List Instr :=
  [mul .xmm12 a .xmm1, mul .xmm13 b .xmm1, dupHi .xmm8 a, dupHi .xmm9 b,
   mul .xmm14 .xmm8 .xmm1, mul .xmm15 .xmm9 .xmm1, mul a a .xmm2, mul b b .xmm2,
   mul .xmm8 .xmm8 .xmm2, mul .xmm9 .xmm9 .xmm2,
   mul .xmm12 .xmm12 .xmm0, mul .xmm13 .xmm13 .xmm0, mul .xmm14 .xmm14 .xmm0, mul .xmm15 .xmm15 .xmm0,
   bin .vpsubd a a .xmm12, bin .vpsubd b b .xmm13,
   bin .vpsubd .xmm8 .xmm8 .xmm14, bin .vpsubd .xmm9 .xmm9 .xmm15,
   dupHi a a, dupHi b b, blend a a .xmm8, blend b b .xmm9]

def levels6t7 (i : Nat) : List Instr :=
  loads (32 * i) 128 ++
  broadcast 3 ++ inverse .xmm4 .xmm6 ++ inverse .xmm5 .xmm7 ++
  broadcast 2 ++ inverse .xmm8 .xmm10 ++ inverse .xmm9 .xmm11 ++
  broadcast 0 ++ inverse .xmm4 .xmm8 ++ inverse .xmm5 .xmm9 ++
  inverse .xmm6 .xmm10 ++ inverse .xmm7 .xmm11 ++
  stores (512 + 32 * i) 128 [.xmm8, .xmm9, .xmm10, .xmm11] ++
  [load .xmm1 .rsi 64, load .xmm2 .rsi 96] ++ scale .xmm4 .xmm5 ++ scale .xmm6 .xmm7 ++
  stores (32 * i) 128 [.xmm4, .xmm5, .xmm6, .xmm7]

/-- Keep each macro invocation in its own block for the encoder and kernel. -/
def four (f : Nat → List Instr) : Prog isa :=
  .seq (.block (f 0)) (.seq (.block (f 1)) (.seq (.block (f 2)) (.block (f 3))))

def transform (first last : Nat → List Instr) : Prog isa :=
  .seq (.block [.endbr64, load .xmm0 .rsi 0])
    (.seq (four first) (.seq (four last) (.block [v .vzeroupper])))

def ntt := transform levels0t1 levels2t7
def intt := transform levels0t5 levels6t7

/-! ## Reduction -/

def reduce4 (a b c d : XReg) : List Instr :=
  [bin .vpaddd .xmm12 a .xmm1, bin .vpaddd .xmm13 b .xmm1,
   bin .vpaddd .xmm14 c .xmm1, bin .vpaddd .xmm15 d .xmm1,
   v (.vshift .psrad .l256 .xmm12 .xmm12 23), v (.vshift .psrad .l256 .xmm13 .xmm13 23),
   v (.vshift .psrad .l256 .xmm14 .xmm14 23), v (.vshift .psrad .l256 .xmm15 .xmm15 23),
   .mulD .vpmulld .xmm12 .xmm12 .xmm0, .mulD .vpmulld .xmm13 .xmm13 .xmm0,
   .mulD .vpmulld .xmm14 .xmm14 .xmm0, .mulD .vpmulld .xmm15 .xmm15 .xmm0,
   bin .vpsubd a a .xmm12, bin .vpsubd b b .xmm13, bin .vpsubd c c .xmm14, bin .vpsubd d d .xmm15]

def reduce : Prog isa :=
  .seq (.block [.endbr64,
    .vg (.mov32 .rax (.imm 8380417)), .movd .xmm0 .rax, v (.vpbroadcastd .l256 .xmm0 .xmm0),
    .vg (.mov32 .rax (.imm 4194304)), .movd .xmm1 .rax, v (.vpbroadcastd .l256 .xmm1 .xmm1)])
    (.seq (four fun i => loads (256 * i) 32 ++ reduce4 .xmm4 .xmm5 .xmm6 .xmm7 ++
      reduce4 .xmm8 .xmm9 .xmm10 .xmm11 ++ stores (256 * i) 32 regs) (.block [v .vzeroupper]))

/-! ## Pointwise multiplication and accumulation -/

/-- POINTWISE_QDATA stores QINV then Q. The accumulators use QDATA, in the opposite order. -/
def init (qInv q : Nat) : Prog isa :=
  .block [.endbr64, load .xmm0 .rcx qInv, load .xmm1 .rcx q, .vg (.alu32 .xor .rax (.reg .rax))]

def montgomery (pairs : List (XReg × XReg)) : List Instr :=
  (pairs.map fun (a, b) => mul b .xmm0 a) ++
  (pairs.map fun (_, b) => mul b .xmm1 b) ++
  (pairs.map fun (a, b) => bin .vpsubq a a b)

/-- Ten iterations of 24 coefficients, then the last 16. -/
def pointwise : Prog isa :=
  let pairs : List (XReg × XReg) :=
    [(.xmm2, .xmm10), (.xmm3, .xmm11), (.xmm4, .xmm12), (.xmm5, .xmm13), (.xmm6, .xmm14), (.xmm7, .xmm15)]
  let products := fun (ps : List (XReg × XReg)) =>
    (ps.map fun (a, b) => mul a a b) ++ montgomery ps
  let body : List Instr :=
    [load .xmm2 .rsi 0, load .xmm4 .rsi 32, load .xmm6 .rsi 64,
     load .xmm10 .rdx 0, load .xmm12 .rdx 32, load .xmm14 .rdx 64,
     shr .xmm3 .xmm2, shr .xmm5 .xmm4, dupHi .xmm7 .xmm6,
     shr .xmm11 .xmm10, shr .xmm13 .xmm12, dupHi .xmm15 .xmm14] ++ products pairs ++
    [shr .xmm2 .xmm2, shr .xmm4 .xmm4, dupHi .xmm6 .xmm6,
     blend .xmm2 .xmm2 .xmm3, blend .xmm4 .xmm4 .xmm5, blend .xmm6 .xmm6 .xmm7,
     store 0 .xmm2, store 32 .xmm4, store 64 .xmm6,
     .vg (.alu .add .rdi (.imm 96)), .vg (.alu .add .rsi (.imm 96)), .vg (.alu .add .rdx (.imm 96)),
     .vg (.alu32 .add .rax (.imm 1)), .vg (.alu32 .cmp .rax (.imm 10))]
  let tail : List Instr :=
    [load .xmm2 .rsi 0, load .xmm4 .rsi 32, load .xmm10 .rdx 0, load .xmm12 .rdx 32,
     shr .xmm3 .xmm2, shr .xmm5 .xmm4, dupHi .xmm11 .xmm10, dupHi .xmm13 .xmm12] ++
    products (pairs.take 4) ++
    [shr .xmm2 .xmm2, dupHi .xmm4 .xmm4,
     v (.vpblendd .l256 .xmm2 .xmm3 .xmm2 0x55), v (.vpblendd .l256 .xmm4 .xmm5 .xmm4 0x55),
     store 0 .xmm2, store 32 .xmm4, v .vzeroupper]
  .seq (init 0 32) (.seq (.loop (.block body) (.vg .b)) (.block tail))

def row (off : Nat) : List Instr :=
  [load .xmm6 .rsi off, load .xmm8 .rsi (off + 32), load .xmm10 .rdx off, load .xmm12 .rdx (off + 32),
   shr .xmm7 .xmm6, shr .xmm9 .xmm8, dupHi .xmm11 .xmm10, dupHi .xmm13 .xmm12,
   mul .xmm6 .xmm6 .xmm10, mul .xmm7 .xmm7 .xmm11, mul .xmm8 .xmm8 .xmm12, mul .xmm9 .xmm9 .xmm13]

/-- The inline block of `mldsa_pointwise_acc_l{4,5,7}`. Each iteration
sums 16 products across the rows before Montgomery reduction. -/
def pointwiseAcc (rows : Nat) : Prog isa :=
  let pairs : List (XReg × XReg) :=
    [(.xmm2, .xmm6), (.xmm3, .xmm7), (.xmm4, .xmm8), (.xmm5, .xmm9)]
  let body : List Instr :=
    row 0 ++ (pairs.map fun (a, b) => v (.vmovdqa .l256 a b)) ++
    ((List.range (rows - 1)).flatMap fun i =>
      row (1024 * (i + 1)) ++ pairs.map fun (a, b) => bin .vpaddq a b a) ++
    montgomery pairs ++
    [shr .xmm2 .xmm2, dupHi .xmm4 .xmm4, blend .xmm2 .xmm2 .xmm3, blend .xmm4 .xmm4 .xmm5,
     store 0 .xmm2, store 32 .xmm4,
     .vg (.alu .add .rsi (.imm 64)), .vg (.alu .add .rdx (.imm 64)), .vg (.alu .add .rdi (.imm 64)),
     .vg (.alu32 .add .rax (.imm 1)), .vg (.alu32 .cmp .rax (.imm 16))]
  .seq (init 32 0) (.seq (.loop (.block body) (.vg .b)) (.block [v .vzeroupper]))

end Rind.X86_64.MlDsa
