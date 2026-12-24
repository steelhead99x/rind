-- Copyright 2006-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# aws-lc's integer SHA-1 compression

The System V routine that aws-lc's `sha1-x86_64.pl` generates for CPUs without
SSSE3. It takes a state in `rdi`, a message in `rsi` and a positive block count
in `rdx`. Five registers rotate through a to e, three through the newest words
of the schedule, and the last sixteen words stay on the stack.
-/

namespace Rind.X86_64.Sha1

open VG VG.X86_64

def m (base : Reg) (disp : Nat) : MemOp := { base, disp := disp }

/-- The register holding working variable `j`, from a to e, at the start of round `i`. -/
def v (i j : Nat) : Reg := [.rsi, .rdi, .r11, .r12, .r13].getD ((j + 5 - i % 5) % 5) .rsi

/-- The register holding W[i] for `j` = 0. Round `i` computes W[i+1] in `j` = 1,
which held W[i-2], and `j` = 2 holds W[i-1]. -/
def x (i j : Nat) : Reg := [.rdx, .rbp, .r14].getD ((i + j) % 3) .rdx

/-- The stack slot of W[i]. -/
def slot (i : Nat) : MemOp := m .rsp (4 * (i % 16))

/-- The round constants, as LEA's signed displacements. -/
def k (i : Nat) : Int :=
  if i < 20 then 0x5a827999 else if i < 40 then 0x6ed9eba1 else if i < 60 then -0x70e44324 else -0x359d3e2a

def mov (d : Reg) (s : Src) : Instr := .vg (.mov32 d s)
def store (a : MemOp) (s : Reg) : Instr := .vg (.store32 a s)
def alu (op : AluOp) (d : Reg) (s : Src) : Instr := .vg (.alu32 op d s)

/-- `lea K(W, e), e`. -/
def addKey (i : Nat) : Instr :=
  .lea32 (v i 4) { base := x i 0, index := some (v i 4), scale := 1, disp := k i }

/-- Rounds 0 to 14, each loading the next message word. -/
def load (i : Nat) : List Instr :=
  [mov (x i 1) (.mem (m .r9 (4 * (i + 1)))), mov .rax (.reg (v i 3)), store (slot i) (x i 0),
   mov .rcx (.reg (v i 0)), .vg (.bswap32 (x i 1)), alu .xor .rax (.reg (v i 2)), .rol32 .rcx 5,
   alu .and .rax (.reg (v i 1)), addKey i, alu .add (v i 4) (.reg .rcx), alu .xor .rax (.reg (v i 3)),
   .rol32 (v i 1) 30, alu .add (v i 4) (.reg .rax)]

/-- Rounds 15 to 19. -/
def choose (i : Nat) : List Instr :=
  [alu .xor (x i 1) (.mem (slot (i + 1))), mov .rax (.reg (v i 3)), store (slot i) (x i 0),
   mov .rcx (.reg (v i 0)), alu .xor (x i 1) (.mem (slot (i + 3))), alu .xor .rax (.reg (v i 2)),
   .rol32 .rcx 5, alu .xor (x i 1) (.mem (slot (i + 9))), alu .and .rax (.reg (v i 1)), addKey i,
   .rol32 (v i 1) 30, alu .xor .rax (.reg (v i 3)), alu .add (v i 4) (.reg .rcx), .rol32 (x i 1) 1,
   alu .add (v i 4) (.reg .rax)]

/-- Rounds 20 to 39 and 60 to 78. No later word reads those from W[72] on. -/
def parity (i : Nat) : List Instr :=
  [alu .xor (x i 1) (.mem (slot (i + 1))), mov .rax (.reg (v i 1))] ++
  (if i < 72 then [store (slot i) (x i 0)] else []) ++
  [mov .rcx (.reg (v i 0)), alu .xor (x i 1) (.mem (slot (i + 3))), alu .xor .rax (.reg (v i 3)),
   .rol32 .rcx 5, alu .xor (x i 1) (.mem (slot (i + 9))), addKey i, alu .xor .rax (.reg (v i 2)),
   alu .add (v i 4) (.reg .rcx), .rol32 (v i 1) 30, alu .add (v i 4) (.reg .rax), .rol32 (x i 1) 1]

/-- Rounds 40 to 59, which add the two disjoint halves of Maj in turn. -/
def majority (i : Nat) : List Instr :=
  [alu .xor (x i 1) (.mem (slot (i + 1))), mov .rax (.reg (v i 3)), store (slot i) (x i 0),
   mov .rbx (.reg (v i 3)), alu .xor (x i 1) (.mem (slot (i + 3))), alu .and .rax (.reg (v i 2)),
   mov .rcx (.reg (v i 0)), alu .xor (x i 1) (.mem (slot (i + 9))), addKey i, alu .xor .rbx (.reg (v i 2)),
   .rol32 .rcx 5, alu .add (v i 4) (.reg .rax), .rol32 (x i 1) 1, alu .and .rbx (.reg (v i 1)),
   alu .add (v i 4) (.reg .rcx), .rol32 (v i 1) 30, alu .add (v i 4) (.reg .rbx)]

/-- Round 79, which needs no further word. -/
def last (i : Nat) : List Instr :=
  [mov .rax (.reg (v i 1)), mov .rcx (.reg (v i 0)), alu .xor .rax (.reg (v i 3)), addKey i, .rol32 .rcx 5,
   alu .xor .rax (.reg (v i 2)), alu .add (v i 4) (.reg .rcx), .rol32 (v i 1) 30, alu .add (v i 4) (.reg .rax)]

def round (i : Nat) : List Instr :=
  if i < 15 then load i else if i < 20 then choose i else if 40 ≤ i ∧ i < 60 then majority i
  else if i < 79 then parity i else last i

/-- Save the caller's stack pointer above the sixteen slots, 64 bytes aligned. -/
def prologue : List Instr :=
  [.vg (.mov .rax (.reg .rsp)), .push .rbx, .push .rbp, .push .r12, .push .r13, .push .r14,
   .vg (.mov .r8 (.reg .rdi)), .aluRsp .sub 72, .vg (.mov .r9 (.reg .rsi)), .aluRsp .and (-64),
   .vg (.mov .r10 (.reg .rdx)), .vg (.store (m .rsp 64) .rax)] ++
  ((List.range 5).map fun j => mov (v 0 j) (.mem (m .r8 (4 * j)))) ++ [.jmpAlign 16]

/-- Add the working registers to the state and step to the next block. -/
def feedForward : List Instr :=
  ((List.range 5).map fun j => alu .add (v 0 j) (.mem (m .r8 (4 * j)))) ++
  ((List.range 5).map fun j => store (m .r8 (4 * j)) (v 0 j)) ++
  [.vg (.alu .sub .r10 (.imm 1)), .lea .r9 (m .r9 64)]

def head : List Instr := [mov (x 0 0) (.mem (m .r9 0)), .vg (.bswap32 (x 0 0))]

def block : List Instr := head ++ (List.range 80).flatMap round ++ feedForward

def epilogue : List Instr :=
  [.vg (.mov .rsi (.mem (m .rsp 64))), .vg (.mov .r14 (.mem { base := .rsi, disp := -40 })),
   .vg (.mov .r13 (.mem { base := .rsi, disp := -32 })), .vg (.mov .r12 (.mem { base := .rsi, disp := -24 })),
   .vg (.mov .rbp (.mem { base := .rsi, disp := -16 })), .vg (.mov .rbx (.mem { base := .rsi, disp := -8 })),
   .leaRsp (m .rsi 0)]

/-- The assembly up to the final rep ret. -/
def prog : Prog isa :=
  .seq (.block prologue) (.seq (.loop (.block block) (.vg .ne)) (.block epilogue))

end Rind.X86_64.Sha1
