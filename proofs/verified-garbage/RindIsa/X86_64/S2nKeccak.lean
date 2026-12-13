-- Copyright (c) 2017-2024 The OpenSSL Project Authors
-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# s2n-bignum's scalar Keccak-f1600

The inline assembly in `low::x86_64`, including ENDBR64. `admin/prove lean`
matches the encoded programs to the release library and `admin/prove vg`
cosimulates their instructions.
-/

namespace Rind.X86_64.S2nKeccak

open VG VG.X86_64

def m (base : Reg) (disp : Int) : MemOp := { base, disp }

/-- Save the callee-saved registers and reserve two hundred bytes plus the counter. -/
def setup : List Instr :=
  [.endbr64,
   .push .rbx,
   .push .rbp,
   .push .r12,
   .push .r13,
   .push .r14,
   .push .r15,
   .aluRsp .sub 0xd0,
   .notMem (m .rdi 8),
   .notMem (m .rdi 16),
   .notMem (m .rdi 64),
   .notMem (m .rdi 96),
   .notMem (m .rdi 136),
   .notMem (m .rdi 160),
   .lea .r15 (m .rsp 0),
   .vg (.mov .rax (.mem (m .rdi 160))),
   .vg (.mov .rbx (.mem (m .rdi 168))),
   .vg (.mov .rcx (.mem (m .rdi 176))),
   .vg (.mov .rdx (.mem (m .rdi 184))),
   .vg (.mov .rbp (.mem (m .rdi 192))),
   .vg (.mov .r8 (.imm 0x0))]

/-- One round, swapping the input and scratch pointers. -/
def round : List Instr :=
  [.vg (.mov .r8 (.mem (m .rdi 0))),
   .vg (.mov .r9 (.mem (m .rdi 48))),
   .vg (.mov .r10 (.mem (m .rdi 96))),
   .vg (.mov .r11 (.mem (m .rdi 144))),
   .vg (.alu .xor .rcx (.mem (m .rdi 16))),
   .vg (.alu .xor .rdx (.mem (m .rdi 24))),
   .vg (.alu .xor .rax (.reg .r8)),
   .vg (.alu .xor .rbx (.mem (m .rdi 8))),
   .vg (.alu .xor .rcx (.mem (m .rdi 56))),
   .vg (.alu .xor .rax (.mem (m .rdi 40))),
   .vg (.mov .r12 (.reg .rbp)),
   .vg (.alu .xor .rbp (.mem (m .rdi 32))),
   .vg (.alu .xor .rcx (.reg .r10)),
   .vg (.alu .xor .rax (.mem (m .rdi 80))),
   .vg (.alu .xor .rdx (.mem (m .rdi 64))),
   .vg (.alu .xor .rbx (.reg .r9)),
   .vg (.alu .xor .rbp (.mem (m .rdi 72))),
   .vg (.alu .xor .rcx (.mem (m .rdi 136))),
   .vg (.alu .xor .rax (.mem (m .rdi 120))),
   .vg (.alu .xor .rdx (.mem (m .rdi 104))),
   .vg (.alu .xor .rbx (.mem (m .rdi 88))),
   .vg (.alu .xor .rbp (.mem (m .rdi 112))),
   .vg (.mov .r13 (.reg .rcx)),
   .rol .rcx 1,
   .vg (.alu .xor .rcx (.reg .rax)),
   .vg (.alu .xor .rdx (.reg .r11)),
   .rol .rax 1,
   .vg (.alu .xor .rax (.reg .rdx)),
   .vg (.alu .xor .rbx (.mem (m .rdi 128))),
   .rol .rdx 1,
   .vg (.alu .xor .rdx (.reg .rbx)),
   .vg (.alu .xor .rbp (.mem (m .rdi 152))),
   .rol .rbx 1,
   .vg (.alu .xor .rbx (.reg .rbp)),
   .rol .rbp 1,
   .vg (.alu .xor .rbp (.reg .r13)),
   .vg (.alu .xor .r9 (.reg .rcx)),
   .vg (.alu .xor .r10 (.reg .rdx)),
   .rol .r9 0x2c,
   .vg (.alu .xor .r11 (.reg .rbp)),
   .vg (.alu .xor .r12 (.reg .rax)),
   .rol .r10 0x2b,
   .vg (.alu .xor .r8 (.reg .rbx)),
   .vg (.mov .r13 (.reg .r9)),
   .rol .r11 0x15,
   .vg (.alu .or .r9 (.reg .r10)),
   .vg (.alu .xor .r9 (.reg .r8)),
   .rol .r12 0xe] ++
  [.vg (.alu .xor .r9 (.mem (m .rsi 0))),
   .vg (.mov .r14 (.reg .r12)),
   .vg (.alu .and .r12 (.reg .r11)),
   .vg (.store (m .r15 0) .r9),
   .vg (.alu .xor .r12 (.reg .r10)),
   .notReg .r10,
   .vg (.store (m .r15 16) .r12),
   .vg (.alu .or .r10 (.reg .r11)),
   .vg (.mov .r12 (.mem (m .rdi 176))),
   .vg (.alu .xor .r10 (.reg .r13)),
   .vg (.store (m .r15 8) .r10),
   .vg (.alu .and .r13 (.reg .r8)),
   .vg (.mov .r9 (.mem (m .rdi 72))),
   .vg (.alu .xor .r13 (.reg .r14)),
   .vg (.mov .r10 (.mem (m .rdi 80))),
   .vg (.store (m .r15 32) .r13),
   .vg (.alu .or .r14 (.reg .r8)),
   .vg (.mov .r8 (.mem (m .rdi 24))),
   .vg (.alu .xor .r14 (.reg .r11)),
   .vg (.mov .r11 (.mem (m .rdi 128))),
   .vg (.store (m .r15 24) .r14),
   .vg (.alu .xor .r8 (.reg .rbp)),
   .vg (.alu .xor .r12 (.reg .rdx)),
   .rol .r8 0x1c,
   .vg (.alu .xor .r11 (.reg .rcx)),
   .vg (.alu .xor .r9 (.reg .rax)),
   .rol .r12 0x3d,
   .rol .r11 0x2d,
   .vg (.alu .xor .r10 (.reg .rbx)),
   .rol .r9 0x14,
   .vg (.mov .r13 (.reg .r8)),
   .vg (.alu .or .r8 (.reg .r12)),
   .rol .r10 0x3,
   .vg (.alu .xor .r8 (.reg .r11)),
   .vg (.store (m .r15 64) .r8),
   .vg (.mov .r14 (.reg .r9)),
   .vg (.alu .and .r9 (.reg .r13)),
   .vg (.mov .r8 (.mem (m .rdi 8))),
   .vg (.alu .xor .r9 (.reg .r12)),
   .notReg .r12,
   .vg (.store (m .r15 72) .r9),
   .vg (.alu .or .r12 (.reg .r11)),
   .vg (.mov .r9 (.mem (m .rdi 56))),
   .vg (.alu .xor .r12 (.reg .r10)),
   .vg (.store (m .r15 56) .r12),
   .vg (.alu .and .r11 (.reg .r10)),
   .vg (.mov .r12 (.mem (m .rdi 160))),
   .vg (.alu .xor .r11 (.reg .r14))] ++
  [.vg (.store (m .r15 48) .r11),
   .vg (.alu .or .r14 (.reg .r10)),
   .vg (.mov .r10 (.mem (m .rdi 104))),
   .vg (.alu .xor .r14 (.reg .r13)),
   .vg (.mov .r11 (.mem (m .rdi 152))),
   .vg (.store (m .r15 40) .r14),
   .vg (.alu .xor .r10 (.reg .rbp)),
   .vg (.alu .xor .r11 (.reg .rax)),
   .rol .r10 0x19,
   .vg (.alu .xor .r9 (.reg .rdx)),
   .rol .r11 0x8,
   .vg (.alu .xor .r12 (.reg .rbx)),
   .rol .r9 0x6,
   .vg (.alu .xor .r8 (.reg .rcx)),
   .rol .r12 0x12,
   .vg (.mov .r13 (.reg .r10)),
   .vg (.alu .and .r10 (.reg .r11)),
   .rol .r8 1,
   .notReg .r11,
   .vg (.alu .xor .r10 (.reg .r9)),
   .vg (.store (m .r15 88) .r10),
   .vg (.mov .r14 (.reg .r12)),
   .vg (.alu .and .r12 (.reg .r11)),
   .vg (.mov .r10 (.mem (m .rdi 88))),
   .vg (.alu .xor .r12 (.reg .r13)),
   .vg (.store (m .r15 96) .r12),
   .vg (.alu .or .r13 (.reg .r9)),
   .vg (.mov .r12 (.mem (m .rdi 184))),
   .vg (.alu .xor .r13 (.reg .r8)),
   .vg (.store (m .r15 80) .r13),
   .vg (.alu .and .r9 (.reg .r8)),
   .vg (.alu .xor .r9 (.reg .r14)),
   .vg (.store (m .r15 112) .r9),
   .vg (.alu .or .r14 (.reg .r8)),
   .vg (.mov .r9 (.mem (m .rdi 40))),
   .vg (.alu .xor .r14 (.reg .r11)),
   .vg (.mov .r11 (.mem (m .rdi 136))),
   .vg (.store (m .r15 104) .r14),
   .vg (.mov .r8 (.mem (m .rdi 32))),
   .vg (.alu .xor .r10 (.reg .rcx)),
   .vg (.alu .xor .r11 (.reg .rdx)),
   .rol .r10 0xa,
   .vg (.alu .xor .r9 (.reg .rbx)),
   .rol .r11 0xf,
   .vg (.alu .xor .r12 (.reg .rbp)),
   .rol .r9 0x24,
   .vg (.alu .xor .r8 (.reg .rax)),
   .rol .r12 0x38] ++
  [.vg (.mov .r13 (.reg .r10)),
   .vg (.alu .or .r10 (.reg .r11)),
   .rol .r8 0x1b,
   .notReg .r11,
   .vg (.alu .xor .r10 (.reg .r9)),
   .vg (.store (m .r15 128) .r10),
   .vg (.mov .r14 (.reg .r12)),
   .vg (.alu .or .r12 (.reg .r11)),
   .vg (.alu .xor .r12 (.reg .r13)),
   .vg (.store (m .r15 136) .r12),
   .vg (.alu .and .r13 (.reg .r9)),
   .vg (.alu .xor .r13 (.reg .r8)),
   .vg (.store (m .r15 120) .r13),
   .vg (.alu .or .r9 (.reg .r8)),
   .vg (.alu .xor .r9 (.reg .r14)),
   .vg (.store (m .r15 152) .r9),
   .vg (.alu .and .r8 (.reg .r14)),
   .vg (.alu .xor .r8 (.reg .r11)),
   .vg (.store (m .r15 144) .r8),
   .vg (.alu .xor .rdx (.mem (m .rdi 16))),
   .vg (.alu .xor .rbp (.mem (m .rdi 64))),
   .rol .rdx 0x3e,
   .vg (.alu .xor .rcx (.mem (m .rdi 168))),
   .rol .rbp 0x37,
   .vg (.alu .xor .rax (.mem (m .rdi 112))),
   .rol .rcx 0x2,
   .vg (.alu .xor .rbx (.mem (m .rdi 120))),
   .xchg .rdi .r15,
   .rol .rax 0x27,
   .rol .rbx 0x29,
   .vg (.mov .r13 (.reg .rdx)),
   .vg (.alu .and .rdx (.reg .rbp)),
   .notReg .rbp,
   .vg (.alu .xor .rdx (.reg .rcx)),
   .vg (.store (m .rdi 192) .rdx),
   .vg (.mov .r14 (.reg .rax)),
   .vg (.alu .and .rax (.reg .rbp)),
   .vg (.alu .xor .rax (.reg .r13)),
   .vg (.store (m .rdi 160) .rax),
   .vg (.alu .or .r13 (.reg .rcx)),
   .vg (.alu .xor .r13 (.reg .rbx)),
   .vg (.store (m .rdi 184) .r13),
   .vg (.alu .and .rcx (.reg .rbx)),
   .vg (.alu .xor .rcx (.reg .r14)),
   .vg (.store (m .rdi 176) .rcx),
   .vg (.alu .or .rbx (.reg .r14)),
   .vg (.alu .xor .rbx (.reg .rbp)),
   .vg (.store (m .rdi 168) .rbx)] ++
  [.vg (.mov .rbp (.reg .rdx)),
   .vg (.mov .rdx (.reg .r13)),
   .lea .rsi (m .rsi 8)]

/-- Add two to the round count and test for completion. -/
def advance : List Instr :=
  [.vg (.alu .add .r8 (.imm 0x2)),
   .vg (.alu .cmp .r8 (.imm 24))]

/-- The counter spills just past the 200-byte scratch state. -/
def counter : MemOp := m .rsp 200

/-- Each pair of rounds returns the state pointers to their original roles. -/
def rounds : Prog isa :=
  .seq (.block [.vg (.store counter .r8)])
    (.seq (.block (round ++ round)) (.block [.vg (.mov .r8 (.mem counter))]))

/-- Two rounds followed by the loop test. -/
def pair : Prog isa := .seq rounds (.block advance)

/-- Undo lane complementing and restore the stack. -/
def finish : List Instr :=
  [.lea .rsi (m .rsi (-192)),
   .notMem (m .rdi 8),
   .notMem (m .rdi 16),
   .notMem (m .rdi 64),
   .notMem (m .rdi 96),
   .notMem (m .rdi 136),
   .notMem (m .rdi 160),
   .aluRsp .add 0xd0,
   .pop .r15,
   .pop .r14,
   .pop .r13,
   .pop .r12,
   .pop .rbp,
   .pop .rbx]

/-- `sha3_keccak_f1600`. -/
def prog : Prog isa :=
  .seq (.block setup) (.seq (.loop pair (.vg .ne)) (.block finish))

end Rind.X86_64.S2nKeccak
