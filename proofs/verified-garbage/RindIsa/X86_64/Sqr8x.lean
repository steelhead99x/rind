-- Copyright 2011-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64.Mul4x
@[expose] public section

/-!
# rind's structured copy of aws-lc's `bn_sqr8x_internal`

rind's naked function `low::x86_64::mont::bn_sqr8x_internal`, the squaring
and Montgomery reduction aws-lc's `bn_sqr8x_mont` and `bn_power5` call
without BMI2 and ADX (`crypto/fipsmodule/bn/asm/x86_64-mont5.pl`), in rind's
model of x86_64. It takes its arguments in registers and in its caller's
frame: `rsi` is `ap`, `num` words; `r9` is `8 num` and `r10` `-8 num`;
`xmm2` holds `np` and `xmm3` `-8 num`; the caller's frame, above the
return address at the stack pointer `rsp`, holds `n0` at `rsp + 40` and
`t`, the `2 num` words from `rsp + 56`. It may change the words at `rsp + 8`
to `rsp + 32`, `t`, and the two words after `t`, as `Sqrx8xSpec`'s `Keeps`
allows. It squares `a` into `t`: the products
of distinct words, two rows at a time, then doubled, plus the squares; then
reduces `t` modulo `np` eight words at a time, each round's eight
multipliers kept in `t`'s first eight words, which it no longer needs
(`a·a + q·n`, `q` making its low `num` words zero), leaving the top `num`
words in `t`'s upper half with the final carry in `rax`, and returns `rdi`
at `t`'s end, `rbp` `np`, and `r9` `-8 num`, from which its caller
subtracts `np` and selects.

aws-lc's text leaves its reduction's tail loop from its middle, which VG's
structured `Code` cannot. This copy, `rind/src/low/x86_64/sqr8x_internal.s`,
is aws-lc's instructions in this structure, which `layout` lays out: each
loop tests at its bottom, the tail loop running its head once before it.
Instructions aws-lc writes as bytes are spelled out, and its padding
prefixes dropped. `admin/prove lean` checks that `function prog` is its
bytes as rind's Linux release build emits it.
-/

namespace Rind.X86_64.Sqr8x

open VG VG.X86_64 Rind.X86_64.Mul4x

/-- Point `rsi` at `ap`'s end and `rbp` at its last four words' offset, and start the first row: `a[0]` times `a[1]` to `a[3]`, stored into `t`. -/
def entry : List Instr :=
  [.lea .rbp (m .r10 32),
   .lea .rsi (mx .rsi .r9 1 0),
   .vg (.mov .rcx (.reg .r9)),
   .vg (.mov .r14 (.mem (mx .rsi .rbp 1 (-32)))),
   .lea .rdi (mx .rsp .r9 2 56),
   .vg (.mov .rax (.mem (mx .rsi .rbp 1 (-24)))),
   .lea .rdi (mx .rdi .rbp 1 (-32)),
   .vg (.mov .rbx (.mem (mx .rsi .rbp 1 (-16)))),
   .vg (.mov .r15 (.reg .rax)),
   .vg (.mul .r14),
   .vg (.mov .r10 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.store (mx .rdi .rbp 1 (-24)) .r10),
   .vg (.mul .r14),
   .vg (.alu .add .r11 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.store (mx .rdi .rbp 1 (-16)) .r11),
   .vg (.mov .r10 (.reg .rdx)),
   .vg (.mov .rbx (.mem (mx .rsi .rbp 1 (-8)))),
   .vg (.mul .r15),
   .vg (.mov .r12 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .r13 (.reg .rdx)),
   .lea .rcx (m .rbp 0),
   .vg (.mul .r14),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.alu .add .r10 (.reg .r12)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.store (mx .rdi .rcx 1 (-8)) .r10),
   .jmpAlign 32]

/-- `a[0]` and `a[1]` times the next four words of `a`, added into `t`'s first row. -/
def first : List Instr :=
  [.vg (.mov .rbx (.mem (mx .rsi .rcx 1 0))),
   .vg (.mul .r15),
   .vg (.alu .add .r13 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .r12 (.reg .rdx)),
   .vg (.alu .adc .r12 (.imm 0)),
   .vg (.mul .r14),
   .vg (.alu .add .r11 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .rbx (.mem (mx .rsi .rcx 1 8))),
   .vg (.mov .r10 (.reg .rdx)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.alu .add .r11 (.reg .r13)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.mul .r15),
   .vg (.alu .add .r12 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.store (mx .rdi .rcx 1 0) .r11),
   .vg (.mov .r13 (.reg .rdx)),
   .vg (.alu .adc .r13 (.imm 0)),
   .vg (.mul .r14),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .rbx (.mem (mx .rsi .rcx 1 16))),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.alu .add .r10 (.reg .r12)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.mul .r15),
   .vg (.alu .add .r13 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.store (mx .rdi .rcx 1 8) .r10),
   .vg (.mov .r12 (.reg .rdx)),
   .vg (.alu .adc .r12 (.imm 0)),
   .vg (.mul .r14),
   .vg (.alu .add .r11 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .rbx (.mem (mx .rsi .rcx 1 24))),
   .vg (.mov .r10 (.reg .rdx)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.alu .add .r11 (.reg .r13)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.mul .r15),
   .vg (.alu .add .r12 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.store (mx .rdi .rcx 1 16) .r11),
   .vg (.mov .r13 (.reg .rdx)),
   .vg (.alu .adc .r13 (.imm 0)),
   .lea .rcx (m .rcx 32),
   .vg (.mul .r14),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.alu .add .r10 (.reg .r12)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.store (mx .rdi .rcx 1 (-8)) .r10),
   .vg (.alu .cmp .rcx (.imm 0))]

/-- The first row's last products, stored, and step to the next two words of `a`. -/
def firstEnd : List Instr :=
  [.vg (.mul .r15),
   .vg (.alu .add .r13 (.reg .rax)),
   .lea .rbp (m .rbp 16),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r13 (.reg .r11)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.store (m .rdi 0) .r13),
   .vg (.mov .r12 (.reg .rdx)),
   .vg (.store (m .rdi 8) .rdx),
   .jmpAlign 32]

/-- The next two words of `a`, `a[i]` and `a[i+1]`, times `a[i+1]` to `a[i+3]`, added into `t`. -/
def outerHead : List Instr :=
  [.vg (.mov .r14 (.mem (mx .rsi .rbp 1 (-32)))),
   .lea .rdi (mx .rsp .r9 2 56),
   .vg (.mov .rax (.mem (mx .rsi .rbp 1 (-24)))),
   .lea .rdi (mx .rdi .rbp 1 (-32)),
   .vg (.mov .rbx (.mem (mx .rsi .rbp 1 (-16)))),
   .vg (.mov .r15 (.reg .rax)),
   .vg (.mul .r14),
   .vg (.mov .r10 (.mem (mx .rdi .rbp 1 (-24)))),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.store (mx .rdi .rbp 1 (-24)) .r10),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.mul .r14),
   .vg (.alu .add .r11 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r11 (.mem (mx .rdi .rbp 1 (-16)))),
   .vg (.mov .r10 (.reg .rdx)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.store (mx .rdi .rbp 1 (-16)) .r11),
   .vg (.alu .xor .r12 (.reg .r12)),
   .vg (.mov .rbx (.mem (mx .rsi .rbp 1 (-8)))),
   .vg (.mul .r15),
   .vg (.alu .add .r12 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r12 (.mem (mx .rdi .rbp 1 (-8)))),
   .vg (.mov .r13 (.reg .rdx)),
   .vg (.alu .adc .r13 (.imm 0)),
   .vg (.mul .r14),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r10 (.reg .r12)),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.store (mx .rdi .rbp 1 (-8)) .r10),
   .lea .rcx (m .rbp 0),
   .jmpAlign 32]

/-- `a[i]` and `a[i+1]` times the next two words of `a`, added into `t`. -/
def inner : List Instr :=
  [.vg (.mov .rbx (.mem (mx .rsi .rcx 1 0))),
   .vg (.mul .r15),
   .vg (.alu .add .r13 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .r12 (.reg .rdx)),
   .vg (.alu .adc .r12 (.imm 0)),
   .vg (.alu .add .r13 (.mem (mx .rdi .rcx 1 0))),
   .vg (.alu .adc .r12 (.imm 0)),
   .vg (.mul .r14),
   .vg (.alu .add .r11 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .rbx (.mem (mx .rsi .rcx 1 8))),
   .vg (.mov .r10 (.reg .rdx)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.alu .add .r11 (.reg .r13)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.mul .r15),
   .vg (.alu .add .r12 (.reg .rax)),
   .vg (.store (mx .rdi .rcx 1 0) .r11),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.mov .r13 (.reg .rdx)),
   .vg (.alu .adc .r13 (.imm 0)),
   .vg (.alu .add .r12 (.mem (mx .rdi .rcx 1 8))),
   .lea .rcx (m .rcx 16),
   .vg (.alu .adc .r13 (.imm 0)),
   .vg (.mul .r14),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.reg .rbx)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r10 (.reg .r12)),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.store (mx .rdi .rcx 1 (-8)) .r10),
   .vg (.alu .cmp .rcx (.imm 0))]

/-- The row's last products, stored, and step to the next two words of `a`, and whether a full row is left. -/
def outerTail : List Instr :=
  [.vg (.mul .r15),
   .vg (.alu .add .r13 (.reg .rax)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r13 (.reg .r11)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.store (m .rdi 0) .r13),
   .vg (.mov .r12 (.reg .rdx)),
   .vg (.store (m .rdi 8) .rdx),
   .vg (.alu .add .rbp (.imm 16))]

/-- The last two rows' products, stored, and start doubling `t` and adding the squares of `a`'s words. -/
def triEnd : List Instr :=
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
   .vg (.store (m .rdi 24) .r15),
   .vg (.mov .rax (.mem (mx .rsi .rbp 1 (-16)))),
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

/-- `t`'s next eight words doubled, plus the squares of four of `a`'s words. -/
def shift : List Instr :=
  [.lea .r12 (mx .r14 .r10 2 0),
   .vg (.shift .shr .r10 63),
   .lea .r13 (mx .rcx .r11 2 0),
   .vg (.shift .shr .r11 63),
   .vg (.alu .or .r13 (.reg .r10)),
   .vg (.mov .r10 (.mem (m .rdi (-16)))),
   .vg (.mov .r14 (.reg .r11)),
   .vg (.mul .rax),
   .neg .r15,
   .vg (.mov .r11 (.mem (m .rdi (-8)))),
   .vg (.alu .adc .r12 (.reg .rax)),
   .vg (.mov .rax (.mem (mx .rsi .rbp 1 (-8)))),
   .vg (.store (m .rdi (-32)) .r12),
   .vg (.alu .adc .r13 (.reg .rdx)),
   .lea .rbx (mx .r14 .r10 2 0),
   .vg (.store (m .rdi (-24)) .r13),
   .vg (.alu .sbb .r15 (.reg .r15)),
   .vg (.shift .shr .r10 63),
   .lea .r8 (mx .rcx .r11 2 0),
   .vg (.shift .shr .r11 63),
   .vg (.alu .or .r8 (.reg .r10)),
   .vg (.mov .r10 (.mem (m .rdi 0))),
   .vg (.mov .r14 (.reg .r11)),
   .vg (.mul .rax),
   .neg .r15,
   .vg (.mov .r11 (.mem (m .rdi 8))),
   .vg (.alu .adc .rbx (.reg .rax)),
   .vg (.mov .rax (.mem (mx .rsi .rbp 1 0))),
   .vg (.store (m .rdi (-16)) .rbx),
   .vg (.alu .adc .r8 (.reg .rdx)),
   .lea .r12 (mx .r14 .r10 2 0),
   .vg (.store (m .rdi (-8)) .r8),
   .vg (.alu .sbb .r15 (.reg .r15)),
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
   .vg (.mov .rax (.mem (mx .rsi .rbp 1 8))),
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
   .vg (.mov .rax (.mem (mx .rsi .rbp 1 16))),
   .vg (.store (m .rdi 16) .rbx),
   .vg (.alu .adc .r8 (.reg .rdx)),
   .vg (.store (m .rdi 24) .r8),
   .vg (.alu .sbb .r15 (.reg .r15)),
   .lea .rdi (m .rdi 64),
   .vg (.alu .add .rbp (.imm 32))]

/-- The last words doubled plus the squares, stored, and set up the reduction: `np` in `rbp`, the end of `np` and of `t` in the frame's slots. -/
def shiftEnd : List Instr :=
  [.lea .r12 (mx .r14 .r10 2 0),
   .vg (.shift .shr .r10 63),
   .lea .r13 (mx .rcx .r11 2 0),
   .vg (.shift .shr .r11 63),
   .vg (.alu .or .r13 (.reg .r10)),
   .vg (.mov .r10 (.mem (m .rdi (-16)))),
   .vg (.mov .r14 (.reg .r11)),
   .vg (.mul .rax),
   .neg .r15,
   .vg (.mov .r11 (.mem (m .rdi (-8)))),
   .vg (.alu .adc .r12 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rsi (-8)))),
   .vg (.store (m .rdi (-32)) .r12),
   .vg (.alu .adc .r13 (.reg .rdx)),
   .lea .rbx (mx .r14 .r10 2 0),
   .vg (.store (m .rdi (-24)) .r13),
   .vg (.alu .sbb .r15 (.reg .r15)),
   .vg (.shift .shr .r10 63),
   .lea .r8 (mx .rcx .r11 2 0),
   .vg (.shift .shr .r11 63),
   .vg (.alu .or .r8 (.reg .r10)),
   .vg (.mul .rax),
   .neg .r15,
   .vg (.alu .adc .rbx (.reg .rax)),
   .vg (.alu .adc .r8 (.reg .rdx)),
   .vg (.store (m .rdi (-16)) .rbx),
   .vg (.store (m .rdi (-8)) .r8),
   .vg (.movqR .rbp .xmm2),
   .vg (.alu .xor .rax (.reg .rax)),
   .lea .rcx (mx .r9 .rbp 1 0),
   .lea .rdx (mx .rsp .r9 2 56),
   .vg (.store (m .rsp 8) .rcx),
   .lea .rdi (mx .rsp .r9 1 56),
   .vg (.store (m .rsp 16) .rdx),
   .neg .r9,
   .jmpAlign 32]

/-- Load eight words of `t`, zero the carry word above `t`'s end, and the first multiplier. -/
def redHead : List Instr :=
  [.lea .rdi (mx .rdi .r9 1 0),
   .vg (.mov .rbx (.mem (m .rdi 0))),
   .vg (.mov .r9 (.mem (m .rdi 8))),
   .vg (.mov .r10 (.mem (m .rdi 16))),
   .vg (.mov .r11 (.mem (m .rdi 24))),
   .vg (.mov .r12 (.mem (m .rdi 32))),
   .vg (.mov .r13 (.mem (m .rdi 40))),
   .vg (.mov .r14 (.mem (m .rdi 48))),
   .vg (.mov .r15 (.mem (m .rdi 56))),
   .vg (.store (m .rdx 0) .rax),
   .lea .rdi (m .rdi 64),
   .vg (.mov .r8 (.reg .rbx)),
   .imulMem .rbx (m .rsp 40),
   .vg (.mov .rax (.mem (m .rbp 0))),
   .vg (.mov32 .rcx (.imm 8)),
   .jmpAlign 32]

/-- One Montgomery step: the multiplier that zeroes `t`'s low word, saved in the frame, times `np`'s eight words, added into the eight words. -/
def red : List Instr :=
  [.vg (.mul .rbx),
   .vg (.mov .rax (.mem (m .rbp 8))),
   .neg .r8,
   .vg (.mov .r8 (.reg .rdx)),
   .vg (.alu .adc .r8 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.alu .add .r9 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 16))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r8 (.reg .r9)),
   .vg (.store (mx .rsp .rcx 8 48) .rbx),
   .vg (.mov .r9 (.reg .rdx)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 24))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r9 (.reg .r10)),
   .vg (.mov .rsi (.mem (m .rsp 40))),
   .vg (.mov .r10 (.reg .rdx)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.alu .add .r11 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 32))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.imul .rsi .r8),
   .vg (.alu .add .r10 (.reg .r11)),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.alu .add .r12 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 40))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r11 (.reg .r12)),
   .vg (.mov .r12 (.reg .rdx)),
   .vg (.alu .adc .r12 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.alu .add .r13 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 48))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r12 (.reg .r13)),
   .vg (.mov .r13 (.reg .rdx)),
   .vg (.alu .adc .r13 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 56))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r13 (.reg .r14)),
   .vg (.mov .r14 (.reg .rdx)),
   .vg (.alu .adc .r14 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.mov .rbx (.reg .rsi)),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 0))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r14 (.reg .r15)),
   .vg (.mov .r15 (.reg .rdx)),
   .vg (.alu .adc .r15 (.imm 0)),
   .dec32 .rcx]

/-- Step `np` and whether it has words left past these eight. -/
def redEnd : List Instr :=
  [.lea .rbp (m .rbp 64),
   .vg (.alu .xor .rax (.reg .rax)),
   .vg (.mov .rdx (.mem (m .rsp 16))),
   .vg (.alu .cmp .rbp (.mem (m .rsp 8)))]

/-- Add the next eight words of `t`, keeping their carry, and start multiplying `np`'s next eight words by the saved multipliers. -/
def tailHead : List Instr :=
  [.vg (.alu .add .r8 (.mem (m .rdi 0))),
   .vg (.alu .adc .r9 (.mem (m .rdi 8))),
   .vg (.alu .adc .r10 (.mem (m .rdi 16))),
   .vg (.alu .adc .r11 (.mem (m .rdi 24))),
   .vg (.alu .adc .r12 (.mem (m .rdi 32))),
   .vg (.alu .adc .r13 (.mem (m .rdi 40))),
   .vg (.alu .adc .r14 (.mem (m .rdi 48))),
   .vg (.alu .adc .r15 (.mem (m .rdi 56))),
   .vg (.alu .sbb .rsi (.reg .rsi)),
   .vg (.mov .rbx (.mem (m .rsp 112))),
   .vg (.mov32 .rcx (.imm 8)),
   .vg (.mov .rax (.mem (m .rbp 0))),
   .jmpAlign 32]

/-- One saved multiplier times `np`'s next eight words, added into `t`. -/
def tail : List Instr :=
  [.vg (.mul .rbx),
   .vg (.alu .add .r8 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 8))),
   .vg (.store (m .rdi 0) .r8),
   .vg (.mov .r8 (.reg .rdx)),
   .vg (.alu .adc .r8 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.alu .add .r9 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 16))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r8 (.reg .r9)),
   .lea .rdi (m .rdi 8),
   .vg (.mov .r9 (.reg .rdx)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 24))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r9 (.reg .r10)),
   .vg (.mov .r10 (.reg .rdx)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.alu .add .r11 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 32))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r10 (.reg .r11)),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.alu .add .r12 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 40))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r11 (.reg .r12)),
   .vg (.mov .r12 (.reg .rdx)),
   .vg (.alu .adc .r12 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.alu .add .r13 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 48))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r12 (.reg .r13)),
   .vg (.mov .r13 (.reg .rdx)),
   .vg (.alu .adc .r13 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rbp 56))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r13 (.reg .r14)),
   .vg (.mov .r14 (.reg .rdx)),
   .vg (.alu .adc .r14 (.imm 0)),
   .vg (.mul .rbx),
   .vg (.mov .rbx (.mem (mx .rsp .rcx 8 40))),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r14 (.reg .r15)),
   .vg (.mov .rax (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rdx)),
   .vg (.alu .adc .r15 (.imm 0)),
   .dec32 .rcx]

/-- Step `np`, and whether it has words left. -/
def tailEnd : List Instr :=
  [.lea .rbp (m .rbp 64),
   .vg (.mov .rdx (.mem (m .rsp 16))),
   .vg (.alu .cmp .rbp (.mem (m .rsp 8)))]

/-- Add the next eight words of `t`, with the carry kept, for `np`'s next eight words. -/
def tailNext : List Instr :=
  [.vg (.mov .rbx (.mem (m .rsp 112))),
   .neg .rsi,
   .vg (.mov .rax (.mem (m .rbp 0))),
   .vg (.alu .adc .r8 (.mem (m .rdi 0))),
   .vg (.alu .adc .r9 (.mem (m .rdi 8))),
   .vg (.alu .adc .r10 (.mem (m .rdi 16))),
   .vg (.alu .adc .r11 (.mem (m .rdi 24))),
   .vg (.alu .adc .r12 (.mem (m .rdi 32))),
   .vg (.alu .adc .r13 (.mem (m .rdi 40))),
   .vg (.alu .adc .r14 (.mem (m .rdi 48))),
   .vg (.alu .adc .r15 (.mem (m .rdi 56))),
   .vg (.alu .sbb .rsi (.reg .rsi)),
   .vg (.mov32 .rcx (.imm 8)),
   .jmpAlign 32]

/-- Fold in the top carry. -/
def tailDone : List Instr :=
  [.vg (.alu .xor .rax (.reg .rax)),
   .vg (.alu .add .r8 (.mem (m .rdx 0))),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.alu .adc .r12 (.imm 0)),
   .vg (.alu .adc .r13 (.imm 0)),
   .vg (.alu .adc .r14 (.imm 0)),
   .vg (.alu .adc .r15 (.imm 0)),
   .vg (.alu .adc .rax (.imm 0)),
   .neg .rsi]

/-- Add `t`'s next eight words, store the eight reduced words, and whether `t` has words left to reduce. -/
def noTail : List Instr :=
  [.vg (.alu .adc .r8 (.mem (m .rdi 0))),
   .vg (.alu .adc .r9 (.mem (m .rdi 8))),
   .vg (.alu .adc .r10 (.mem (m .rdi 16))),
   .vg (.alu .adc .r11 (.mem (m .rdi 24))),
   .vg (.alu .adc .r12 (.mem (m .rdi 32))),
   .vg (.alu .adc .r13 (.mem (m .rdi 40))),
   .vg (.alu .adc .r14 (.mem (m .rdi 48))),
   .vg (.alu .adc .r15 (.mem (m .rdi 56))),
   .vg (.alu .adc .rax (.imm 0)),
   .vg (.mov .rcx (.mem (m .rbp (-8)))),
   .vg (.alu .xor .rsi (.reg .rsi)),
   .vg (.movqR .rbp .xmm2),
   .vg (.store (m .rdi 0) .r8),
   .vg (.store (m .rdi 8) .r9),
   .vg (.movqR .r9 .xmm3),
   .vg (.store (m .rdi 16) .r10),
   .vg (.store (m .rdi 24) .r11),
   .vg (.store (m .rdi 32) .r12),
   .vg (.store (m .rdi 40) .r13),
   .vg (.store (m .rdi 48) .r14),
   .vg (.store (m .rdi 56) .r15),
   .lea .rdi (m .rdi 64),
   .vg (.alu .cmp .rdi (.reg .rdx))]
/-- A row pair of the products: `a[i]` and `a[i+1]` times every later word of `a`. -/
def outerPass : Prog isa :=
  .seq (.block outerHead) <|
  .seq (.loop (.block inner) (.vg .ne)) <|
  .block outerTail

/-- The rest of a reduction round: `np`'s next eight words times the saved multipliers. -/
def tailPass : Prog isa :=
  .seq (.block tailNext) <|
  .seq (.loop (.block tail) (.vg .ne)) <|
  .block tailEnd

/-- A reduction round: eight multipliers, then their products with the rest of `np`. -/
def redPass : Prog isa :=
  .seq (.block redHead) <|
  .seq (.loop (.block red) (.vg .ne)) <|
  .seq (.block redEnd) <|
  .seq (.ite (.vg .ae) (.block [])
    (.seq (.block tailHead) <|
     .seq (.loop (.block tail) (.vg .ne)) <|
     .seq (.block tailEnd) <|
     .seq (.ite (.vg .ae) (.block []) (.loop tailPass (.vg .b))) <|
     .block tailDone)) <|
  .block noTail

/-- The function's body, before its `rep ret`. -/
def prog : Prog isa :=
  .seq (.block entry) <|
  .seq (.loop (.block first) (.vg .ne)) <|
  .seq (.block firstEnd) <|
  .seq (.loop outerPass (.vg .ne)) <|
  .seq (.block triEnd) <|
  .seq (.loop (.block shift) (.vg .ne)) <|
  .seq (.block shiftEnd) <|
  .loop redPass (.vg .b)

end Rind.X86_64.Sqr8x
