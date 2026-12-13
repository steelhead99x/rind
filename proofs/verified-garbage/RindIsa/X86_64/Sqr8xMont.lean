-- Copyright 2005-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64.Sqr8x
public import RindIsa.X86_64.Sqrx8xMont
@[expose] public section

/-!
# rind's structured copy of aws-lc's `bn_sqr8x_mont`, by `bn_sqr8x_internal`

rind's naked function `low::x86_64::mont::bn_sqr8x_mont`, aws-lc's
`bn_sqr8x_mont` (`crypto/fipsmodule/bn/asm/x86_64-mont.pl`) for CPUs without
BMI2 and ADX, in rind's model of x86_64: `Sqrx8xMont.prog`, but that it calls
`bn_sqr8x_internal` (`Sqr8x.prog`), whose caller zeroes no scratch words, and
takes its result from the registers that routine returns, as aws-lc's branch
for these CPUs does. It ignores `rdx`, where aws-lc reads whether to square
by `mulx`.

`rind/src/low/x86_64/sqr8x_mont.s` is aws-lc's text without its test of
`rdx` and its branch to `bn_sqrx8x_internal`, with `Sqrx8xMont`'s `lea` for
the frame's alternative bound. `admin/prove lean` checks that `function prog`
is the function's bytes as rind's Linux release build emits it, with the
call's relocation to `bn_sqr8x_internal`.
-/

namespace Rind.X86_64.Sqr8xMont

open VG VG.X86_64 Rind.X86_64.Mul4x

/-- Save `n0` and the old stack pointer, and pass `np`, `rp`, `-8 num`, and zero in XMM registers. -/
def setup : List Instr :=
  [.vg (.mov .r10 (.reg .r9)),
   .neg .r9,
   .vg (.store (m .rsp 32) .r8),
   .vg (.store (m .rsp 40) .rax),
   .vg (.xop (.movq .xmm2 .rcx)),
   .vg (.xop (.bin .pxor .xmm0 .xmm0)),
   .vg (.xop (.movq .xmm1 .rdi)),
   .vg (.xop (.movq .xmm3 .r10))]

/-- Point `rbx` at `t`'s upper half and `rdi` at `rp`, and count the subtraction's four-word steps in `rcx`,
whose shift leaves CF clear. -/
def post : List Instr :=
  [.lea .rbx (mx .rdi .r9 1 0),
   .vg (.mov .rcx (.reg .r9)),
   .vg (.mov .rdx (.reg .r9)),
   .vg (.movqR .rdi .xmm1),
   .sar .rcx 5,
   .jmpAlign 32]

/-- The Rust path of the function the routine calls, as `RindIsa/Proven.lean` names it. -/
def internal : String := "rind::low::x86_64::mont::bn_sqr8x_internal"

def prog : Prog isa :=
  .seq (.block Sqrx8xMont.prologue) <|
  .seq (.ite (.vg .b) (.seq (.block [.align 32]) (.block Sqrx8xMont.spAlt)) (.block Sqrx8xMont.spNear)) <|
  .seq (.block Sqrx8xMont.frame) <|
  .seq (.ite .a (.loop (.seq (.block [.align 16]) (.block Sqrx8xMont.walk)) .a) (.block [])) <|
  .seq (.block setup) <|
  .seq (.call internal Sqr8x.prog) <|
  .seq (.block post) <|
  .seq (.loop (.block Sqrx8xMont.sub) (.vg .ne)) <|
  .seq (.block Sqrx8xMont.subTail) <|
  .seq (.loop (.block Sqrx8xMont.copy) (.vg .ne)) <|
  .block Sqrx8xMont.epilogue

end Rind.X86_64.Sqr8xMont
