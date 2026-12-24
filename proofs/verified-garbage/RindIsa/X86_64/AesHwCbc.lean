-- Copyright 2009-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# The serial encryption loop of aws-lc's `aes_hw_cbc_encrypt`

rind's naked function `low::x86_64::aes_cbc::aes_hw_cbc_encrypt` is aws-lc's
`aes_hw_cbc_encrypt` (`crypto/fipsmodule/aes/asm/aesni-x86_64.pl`), which
rind's `hw_encrypt` calls in place on whole blocks. `encLoop` is its loop
`.Laesni_cbc_enc_loop`, bytes `0x30` to `0x70` of the function as rind's
Linux release build emits it, the range of the HOL Light lemma `ENC_LOOP`
(`proofs/hol-light/x86_64/aes_hw_cbc_encrypt.ml`): per block at `rdi`, XOR
it with the first round key at `rcx` and into the chaining value in
`xmm2`, run `AESENC` with the round keys after it, `eax` counting the
`r10d` rounds down, then `AESENCLAST` with the next, store `xmm2` at `rsi`
and step both pointers a block, until `rdx` borrows.

The rest of the function does not lay out in `layout`'s structured control
flow: its partial-block tail is entered before this loop and jumps back to
its head, and its decryption calls helpers placed after the return.
`Proven.lean` registers only `encLoop` in `provenParts` for cosimulation
and comparison against the release object by `admin/prove`.
`encLoop_bytes` checks the loop's layout against the bytes listed for
that range in the HOL Light proof.
-/

namespace Rind.X86_64.AesHwCbc

open VG VG.X86_64

/-- `[b + d]` -/
def at_ (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

/-- Load the next block, XOR it with round key 0 and into the chaining
value, and load round key 1. -/
def head : List Instr :=
  [.ps (.movdquLoad .xmm3 (at_ .rdi 0)),
   .lea .rdi (at_ .rdi 16),
   .ps (.movdquLoad .xmm0 (at_ .rcx 0)),
   .ps (.movdquLoad .xmm1 (at_ .rcx 16)),
   .ps (.xop (.bin .pxor .xmm3 .xmm0)),
   .lea .rcx (at_ .rcx 32),
   .ps (.xop (.bin .pxor .xmm2 .xmm3))]

/-- One `AESENC` round, counting `eax` down, and the next round key. -/
def round : List Instr :=
  [.vg (.xop (.bin .aesenc .xmm2 .xmm1)),
   .dec32 .rax,
   .ps (.movdquLoad .xmm1 (at_ .rcx 0)),
   .lea .rcx (at_ .rcx 16)]

/-- `.Laesni_oop_enc1_13`: the rounds while `eax` is not zero. -/
def rounds : Prog isa := .loop (.block round) (.vg .ne)

/-- The last round, reset the round count and key pointer, store the
ciphertext block, and count the bytes left. -/
def store : List Instr :=
  [.vg (.xop (.bin .aesenclast .xmm2 .xmm1)),
   .vg (.mov32 .rax (.reg .r10)),
   .vg (.mov .rcx (.reg .r11)),
   .ps (.movdquStore (at_ .rsi 0) .xmm2),
   .lea .rsi (at_ .rsi 16),
   .vg (.alu .sub .rdx (.imm 16))]

/-- One block. -/
def block : Prog isa := .seq (.block head) (.seq rounds (.block store))

/-- `.Laesni_cbc_enc_loop`, until `sub rdx, 16` borrows. -/
def encLoop : Prog isa := .loop block (.vg .ae)

/-- The bytes `0x30` to `0x70` of `aes_hw_cbc_encrypt` in rind's
`x86_64-unknown-linux-gnu` release object, as `aes_hw_cbc_encrypt_mc` in
`proofs/hol-light/x86_64/aes_hw_cbc_encrypt.ml` lists them. -/
def encLoopBytes : List Nat :=
  [0x0f, 0x10, 0x1f, 0x48, 0x8d, 0x7f, 0x10, 0x0f, 0x10, 0x01, 0x0f, 0x10, 0x49, 0x10,
   0x0f, 0x57, 0xd8, 0x48, 0x8d, 0x49, 0x20, 0x0f, 0x57, 0xd3,
   0x66, 0x0f, 0x38, 0xdc, 0xd1, 0xff, 0xc8, 0x0f, 0x10, 0x09, 0x48, 0x8d, 0x49, 0x10, 0x75, 0xf0,
   0x66, 0x0f, 0x38, 0xdd, 0xd1, 0x44, 0x89, 0xd0, 0x4c, 0x89, 0xd9, 0x0f, 0x11, 0x16,
   0x48, 0x8d, 0x76, 0x10, 0x48, 0x83, 0xea, 0x10, 0x73, 0xc0]

/-- The loop lays out as those bytes, with no relocations, at `0x30` as
from any offset: it holds only relative branches. -/
theorem encLoop_bytes : layout encLoop 0x30 = some (encLoopBytes, []) := by decide +kernel

end Rind.X86_64.AesHwCbc
