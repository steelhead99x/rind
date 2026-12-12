-- Copyright 2024 The BoringSSL Authors
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# AES-GCM's AVX2 update kernels

rind's naked functions `low::x86_64::aes_gcm_vaes::aes_gcm_enc_update_vaes_avx2`
and `aes_gcm_dec_update_vaes_avx2`, its structured copies of BoringSSL's
(`crypto/fipsmodule/aes/asm/aes-gcm-avx2-x86_64.pl` at {rev}), in rind's
model of x86_64: `(inout = rdi, key_len = rsi, len = rdx, key = rcx, state
= r8, Htable = r9)`, `inout` the `len` bytes they encrypt or decrypt in
place, a multiple of 16, `key` BoringSSL's `AES_KEY` of `key_len` bytes'
key (16, 24, or 32), `state` the first counter block then the GHASH
accumulator `xi`, which they update, and `Htable` the key powers
`gcm_init_vpclmulqdq_avx2` writes. Each runs AES-CTR on VAES and GHASH on
VPCLMULQDQ over 256-bit vectors, two blocks to a register: 128 bytes a
loop, then two blocks of counters for 64 bytes or more of what is left and
two more for the rest, reducing GHASH once.

The copies keep BoringSSL's instructions but lay their control flow out as
`Code`'s `ite` and `loop`, so each program is one structured term. Where
BoringSSL's tail jumps past the code for fewer than 64 bytes that its test
for them also jumps to, the copy falls to one more test of ZF; where its
last one to three blocks jump to their shared GHASH multiply, each `if`
falls to it. Their entry takes in registers what BoringSSL's loads from
memory: `xi`'s address, BoringSSL's seventh argument, on the stack, is 16
bytes past the counter block's, and the key's length, from the round count
in the key, is `rsi`, which the output's pointer no longer needs as it is
the input's. ALGORITHMS.md lists them as deliberate changes.

`admin/prove lean` checks that `function encUpdate plainRet` and `function
decUpdate plainRet` are the functions' bytes and relocations as rind's build
emits them, and that the statics each reads begin with the words below.
-/

namespace Rind.X86_64.AesGcmAvx2

open VG VG.X86_64

/-- `[b + d]` -/
def m (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

/-- `[b + i * s + d]` -/
def ms (b i : Reg) (s : Nat) (d : Int) : MemOp := { base := b, index := some i, scale := s, disp := d }

/-- An AVX instruction. -/
def v (o : VOp) : Instr := .vg (.vop o)

/-- The programs in order. -/
def seqs : List (Prog isa) → Prog isa
  | [] => .block []
  | [a] => a
  | a :: r => .seq a (seqs r)

