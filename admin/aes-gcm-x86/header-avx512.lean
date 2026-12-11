-- Copyright 2024 The BoringSSL Authors
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# AES-GCM's AVX-512 update kernels

rind's naked functions `low::x86_64::aes_gcm_vaes::aes_gcm_enc_update_vaes_avx512`
and `aes_gcm_dec_update_vaes_avx512`, its structured copies of BoringSSL's
(`crypto/fipsmodule/aes/asm/aes-gcm-avx512-x86_64.pl` at {rev}), in rind's
model of x86_64: `(inout = rdi, key_len = rsi, len = rdx, key = rcx, state
= r8, Htable = r9)`, `inout` the `len` bytes they encrypt or decrypt in
place, `key` BoringSSL's `AES_KEY` of `key_len` bytes' key (16, 24, or 32),
`state` the first counter block then the GHASH accumulator `xi`, which they
update, and `Htable` the key powers `gcm_init_vpclmulqdq_avx512` writes.
Each runs AES-CTR on VAES and GHASH on VPCLMULQDQ over 512-bit vectors, four
blocks to a register: 256 bytes a loop, then a 64-byte vector at a time of
what is left, the last one partial under a mask, reducing GHASH once.

The copies keep BoringSSL's instructions but lay their control flow out as
`Code`'s `ite` and `loop`, so each program is one structured term. Where
BoringSSL's tail jumps past the partial vector's code that its test for
fewer than 64 bytes also jumps to, the copy falls to one more test of ZF.
Their entry takes in registers what BoringSSL's loads from memory: `xi`'s
address, BoringSSL's seventh argument, on the stack, is 16 bytes past the
counter block's, and the key's length, from the round count in the key, is
`rsi`, which the output's pointer no longer needs as it is the input's.
ALGORITHMS.md lists them as deliberate changes.

`admin/prove lean` checks that `function encUpdate plainRet` and `function
decUpdate plainRet` are the functions' bytes and relocations as rind's build
emits them, and that the statics each reads begin with the words below.
-/

namespace Rind.X86_64.AesGcmAvx512

open VG VG.X86_64

/-- `[b + d]` -/
def m (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

/-- `[b + i + d]` -/
def mi (b i : Reg) (d : Int) : MemOp := { base := b, index := some i, disp := d }

/-- `[b + i * s + d]` -/
def ms (b i : Reg) (s : Nat) (d : Int) : MemOp := { base := b, index := some i, scale := s, disp := d }

/-- An AVX instruction. -/
def v (o : VOp) : Instr := .vg (.vop o)

/-- The programs in order. -/
def seqs : List (Prog isa) → Prog isa
  | [] => .block []
  | [a] => a
  | a :: r => .seq a (seqs r)

