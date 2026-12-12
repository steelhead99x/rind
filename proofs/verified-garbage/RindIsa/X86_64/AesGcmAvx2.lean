-- Copyright 2024 The BoringSSL Authors
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# AES-GCM's AVX2 update kernels

rind's naked functions `low::x86_64::aes_gcm_vaes::aes_gcm_enc_update_vaes_avx2`
and `aes_gcm_dec_update_vaes_avx2`, its structured copies of BoringSSL's
(`crypto/fipsmodule/aes/asm/aes-gcm-avx2-x86_64.pl` at a003590712db258f80de823b660ee788589c98cf), in rind's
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

/-- The name of BoringSSL's `bswap_mask`. -/
def bswapMaskName : String := "bswap_mask"

/-- `bswap_mask`'s words. -/
def bswapMask : List (BitVec 64) := [0x08090a0b0c0d0e0f, 0x0001020304050607]

/-- The name of BoringSSL's `gfpoly`. -/
def gfpolyName : String := "gfpoly"

/-- `gfpoly`'s words. -/
def gfpoly : List (BitVec 64) := [0x0000000000000001, 0xc200000000000000]

/-- The name of BoringSSL's `ctr_pattern`. -/
def ctrPatternName : String := "ctr_pattern"

/-- `ctr_pattern`'s words. -/
def ctrPattern : List (BitVec 64) := [0x0000000000000000, 0x0000000000000000, 0x0000000000000001, 0x0000000000000000]

/-- The name of BoringSSL's `inc_2blocks`. -/
def inc2blocksName : String := "inc_2blocks"

/-- `inc_2blocks`'s words. -/
def inc2blocks : List (BitVec 64) := [0x0000000000000002, 0x0000000000000000, 0x0000000000000002, 0x0000000000000000]

/-- The statics the kernels read: each its name in the programs, its Rust
path, and its words. -/
def statics : List (String × String × List (BitVec 64)) :=
  [(bswapMaskName, "rind::low::x86_64::aes_gcm_vaes::AVX2_BSWAP_MASK", bswapMask),
   (gfpolyName, "rind::low::x86_64::aes_gcm_vaes::AVX2_GFPOLY", gfpoly),
   (ctrPatternName, "rind::low::x86_64::aes_gcm_vaes::AVX2_CTR_PATTERN", ctrPattern),
   (inc2blocksName, "rind::low::x86_64::aes_gcm_vaes::AVX2_INC_2BLOCKS", inc2blocks)]

namespace EncUpdate

/-- rind's entry: BoringSSL's, but taking `xi` after the counter block at `r8`, the key's length in bytes in `rsi`, and the output at the input. -/
def begin : List Instr :=
  [.push .r12,
   .lea .r12 (m .r8 16),
   .rip (.vbroadcasti128 .xmm0) bswapMaskName bswapMask,
   .vg (.vmovdquLoad .l128 .xmm1 (m .r12 0)),
   v (.vbin .vpshufb .l128 .xmm1 .xmm1 .xmm0),
   .vg (.vbroadcasti128 .xmm11 (m .r8 0)),
   v (.vbin .vpshufb .l256 .xmm11 .xmm11 .xmm0),
   .vg (.mov .r10 (.reg .rsi)),
   .vg (.mov .rsi (.reg .rdi)),
   .lea .r11 (ms .rcx .r10 4 96),
   .vg (.vbroadcasti128 .xmm9 (m .rcx 0)),
   .vg (.vbroadcasti128 .xmm10 (m .r11 0)),
   .rip (.vbin .vpaddd .l256 .xmm11 .xmm11) ctrPatternName ctrPattern,
   .vg (.alu .cmp .rdx (.imm 127))]

/-- BoringSSL's `aes_gcm_enc_update_vaes_avx2+1`. -/
def begin_1 : List Instr :=
  [.vg (.vmovdquLoad .l256 .xmm7 (m .r9 128)),
   .vg (.vmovdquLoad .l256 .xmm8 (m .r9 160)),
   .rip (.vmovdqu .l256 .xmm2) inc2blocksName inc2blocks,
   v (.vbin .vpshufb .l256 .xmm12 .xmm11 .xmm0),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm2),
   v (.vbin .vpshufb .l256 .xmm13 .xmm11 .xmm0),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm2),
   v (.vbin .vpshufb .l256 .xmm14 .xmm11 .xmm0),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm2),
   v (.vbin .vpshufb .l256 .xmm15 .xmm11 .xmm0),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm2),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm9),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm9),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm9),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm9),
   .lea .rax (m .rcx 16)]

/-- BoringSSL's `vaesenc_loop_first_4_vecs`. -/
def vaesencLoopFirst4Vecs : List Instr :=
  [.vg (.vbroadcasti128 .xmm2 (m .rax 0)),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.alu .add .rax (.imm 16)),
   .vg (.alu .cmp .r11 (.reg .rax))]

/-- BoringSSL's `vaesenc_loop_first_4_vecs+1`. -/
def vaesencLoopFirst4Vecs_1 : List Instr :=
  [.vg (.vbinLoad .vpxor .l256 .xmm2 .xmm10 (m .rdi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm10 (m .rdi 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm5 .xmm10 (m .rdi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm6 .xmm10 (m .rdi 96)),
   v (.vbin .vaesenclast .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenclast .l256 .xmm13 .xmm13 .xmm3),
   v (.vbin .vaesenclast .l256 .xmm14 .xmm14 .xmm5),
   v (.vbin .vaesenclast .l256 .xmm15 .xmm15 .xmm6),
   .vg (.vmovdquStore .l256 (m .rsi 0) .xmm12),
   .vg (.vmovdquStore .l256 (m .rsi 32) .xmm13),
   .vg (.vmovdquStore .l256 (m .rsi 64) .xmm14),
   .vg (.vmovdquStore .l256 (m .rsi 96) .xmm15),
   .vg (.alu .sub .rdi (.imm (-128))),
   .vg (.alu .add .rdx (.imm (-128))),
   .vg (.alu .cmp .rdx (.imm 127))]

/-- BoringSSL's `crypt_loop_4x`. -/
def cryptLoop4x : List Instr :=
  [.rip (.vmovdqu .l256 .xmm2) inc2blocksName inc2blocks,
   v (.vbin .vpshufb .l256 .xmm12 .xmm11 .xmm0),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm2),
   v (.vbin .vpshufb .l256 .xmm13 .xmm11 .xmm0),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm2),
   v (.vbin .vpshufb .l256 .xmm14 .xmm11 .xmm0),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm2),
   v (.vbin .vpshufb .l256 .xmm15 .xmm11 .xmm0),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm2),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm9),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm9),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm9),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm9),
   .vg (.alu32 .cmp .r10 (.imm 24))]

/-- BoringSSL's `crypt_loop_4x+2`. -/
def cryptLoop4x_2 : List Instr :=
  [.vg (.vbroadcasti128 .xmm2 (m .r11 (-208))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-192))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2)]

/-- BoringSSL's `aes192`. -/
def aes192 : List Instr :=
  [.vg (.vbroadcasti128 .xmm2 (m .r11 (-176))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-160))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2)]

/-- BoringSSL's `aes128`. -/
def aes128 : List Instr :=
  [.prefetcht0 (m .rdi 512),
   .prefetcht0 (m .rdi 576),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rsi 0)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 0)),
   v (.vbin .vpxor .l256 .xmm3 .xmm3 .xmm1),
   v (.vpclmulqdq .l256 .xmm5 .xmm3 .xmm4 0),
   v (.vpclmulqdq .l256 .xmm1 .xmm3 .xmm4 17),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm6 .xmm2 .xmm7 0),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-144))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-128))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rsi 32)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 32)),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 17),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm2 .xmm2 .xmm7 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-112))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rsi 64)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 64)),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-96))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 17),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-80))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm2 .xmm2 .xmm8 0),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rsi 96)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-64))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 96)),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 17),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm2 .xmm2 .xmm8 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-48))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm5),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm1),
   .rip (.vbroadcasti128 .xmm4) gfpolyName gfpoly,
   v (.vpclmulqdq .l256 .xmm2 .xmm4 .xmm5 1),
   v (.vpshufd .l256 .xmm5 .xmm5 78),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm5),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-32))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm4 .xmm6 1),
   v (.vpshufd .l256 .xmm6 .xmm6 78),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm6),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-16))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   v (.vextracti128 .xmm2 .xmm1 1),
   v (.vbin .vpxor .l128 .xmm1 .xmm1 .xmm2),
   .vg (.alu .sub .rsi (.imm (-128))),
   .vg (.vbinLoad .vpxor .l256 .xmm2 .xmm10 (m .rdi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm10 (m .rdi 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm5 .xmm10 (m .rdi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm6 .xmm10 (m .rdi 96)),
   v (.vbin .vaesenclast .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenclast .l256 .xmm13 .xmm13 .xmm3),
   v (.vbin .vaesenclast .l256 .xmm14 .xmm14 .xmm5),
   v (.vbin .vaesenclast .l256 .xmm15 .xmm15 .xmm6),
   .vg (.vmovdquStore .l256 (m .rsi 0) .xmm12),
   .vg (.vmovdquStore .l256 (m .rsi 32) .xmm13),
   .vg (.vmovdquStore .l256 (m .rsi 64) .xmm14),
   .vg (.vmovdquStore .l256 (m .rsi 96) .xmm15),
   .vg (.alu .sub .rdi (.imm (-128))),
   .vg (.alu .add .rdx (.imm (-128))),
   .vg (.alu .cmp .rdx (.imm 127))]

/-- BoringSSL's `ghash_last_ciphertext_4x`. -/
def ghashLastCiphertext4x : List Instr :=
  [.vg (.vmovdquLoad .l256 .xmm3 (m .rsi 0)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 0)),
   v (.vbin .vpxor .l256 .xmm3 .xmm3 .xmm1),
   v (.vpclmulqdq .l256 .xmm5 .xmm3 .xmm4 0),
   v (.vpclmulqdq .l256 .xmm1 .xmm3 .xmm4 17),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm6 .xmm2 .xmm7 0),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rsi 32)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 32)),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 17),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm2 .xmm2 .xmm7 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rsi 64)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 64)),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 17),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm2 .xmm2 .xmm8 0),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rsi 96)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 96)),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 17),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm2 .xmm2 .xmm8 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm5),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm1),
   .rip (.vbroadcasti128 .xmm4) gfpolyName gfpoly,
   v (.vpclmulqdq .l256 .xmm2 .xmm4 .xmm5 1),
   v (.vpshufd .l256 .xmm5 .xmm5 78),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm5),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm4 .xmm6 1),
   v (.vpshufd .l256 .xmm6 .xmm6 78),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm6),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   v (.vextracti128 .xmm2 .xmm1 1),
   v (.vbin .vpxor .l128 .xmm1 .xmm1 .xmm2),
   .vg (.alu .sub .rsi (.imm (-128)))]

/-- BoringSSL's `crypt_loop_4x_done`. -/
def cryptLoop4xDone : List Instr :=
  [.vg (.alu .test .rdx (.reg .rdx))]

/-- BoringSSL's `crypt_loop_4x_done+1`. -/
def cryptLoop4xDone_1 : List Instr :=
  [.lea .r8 (m .r9 128),
   .vg (.alu .sub .r8 (.reg .rdx)),
   v (.vbin .vpxor .l128 .xmm5 .xmm5 .xmm5),
   v (.vbin .vpxor .l128 .xmm6 .xmm6 .xmm6),
   v (.vbin .vpxor .l128 .xmm7 .xmm7 .xmm7),
   .vg (.alu .cmp .rdx (.imm 64))]

/-- BoringSSL's `crypt_loop_4x_done+2`. -/
def cryptLoop4xDone_2 : List Instr :=
  [v (.vbin .vpshufb .l256 .xmm12 .xmm11 .xmm0),
   .rip (.vbin .vpaddd .l256 .xmm11 .xmm11) inc2blocksName inc2blocks,
   v (.vbin .vpshufb .l256 .xmm13 .xmm11 .xmm0),
   .rip (.vbin .vpaddd .l256 .xmm11 .xmm11) inc2blocksName inc2blocks,
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm9),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm9),
   .lea .rax (m .rcx 16)]

/-- BoringSSL's `vaesenc_loop_tail_1`. -/
def vaesencLoopTail1 : List Instr :=
  [.vg (.vbroadcasti128 .xmm2 (m .rax 0)),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   .vg (.alu .add .rax (.imm 16)),
   .vg (.alu .cmp .r11 (.reg .rax))]

/-- BoringSSL's `vaesenc_loop_tail_1+1`. -/
def vaesencLoopTail1_1 : List Instr :=
  [v (.vbin .vaesenclast .l256 .xmm12 .xmm12 .xmm10),
   v (.vbin .vaesenclast .l256 .xmm13 .xmm13 .xmm10),
   .vg (.vmovdquLoad .l256 .xmm2 (m .rdi 0)),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rdi 32)),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm3),
   .vg (.vmovdquStore .l256 (m .rsi 0) .xmm12),
   .vg (.vmovdquStore .l256 (m .rsi 32) .xmm13),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm0),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm1),
   .vg (.vmovdquLoad .l256 .xmm2 (m .r8 0)),
   .vg (.vmovdquLoad .l256 .xmm3 (m .r8 32)),
   v (.vpclmulqdq .l256 .xmm5 .xmm12 .xmm2 0),
   v (.vpclmulqdq .l256 .xmm6 .xmm12 .xmm2 1),
   v (.vpclmulqdq .l256 .xmm4 .xmm12 .xmm2 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l256 .xmm7 .xmm12 .xmm2 17),
   v (.vpclmulqdq .l256 .xmm4 .xmm13 .xmm3 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm4),
   v (.vpclmulqdq .l256 .xmm4 .xmm13 .xmm3 1),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l256 .xmm4 .xmm13 .xmm3 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l256 .xmm4 .xmm13 .xmm3 17),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm4),
   .vg (.alu .add .r8 (.imm 64)),
   .vg (.alu .add .rdi (.imm 64)),
   .vg (.alu .add .rsi (.imm 64)),
   .vg (.alu .sub .rdx (.imm 64))]

/-- BoringSSL's `vaesenc_loop_tail_1+2`. -/
def vaesencLoopTail1_2 : List Instr :=
  [v (.vbin .vpxor .l128 .xmm1 .xmm1 .xmm1)]

/-- BoringSSL's `lessthan64bytes`. -/
def lessthan64bytes : List Instr :=
  [v (.vbin .vpshufb .l256 .xmm12 .xmm11 .xmm0),
   .rip (.vbin .vpaddd .l256 .xmm11 .xmm11) inc2blocksName inc2blocks,
   v (.vbin .vpshufb .l256 .xmm13 .xmm11 .xmm0),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm9),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm9),
   .lea .rax (m .rcx 16)]

/-- BoringSSL's `vaesenc_loop_tail_2`. -/
def vaesencLoopTail2 : List Instr :=
  [.vg (.vbroadcasti128 .xmm2 (m .rax 0)),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   .vg (.alu .add .rax (.imm 16)),
   .vg (.alu .cmp .r11 (.reg .rax))]

/-- BoringSSL's `vaesenc_loop_tail_2+1`. -/
def vaesencLoopTail2_1 : List Instr :=
  [v (.vbin .vaesenclast .l256 .xmm12 .xmm12 .xmm10),
   v (.vbin .vaesenclast .l256 .xmm13 .xmm13 .xmm10),
   .vg (.alu .cmp .rdx (.imm 32))]

/-- BoringSSL's `xor_one_block`. -/
def xorOneBlock : List Instr :=
  [.vg (.vmovdquLoad .l128 .xmm2 (m .rdi 0)),
   v (.vbin .vpxor .l128 .xmm12 .xmm12 .xmm2),
   .vg (.vmovdquStore .l128 (m .rsi 0) .xmm12),
   v (.vbin .vpshufb .l128 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpxor .l128 .xmm12 .xmm12 .xmm1),
   .vg (.vmovdquLoad .l128 .xmm2 (m .r8 0))]

/-- BoringSSL's `xor_two_blocks`. -/
def xorTwoBlocks : List Instr :=
  [.vg (.vmovdquLoad .l256 .xmm2 (m .rdi 0)),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm2),
   .vg (.vmovdquStore .l256 (m .rsi 0) .xmm12),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm1),
   .vg (.vmovdquLoad .l256 .xmm2 (m .r8 0))]

/-- BoringSSL's `xor_three_blocks`. -/
def xorThreeBlocks : List Instr :=
  [.vg (.vmovdquLoad .l256 .xmm2 (m .rdi 0)),
   .vg (.vmovdquLoad .l128 .xmm3 (m .rdi 32)),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vpxor .l128 .xmm13 .xmm13 .xmm3),
   .vg (.vmovdquStore .l256 (m .rsi 0) .xmm12),
   .vg (.vmovdquStore .l128 (m .rsi 32) .xmm13),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l128 .xmm13 .xmm13 .xmm0),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm1),
   .vg (.vmovdquLoad .l256 .xmm2 (m .r8 0)),
   .vg (.vmovdquLoad .l128 .xmm3 (m .r8 32)),
   v (.vpclmulqdq .l128 .xmm4 .xmm13 .xmm3 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm4),
   v (.vpclmulqdq .l128 .xmm4 .xmm13 .xmm3 1),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l128 .xmm4 .xmm13 .xmm3 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l128 .xmm4 .xmm13 .xmm3 17),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm4)]

/-- BoringSSL's `ghash_mul_one_vec_unreduced`. -/
def ghashMulOneVecUnreduced : List Instr :=
  [v (.vpclmulqdq .l256 .xmm4 .xmm12 .xmm2 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm4),
   v (.vpclmulqdq .l256 .xmm4 .xmm12 .xmm2 1),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l256 .xmm4 .xmm12 .xmm2 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l256 .xmm4 .xmm12 .xmm2 17),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm4)]

/-- BoringSSL's `reduce`. -/
def reduction : List Instr :=
  [.rip (.vbroadcasti128 .xmm2) gfpolyName gfpoly,
   v (.vpclmulqdq .l256 .xmm3 .xmm2 .xmm5 1),
   v (.vpshufd .l256 .xmm5 .xmm5 78),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm5),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vpclmulqdq .l256 .xmm3 .xmm2 .xmm6 1),
   v (.vpshufd .l256 .xmm6 .xmm6 78),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm6),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm3),
   v (.vextracti128 .xmm1 .xmm7 1),
   v (.vbin .vpxor .l128 .xmm1 .xmm1 .xmm7)]

/-- BoringSSL's `done`. -/
def store : List Instr :=
  [v (.vbin .vpshufb .l128 .xmm1 .xmm1 .xmm0),
   .vg (.vmovdquStore .l128 (m .r12 0) .xmm1),
   v .vzeroupper,
   .pop .r12]

end EncUpdate

/-- rind's copy of BoringSSL's `aes_gcm_enc_update_vaes_avx2`, but for its `ret`. -/
def encUpdate : Prog isa :=
  open EncUpdate in
  seqs
    [.block begin,
    .ite (.be)
      (.block [])
      (seqs
         [.block begin_1,
         .loop
           (.block vaesencLoopFirst4Vecs)
           (.vg .ne),
         .block vaesencLoopFirst4Vecs_1,
         .ite (.be)
           (.block [])
           (.loop
              (seqs
                 [.block [.align 16],
                 .block cryptLoop4x,
                 .ite (.l)
                   (.block [])
                   (seqs
                      [.ite (.vg .e)
                        (.block [])
                        (.block cryptLoop4x_2),
                      .block aes192]),
                 .block aes128])
              (.a)),
         .block ghashLastCiphertext4x]),
    seqs
      [.block cryptLoop4xDone,
      .ite (.vg .e)
        (.block [])
        (seqs
           [.block cryptLoop4xDone_1,
           .ite (.vg .b)
             (.block [])
             (seqs
                [.block cryptLoop4xDone_2,
                .loop
                  (.block vaesencLoopTail1)
                  (.vg .ne),
                .block vaesencLoopTail1_1,
                .ite (.vg .e)
                  (.block [])
                  (.block vaesencLoopTail1_2)]),
           .ite (.vg .e)
             (.block [])
             (seqs
                [.block lessthan64bytes,
                .loop
                  (.block vaesencLoopTail2)
                  (.vg .ne),
                .block vaesencLoopTail2_1,
                .ite (.vg .b)
                  (.block xorOneBlock)
                  (.ite (.vg .e)
                     (.block xorTwoBlocks)
                     (.block xorThreeBlocks)),
                .block ghashMulOneVecUnreduced]),
           .block reduction]),
      .block store]]

namespace DecUpdate

/-- rind's entry: BoringSSL's, but taking `xi` after the counter block at `r8`, the key's length in bytes in `rsi`, and the output at the input. -/
def begin : List Instr :=
  [.push .r12,
   .lea .r12 (m .r8 16),
   .rip (.vbroadcasti128 .xmm0) bswapMaskName bswapMask,
   .vg (.vmovdquLoad .l128 .xmm1 (m .r12 0)),
   v (.vbin .vpshufb .l128 .xmm1 .xmm1 .xmm0),
   .vg (.vbroadcasti128 .xmm11 (m .r8 0)),
   v (.vbin .vpshufb .l256 .xmm11 .xmm11 .xmm0),
   .vg (.mov .r10 (.reg .rsi)),
   .vg (.mov .rsi (.reg .rdi)),
   .lea .r11 (ms .rcx .r10 4 96),
   .vg (.vbroadcasti128 .xmm9 (m .rcx 0)),
   .vg (.vbroadcasti128 .xmm10 (m .r11 0)),
   .rip (.vbin .vpaddd .l256 .xmm11 .xmm11) ctrPatternName ctrPattern,
   .vg (.alu .cmp .rdx (.imm 127))]

/-- BoringSSL's `aes_gcm_dec_update_vaes_avx2+1`. -/
def begin_1 : List Instr :=
  [.vg (.vmovdquLoad .l256 .xmm7 (m .r9 128)),
   .vg (.vmovdquLoad .l256 .xmm8 (m .r9 160))]

/-- BoringSSL's `crypt_loop_4x`. -/
def cryptLoop4x : List Instr :=
  [.rip (.vmovdqu .l256 .xmm2) inc2blocksName inc2blocks,
   v (.vbin .vpshufb .l256 .xmm12 .xmm11 .xmm0),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm2),
   v (.vbin .vpshufb .l256 .xmm13 .xmm11 .xmm0),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm2),
   v (.vbin .vpshufb .l256 .xmm14 .xmm11 .xmm0),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm2),
   v (.vbin .vpshufb .l256 .xmm15 .xmm11 .xmm0),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm2),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm9),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm9),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm9),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm9),
   .vg (.alu32 .cmp .r10 (.imm 24))]

/-- BoringSSL's `crypt_loop_4x+2`. -/
def cryptLoop4x_2 : List Instr :=
  [.vg (.vbroadcasti128 .xmm2 (m .r11 (-208))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-192))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2)]

/-- BoringSSL's `aes192`. -/
def aes192 : List Instr :=
  [.vg (.vbroadcasti128 .xmm2 (m .r11 (-176))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-160))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2)]

/-- BoringSSL's `aes128`. -/
def aes128 : List Instr :=
  [.prefetcht0 (m .rdi 512),
   .prefetcht0 (m .rdi 576),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rdi 0)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 0)),
   v (.vbin .vpxor .l256 .xmm3 .xmm3 .xmm1),
   v (.vpclmulqdq .l256 .xmm5 .xmm3 .xmm4 0),
   v (.vpclmulqdq .l256 .xmm1 .xmm3 .xmm4 17),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm6 .xmm2 .xmm7 0),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-144))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-128))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rdi 32)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 32)),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 17),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm2 .xmm2 .xmm7 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-112))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rdi 64)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 64)),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-96))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 17),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-80))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm2 .xmm2 .xmm8 0),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rdi 96)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-64))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 96)),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 17),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm2 .xmm2 .xmm8 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-48))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm5),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm1),
   .rip (.vbroadcasti128 .xmm4) gfpolyName gfpoly,
   v (.vpclmulqdq .l256 .xmm2 .xmm4 .xmm5 1),
   v (.vpshufd .l256 .xmm5 .xmm5 78),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm5),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-32))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm4 .xmm6 1),
   v (.vpshufd .l256 .xmm6 .xmm6 78),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm6),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   .vg (.vbroadcasti128 .xmm2 (m .r11 (-16))),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   v (.vbin .vaesenc .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vaesenc .l256 .xmm15 .xmm15 .xmm2),
   v (.vextracti128 .xmm2 .xmm1 1),
   v (.vbin .vpxor .l128 .xmm1 .xmm1 .xmm2),
   .vg (.vbinLoad .vpxor .l256 .xmm2 .xmm10 (m .rdi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm10 (m .rdi 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm5 .xmm10 (m .rdi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm6 .xmm10 (m .rdi 96)),
   v (.vbin .vaesenclast .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenclast .l256 .xmm13 .xmm13 .xmm3),
   v (.vbin .vaesenclast .l256 .xmm14 .xmm14 .xmm5),
   v (.vbin .vaesenclast .l256 .xmm15 .xmm15 .xmm6),
   .vg (.vmovdquStore .l256 (m .rsi 0) .xmm12),
   .vg (.vmovdquStore .l256 (m .rsi 32) .xmm13),
   .vg (.vmovdquStore .l256 (m .rsi 64) .xmm14),
   .vg (.vmovdquStore .l256 (m .rsi 96) .xmm15),
   .vg (.alu .sub .rdi (.imm (-128))),
   .vg (.alu .sub .rsi (.imm (-128))),
   .vg (.alu .add .rdx (.imm (-128))),
   .vg (.alu .cmp .rdx (.imm 127))]

/-- BoringSSL's `crypt_loop_4x_done`. -/
def cryptLoop4xDone : List Instr :=
  [.vg (.alu .test .rdx (.reg .rdx))]

/-- BoringSSL's `crypt_loop_4x_done+1`. -/
def cryptLoop4xDone_1 : List Instr :=
  [.lea .r8 (m .r9 128),
   .vg (.alu .sub .r8 (.reg .rdx)),
   v (.vbin .vpxor .l128 .xmm5 .xmm5 .xmm5),
   v (.vbin .vpxor .l128 .xmm6 .xmm6 .xmm6),
   v (.vbin .vpxor .l128 .xmm7 .xmm7 .xmm7),
   .vg (.alu .cmp .rdx (.imm 64))]

/-- BoringSSL's `crypt_loop_4x_done+2`. -/
def cryptLoop4xDone_2 : List Instr :=
  [v (.vbin .vpshufb .l256 .xmm12 .xmm11 .xmm0),
   .rip (.vbin .vpaddd .l256 .xmm11 .xmm11) inc2blocksName inc2blocks,
   v (.vbin .vpshufb .l256 .xmm13 .xmm11 .xmm0),
   .rip (.vbin .vpaddd .l256 .xmm11 .xmm11) inc2blocksName inc2blocks,
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm9),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm9),
   .lea .rax (m .rcx 16)]

/-- BoringSSL's `vaesenc_loop_tail_1`. -/
def vaesencLoopTail1 : List Instr :=
  [.vg (.vbroadcasti128 .xmm2 (m .rax 0)),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   .vg (.alu .add .rax (.imm 16)),
   .vg (.alu .cmp .r11 (.reg .rax))]

/-- BoringSSL's `vaesenc_loop_tail_1+1`. -/
def vaesencLoopTail1_1 : List Instr :=
  [v (.vbin .vaesenclast .l256 .xmm12 .xmm12 .xmm10),
   v (.vbin .vaesenclast .l256 .xmm13 .xmm13 .xmm10),
   .vg (.vmovdquLoad .l256 .xmm2 (m .rdi 0)),
   .vg (.vmovdquLoad .l256 .xmm3 (m .rdi 32)),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm3),
   .vg (.vmovdquStore .l256 (m .rsi 0) .xmm12),
   .vg (.vmovdquStore .l256 (m .rsi 32) .xmm13),
   v (.vbin .vpshufb .l256 .xmm12 .xmm2 .xmm0),
   v (.vbin .vpshufb .l256 .xmm13 .xmm3 .xmm0),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm1),
   .vg (.vmovdquLoad .l256 .xmm2 (m .r8 0)),
   .vg (.vmovdquLoad .l256 .xmm3 (m .r8 32)),
   v (.vpclmulqdq .l256 .xmm5 .xmm12 .xmm2 0),
   v (.vpclmulqdq .l256 .xmm6 .xmm12 .xmm2 1),
   v (.vpclmulqdq .l256 .xmm4 .xmm12 .xmm2 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l256 .xmm7 .xmm12 .xmm2 17),
   v (.vpclmulqdq .l256 .xmm4 .xmm13 .xmm3 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm4),
   v (.vpclmulqdq .l256 .xmm4 .xmm13 .xmm3 1),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l256 .xmm4 .xmm13 .xmm3 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l256 .xmm4 .xmm13 .xmm3 17),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm4),
   .vg (.alu .add .r8 (.imm 64)),
   .vg (.alu .add .rdi (.imm 64)),
   .vg (.alu .add .rsi (.imm 64)),
   .vg (.alu .sub .rdx (.imm 64))]

/-- BoringSSL's `vaesenc_loop_tail_1+2`. -/
def vaesencLoopTail1_2 : List Instr :=
  [v (.vbin .vpxor .l128 .xmm1 .xmm1 .xmm1)]

/-- BoringSSL's `lessthan64bytes`. -/
def lessthan64bytes : List Instr :=
  [v (.vbin .vpshufb .l256 .xmm12 .xmm11 .xmm0),
   .rip (.vbin .vpaddd .l256 .xmm11 .xmm11) inc2blocksName inc2blocks,
   v (.vbin .vpshufb .l256 .xmm13 .xmm11 .xmm0),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm9),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm9),
   .lea .rax (m .rcx 16)]

/-- BoringSSL's `vaesenc_loop_tail_2`. -/
def vaesencLoopTail2 : List Instr :=
  [.vg (.vbroadcasti128 .xmm2 (m .rax 0)),
   v (.vbin .vaesenc .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vaesenc .l256 .xmm13 .xmm13 .xmm2),
   .vg (.alu .add .rax (.imm 16)),
   .vg (.alu .cmp .r11 (.reg .rax))]

/-- BoringSSL's `vaesenc_loop_tail_2+1`. -/
def vaesencLoopTail2_1 : List Instr :=
  [v (.vbin .vaesenclast .l256 .xmm12 .xmm12 .xmm10),
   v (.vbin .vaesenclast .l256 .xmm13 .xmm13 .xmm10),
   .vg (.alu .cmp .rdx (.imm 32))]

/-- BoringSSL's `xor_one_block`. -/
def xorOneBlock : List Instr :=
  [.vg (.vmovdquLoad .l128 .xmm2 (m .rdi 0)),
   v (.vbin .vpxor .l128 .xmm12 .xmm12 .xmm2),
   .vg (.vmovdquStore .l128 (m .rsi 0) .xmm12),
   v (.vbin .vpshufb .l128 .xmm12 .xmm2 .xmm0),
   v (.vbin .vpxor .l128 .xmm12 .xmm12 .xmm1),
   .vg (.vmovdquLoad .l128 .xmm2 (m .r8 0))]

/-- BoringSSL's `xor_two_blocks`. -/
def xorTwoBlocks : List Instr :=
  [.vg (.vmovdquLoad .l256 .xmm2 (m .rdi 0)),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm2),
   .vg (.vmovdquStore .l256 (m .rsi 0) .xmm12),
   v (.vbin .vpshufb .l256 .xmm12 .xmm2 .xmm0),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm1),
   .vg (.vmovdquLoad .l256 .xmm2 (m .r8 0))]

/-- BoringSSL's `xor_three_blocks`. -/
def xorThreeBlocks : List Instr :=
  [.vg (.vmovdquLoad .l256 .xmm2 (m .rdi 0)),
   .vg (.vmovdquLoad .l128 .xmm3 (m .rdi 32)),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm2),
   v (.vbin .vpxor .l128 .xmm13 .xmm13 .xmm3),
   .vg (.vmovdquStore .l256 (m .rsi 0) .xmm12),
   .vg (.vmovdquStore .l128 (m .rsi 32) .xmm13),
   v (.vbin .vpshufb .l256 .xmm12 .xmm2 .xmm0),
   v (.vbin .vpshufb .l128 .xmm13 .xmm3 .xmm0),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm1),
   .vg (.vmovdquLoad .l256 .xmm2 (m .r8 0)),
   .vg (.vmovdquLoad .l128 .xmm3 (m .r8 32)),
   v (.vpclmulqdq .l128 .xmm4 .xmm13 .xmm3 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm4),
   v (.vpclmulqdq .l128 .xmm4 .xmm13 .xmm3 1),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l128 .xmm4 .xmm13 .xmm3 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l128 .xmm4 .xmm13 .xmm3 17),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm4)]

/-- BoringSSL's `ghash_mul_one_vec_unreduced`. -/
def ghashMulOneVecUnreduced : List Instr :=
  [v (.vpclmulqdq .l256 .xmm4 .xmm12 .xmm2 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm4),
   v (.vpclmulqdq .l256 .xmm4 .xmm12 .xmm2 1),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l256 .xmm4 .xmm12 .xmm2 16),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm4),
   v (.vpclmulqdq .l256 .xmm4 .xmm12 .xmm2 17),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm4)]

/-- BoringSSL's `reduce`. -/
def reduction : List Instr :=
  [.rip (.vbroadcasti128 .xmm2) gfpolyName gfpoly,
   v (.vpclmulqdq .l256 .xmm3 .xmm2 .xmm5 1),
   v (.vpshufd .l256 .xmm5 .xmm5 78),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm5),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vpclmulqdq .l256 .xmm3 .xmm2 .xmm6 1),
   v (.vpshufd .l256 .xmm6 .xmm6 78),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm6),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm3),
   v (.vextracti128 .xmm1 .xmm7 1),
   v (.vbin .vpxor .l128 .xmm1 .xmm1 .xmm7)]

/-- BoringSSL's `done`. -/
def store : List Instr :=
  [v (.vbin .vpshufb .l128 .xmm1 .xmm1 .xmm0),
   .vg (.vmovdquStore .l128 (m .r12 0) .xmm1),
   v .vzeroupper,
   .pop .r12]

end DecUpdate

/-- rind's copy of BoringSSL's `aes_gcm_dec_update_vaes_avx2`, but for its `ret`. -/
def decUpdate : Prog isa :=
  open DecUpdate in
  seqs
    [.block begin,
    .ite (.be)
      (.block [])
      (seqs
         [.block begin_1,
         .loop
           (seqs
              [.block [.align 16],
              .block cryptLoop4x,
              .ite (.l)
                (.block [])
                (seqs
                   [.ite (.vg .e)
                     (.block [])
                     (.block cryptLoop4x_2),
                   .block aes192]),
              .block aes128])
           (.a)]),
    seqs
      [.block cryptLoop4xDone,
      .ite (.vg .e)
        (.block [])
        (seqs
           [.block cryptLoop4xDone_1,
           .ite (.vg .b)
             (.block [])
             (seqs
                [.block cryptLoop4xDone_2,
                .loop
                  (.block vaesencLoopTail1)
                  (.vg .ne),
                .block vaesencLoopTail1_1,
                .ite (.vg .e)
                  (.block [])
                  (.block vaesencLoopTail1_2)]),
           .ite (.vg .e)
             (.block [])
             (seqs
                [.block lessthan64bytes,
                .loop
                  (.block vaesencLoopTail2)
                  (.vg .ne),
                .block vaesencLoopTail2_1,
                .ite (.vg .b)
                  (.block xorOneBlock)
                  (.ite (.vg .e)
                     (.block xorTwoBlocks)
                     (.block xorThreeBlocks)),
                .block ghashMulOneVecUnreduced]),
           .block reduction]),
      .block store]]

end Rind.X86_64.AesGcmAvx2
