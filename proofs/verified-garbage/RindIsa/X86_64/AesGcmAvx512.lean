-- Copyright 2024 The BoringSSL Authors
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# AES-GCM's AVX-512 update kernels

rind's naked functions `low::x86_64::aes_gcm_vaes::aes_gcm_enc_update_vaes_avx512`
and `aes_gcm_dec_update_vaes_avx512`, its structured copies of BoringSSL's
(`crypto/fipsmodule/aes/asm/aes-gcm-avx512-x86_64.pl` at a003590712db258f80de823b660ee788589c98cf), in rind's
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
def ctrPattern : List (BitVec 64) := [0x0000000000000000, 0x0000000000000000, 0x0000000000000001, 0x0000000000000000, 0x0000000000000002, 0x0000000000000000, 0x0000000000000003, 0x0000000000000000]

/-- The name of BoringSSL's `inc_4blocks`. -/
def inc4blocksName : String := "inc_4blocks"

/-- `inc_4blocks`'s words. -/
def inc4blocks : List (BitVec 64) := [0x0000000000000004, 0x0000000000000000]

/-- The statics the kernels read: each its name in the programs, its Rust
path, and its words. -/
def statics : List (String × String × List (BitVec 64)) :=
  [(bswapMaskName, "rind::low::x86_64::aes_gcm_vaes::AVX512_BSWAP_MASK", bswapMask),
   (gfpolyName, "rind::low::x86_64::aes_gcm_vaes::AVX512_GFPOLY", gfpoly),
   (ctrPatternName, "rind::low::x86_64::aes_gcm_vaes::AVX512_CTR_PATTERN", ctrPattern),
   (inc4blocksName, "rind::low::x86_64::aes_gcm_vaes::AVX512_INC_4BLOCKS", inc4blocks)]

namespace EncUpdate

/-- rind's entry: BoringSSL's, but taking `xi` after the counter block at `r8`, the key's length in bytes in `rsi`, and the output at the input. -/
def begin : List Instr :=
  [.push .r12,
   .lea .r12 (m .r8 16),
   .rip (.vbroadcasti32x4 .xmm8) bswapMaskName bswapMask,
   .rip (.vbroadcasti32x4H .xmm31) gfpolyName gfpoly,
   .vg (.vmovdquLoad .l128 .xmm10 (m .r12 0)),
   v (.vbin .vpshufb .l128 .xmm10 .xmm10 .xmm8),
   .vg (.vbroadcasti32x4 .xmm12 (m .r8 0)),
   .zv (.bin .vpshufb (.lo .xmm12) (.lo .xmm12) (.lo .xmm8)),
   .vg (.mov .r10 (.reg .rsi)),
   .vg (.mov .rsi (.reg .rdi)),
   .lea .r11 (ms .rcx .r10 4 96),
   .vg (.vbroadcasti32x4 .xmm13 (m .rcx 0)),
   .vg (.vbroadcasti32x4 .xmm14 (m .r11 0)),
   .rip (.zbin .vpaddd .xmm12 .xmm12) ctrPatternName ctrPattern,
   .rip (.vbroadcasti32x4 .xmm11) inc4blocksName inc4blocks,
   .vg (.alu .cmp .rdx (.imm 256))]

/-- BoringSSL's `aes_gcm_enc_update_vaes_avx512+1`. -/
def begin_1 : List Instr :=
  [.vmovdqu8Load (.hi .xmm27) (m .r9 0),
   .vmovdqu8Load (.hi .xmm28) (m .r9 64),
   .vmovdqu8Load (.hi .xmm29) (m .r9 128),
   .vmovdqu8Load (.hi .xmm30) (m .r9 192),
   .zv (.bin .vpshufb (.lo .xmm0) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpshufb (.lo .xmm1) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpshufb (.lo .xmm2) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpshufb (.lo .xmm3) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm13)),
   .zv (.bin .vpxord (.lo .xmm1) (.lo .xmm1) (.lo .xmm13)),
   .zv (.bin .vpxord (.lo .xmm2) (.lo .xmm2) (.lo .xmm13)),
   .zv (.bin .vpxord (.lo .xmm3) (.lo .xmm3) (.lo .xmm13)),
   .lea .rax (m .rcx 16)]

/-- BoringSSL's `vaesenc_loop_first_4_vecs`. -/
def vaesencLoopFirst4Vecs : List Instr :=
  [.vg (.vbroadcasti32x4 .xmm9 (m .rax 0)),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.lo .xmm9)),
   .vg (.alu .add .rax (.imm 16)),
   .vg (.alu .cmp .r11 (.reg .rax))]

/-- BoringSSL's `vaesenc_loop_first_4_vecs+1`. -/
def vaesencLoopFirst4Vecs_1 : List Instr :=
  [.zbinLoad .vpxord .xmm4 .xmm14 (m .rdi 0),
   .zbinLoad .vpxord .xmm5 .xmm14 (m .rdi 64),
   .zbinLoad .vpxord .xmm6 .xmm14 (m .rdi 128),
   .zbinLoad .vpxord .xmm7 .xmm14 (m .rdi 192),
   .zv (.bin .vaesenclast (.lo .xmm4) (.lo .xmm0) (.lo .xmm4)),
   .zv (.bin .vaesenclast (.lo .xmm5) (.lo .xmm1) (.lo .xmm5)),
   .zv (.bin .vaesenclast (.lo .xmm6) (.lo .xmm2) (.lo .xmm6)),
   .zv (.bin .vaesenclast (.lo .xmm7) (.lo .xmm3) (.lo .xmm7)),
   .vmovdqu8Store (m .rsi 0) .xmm4,
   .vmovdqu8Store (m .rsi 64) .xmm5,
   .vmovdqu8Store (m .rsi 128) .xmm6,
   .vmovdqu8Store (m .rsi 192) .xmm7,
   .vg (.alu .add .rdi (.imm 256)),
   .vg (.alu .add .rsi (.imm 256)),
   .vg (.alu .sub .rdx (.imm 256)),
   .vg (.alu .cmp .rdx (.imm 256))]

/-- BoringSSL's `vaesenc_loop_first_4_vecs+2`. -/
def vaesencLoopFirst4Vecs_2 : List Instr :=
  [.vg (.vbroadcasti32x4 .xmm15 (m .r11 (-144))),
   .vg (.vbroadcasti32x4H .xmm16 (m .r11 (-128))),
   .vg (.vbroadcasti32x4H .xmm17 (m .r11 (-112))),
   .vg (.vbroadcasti32x4H .xmm18 (m .r11 (-96))),
   .vg (.vbroadcasti32x4H .xmm19 (m .r11 (-80))),
   .vg (.vbroadcasti32x4H .xmm20 (m .r11 (-64))),
   .vg (.vbroadcasti32x4H .xmm21 (m .r11 (-48))),
   .vg (.vbroadcasti32x4H .xmm22 (m .r11 (-32))),
   .vg (.vbroadcasti32x4H .xmm23 (m .r11 (-16)))]

/-- BoringSSL's `crypt_loop_4x`. -/
def cryptLoop4x : List Instr :=
  [.zv (.bin .vpshufb (.lo .xmm0) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpshufb (.lo .xmm1) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpshufb (.lo .xmm2) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpshufb (.lo .xmm3) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm13)),
   .zv (.bin .vpxord (.lo .xmm1) (.lo .xmm1) (.lo .xmm13)),
   .zv (.bin .vpxord (.lo .xmm2) (.lo .xmm2) (.lo .xmm13)),
   .zv (.bin .vpxord (.lo .xmm3) (.lo .xmm3) (.lo .xmm13)),
   .vg (.alu32 .cmp .r10 (.imm 24))]

/-- BoringSSL's `crypt_loop_4x+2`. -/
def cryptLoop4x_2 : List Instr :=
  [.vg (.vbroadcasti32x4 .xmm9 (m .r11 (-208))),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.lo .xmm9)),
   .vg (.vbroadcasti32x4 .xmm9 (m .r11 (-192))),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.lo .xmm9))]

/-- BoringSSL's `aes192`. -/
def aes192 : List Instr :=
  [.vg (.vbroadcasti32x4 .xmm9 (m .r11 (-176))),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.lo .xmm9)),
   .vg (.vbroadcasti32x4 .xmm9 (m .r11 (-160))),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.lo .xmm9))]

/-- BoringSSL's `aes128`. -/
def aes128 : List Instr :=
  [.prefetcht0 (m .rdi 512),
   .prefetcht0 (m .rdi 576),
   .prefetcht0 (m .rdi 640),
   .prefetcht0 (m .rdi 704),
   .zv (.bin .vpshufb (.lo .xmm4) (.lo .xmm4) (.lo .xmm8)),
   .zv (.bin .vpxord (.lo .xmm4) (.lo .xmm4) (.lo .xmm10)),
   .zv (.bin .vpshufb (.lo .xmm5) (.lo .xmm5) (.lo .xmm8)),
   .zv (.bin .vpshufb (.lo .xmm6) (.lo .xmm6) (.lo .xmm8)),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm15)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.lo .xmm15)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.lo .xmm15)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.lo .xmm15)),
   .zv (.bin .vpshufb (.lo .xmm7) (.lo .xmm7) (.lo .xmm8)),
   .zv (.vpclmulqdq (.lo .xmm10) (.lo .xmm4) (.hi .xmm27) 0),
   .zv (.vpclmulqdq (.hi .xmm24) (.lo .xmm5) (.hi .xmm28) 0),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm6) (.hi .xmm29) 0),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm16)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm16)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm16)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm16)),
   .zv (.bin .vpxord (.lo .xmm10) (.lo .xmm10) (.hi .xmm24)),
   .zv (.vpclmulqdq (.hi .xmm26) (.lo .xmm7) (.hi .xmm30) 0),
   .zv (.vpternlogd (.lo .xmm10) (.hi .xmm25) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.hi .xmm24) (.lo .xmm4) (.hi .xmm27) 1),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm17)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm17)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm17)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm17)),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm5) (.hi .xmm28) 1),
   .zv (.vpclmulqdq (.hi .xmm26) (.lo .xmm6) (.hi .xmm29) 1),
   .zv (.vpternlogd (.hi .xmm24) (.hi .xmm25) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm7) (.hi .xmm30) 1),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm18)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm18)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm18)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm18)),
   .zv (.vpclmulqdq (.hi .xmm26) (.lo .xmm4) (.hi .xmm27) 16),
   .zv (.vpternlogd (.hi .xmm24) (.hi .xmm25) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm5) (.hi .xmm28) 16),
   .zv (.vpclmulqdq (.hi .xmm26) (.lo .xmm6) (.hi .xmm29) 16),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm19)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm19)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm19)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm19)),
   .zv (.vpternlogd (.hi .xmm24) (.hi .xmm25) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.hi .xmm26) (.hi .xmm31) (.lo .xmm10) 1),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm7) (.hi .xmm30) 16),
   .zv (.bin .vpxord (.hi .xmm24) (.hi .xmm24) (.hi .xmm25)),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm20)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm20)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm20)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm20)),
   .zv (.vpshufd (.lo .xmm10) (.lo .xmm10) 78),
   .zv (.vpclmulqdq (.lo .xmm4) (.lo .xmm4) (.hi .xmm27) 17),
   .zv (.vpclmulqdq (.lo .xmm5) (.lo .xmm5) (.hi .xmm28) 17),
   .zv (.vpclmulqdq (.lo .xmm6) (.lo .xmm6) (.hi .xmm29) 17),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm21)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm21)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm21)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm21)),
   .zv (.vpternlogd (.hi .xmm24) (.lo .xmm10) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.lo .xmm7) (.lo .xmm7) (.hi .xmm30) 17),
   .zv (.vpternlogd (.lo .xmm4) (.lo .xmm5) (.lo .xmm6) 150),
   .zv (.vpclmulqdq (.hi .xmm25) (.hi .xmm31) (.hi .xmm24) 1),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm22)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm22)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm22)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm22)),
   .zv (.bin .vpxord (.lo .xmm10) (.lo .xmm4) (.lo .xmm7)),
   .zv (.vpshufd (.hi .xmm24) (.hi .xmm24) 78),
   .zv (.vpternlogd (.lo .xmm10) (.hi .xmm24) (.hi .xmm25) 150),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm23)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm23)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm23)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm23)),
   .vg (.zop (.vextracti32x4 .xmm4 .xmm10 1)),
   .vg (.zop (.vextracti32x4 .xmm5 .xmm10 2)),
   .vg (.zop (.vextracti32x4 .xmm6 .xmm10 3)),
   .vpxordX .xmm10 .xmm10 .xmm4,
   v (.vpternlogd .l128 .xmm10 .xmm6 .xmm5 150),
   .zbinLoad .vpxord .xmm4 .xmm14 (m .rdi 0),
   .zbinLoad .vpxord .xmm5 .xmm14 (m .rdi 64),
   .zbinLoad .vpxord .xmm6 .xmm14 (m .rdi 128),
   .zbinLoad .vpxord .xmm7 .xmm14 (m .rdi 192),
   .zv (.bin .vaesenclast (.lo .xmm4) (.lo .xmm0) (.lo .xmm4)),
   .zv (.bin .vaesenclast (.lo .xmm5) (.lo .xmm1) (.lo .xmm5)),
   .zv (.bin .vaesenclast (.lo .xmm6) (.lo .xmm2) (.lo .xmm6)),
   .zv (.bin .vaesenclast (.lo .xmm7) (.lo .xmm3) (.lo .xmm7)),
   .vmovdqu8Store (m .rsi 0) .xmm4,
   .vmovdqu8Store (m .rsi 64) .xmm5,
   .vmovdqu8Store (m .rsi 128) .xmm6,
   .vmovdqu8Store (m .rsi 192) .xmm7,
   .vg (.alu .add .rdi (.imm 256)),
   .vg (.alu .add .rsi (.imm 256)),
   .vg (.alu .sub .rdx (.imm 256)),
   .vg (.alu .cmp .rdx (.imm 256))]

/-- BoringSSL's `ghash_last_ciphertext_4x`. -/
def ghashLastCiphertext4x : List Instr :=
  [.zv (.bin .vpshufb (.lo .xmm4) (.lo .xmm4) (.lo .xmm8)),
   .zv (.bin .vpxord (.lo .xmm4) (.lo .xmm4) (.lo .xmm10)),
   .zv (.bin .vpshufb (.lo .xmm5) (.lo .xmm5) (.lo .xmm8)),
   .zv (.bin .vpshufb (.lo .xmm6) (.lo .xmm6) (.lo .xmm8)),
   .zv (.bin .vpshufb (.lo .xmm7) (.lo .xmm7) (.lo .xmm8)),
   .zv (.vpclmulqdq (.lo .xmm10) (.lo .xmm4) (.hi .xmm27) 0),
   .zv (.vpclmulqdq (.hi .xmm24) (.lo .xmm5) (.hi .xmm28) 0),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm6) (.hi .xmm29) 0),
   .zv (.bin .vpxord (.lo .xmm10) (.lo .xmm10) (.hi .xmm24)),
   .zv (.vpclmulqdq (.hi .xmm26) (.lo .xmm7) (.hi .xmm30) 0),
   .zv (.vpternlogd (.lo .xmm10) (.hi .xmm25) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.hi .xmm24) (.lo .xmm4) (.hi .xmm27) 1),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm5) (.hi .xmm28) 1),
   .zv (.vpclmulqdq (.hi .xmm26) (.lo .xmm6) (.hi .xmm29) 1),
   .zv (.vpternlogd (.hi .xmm24) (.hi .xmm25) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm7) (.hi .xmm30) 1),
   .zv (.vpclmulqdq (.hi .xmm26) (.lo .xmm4) (.hi .xmm27) 16),
   .zv (.vpternlogd (.hi .xmm24) (.hi .xmm25) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm5) (.hi .xmm28) 16),
   .zv (.vpclmulqdq (.hi .xmm26) (.lo .xmm6) (.hi .xmm29) 16),
   .zv (.vpternlogd (.hi .xmm24) (.hi .xmm25) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.hi .xmm26) (.hi .xmm31) (.lo .xmm10) 1),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm7) (.hi .xmm30) 16),
   .zv (.bin .vpxord (.hi .xmm24) (.hi .xmm24) (.hi .xmm25)),
   .zv (.vpshufd (.lo .xmm10) (.lo .xmm10) 78),
   .zv (.vpclmulqdq (.lo .xmm4) (.lo .xmm4) (.hi .xmm27) 17),
   .zv (.vpclmulqdq (.lo .xmm5) (.lo .xmm5) (.hi .xmm28) 17),
   .zv (.vpclmulqdq (.lo .xmm6) (.lo .xmm6) (.hi .xmm29) 17),
   .zv (.vpternlogd (.hi .xmm24) (.lo .xmm10) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.lo .xmm7) (.lo .xmm7) (.hi .xmm30) 17),
   .zv (.vpternlogd (.lo .xmm4) (.lo .xmm5) (.lo .xmm6) 150),
   .zv (.vpclmulqdq (.hi .xmm25) (.hi .xmm31) (.hi .xmm24) 1),
   .zv (.bin .vpxord (.lo .xmm10) (.lo .xmm4) (.lo .xmm7)),
   .zv (.vpshufd (.hi .xmm24) (.hi .xmm24) 78),
   .zv (.vpternlogd (.lo .xmm10) (.hi .xmm24) (.hi .xmm25) 150),
   .vg (.zop (.vextracti32x4 .xmm4 .xmm10 1)),
   .vg (.zop (.vextracti32x4 .xmm5 .xmm10 2)),
   .vg (.zop (.vextracti32x4 .xmm6 .xmm10 3)),
   .vpxordX .xmm10 .xmm10 .xmm4,
   v (.vpternlogd .l128 .xmm10 .xmm6 .xmm5 150)]

/-- BoringSSL's `crypt_loop_4x_done`. -/
def cryptLoop4xDone : List Instr :=
  [.vg (.alu .test .rdx (.reg .rdx))]

/-- BoringSSL's `crypt_loop_4x_done+1`. -/
def cryptLoop4xDone_1 : List Instr :=
  [.vg (.mov .rax (.reg .rdx)),
   .neg .rax,
   .vg (.alu .and .rax (.imm (-16))),
   .lea .r8 (mi .r9 .rax 256),
   v (.vbin .vpxor .l128 .xmm4 .xmm4 .xmm4),
   v (.vbin .vpxor .l128 .xmm5 .xmm5 .xmm5),
   v (.vbin .vpxor .l128 .xmm6 .xmm6 .xmm6),
   .vg (.alu .cmp .rdx (.imm 64))]

/-- BoringSSL's `crypt_loop_1x`. -/
def cryptLoop1x : List Instr :=
  [.zv (.bin .vpshufb (.lo .xmm0) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm13)),
   .lea .rax (m .rcx 16)]

/-- BoringSSL's `vaesenc_loop_tail_full_vec`. -/
def vaesencLoopTailFullVec : List Instr :=
  [.vg (.vbroadcasti32x4 .xmm9 (m .rax 0)),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .vg (.alu .add .rax (.imm 16)),
   .vg (.alu .cmp .r11 (.reg .rax))]

/-- BoringSSL's `vaesenc_loop_tail_full_vec+1`. -/
def vaesencLoopTailFullVec_1 : List Instr :=
  [.zv (.bin .vaesenclast (.lo .xmm0) (.lo .xmm0) (.lo .xmm14)),
   .vmovdqu8Load (.lo .xmm1) (m .rdi 0),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm1)),
   .vmovdqu8Store (m .rsi 0) .xmm0,
   .vmovdqu8Load (.hi .xmm30) (m .r8 0),
   .zv (.bin .vpshufb (.lo .xmm0) (.lo .xmm0) (.lo .xmm8)),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm10)),
   .zv (.vpclmulqdq (.lo .xmm7) (.lo .xmm0) (.hi .xmm30) 0),
   .zv (.vpclmulqdq (.lo .xmm1) (.lo .xmm0) (.hi .xmm30) 1),
   .zv (.vpclmulqdq (.lo .xmm2) (.lo .xmm0) (.hi .xmm30) 16),
   .zv (.vpclmulqdq (.lo .xmm3) (.lo .xmm0) (.hi .xmm30) 17),
   .zv (.bin .vpxord (.lo .xmm4) (.lo .xmm4) (.lo .xmm7)),
   .zv (.vpternlogd (.lo .xmm5) (.lo .xmm1) (.lo .xmm2) 150),
   .zv (.bin .vpxord (.lo .xmm6) (.lo .xmm6) (.lo .xmm3)),
   v (.vbin .vpxor .l128 .xmm10 .xmm10 .xmm10),
   .vg (.alu .add .r8 (.imm 64)),
   .vg (.alu .add .rdi (.imm 64)),
   .vg (.alu .add .rsi (.imm 64)),
   .vg (.alu .sub .rdx (.imm 64)),
   .vg (.alu .cmp .rdx (.imm 64))]

/-- BoringSSL's `vaesenc_loop_tail_full_vec+2`. -/
def vaesencLoopTailFullVec_2 : List Instr :=
  [.vg (.alu .test .rdx (.reg .rdx))]

/-- BoringSSL's `partial_vec`. -/
def partialVec : List Instr :=
  [.vg (.mov .rax (.imm (-1))),
   .bzhi .rax .rax .rdx,
   .kmovq .k1 .rax,
   .vg (.alu .add .rdx (.imm 15)),
   .vg (.alu .and .rdx (.imm (-16))),
   .vg (.mov .rax (.imm (-1))),
   .bzhi .rax .rax .rdx,
   .kmovq .k2 .rax,
   .zv (.bin .vpshufb (.lo .xmm0) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm13)),
   .lea .rax (m .rcx 16)]

/-- BoringSSL's `vaesenc_loop_tail_partialvec`. -/
def vaesencLoopTailPartialvec : List Instr :=
  [.vg (.vbroadcasti32x4 .xmm9 (m .rax 0)),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .vg (.alu .add .rax (.imm 16)),
   .vg (.alu .cmp .r11 (.reg .rax))]

/-- BoringSSL's `vaesenc_loop_tail_partialvec+1`. -/
def vaesencLoopTailPartialvec_1 : List Instr :=
  [.zv (.bin .vaesenclast (.lo .xmm0) (.lo .xmm0) (.lo .xmm14)),
   .vmovdqu8LoadZ (.lo .xmm1) .k1 (m .rdi 0),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm1)),
   .vmovdqu8StoreK (m .rsi 0) .k1 (.lo .xmm0),
   .vmovdqu8LoadZ (.hi .xmm30) .k2 (m .r8 0),
   .vmovdqu8MovZ (.lo .xmm1) (.lo .xmm0) .k1,
   .zv (.bin .vpshufb (.lo .xmm0) (.lo .xmm1) (.lo .xmm8)),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm10)),
   .zv (.vpclmulqdq (.lo .xmm7) (.lo .xmm0) (.hi .xmm30) 0),
   .zv (.vpclmulqdq (.lo .xmm1) (.lo .xmm0) (.hi .xmm30) 1),
   .zv (.vpclmulqdq (.lo .xmm2) (.lo .xmm0) (.hi .xmm30) 16),
   .zv (.vpclmulqdq (.lo .xmm3) (.lo .xmm0) (.hi .xmm30) 17),
   .zv (.bin .vpxord (.lo .xmm4) (.lo .xmm4) (.lo .xmm7)),
   .zv (.vpternlogd (.lo .xmm5) (.lo .xmm1) (.lo .xmm2) 150),
   .zv (.bin .vpxord (.lo .xmm6) (.lo .xmm6) (.lo .xmm3))]

/-- BoringSSL's `reduce`. -/
def reduction : List Instr :=
  [.zv (.vpclmulqdq (.lo .xmm0) (.hi .xmm31) (.lo .xmm4) 1),
   .zv (.vpshufd (.lo .xmm4) (.lo .xmm4) 78),
   .zv (.vpternlogd (.lo .xmm5) (.lo .xmm4) (.lo .xmm0) 150),
   .zv (.vpclmulqdq (.lo .xmm0) (.hi .xmm31) (.lo .xmm5) 1),
   .zv (.vpshufd (.lo .xmm5) (.lo .xmm5) 78),
   .zv (.vpternlogd (.lo .xmm6) (.lo .xmm5) (.lo .xmm0) 150),
   .vg (.zop (.vextracti32x4 .xmm0 .xmm6 1)),
   .vg (.zop (.vextracti32x4 .xmm1 .xmm6 2)),
   .vg (.zop (.vextracti32x4 .xmm2 .xmm6 3)),
   .vpxordX .xmm10 .xmm6 .xmm0,
   v (.vpternlogd .l128 .xmm10 .xmm2 .xmm1 150)]

/-- BoringSSL's `done`. -/
def store : List Instr :=
  [v (.vbin .vpshufb .l128 .xmm10 .xmm10 .xmm8),
   .vg (.vmovdquStore .l128 (m .r12 0) .xmm10),
   v .vzeroupper,
   .pop .r12]

end EncUpdate

/-- rind's copy of BoringSSL's `aes_gcm_enc_update_vaes_avx512`, but for its `ret`. -/
def encUpdate : Prog isa :=
  open EncUpdate in
  seqs
    [.block begin,
    .ite (.vg .b)
      (.block [])
      (seqs
         [.block begin_1,
         .loop
           (.block vaesencLoopFirst4Vecs)
           (.vg .ne),
         .block vaesencLoopFirst4Vecs_1,
         .ite (.vg .b)
           (.block [])
           (seqs
              [.block vaesencLoopFirst4Vecs_2,
              .loop
                (seqs
                   [.block cryptLoop4x,
                   .ite (.l)
                     (.block [])
                     (seqs
                        [.ite (.vg .e)
                          (.block [])
                          (.block cryptLoop4x_2),
                        .block aes192]),
                   .block aes128])
                (.vg .ae)]),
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
                [.loop
                  (seqs
                     [.block cryptLoop1x,
                     .loop
                       (.block vaesencLoopTailFullVec)
                       (.vg .ne),
                     .block vaesencLoopTailFullVec_1])
                  (.vg .ae),
                .block vaesencLoopTailFullVec_2]),
           .ite (.vg .e)
             (.block [])
             (seqs
                [.block partialVec,
                .loop
                  (.block vaesencLoopTailPartialvec)
                  (.vg .ne),
                .block vaesencLoopTailPartialvec_1]),
           .block reduction]),
      .block store]]

namespace DecUpdate

/-- rind's entry: BoringSSL's, but taking `xi` after the counter block at `r8`, the key's length in bytes in `rsi`, and the output at the input. -/
def begin : List Instr :=
  [.push .r12,
   .lea .r12 (m .r8 16),
   .rip (.vbroadcasti32x4 .xmm8) bswapMaskName bswapMask,
   .rip (.vbroadcasti32x4H .xmm31) gfpolyName gfpoly,
   .vg (.vmovdquLoad .l128 .xmm10 (m .r12 0)),
   v (.vbin .vpshufb .l128 .xmm10 .xmm10 .xmm8),
   .vg (.vbroadcasti32x4 .xmm12 (m .r8 0)),
   .zv (.bin .vpshufb (.lo .xmm12) (.lo .xmm12) (.lo .xmm8)),
   .vg (.mov .r10 (.reg .rsi)),
   .vg (.mov .rsi (.reg .rdi)),
   .lea .r11 (ms .rcx .r10 4 96),
   .vg (.vbroadcasti32x4 .xmm13 (m .rcx 0)),
   .vg (.vbroadcasti32x4 .xmm14 (m .r11 0)),
   .rip (.zbin .vpaddd .xmm12 .xmm12) ctrPatternName ctrPattern,
   .rip (.vbroadcasti32x4 .xmm11) inc4blocksName inc4blocks,
   .vg (.alu .cmp .rdx (.imm 256))]

/-- BoringSSL's `aes_gcm_dec_update_vaes_avx512+1`. -/
def begin_1 : List Instr :=
  [.vmovdqu8Load (.hi .xmm27) (m .r9 0),
   .vmovdqu8Load (.hi .xmm28) (m .r9 64),
   .vmovdqu8Load (.hi .xmm29) (m .r9 128),
   .vmovdqu8Load (.hi .xmm30) (m .r9 192),
   .vg (.vbroadcasti32x4 .xmm15 (m .r11 (-144))),
   .vg (.vbroadcasti32x4H .xmm16 (m .r11 (-128))),
   .vg (.vbroadcasti32x4H .xmm17 (m .r11 (-112))),
   .vg (.vbroadcasti32x4H .xmm18 (m .r11 (-96))),
   .vg (.vbroadcasti32x4H .xmm19 (m .r11 (-80))),
   .vg (.vbroadcasti32x4H .xmm20 (m .r11 (-64))),
   .vg (.vbroadcasti32x4H .xmm21 (m .r11 (-48))),
   .vg (.vbroadcasti32x4H .xmm22 (m .r11 (-32))),
   .vg (.vbroadcasti32x4H .xmm23 (m .r11 (-16)))]

/-- BoringSSL's `crypt_loop_4x`. -/
def cryptLoop4x : List Instr :=
  [.vmovdqu8Load (.lo .xmm4) (m .rdi 0),
   .vmovdqu8Load (.lo .xmm5) (m .rdi 64),
   .vmovdqu8Load (.lo .xmm6) (m .rdi 128),
   .vmovdqu8Load (.lo .xmm7) (m .rdi 192),
   .zv (.bin .vpshufb (.lo .xmm0) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpshufb (.lo .xmm1) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpshufb (.lo .xmm2) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpshufb (.lo .xmm3) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm13)),
   .zv (.bin .vpxord (.lo .xmm1) (.lo .xmm1) (.lo .xmm13)),
   .zv (.bin .vpxord (.lo .xmm2) (.lo .xmm2) (.lo .xmm13)),
   .zv (.bin .vpxord (.lo .xmm3) (.lo .xmm3) (.lo .xmm13)),
   .vg (.alu32 .cmp .r10 (.imm 24))]

/-- BoringSSL's `crypt_loop_4x+2`. -/
def cryptLoop4x_2 : List Instr :=
  [.vg (.vbroadcasti32x4 .xmm9 (m .r11 (-208))),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.lo .xmm9)),
   .vg (.vbroadcasti32x4 .xmm9 (m .r11 (-192))),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.lo .xmm9))]

/-- BoringSSL's `aes192`. -/
def aes192 : List Instr :=
  [.vg (.vbroadcasti32x4 .xmm9 (m .r11 (-176))),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.lo .xmm9)),
   .vg (.vbroadcasti32x4 .xmm9 (m .r11 (-160))),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.lo .xmm9)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.lo .xmm9))]

/-- BoringSSL's `aes128`. -/
def aes128 : List Instr :=
  [.prefetcht0 (m .rdi 512),
   .prefetcht0 (m .rdi 576),
   .prefetcht0 (m .rdi 640),
   .prefetcht0 (m .rdi 704),
   .zv (.bin .vpshufb (.lo .xmm4) (.lo .xmm4) (.lo .xmm8)),
   .zv (.bin .vpxord (.lo .xmm4) (.lo .xmm4) (.lo .xmm10)),
   .zv (.bin .vpshufb (.lo .xmm5) (.lo .xmm5) (.lo .xmm8)),
   .zv (.bin .vpshufb (.lo .xmm6) (.lo .xmm6) (.lo .xmm8)),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm15)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.lo .xmm15)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.lo .xmm15)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.lo .xmm15)),
   .zv (.bin .vpshufb (.lo .xmm7) (.lo .xmm7) (.lo .xmm8)),
   .zv (.vpclmulqdq (.lo .xmm10) (.lo .xmm4) (.hi .xmm27) 0),
   .zv (.vpclmulqdq (.hi .xmm24) (.lo .xmm5) (.hi .xmm28) 0),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm6) (.hi .xmm29) 0),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm16)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm16)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm16)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm16)),
   .zv (.bin .vpxord (.lo .xmm10) (.lo .xmm10) (.hi .xmm24)),
   .zv (.vpclmulqdq (.hi .xmm26) (.lo .xmm7) (.hi .xmm30) 0),
   .zv (.vpternlogd (.lo .xmm10) (.hi .xmm25) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.hi .xmm24) (.lo .xmm4) (.hi .xmm27) 1),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm17)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm17)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm17)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm17)),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm5) (.hi .xmm28) 1),
   .zv (.vpclmulqdq (.hi .xmm26) (.lo .xmm6) (.hi .xmm29) 1),
   .zv (.vpternlogd (.hi .xmm24) (.hi .xmm25) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm7) (.hi .xmm30) 1),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm18)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm18)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm18)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm18)),
   .zv (.vpclmulqdq (.hi .xmm26) (.lo .xmm4) (.hi .xmm27) 16),
   .zv (.vpternlogd (.hi .xmm24) (.hi .xmm25) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm5) (.hi .xmm28) 16),
   .zv (.vpclmulqdq (.hi .xmm26) (.lo .xmm6) (.hi .xmm29) 16),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm19)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm19)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm19)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm19)),
   .zv (.vpternlogd (.hi .xmm24) (.hi .xmm25) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.hi .xmm26) (.hi .xmm31) (.lo .xmm10) 1),
   .zv (.vpclmulqdq (.hi .xmm25) (.lo .xmm7) (.hi .xmm30) 16),
   .zv (.bin .vpxord (.hi .xmm24) (.hi .xmm24) (.hi .xmm25)),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm20)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm20)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm20)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm20)),
   .zv (.vpshufd (.lo .xmm10) (.lo .xmm10) 78),
   .zv (.vpclmulqdq (.lo .xmm4) (.lo .xmm4) (.hi .xmm27) 17),
   .zv (.vpclmulqdq (.lo .xmm5) (.lo .xmm5) (.hi .xmm28) 17),
   .zv (.vpclmulqdq (.lo .xmm6) (.lo .xmm6) (.hi .xmm29) 17),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm21)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm21)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm21)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm21)),
   .zv (.vpternlogd (.hi .xmm24) (.lo .xmm10) (.hi .xmm26) 150),
   .zv (.vpclmulqdq (.lo .xmm7) (.lo .xmm7) (.hi .xmm30) 17),
   .zv (.vpternlogd (.lo .xmm4) (.lo .xmm5) (.lo .xmm6) 150),
   .zv (.vpclmulqdq (.hi .xmm25) (.hi .xmm31) (.hi .xmm24) 1),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm22)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm22)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm22)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm22)),
   .zv (.bin .vpxord (.lo .xmm10) (.lo .xmm4) (.lo .xmm7)),
   .zv (.vpshufd (.hi .xmm24) (.hi .xmm24) 78),
   .zv (.vpternlogd (.lo .xmm10) (.hi .xmm24) (.hi .xmm25) 150),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.hi .xmm23)),
   .zv (.bin .vaesenc (.lo .xmm1) (.lo .xmm1) (.hi .xmm23)),
   .zv (.bin .vaesenc (.lo .xmm2) (.lo .xmm2) (.hi .xmm23)),
   .zv (.bin .vaesenc (.lo .xmm3) (.lo .xmm3) (.hi .xmm23)),
   .vg (.zop (.vextracti32x4 .xmm4 .xmm10 1)),
   .vg (.zop (.vextracti32x4 .xmm5 .xmm10 2)),
   .vg (.zop (.vextracti32x4 .xmm6 .xmm10 3)),
   .vpxordX .xmm10 .xmm10 .xmm4,
   v (.vpternlogd .l128 .xmm10 .xmm6 .xmm5 150),
   .zbinLoad .vpxord .xmm4 .xmm14 (m .rdi 0),
   .zbinLoad .vpxord .xmm5 .xmm14 (m .rdi 64),
   .zbinLoad .vpxord .xmm6 .xmm14 (m .rdi 128),
   .zbinLoad .vpxord .xmm7 .xmm14 (m .rdi 192),
   .zv (.bin .vaesenclast (.lo .xmm4) (.lo .xmm0) (.lo .xmm4)),
   .zv (.bin .vaesenclast (.lo .xmm5) (.lo .xmm1) (.lo .xmm5)),
   .zv (.bin .vaesenclast (.lo .xmm6) (.lo .xmm2) (.lo .xmm6)),
   .zv (.bin .vaesenclast (.lo .xmm7) (.lo .xmm3) (.lo .xmm7)),
   .vmovdqu8Store (m .rsi 0) .xmm4,
   .vmovdqu8Store (m .rsi 64) .xmm5,
   .vmovdqu8Store (m .rsi 128) .xmm6,
   .vmovdqu8Store (m .rsi 192) .xmm7,
   .vg (.alu .add .rdi (.imm 256)),
   .vg (.alu .add .rsi (.imm 256)),
   .vg (.alu .sub .rdx (.imm 256)),
   .vg (.alu .cmp .rdx (.imm 256))]

/-- BoringSSL's `crypt_loop_4x_done`. -/
def cryptLoop4xDone : List Instr :=
  [.vg (.alu .test .rdx (.reg .rdx))]

/-- BoringSSL's `crypt_loop_4x_done+1`. -/
def cryptLoop4xDone_1 : List Instr :=
  [.vg (.mov .rax (.reg .rdx)),
   .neg .rax,
   .vg (.alu .and .rax (.imm (-16))),
   .lea .r8 (mi .r9 .rax 256),
   v (.vbin .vpxor .l128 .xmm4 .xmm4 .xmm4),
   v (.vbin .vpxor .l128 .xmm5 .xmm5 .xmm5),
   v (.vbin .vpxor .l128 .xmm6 .xmm6 .xmm6),
   .vg (.alu .cmp .rdx (.imm 64))]

/-- BoringSSL's `crypt_loop_1x`. -/
def cryptLoop1x : List Instr :=
  [.zv (.bin .vpshufb (.lo .xmm0) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpaddd (.lo .xmm12) (.lo .xmm12) (.lo .xmm11)),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm13)),
   .lea .rax (m .rcx 16)]

/-- BoringSSL's `vaesenc_loop_tail_full_vec`. -/
def vaesencLoopTailFullVec : List Instr :=
  [.vg (.vbroadcasti32x4 .xmm9 (m .rax 0)),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .vg (.alu .add .rax (.imm 16)),
   .vg (.alu .cmp .r11 (.reg .rax))]

/-- BoringSSL's `vaesenc_loop_tail_full_vec+1`. -/
def vaesencLoopTailFullVec_1 : List Instr :=
  [.zv (.bin .vaesenclast (.lo .xmm0) (.lo .xmm0) (.lo .xmm14)),
   .vmovdqu8Load (.lo .xmm1) (m .rdi 0),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm1)),
   .vmovdqu8Store (m .rsi 0) .xmm0,
   .vmovdqu8Load (.hi .xmm30) (m .r8 0),
   .zv (.bin .vpshufb (.lo .xmm0) (.lo .xmm1) (.lo .xmm8)),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm10)),
   .zv (.vpclmulqdq (.lo .xmm7) (.lo .xmm0) (.hi .xmm30) 0),
   .zv (.vpclmulqdq (.lo .xmm1) (.lo .xmm0) (.hi .xmm30) 1),
   .zv (.vpclmulqdq (.lo .xmm2) (.lo .xmm0) (.hi .xmm30) 16),
   .zv (.vpclmulqdq (.lo .xmm3) (.lo .xmm0) (.hi .xmm30) 17),
   .zv (.bin .vpxord (.lo .xmm4) (.lo .xmm4) (.lo .xmm7)),
   .zv (.vpternlogd (.lo .xmm5) (.lo .xmm1) (.lo .xmm2) 150),
   .zv (.bin .vpxord (.lo .xmm6) (.lo .xmm6) (.lo .xmm3)),
   v (.vbin .vpxor .l128 .xmm10 .xmm10 .xmm10),
   .vg (.alu .add .r8 (.imm 64)),
   .vg (.alu .add .rdi (.imm 64)),
   .vg (.alu .add .rsi (.imm 64)),
   .vg (.alu .sub .rdx (.imm 64)),
   .vg (.alu .cmp .rdx (.imm 64))]

/-- BoringSSL's `vaesenc_loop_tail_full_vec+2`. -/
def vaesencLoopTailFullVec_2 : List Instr :=
  [.vg (.alu .test .rdx (.reg .rdx))]

/-- BoringSSL's `partial_vec`. -/
def partialVec : List Instr :=
  [.vg (.mov .rax (.imm (-1))),
   .bzhi .rax .rax .rdx,
   .kmovq .k1 .rax,
   .vg (.alu .add .rdx (.imm 15)),
   .vg (.alu .and .rdx (.imm (-16))),
   .vg (.mov .rax (.imm (-1))),
   .bzhi .rax .rax .rdx,
   .kmovq .k2 .rax,
   .zv (.bin .vpshufb (.lo .xmm0) (.lo .xmm12) (.lo .xmm8)),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm13)),
   .lea .rax (m .rcx 16)]

/-- BoringSSL's `vaesenc_loop_tail_partialvec`. -/
def vaesencLoopTailPartialvec : List Instr :=
  [.vg (.vbroadcasti32x4 .xmm9 (m .rax 0)),
   .zv (.bin .vaesenc (.lo .xmm0) (.lo .xmm0) (.lo .xmm9)),
   .vg (.alu .add .rax (.imm 16)),
   .vg (.alu .cmp .r11 (.reg .rax))]

/-- BoringSSL's `vaesenc_loop_tail_partialvec+1`. -/
def vaesencLoopTailPartialvec_1 : List Instr :=
  [.zv (.bin .vaesenclast (.lo .xmm0) (.lo .xmm0) (.lo .xmm14)),
   .vmovdqu8LoadZ (.lo .xmm1) .k1 (m .rdi 0),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm1)),
   .vmovdqu8StoreK (m .rsi 0) .k1 (.lo .xmm0),
   .vmovdqu8LoadZ (.hi .xmm30) .k2 (m .r8 0),
   .zv (.bin .vpshufb (.lo .xmm0) (.lo .xmm1) (.lo .xmm8)),
   .zv (.bin .vpxord (.lo .xmm0) (.lo .xmm0) (.lo .xmm10)),
   .zv (.vpclmulqdq (.lo .xmm7) (.lo .xmm0) (.hi .xmm30) 0),
   .zv (.vpclmulqdq (.lo .xmm1) (.lo .xmm0) (.hi .xmm30) 1),
   .zv (.vpclmulqdq (.lo .xmm2) (.lo .xmm0) (.hi .xmm30) 16),
   .zv (.vpclmulqdq (.lo .xmm3) (.lo .xmm0) (.hi .xmm30) 17),
   .zv (.bin .vpxord (.lo .xmm4) (.lo .xmm4) (.lo .xmm7)),
   .zv (.vpternlogd (.lo .xmm5) (.lo .xmm1) (.lo .xmm2) 150),
   .zv (.bin .vpxord (.lo .xmm6) (.lo .xmm6) (.lo .xmm3))]

/-- BoringSSL's `reduce`. -/
def reduction : List Instr :=
  [.zv (.vpclmulqdq (.lo .xmm0) (.hi .xmm31) (.lo .xmm4) 1),
   .zv (.vpshufd (.lo .xmm4) (.lo .xmm4) 78),
   .zv (.vpternlogd (.lo .xmm5) (.lo .xmm4) (.lo .xmm0) 150),
   .zv (.vpclmulqdq (.lo .xmm0) (.hi .xmm31) (.lo .xmm5) 1),
   .zv (.vpshufd (.lo .xmm5) (.lo .xmm5) 78),
   .zv (.vpternlogd (.lo .xmm6) (.lo .xmm5) (.lo .xmm0) 150),
   .vg (.zop (.vextracti32x4 .xmm0 .xmm6 1)),
   .vg (.zop (.vextracti32x4 .xmm1 .xmm6 2)),
   .vg (.zop (.vextracti32x4 .xmm2 .xmm6 3)),
   .vpxordX .xmm10 .xmm6 .xmm0,
   v (.vpternlogd .l128 .xmm10 .xmm2 .xmm1 150)]

/-- BoringSSL's `done`. -/
def store : List Instr :=
  [v (.vbin .vpshufb .l128 .xmm10 .xmm10 .xmm8),
   .vg (.vmovdquStore .l128 (m .r12 0) .xmm10),
   v .vzeroupper,
   .pop .r12]

end DecUpdate

/-- rind's copy of BoringSSL's `aes_gcm_dec_update_vaes_avx512`, but for its `ret`. -/
def decUpdate : Prog isa :=
  open DecUpdate in
  seqs
    [.block begin,
    .ite (.vg .b)
      (.block [])
      (seqs
         [.block begin_1,
         .loop
           (seqs
              [.block cryptLoop4x,
              .ite (.l)
                (.block [])
                (seqs
                   [.ite (.vg .e)
                     (.block [])
                     (.block cryptLoop4x_2),
                   .block aes192]),
              .block aes128])
           (.vg .ae)]),
    seqs
      [.block cryptLoop4xDone,
      .ite (.vg .e)
        (.block [])
        (seqs
           [.block cryptLoop4xDone_1,
           .ite (.vg .b)
             (.block [])
             (seqs
                [.loop
                  (seqs
                     [.block cryptLoop1x,
                     .loop
                       (.block vaesencLoopTailFullVec)
                       (.vg .ne),
                     .block vaesencLoopTailFullVec_1])
                  (.vg .ae),
                .block vaesencLoopTailFullVec_2]),
           .ite (.vg .e)
             (.block [])
             (seqs
                [.block partialVec,
                .loop
                  (.block vaesencLoopTailPartialvec)
                  (.vg .ne),
                .block vaesencLoopTailPartialvec_1]),
           .block reduction]),
      .block store]]

end Rind.X86_64.AesGcmAvx512
