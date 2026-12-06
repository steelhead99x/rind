import RindIsa.X86_64.PolyHashAd

/-!
# ChaCha20-Poly1305's seal and open

rind's naked functions `low::x86_64::chacha20poly1305::seal_avx2`,
`open_avx2`, `seal_sse`, and `open_sse`, its structured copies of the AVX2
and SSE4.1 halves of aws-lc's `chacha20_poly1305_seal` and
`chacha20_poly1305_open` (`crypto/cipher_extra/asm/chacha20_poly1305_x86_64.pl`),
in rind's model of x86_64: `(out = rdi, in = rsi, len = rdx, aad = rcx,
aad_len = r8, data = r9)`, `data` the key, the counter, and the nonce. Each
interleaves ChaCha20, two blocks to a `ymm` register with AVX2 and one to an
`xmm` register with SSE4.1, with scalar Poly1305, on `mulx` with AVX2 and
`mul` with SSE4.1, whose accumulator stays in `r10`–`r12` and whose clamped
`r` stays on the stack frame at `rbp`, and returns the tag over the
ciphertext, the one it writes when sealing and reads when opening, in `rax`
(its first eight bytes) and `rdx`.

The copies keep aws-lc's instructions but lay their control flow out as
`Code`'s `ite` and `loop`, so each program is one structured term. Where
aws-lc's text jumps into the middle of a loop or shares a tail between
paths, a copy re-tests a flag (`testq`, `cmpq`) or clears a count (`xorl
%ecx,%ecx`) so that each path takes the same instructions in the same
order; each inlines `poly_hash_ad_internal` (`PolyHashAd.prog`) and names
the parts of Poly1305's block step wherever each is one run of
instructions: the add, `PolyHashAd.addAt` or `PolyHashAd.addTail`, and the
multiply, `PolyHashAd.mul` or `polyMulx`, but those spread among ChaCha20's
rounds; and each returns the tag in registers rather than through `data`, so it no longer
saves `r9`. The seals drop `extra_in`, which rind never passes, and their
last partial block copies `xmm15` with `movdqa` rather than `movdqu`, the
same move, as the SSE4.1 short paths load the ChaCha20 constant. The AVX2
open's 256-byte tail raises a count of 0 blocks to hash in its rounds to the
one block aws-lc hashes there anyway, and its 256- and 384-byte tails keep
the length left in `rsi`, which their rounds leave alone, where aws-lc keeps
it on the stack frame, so that `Rind/X86_64/Taint.lean`'s check, which
treats memory as secret, can follow it, then put `rsi` back at the input.
The SSE4.1 seal's main loop ends where aws-lc's leaves from its middle, and
the copy tells that path apart after it; its tails after the loop take the
dispatch of those after the first 192 bytes, without aws-lc's second
dispatch's test for nothing left, which cannot hold there. ALGORITHMS.md
lists these as deliberate changes.

`admin/prove lean` checks that `function p repRet`, for each of `sealAvx2`,
`openAvx2`, `sealSse`, and `openSse`, is its function's bytes and
relocations as rind's build emits them, and that the static `CONSTS` begins
with `consts`' words.
-/

namespace Rind.X86_64.ChaCha20Poly1305

open VG VG.X86_64

/-- The name of the static of constants. -/
def constsName : String := "chacha20_consts"

/-- The static's words, little-endian: aws-lc's `chacha20_consts` (RFC
8439's ChaCha20 constant twice, the `pshufb` masks rotating each 32-bit lane
left by 8 and 16, the counter increments, and RFC 8439's Poly1305 clamp of
`r`), then its `and_masks`, which keep the first 1 to 16 bytes of a block. -/
def consts : List (BitVec 64) :=
  [0x3320646e61707865, 0x6b20657479622d32, 0x3320646e61707865, 0x6b20657479622d32,
   0x0605040702010003, 0x0e0d0c0f0a09080b, 0x0605040702010003, 0x0e0d0c0f0a09080b,
   0x0504070601000302, 0x0d0c0f0e09080b0a, 0x0504070601000302, 0x0d0c0f0e09080b0a,
   0x0000000000000000, 0x0000000000000000, 0x0000000000000001, 0x0000000000000000,
   0x0000000000000002, 0x0000000000000000, 0x0000000000000002, 0x0000000000000000,
   0x0ffffffc0fffffff, 0x0ffffffc0ffffffc, 0xffffffffffffffff, 0xffffffffffffffff,
   0x00000000000000ff, 0x0000000000000000, 0x000000000000ffff, 0x0000000000000000,
   0x0000000000ffffff, 0x0000000000000000, 0x00000000ffffffff, 0x0000000000000000,
   0x000000ffffffffff, 0x0000000000000000, 0x0000ffffffffffff, 0x0000000000000000,
   0x00ffffffffffffff, 0x0000000000000000, 0xffffffffffffffff, 0x0000000000000000,
   0xffffffffffffffff, 0x00000000000000ff, 0xffffffffffffffff, 0x000000000000ffff,
   0xffffffffffffffff, 0x0000000000ffffff, 0xffffffffffffffff, 0x00000000ffffffff,
   0xffffffffffffffff, 0x000000ffffffffff, 0xffffffffffffffff, 0x0000ffffffffffff,
   0xffffffffffffffff, 0x00ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]

/-- `[b + d]` -/
def m (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

/-- `[b + i + d]` -/
def mi (b i : Reg) (d : Int) : MemOp := { base := b, index := some i, disp := d }

/-- `d` bytes past the static of constants, RIP-relative. -/
def k (d : Int) : SymOp := { name := constsName, disp := d }

/-- An SSE instruction. -/
def x (o : XOp) : Instr := .vg (.xop o)

/-- An AVX instruction. -/
def v (o : VOp) : Instr := .vg (.vop o)

/-- The programs in order. -/
def seqs : List (Prog isa) → Prog isa
  | [] => .block []
  | [a] => a
  | a :: r => .seq a (seqs r)

/-- Multiply the accumulator by `r`, the words at `rbp`, with `mulx`, into
`(r13, r14, r15, r9)`, then add five times all of it above bit 130 to the
rest: aws-lc's `poly_mul_mulx`, as `PolyHashAd.mul` is its `poly_mul`. -/
def polyMulx : List Instr :=
  [.vg (.mov .rdx (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rdx)),
   .vg (.mulx .r14 .r13 (.reg .r10)),
   .vg (.mulx .rdx .rax (.reg .r11)),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   .vg (.mov .rdx (.mem (m .rbp 8))),
   .vg (.mulx .rax .r10 (.reg .r10)),
   .vg (.alu .add .r14 (.reg .r10)),
   .vg (.mulx .r9 .r11 (.reg .r11)),
   .vg (.alu .adc .r15 (.reg .r11)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.imul .rdx .r12),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0))]

namespace SealAvx2

/-- rind's prologue: aws-lc's entry, but for saving `r9`, adding `extra_in`'s length, and testing `ia32cap`. -/
def prologue : List Instr :=
  [.push .rbp,
   .push .rbx,
   .push .r12,
   .push .r13,
   .push .r14,
   .push .r15,
   .aluRsp .sub 320,
   .lea .rbp (m .rsp 32),
   .vg (.alu .and .rbp (.imm (-32))),
   .vg (.mov .rbx (.reg .rdx)),
   .vg (.store (m .rbp 32) .r8),
   .vg (.store (m .rbp 40) .rbx)]

/-- aws-lc's `chacha20_poly1305_seal_avx2`. -/
def begin : List Instr :=
  [v .vzeroupper,
   .vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vg (.vbroadcasti128 .xmm4 (m .r9 0)),
   .vg (.vbroadcasti128 .xmm8 (m .r9 16)),
   .vg (.vbroadcasti128 .xmm12 (m .r9 32)),
   .vbinSym .vpaddd .l256 .xmm12 .xmm12 (k 96)]


def cmpq320Rbx : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 320))]


def cmpq192Rbx : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 192))]

/-- aws-lc's `seal_avx2_192`. -/
def upTo192 : List Instr :=
  [v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm2 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm6 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   v (.vmovdqa .l256 .xmm10 .xmm8),
   .vbinSym .vpaddd .l256 .xmm13 .xmm12 (k 128),
   v (.vmovdqa .l256 .xmm11 .xmm12),
   v (.vmovdqa .l256 .xmm15 .xmm13),
   .vg (.mov .r10 (.imm 10))]

/-- aws-lc's `seal_avx2_192_rounds`. -/
def upTo192Rounds : List Instr :=
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   .dec .r10]

/-- aws-lc's `seal_avx2_192_rounds+1`. -/
def upTo192Rounds_1 : List Instr :=
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm2),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm2),
   v (.vbin .vpaddd .l256 .xmm4 .xmm4 .xmm6),
   v (.vbin .vpaddd .l256 .xmm5 .xmm5 .xmm6),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm10),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm10),
   v (.vbin .vpaddd .l256 .xmm12 .xmm12 .xmm11),
   v (.vbin .vpaddd .l256 .xmm13 .xmm13 .xmm15),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 2),
   .vbinSym .vpand .l256 .xmm3 .xmm3 (k 160),
   .vmovdqaStore .l256 (m .rbp 0) .xmm3,
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 19),
   v (.vperm2i128 .xmm8 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm12 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm1 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm5 .xmm13 .xmm9 19)]

/-- aws-lc's `seal_avx2_320`. -/
def upTo320 : List Instr :=
  [v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm2 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm6 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   v (.vmovdqa .l256 .xmm10 .xmm8),
   .vbinSym .vpaddd .l256 .xmm13 .xmm12 (k 128),
   .vbinSym .vpaddd .l256 .xmm14 .xmm13 (k 128),
   v (.vmovdqa .l256 .xmm7 .xmm4),
   v (.vmovdqa .l256 .xmm11 .xmm8),
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vmovdqaStore .l256 (m .rbp 192) .xmm13,
   .vmovdqaStore .l256 (m .rbp 224) .xmm14,
   .vg (.mov .r10 (.imm 10))]

/-- aws-lc's `seal_avx2_320_rounds`. -/
def upTo320Rounds : List Instr :=
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 64),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .psrld .l256 .xmm3 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 32),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .pslld .l256 .xmm3 .xmm6 7),
   v (.vshift .psrld .l256 .xmm6 .xmm6 25),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 12),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 4),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 64),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .psrld .l256 .xmm3 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 32),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .pslld .l256 .xmm3 .xmm6 7),
   v (.vshift .psrld .l256 .xmm6 .xmm6 25),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 4),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 12),
   .dec .r10]

/-- aws-lc's `seal_avx2_320_rounds+1`. -/
def upTo320Rounds_1 : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vbinSym .vpaddd .l256 .xmm1 .xmm1 (k 0),
   .vbinSym .vpaddd .l256 .xmm2 .xmm2 (k 0),
   v (.vbin .vpaddd .l256 .xmm4 .xmm4 .xmm7),
   v (.vbin .vpaddd .l256 .xmm5 .xmm5 .xmm7),
   v (.vbin .vpaddd .l256 .xmm6 .xmm6 .xmm7),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm11),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm11),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm11),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm13 (m .rbp 192)),
   .vg (.vbinLoad .vpaddd .l256 .xmm14 .xmm14 (m .rbp 224)),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 2),
   .vbinSym .vpand .l256 .xmm3 .xmm3 (k 160),
   .vmovdqaStore .l256 (m .rbp 0) .xmm3,
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 19),
   v (.vperm2i128 .xmm8 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm12 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm1 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm5 .xmm13 .xmm9 19),
   v (.vperm2i128 .xmm9 .xmm6 .xmm2 2),
   v (.vperm2i128 .xmm13 .xmm14 .xmm10 2),
   v (.vperm2i128 .xmm2 .xmm6 .xmm2 19),
   v (.vperm2i128 .xmm6 .xmm14 .xmm10 19)]

/-- aws-lc's `seal_avx2_short`. -/
def short : List Instr :=
  [.vg (.mov .r8 (.reg .r8))]

/-- aws-lc's `seal_avx2_short, after the call`. -/
def shortAfterAd : List Instr :=
  [.vg (.alu .xor .rcx (.reg .rcx))]

/-- aws-lc's `chacha20_poly1305_seal_avx2+2`. -/
def begin_2 : List Instr :=
  [v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm2 .xmm0),
   v (.vmovdqa .l256 .xmm3 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm6 .xmm4),
   v (.vmovdqa .l256 .xmm7 .xmm4),
   .vmovdqaStore .l256 (m .rbp 64) .xmm4,
   v (.vmovdqa .l256 .xmm9 .xmm8),
   v (.vmovdqa .l256 .xmm10 .xmm8),
   v (.vmovdqa .l256 .xmm11 .xmm8),
   .vmovdqaStore .l256 (m .rbp 96) .xmm8,
   v (.vmovdqa .l256 .xmm15 .xmm12),
   .vbinSym .vpaddd .l256 .xmm14 .xmm15 (k 128),
   .vbinSym .vpaddd .l256 .xmm13 .xmm14 (k 128),
   .vbinSym .vpaddd .l256 .xmm12 .xmm13 (k 128),
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vmovdqaStore .l256 (m .rbp 192) .xmm13,
   .vmovdqaStore .l256 (m .rbp 224) .xmm14,
   .vmovdqaStore .l256 (m .rbp 256) .xmm15,
   .vg (.mov .r10 (.imm 10))]

/-- aws-lc's `seal_avx2_init_rounds`. -/
def initRounds : List Instr :=
  [.vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 25),
   v (.vshift .pslld .l256 .xmm7 .xmm7 7),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 25),
   v (.vshift .pslld .l256 .xmm6 .xmm6 7),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 25),
   v (.vshift .pslld .l256 .xmm5 .xmm5 7),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 25),
   v (.vshift .pslld .l256 .xmm4 .xmm4 7),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 4),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 8),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 12),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 4),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 12),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 25),
   v (.vshift .pslld .l256 .xmm7 .xmm7 7),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 25),
   v (.vshift .pslld .l256 .xmm6 .xmm6 7),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 25),
   v (.vshift .pslld .l256 .xmm5 .xmm5 7),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 25),
   v (.vshift .pslld .l256 .xmm4 .xmm4 7),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 12),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 8),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 4),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 12),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 4),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   .dec .r10]

/-- aws-lc's `seal_avx2_init_rounds+1`. -/
def initRounds_1 : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm3 .xmm3 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm7 .xmm7 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm11 .xmm11 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm15 .xmm15 (m .rbp 256)),
   .vbinSym .vpaddd .l256 .xmm2 .xmm2 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm6 .xmm6 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm10 .xmm10 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm14 .xmm14 (m .rbp 224)),
   .vbinSym .vpaddd .l256 .xmm1 .xmm1 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm5 .xmm5 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm9 .xmm9 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm13 (m .rbp 192)),
   .vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm4 .xmm4 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm8 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   v (.vperm2i128 .xmm11 .xmm15 .xmm11 19),
   v (.vperm2i128 .xmm15 .xmm7 .xmm3 2),
   v (.vperm2i128 .xmm3 .xmm7 .xmm3 19),
   .vbinSym .vpand .l256 .xmm15 .xmm15 (k 160),
   .vmovdqaStore .l256 (m .rbp 0) .xmm15,
   .vg (.mov .r8 (.reg .r8))]

/-- aws-lc's `seal_avx2_init_rounds+1, after the call`. -/
def initRoundsAfterAd_1 : List Instr :=
  [.vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm11 .xmm11 (m .rsi 32)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 32) .xmm11),
   v (.vperm2i128 .xmm15 .xmm6 .xmm2 2),
   v (.vperm2i128 .xmm6 .xmm6 .xmm2 19),
   v (.vperm2i128 .xmm2 .xmm14 .xmm10 2),
   v (.vperm2i128 .xmm10 .xmm14 .xmm10 19),
   .vg (.vbinLoad .vpxor .l256 .xmm15 .xmm15 (m .rsi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm2 .xmm2 (m .rsi 96)),
   .vg (.vbinLoad .vpxor .l256 .xmm6 .xmm6 (m .rsi 128)),
   .vg (.vbinLoad .vpxor .l256 .xmm10 .xmm10 (m .rsi 160)),
   .vg (.vmovdquStore .l256 (m .rdi 64) .xmm15),
   .vg (.vmovdquStore .l256 (m .rdi 96) .xmm2),
   .vg (.vmovdquStore .l256 (m .rdi 128) .xmm6),
   .vg (.vmovdquStore .l256 (m .rdi 160) .xmm10),
   v (.vperm2i128 .xmm15 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm5 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm1 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm9 .xmm13 .xmm9 19),
   .vg (.vbinLoad .vpxor .l256 .xmm15 .xmm15 (m .rsi 192)),
   .vg (.vbinLoad .vpxor .l256 .xmm1 .xmm1 (m .rsi 224)),
   .vg (.vbinLoad .vpxor .l256 .xmm5 .xmm5 (m .rsi 256)),
   .vg (.vbinLoad .vpxor .l256 .xmm9 .xmm9 (m .rsi 288)),
   .vg (.vmovdquStore .l256 (m .rdi 192) .xmm15),
   .vg (.vmovdquStore .l256 (m .rdi 224) .xmm1),
   .vg (.vmovdquStore .l256 (m .rdi 256) .xmm5),
   .vg (.vmovdquStore .l256 (m .rdi 288) .xmm9),
   v (.vperm2i128 .xmm15 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 2),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 2),
   v (.vperm2i128 .xmm12 .xmm12 .xmm8 19),
   v (.vmovdqa .l256 .xmm8 .xmm15),
   .lea .rsi (m .rsi 320),
   .vg (.alu .sub .rbx (.imm 320)),
   .vg (.mov .rcx (.imm 320)),
   .vg (.alu .cmp .rbx (.imm 128))]

/-- aws-lc's `seal_avx2_init_rounds+2`. -/
def initRounds_2 : List Instr :=
  [.vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm4 .xmm4 (m .rsi 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm8 .xmm8 (m .rsi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm12 .xmm12 (m .rsi 96)),
   .vg (.vmovdquStore .l256 (m .rdi 320) .xmm0),
   .vg (.vmovdquStore .l256 (m .rdi 352) .xmm4),
   .vg (.vmovdquStore .l256 (m .rdi 384) .xmm8),
   .vg (.vmovdquStore .l256 (m .rdi 416) .xmm12),
   .lea .rsi (m .rsi 128),
   .vg (.alu .sub .rbx (.imm 128)),
   .vg (.mov .rcx (.imm 8)),
   .vg (.mov .r8 (.imm 2))]


def cmpq512Rbx : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 512))]

/-- aws-lc's `seal_avx2_init_rounds+6`. -/
def initRounds_6 : List Instr :=
  [.vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vmovdqaLoad .l256 .xmm4 (.op (m .rbp 64)),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 96)),
   v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   v (.vmovdqa .l256 .xmm2 .xmm0),
   v (.vmovdqa .l256 .xmm6 .xmm4),
   v (.vmovdqa .l256 .xmm10 .xmm8),
   v (.vmovdqa .l256 .xmm3 .xmm0),
   v (.vmovdqa .l256 .xmm7 .xmm4),
   v (.vmovdqa .l256 .xmm11 .xmm8),
   .vmovdqaLoad .l256 .xmm12 (.sym (k 128)),
   .vg (.vbinLoad .vpaddd .l256 .xmm15 .xmm12 (m .rbp 160)),
   v (.vbin .vpaddd .l256 .xmm14 .xmm12 .xmm15),
   v (.vbin .vpaddd .l256 .xmm13 .xmm12 .xmm14),
   v (.vbin .vpaddd .l256 .xmm12 .xmm12 .xmm13),
   .vmovdqaStore .l256 (m .rbp 256) .xmm15,
   .vmovdqaStore .l256 (m .rbp 224) .xmm14,
   .vmovdqaStore .l256 (m .rbp 192) .xmm13,
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 25),
   v (.vshift .pslld .l256 .xmm7 .xmm7 7),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 25),
   v (.vshift .pslld .l256 .xmm6 .xmm6 7),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 25),
   v (.vshift .pslld .l256 .xmm5 .xmm5 7),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 25),
   v (.vshift .pslld .l256 .xmm4 .xmm4 7),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 4),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 8),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 12),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 4),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 12),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 25),
   v (.vshift .pslld .l256 .xmm7 .xmm7 7),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 25),
   v (.vshift .pslld .l256 .xmm6 .xmm6 7),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 25),
   v (.vshift .pslld .l256 .xmm5 .xmm5 7),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 25),
   v (.vshift .pslld .l256 .xmm4 .xmm4 7),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 12),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 8),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 4),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 12),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 4),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   .vg (.alu .sub .rdi (.imm 16)),
   .vg (.mov .rcx (.imm 9))]


def align32 : List Instr :=
  [.align 32]

/-- aws-lc's `seal_avx2_main_loop_rounds_entry`. -/
def mainLoopRoundsEntry : List Instr :=
  [v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14)] ++
  PolyHashAd.addAt (m .rdi 16) ++
  [v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 25),
   .vg (.mov .rdx (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rdx)),
   .vg (.mulx .r14 .r13 (.reg .r10)),
   .vg (.mulx .rdx .rax (.reg .r11)),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   v (.vshift .pslld .l256 .xmm7 .xmm7 7),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 25),
   v (.vshift .pslld .l256 .xmm6 .xmm6 7),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 25),
   v (.vshift .pslld .l256 .xmm5 .xmm5 7),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 25),
   v (.vshift .pslld .l256 .xmm4 .xmm4 7),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 4),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 8),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 12),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 4),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 12),
   .vg (.mov .rdx (.mem (m .rbp 8))),
   .vg (.mulx .rax .r10 (.reg .r10)),
   .vg (.alu .add .r14 (.reg .r10)),
   .vg (.mulx .r9 .r11 (.reg .r11)),
   .vg (.alu .adc .r15 (.reg .r11)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.imul .rdx .r12),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0)),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8)] ++
  PolyHashAd.addAt (m .rdi 32) ++
  [.lea .rdi (m .rdi 48),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   .vg (.mov .rdx (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rdx)),
   .vg (.mulx .r14 .r13 (.reg .r10)),
   .vg (.mulx .rdx .rax (.reg .r11)),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   .vg (.mov .rdx (.mem (m .rbp 8))),
   .vg (.mulx .rax .r10 (.reg .r10)),
   .vg (.alu .add .r14 (.reg .r10)),
   .vg (.mulx .r9 .r11 (.reg .r11)),
   .vg (.alu .adc .r15 (.reg .r11)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.imul .rdx .r12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 25),
   v (.vshift .pslld .l256 .xmm7 .xmm7 7),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 25),
   v (.vshift .pslld .l256 .xmm6 .xmm6 7),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   v (.vshift .psrld .l256 .xmm8 .xmm5 25),
   v (.vshift .pslld .l256 .xmm5 .xmm5 7),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 25),
   v (.vshift .pslld .l256 .xmm4 .xmm4 7),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 12),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 8),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 4),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 12),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 4),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0)),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   .dec .rcx]

/-- aws-lc's `seal_avx2_main_loop_rounds`. -/
def mainLoopRounds : List Instr :=
  PolyHashAd.addAt (m .rdi 0) ++
  [.vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vg (.mov .rdx (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rdx)),
   .vg (.mulx .r14 .r13 (.reg .r10)),
   .vg (.mulx .rdx .rax (.reg .r11)),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   .vg (.mov .rdx (.mem (m .rbp 8))),
   .vg (.mulx .rax .r10 (.reg .r10)),
   .vg (.alu .add .r14 (.reg .r10)),
   .vg (.mulx .r9 .r11 (.reg .r11)),
   .vg (.alu .adc .r15 (.reg .r11)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.imul .rdx .r12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0))]


def testqRcxRcx : List Instr :=
  [.vg (.alu .test .rcx (.reg .rcx))]

/-- aws-lc's `seal_avx2_main_loop_rounds_entry+1`. -/
def mainLoopRoundsEntry_1 : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm3 .xmm3 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm7 .xmm7 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm11 .xmm11 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm15 .xmm15 (m .rbp 256)),
   .vbinSym .vpaddd .l256 .xmm2 .xmm2 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm6 .xmm6 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm10 .xmm10 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm14 .xmm14 (m .rbp 224)),
   .vbinSym .vpaddd .l256 .xmm1 .xmm1 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm5 .xmm5 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm9 .xmm9 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm13 (m .rbp 192)),
   .vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm4 .xmm4 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm8 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   .vmovdqaStore .l256 (m .rbp 128) .xmm0] ++
  PolyHashAd.addAt (m .rdi 0) ++
  polyMulx ++
  PolyHashAd.addAt (m .rdi 16) ++
  polyMulx ++
  [.lea .rdi (m .rdi 32),
   v (.vperm2i128 .xmm0 .xmm7 .xmm3 2),
   v (.vperm2i128 .xmm7 .xmm7 .xmm3 19),
   v (.vperm2i128 .xmm3 .xmm15 .xmm11 2),
   v (.vperm2i128 .xmm11 .xmm15 .xmm11 19),
   .vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm7 .xmm7 (m .rsi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm11 .xmm11 (m .rsi 96)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm0),
   .vg (.vmovdquStore .l256 (m .rdi 32) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 64) .xmm7),
   .vg (.vmovdquStore .l256 (m .rdi 96) .xmm11),
   .vmovdqaLoad .l256 .xmm0 (.op (m .rbp 128)),
   v (.vperm2i128 .xmm3 .xmm6 .xmm2 2),
   v (.vperm2i128 .xmm6 .xmm6 .xmm2 19),
   v (.vperm2i128 .xmm2 .xmm14 .xmm10 2),
   v (.vperm2i128 .xmm10 .xmm14 .xmm10 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 128)),
   .vg (.vbinLoad .vpxor .l256 .xmm2 .xmm2 (m .rsi 160)),
   .vg (.vbinLoad .vpxor .l256 .xmm6 .xmm6 (m .rsi 192)),
   .vg (.vbinLoad .vpxor .l256 .xmm10 .xmm10 (m .rsi 224)),
   .vg (.vmovdquStore .l256 (m .rdi 128) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 160) .xmm2),
   .vg (.vmovdquStore .l256 (m .rdi 192) .xmm6),
   .vg (.vmovdquStore .l256 (m .rdi 224) .xmm10),
   v (.vperm2i128 .xmm3 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm5 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm1 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm9 .xmm13 .xmm9 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 256)),
   .vg (.vbinLoad .vpxor .l256 .xmm1 .xmm1 (m .rsi 288)),
   .vg (.vbinLoad .vpxor .l256 .xmm5 .xmm5 (m .rsi 320)),
   .vg (.vbinLoad .vpxor .l256 .xmm9 .xmm9 (m .rsi 352)),
   .vg (.vmovdquStore .l256 (m .rdi 256) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 288) .xmm1),
   .vg (.vmovdquStore .l256 (m .rdi 320) .xmm5),
   .vg (.vmovdquStore .l256 (m .rdi 352) .xmm9),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 2),
   v (.vperm2i128 .xmm4 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm0 .xmm12 .xmm8 2),
   v (.vperm2i128 .xmm8 .xmm12 .xmm8 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 384)),
   .vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 416)),
   .vg (.vbinLoad .vpxor .l256 .xmm4 .xmm4 (m .rsi 448)),
   .vg (.vbinLoad .vpxor .l256 .xmm8 .xmm8 (m .rsi 480)),
   .vg (.vmovdquStore .l256 (m .rdi 384) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 416) .xmm0),
   .vg (.vmovdquStore .l256 (m .rdi 448) .xmm4),
   .vg (.vmovdquStore .l256 (m .rdi 480) .xmm8),
   .lea .rsi (m .rsi 512),
   .vg (.alu .sub .rbx (.imm 512)),
   .vg (.alu .cmp .rbx (.imm 512))]

/-- aws-lc's `seal_avx2_main_loop`. -/
def mainLoop : List Instr :=
  [.vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vmovdqaLoad .l256 .xmm4 (.op (m .rbp 64)),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 96)),
   v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   v (.vmovdqa .l256 .xmm2 .xmm0),
   v (.vmovdqa .l256 .xmm6 .xmm4),
   v (.vmovdqa .l256 .xmm10 .xmm8),
   v (.vmovdqa .l256 .xmm3 .xmm0),
   v (.vmovdqa .l256 .xmm7 .xmm4),
   v (.vmovdqa .l256 .xmm11 .xmm8),
   .vmovdqaLoad .l256 .xmm12 (.sym (k 128)),
   .vg (.vbinLoad .vpaddd .l256 .xmm15 .xmm12 (m .rbp 160)),
   v (.vbin .vpaddd .l256 .xmm14 .xmm12 .xmm15),
   v (.vbin .vpaddd .l256 .xmm13 .xmm12 .xmm14),
   v (.vbin .vpaddd .l256 .xmm12 .xmm12 .xmm13),
   .vmovdqaStore .l256 (m .rbp 256) .xmm15,
   .vmovdqaStore .l256 (m .rbp 224) .xmm14,
   .vmovdqaStore .l256 (m .rbp 192) .xmm13,
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vg (.mov .rcx (.imm 10))]

/-- aws-lc's `seal_avx2_main_loop_rounds_entry+2`. -/
def mainLoopRoundsEntry_2 : List Instr :=
  PolyHashAd.addAt (m .rdi 0) ++
  polyMulx ++
  PolyHashAd.addAt (m .rdi 16) ++
  polyMulx ++
  [.lea .rdi (m .rdi 32),
   .vg (.mov .rcx (.imm 10)),
   .vg (.alu .xor .r8 (.reg .r8))]


def cmpq384Rbx : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 384))]

/-- aws-lc's `seal_avx2_tail_512`. -/
def tail512 : List Instr :=
  [.vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vmovdqaLoad .l256 .xmm4 (.op (m .rbp 64)),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 96)),
   v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   v (.vmovdqa .l256 .xmm2 .xmm0),
   v (.vmovdqa .l256 .xmm6 .xmm4),
   v (.vmovdqa .l256 .xmm10 .xmm8),
   v (.vmovdqa .l256 .xmm3 .xmm0),
   v (.vmovdqa .l256 .xmm7 .xmm4),
   v (.vmovdqa .l256 .xmm11 .xmm8),
   .vmovdqaLoad .l256 .xmm12 (.sym (k 128)),
   .vg (.vbinLoad .vpaddd .l256 .xmm15 .xmm12 (m .rbp 160)),
   v (.vbin .vpaddd .l256 .xmm14 .xmm12 .xmm15),
   v (.vbin .vpaddd .l256 .xmm13 .xmm12 .xmm14),
   v (.vbin .vpaddd .l256 .xmm12 .xmm12 .xmm13),
   .vmovdqaStore .l256 (m .rbp 256) .xmm15,
   .vmovdqaStore .l256 (m .rbp 224) .xmm14,
   .vmovdqaStore .l256 (m .rbp 192) .xmm13,
   .vmovdqaStore .l256 (m .rbp 160) .xmm12]

/-- aws-lc's `seal_avx2_tail_512_rounds_and_3xhash`. -/
def tail512RoundsAnd3xhash : List Instr :=
  PolyHashAd.addAt (m .rdi 0) ++
  polyMulx ++
  [.lea .rdi (m .rdi 16)]

/-- aws-lc's `seal_avx2_tail_512_rounds_and_2xhash`. -/
def tail512RoundsAnd2xhash : List Instr :=
  [.vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10)] ++
  PolyHashAd.addAt (m .rdi 0) ++
  [v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   .vg (.mov .rdx (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rdx)),
   .vg (.mulx .r14 .r13 (.reg .r10)),
   .vg (.mulx .rdx .rax (.reg .r11)),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 25),
   v (.vshift .pslld .l256 .xmm7 .xmm7 7),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   .vg (.mov .rdx (.mem (m .rbp 8))),
   .vg (.mulx .rax .r10 (.reg .r10)),
   .vg (.alu .add .r14 (.reg .r10)),
   .vg (.mulx .r9 .r11 (.reg .r11)),
   .vg (.alu .adc .r15 (.reg .r11)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.imul .rdx .r12),
   v (.vshift .psrld .l256 .xmm8 .xmm6 25),
   v (.vshift .pslld .l256 .xmm6 .xmm6 7),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 25),
   v (.vshift .pslld .l256 .xmm5 .xmm5 7),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 25),
   v (.vshift .pslld .l256 .xmm4 .xmm4 7),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 4),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 8),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 12),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 4),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 12),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6)] ++
  PolyHashAd.addAt (m .rdi 16) ++
  [v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 25),
   .vg (.mov .rdx (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rdx)),
   .vg (.mulx .r14 .r13 (.reg .r10)),
   .vg (.mulx .rdx .rax (.reg .r11)),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   v (.vshift .pslld .l256 .xmm7 .xmm7 7),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 25),
   v (.vshift .pslld .l256 .xmm6 .xmm6 7),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 25),
   v (.vshift .pslld .l256 .xmm5 .xmm5 7),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 25),
   v (.vshift .pslld .l256 .xmm4 .xmm4 7),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 12),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 8),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 4),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 12),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 4),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   .vg (.mov .rdx (.mem (m .rbp 8))),
   .vg (.mulx .rax .r10 (.reg .r10)),
   .vg (.alu .add .r14 (.reg .r10)),
   .vg (.mulx .r9 .r11 (.reg .r11)),
   .vg (.alu .adc .r15 (.reg .r11)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.imul .rdx .r12),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0)),
   .lea .rdi (m .rdi 32),
   .dec .rcx]

/-- aws-lc's `seal_avx2_tail_512_rounds_and_2xhash+1`. -/
def tail512RoundsAnd2xhash_1 : List Instr :=
  [.dec .r8]

/-- aws-lc's `seal_avx2_tail_512_rounds_and_2xhash+2`. -/
def tail512RoundsAnd2xhash_2 : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm3 .xmm3 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm7 .xmm7 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm11 .xmm11 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm15 .xmm15 (m .rbp 256)),
   .vbinSym .vpaddd .l256 .xmm2 .xmm2 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm6 .xmm6 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm10 .xmm10 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm14 .xmm14 (m .rbp 224)),
   .vbinSym .vpaddd .l256 .xmm1 .xmm1 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm5 .xmm5 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm9 .xmm9 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm13 (m .rbp 192)),
   .vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm4 .xmm4 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm8 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   .vmovdqaStore .l256 (m .rbp 128) .xmm0,
   v (.vperm2i128 .xmm0 .xmm7 .xmm3 2),
   v (.vperm2i128 .xmm7 .xmm7 .xmm3 19),
   v (.vperm2i128 .xmm3 .xmm15 .xmm11 2),
   v (.vperm2i128 .xmm11 .xmm15 .xmm11 19),
   .vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm7 .xmm7 (m .rsi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm11 .xmm11 (m .rsi 96)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm0),
   .vg (.vmovdquStore .l256 (m .rdi 32) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 64) .xmm7),
   .vg (.vmovdquStore .l256 (m .rdi 96) .xmm11),
   .vmovdqaLoad .l256 .xmm0 (.op (m .rbp 128)),
   v (.vperm2i128 .xmm3 .xmm6 .xmm2 2),
   v (.vperm2i128 .xmm6 .xmm6 .xmm2 19),
   v (.vperm2i128 .xmm2 .xmm14 .xmm10 2),
   v (.vperm2i128 .xmm10 .xmm14 .xmm10 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 128)),
   .vg (.vbinLoad .vpxor .l256 .xmm2 .xmm2 (m .rsi 160)),
   .vg (.vbinLoad .vpxor .l256 .xmm6 .xmm6 (m .rsi 192)),
   .vg (.vbinLoad .vpxor .l256 .xmm10 .xmm10 (m .rsi 224)),
   .vg (.vmovdquStore .l256 (m .rdi 128) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 160) .xmm2),
   .vg (.vmovdquStore .l256 (m .rdi 192) .xmm6),
   .vg (.vmovdquStore .l256 (m .rdi 224) .xmm10),
   v (.vperm2i128 .xmm3 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm5 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm1 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm9 .xmm13 .xmm9 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 256)),
   .vg (.vbinLoad .vpxor .l256 .xmm1 .xmm1 (m .rsi 288)),
   .vg (.vbinLoad .vpxor .l256 .xmm5 .xmm5 (m .rsi 320)),
   .vg (.vbinLoad .vpxor .l256 .xmm9 .xmm9 (m .rsi 352)),
   .vg (.vmovdquStore .l256 (m .rdi 256) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 288) .xmm1),
   .vg (.vmovdquStore .l256 (m .rdi 320) .xmm5),
   .vg (.vmovdquStore .l256 (m .rdi 352) .xmm9),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 2),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 2),
   v (.vperm2i128 .xmm12 .xmm12 .xmm8 19),
   v (.vmovdqa .l256 .xmm8 .xmm3),
   .vg (.mov .rcx (.imm 384)),
   .lea .rsi (m .rsi 384),
   .vg (.alu .sub .rbx (.imm 384))]


def cmpq256Rbx : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 256))]

/-- aws-lc's `seal_avx2_tail_384`. -/
def tail384 : List Instr :=
  [.vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vmovdqaLoad .l256 .xmm4 (.op (m .rbp 64)),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 96)),
   v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   v (.vmovdqa .l256 .xmm2 .xmm0),
   v (.vmovdqa .l256 .xmm6 .xmm4),
   v (.vmovdqa .l256 .xmm10 .xmm8),
   .vmovdqaLoad .l256 .xmm12 (.sym (k 128)),
   .vg (.vbinLoad .vpaddd .l256 .xmm14 .xmm12 (m .rbp 160)),
   v (.vbin .vpaddd .l256 .xmm13 .xmm12 .xmm14),
   v (.vbin .vpaddd .l256 .xmm12 .xmm12 .xmm13),
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vmovdqaStore .l256 (m .rbp 192) .xmm13,
   .vmovdqaStore .l256 (m .rbp 224) .xmm14]

/-- aws-lc's `seal_avx2_tail_384_rounds_and_3xhash`. -/
def tail384RoundsAnd3xhash : List Instr :=
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [.lea .rdi (m .rdi 16)]

/-- aws-lc's `seal_avx2_tail_384_rounds_and_2xhash`. -/
def tail384RoundsAnd2xhash : List Instr :=
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4)] ++
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 64),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .psrld .l256 .xmm3 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 32),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .pslld .l256 .xmm3 .xmm6 7),
   v (.vshift .psrld .l256 .xmm6 .xmm6 25),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 12),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 4),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12)] ++
  PolyHashAd.addAt (m .rdi 16) ++
  PolyHashAd.mul ++
  [v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 64),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .psrld .l256 .xmm3 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 32),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .pslld .l256 .xmm3 .xmm6 7),
   v (.vshift .psrld .l256 .xmm6 .xmm6 25),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 4),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 12),
   .lea .rdi (m .rdi 32),
   .dec .rcx]

/-- aws-lc's `seal_avx2_tail_384_rounds_and_2xhash+1`. -/
def tail384RoundsAnd2xhash_1 : List Instr :=
  [.dec .r8]

/-- aws-lc's `seal_avx2_tail_384_rounds_and_2xhash+2`. -/
def tail384RoundsAnd2xhash_2 : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm2 .xmm2 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm6 .xmm6 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm10 .xmm10 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm14 .xmm14 (m .rbp 224)),
   .vbinSym .vpaddd .l256 .xmm1 .xmm1 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm5 .xmm5 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm9 .xmm9 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm13 (m .rbp 192)),
   .vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm4 .xmm4 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm8 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   v (.vperm2i128 .xmm3 .xmm6 .xmm2 2),
   v (.vperm2i128 .xmm6 .xmm6 .xmm2 19),
   v (.vperm2i128 .xmm2 .xmm14 .xmm10 2),
   v (.vperm2i128 .xmm10 .xmm14 .xmm10 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm2 .xmm2 (m .rsi 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm6 .xmm6 (m .rsi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm10 .xmm10 (m .rsi 96)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 32) .xmm2),
   .vg (.vmovdquStore .l256 (m .rdi 64) .xmm6),
   .vg (.vmovdquStore .l256 (m .rdi 96) .xmm10),
   v (.vperm2i128 .xmm3 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm5 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm1 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm9 .xmm13 .xmm9 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 128)),
   .vg (.vbinLoad .vpxor .l256 .xmm1 .xmm1 (m .rsi 160)),
   .vg (.vbinLoad .vpxor .l256 .xmm5 .xmm5 (m .rsi 192)),
   .vg (.vbinLoad .vpxor .l256 .xmm9 .xmm9 (m .rsi 224)),
   .vg (.vmovdquStore .l256 (m .rdi 128) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 160) .xmm1),
   .vg (.vmovdquStore .l256 (m .rdi 192) .xmm5),
   .vg (.vmovdquStore .l256 (m .rdi 224) .xmm9),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 2),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 2),
   v (.vperm2i128 .xmm12 .xmm12 .xmm8 19),
   v (.vmovdqa .l256 .xmm8 .xmm3),
   .vg (.mov .rcx (.imm 256)),
   .lea .rsi (m .rsi 256),
   .vg (.alu .sub .rbx (.imm 256))]


def cmpq128Rbx : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 128))]

/-- aws-lc's `seal_avx2_tail_256`. -/
def tail256 : List Instr :=
  [.vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vmovdqaLoad .l256 .xmm4 (.op (m .rbp 64)),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 96)),
   v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   .vmovdqaLoad .l256 .xmm12 (.sym (k 128)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm12 (m .rbp 160)),
   v (.vbin .vpaddd .l256 .xmm12 .xmm12 .xmm13),
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vmovdqaStore .l256 (m .rbp 192) .xmm13]

/-- aws-lc's `seal_avx2_tail_256_rounds_and_3xhash`. -/
def tail256RoundsAnd3xhash : List Instr :=
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [.lea .rdi (m .rdi 16)]

/-- aws-lc's `seal_avx2_tail_256_rounds_and_2xhash`. -/
def tail256RoundsAnd2xhash : List Instr :=
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4)] ++
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12)] ++
  PolyHashAd.addAt (m .rdi 16) ++
  PolyHashAd.mul ++
  [.lea .rdi (m .rdi 32),
   .dec .rcx]

/-- aws-lc's `seal_avx2_tail_256_rounds_and_2xhash+1`. -/
def tail256RoundsAnd2xhash_1 : List Instr :=
  [.dec .r8]

/-- aws-lc's `seal_avx2_tail_256_rounds_and_2xhash+2`. -/
def tail256RoundsAnd2xhash_2 : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm1 .xmm1 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm5 .xmm5 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm9 .xmm9 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm13 (m .rbp 192)),
   .vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm4 .xmm4 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm8 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   v (.vperm2i128 .xmm3 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm5 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm1 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm9 .xmm13 .xmm9 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm1 .xmm1 (m .rsi 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm5 .xmm5 (m .rsi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm9 .xmm9 (m .rsi 96)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 32) .xmm1),
   .vg (.vmovdquStore .l256 (m .rdi 64) .xmm5),
   .vg (.vmovdquStore .l256 (m .rdi 96) .xmm9),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 2),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 2),
   v (.vperm2i128 .xmm12 .xmm12 .xmm8 19),
   v (.vmovdqa .l256 .xmm8 .xmm3),
   .vg (.mov .rcx (.imm 128)),
   .lea .rsi (m .rsi 128),
   .vg (.alu .sub .rbx (.imm 128))]

/-- aws-lc's `seal_avx2_tail_128`. -/
def tail128 : List Instr :=
  [.vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vmovdqaLoad .l256 .xmm4 (.op (m .rbp 64)),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 96)),
   .vmovdqaLoad .l256 .xmm12 (.sym (k 128)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   .vmovdqaStore .l256 (m .rbp 160) .xmm12]

/-- aws-lc's `seal_avx2_tail_128_rounds_and_3xhash`. -/
def tail128RoundsAnd3xhash : List Instr :=
  PolyHashAd.addAt (m .rdi 0) ++
  polyMulx ++
  [.lea .rdi (m .rdi 16)]

/-- aws-lc's `seal_avx2_tail_128_rounds_and_2xhash`. -/
def tail128RoundsAnd2xhash : List Instr :=
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4)] ++
  PolyHashAd.addAt (m .rdi 0) ++
  polyMulx ++
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12)] ++
  PolyHashAd.addAt (m .rdi 16) ++
  polyMulx ++
  [.lea .rdi (m .rdi 32),
   .dec .rcx]

/-- aws-lc's `seal_avx2_tail_128_rounds_and_2xhash+1`. -/
def tail128RoundsAnd2xhash_1 : List Instr :=
  [.dec .r8]

/-- aws-lc's `seal_avx2_tail_128_rounds_and_2xhash+2`. -/
def tail128RoundsAnd2xhash_2 : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm4 .xmm4 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm8 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 2),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 2),
   v (.vperm2i128 .xmm12 .xmm12 .xmm8 19),
   v (.vmovdqa .l256 .xmm8 .xmm3)]


def xorlEcxEcx : List Instr :=
  [.vg (.alu32 .xor .rcx (.reg .rcx))]

/-- aws-lc's `seal_avx2_short_hash_remainder`. -/
def shortHashRemainder : List Instr :=
  [.vg (.alu .cmp .rcx (.imm 16))]

/-- aws-lc's `seal_avx2_short_hash_remainder+1`. -/
def shortHashRemainder_1 : List Instr :=
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [.vg (.alu .sub .rcx (.imm 16)),
   .vg (.alu .add .rdi (.imm 16))]


def cmpq16Rcx : List Instr :=
  [.vg (.alu .cmp .rcx (.imm 16))]

/-- aws-lc's `seal_avx2_short_loop`. -/
def shortLoop : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 32))]

/-- aws-lc's `seal_avx2_short_loop+1`. -/
def shortLoop_1 : List Instr :=
  [.vg (.alu .sub .rbx (.imm 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 0)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm0),
   .lea .rsi (m .rsi 32)] ++
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  PolyHashAd.addAt (m .rdi 16) ++
  PolyHashAd.mul ++
  [.lea .rdi (m .rdi 32),
   v (.vmovdqa .l256 .xmm0 .xmm4),
   v (.vmovdqa .l256 .xmm4 .xmm8),
   v (.vmovdqa .l256 .xmm8 .xmm12),
   v (.vmovdqa .l256 .xmm12 .xmm1),
   v (.vmovdqa .l256 .xmm1 .xmm5),
   v (.vmovdqa .l256 .xmm5 .xmm9),
   v (.vmovdqa .l256 .xmm9 .xmm13),
   v (.vmovdqa .l256 .xmm13 .xmm2),
   v (.vmovdqa .l256 .xmm2 .xmm6)]


def cmpq32Rbx : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 32))]

/-- aws-lc's `seal_avx2_short_tail`. -/
def shortTail : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 16))]

/-- aws-lc's `seal_avx2_short_tail+1`. -/
def shortTail_1 : List Instr :=
  [.vg (.alu .sub .rbx (.imm 16)),
   .vg (.vbinLoad .vpxor .l128 .xmm3 .xmm0 (m .rsi 0)),
   .vg (.vmovdquStore .l128 (m .rdi 0) .xmm3),
   .lea .rsi (m .rsi 16)] ++
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [.lea .rdi (m .rdi 16),
   v (.vextracti128 .xmm0 .xmm0 1)]

/-- aws-lc's `seal_avx2_exit`. -/
def exit : List Instr :=
  [v .vzeroupper]

/-- aws-lc's `seal_sse_tail_16`. -/
def tail16 : List Instr :=
  [.vg (.alu .test .rbx (.reg .rbx))]

/-- aws-lc's `seal_sse_tail_16+1`. -/
def tail16_1 : List Instr :=
  [.vg (.mov .r8 (.reg .rbx)),
   .vg (.mov .rcx (.reg .rbx)),
   .lea .rsi (mi .rsi .rbx (-1)),
   x (.bin .pxor .xmm15 .xmm15)]

/-- aws-lc's `seal_sse_tail_16_compose`. -/
def tail16Compose : List Instr :=
  [x (.shift .pslldq .xmm15 1),
   .pinsrb .xmm15 (m .rsi 0) 0,
   .lea .rsi (m .rsi (-1)),
   .dec .rcx]

/-- aws-lc's `seal_sse_tail_16_compose+1`. -/
def tail16Compose_1 : List Instr :=
  [x (.bin .pxor .xmm15 .xmm0),
   .vg (.mov .rcx (.reg .rbx)),
   x (.bin .movdqa .xmm0 .xmm15)]

/-- aws-lc's `seal_sse_tail_16_extract`. -/
def tail16Extract : List Instr :=
  [.pextrb (m .rdi 0) .xmm0 0,
   x (.shift .psrldq .xmm0 1),
   .vg (.alu .add .rdi (.imm 1)),
   .vg (.alu .sub .rcx (.imm 1))]

/-- aws-lc's `process_partial_block`. -/
def processPartialBlock : List Instr :=
  [.leaSym .r15 (k 192),
   .vg (.shift .shl .rbx 4),
   .xload .pand .xmm15 (.op (mi .r15 .rbx (-16))),
   .vg (.movqR .r13 .xmm15),
   .pextrq .r14 .xmm15 1] ++
  PolyHashAd.addTail ++
  PolyHashAd.mul

/-- aws-lc's `do_length_block`. -/
def doLengthBlock : List Instr :=
  PolyHashAd.addAt (m .rbp 32) ++
  PolyHashAd.mul ++
  [.vg (.mov .r13 (.reg .r10)),
   .vg (.mov .r14 (.reg .r11)),
   .vg (.mov .r15 (.reg .r12)),
   .vg (.alu .sub .r10 (.imm (-5))),
   .vg (.alu .sbb .r11 (.imm (-1))),
   .vg (.alu .sbb .r12 (.imm 3)),
   .vg (.cmov .b .r10 (.reg .r13)),
   .vg (.cmov .b .r11 (.reg .r14)),
   .vg (.cmov .b .r12 (.reg .r15)),
   .vg (.alu .add .r10 (.mem (m .rbp 16))),
   .vg (.alu .adc .r11 (.mem (m .rbp 24)))]

/-- rind's epilogue: aws-lc's, but returning the tag in `rax` and `rdx`. -/
def epilogue : List Instr :=
  [.vg (.mov .rax (.reg .r10)),
   .vg (.mov .rdx (.reg .r11)),
   .aluRsp .add 320,
   .pop .r15,
   .pop .r14,
   .pop .r13,
   .pop .r12,
   .pop .rbx,
   .pop .rbp]

end SealAvx2

/-- The AVX2 half of aws-lc's `chacha20_poly1305_seal`, but for its `ret`. -/
def sealAvx2 : Prog isa :=
  open SealAvx2 in
  seqs
    [.block prologue,
    .block begin,
    .block cmpq320Rbx,
    .ite (.be) -- seal_avx2_320
      (seqs
         [.block cmpq192Rbx,
         .ite (.be) -- seal_avx2_192
           (seqs
              [.block upTo192,
              .loop
                (.block upTo192Rounds)
                (.vg .ne),
              .block upTo192Rounds_1])
           (seqs
              [.block upTo320,
              .loop
                (.block upTo320Rounds)
                (.vg .ne),
              .block upTo320Rounds_1]),
         seqs
           [.block short,
           PolyHashAd.prog,
           .block shortAfterAd]])
      (seqs
         [.block begin_2,
         .loop
           (.block initRounds)
           (.vg .ne),
         seqs
           [.block initRounds_1,
           PolyHashAd.prog,
           .block initRoundsAfterAd_1],
         .ite (.be)
           (.block [])
           (seqs
              [.block initRounds_2,
              .block cmpq512Rbx,
              .ite (.be)
                (.block [])
                (seqs
                   [.block initRounds_6,
                   .loop -- seal_avx2_main_loop
                     (seqs
                        [.loop -- seal_avx2_main_loop_rounds
                          (seqs
                             [.block align32,
                             .block mainLoopRoundsEntry,
                             .ite (.vg .e)
                               (.block [])
                               (seqs
                                  [.block mainLoopRounds,
                                  .block testqRcxRcx])])
                          (.vg .ne),
                        .block mainLoopRoundsEntry_1,
                        .ite (.le)
                          (.block [])
                          (seqs
                             [.block mainLoop,
                             .block mainLoopRounds,
                             .block cmpq512Rbx])])
                     (.g),
                   .block mainLoopRoundsEntry_2]),
              seqs
                [.block cmpq384Rbx,
                .ite (.a)
                  (seqs
                     [seqs
                       [.block tail512,
                       .loop -- seal_avx2_tail_512
                         (seqs
                            [.loop
                              (seqs
                                 [.block testqRcxRcx,
                                 .ite (.le)
                                   (.block [])
                                   (.block tail512RoundsAnd3xhash),
                                 .block tail512RoundsAnd2xhash])
                              (.g),
                            .block tail512RoundsAnd2xhash_1])
                         (.ge)],
                     .block tail512RoundsAnd2xhash_2])
                  (seqs
                     [.block cmpq256Rbx,
                     .ite (.a)
                       (seqs
                          [seqs
                            [.block tail384,
                            .loop -- seal_avx2_tail_384
                              (seqs
                                 [.loop
                                   (seqs
                                      [.block testqRcxRcx,
                                      .ite (.le)
                                        (.block [])
                                        (.block tail384RoundsAnd3xhash),
                                      .block tail384RoundsAnd2xhash])
                                   (.g),
                                 .block tail384RoundsAnd2xhash_1])
                              (.ge)],
                          .block tail384RoundsAnd2xhash_2])
                       (seqs
                          [.block cmpq128Rbx,
                          .ite (.a)
                            (seqs
                               [seqs
                                 [.block tail256,
                                 .loop -- seal_avx2_tail_256
                                   (seqs
                                      [.loop
                                        (seqs
                                           [.block testqRcxRcx,
                                           .ite (.le)
                                             (.block [])
                                             (.block tail256RoundsAnd3xhash),
                                           .block tail256RoundsAnd2xhash])
                                        (.g),
                                      .block tail256RoundsAnd2xhash_1])
                                   (.ge)],
                               .block tail256RoundsAnd2xhash_2])
                            (seqs
                               [seqs
                                 [seqs
                                   [.block tail128,
                                   .loop -- seal_avx2_tail_128
                                     (seqs
                                        [.loop
                                          (seqs
                                             [.block testqRcxRcx,
                                             .ite (.le)
                                               (.block [])
                                               (.block tail128RoundsAnd3xhash),
                                             .block tail128RoundsAnd2xhash])
                                          (.g),
                                        .block tail128RoundsAnd2xhash_1])
                                     (.ge)],
                                 .block tail128RoundsAnd2xhash_2],
                               .block xorlEcxEcx])])])]])]),
    .block shortHashRemainder,
    .ite (.vg .b)
      (.block [])
      (.loop
         (seqs
            [.block shortHashRemainder_1,
            .block cmpq16Rcx])
         (.vg .ae)),
    .block shortLoop,
    .ite (.vg .b)
      (.block [])
      (.loop
         (seqs
            [.block shortLoop_1,
            .block cmpq32Rbx])
         (.vg .ae)),
    .block shortTail,
    .ite (.vg .b)
      (.block [])
      (.block shortTail_1),
    .block exit,
    seqs
      [.block tail16,
      .ite (.vg .e)
        (.block [])
        (seqs
           [.block tail16_1,
           .loop
             (.block tail16Compose)
             (.vg .ne),
           .block tail16Compose_1,
           .loop
             (.block tail16Extract)
             (.vg .ne),
           .block processPartialBlock]),
      .block doLengthBlock,
      .block epilogue]]

namespace OpenAvx2

/-- rind's prologue: aws-lc's entry, but for saving `r9` and testing `ia32cap`. -/
def prologue : List Instr :=
  [.push .rbp,
   .push .rbx,
   .push .r12,
   .push .r13,
   .push .r14,
   .push .r15,
   .aluRsp .sub 320,
   .lea .rbp (m .rsp 32),
   .vg (.alu .and .rbp (.imm (-32))),
   .vg (.mov .rbx (.reg .rdx)),
   .vg (.store (m .rbp 32) .r8),
   .vg (.store (m .rbp 40) .rbx)]

/-- aws-lc's `chacha20_poly1305_open_avx2`. -/
def begin : List Instr :=
  [v .vzeroupper,
   .vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vg (.vbroadcasti128 .xmm4 (m .r9 0)),
   .vg (.vbroadcasti128 .xmm8 (m .r9 16)),
   .vg (.vbroadcasti128 .xmm12 (m .r9 32)),
   .vbinSym .vpaddd .l256 .xmm12 .xmm12 (k 96)]


def cmpq320Rbx : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 320))]


def cmpq192Rbx : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 192))]

/-- aws-lc's `open_avx2_192`. -/
def upTo192 : List Instr :=
  [v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm2 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm6 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   v (.vmovdqa .l256 .xmm10 .xmm8),
   .vbinSym .vpaddd .l256 .xmm13 .xmm12 (k 128),
   v (.vmovdqa .l256 .xmm11 .xmm12),
   v (.vmovdqa .l256 .xmm15 .xmm13),
   .vg (.mov .r10 (.imm 10))]

/-- aws-lc's `open_avx2_192_rounds`. -/
def upTo192Rounds : List Instr :=
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   .dec .r10]

/-- aws-lc's `open_avx2_192_rounds+1`. -/
def upTo192Rounds_1 : List Instr :=
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm2),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm2),
   v (.vbin .vpaddd .l256 .xmm4 .xmm4 .xmm6),
   v (.vbin .vpaddd .l256 .xmm5 .xmm5 .xmm6),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm10),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm10),
   v (.vbin .vpaddd .l256 .xmm12 .xmm12 .xmm11),
   v (.vbin .vpaddd .l256 .xmm13 .xmm13 .xmm15),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 2),
   .vbinSym .vpand .l256 .xmm3 .xmm3 (k 160),
   .vmovdqaStore .l256 (m .rbp 0) .xmm3,
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 19),
   v (.vperm2i128 .xmm8 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm12 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm1 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm5 .xmm13 .xmm9 19)]

/-- aws-lc's `open_avx2_320`. -/
def upTo320 : List Instr :=
  [v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm2 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm6 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   v (.vmovdqa .l256 .xmm10 .xmm8),
   .vbinSym .vpaddd .l256 .xmm13 .xmm12 (k 128),
   .vbinSym .vpaddd .l256 .xmm14 .xmm13 (k 128),
   v (.vmovdqa .l256 .xmm7 .xmm4),
   v (.vmovdqa .l256 .xmm11 .xmm8),
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vmovdqaStore .l256 (m .rbp 192) .xmm13,
   .vmovdqaStore .l256 (m .rbp 224) .xmm14,
   .vg (.mov .r10 (.imm 10))]

/-- aws-lc's `open_avx2_320_rounds`. -/
def upTo320Rounds : List Instr :=
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 64),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .psrld .l256 .xmm3 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 32),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .pslld .l256 .xmm3 .xmm6 7),
   v (.vshift .psrld .l256 .xmm6 .xmm6 25),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 12),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 4),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 64),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .psrld .l256 .xmm3 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 32),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .pslld .l256 .xmm3 .xmm6 7),
   v (.vshift .psrld .l256 .xmm6 .xmm6 25),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 4),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 12),
   .dec .r10]

/-- aws-lc's `open_avx2_320_rounds+1`. -/
def upTo320Rounds_1 : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vbinSym .vpaddd .l256 .xmm1 .xmm1 (k 0),
   .vbinSym .vpaddd .l256 .xmm2 .xmm2 (k 0),
   v (.vbin .vpaddd .l256 .xmm4 .xmm4 .xmm7),
   v (.vbin .vpaddd .l256 .xmm5 .xmm5 .xmm7),
   v (.vbin .vpaddd .l256 .xmm6 .xmm6 .xmm7),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm11),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm11),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm11),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm13 (m .rbp 192)),
   .vg (.vbinLoad .vpaddd .l256 .xmm14 .xmm14 (m .rbp 224)),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 2),
   .vbinSym .vpand .l256 .xmm3 .xmm3 (k 160),
   .vmovdqaStore .l256 (m .rbp 0) .xmm3,
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 19),
   v (.vperm2i128 .xmm8 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm12 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm1 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm5 .xmm13 .xmm9 19),
   v (.vperm2i128 .xmm9 .xmm6 .xmm2 2),
   v (.vperm2i128 .xmm13 .xmm14 .xmm10 2),
   v (.vperm2i128 .xmm2 .xmm6 .xmm2 19),
   v (.vperm2i128 .xmm6 .xmm14 .xmm10 19)]

/-- aws-lc's `open_avx2_short`. -/
def short : List Instr :=
  [.vg (.mov .r8 (.reg .r8))]

/-- aws-lc's `open_avx2_short_hash_and_xor_loop`. -/
def shortHashAndXorLoop : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 32))]

/-- aws-lc's `open_avx2_short_hash_and_xor_loop+1`. -/
def shortHashAndXorLoop_1 : List Instr :=
  [.vg (.alu .sub .rbx (.imm 32))] ++
  PolyHashAd.addAt (m .rsi 0) ++
  PolyHashAd.mul ++
  PolyHashAd.addAt (m .rsi 16) ++
  PolyHashAd.mul ++
  [.vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 0)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm0),
   .lea .rsi (m .rsi 32),
   .lea .rdi (m .rdi 32),
   v (.vmovdqa .l256 .xmm0 .xmm4),
   v (.vmovdqa .l256 .xmm4 .xmm8),
   v (.vmovdqa .l256 .xmm8 .xmm12),
   v (.vmovdqa .l256 .xmm12 .xmm1),
   v (.vmovdqa .l256 .xmm1 .xmm5),
   v (.vmovdqa .l256 .xmm5 .xmm9),
   v (.vmovdqa .l256 .xmm9 .xmm13),
   v (.vmovdqa .l256 .xmm13 .xmm2),
   v (.vmovdqa .l256 .xmm2 .xmm6)]

/-- aws-lc's `open_avx2_short_tail_32`. -/
def shortTail32 : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 16)),
   v (.vmovdqa .l128 .xmm1 .xmm0)]

/-- aws-lc's `open_avx2_short_tail_32+1`. -/
def shortTail32_1 : List Instr :=
  [.vg (.alu .sub .rbx (.imm 16))] ++
  PolyHashAd.addAt (m .rsi 0) ++
  PolyHashAd.mul ++
  [.vg (.vbinLoad .vpxor .l128 .xmm3 .xmm0 (m .rsi 0)),
   .vg (.vmovdquStore .l128 (m .rdi 0) .xmm3),
   .lea .rsi (m .rsi 16),
   .lea .rdi (m .rdi 16),
   v (.vextracti128 .xmm1 .xmm0 1)]

/-- aws-lc's `open_avx2_short_tail_32_exit`. -/
def shortTail32Exit : List Instr :=
  [v .vzeroupper]

/-- aws-lc's `chacha20_poly1305_open_avx2+2`. -/
def begin_2 : List Instr :=
  [.vmovdqaStore .l256 (m .rbp 64) .xmm4,
   .vmovdqaStore .l256 (m .rbp 96) .xmm8,
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vg (.mov .r10 (.imm 10))]

/-- aws-lc's `open_avx2_init_rounds`. -/
def initRounds : List Instr :=
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   .dec .r10]

/-- aws-lc's `open_avx2_init_rounds+1`. -/
def initRounds_1 : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm4 .xmm4 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm8 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 2),
   .vbinSym .vpand .l256 .xmm3 .xmm3 (k 160),
   .vmovdqaStore .l256 (m .rbp 0) .xmm3,
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 19),
   .vg (.mov .r8 (.reg .r8))]

/-- aws-lc's `open_avx2_init_rounds+1, after the call`. -/
def initRoundsAfterAd_1 : List Instr :=
  [.vg (.alu .xor .rcx (.reg .rcx))]

/-- aws-lc's `open_avx2_init_hash`. -/
def initHash : List Instr :=
  PolyHashAd.addAt (mi .rsi .rcx 0) ++
  PolyHashAd.mul ++
  [.vg (.alu .add .rcx (.imm 16)),
   .vg (.alu .cmp .rcx (.imm 64))]

/-- aws-lc's `open_avx2_init_hash+1`. -/
def initHash_1 : List Instr :=
  [.vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm4 .xmm4 (m .rsi 32)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm0),
   .vg (.vmovdquStore .l256 (m .rdi 32) .xmm4),
   .lea .rsi (m .rsi 64),
   .lea .rdi (m .rdi 64),
   .vg (.alu .sub .rbx (.imm 64))]

/-- aws-lc's `open_avx2_main_loop`. -/
def mainLoop : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 512))]

/-- aws-lc's `open_avx2_main_loop+1`. -/
def mainLoop_1 : List Instr :=
  [.vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vmovdqaLoad .l256 .xmm4 (.op (m .rbp 64)),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 96)),
   v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   v (.vmovdqa .l256 .xmm2 .xmm0),
   v (.vmovdqa .l256 .xmm6 .xmm4),
   v (.vmovdqa .l256 .xmm10 .xmm8),
   v (.vmovdqa .l256 .xmm3 .xmm0),
   v (.vmovdqa .l256 .xmm7 .xmm4),
   v (.vmovdqa .l256 .xmm11 .xmm8),
   .vmovdqaLoad .l256 .xmm12 (.sym (k 128)),
   .vg (.vbinLoad .vpaddd .l256 .xmm15 .xmm12 (m .rbp 160)),
   v (.vbin .vpaddd .l256 .xmm14 .xmm12 .xmm15),
   v (.vbin .vpaddd .l256 .xmm13 .xmm12 .xmm14),
   v (.vbin .vpaddd .l256 .xmm12 .xmm12 .xmm13),
   .vmovdqaStore .l256 (m .rbp 256) .xmm15,
   .vmovdqaStore .l256 (m .rbp 224) .xmm14,
   .vmovdqaStore .l256 (m .rbp 192) .xmm13,
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vg (.alu .xor .rcx (.reg .rcx))]

/-- aws-lc's `open_avx2_main_loop_rounds`. -/
def mainLoopRounds : List Instr :=
  PolyHashAd.addAt (mi .rsi .rcx 0) ++
  [.vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vg (.mov .rdx (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rdx)),
   .vg (.mulx .r14 .r13 (.reg .r10)),
   .vg (.mulx .rdx .rax (.reg .r11)),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   .vg (.mov .rdx (.mem (m .rbp 8))),
   .vg (.mulx .rax .r10 (.reg .r10)),
   .vg (.alu .add .r14 (.reg .r10)),
   .vg (.mulx .r9 .r11 (.reg .r11)),
   .vg (.alu .adc .r15 (.reg .r11)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.imul .rdx .r12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0)),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14)] ++
  PolyHashAd.addAt (mi .rsi .rcx 16) ++
  [v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 25),
   .vg (.mov .rdx (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rdx)),
   .vg (.mulx .r14 .r13 (.reg .r10)),
   .vg (.mulx .rdx .rax (.reg .r11)),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   v (.vshift .pslld .l256 .xmm7 .xmm7 7),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 25),
   v (.vshift .pslld .l256 .xmm6 .xmm6 7),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 25),
   v (.vshift .pslld .l256 .xmm5 .xmm5 7),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 25),
   v (.vshift .pslld .l256 .xmm4 .xmm4 7),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 4),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 8),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 12),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 4),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 12),
   .vg (.mov .rdx (.mem (m .rbp 8))),
   .vg (.mulx .rax .r10 (.reg .r10)),
   .vg (.alu .add .r14 (.reg .r10)),
   .vg (.mulx .r9 .r11 (.reg .r11)),
   .vg (.alu .adc .r15 (.reg .r11)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.imul .rdx .r12),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0)),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8)] ++
  PolyHashAd.addAt (mi .rsi .rcx 32) ++
  [.lea .rcx (m .rcx 48),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   .vg (.mov .rdx (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rdx)),
   .vg (.mulx .r14 .r13 (.reg .r10)),
   .vg (.mulx .rdx .rax (.reg .r11)),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   .vg (.mov .rdx (.mem (m .rbp 8))),
   .vg (.mulx .rax .r10 (.reg .r10)),
   .vg (.alu .add .r14 (.reg .r10)),
   .vg (.mulx .r9 .r11 (.reg .r11)),
   .vg (.alu .adc .r15 (.reg .r11)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.imul .rdx .r12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 25),
   v (.vshift .pslld .l256 .xmm7 .xmm7 7),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 25),
   v (.vshift .pslld .l256 .xmm6 .xmm6 7),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   v (.vshift .psrld .l256 .xmm8 .xmm5 25),
   v (.vshift .pslld .l256 .xmm5 .xmm5 7),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 25),
   v (.vshift .pslld .l256 .xmm4 .xmm4 7),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 12),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 8),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 4),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 12),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 4),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0)),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   .vg (.alu .cmp .rcx (.imm 480))]

/-- aws-lc's `open_avx2_main_loop_rounds+1`. -/
def mainLoopRounds_1 : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm3 .xmm3 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm7 .xmm7 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm11 .xmm11 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm15 .xmm15 (m .rbp 256)),
   .vbinSym .vpaddd .l256 .xmm2 .xmm2 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm6 .xmm6 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm10 .xmm10 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm14 .xmm14 (m .rbp 224)),
   .vbinSym .vpaddd .l256 .xmm1 .xmm1 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm5 .xmm5 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm9 .xmm9 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm13 (m .rbp 192)),
   .vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm4 .xmm4 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm8 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   .vmovdqaStore .l256 (m .rbp 128) .xmm0] ++
  PolyHashAd.addAt (m .rsi 480) ++
  [v (.vperm2i128 .xmm0 .xmm7 .xmm3 2),
   v (.vperm2i128 .xmm7 .xmm7 .xmm3 19),
   v (.vperm2i128 .xmm3 .xmm15 .xmm11 2),
   v (.vperm2i128 .xmm11 .xmm15 .xmm11 19),
   .vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm7 .xmm7 (m .rsi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm11 .xmm11 (m .rsi 96)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm0),
   .vg (.vmovdquStore .l256 (m .rdi 32) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 64) .xmm7),
   .vg (.vmovdquStore .l256 (m .rdi 96) .xmm11),
   .vmovdqaLoad .l256 .xmm0 (.op (m .rbp 128))] ++
  PolyHashAd.mul ++
  [v (.vperm2i128 .xmm3 .xmm6 .xmm2 2),
   v (.vperm2i128 .xmm6 .xmm6 .xmm2 19),
   v (.vperm2i128 .xmm2 .xmm14 .xmm10 2),
   v (.vperm2i128 .xmm10 .xmm14 .xmm10 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 128)),
   .vg (.vbinLoad .vpxor .l256 .xmm2 .xmm2 (m .rsi 160)),
   .vg (.vbinLoad .vpxor .l256 .xmm6 .xmm6 (m .rsi 192)),
   .vg (.vbinLoad .vpxor .l256 .xmm10 .xmm10 (m .rsi 224)),
   .vg (.vmovdquStore .l256 (m .rdi 128) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 160) .xmm2),
   .vg (.vmovdquStore .l256 (m .rdi 192) .xmm6),
   .vg (.vmovdquStore .l256 (m .rdi 224) .xmm10)] ++
  PolyHashAd.addAt (m .rsi 496) ++
  [v (.vperm2i128 .xmm3 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm5 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm1 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm9 .xmm13 .xmm9 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 256)),
   .vg (.vbinLoad .vpxor .l256 .xmm1 .xmm1 (m .rsi 288)),
   .vg (.vbinLoad .vpxor .l256 .xmm5 .xmm5 (m .rsi 320)),
   .vg (.vbinLoad .vpxor .l256 .xmm9 .xmm9 (m .rsi 352)),
   .vg (.vmovdquStore .l256 (m .rdi 256) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 288) .xmm1),
   .vg (.vmovdquStore .l256 (m .rdi 320) .xmm5),
   .vg (.vmovdquStore .l256 (m .rdi 352) .xmm9)] ++
  PolyHashAd.mul ++
  [v (.vperm2i128 .xmm3 .xmm4 .xmm0 2),
   v (.vperm2i128 .xmm4 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm0 .xmm12 .xmm8 2),
   v (.vperm2i128 .xmm8 .xmm12 .xmm8 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 384)),
   .vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 416)),
   .vg (.vbinLoad .vpxor .l256 .xmm4 .xmm4 (m .rsi 448)),
   .vg (.vbinLoad .vpxor .l256 .xmm8 .xmm8 (m .rsi 480)),
   .vg (.vmovdquStore .l256 (m .rdi 384) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 416) .xmm0),
   .vg (.vmovdquStore .l256 (m .rdi 448) .xmm4),
   .vg (.vmovdquStore .l256 (m .rdi 480) .xmm8),
   .lea .rsi (m .rsi 512),
   .lea .rdi (m .rdi 512),
   .vg (.alu .sub .rbx (.imm 512))]

/-- aws-lc's `open_avx2_main_loop_done`. -/
def mainLoopDone : List Instr :=
  [.vg (.alu .test .rbx (.reg .rbx)),
   v .vzeroupper]

/-- aws-lc's `open_avx2_main_loop_done+1`. -/
def mainLoopDone_1 : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 384))]

/-- aws-lc's `open_avx2_tail_512`. -/
def tail512 : List Instr :=
  [.vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vmovdqaLoad .l256 .xmm4 (.op (m .rbp 64)),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 96)),
   v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   v (.vmovdqa .l256 .xmm2 .xmm0),
   v (.vmovdqa .l256 .xmm6 .xmm4),
   v (.vmovdqa .l256 .xmm10 .xmm8),
   v (.vmovdqa .l256 .xmm3 .xmm0),
   v (.vmovdqa .l256 .xmm7 .xmm4),
   v (.vmovdqa .l256 .xmm11 .xmm8),
   .vmovdqaLoad .l256 .xmm12 (.sym (k 128)),
   .vg (.vbinLoad .vpaddd .l256 .xmm15 .xmm12 (m .rbp 160)),
   v (.vbin .vpaddd .l256 .xmm14 .xmm12 .xmm15),
   v (.vbin .vpaddd .l256 .xmm13 .xmm12 .xmm14),
   v (.vbin .vpaddd .l256 .xmm12 .xmm12 .xmm13),
   .vmovdqaStore .l256 (m .rbp 256) .xmm15,
   .vmovdqaStore .l256 (m .rbp 224) .xmm14,
   .vmovdqaStore .l256 (m .rbp 192) .xmm13,
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vg (.alu .xor .rcx (.reg .rcx)),
   .vg (.mov .r8 (.reg .rsi))]


def cmpq4Rcx : List Instr :=
  [.vg (.alu .cmp .rcx (.imm 4))]

/-- aws-lc's `open_avx2_tail_512_rounds_and_x2hash`. -/
def tail512RoundsAndX2hash : List Instr :=
  PolyHashAd.addAt (m .r8 0) ++
  PolyHashAd.mul ++
  [.lea .r8 (m .r8 16)]

/-- aws-lc's `open_avx2_tail_512_rounds_and_x1hash`. -/
def tail512RoundsAndX1hash : List Instr :=
  [.vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7)] ++
  PolyHashAd.addAt (m .r8 0) ++
  polyMulx ++
  [v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 25),
   v (.vshift .pslld .l256 .xmm7 .xmm7 7),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 25),
   v (.vshift .pslld .l256 .xmm6 .xmm6 7),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 25),
   v (.vshift .pslld .l256 .xmm5 .xmm5 7),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 25),
   v (.vshift .pslld .l256 .xmm4 .xmm4 7),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 4),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 8),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 12),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 4),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 12),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   .vmovdqaLoad .l256 .xmm8 (.sym (k 64)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7)] ++
  PolyHashAd.addAt (m .r8 16) ++
  polyMulx ++
  [.lea .r8 (m .r8 32),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 20),
   v (.vshift .pslld .l256 .xmm7 .xmm7 12),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.sym (k 32)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 25),
   v (.vshift .pslld .l256 .xmm7 .xmm7 7),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 25),
   v (.vshift .pslld .l256 .xmm6 .xmm6 7),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 25),
   v (.vshift .pslld .l256 .xmm5 .xmm5 7),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 25),
   v (.vshift .pslld .l256 .xmm4 .xmm4 7),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 12),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 8),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 4),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 12),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 4),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   .inc .rcx]

/-- aws-lc's `open_avx2_tail_512_rounds_and_x1hash+1`. -/
def tail512RoundsAndX1hash_1 : List Instr :=
  [.vg (.alu .cmp .rcx (.imm 10))]

/-- aws-lc's `open_avx2_tail_512_rounds_and_x1hash+2`. -/
def tail512RoundsAndX1hash_2 : List Instr :=
  [.vg (.mov .rcx (.reg .rbx)),
   .vg (.alu .sub .rcx (.imm 384)),
   .vg (.alu .and .rcx (.imm (-16)))]

/-- aws-lc's `open_avx2_tail_512_hash`. -/
def tail512Hash : List Instr :=
  [.vg (.alu .test .rcx (.reg .rcx))]

/-- aws-lc's `open_avx2_tail_512_hash+1`. -/
def tail512Hash_1 : List Instr :=
  PolyHashAd.addAt (m .r8 0) ++
  polyMulx ++
  [.lea .r8 (m .r8 16),
   .vg (.alu .sub .rcx (.imm 16))]

/-- aws-lc's `open_avx2_tail_512_done`. -/
def tail512Done : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm3 .xmm3 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm7 .xmm7 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm11 .xmm11 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm15 .xmm15 (m .rbp 256)),
   .vbinSym .vpaddd .l256 .xmm2 .xmm2 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm6 .xmm6 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm10 .xmm10 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm14 .xmm14 (m .rbp 224)),
   .vbinSym .vpaddd .l256 .xmm1 .xmm1 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm5 .xmm5 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm9 .xmm9 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm13 (m .rbp 192)),
   .vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm4 .xmm4 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm8 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   .vmovdqaStore .l256 (m .rbp 128) .xmm0,
   v (.vperm2i128 .xmm0 .xmm7 .xmm3 2),
   v (.vperm2i128 .xmm7 .xmm7 .xmm3 19),
   v (.vperm2i128 .xmm3 .xmm15 .xmm11 2),
   v (.vperm2i128 .xmm11 .xmm15 .xmm11 19),
   .vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm7 .xmm7 (m .rsi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm11 .xmm11 (m .rsi 96)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm0),
   .vg (.vmovdquStore .l256 (m .rdi 32) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 64) .xmm7),
   .vg (.vmovdquStore .l256 (m .rdi 96) .xmm11),
   .vmovdqaLoad .l256 .xmm0 (.op (m .rbp 128)),
   v (.vperm2i128 .xmm3 .xmm6 .xmm2 2),
   v (.vperm2i128 .xmm6 .xmm6 .xmm2 19),
   v (.vperm2i128 .xmm2 .xmm14 .xmm10 2),
   v (.vperm2i128 .xmm10 .xmm14 .xmm10 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 128)),
   .vg (.vbinLoad .vpxor .l256 .xmm2 .xmm2 (m .rsi 160)),
   .vg (.vbinLoad .vpxor .l256 .xmm6 .xmm6 (m .rsi 192)),
   .vg (.vbinLoad .vpxor .l256 .xmm10 .xmm10 (m .rsi 224)),
   .vg (.vmovdquStore .l256 (m .rdi 128) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 160) .xmm2),
   .vg (.vmovdquStore .l256 (m .rdi 192) .xmm6),
   .vg (.vmovdquStore .l256 (m .rdi 224) .xmm10),
   v (.vperm2i128 .xmm3 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm5 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm1 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm9 .xmm13 .xmm9 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 256)),
   .vg (.vbinLoad .vpxor .l256 .xmm1 .xmm1 (m .rsi 288)),
   .vg (.vbinLoad .vpxor .l256 .xmm5 .xmm5 (m .rsi 320)),
   .vg (.vbinLoad .vpxor .l256 .xmm9 .xmm9 (m .rsi 352)),
   .vg (.vmovdquStore .l256 (m .rdi 256) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 288) .xmm1),
   .vg (.vmovdquStore .l256 (m .rdi 320) .xmm5),
   .vg (.vmovdquStore .l256 (m .rdi 352) .xmm9),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 2),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 2),
   v (.vperm2i128 .xmm12 .xmm12 .xmm8 19),
   v (.vmovdqa .l256 .xmm8 .xmm3),
   .lea .rsi (m .rsi 384),
   .lea .rdi (m .rdi 384),
   .vg (.alu .sub .rbx (.imm 384))]

/-- aws-lc's `open_avx2_main_loop_done+2`. -/
def mainLoopDone_2 : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 256))]

/-- aws-lc's `open_avx2_tail_384`. -/
def tail384 : List Instr :=
  [.vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vmovdqaLoad .l256 .xmm4 (.op (m .rbp 64)),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 96)),
   v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   v (.vmovdqa .l256 .xmm2 .xmm0),
   v (.vmovdqa .l256 .xmm6 .xmm4),
   v (.vmovdqa .l256 .xmm10 .xmm8),
   .vmovdqaLoad .l256 .xmm12 (.sym (k 128)),
   .vg (.vbinLoad .vpaddd .l256 .xmm14 .xmm12 (m .rbp 160)),
   v (.vbin .vpaddd .l256 .xmm13 .xmm12 .xmm14),
   v (.vbin .vpaddd .l256 .xmm12 .xmm12 .xmm13),
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vmovdqaStore .l256 (m .rbp 192) .xmm13,
   .vmovdqaStore .l256 (m .rbp 224) .xmm14,
   .vg (.mov .rcx (.reg .rbx)),
   .vg (.alu .sub .rcx (.imm 256)),
   .vg (.shift .shr .rcx 4),
   .vg (.alu .add .rcx (.imm 6)),
   .vg (.mov .r8 (.imm 10)),
   .vg (.alu .cmp .rcx (.imm 10)),
   .cmov .g .rcx .r8,
   .vg (.mov .r8 (.reg .rsi)),
   .vg (.mov .rsi (.reg .rbx)),
   .vg (.mov .rbx (.reg .r8)),
   .vg (.alu .xor .r8 (.reg .r8))]


def cmpqRcxR8 : List Instr :=
  [.vg (.alu .cmp .r8 (.reg .rcx))]

/-- aws-lc's `open_avx2_tail_384_rounds_and_x2hash`. -/
def tail384RoundsAndX2hash : List Instr :=
  PolyHashAd.addAt (m .rbx 0) ++
  polyMulx ++
  [.lea .rbx (m .rbx 16)]

/-- aws-lc's `open_avx2_tail_384_rounds_and_x1hash`. -/
def tail384RoundsAndX1hash : List Instr :=
  [v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 64),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .psrld .l256 .xmm3 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 32),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .pslld .l256 .xmm3 .xmm6 7),
   v (.vshift .psrld .l256 .xmm6 .xmm6 25),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 12),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 4),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4)] ++
  PolyHashAd.addAt (m .rbx 0) ++
  PolyHashAd.mul ++
  [.lea .rbx (m .rbx 16),
   .inc .r8,
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 64),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .psrld .l256 .xmm3 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 32),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .pslld .l256 .xmm3 .xmm6 7),
   v (.vshift .psrld .l256 .xmm6 .xmm6 25),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 4),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 12),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12)]

/-- aws-lc's `open_avx2_tail_384_rounds_and_x1hash+1`. -/
def tail384RoundsAndX1hash_1 : List Instr :=
  [.vg (.alu .cmp .r8 (.imm 10))]

/-- aws-lc's `open_avx2_tail_384_rounds_and_x1hash+2`. -/
def tail384RoundsAndX1hash_2 : List Instr :=
  [.vg (.mov .r8 (.reg .rbx)),
   .vg (.alu .add .rcx (.imm 10)),
   .vg (.shift .shl .rcx 4),
   .vg (.mov .rbx (.reg .rsi)),
   .vg (.mov .rsi (.reg .r8)),
   .vg (.alu .sub .rsi (.reg .rcx))]

/-- aws-lc's `open_avx2_384_tail_hash`. -/
def tail384Hash : List Instr :=
  [.vg (.alu .add .rcx (.imm 16)),
   .vg (.alu .cmp .rcx (.reg .rbx))]

/-- aws-lc's `open_avx2_384_tail_hash+1`. -/
def tail384Hash_1 : List Instr :=
  PolyHashAd.addAt (m .r8 0) ++
  polyMulx ++
  [.lea .r8 (m .r8 16)]

/-- aws-lc's `open_avx2_384_tail_done`. -/
def tail384Done : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm2 .xmm2 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm6 .xmm6 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm10 .xmm10 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm14 .xmm14 (m .rbp 224)),
   .vbinSym .vpaddd .l256 .xmm1 .xmm1 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm5 .xmm5 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm9 .xmm9 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm13 (m .rbp 192)),
   .vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm4 .xmm4 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm8 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   v (.vperm2i128 .xmm3 .xmm6 .xmm2 2),
   v (.vperm2i128 .xmm6 .xmm6 .xmm2 19),
   v (.vperm2i128 .xmm2 .xmm14 .xmm10 2),
   v (.vperm2i128 .xmm10 .xmm14 .xmm10 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm2 .xmm2 (m .rsi 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm6 .xmm6 (m .rsi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm10 .xmm10 (m .rsi 96)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 32) .xmm2),
   .vg (.vmovdquStore .l256 (m .rdi 64) .xmm6),
   .vg (.vmovdquStore .l256 (m .rdi 96) .xmm10),
   v (.vperm2i128 .xmm3 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm5 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm1 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm9 .xmm13 .xmm9 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 128)),
   .vg (.vbinLoad .vpxor .l256 .xmm1 .xmm1 (m .rsi 160)),
   .vg (.vbinLoad .vpxor .l256 .xmm5 .xmm5 (m .rsi 192)),
   .vg (.vbinLoad .vpxor .l256 .xmm9 .xmm9 (m .rsi 224)),
   .vg (.vmovdquStore .l256 (m .rdi 128) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 160) .xmm1),
   .vg (.vmovdquStore .l256 (m .rdi 192) .xmm5),
   .vg (.vmovdquStore .l256 (m .rdi 224) .xmm9),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 2),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 2),
   v (.vperm2i128 .xmm12 .xmm12 .xmm8 19),
   v (.vmovdqa .l256 .xmm8 .xmm3),
   .lea .rsi (m .rsi 256),
   .lea .rdi (m .rdi 256),
   .vg (.alu .sub .rbx (.imm 256))]

/-- aws-lc's `open_avx2_main_loop_done+3`. -/
def mainLoopDone_3 : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 128))]

/-- aws-lc's `open_avx2_tail_256`. -/
def tail256 : List Instr :=
  [.vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vmovdqaLoad .l256 .xmm4 (.op (m .rbp 64)),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 96)),
   v (.vmovdqa .l256 .xmm1 .xmm0),
   v (.vmovdqa .l256 .xmm5 .xmm4),
   v (.vmovdqa .l256 .xmm9 .xmm8),
   .vmovdqaLoad .l256 .xmm12 (.sym (k 128)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm12 (m .rbp 160)),
   v (.vbin .vpaddd .l256 .xmm12 .xmm12 .xmm13),
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vmovdqaStore .l256 (m .rbp 192) .xmm13,
   .vg (.mov .rcx (.reg .rbx)),
   .vg (.alu .sub .rcx (.imm 128)),
   .vg (.shift .shr .rcx 4),
   .vg (.mov .r8 (.imm 10)),
   .vg (.alu .cmp .rcx (.imm 10)),
   .cmov .g .rcx .r8,
   .vg (.mov .r8 (.reg .rsi)),
   .vg (.mov .rsi (.reg .rbx)),
   .vg (.mov .rbx (.reg .r8)),
   .vg (.alu .xor .r8 (.reg .r8))]


def cmpq1RcxAdcq0Rcx : List Instr :=
  [.vg (.alu .cmp .rcx (.imm 1)),
   .vg (.alu .adc .rcx (.imm 0))]

/-- aws-lc's `open_avx2_tail_256_rounds_and_x1hash`. -/
def tail256RoundsAndX1hash : List Instr :=
  PolyHashAd.addAt (m .rbx 0) ++
  polyMulx ++
  [.lea .rbx (m .rbx 16)]

/-- aws-lc's `open_avx2_tail_256_rounds`. -/
def tail256Rounds : List Instr :=
  [v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 12),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 4),
   .inc .r8,
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 64),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .psrld .l256 .xmm3 .xmm5 20),
   v (.vshift .pslld .l256 .xmm5 .xmm5 12),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   .vbinSym .vpshufb .l256 .xmm13 .xmm13 (k 32),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vshift .pslld .l256 .xmm3 .xmm5 7),
   v (.vshift .psrld .l256 .xmm5 .xmm5 25),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm3),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 4),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 8),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 12),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 64),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .psrld .l256 .xmm3 .xmm6 20),
   v (.vshift .pslld .l256 .xmm6 .xmm6 12),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   .vbinSym .vpshufb .l256 .xmm14 .xmm14 (k 32),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vshift .pslld .l256 .xmm3 .xmm6 7),
   v (.vshift .psrld .l256 .xmm6 .xmm6 25),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm3),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 4),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 8),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 12)]

/-- aws-lc's `open_avx2_tail_256_rounds+1`. -/
def tail256Rounds_1 : List Instr :=
  [.vg (.alu .cmp .r8 (.imm 10))]

/-- aws-lc's `open_avx2_tail_256_rounds+2`. -/
def tail256Rounds_2 : List Instr :=
  [.vg (.mov .r8 (.reg .rbx)),
   .vg (.shift .shl .rcx 4),
   .vg (.mov .rbx (.reg .rsi)),
   .vg (.mov .rsi (.reg .r8)),
   .vg (.alu .sub .rsi (.reg .rcx))]

/-- aws-lc's `open_avx2_tail_256_hash`. -/
def tail256Hash : List Instr :=
  [.vg (.alu .add .rcx (.imm 16)),
   .vg (.alu .cmp .rcx (.reg .rbx))]

/-- aws-lc's `open_avx2_tail_256_hash+1`. -/
def tail256Hash_1 : List Instr :=
  PolyHashAd.addAt (m .r8 0) ++
  polyMulx ++
  [.lea .r8 (m .r8 16)]

/-- aws-lc's `open_avx2_tail_256_done`. -/
def tail256Done : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm1 .xmm1 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm5 .xmm5 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm9 .xmm9 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm13 .xmm13 (m .rbp 192)),
   .vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm4 .xmm4 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm8 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   v (.vperm2i128 .xmm3 .xmm5 .xmm1 2),
   v (.vperm2i128 .xmm5 .xmm5 .xmm1 19),
   v (.vperm2i128 .xmm1 .xmm13 .xmm9 2),
   v (.vperm2i128 .xmm9 .xmm13 .xmm9 19),
   .vg (.vbinLoad .vpxor .l256 .xmm3 .xmm3 (m .rsi 0)),
   .vg (.vbinLoad .vpxor .l256 .xmm1 .xmm1 (m .rsi 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm5 .xmm5 (m .rsi 64)),
   .vg (.vbinLoad .vpxor .l256 .xmm9 .xmm9 (m .rsi 96)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm3),
   .vg (.vmovdquStore .l256 (m .rdi 32) .xmm1),
   .vg (.vmovdquStore .l256 (m .rdi 64) .xmm5),
   .vg (.vmovdquStore .l256 (m .rdi 96) .xmm9),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 2),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 2),
   v (.vperm2i128 .xmm12 .xmm12 .xmm8 19),
   v (.vmovdqa .l256 .xmm8 .xmm3),
   .lea .rsi (m .rsi 128),
   .lea .rdi (m .rdi 128),
   .vg (.alu .sub .rbx (.imm 128))]

/-- aws-lc's `open_avx2_main_loop_done+4`. -/
def mainLoopDone_4 : List Instr :=
  [.vmovdqaLoad .l256 .xmm0 (.sym (k 0)),
   .vmovdqaLoad .l256 .xmm4 (.op (m .rbp 64)),
   .vmovdqaLoad .l256 .xmm8 (.op (m .rbp 96)),
   .vmovdqaLoad .l256 .xmm12 (.sym (k 128)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   .vmovdqaStore .l256 (m .rbp 160) .xmm12,
   .vg (.alu .xor .r8 (.reg .r8)),
   .vg (.mov .rcx (.reg .rbx)),
   .vg (.alu .and .rcx (.imm (-16)))]

/-- aws-lc's `open_avx2_tail_128_rounds_and_x1hash`. -/
def tail128RoundsAndX1hash : List Instr :=
  PolyHashAd.addAt (mi .rsi .r8 0) ++
  PolyHashAd.mul

/-- aws-lc's `open_avx2_tail_128_rounds`. -/
def tail128Rounds : List Instr :=
  [.vg (.alu .add .r8 (.imm 16)),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 12),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 4),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 64),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .psrld .l256 .xmm3 .xmm4 20),
   v (.vshift .pslld .l256 .xmm4 .xmm4 12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   .vbinSym .vpshufb .l256 .xmm12 .xmm12 (k 32),
   v (.vbin .vpaddd .l256 .xmm8 .xmm8 .xmm12),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   v (.vshift .pslld .l256 .xmm3 .xmm4 7),
   v (.vshift .psrld .l256 .xmm4 .xmm4 25),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm3),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 4),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 8),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 12)]

/-- aws-lc's `open_avx2_tail_128_rounds+1`. -/
def tail128Rounds_1 : List Instr :=
  [.vg (.alu .cmp .r8 (.imm 160))]

/-- aws-lc's `open_avx2_tail_128_rounds+2`. -/
def tail128Rounds_2 : List Instr :=
  [.vbinSym .vpaddd .l256 .xmm0 .xmm0 (k 0),
   .vg (.vbinLoad .vpaddd .l256 .xmm4 .xmm4 (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm8 (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 .xmm12 .xmm12 (m .rbp 160)),
   v (.vperm2i128 .xmm3 .xmm4 .xmm0 19),
   v (.vperm2i128 .xmm0 .xmm4 .xmm0 2),
   v (.vperm2i128 .xmm4 .xmm12 .xmm8 2),
   v (.vperm2i128 .xmm12 .xmm12 .xmm8 19),
   v (.vmovdqa .l256 .xmm8 .xmm3)]

/-- aws-lc's `open_avx2_tail_128_xor`. -/
def tail128Xor : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 32))]

/-- aws-lc's `open_avx2_tail_128_xor+1`. -/
def tail128Xor_1 : List Instr :=
  [.vg (.alu .sub .rbx (.imm 32)),
   .vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 0)),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm0),
   .lea .rsi (m .rsi 32),
   .lea .rdi (m .rdi 32),
   v (.vmovdqa .l256 .xmm0 .xmm4),
   v (.vmovdqa .l256 .xmm4 .xmm8),
   v (.vmovdqa .l256 .xmm8 .xmm12)]

/-- aws-lc's `open_avx2_tail_32_xor`. -/
def tail32Xor : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 16)),
   v (.vmovdqa .l128 .xmm1 .xmm0)]

/-- aws-lc's `open_avx2_tail_32_xor+1`. -/
def tail32Xor_1 : List Instr :=
  [.vg (.alu .sub .rbx (.imm 16)),
   .vg (.vbinLoad .vpxor .l128 .xmm1 .xmm0 (m .rsi 0)),
   .vg (.vmovdquStore .l128 (m .rdi 0) .xmm1),
   .lea .rsi (m .rsi 16),
   .lea .rdi (m .rdi 16),
   v (.vperm2i128 .xmm0 .xmm0 .xmm0 17),
   v (.vmovdqa .l128 .xmm1 .xmm0)]

/-- aws-lc's `open_avx2_exit`. -/
def exit : List Instr :=
  [v .vzeroupper]

/-- aws-lc's `open_sse_tail_16`. -/
def tail16 : List Instr :=
  [.vg (.alu .test .rbx (.reg .rbx))]

/-- aws-lc's `open_sse_tail_16+1`. -/
def tail16_1 : List Instr :=
  [x (.bin .pxor .xmm3 .xmm3),
   .lea .rsi (mi .rsi .rbx (-1)),
   .vg (.mov .r8 (.reg .rbx))]

/-- aws-lc's `open_sse_tail_16_compose`. -/
def tail16Compose : List Instr :=
  [x (.shift .pslldq .xmm3 1),
   .pinsrb .xmm3 (m .rsi 0) 0,
   .vg (.alu .sub .rsi (.imm 1)),
   .vg (.alu .sub .r8 (.imm 1))]

/-- aws-lc's `open_sse_tail_16_compose+1`. -/
def tail16Compose_1 : List Instr :=
  [.vg (.movqR .r13 .xmm3),
   .pextrq .r14 .xmm3 1,
   x (.bin .pxor .xmm3 .xmm1)]

/-- aws-lc's `open_sse_tail_16_extract`. -/
def tail16Extract : List Instr :=
  [.pextrb (m .rdi 0) .xmm3 0,
   x (.shift .psrldq .xmm3 1),
   .vg (.alu .add .rdi (.imm 1)),
   .vg (.alu .sub .rbx (.imm 1))]

/-- aws-lc's `open_sse_tail_16_extract+1`. -/
def tail16Extract_1 : List Instr :=
  PolyHashAd.addTail ++
  PolyHashAd.mul

/-- aws-lc's `open_sse_finalize`. -/
def finalize : List Instr :=
  PolyHashAd.addAt (m .rbp 32) ++
  PolyHashAd.mul ++
  [.vg (.mov .r13 (.reg .r10)),
   .vg (.mov .r14 (.reg .r11)),
   .vg (.mov .r15 (.reg .r12)),
   .vg (.alu .sub .r10 (.imm (-5))),
   .vg (.alu .sbb .r11 (.imm (-1))),
   .vg (.alu .sbb .r12 (.imm 3)),
   .vg (.cmov .b .r10 (.reg .r13)),
   .vg (.cmov .b .r11 (.reg .r14)),
   .vg (.cmov .b .r12 (.reg .r15)),
   .vg (.alu .add .r10 (.mem (m .rbp 16))),
   .vg (.alu .adc .r11 (.mem (m .rbp 24)))]

/-- rind's epilogue: aws-lc's, but returning the tag in `rax` and `rdx`. -/
def epilogue : List Instr :=
  [.vg (.mov .rax (.reg .r10)),
   .vg (.mov .rdx (.reg .r11)),
   .aluRsp .add 320,
   .pop .r15,
   .pop .r14,
   .pop .r13,
   .pop .r12,
   .pop .rbx,
   .pop .rbp]

end OpenAvx2

/-- The AVX2 half of aws-lc's `chacha20_poly1305_open`, but for its `ret`. -/
def openAvx2 : Prog isa :=
  open OpenAvx2 in
  seqs
    [.block prologue,
    .block begin,
    .block cmpq320Rbx,
    .ite (.be) -- open_avx2_320
      (seqs
         [.block cmpq192Rbx,
         .ite (.be) -- open_avx2_192
           (seqs
              [.block upTo192,
              .loop
                (.block upTo192Rounds)
                (.vg .ne),
              .block upTo192Rounds_1])
           (seqs
              [.block upTo320,
              .loop
                (.block upTo320Rounds)
                (.vg .ne),
              .block upTo320Rounds_1]),
         seqs
           [.block short,
           PolyHashAd.prog],
         seqs
           [.block shortHashAndXorLoop,
           .ite (.vg .b)
             (.block [])
             (.loop
                (seqs
                   [.block shortHashAndXorLoop_1,
                   .block shortHashAndXorLoop])
                (.vg .ae))],
         .block shortTail32,
         .ite (.vg .b)
           (.block [])
           (.block shortTail32_1),
         .block shortTail32Exit])
      (seqs
         [.block begin_2,
         .loop
           (.block initRounds)
           (.vg .ne),
         seqs
           [.block initRounds_1,
           PolyHashAd.prog,
           .block initRoundsAfterAd_1],
         .loop
           (.block initHash)
           (.vg .ne),
         .block initHash_1,
         seqs
           [.block mainLoop,
           .ite (.vg .b)
             (.block [])
             (.loop -- open_avx2_main_loop
                (seqs
                   [.block mainLoop_1,
                   .loop -- open_avx2_main_loop_rounds
                     (.block mainLoopRounds)
                     (.vg .ne),
                   .block mainLoopRounds_1,
                   .block mainLoop])
                (.vg .ae))],
         .block mainLoopDone,
         .ite (.vg .e)
           (.block [])
           (seqs
              [.block mainLoopDone_1,
              .ite (.a)
                (seqs
                   [.block tail512,
                   .loop -- open_avx2_tail_512_rounds_and_x1hash
                     (seqs
                        [.block cmpq4Rcx,
                        .ite (.ge)
                          (.block [])
                          (.block tail512RoundsAndX2hash),
                        .block tail512RoundsAndX1hash,
                        .block tail512RoundsAndX1hash_1])
                     (.vg .ne),
                   .block tail512RoundsAndX1hash_2,
                   seqs
                     [.block tail512Hash,
                     .ite (.vg .e)
                       (.block [])
                       (.loop
                          (seqs
                             [.block tail512Hash_1,
                             .block tail512Hash])
                          (.vg .ne))],
                   .block tail512Done])
                (seqs
                   [.block mainLoopDone_2,
                   .ite (.a)
                     (seqs
                        [.block tail384,
                        .loop -- open_avx2_tail_384_rounds_and_x1hash
                          (seqs
                             [.block cmpqRcxR8,
                             .ite (.vg .ae)
                               (.block [])
                               (.block tail384RoundsAndX2hash),
                             .block tail384RoundsAndX1hash,
                             .block tail384RoundsAndX1hash_1])
                          (.vg .ne),
                        .block tail384RoundsAndX1hash_2,
                        seqs
                          [.block tail384Hash,
                          .ite (.g)
                            (.block [])
                            (.loop
                               (seqs
                                  [.block tail384Hash_1,
                                  .block tail384Hash])
                               (.le))],
                        .block tail384Done])
                     (seqs
                        [.block mainLoopDone_3,
                        .ite (.a)
                          (seqs
                             [.block tail256,
                             .block cmpq1RcxAdcq0Rcx,
                             .loop -- open_avx2_tail_256_rounds
                               (seqs
                                  [.block cmpqRcxR8,
                                  .ite (.vg .ae)
                                    (.block [])
                                    (.block tail256RoundsAndX1hash),
                                  .block tail256Rounds,
                                  .block tail256Rounds_1])
                               (.vg .ne),
                             .block tail256Rounds_2,
                             seqs
                               [.block tail256Hash,
                               .ite (.g)
                                 (.block [])
                                 (.loop
                                    (seqs
                                       [.block tail256Hash_1,
                                       .block tail256Hash])
                                    (.le))],
                             .block tail256Done])
                          (seqs
                             [.block mainLoopDone_4,
                             .loop -- open_avx2_tail_128_rounds
                               (seqs
                                  [.block cmpqRcxR8,
                                  .ite (.vg .ae)
                                    (.block [])
                                    (.block tail128RoundsAndX1hash),
                                  .block tail128Rounds,
                                  .block tail128Rounds_1])
                               (.vg .ne),
                             .block tail128Rounds_2])])]),
              seqs
                [.block tail128Xor,
                .ite (.vg .b)
                  (.block [])
                  (.loop
                     (seqs
                        [.block tail128Xor_1,
                        .block tail128Xor])
                     (.vg .ae))],
              .block tail32Xor,
              .ite (.vg .b)
                (.block [])
                (.block tail32Xor_1),
              .block exit])]),
    seqs
      [.block tail16,
      .ite (.vg .e)
        (.block [])
        (seqs
           [.block tail16_1,
           .loop
             (.block tail16Compose)
             (.vg .ne),
           .block tail16Compose_1,
           .loop
             (.block tail16Extract)
             (.vg .ne),
           .block tail16Extract_1]),
      .block finalize,
      .block epilogue]]

namespace SealSse

/-- rind's prologue: aws-lc's entry, but for saving `r9`, adding `extra_in`'s length, and testing `ia32cap`. -/
def prologue : List Instr :=
  [.push .rbp,
   .push .rbx,
   .push .r12,
   .push .r13,
   .push .r14,
   .push .r15,
   .aluRsp .sub 320,
   .lea .rbp (m .rsp 32),
   .vg (.alu .and .rbp (.imm (-32))),
   .vg (.mov .rbx (.reg .rdx)),
   .vg (.store (m .rbp 32) .r8),
   .vg (.store (m .rbp 40) .rbx)]

/-- aws-lc's `entry+1`. -/
def entry_1 : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 128))]

/-- aws-lc's `seal_sse_128`. -/
def upTo128 : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   x (.bin .movdqa .xmm1 .xmm0),
   x (.bin .movdqa .xmm2 .xmm0),
   .vg (.movdquLoad .xmm4 (m .r9 0)),
   x (.bin .movdqa .xmm5 .xmm4),
   x (.bin .movdqa .xmm6 .xmm4),
   .vg (.movdquLoad .xmm8 (m .r9 16)),
   x (.bin .movdqa .xmm9 .xmm8),
   x (.bin .movdqa .xmm10 .xmm8),
   .vg (.movdquLoad .xmm14 (m .r9 32)),
   x (.bin .movdqa .xmm12 .xmm14),
   .xload .paddd .xmm12 (.sym (k 112)),
   x (.bin .movdqa .xmm13 .xmm12),
   .xload .paddd .xmm13 (.sym (k 112)),
   x (.bin .movdqa .xmm7 .xmm4),
   x (.bin .movdqa .xmm11 .xmm8),
   x (.bin .movdqa .xmm15 .xmm12),
   .vg (.mov .r10 (.imm 10))]

/-- aws-lc's `seal_sse_128_rounds`. -/
def upTo128Rounds : List Instr :=
  [x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm3),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm3),
   x (.palignr .xmm5 .xmm5 4),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 12),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 64)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm6 20),
   x (.bin .pxor .xmm6 .xmm3),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 32)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm6 25),
   x (.bin .pxor .xmm6 .xmm3),
   x (.palignr .xmm6 .xmm6 4),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 12),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm3),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm3),
   x (.palignr .xmm5 .xmm5 12),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 4),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 64)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm6 20),
   x (.bin .pxor .xmm6 .xmm3),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 32)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm6 25),
   x (.bin .pxor .xmm6 .xmm3),
   x (.palignr .xmm6 .xmm6 12),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 4),
   .dec .r10]

/-- aws-lc's `seal_sse_128_rounds+1`. -/
def upTo128Rounds_1 : List Instr :=
  [.xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm1 (.sym (k 0)),
   .xload .paddd .xmm2 (.sym (k 0)),
   x (.bin .paddd .xmm4 .xmm7),
   x (.bin .paddd .xmm5 .xmm7),
   x (.bin .paddd .xmm6 .xmm7),
   x (.bin .paddd .xmm8 .xmm11),
   x (.bin .paddd .xmm9 .xmm11),
   x (.bin .paddd .xmm12 .xmm15),
   .xload .paddd .xmm15 (.sym (k 112)),
   x (.bin .paddd .xmm13 .xmm15),
   .xload .pand .xmm2 (.sym (k 160)),
   .movdqaStore (m .rbp 0) .xmm2,
   .movdqaStore (m .rbp 16) .xmm6,
   .vg (.mov .r8 (.reg .r8))]

/-- aws-lc's `entry+2`. -/
def entry_2 : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   .vg (.movdquLoad .xmm4 (m .r9 0)),
   .vg (.movdquLoad .xmm8 (m .r9 16)),
   .vg (.movdquLoad .xmm12 (m .r9 32)),
   x (.bin .movdqa .xmm1 .xmm0),
   x (.bin .movdqa .xmm2 .xmm0),
   x (.bin .movdqa .xmm3 .xmm0),
   x (.bin .movdqa .xmm5 .xmm4),
   x (.bin .movdqa .xmm6 .xmm4),
   x (.bin .movdqa .xmm7 .xmm4),
   x (.bin .movdqa .xmm9 .xmm8),
   x (.bin .movdqa .xmm10 .xmm8),
   x (.bin .movdqa .xmm11 .xmm8),
   x (.bin .movdqa .xmm15 .xmm12),
   .xload .paddd .xmm12 (.sym (k 112)),
   x (.bin .movdqa .xmm14 .xmm12),
   .xload .paddd .xmm12 (.sym (k 112)),
   x (.bin .movdqa .xmm13 .xmm12),
   .xload .paddd .xmm12 (.sym (k 112)),
   .movdqaStore (m .rbp 48) .xmm4,
   .movdqaStore (m .rbp 64) .xmm8,
   .movdqaStore (m .rbp 96) .xmm12,
   .movdqaStore (m .rbp 112) .xmm13,
   .movdqaStore (m .rbp 128) .xmm14,
   .movdqaStore (m .rbp 144) .xmm15,
   .vg (.mov .r10 (.imm 10))]

/-- aws-lc's `seal_sse_init_rounds`. -/
def initRounds : List Instr :=
  [.movdqaStore (m .rbp 80) .xmm8,
   .xload .movdqa .xmm8 (.sym (k 64)),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm15 .xmm3),
   x (.bin .pxor .xmm14 .xmm2),
   x (.bin .pxor .xmm13 .xmm1),
   x (.bin .pxor .xmm12 .xmm0),
   x (.bin .pshufb .xmm15 .xmm8),
   x (.bin .pshufb .xmm14 .xmm8),
   x (.bin .pshufb .xmm13 .xmm8),
   x (.bin .pshufb .xmm12 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaStore (m .rbp 80) .xmm8,
   x (.bin .movdqa .xmm8 .xmm7),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm7 12),
   x (.bin .pxor .xmm7 .xmm8),
   x (.bin .movdqa .xmm8 .xmm6),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm6 12),
   x (.bin .pxor .xmm6 .xmm8),
   x (.bin .movdqa .xmm8 .xmm5),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm5 12),
   x (.bin .pxor .xmm5 .xmm8),
   x (.bin .movdqa .xmm8 .xmm4),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm4 12),
   x (.bin .pxor .xmm4 .xmm8),
   .xload .movdqa .xmm8 (.sym (k 32)),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm15 .xmm3),
   x (.bin .pxor .xmm14 .xmm2),
   x (.bin .pxor .xmm13 .xmm1),
   x (.bin .pxor .xmm12 .xmm0),
   x (.bin .pshufb .xmm15 .xmm8),
   x (.bin .pshufb .xmm14 .xmm8),
   x (.bin .pshufb .xmm13 .xmm8),
   x (.bin .pshufb .xmm12 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaStore (m .rbp 80) .xmm8,
   x (.bin .movdqa .xmm8 .xmm7),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm7 7),
   x (.bin .pxor .xmm7 .xmm8),
   x (.bin .movdqa .xmm8 .xmm6),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm6 7),
   x (.bin .pxor .xmm6 .xmm8),
   x (.bin .movdqa .xmm8 .xmm5),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm5 7),
   x (.bin .pxor .xmm5 .xmm8),
   x (.bin .movdqa .xmm8 .xmm4),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm4 7),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.palignr .xmm7 .xmm7 4),
   x (.palignr .xmm11 .xmm11 8),
   x (.palignr .xmm15 .xmm15 12),
   x (.palignr .xmm6 .xmm6 4),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 12),
   x (.palignr .xmm5 .xmm5 4),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 12),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   .movdqaStore (m .rbp 80) .xmm8,
   .xload .movdqa .xmm8 (.sym (k 64)),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm15 .xmm3),
   x (.bin .pxor .xmm14 .xmm2),
   x (.bin .pxor .xmm13 .xmm1),
   x (.bin .pxor .xmm12 .xmm0),
   x (.bin .pshufb .xmm15 .xmm8),
   x (.bin .pshufb .xmm14 .xmm8),
   x (.bin .pshufb .xmm13 .xmm8),
   x (.bin .pshufb .xmm12 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaStore (m .rbp 80) .xmm8,
   x (.bin .movdqa .xmm8 .xmm7),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm7 12),
   x (.bin .pxor .xmm7 .xmm8),
   x (.bin .movdqa .xmm8 .xmm6),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm6 12),
   x (.bin .pxor .xmm6 .xmm8),
   x (.bin .movdqa .xmm8 .xmm5),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm5 12),
   x (.bin .pxor .xmm5 .xmm8),
   x (.bin .movdqa .xmm8 .xmm4),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm4 12),
   x (.bin .pxor .xmm4 .xmm8),
   .xload .movdqa .xmm8 (.sym (k 32)),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm15 .xmm3),
   x (.bin .pxor .xmm14 .xmm2),
   x (.bin .pxor .xmm13 .xmm1),
   x (.bin .pxor .xmm12 .xmm0),
   x (.bin .pshufb .xmm15 .xmm8),
   x (.bin .pshufb .xmm14 .xmm8),
   x (.bin .pshufb .xmm13 .xmm8),
   x (.bin .pshufb .xmm12 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaStore (m .rbp 80) .xmm8,
   x (.bin .movdqa .xmm8 .xmm7),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm7 7),
   x (.bin .pxor .xmm7 .xmm8),
   x (.bin .movdqa .xmm8 .xmm6),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm6 7),
   x (.bin .pxor .xmm6 .xmm8),
   x (.bin .movdqa .xmm8 .xmm5),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm5 7),
   x (.bin .pxor .xmm5 .xmm8),
   x (.bin .movdqa .xmm8 .xmm4),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm4 7),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.palignr .xmm7 .xmm7 12),
   x (.palignr .xmm11 .xmm11 8),
   x (.palignr .xmm15 .xmm15 4),
   x (.palignr .xmm6 .xmm6 12),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 4),
   x (.palignr .xmm5 .xmm5 12),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 4),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4),
   .dec .r10]

/-- aws-lc's `seal_sse_init_rounds+1`. -/
def initRounds_1 : List Instr :=
  [.xload .paddd .xmm3 (.sym (k 0)),
   .xload .paddd .xmm7 (.op (m .rbp 48)),
   .xload .paddd .xmm11 (.op (m .rbp 64)),
   .xload .paddd .xmm15 (.op (m .rbp 144)),
   .xload .paddd .xmm2 (.sym (k 0)),
   .xload .paddd .xmm6 (.op (m .rbp 48)),
   .xload .paddd .xmm10 (.op (m .rbp 64)),
   .xload .paddd .xmm14 (.op (m .rbp 128)),
   .xload .paddd .xmm1 (.sym (k 0)),
   .xload .paddd .xmm5 (.op (m .rbp 48)),
   .xload .paddd .xmm9 (.op (m .rbp 64)),
   .xload .paddd .xmm13 (.op (m .rbp 112)),
   .xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm4 (.op (m .rbp 48)),
   .xload .paddd .xmm8 (.op (m .rbp 64)),
   .xload .paddd .xmm12 (.op (m .rbp 96)),
   .xload .pand .xmm3 (.sym (k 160)),
   .movdqaStore (m .rbp 0) .xmm3,
   .movdqaStore (m .rbp 16) .xmm7,
   .vg (.mov .r8 (.reg .r8))]

/-- aws-lc's `seal_sse_init_rounds+1, after the call`. -/
def initRoundsAfterAd_1 : List Instr :=
  [.vg (.movdquLoad .xmm3 (m .rsi 0)),
   .vg (.movdquLoad .xmm7 (m .rsi 16)),
   .vg (.movdquLoad .xmm11 (m .rsi 32)),
   .vg (.movdquLoad .xmm15 (m .rsi 48)),
   x (.bin .pxor .xmm2 .xmm3),
   x (.bin .pxor .xmm6 .xmm7),
   x (.bin .pxor .xmm10 .xmm11),
   x (.bin .pxor .xmm15 .xmm14),
   .vg (.movdquStore (m .rdi 0) .xmm2),
   .vg (.movdquStore (m .rdi 16) .xmm6),
   .vg (.movdquStore (m .rdi 32) .xmm10),
   .vg (.movdquStore (m .rdi 48) .xmm15),
   .vg (.movdquLoad .xmm3 (m .rsi 64)),
   .vg (.movdquLoad .xmm7 (m .rsi 80)),
   .vg (.movdquLoad .xmm11 (m .rsi 96)),
   .vg (.movdquLoad .xmm15 (m .rsi 112)),
   x (.bin .pxor .xmm1 .xmm3),
   x (.bin .pxor .xmm5 .xmm7),
   x (.bin .pxor .xmm9 .xmm11),
   x (.bin .pxor .xmm15 .xmm13),
   .vg (.movdquStore (m .rdi 64) .xmm1),
   .vg (.movdquStore (m .rdi 80) .xmm5),
   .vg (.movdquStore (m .rdi 96) .xmm9),
   .vg (.movdquStore (m .rdi 112) .xmm15),
   .vg (.alu .cmp .rbx (.imm 192))]

/-- aws-lc's `seal_sse_main_init`. -/
def mainInit : List Instr :=
  [.vg (.movdquLoad .xmm3 (m .rsi 128)),
   .vg (.movdquLoad .xmm7 (m .rsi 144)),
   .vg (.movdquLoad .xmm11 (m .rsi 160)),
   .vg (.movdquLoad .xmm15 (m .rsi 176)),
   x (.bin .pxor .xmm0 .xmm3),
   x (.bin .pxor .xmm4 .xmm7),
   x (.bin .pxor .xmm8 .xmm11),
   x (.bin .pxor .xmm15 .xmm12),
   .vg (.movdquStore (m .rdi 128) .xmm0),
   .vg (.movdquStore (m .rdi 144) .xmm4),
   .vg (.movdquStore (m .rdi 160) .xmm8),
   .vg (.movdquStore (m .rdi 176) .xmm15),
   .vg (.mov .rcx (.imm 192)),
   .vg (.alu .sub .rbx (.imm 192)),
   .lea .rsi (m .rsi 192),
   .vg (.mov .rcx (.imm 2)),
   .vg (.mov .r8 (.imm 8))]

/-- aws-lc's `seal_sse_main_init+2`. -/
def mainInit_2 : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 192))]

/-- aws-lc's `seal_sse_main_loop`. -/
def mainLoop : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   .movdqaLoad .xmm4 (m .rbp 48),
   .movdqaLoad .xmm8 (m .rbp 64),
   x (.bin .movdqa .xmm1 .xmm0),
   x (.bin .movdqa .xmm5 .xmm4),
   x (.bin .movdqa .xmm9 .xmm8),
   x (.bin .movdqa .xmm2 .xmm0),
   x (.bin .movdqa .xmm6 .xmm4),
   x (.bin .movdqa .xmm10 .xmm8),
   x (.bin .movdqa .xmm3 .xmm0),
   x (.bin .movdqa .xmm7 .xmm4),
   x (.bin .movdqa .xmm11 .xmm8),
   .movdqaLoad .xmm15 (m .rbp 96),
   .xload .paddd .xmm15 (.sym (k 112)),
   x (.bin .movdqa .xmm14 .xmm15),
   .xload .paddd .xmm14 (.sym (k 112)),
   x (.bin .movdqa .xmm13 .xmm14),
   .xload .paddd .xmm13 (.sym (k 112)),
   x (.bin .movdqa .xmm12 .xmm13),
   .xload .paddd .xmm12 (.sym (k 112)),
   .movdqaStore (m .rbp 96) .xmm12,
   .movdqaStore (m .rbp 112) .xmm13,
   .movdqaStore (m .rbp 128) .xmm14,
   .movdqaStore (m .rbp 144) .xmm15]


def align32 : List Instr :=
  [.align 32]

/-- aws-lc's `seal_sse_main_rounds`. -/
def mainRounds : List Instr :=
  [.movdqaStore (m .rbp 80) .xmm8,
   .xload .movdqa .xmm8 (.sym (k 64)),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm15 .xmm3),
   x (.bin .pxor .xmm14 .xmm2),
   x (.bin .pxor .xmm13 .xmm1),
   x (.bin .pxor .xmm12 .xmm0),
   x (.bin .pshufb .xmm15 .xmm8),
   x (.bin .pshufb .xmm14 .xmm8),
   x (.bin .pshufb .xmm13 .xmm8),
   x (.bin .pshufb .xmm12 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm7 .xmm11)] ++
  PolyHashAd.addAt (m .rdi 0) ++
  [x (.bin .pxor .xmm6 .xmm10),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaStore (m .rbp 80) .xmm8,
   x (.bin .movdqa .xmm8 .xmm7),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm7 12),
   x (.bin .pxor .xmm7 .xmm8),
   x (.bin .movdqa .xmm8 .xmm6),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm6 12),
   x (.bin .pxor .xmm6 .xmm8),
   x (.bin .movdqa .xmm8 .xmm5),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm5 12),
   x (.bin .pxor .xmm5 .xmm8),
   x (.bin .movdqa .xmm8 .xmm4),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm4 12),
   x (.bin .pxor .xmm4 .xmm8),
   .vg (.mov .rax (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rax)),
   .vg (.mul .r10),
   .vg (.mov .r13 (.reg .rax)),
   .vg (.mov .r14 (.reg .rdx)),
   .vg (.mov .rax (.mem (m .rbp 0))),
   .vg (.mul .r11),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   .xload .movdqa .xmm8 (.sym (k 32)),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm15 .xmm3),
   x (.bin .pxor .xmm14 .xmm2),
   x (.bin .pxor .xmm13 .xmm1),
   x (.bin .pxor .xmm12 .xmm0),
   x (.bin .pshufb .xmm15 .xmm8),
   x (.bin .pshufb .xmm14 .xmm8),
   x (.bin .pshufb .xmm13 .xmm8),
   x (.bin .pshufb .xmm12 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .pxor .xmm6 .xmm10),
   .vg (.mov .rax (.mem (m .rbp 8))),
   .vg (.mov .r9 (.reg .rax)),
   .vg (.mul .r10),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.mov .r10 (.reg .rdx)),
   .vg (.mov .rax (.mem (m .rbp 8))),
   .vg (.mul .r11),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .rdx (.imm 0)),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaStore (m .rbp 80) .xmm8,
   x (.bin .movdqa .xmm8 .xmm7),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm7 7),
   x (.bin .pxor .xmm7 .xmm8),
   x (.bin .movdqa .xmm8 .xmm6),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm6 7),
   x (.bin .pxor .xmm6 .xmm8),
   x (.bin .movdqa .xmm8 .xmm5),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm5 7),
   x (.bin .pxor .xmm5 .xmm8),
   x (.bin .movdqa .xmm8 .xmm4),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm4 7),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   .vg (.imul .r9 .r12),
   .vg (.alu .add .r15 (.reg .r10)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   x (.palignr .xmm7 .xmm7 4),
   x (.palignr .xmm11 .xmm11 8),
   x (.palignr .xmm15 .xmm15 12),
   x (.palignr .xmm6 .xmm6 4),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 12),
   x (.palignr .xmm5 .xmm5 4),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 12),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   .movdqaStore (m .rbp 80) .xmm8,
   .xload .movdqa .xmm8 (.sym (k 64)),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm15 .xmm3),
   x (.bin .pxor .xmm14 .xmm2),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0)),
   x (.bin .pxor .xmm13 .xmm1),
   x (.bin .pxor .xmm12 .xmm0),
   x (.bin .pshufb .xmm15 .xmm8),
   x (.bin .pshufb .xmm14 .xmm8),
   x (.bin .pshufb .xmm13 .xmm8),
   x (.bin .pshufb .xmm12 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaStore (m .rbp 80) .xmm8,
   x (.bin .movdqa .xmm8 .xmm7),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm7 12),
   x (.bin .pxor .xmm7 .xmm8),
   x (.bin .movdqa .xmm8 .xmm6),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm6 12),
   x (.bin .pxor .xmm6 .xmm8),
   x (.bin .movdqa .xmm8 .xmm5),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm5 12),
   x (.bin .pxor .xmm5 .xmm8),
   x (.bin .movdqa .xmm8 .xmm4),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm4 12),
   x (.bin .pxor .xmm4 .xmm8),
   .xload .movdqa .xmm8 (.sym (k 32)),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm15 .xmm3),
   x (.bin .pxor .xmm14 .xmm2),
   x (.bin .pxor .xmm13 .xmm1),
   x (.bin .pxor .xmm12 .xmm0),
   x (.bin .pshufb .xmm15 .xmm8),
   x (.bin .pshufb .xmm14 .xmm8),
   x (.bin .pshufb .xmm13 .xmm8),
   x (.bin .pshufb .xmm12 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaStore (m .rbp 80) .xmm8,
   x (.bin .movdqa .xmm8 .xmm7),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm7 7),
   x (.bin .pxor .xmm7 .xmm8),
   x (.bin .movdqa .xmm8 .xmm6),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm6 7),
   x (.bin .pxor .xmm6 .xmm8),
   x (.bin .movdqa .xmm8 .xmm5),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm5 7),
   x (.bin .pxor .xmm5 .xmm8),
   x (.bin .movdqa .xmm8 .xmm4),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm4 7),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.palignr .xmm7 .xmm7 12),
   x (.palignr .xmm11 .xmm11 8),
   x (.palignr .xmm15 .xmm15 4),
   x (.palignr .xmm6 .xmm6 12),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 4),
   x (.palignr .xmm5 .xmm5 12),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 4),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4),
   .lea .rdi (m .rdi 16),
   .dec .r8]

/-- aws-lc's `seal_sse_main_rounds+1`. -/
def mainRounds_1 : List Instr :=
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [.lea .rdi (m .rdi 16),
   .dec .rcx]

/-- aws-lc's `seal_sse_main_rounds+2`. -/
def mainRounds_2 : List Instr :=
  [.xload .paddd .xmm3 (.sym (k 0)),
   .xload .paddd .xmm7 (.op (m .rbp 48)),
   .xload .paddd .xmm11 (.op (m .rbp 64)),
   .xload .paddd .xmm15 (.op (m .rbp 144)),
   .xload .paddd .xmm2 (.sym (k 0)),
   .xload .paddd .xmm6 (.op (m .rbp 48)),
   .xload .paddd .xmm10 (.op (m .rbp 64)),
   .xload .paddd .xmm14 (.op (m .rbp 128)),
   .xload .paddd .xmm1 (.sym (k 0)),
   .xload .paddd .xmm5 (.op (m .rbp 48)),
   .xload .paddd .xmm9 (.op (m .rbp 64)),
   .xload .paddd .xmm13 (.op (m .rbp 112)),
   .xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm4 (.op (m .rbp 48)),
   .xload .paddd .xmm8 (.op (m .rbp 64)),
   .xload .paddd .xmm12 (.op (m .rbp 96)),
   .movdqaStore (m .rbp 80) .xmm14,
   .movdqaStore (m .rbp 80) .xmm14,
   .vg (.movdquLoad .xmm14 (m .rsi 0)),
   x (.bin .pxor .xmm14 .xmm3),
   .vg (.movdquStore (m .rdi 0) .xmm14),
   .vg (.movdquLoad .xmm14 (m .rsi 16)),
   x (.bin .pxor .xmm14 .xmm7),
   .vg (.movdquStore (m .rdi 16) .xmm14),
   .vg (.movdquLoad .xmm14 (m .rsi 32)),
   x (.bin .pxor .xmm14 .xmm11),
   .vg (.movdquStore (m .rdi 32) .xmm14),
   .vg (.movdquLoad .xmm14 (m .rsi 48)),
   x (.bin .pxor .xmm14 .xmm15),
   .vg (.movdquStore (m .rdi 48) .xmm14),
   .movdqaLoad .xmm14 (m .rbp 80),
   .vg (.movdquLoad .xmm3 (m .rsi 64)),
   .vg (.movdquLoad .xmm7 (m .rsi 80)),
   .vg (.movdquLoad .xmm11 (m .rsi 96)),
   .vg (.movdquLoad .xmm15 (m .rsi 112)),
   x (.bin .pxor .xmm2 .xmm3),
   x (.bin .pxor .xmm6 .xmm7),
   x (.bin .pxor .xmm10 .xmm11),
   x (.bin .pxor .xmm15 .xmm14),
   .vg (.movdquStore (m .rdi 64) .xmm2),
   .vg (.movdquStore (m .rdi 80) .xmm6),
   .vg (.movdquStore (m .rdi 96) .xmm10),
   .vg (.movdquStore (m .rdi 112) .xmm15),
   .vg (.movdquLoad .xmm3 (m .rsi 128)),
   .vg (.movdquLoad .xmm7 (m .rsi 144)),
   .vg (.movdquLoad .xmm11 (m .rsi 160)),
   .vg (.movdquLoad .xmm15 (m .rsi 176)),
   x (.bin .pxor .xmm1 .xmm3),
   x (.bin .pxor .xmm5 .xmm7),
   x (.bin .pxor .xmm9 .xmm11),
   x (.bin .pxor .xmm15 .xmm13),
   .vg (.movdquStore (m .rdi 128) .xmm1),
   .vg (.movdquStore (m .rdi 144) .xmm5),
   .vg (.movdquStore (m .rdi 160) .xmm9),
   .vg (.movdquStore (m .rdi 176) .xmm15),
   .vg (.alu .cmp .rbx (.imm 256))]

/-- aws-lc's `seal_sse_main_loop_xor`. -/
def mainLoopXor : List Instr :=
  [.vg (.movdquLoad .xmm3 (m .rsi 192)),
   .vg (.movdquLoad .xmm7 (m .rsi 208)),
   .vg (.movdquLoad .xmm11 (m .rsi 224)),
   .vg (.movdquLoad .xmm15 (m .rsi 240)),
   x (.bin .pxor .xmm0 .xmm3),
   x (.bin .pxor .xmm4 .xmm7),
   x (.bin .pxor .xmm8 .xmm11),
   x (.bin .pxor .xmm15 .xmm12),
   .vg (.movdquStore (m .rdi 192) .xmm0),
   .vg (.movdquStore (m .rdi 208) .xmm4),
   .vg (.movdquStore (m .rdi 224) .xmm8),
   .vg (.movdquStore (m .rdi 240) .xmm15),
   .lea .rsi (m .rsi 256),
   .vg (.alu .sub .rbx (.imm 256)),
   .vg (.mov .rcx (.imm 6)),
   .vg (.mov .r8 (.imm 4)),
   .vg (.alu .cmp .rbx (.imm 192))]


def cmpq192Rbx : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 192))]

/-- aws-lc's `seal_sse_main_rounds+3`. -/
def mainRounds_3 : List Instr :=
  [.vg (.mov .rcx (.imm 192)),
   .vg (.alu .sub .rbx (.imm 192)),
   .lea .rsi (m .rsi 192)]


def cmpq64Rbx : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 64))]

/-- aws-lc's `seal_sse_tail_64`. -/
def tail64 : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   .movdqaLoad .xmm4 (m .rbp 48),
   .movdqaLoad .xmm8 (m .rbp 64),
   .movdqaLoad .xmm12 (m .rbp 96),
   .xload .paddd .xmm12 (.sym (k 112)),
   .movdqaStore (m .rbp 96) .xmm12]


def testqRcxRcx : List Instr :=
  [.vg (.alu .test .rcx (.reg .rcx))]

/-- aws-lc's `seal_sse_tail_64_rounds_and_x2hash`. -/
def tail64RoundsAndX2hash : List Instr :=
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [.lea .rdi (m .rdi 16)]

/-- aws-lc's `seal_sse_tail_64_rounds_and_x1hash`. -/
def tail64RoundsAndX1hash : List Instr :=
  [x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4)] ++
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [.lea .rdi (m .rdi 16),
   .dec .rcx]

/-- aws-lc's `seal_sse_tail_64_rounds_and_x1hash+1`. -/
def tail64RoundsAndX1hash_1 : List Instr :=
  [.dec .r8]

/-- aws-lc's `seal_sse_tail_64_rounds_and_x1hash+2`. -/
def tail64RoundsAndX1hash_2 : List Instr :=
  [.xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm4 (.op (m .rbp 48)),
   .xload .paddd .xmm8 (.op (m .rbp 64)),
   .xload .paddd .xmm12 (.op (m .rbp 96))]


def xorlEcxEcx : List Instr :=
  [.vg (.alu32 .xor .rcx (.reg .rcx))]

/-- aws-lc's `seal_sse_main_init+1`. -/
def mainInit_1 : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 128))]

/-- aws-lc's `seal_sse_tail_128`. -/
def tail128 : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   .movdqaLoad .xmm4 (m .rbp 48),
   .movdqaLoad .xmm8 (m .rbp 64),
   x (.bin .movdqa .xmm1 .xmm0),
   x (.bin .movdqa .xmm5 .xmm4),
   x (.bin .movdqa .xmm9 .xmm8),
   .movdqaLoad .xmm13 (m .rbp 96),
   .xload .paddd .xmm13 (.sym (k 112)),
   x (.bin .movdqa .xmm12 .xmm13),
   .xload .paddd .xmm12 (.sym (k 112)),
   .movdqaStore (m .rbp 96) .xmm12,
   .movdqaStore (m .rbp 112) .xmm13]

/-- aws-lc's `seal_sse_tail_128_rounds_and_x2hash`. -/
def tail128RoundsAndX2hash : List Instr :=
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [.lea .rdi (m .rdi 16)]

/-- aws-lc's `seal_sse_tail_128_rounds_and_x1hash`. -/
def tail128RoundsAndX1hash : List Instr :=
  [x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm3),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm3),
   x (.palignr .xmm5 .xmm5 4),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 12)] ++
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm3),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm3),
   x (.palignr .xmm5 .xmm5 12),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 4),
   .lea .rdi (m .rdi 16),
   .dec .rcx]

/-- aws-lc's `seal_sse_tail_128_rounds_and_x1hash+1`. -/
def tail128RoundsAndX1hash_1 : List Instr :=
  [.dec .r8]

/-- aws-lc's `seal_sse_tail_128_rounds_and_x1hash+2`. -/
def tail128RoundsAndX1hash_2 : List Instr :=
  [.xload .paddd .xmm1 (.sym (k 0)),
   .xload .paddd .xmm5 (.op (m .rbp 48)),
   .xload .paddd .xmm9 (.op (m .rbp 64)),
   .xload .paddd .xmm13 (.op (m .rbp 112)),
   .xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm4 (.op (m .rbp 48)),
   .xload .paddd .xmm8 (.op (m .rbp 64)),
   .xload .paddd .xmm12 (.op (m .rbp 96)),
   .vg (.movdquLoad .xmm3 (m .rsi 0)),
   .vg (.movdquLoad .xmm7 (m .rsi 16)),
   .vg (.movdquLoad .xmm11 (m .rsi 32)),
   .vg (.movdquLoad .xmm15 (m .rsi 48)),
   x (.bin .pxor .xmm1 .xmm3),
   x (.bin .pxor .xmm5 .xmm7),
   x (.bin .pxor .xmm9 .xmm11),
   x (.bin .pxor .xmm15 .xmm13),
   .vg (.movdquStore (m .rdi 0) .xmm1),
   .vg (.movdquStore (m .rdi 16) .xmm5),
   .vg (.movdquStore (m .rdi 32) .xmm9),
   .vg (.movdquStore (m .rdi 48) .xmm15),
   .vg (.mov .rcx (.imm 64)),
   .vg (.alu .sub .rbx (.imm 64)),
   .lea .rsi (m .rsi 64)]

/-- aws-lc's `seal_sse_tail_192`. -/
def tail192 : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   .movdqaLoad .xmm4 (m .rbp 48),
   .movdqaLoad .xmm8 (m .rbp 64),
   x (.bin .movdqa .xmm1 .xmm0),
   x (.bin .movdqa .xmm5 .xmm4),
   x (.bin .movdqa .xmm9 .xmm8),
   x (.bin .movdqa .xmm2 .xmm0),
   x (.bin .movdqa .xmm6 .xmm4),
   x (.bin .movdqa .xmm10 .xmm8),
   .movdqaLoad .xmm14 (m .rbp 96),
   .xload .paddd .xmm14 (.sym (k 112)),
   x (.bin .movdqa .xmm13 .xmm14),
   .xload .paddd .xmm13 (.sym (k 112)),
   x (.bin .movdqa .xmm12 .xmm13),
   .xload .paddd .xmm12 (.sym (k 112)),
   .movdqaStore (m .rbp 96) .xmm12,
   .movdqaStore (m .rbp 112) .xmm13,
   .movdqaStore (m .rbp 128) .xmm14]

/-- aws-lc's `seal_sse_tail_192_rounds_and_x2hash`. -/
def tail192RoundsAndX2hash : List Instr :=
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [.lea .rdi (m .rdi 16)]

/-- aws-lc's `seal_sse_tail_192_rounds_and_x1hash`. -/
def tail192RoundsAndX1hash : List Instr :=
  [x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm3),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm3),
   x (.palignr .xmm5 .xmm5 4),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 12),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 64)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm6 20),
   x (.bin .pxor .xmm6 .xmm3),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 32)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm6 25),
   x (.bin .pxor .xmm6 .xmm3),
   x (.palignr .xmm6 .xmm6 4),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 12)] ++
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm3),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm3),
   x (.palignr .xmm5 .xmm5 12),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 4),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 64)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm6 20),
   x (.bin .pxor .xmm6 .xmm3),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 32)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm6 25),
   x (.bin .pxor .xmm6 .xmm3),
   x (.palignr .xmm6 .xmm6 12),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 4),
   .lea .rdi (m .rdi 16),
   .dec .rcx]

/-- aws-lc's `seal_sse_tail_192_rounds_and_x1hash+1`. -/
def tail192RoundsAndX1hash_1 : List Instr :=
  [.dec .r8]

/-- aws-lc's `seal_sse_tail_192_rounds_and_x1hash+2`. -/
def tail192RoundsAndX1hash_2 : List Instr :=
  [.xload .paddd .xmm2 (.sym (k 0)),
   .xload .paddd .xmm6 (.op (m .rbp 48)),
   .xload .paddd .xmm10 (.op (m .rbp 64)),
   .xload .paddd .xmm14 (.op (m .rbp 128)),
   .xload .paddd .xmm1 (.sym (k 0)),
   .xload .paddd .xmm5 (.op (m .rbp 48)),
   .xload .paddd .xmm9 (.op (m .rbp 64)),
   .xload .paddd .xmm13 (.op (m .rbp 112)),
   .xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm4 (.op (m .rbp 48)),
   .xload .paddd .xmm8 (.op (m .rbp 64)),
   .xload .paddd .xmm12 (.op (m .rbp 96)),
   .vg (.movdquLoad .xmm3 (m .rsi 0)),
   .vg (.movdquLoad .xmm7 (m .rsi 16)),
   .vg (.movdquLoad .xmm11 (m .rsi 32)),
   .vg (.movdquLoad .xmm15 (m .rsi 48)),
   x (.bin .pxor .xmm2 .xmm3),
   x (.bin .pxor .xmm6 .xmm7),
   x (.bin .pxor .xmm10 .xmm11),
   x (.bin .pxor .xmm15 .xmm14),
   .vg (.movdquStore (m .rdi 0) .xmm2),
   .vg (.movdquStore (m .rdi 16) .xmm6),
   .vg (.movdquStore (m .rdi 32) .xmm10),
   .vg (.movdquStore (m .rdi 48) .xmm15),
   .vg (.movdquLoad .xmm3 (m .rsi 64)),
   .vg (.movdquLoad .xmm7 (m .rsi 80)),
   .vg (.movdquLoad .xmm11 (m .rsi 96)),
   .vg (.movdquLoad .xmm15 (m .rsi 112)),
   x (.bin .pxor .xmm1 .xmm3),
   x (.bin .pxor .xmm5 .xmm7),
   x (.bin .pxor .xmm9 .xmm11),
   x (.bin .pxor .xmm15 .xmm13),
   .vg (.movdquStore (m .rdi 64) .xmm1),
   .vg (.movdquStore (m .rdi 80) .xmm5),
   .vg (.movdquStore (m .rdi 96) .xmm9),
   .vg (.movdquStore (m .rdi 112) .xmm15),
   .vg (.mov .rcx (.imm 128)),
   .vg (.alu .sub .rbx (.imm 128)),
   .lea .rsi (m .rsi 128)]

/-- aws-lc's `seal_sse_init_rounds+2`. -/
def initRounds_2 : List Instr :=
  [.vg (.mov .rcx (.imm 128)),
   .vg (.alu .sub .rbx (.imm 128)),
   .lea .rsi (m .rsi 128)]

/-- aws-lc's `seal_sse_128_tail_hash`. -/
def upTo128TailHash : List Instr :=
  [.vg (.alu .cmp .rcx (.imm 16))]

/-- aws-lc's `seal_sse_128_tail_hash+1`. -/
def upTo128TailHash_1 : List Instr :=
  PolyHashAd.addAt (m .rdi 0) ++
  PolyHashAd.mul ++
  [.vg (.alu .sub .rcx (.imm 16)),
   .lea .rdi (m .rdi 16)]

/-- aws-lc's `seal_sse_128_tail_xor`. -/
def upTo128TailXor : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 16))]

/-- aws-lc's `seal_sse_128_tail_xor+1`. -/
def upTo128TailXor_1 : List Instr :=
  [.vg (.alu .sub .rbx (.imm 16)),
   .vg (.movdquLoad .xmm3 (m .rsi 0)),
   x (.bin .pxor .xmm0 .xmm3),
   .vg (.movdquStore (m .rdi 0) .xmm0)] ++
  PolyHashAd.addAt (m .rdi 0) ++
  [.lea .rsi (m .rsi 16),
   .lea .rdi (m .rdi 16)] ++
  PolyHashAd.mul ++
  [x (.bin .movdqa .xmm0 .xmm4),
   x (.bin .movdqa .xmm4 .xmm8),
   x (.bin .movdqa .xmm8 .xmm12),
   x (.bin .movdqa .xmm12 .xmm1),
   x (.bin .movdqa .xmm1 .xmm5),
   x (.bin .movdqa .xmm5 .xmm9),
   x (.bin .movdqa .xmm9 .xmm13)]

/-- aws-lc's `seal_sse_tail_16`. -/
def tail16 : List Instr :=
  [.vg (.alu .test .rbx (.reg .rbx))]

/-- aws-lc's `seal_sse_tail_16+1`. -/
def tail16_1 : List Instr :=
  [.vg (.mov .r8 (.reg .rbx)),
   .vg (.mov .rcx (.reg .rbx)),
   .lea .rsi (mi .rsi .rbx (-1)),
   x (.bin .pxor .xmm15 .xmm15)]

/-- aws-lc's `seal_sse_tail_16_compose`. -/
def tail16Compose : List Instr :=
  [x (.shift .pslldq .xmm15 1),
   .pinsrb .xmm15 (m .rsi 0) 0,
   .lea .rsi (m .rsi (-1)),
   .dec .rcx]

/-- aws-lc's `seal_sse_tail_16_compose+1`. -/
def tail16Compose_1 : List Instr :=
  [x (.bin .pxor .xmm15 .xmm0),
   .vg (.mov .rcx (.reg .rbx)),
   x (.bin .movdqa .xmm0 .xmm15)]

/-- aws-lc's `seal_sse_tail_16_extract`. -/
def tail16Extract : List Instr :=
  [.pextrb (m .rdi 0) .xmm0 0,
   x (.shift .psrldq .xmm0 1),
   .vg (.alu .add .rdi (.imm 1)),
   .vg (.alu .sub .rcx (.imm 1))]

/-- aws-lc's `process_partial_block`. -/
def processPartialBlock : List Instr :=
  [.leaSym .r15 (k 192),
   .vg (.shift .shl .rbx 4),
   .xload .pand .xmm15 (.op (mi .r15 .rbx (-16))),
   .vg (.movqR .r13 .xmm15),
   .pextrq .r14 .xmm15 1] ++
  PolyHashAd.addTail ++
  PolyHashAd.mul

/-- aws-lc's `do_length_block`. -/
def doLengthBlock : List Instr :=
  PolyHashAd.addAt (m .rbp 32) ++
  PolyHashAd.mul ++
  [.vg (.mov .r13 (.reg .r10)),
   .vg (.mov .r14 (.reg .r11)),
   .vg (.mov .r15 (.reg .r12)),
   .vg (.alu .sub .r10 (.imm (-5))),
   .vg (.alu .sbb .r11 (.imm (-1))),
   .vg (.alu .sbb .r12 (.imm 3)),
   .vg (.cmov .b .r10 (.reg .r13)),
   .vg (.cmov .b .r11 (.reg .r14)),
   .vg (.cmov .b .r12 (.reg .r15)),
   .vg (.alu .add .r10 (.mem (m .rbp 16))),
   .vg (.alu .adc .r11 (.mem (m .rbp 24)))]

/-- rind's epilogue: aws-lc's, but returning the tag in `rax` and `rdx`. -/
def epilogue : List Instr :=
  [.vg (.mov .rax (.reg .r10)),
   .vg (.mov .rdx (.reg .r11)),
   .aluRsp .add 320,
   .pop .r15,
   .pop .r14,
   .pop .r13,
   .pop .r12,
   .pop .rbx,
   .pop .rbp]

end SealSse

/-- The SSE4.1 half of aws-lc's `chacha20_poly1305_seal`, but for its `ret`. -/
def sealSse : Prog isa :=
  open SealSse in
  seqs
    [.block prologue,
    .block entry_1,
    .ite (.be) -- seal_sse_128
      (seqs
         [.block upTo128,
         .loop
           (.block upTo128Rounds)
           (.vg .ne),
         seqs
           [.block upTo128Rounds_1,
           PolyHashAd.prog]])
      (seqs
         [.block entry_2,
         .loop
           (.block initRounds)
           (.vg .ne),
         seqs
           [.block initRounds_1,
           PolyHashAd.prog,
           .block initRoundsAfterAd_1],
         .ite (.a) -- seal_sse_main_init
           (seqs
              [.block mainInit,
              .block mainInit_2,
              .ite (.be)
                (.block [])
                (seqs
                   [.loop -- seal_sse_main_loop
                     (seqs
                        [.block mainLoop,
                        .loop -- seal_sse_main_rounds
                          (seqs
                             [.block align32,
                             .loop
                               (.block mainRounds)
                               (.ge),
                             .block mainRounds_1])
                          (.g),
                        .block mainRounds_2,
                        .ite (.be)
                          (.block [])
                          (.block mainLoopXor)])
                     (.g),
                   .block cmpq192Rbx]),
              .ite (.a)
                (.block mainRounds_3)
                (seqs
                   [.block cmpq64Rbx,
                   .ite (.be)
                     (seqs
                        [seqs
                          [.block tail64,
                          .loop -- seal_sse_tail_64
                            (seqs
                               [.loop
                                 (seqs
                                    [.block testqRcxRcx,
                                    .ite (.le)
                                      (.block [])
                                      (.block tail64RoundsAndX2hash),
                                    .block tail64RoundsAndX1hash])
                                 (.g),
                               .block tail64RoundsAndX1hash_1])
                            (.ge)],
                        .block tail64RoundsAndX1hash_2,
                        .block xorlEcxEcx])
                     (seqs
                        [.block mainInit_1,
                        .ite (.be)
                          (seqs
                             [seqs
                               [.block tail128,
                               .loop -- seal_sse_tail_128
                                 (seqs
                                    [.loop
                                      (seqs
                                         [.block testqRcxRcx,
                                         .ite (.le)
                                           (.block [])
                                           (.block tail128RoundsAndX2hash),
                                         .block tail128RoundsAndX1hash])
                                      (.g),
                                    .block tail128RoundsAndX1hash_1])
                                 (.ge)],
                             .block tail128RoundsAndX1hash_2])
                          (seqs
                             [seqs
                               [.block tail192,
                               .loop -- seal_sse_tail_192
                                 (seqs
                                    [.loop
                                      (seqs
                                         [.block testqRcxRcx,
                                         .ite (.le)
                                           (.block [])
                                           (.block tail192RoundsAndX2hash),
                                         .block tail192RoundsAndX1hash])
                                      (.g),
                                    .block tail192RoundsAndX1hash_1])
                                 (.ge)],
                             .block tail192RoundsAndX1hash_2])])])])
           (.block initRounds_2),
         seqs
           [.block upTo128TailHash,
           .ite (.vg .b)
             (.block [])
             (.loop
                (seqs
                   [.block upTo128TailHash_1,
                   .block upTo128TailHash])
                (.vg .ae))]]),
    seqs
      [.block upTo128TailXor,
      .ite (.vg .b)
        (.block [])
        (.loop
           (seqs
              [.block upTo128TailXor_1,
              .block upTo128TailXor])
           (.vg .ae))],
    seqs
      [.block tail16,
      .ite (.vg .e)
        (.block [])
        (seqs
           [.block tail16_1,
           .loop
             (.block tail16Compose)
             (.vg .ne),
           .block tail16Compose_1,
           .loop
             (.block tail16Extract)
             (.vg .ne),
           .block processPartialBlock]),
      .block doLengthBlock,
      .block epilogue]]

namespace OpenSse

/-- rind's prologue: aws-lc's entry, but for saving `r9` and testing `ia32cap`. -/
def prologue : List Instr :=
  [.push .rbp,
   .push .rbx,
   .push .r12,
   .push .r13,
   .push .r14,
   .push .r15,
   .aluRsp .sub 320,
   .lea .rbp (m .rsp 32),
   .vg (.alu .and .rbp (.imm (-32))),
   .vg (.mov .rbx (.reg .rdx)),
   .vg (.store (m .rbp 32) .r8),
   .vg (.store (m .rbp 40) .rbx)]

/-- aws-lc's `entry+1`. -/
def entry_1 : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 128))]

/-- aws-lc's `open_sse_128`. -/
def upTo128 : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   x (.bin .movdqa .xmm1 .xmm0),
   x (.bin .movdqa .xmm2 .xmm0),
   .vg (.movdquLoad .xmm4 (m .r9 0)),
   x (.bin .movdqa .xmm5 .xmm4),
   x (.bin .movdqa .xmm6 .xmm4),
   .vg (.movdquLoad .xmm8 (m .r9 16)),
   x (.bin .movdqa .xmm9 .xmm8),
   x (.bin .movdqa .xmm10 .xmm8),
   .vg (.movdquLoad .xmm12 (m .r9 32)),
   x (.bin .movdqa .xmm13 .xmm12),
   .xload .paddd .xmm13 (.sym (k 112)),
   x (.bin .movdqa .xmm14 .xmm13),
   .xload .paddd .xmm14 (.sym (k 112)),
   x (.bin .movdqa .xmm7 .xmm4),
   x (.bin .movdqa .xmm11 .xmm8),
   x (.bin .movdqa .xmm15 .xmm13),
   .vg (.mov .r10 (.imm 10))]

/-- aws-lc's `open_sse_128_rounds`. -/
def upTo128Rounds : List Instr :=
  [x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm3),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm3),
   x (.palignr .xmm5 .xmm5 4),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 12),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 64)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm6 20),
   x (.bin .pxor .xmm6 .xmm3),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 32)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm6 25),
   x (.bin .pxor .xmm6 .xmm3),
   x (.palignr .xmm6 .xmm6 4),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 12),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm3),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm3),
   x (.palignr .xmm5 .xmm5 12),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 4),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 64)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm6 20),
   x (.bin .pxor .xmm6 .xmm3),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 32)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm6 25),
   x (.bin .pxor .xmm6 .xmm3),
   x (.palignr .xmm6 .xmm6 12),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 4),
   .dec .r10]

/-- aws-lc's `open_sse_128_rounds+1`. -/
def upTo128Rounds_1 : List Instr :=
  [.xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm1 (.sym (k 0)),
   .xload .paddd .xmm2 (.sym (k 0)),
   x (.bin .paddd .xmm4 .xmm7),
   x (.bin .paddd .xmm5 .xmm7),
   x (.bin .paddd .xmm6 .xmm7),
   x (.bin .paddd .xmm9 .xmm11),
   x (.bin .paddd .xmm10 .xmm11),
   x (.bin .paddd .xmm13 .xmm15),
   .xload .paddd .xmm15 (.sym (k 112)),
   x (.bin .paddd .xmm14 .xmm15),
   .xload .pand .xmm0 (.sym (k 160)),
   .movdqaStore (m .rbp 0) .xmm0,
   .movdqaStore (m .rbp 16) .xmm4,
   .vg (.mov .r8 (.reg .r8))]

/-- aws-lc's `open_sse_128_xor_hash`. -/
def upTo128XorHash : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 16))]

/-- aws-lc's `open_sse_128_xor_hash+1`. -/
def upTo128XorHash_1 : List Instr :=
  [.vg (.alu .sub .rbx (.imm 16))] ++
  PolyHashAd.addAt (m .rsi 0) ++
  [.vg (.movdquLoad .xmm3 (m .rsi 0)),
   x (.bin .pxor .xmm1 .xmm3),
   .vg (.movdquStore (m .rdi 0) .xmm1),
   .lea .rsi (m .rsi 16),
   .lea .rdi (m .rdi 16)] ++
  PolyHashAd.mul ++
  [x (.bin .movdqa .xmm1 .xmm5),
   x (.bin .movdqa .xmm5 .xmm9),
   x (.bin .movdqa .xmm9 .xmm13),
   x (.bin .movdqa .xmm13 .xmm2),
   x (.bin .movdqa .xmm2 .xmm6),
   x (.bin .movdqa .xmm6 .xmm10),
   x (.bin .movdqa .xmm10 .xmm14)]

/-- aws-lc's `entry+2`. -/
def entry_2 : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   .vg (.movdquLoad .xmm4 (m .r9 0)),
   .vg (.movdquLoad .xmm8 (m .r9 16)),
   .vg (.movdquLoad .xmm12 (m .r9 32)),
   x (.bin .movdqa .xmm7 .xmm12),
   .movdqaStore (m .rbp 48) .xmm4,
   .movdqaStore (m .rbp 64) .xmm8,
   .movdqaStore (m .rbp 96) .xmm12,
   .vg (.mov .r10 (.imm 10))]

/-- aws-lc's `open_sse_init_rounds`. -/
def initRounds : List Instr :=
  [x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4),
   .dec .r10]

/-- aws-lc's `open_sse_init_rounds+1`. -/
def initRounds_1 : List Instr :=
  [.xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm4 (.op (m .rbp 48)),
   .xload .pand .xmm0 (.sym (k 160)),
   .movdqaStore (m .rbp 0) .xmm0,
   .movdqaStore (m .rbp 16) .xmm4,
   .vg (.mov .r8 (.reg .r8))]

/-- aws-lc's `open_sse_main_loop`. -/
def mainLoop : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 256))]

/-- aws-lc's `open_sse_main_loop+1`. -/
def mainLoop_1 : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   .movdqaLoad .xmm4 (m .rbp 48),
   .movdqaLoad .xmm8 (m .rbp 64),
   x (.bin .movdqa .xmm1 .xmm0),
   x (.bin .movdqa .xmm5 .xmm4),
   x (.bin .movdqa .xmm9 .xmm8),
   x (.bin .movdqa .xmm2 .xmm0),
   x (.bin .movdqa .xmm6 .xmm4),
   x (.bin .movdqa .xmm10 .xmm8),
   x (.bin .movdqa .xmm3 .xmm0),
   x (.bin .movdqa .xmm7 .xmm4),
   x (.bin .movdqa .xmm11 .xmm8),
   .movdqaLoad .xmm15 (m .rbp 96),
   .xload .paddd .xmm15 (.sym (k 112)),
   x (.bin .movdqa .xmm14 .xmm15),
   .xload .paddd .xmm14 (.sym (k 112)),
   x (.bin .movdqa .xmm13 .xmm14),
   .xload .paddd .xmm13 (.sym (k 112)),
   x (.bin .movdqa .xmm12 .xmm13),
   .xload .paddd .xmm12 (.sym (k 112)),
   .movdqaStore (m .rbp 96) .xmm12,
   .movdqaStore (m .rbp 112) .xmm13,
   .movdqaStore (m .rbp 128) .xmm14,
   .movdqaStore (m .rbp 144) .xmm15,
   .vg (.mov .rcx (.imm 4)),
   .vg (.mov .r8 (.reg .rsi))]

/-- aws-lc's `open_sse_main_loop_rounds`. -/
def mainLoopRounds : List Instr :=
  [.movdqaStore (m .rbp 80) .xmm8,
   .xload .movdqa .xmm8 (.sym (k 64)),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm15 .xmm3),
   x (.bin .pxor .xmm14 .xmm2),
   x (.bin .pxor .xmm13 .xmm1),
   x (.bin .pxor .xmm12 .xmm0),
   x (.bin .pshufb .xmm15 .xmm8),
   x (.bin .pshufb .xmm14 .xmm8),
   x (.bin .pshufb .xmm13 .xmm8),
   x (.bin .pshufb .xmm12 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm7 .xmm11)] ++
  PolyHashAd.addAt (m .r8 0) ++
  [.lea .r8 (m .r8 16),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaStore (m .rbp 80) .xmm8,
   x (.bin .movdqa .xmm8 .xmm7),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm7 12),
   x (.bin .pxor .xmm7 .xmm8),
   x (.bin .movdqa .xmm8 .xmm6),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm6 12),
   x (.bin .pxor .xmm6 .xmm8),
   x (.bin .movdqa .xmm8 .xmm5),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm5 12),
   x (.bin .pxor .xmm5 .xmm8),
   x (.bin .movdqa .xmm8 .xmm4),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm4 12),
   x (.bin .pxor .xmm4 .xmm8),
   .vg (.mov .rax (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rax)),
   .vg (.mul .r10),
   .vg (.mov .r13 (.reg .rax)),
   .vg (.mov .r14 (.reg .rdx)),
   .vg (.mov .rax (.mem (m .rbp 0))),
   .vg (.mul .r11),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   .xload .movdqa .xmm8 (.sym (k 32)),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm15 .xmm3),
   x (.bin .pxor .xmm14 .xmm2),
   x (.bin .pxor .xmm13 .xmm1),
   x (.bin .pxor .xmm12 .xmm0),
   x (.bin .pshufb .xmm15 .xmm8),
   x (.bin .pshufb .xmm14 .xmm8),
   x (.bin .pshufb .xmm13 .xmm8),
   x (.bin .pshufb .xmm12 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .pxor .xmm6 .xmm10),
   .vg (.mov .rax (.mem (m .rbp 8))),
   .vg (.mov .r9 (.reg .rax)),
   .vg (.mul .r10),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.mov .r10 (.reg .rdx)),
   .vg (.mov .rax (.mem (m .rbp 8))),
   .vg (.mul .r11),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .rdx (.imm 0)),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaStore (m .rbp 80) .xmm8,
   x (.bin .movdqa .xmm8 .xmm7),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm7 7),
   x (.bin .pxor .xmm7 .xmm8),
   x (.bin .movdqa .xmm8 .xmm6),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm6 7),
   x (.bin .pxor .xmm6 .xmm8),
   x (.bin .movdqa .xmm8 .xmm5),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm5 7),
   x (.bin .pxor .xmm5 .xmm8),
   x (.bin .movdqa .xmm8 .xmm4),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm4 7),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   .vg (.imul .r9 .r12),
   .vg (.alu .add .r15 (.reg .r10)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   x (.palignr .xmm7 .xmm7 4),
   x (.palignr .xmm11 .xmm11 8),
   x (.palignr .xmm15 .xmm15 12),
   x (.palignr .xmm6 .xmm6 4),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 12),
   x (.palignr .xmm5 .xmm5 4),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 12),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   .movdqaStore (m .rbp 80) .xmm8,
   .xload .movdqa .xmm8 (.sym (k 64)),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm15 .xmm3),
   x (.bin .pxor .xmm14 .xmm2),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0)),
   x (.bin .pxor .xmm13 .xmm1),
   x (.bin .pxor .xmm12 .xmm0),
   x (.bin .pshufb .xmm15 .xmm8),
   x (.bin .pshufb .xmm14 .xmm8),
   x (.bin .pshufb .xmm13 .xmm8),
   x (.bin .pshufb .xmm12 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaStore (m .rbp 80) .xmm8,
   x (.bin .movdqa .xmm8 .xmm7),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm7 12),
   x (.bin .pxor .xmm7 .xmm8),
   x (.bin .movdqa .xmm8 .xmm6),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm6 12),
   x (.bin .pxor .xmm6 .xmm8),
   x (.bin .movdqa .xmm8 .xmm5),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm5 12),
   x (.bin .pxor .xmm5 .xmm8),
   x (.bin .movdqa .xmm8 .xmm4),
   x (.shift .psrld .xmm8 20),
   x (.shift .pslld .xmm4 12),
   x (.bin .pxor .xmm4 .xmm8),
   .xload .movdqa .xmm8 (.sym (k 32)),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm15 .xmm3),
   x (.bin .pxor .xmm14 .xmm2),
   x (.bin .pxor .xmm13 .xmm1),
   x (.bin .pxor .xmm12 .xmm0),
   x (.bin .pshufb .xmm15 .xmm8),
   x (.bin .pshufb .xmm14 .xmm8),
   x (.bin .pshufb .xmm13 .xmm8),
   x (.bin .pshufb .xmm12 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaStore (m .rbp 80) .xmm8,
   x (.bin .movdqa .xmm8 .xmm7),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm7 7),
   x (.bin .pxor .xmm7 .xmm8),
   x (.bin .movdqa .xmm8 .xmm6),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm6 7),
   x (.bin .pxor .xmm6 .xmm8),
   x (.bin .movdqa .xmm8 .xmm5),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm5 7),
   x (.bin .pxor .xmm5 .xmm8),
   x (.bin .movdqa .xmm8 .xmm4),
   x (.shift .psrld .xmm8 25),
   x (.shift .pslld .xmm4 7),
   x (.bin .pxor .xmm4 .xmm8),
   .movdqaLoad .xmm8 (m .rbp 80),
   x (.palignr .xmm7 .xmm7 12),
   x (.palignr .xmm11 .xmm11 8),
   x (.palignr .xmm15 .xmm15 4),
   x (.palignr .xmm6 .xmm6 12),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 4),
   x (.palignr .xmm5 .xmm5 12),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 4),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4),
   .dec .rcx]

/-- aws-lc's `open_sse_main_loop_rounds+1`. -/
def mainLoopRounds_1 : List Instr :=
  PolyHashAd.addAt (m .r8 0) ++
  PolyHashAd.mul ++
  [.lea .r8 (m .r8 16),
   .vg (.alu .cmp .rcx (.imm (-6)))]

/-- aws-lc's `open_sse_main_loop_rounds+2`. -/
def mainLoopRounds_2 : List Instr :=
  [.xload .paddd .xmm3 (.sym (k 0)),
   .xload .paddd .xmm7 (.op (m .rbp 48)),
   .xload .paddd .xmm11 (.op (m .rbp 64)),
   .xload .paddd .xmm15 (.op (m .rbp 144)),
   .xload .paddd .xmm2 (.sym (k 0)),
   .xload .paddd .xmm6 (.op (m .rbp 48)),
   .xload .paddd .xmm10 (.op (m .rbp 64)),
   .xload .paddd .xmm14 (.op (m .rbp 128)),
   .xload .paddd .xmm1 (.sym (k 0)),
   .xload .paddd .xmm5 (.op (m .rbp 48)),
   .xload .paddd .xmm9 (.op (m .rbp 64)),
   .xload .paddd .xmm13 (.op (m .rbp 112)),
   .xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm4 (.op (m .rbp 48)),
   .xload .paddd .xmm8 (.op (m .rbp 64)),
   .xload .paddd .xmm12 (.op (m .rbp 96)),
   .movdqaStore (m .rbp 80) .xmm12,
   .vg (.movdquLoad .xmm12 (m .rsi 0)),
   x (.bin .pxor .xmm12 .xmm3),
   .vg (.movdquStore (m .rdi 0) .xmm12),
   .vg (.movdquLoad .xmm12 (m .rsi 16)),
   x (.bin .pxor .xmm12 .xmm7),
   .vg (.movdquStore (m .rdi 16) .xmm12),
   .vg (.movdquLoad .xmm12 (m .rsi 32)),
   x (.bin .pxor .xmm12 .xmm11),
   .vg (.movdquStore (m .rdi 32) .xmm12),
   .vg (.movdquLoad .xmm12 (m .rsi 48)),
   x (.bin .pxor .xmm12 .xmm15),
   .vg (.movdquStore (m .rdi 48) .xmm12),
   .vg (.movdquLoad .xmm3 (m .rsi 64)),
   .vg (.movdquLoad .xmm7 (m .rsi 80)),
   .vg (.movdquLoad .xmm11 (m .rsi 96)),
   .vg (.movdquLoad .xmm15 (m .rsi 112)),
   x (.bin .pxor .xmm2 .xmm3),
   x (.bin .pxor .xmm6 .xmm7),
   x (.bin .pxor .xmm10 .xmm11),
   x (.bin .pxor .xmm15 .xmm14),
   .vg (.movdquStore (m .rdi 64) .xmm2),
   .vg (.movdquStore (m .rdi 80) .xmm6),
   .vg (.movdquStore (m .rdi 96) .xmm10),
   .vg (.movdquStore (m .rdi 112) .xmm15),
   .vg (.movdquLoad .xmm3 (m .rsi 128)),
   .vg (.movdquLoad .xmm7 (m .rsi 144)),
   .vg (.movdquLoad .xmm11 (m .rsi 160)),
   .vg (.movdquLoad .xmm15 (m .rsi 176)),
   x (.bin .pxor .xmm1 .xmm3),
   x (.bin .pxor .xmm5 .xmm7),
   x (.bin .pxor .xmm9 .xmm11),
   x (.bin .pxor .xmm15 .xmm13),
   .vg (.movdquStore (m .rdi 128) .xmm1),
   .vg (.movdquStore (m .rdi 144) .xmm5),
   .vg (.movdquStore (m .rdi 160) .xmm9),
   .vg (.movdquStore (m .rdi 176) .xmm15),
   .vg (.movdquLoad .xmm3 (m .rsi 192)),
   .vg (.movdquLoad .xmm7 (m .rsi 208)),
   .vg (.movdquLoad .xmm11 (m .rsi 224)),
   .vg (.movdquLoad .xmm15 (m .rsi 240)),
   x (.bin .pxor .xmm0 .xmm3),
   x (.bin .pxor .xmm4 .xmm7),
   x (.bin .pxor .xmm8 .xmm11),
   .xload .pxor .xmm15 (.op (m .rbp 80)),
   .vg (.movdquStore (m .rdi 192) .xmm0),
   .vg (.movdquStore (m .rdi 208) .xmm4),
   .vg (.movdquStore (m .rdi 224) .xmm8),
   .vg (.movdquStore (m .rdi 240) .xmm15),
   .lea .rsi (m .rsi 256),
   .lea .rdi (m .rdi 256),
   .vg (.alu .sub .rbx (.imm 256))]

/-- aws-lc's `open_sse_tail`. -/
def tail : List Instr :=
  [.vg (.alu .test .rbx (.reg .rbx))]

/-- aws-lc's `open_sse_tail+1`. -/
def tail_1 : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 192))]

/-- aws-lc's `open_sse_tail_256`. -/
def tail256 : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   .movdqaLoad .xmm4 (m .rbp 48),
   .movdqaLoad .xmm8 (m .rbp 64),
   x (.bin .movdqa .xmm1 .xmm0),
   x (.bin .movdqa .xmm5 .xmm4),
   x (.bin .movdqa .xmm9 .xmm8),
   x (.bin .movdqa .xmm2 .xmm0),
   x (.bin .movdqa .xmm6 .xmm4),
   x (.bin .movdqa .xmm10 .xmm8),
   x (.bin .movdqa .xmm3 .xmm0),
   x (.bin .movdqa .xmm7 .xmm4),
   x (.bin .movdqa .xmm11 .xmm8),
   .movdqaLoad .xmm15 (m .rbp 96),
   .xload .paddd .xmm15 (.sym (k 112)),
   x (.bin .movdqa .xmm14 .xmm15),
   .xload .paddd .xmm14 (.sym (k 112)),
   x (.bin .movdqa .xmm13 .xmm14),
   .xload .paddd .xmm13 (.sym (k 112)),
   x (.bin .movdqa .xmm12 .xmm13),
   .xload .paddd .xmm12 (.sym (k 112)),
   .movdqaStore (m .rbp 96) .xmm12,
   .movdqaStore (m .rbp 112) .xmm13,
   .movdqaStore (m .rbp 128) .xmm14,
   .movdqaStore (m .rbp 144) .xmm15,
   .vg (.alu .xor .r8 (.reg .r8))]

/-- aws-lc's `open_sse_tail_256_rounds_and_x1hash`. -/
def tail256RoundsAndX1hash : List Instr :=
  PolyHashAd.addAt (mi .rsi .r8 0) ++
  [.movdqaStore (m .rbp 80) .xmm11,
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm11 .xmm4),
   x (.shift .pslld .xmm11 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm11),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm11 .xmm4),
   x (.shift .pslld .xmm11 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm11),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm11 .xmm5),
   x (.shift .pslld .xmm11 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm11),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm11 .xmm5),
   x (.shift .pslld .xmm11 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm11),
   x (.palignr .xmm5 .xmm5 4),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 12),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 64)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm11 .xmm6),
   x (.shift .pslld .xmm11 12),
   x (.shift .psrld .xmm6 20),
   x (.bin .pxor .xmm6 .xmm11),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 32)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm11 .xmm6),
   x (.shift .pslld .xmm11 7),
   x (.shift .psrld .xmm6 25),
   x (.bin .pxor .xmm6 .xmm11),
   x (.palignr .xmm6 .xmm6 4),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 12),
   .movdqaLoad .xmm11 (m .rbp 80),
   .vg (.mov .rax (.mem (m .rbp 0))),
   .vg (.mov .r15 (.reg .rax)),
   .vg (.mul .r10),
   .vg (.mov .r13 (.reg .rax)),
   .vg (.mov .r14 (.reg .rdx)),
   .vg (.mov .rax (.mem (m .rbp 0))),
   .vg (.mul .r11),
   .vg (.imul .r15 .r12),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .r15 (.reg .rdx)),
   .movdqaStore (m .rbp 80) .xmm9,
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .pxor .xmm15 .xmm3),
   .xload .pshufb .xmm15 (.sym (k 64)),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .movdqa .xmm9 .xmm7),
   x (.shift .pslld .xmm9 12),
   x (.shift .psrld .xmm7 20),
   x (.bin .pxor .xmm7 .xmm9),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .pxor .xmm15 .xmm3),
   .xload .pshufb .xmm15 (.sym (k 32)),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .movdqa .xmm9 .xmm7),
   x (.shift .pslld .xmm9 7),
   x (.shift .psrld .xmm7 25),
   x (.bin .pxor .xmm7 .xmm9),
   x (.palignr .xmm7 .xmm7 4),
   x (.palignr .xmm11 .xmm11 8),
   x (.palignr .xmm15 .xmm15 12),
   .movdqaLoad .xmm9 (m .rbp 80),
   .vg (.mov .rax (.mem (m .rbp 8))),
   .vg (.mov .r9 (.reg .rax)),
   .vg (.mul .r10),
   .vg (.alu .add .r14 (.reg .rax)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.mov .r10 (.reg .rdx)),
   .vg (.mov .rax (.mem (m .rbp 8))),
   .vg (.mul .r11),
   .vg (.alu .add .r15 (.reg .rax)),
   .vg (.alu .adc .rdx (.imm 0)),
   .movdqaStore (m .rbp 80) .xmm11,
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm11 .xmm4),
   x (.shift .pslld .xmm11 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm11),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm11 .xmm4),
   x (.shift .pslld .xmm11 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm11),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm11 .xmm5),
   x (.shift .pslld .xmm11 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm11),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm11 .xmm5),
   x (.shift .pslld .xmm11 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm11),
   x (.palignr .xmm5 .xmm5 12),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 4),
   .vg (.imul .r9 .r12),
   .vg (.alu .add .r15 (.reg .r10)),
   .vg (.alu .adc .r9 (.reg .rdx)),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 64)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm11 .xmm6),
   x (.shift .pslld .xmm11 12),
   x (.shift .psrld .xmm6 20),
   x (.bin .pxor .xmm6 .xmm11),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 32)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm11 .xmm6),
   x (.shift .pslld .xmm11 7),
   x (.shift .psrld .xmm6 25),
   x (.bin .pxor .xmm6 .xmm11),
   x (.palignr .xmm6 .xmm6 12),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 4),
   .movdqaLoad .xmm11 (m .rbp 80),
   .vg (.mov .r10 (.reg .r13)),
   .vg (.mov .r11 (.reg .r14)),
   .vg (.mov .r12 (.reg .r15)),
   .vg (.alu .and .r12 (.imm 3)),
   .vg (.mov .r13 (.reg .r15)),
   .vg (.alu .and .r13 (.imm (-4))),
   .vg (.mov .r14 (.reg .r9)),
   .shrd .r15 .r9 2,
   .vg (.shift .shr .r9 2),
   .vg (.alu .add .r15 (.reg .r13)),
   .vg (.alu .adc .r9 (.reg .r14)),
   .vg (.alu .add .r10 (.reg .r15)),
   .vg (.alu .adc .r11 (.reg .r9)),
   .vg (.alu .adc .r12 (.imm 0)),
   .movdqaStore (m .rbp 80) .xmm9,
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .pxor .xmm15 .xmm3),
   .xload .pshufb .xmm15 (.sym (k 64)),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .movdqa .xmm9 .xmm7),
   x (.shift .pslld .xmm9 12),
   x (.shift .psrld .xmm7 20),
   x (.bin .pxor .xmm7 .xmm9),
   x (.bin .paddd .xmm3 .xmm7),
   x (.bin .pxor .xmm15 .xmm3),
   .xload .pshufb .xmm15 (.sym (k 32)),
   x (.bin .paddd .xmm11 .xmm15),
   x (.bin .pxor .xmm7 .xmm11),
   x (.bin .movdqa .xmm9 .xmm7),
   x (.shift .pslld .xmm9 7),
   x (.shift .psrld .xmm7 25),
   x (.bin .pxor .xmm7 .xmm9),
   x (.palignr .xmm7 .xmm7 12),
   x (.palignr .xmm11 .xmm11 8),
   x (.palignr .xmm15 .xmm15 4),
   .movdqaLoad .xmm9 (m .rbp 80),
   .vg (.alu .add .r8 (.imm 16)),
   .vg (.alu .cmp .r8 (.imm 160))]

/-- aws-lc's `open_sse_tail_256_rounds_and_x1hash+1`. -/
def tail256RoundsAndX1hash_1 : List Instr :=
  [.vg (.mov .rcx (.reg .rbx)),
   .vg (.alu .and .rcx (.imm (-16)))]

/-- aws-lc's `open_sse_tail_256_hash`. -/
def tail256Hash : List Instr :=
  PolyHashAd.addAt (mi .rsi .r8 0) ++
  PolyHashAd.mul ++
  [.vg (.alu .add .r8 (.imm 16)),
   .vg (.alu .cmp .r8 (.reg .rcx))]

/-- aws-lc's `open_sse_tail_256_hash+1`. -/
def tail256Hash_1 : List Instr :=
  [.xload .paddd .xmm3 (.sym (k 0)),
   .xload .paddd .xmm7 (.op (m .rbp 48)),
   .xload .paddd .xmm11 (.op (m .rbp 64)),
   .xload .paddd .xmm15 (.op (m .rbp 144)),
   .xload .paddd .xmm2 (.sym (k 0)),
   .xload .paddd .xmm6 (.op (m .rbp 48)),
   .xload .paddd .xmm10 (.op (m .rbp 64)),
   .xload .paddd .xmm14 (.op (m .rbp 128)),
   .xload .paddd .xmm1 (.sym (k 0)),
   .xload .paddd .xmm5 (.op (m .rbp 48)),
   .xload .paddd .xmm9 (.op (m .rbp 64)),
   .xload .paddd .xmm13 (.op (m .rbp 112)),
   .xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm4 (.op (m .rbp 48)),
   .xload .paddd .xmm8 (.op (m .rbp 64)),
   .xload .paddd .xmm12 (.op (m .rbp 96)),
   .movdqaStore (m .rbp 80) .xmm12,
   .vg (.movdquLoad .xmm12 (m .rsi 0)),
   x (.bin .pxor .xmm12 .xmm3),
   .vg (.movdquStore (m .rdi 0) .xmm12),
   .vg (.movdquLoad .xmm12 (m .rsi 16)),
   x (.bin .pxor .xmm12 .xmm7),
   .vg (.movdquStore (m .rdi 16) .xmm12),
   .vg (.movdquLoad .xmm12 (m .rsi 32)),
   x (.bin .pxor .xmm12 .xmm11),
   .vg (.movdquStore (m .rdi 32) .xmm12),
   .vg (.movdquLoad .xmm12 (m .rsi 48)),
   x (.bin .pxor .xmm12 .xmm15),
   .vg (.movdquStore (m .rdi 48) .xmm12),
   .vg (.movdquLoad .xmm3 (m .rsi 64)),
   .vg (.movdquLoad .xmm7 (m .rsi 80)),
   .vg (.movdquLoad .xmm11 (m .rsi 96)),
   .vg (.movdquLoad .xmm15 (m .rsi 112)),
   x (.bin .pxor .xmm2 .xmm3),
   x (.bin .pxor .xmm6 .xmm7),
   x (.bin .pxor .xmm10 .xmm11),
   x (.bin .pxor .xmm15 .xmm14),
   .vg (.movdquStore (m .rdi 64) .xmm2),
   .vg (.movdquStore (m .rdi 80) .xmm6),
   .vg (.movdquStore (m .rdi 96) .xmm10),
   .vg (.movdquStore (m .rdi 112) .xmm15),
   .vg (.movdquLoad .xmm3 (m .rsi 128)),
   .vg (.movdquLoad .xmm7 (m .rsi 144)),
   .vg (.movdquLoad .xmm11 (m .rsi 160)),
   .vg (.movdquLoad .xmm15 (m .rsi 176)),
   x (.bin .pxor .xmm1 .xmm3),
   x (.bin .pxor .xmm5 .xmm7),
   x (.bin .pxor .xmm9 .xmm11),
   x (.bin .pxor .xmm15 .xmm13),
   .vg (.movdquStore (m .rdi 128) .xmm1),
   .vg (.movdquStore (m .rdi 144) .xmm5),
   .vg (.movdquStore (m .rdi 160) .xmm9),
   .vg (.movdquStore (m .rdi 176) .xmm15),
   .movdqaLoad .xmm12 (m .rbp 80),
   .vg (.alu .sub .rbx (.imm 192)),
   .lea .rsi (m .rsi 192),
   .lea .rdi (m .rdi 192)]

/-- aws-lc's `open_sse_tail+2`. -/
def tail_2 : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 128))]

/-- aws-lc's `open_sse_tail_192`. -/
def tail192 : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   .movdqaLoad .xmm4 (m .rbp 48),
   .movdqaLoad .xmm8 (m .rbp 64),
   x (.bin .movdqa .xmm1 .xmm0),
   x (.bin .movdqa .xmm5 .xmm4),
   x (.bin .movdqa .xmm9 .xmm8),
   x (.bin .movdqa .xmm2 .xmm0),
   x (.bin .movdqa .xmm6 .xmm4),
   x (.bin .movdqa .xmm10 .xmm8),
   .movdqaLoad .xmm14 (m .rbp 96),
   .xload .paddd .xmm14 (.sym (k 112)),
   x (.bin .movdqa .xmm13 .xmm14),
   .xload .paddd .xmm13 (.sym (k 112)),
   x (.bin .movdqa .xmm12 .xmm13),
   .xload .paddd .xmm12 (.sym (k 112)),
   .movdqaStore (m .rbp 96) .xmm12,
   .movdqaStore (m .rbp 112) .xmm13,
   .movdqaStore (m .rbp 128) .xmm14,
   .vg (.mov .rcx (.reg .rbx)),
   .vg (.mov .r8 (.imm 160)),
   .vg (.alu .cmp .rcx (.imm 160)),
   .cmov .g .rcx .r8,
   .vg (.alu .and .rcx (.imm (-16))),
   .vg (.alu .xor .r8 (.reg .r8))]


def cmpqRcxR8 : List Instr :=
  [.vg (.alu .cmp .r8 (.reg .rcx))]

/-- aws-lc's `open_sse_tail_192_rounds_and_x1hash`. -/
def tail192RoundsAndX1hash : List Instr :=
  PolyHashAd.addAt (mi .rsi .r8 0) ++
  PolyHashAd.mul

/-- aws-lc's `open_sse_tail_192_rounds`. -/
def tail192Rounds : List Instr :=
  [.vg (.alu .add .r8 (.imm 16)),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm3),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm3),
   x (.palignr .xmm5 .xmm5 4),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 12),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 64)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm6 20),
   x (.bin .pxor .xmm6 .xmm3),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 32)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm6 25),
   x (.bin .pxor .xmm6 .xmm3),
   x (.palignr .xmm6 .xmm6 4),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 12),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm3),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm3),
   x (.palignr .xmm5 .xmm5 12),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 4),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 64)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm6 20),
   x (.bin .pxor .xmm6 .xmm3),
   x (.bin .paddd .xmm2 .xmm6),
   x (.bin .pxor .xmm14 .xmm2),
   .xload .pshufb .xmm14 (.sym (k 32)),
   x (.bin .paddd .xmm10 .xmm14),
   x (.bin .pxor .xmm6 .xmm10),
   x (.bin .movdqa .xmm3 .xmm6),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm6 25),
   x (.bin .pxor .xmm6 .xmm3),
   x (.palignr .xmm6 .xmm6 12),
   x (.palignr .xmm10 .xmm10 8),
   x (.palignr .xmm14 .xmm14 4)]

/-- aws-lc's `open_sse_tail_192_rounds+1`. -/
def tail192Rounds_1 : List Instr :=
  [.vg (.alu .cmp .r8 (.imm 160))]

/-- aws-lc's `open_sse_tail_192_rounds+2`. -/
def tail192Rounds_2 : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 176))]

/-- aws-lc's `open_sse_tail_192_rounds+3`. -/
def tail192Rounds_3 : List Instr :=
  PolyHashAd.addAt (m .rsi 160) ++
  PolyHashAd.mul ++
  [.vg (.alu .cmp .rbx (.imm 192))]

/-- aws-lc's `open_sse_tail_192_rounds+4`. -/
def tail192Rounds_4 : List Instr :=
  PolyHashAd.addAt (m .rsi 176) ++
  PolyHashAd.mul

/-- aws-lc's `open_sse_tail_192_finish`. -/
def tail192Finish : List Instr :=
  [.xload .paddd .xmm2 (.sym (k 0)),
   .xload .paddd .xmm6 (.op (m .rbp 48)),
   .xload .paddd .xmm10 (.op (m .rbp 64)),
   .xload .paddd .xmm14 (.op (m .rbp 128)),
   .xload .paddd .xmm1 (.sym (k 0)),
   .xload .paddd .xmm5 (.op (m .rbp 48)),
   .xload .paddd .xmm9 (.op (m .rbp 64)),
   .xload .paddd .xmm13 (.op (m .rbp 112)),
   .xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm4 (.op (m .rbp 48)),
   .xload .paddd .xmm8 (.op (m .rbp 64)),
   .xload .paddd .xmm12 (.op (m .rbp 96)),
   .vg (.movdquLoad .xmm3 (m .rsi 0)),
   .vg (.movdquLoad .xmm7 (m .rsi 16)),
   .vg (.movdquLoad .xmm11 (m .rsi 32)),
   .vg (.movdquLoad .xmm15 (m .rsi 48)),
   x (.bin .pxor .xmm2 .xmm3),
   x (.bin .pxor .xmm6 .xmm7),
   x (.bin .pxor .xmm10 .xmm11),
   x (.bin .pxor .xmm15 .xmm14),
   .vg (.movdquStore (m .rdi 0) .xmm2),
   .vg (.movdquStore (m .rdi 16) .xmm6),
   .vg (.movdquStore (m .rdi 32) .xmm10),
   .vg (.movdquStore (m .rdi 48) .xmm15),
   .vg (.movdquLoad .xmm3 (m .rsi 64)),
   .vg (.movdquLoad .xmm7 (m .rsi 80)),
   .vg (.movdquLoad .xmm11 (m .rsi 96)),
   .vg (.movdquLoad .xmm15 (m .rsi 112)),
   x (.bin .pxor .xmm1 .xmm3),
   x (.bin .pxor .xmm5 .xmm7),
   x (.bin .pxor .xmm9 .xmm11),
   x (.bin .pxor .xmm15 .xmm13),
   .vg (.movdquStore (m .rdi 64) .xmm1),
   .vg (.movdquStore (m .rdi 80) .xmm5),
   .vg (.movdquStore (m .rdi 96) .xmm9),
   .vg (.movdquStore (m .rdi 112) .xmm15),
   .vg (.alu .sub .rbx (.imm 128)),
   .lea .rsi (m .rsi 128),
   .lea .rdi (m .rdi 128)]

/-- aws-lc's `open_sse_tail+3`. -/
def tail_3 : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 64))]

/-- aws-lc's `open_sse_tail_128`. -/
def tail128 : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   .movdqaLoad .xmm4 (m .rbp 48),
   .movdqaLoad .xmm8 (m .rbp 64),
   x (.bin .movdqa .xmm1 .xmm0),
   x (.bin .movdqa .xmm5 .xmm4),
   x (.bin .movdqa .xmm9 .xmm8),
   .movdqaLoad .xmm13 (m .rbp 96),
   .xload .paddd .xmm13 (.sym (k 112)),
   x (.bin .movdqa .xmm12 .xmm13),
   .xload .paddd .xmm12 (.sym (k 112)),
   .movdqaStore (m .rbp 96) .xmm12,
   .movdqaStore (m .rbp 112) .xmm13,
   .vg (.mov .rcx (.reg .rbx)),
   .vg (.alu .and .rcx (.imm (-16))),
   .vg (.alu .xor .r8 (.reg .r8))]

/-- aws-lc's `open_sse_tail_128_rounds_and_x1hash`. -/
def tail128RoundsAndX1hash : List Instr :=
  PolyHashAd.addAt (mi .rsi .r8 0) ++
  PolyHashAd.mul

/-- aws-lc's `open_sse_tail_128_rounds`. -/
def tail128Rounds : List Instr :=
  [.vg (.alu .add .r8 (.imm 16)),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm3),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm3),
   x (.palignr .xmm5 .xmm5 4),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 12),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 64)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm5 20),
   x (.bin .pxor .xmm5 .xmm3),
   x (.bin .paddd .xmm1 .xmm5),
   x (.bin .pxor .xmm13 .xmm1),
   .xload .pshufb .xmm13 (.sym (k 32)),
   x (.bin .paddd .xmm9 .xmm13),
   x (.bin .pxor .xmm5 .xmm9),
   x (.bin .movdqa .xmm3 .xmm5),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm5 25),
   x (.bin .pxor .xmm5 .xmm3),
   x (.palignr .xmm5 .xmm5 12),
   x (.palignr .xmm9 .xmm9 8),
   x (.palignr .xmm13 .xmm13 4)]

/-- aws-lc's `open_sse_tail_128_rounds+1`. -/
def tail128Rounds_1 : List Instr :=
  [.vg (.alu .cmp .r8 (.imm 160))]

/-- aws-lc's `open_sse_tail_128_rounds+2`. -/
def tail128Rounds_2 : List Instr :=
  [.xload .paddd .xmm1 (.sym (k 0)),
   .xload .paddd .xmm5 (.op (m .rbp 48)),
   .xload .paddd .xmm9 (.op (m .rbp 64)),
   .xload .paddd .xmm13 (.op (m .rbp 112)),
   .xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm4 (.op (m .rbp 48)),
   .xload .paddd .xmm8 (.op (m .rbp 64)),
   .xload .paddd .xmm12 (.op (m .rbp 96)),
   .vg (.movdquLoad .xmm3 (m .rsi 0)),
   .vg (.movdquLoad .xmm7 (m .rsi 16)),
   .vg (.movdquLoad .xmm11 (m .rsi 32)),
   .vg (.movdquLoad .xmm15 (m .rsi 48)),
   x (.bin .pxor .xmm1 .xmm3),
   x (.bin .pxor .xmm5 .xmm7),
   x (.bin .pxor .xmm9 .xmm11),
   x (.bin .pxor .xmm15 .xmm13),
   .vg (.movdquStore (m .rdi 0) .xmm1),
   .vg (.movdquStore (m .rdi 16) .xmm5),
   .vg (.movdquStore (m .rdi 32) .xmm9),
   .vg (.movdquStore (m .rdi 48) .xmm15),
   .vg (.alu .sub .rbx (.imm 64)),
   .lea .rsi (m .rsi 64),
   .lea .rdi (m .rdi 64)]

/-- aws-lc's `open_sse_tail+4`. -/
def tail_4 : List Instr :=
  [.xload .movdqa .xmm0 (.sym (k 0)),
   .movdqaLoad .xmm4 (m .rbp 48),
   .movdqaLoad .xmm8 (m .rbp 64),
   .movdqaLoad .xmm12 (m .rbp 96),
   .xload .paddd .xmm12 (.sym (k 112)),
   .movdqaStore (m .rbp 96) .xmm12,
   .vg (.alu .xor .r8 (.reg .r8)),
   .vg (.mov .rcx (.reg .rbx))]


def cmpq16Rcx : List Instr :=
  [.vg (.alu .cmp .rcx (.imm 16))]

/-- aws-lc's `open_sse_tail_64_rounds_and_x1hash`. -/
def tail64RoundsAndX1hash : List Instr :=
  PolyHashAd.addAt (mi .rsi .r8 0) ++
  PolyHashAd.mul ++
  [.vg (.alu .sub .rcx (.imm 16))]

/-- aws-lc's `open_sse_tail_64_rounds`. -/
def tail64Rounds : List Instr :=
  [.vg (.alu .add .r8 (.imm 16)),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 4),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 12),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 64)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 12),
   x (.shift .psrld .xmm4 20),
   x (.bin .pxor .xmm4 .xmm3),
   x (.bin .paddd .xmm0 .xmm4),
   x (.bin .pxor .xmm12 .xmm0),
   .xload .pshufb .xmm12 (.sym (k 32)),
   x (.bin .paddd .xmm8 .xmm12),
   x (.bin .pxor .xmm4 .xmm8),
   x (.bin .movdqa .xmm3 .xmm4),
   x (.shift .pslld .xmm3 7),
   x (.shift .psrld .xmm4 25),
   x (.bin .pxor .xmm4 .xmm3),
   x (.palignr .xmm4 .xmm4 12),
   x (.palignr .xmm8 .xmm8 8),
   x (.palignr .xmm12 .xmm12 4)]

/-- aws-lc's `open_sse_tail_64_rounds+1`. -/
def tail64Rounds_1 : List Instr :=
  [.vg (.alu .cmp .r8 (.imm 160))]

/-- aws-lc's `open_sse_tail_64_rounds+2`. -/
def tail64Rounds_2 : List Instr :=
  [.xload .paddd .xmm0 (.sym (k 0)),
   .xload .paddd .xmm4 (.op (m .rbp 48)),
   .xload .paddd .xmm8 (.op (m .rbp 64)),
   .xload .paddd .xmm12 (.op (m .rbp 96))]

/-- aws-lc's `open_sse_tail_64_dec_loop`. -/
def tail64DecLoop : List Instr :=
  [.vg (.alu .cmp .rbx (.imm 16))]

/-- aws-lc's `open_sse_tail_64_dec_loop+1`. -/
def tail64DecLoop_1 : List Instr :=
  [.vg (.alu .sub .rbx (.imm 16)),
   .vg (.movdquLoad .xmm3 (m .rsi 0)),
   x (.bin .pxor .xmm0 .xmm3),
   .vg (.movdquStore (m .rdi 0) .xmm0),
   .lea .rsi (m .rsi 16),
   .lea .rdi (m .rdi 16),
   x (.bin .movdqa .xmm0 .xmm4),
   x (.bin .movdqa .xmm4 .xmm8),
   x (.bin .movdqa .xmm8 .xmm12)]

/-- aws-lc's `open_sse_tail_16_init`. -/
def tail16Init : List Instr :=
  [x (.bin .movdqa .xmm1 .xmm0)]

/-- aws-lc's `open_sse_tail_16`. -/
def tail16 : List Instr :=
  [.vg (.alu .test .rbx (.reg .rbx))]

/-- aws-lc's `open_sse_tail_16+1`. -/
def tail16_1 : List Instr :=
  [x (.bin .pxor .xmm3 .xmm3),
   .lea .rsi (mi .rsi .rbx (-1)),
   .vg (.mov .r8 (.reg .rbx))]

/-- aws-lc's `open_sse_tail_16_compose`. -/
def tail16Compose : List Instr :=
  [x (.shift .pslldq .xmm3 1),
   .pinsrb .xmm3 (m .rsi 0) 0,
   .vg (.alu .sub .rsi (.imm 1)),
   .vg (.alu .sub .r8 (.imm 1))]

/-- aws-lc's `open_sse_tail_16_compose+1`. -/
def tail16Compose_1 : List Instr :=
  [.vg (.movqR .r13 .xmm3),
   .pextrq .r14 .xmm3 1,
   x (.bin .pxor .xmm3 .xmm1)]

/-- aws-lc's `open_sse_tail_16_extract`. -/
def tail16Extract : List Instr :=
  [.pextrb (m .rdi 0) .xmm3 0,
   x (.shift .psrldq .xmm3 1),
   .vg (.alu .add .rdi (.imm 1)),
   .vg (.alu .sub .rbx (.imm 1))]

/-- aws-lc's `open_sse_tail_16_extract+1`. -/
def tail16Extract_1 : List Instr :=
  PolyHashAd.addTail ++
  PolyHashAd.mul

/-- aws-lc's `open_sse_finalize`. -/
def finalize : List Instr :=
  PolyHashAd.addAt (m .rbp 32) ++
  PolyHashAd.mul ++
  [.vg (.mov .r13 (.reg .r10)),
   .vg (.mov .r14 (.reg .r11)),
   .vg (.mov .r15 (.reg .r12)),
   .vg (.alu .sub .r10 (.imm (-5))),
   .vg (.alu .sbb .r11 (.imm (-1))),
   .vg (.alu .sbb .r12 (.imm 3)),
   .vg (.cmov .b .r10 (.reg .r13)),
   .vg (.cmov .b .r11 (.reg .r14)),
   .vg (.cmov .b .r12 (.reg .r15)),
   .vg (.alu .add .r10 (.mem (m .rbp 16))),
   .vg (.alu .adc .r11 (.mem (m .rbp 24)))]

/-- rind's epilogue: aws-lc's, but returning the tag in `rax` and `rdx`. -/
def epilogue : List Instr :=
  [.vg (.mov .rax (.reg .r10)),
   .vg (.mov .rdx (.reg .r11)),
   .aluRsp .add 320,
   .pop .r15,
   .pop .r14,
   .pop .r13,
   .pop .r12,
   .pop .rbx,
   .pop .rbp]

end OpenSse

/-- The SSE4.1 half of aws-lc's `chacha20_poly1305_open`, but for its `ret`. -/
def openSse : Prog isa :=
  open OpenSse in
  seqs
    [.block prologue,
    .block entry_1,
    .ite (.be) -- open_sse_128
      (seqs
         [.block upTo128,
         .loop
           (.block upTo128Rounds)
           (.vg .ne),
         seqs
           [.block upTo128Rounds_1,
           PolyHashAd.prog],
         seqs
           [.block upTo128XorHash,
           .ite (.vg .b)
             (.block [])
             (.loop
                (seqs
                   [.block upTo128XorHash_1,
                   .block upTo128XorHash])
                (.vg .ae))]])
      (seqs
         [.block entry_2,
         .loop
           (.block initRounds)
           (.vg .ne),
         seqs
           [.block initRounds_1,
           PolyHashAd.prog],
         seqs
           [.block mainLoop,
           .ite (.vg .b)
             (.block [])
             (.loop
                (seqs
                   [seqs
                     [.block mainLoop_1,
                     .loop -- open_sse_main_loop_rounds
                       (seqs
                          [.loop
                            (.block mainLoopRounds)
                            (.ge),
                          .block mainLoopRounds_1])
                       (.g),
                     .block mainLoopRounds_2],
                   .block mainLoop])
                (.vg .ae))],
         .block tail,
         .ite (.vg .e)
           (.block [])
           (seqs
              [.block tail_1,
              .ite (.a)
                (seqs
                   [.block tail256,
                   .loop -- open_sse_tail_256_rounds_and_x1hash
                     (.block tail256RoundsAndX1hash)
                     (.vg .b),
                   .block tail256RoundsAndX1hash_1,
                   .loop
                     (.block tail256Hash)
                     (.vg .b),
                   .block tail256Hash_1])
                (seqs
                   [.block tail_2,
                   .ite (.a)
                     (seqs
                        [.block tail192,
                        .loop -- open_sse_tail_192_rounds
                          (seqs
                             [.block cmpqRcxR8,
                             .ite (.vg .ae)
                               (.block [])
                               (.block tail192RoundsAndX1hash),
                             .block tail192Rounds,
                             .block tail192Rounds_1])
                          (.vg .ne),
                        .block tail192Rounds_2,
                        .ite (.vg .b)
                          (.block [])
                          (seqs
                             [.block tail192Rounds_3,
                             .ite (.vg .b)
                               (.block [])
                               (.block tail192Rounds_4)]),
                        .block tail192Finish])
                     (seqs
                        [.block tail_3,
                        .ite (.a)
                          (seqs
                             [.block tail128,
                             .loop -- open_sse_tail_128_rounds
                               (seqs
                                  [.block cmpqRcxR8,
                                  .ite (.vg .ae)
                                    (.block [])
                                    (.block tail128RoundsAndX1hash),
                                  .block tail128Rounds,
                                  .block tail128Rounds_1])
                               (.vg .ne),
                             .block tail128Rounds_2])
                          (seqs
                             [.block tail_4,
                             .loop -- open_sse_tail_64_rounds
                               (seqs
                                  [.block cmpq16Rcx,
                                  .ite (.vg .b)
                                    (.block [])
                                    (.block tail64RoundsAndX1hash),
                                  .block tail64Rounds,
                                  .block tail64Rounds_1])
                               (.vg .ne),
                             .block tail64Rounds_2])])]),
              seqs
                [.block tail64DecLoop,
                .ite (.vg .b)
                  (.block [])
                  (.loop
                     (seqs
                        [.block tail64DecLoop_1,
                        .block tail64DecLoop])
                     (.vg .ae))],
              .block tail16Init])]),
    seqs
      [.block tail16,
      .ite (.vg .e)
        (.block [])
        (seqs
           [.block tail16_1,
           .loop
             (.block tail16Compose)
             (.vg .ne),
           .block tail16Compose_1,
           .loop
             (.block tail16Extract)
             (.vg .ne),
           .block tail16Extract_1]),
      .block finalize,
      .block epilogue]]

end Rind.X86_64.ChaCha20Poly1305
