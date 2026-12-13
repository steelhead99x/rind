-- Copyright (c) The mlkem-native project authors
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

module
public import RindIsa.X86_64
@[expose] public section

/-!
# mlkem-native's AVX2 ciphertext compression

The four bodies in `low/x86_64/aws_lc/mlkem_poly_compress_d*_avx2_asm.linux.s`.
Each compresses one polynomial from RSI to RDI using the table at RDX.
All repetitions are unrolled. The body includes rind's VZEROUPPER, and
`RindIsa.Proven` appends the plain RET for the release byte check.
-/

namespace Rind.X86_64.MlKemCompress

open VG VG.X86_64

def vop (o : VOp) : Instr := .vg (.vop o)

def load (r : XReg) (base : Reg) (off : Nat) : Instr :=
  .vmovdqaLoad .l256 r (.op { base, disp := off })

def out (off : Nat) : MemOp := { base := .rdi, disp := off }

/-- Broadcast an immediate through EAX to all eight doublewords. -/
def broadcast (r : XReg) (v : BitVec 32) : List Instr :=
  [.vg (.mov32 .rax (.imm v)), .vmovd r .rax, vop (.vpbroadcastd .l256 r r)]

/-- In the 4- and 5-bit routines, scale each input register then mask it. -/
def scale (rs : List XReg) : List Instr :=
  rs.map (fun r => vop (.vbin .vpmulhw .l256 r r .xmm0)) ++
  rs.map (fun r => vop (.vbin .vpmulhrsw .l256 r r .xmm1)) ++
  rs.map (fun r => vop (.vbin .vpand .l256 r r .xmm2))

/-- Pack 64 coefficients into 32 bytes per group. -/
def d4 : Prog isa := .block <|
  broadcast .xmm0 0x4ebf4ebf ++ broadcast .xmm1 0x02000200 ++
  broadcast .xmm2 0x000f000f ++ broadcast .xmm3 0x10011001 ++
  [load .xmm4 .rdx 0] ++
  (List.range 4).flatMap (fun i =>
    [load .xmm5 .rsi (128 * i), load .xmm6 .rsi (128 * i + 32),
     load .xmm7 .rsi (128 * i + 64), load .xmm8 .rsi (128 * i + 96)] ++
    scale [.xmm5, .xmm6, .xmm7, .xmm8] ++
    [.vpackuswb .xmm5 .xmm5 .xmm6, .vpackuswb .xmm7 .xmm7 .xmm8,
     .vpmaddubsw .xmm5 .xmm5 .xmm3, .vpmaddubsw .xmm7 .xmm7 .xmm3,
     .vpackuswb .xmm5 .xmm5 .xmm7, vop (.vpermd .xmm5 .xmm4 .xmm5),
     .vg (.vmovdquStore .l256 (out (32 * i)) .xmm5)]) ++
  [vop .vzeroupper]

/-- Pack 32 coefficients into 16 + 4 bytes per group. -/
def d5 : Prog isa := .block <|
  broadcast .xmm0 0x4ebf4ebf ++ broadcast .xmm1 0x04000400 ++
  broadcast .xmm2 0x001f001f ++ broadcast .xmm3 0x20012001 ++ broadcast .xmm4 0x04000001 ++
  [.vg (.mov32 .rax (.imm 12)), vop (.vmovq .xmm5 .rax),
   vop (.vpbroadcastq .l256 .xmm5 .xmm5), load .xmm6 .rdx 0] ++
  (List.range 8).flatMap (fun i =>
    [load .xmm7 .rsi (64 * i), load .xmm8 .rsi (64 * i + 32)] ++ scale [.xmm7, .xmm8] ++
    [.vpackuswb .xmm7 .xmm7 .xmm8, .vpmaddubsw .xmm7 .xmm7 .xmm3,
     vop (.vbin .vpmaddwd .l256 .xmm7 .xmm7 .xmm4),
     vop (.vvar .vpsllvd .l256 .xmm7 .xmm7 .xmm5),
     vop (.vvar .vpsrlvq .l256 .xmm7 .xmm7 .xmm5),
     vop (.vbin .vpshufb .l256 .xmm7 .xmm7 .xmm6),
     vop (.vextracti128 .xmm8 .xmm7 1), .vpblendvb .xmm7 .xmm7 .xmm8 .xmm6,
     .vg (.vmovdquStore .l128 (out (20 * i)) .xmm7), .vmovdStore (out (20 * i + 16)) .xmm8]) ++
  [vop .vzeroupper]

/-- The 10- and 11-bit routines' constants and first table load. -/
def setup (bias rounding mask : BitVec 32) (weights : BitVec 64) (shift : BitVec 32) : List Instr :=
  broadcast .xmm0 0x4ebf4ebf ++ [vop (.vshift .psllw .l256 .xmm1 .xmm0 3)] ++
  broadcast .xmm2 bias ++ broadcast .xmm3 rounding ++ broadcast .xmm4 mask ++
  [.vg (.movImm64 .rax weights), vop (.vmovq .xmm5 .rax), vop (.vpbroadcastq .l256 .xmm5 .xmm5),
   .vg (.mov32 .rax (.imm shift)), vop (.vmovq .xmm6 .rax), vop (.vpbroadcastq .l256 .xmm6 .xmm6),
   load .xmm7 .rdx 0]

/-- Scale and combine pairs of coefficients before packing the output bytes. -/
def pairs (i : Nat) (x y z : XReg) : List Instr :=
  [load x .rsi (32 * i),
   vop (.vbin .vpmullw .l256 y x .xmm1),
   vop (.vbin .vpaddw .l256 z x .xmm2),
   vop (.vshift .psllw .l256 x x 3),
   vop (.vbin .vpmulhw .l256 x x .xmm0),
   vop (.vbin .vpsubw .l256 z y z),
   vop (.vbin .vpandn .l256 y y z),
   vop (.vshift .psrlw .l256 y y 15),
   vop (.vbin .vpsubw .l256 x x y),
   vop (.vbin .vpmulhrsw .l256 x x .xmm3),
   vop (.vbin .vpand .l256 x x .xmm4),
   vop (.vbin .vpmaddwd .l256 x x .xmm5),
   vop (.vvar .vpsllvd .l256 x x .xmm6)]

/-- Pack 16 coefficients into 16 + 4 bytes per group. -/
def d10 : Prog isa := .block <|
  setup 0x000f000f 0x10001000 0x03ff03ff 0x0400000104000001 12 ++
  (List.range 16).flatMap (fun i =>
    pairs i .xmm8 .xmm9 .xmm10 ++
    [vop (.vshift .psrlq .l256 .xmm8 .xmm8 12),
     vop (.vbin .vpshufb .l256 .xmm8 .xmm8 .xmm7),
     vop (.vextracti128 .xmm9 .xmm8 1), vop (.vpblendw .l128 .xmm8 .xmm8 .xmm9 0xe0),
     .vg (.vmovdquStore .l128 (out (20 * i)) .xmm8), .vmovdStore (out (20 * i + 16)) .xmm9]) ++
  [vop .vzeroupper]

/-- Pack 16 coefficients into 16 + 4 + 2 bytes per group. -/
def d11 : Prog isa := .block <|
  setup 0x00240024 0x20002000 0x07ff07ff 0x0800000108000001 10 ++ [load .xmm8 .rdx 32] ++
  (List.range 16).flatMap (fun i =>
    pairs i .xmm9 .xmm10 .xmm11 ++
    [vop (.vshift .psrldq .l256 .xmm10 .xmm9 8),
     vop (.vvar .vpsrlvq .l256 .xmm9 .xmm9 .xmm7),
     vop (.vshift .psllq .l256 .xmm10 .xmm10 34),
     vop (.vbin .vpaddq .l256 .xmm9 .xmm9 .xmm10),
     vop (.vbin .vpshufb .l256 .xmm9 .xmm9 .xmm8),
     vop (.vextracti128 .xmm10 .xmm9 1), .vpblendvb .xmm9 .xmm9 .xmm10 .xmm8,
     .vg (.vmovdquStore .l128 (out (22 * i)) .xmm9), .vmovdStore (out (22 * i + 16)) .xmm10,
     .vpextrw (out (22 * i + 20)) .xmm10 2]) ++
  [vop .vzeroupper]

end Rind.X86_64.MlKemCompress
