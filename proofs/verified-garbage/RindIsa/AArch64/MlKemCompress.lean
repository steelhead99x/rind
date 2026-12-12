-- Copyright (c) The mlkem-native project authors
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

module
public import RindIsa.AArch64
@[expose] public section

/-!
# mlkem-native's NEON ciphertext compression

Each body in `low/aarch64/mlkem_native/mlkem_poly_compress_d*_aarch64_asm.s`
reads a polynomial at X1 and writes at X0. Only d5 reads a table, at X2.
The d4 and d5 loops execute four times. The d10 and d11 bodies unroll all
four groups and overlap their stores to pack the output, ending each group
with a shorter stride. `function` appends RET for the release byte check.
-/

namespace Rind.AArch64.MlKemCompress

open VG VG.AArch64

def vop (o : VOp) : Instr := .vg (.vop o)

/-- The 64 coefficients of one group occupy v0 through v7. -/
def inputs : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7]

/-- Pack the two nibbles of each byte. X1 advances at the first LDP. -/
def d4 : Prog isa :=
  .seq (.block [.vg (.movz .w .x3 0x9d8 0), vop (.dup .h8 .v24 .x3), .moviB .v25 8,
                .vg (.movz .x .x2 4 0)])
    (.loop (.block <|
      [.ldpQPost .v0 .v1 .x1 128, .ldpQ .v2 .v3 .x1 (-96),
       .ldpQ .v4 .v5 .x1 (-64), .ldpQ .v6 .v7 .x1 (-32)] ++
      inputs.map (fun r => vop (.mulH .sqdmulh r r .v24)) ++
      [vop (.perm .uzp1 .b16 .v16 .v0 .v1), vop (.perm .uzp1 .b16 .v17 .v2 .v3),
       vop (.perm .uzp1 .b16 .v20 .v16 .v17), vop (.perm .uzp2 .b16 .v21 .v16 .v17),
       vop (.perm .uzp1 .b16 .v18 .v4 .v5), vop (.perm .uzp1 .b16 .v19 .v6 .v7),
       vop (.perm .uzp1 .b16 .v22 .v18 .v19), vop (.perm .uzp2 .b16 .v23 .v18 .v19),
       vop (.add .b16 .v20 .v20 .v25), vop (.add .b16 .v21 .v21 .v25),
       vop (.shift .sri .b16 .v21 .v20 4),
       vop (.add .b16 .v22 .v22 .v25), vop (.add .b16 .v23 .v23 .v25),
       vop (.shift .sri .b16 .v23 .v22 4),
       .st1 1 .b16 .v21 .x0 true, .st1 1 .b16 .v23 .x0 true, .subsImm .x2 .x2 1])
      (.vg (.nonzero .x .x2)))

/-- Load four pairs of registers, separating even and odd elements. -/
def loadPairs (a : VArr) : List Instr :=
  [.ld2Post a .v0 .x1, .ld2Post a .v2 .x1, .ld2Post a .v4 .x1, .ld2Post a .v6 .x1]

/-- Interleave two vectors of five-bit values into 40 bits per doubleword. -/
def pack5 (r tmp : VReg) : List Instr :=
  [vop (.shift .sli .h8 r r.succ 5), vop (.perm .trn2 .h8 tmp r r),
   vop (.shift .sli .s4 r tmp 10), vop (.perm .trn2 .s4 tmp r r),
   vop (.shift .sli .d2 r tmp 20)]

/-- Pack each group into 8 + 16 + 16 bytes using the multiplier and shuffle in v29 and v30. -/
def d5 : Prog isa :=
  .seq (.block [.ld1 2 .b16 .v29 .x2 false, .vg (.movz .x .x3 4 0)])
    (.loop (.block <|
      loadPairs .h8 ++ inputs.map (fun r => vop (.mulH .sqrdmulh r r .v29)) ++
      pack5 .v0 .v16 ++ pack5 .v2 .v17 ++ pack5 .v4 .v18 ++ pack5 .v6 .v19 ++
      [vop (.tbl .v0 .v0 .v30), vop (.tbl .v2 .v2 .v30),
       vop (.tbl .v4 .v4 .v30), vop (.tbl .v6 .v6 .v30),
       vop (.ext .v20 .v0 .v2 10), vop (.ext .v20 .v20 .v4 4), vop (.ext .v21 .v4 .v6 10),
       .st1B8Post .v0 .x0, .st1 1 .b16 .v20 .x0 true, .st1 1 .b16 .v21 .x0 true, .subsImm .x3 .x3 1])
      (.vg (.nonzero .x .x3)))

/-- Widen and scale eight coefficients, then pack four per doubleword. -/
def pack (d : Nat) (r : VReg) : List Instr :=
  [vop (.perm .trn2 .h8 .v16 r .v24), vop (.perm .trn1 .h8 r r .v24),
   .sqrdmulhS r r .v25, .sqrdmulhS .v16 .v16 .v25,
   vop (.shift .sli .s4 r .v16 d), vop (.perm .trn2 .s4 .v16 r .v24),
   vop (.shift .sli .d2 r .v16 (2 * d))]

/-- Back up after a full store so the next store overwrites the excess. -/
def store (back : Nat) (r : VReg) : List Instr :=
  [.st1 1 .b16 r .x0 true, .vg (.subImm .x .x0 .x0 back)]

/-- Four unrolled groups of 80 bytes. -/
def d10 : Prog isa := .block <|
  [vop (.movi0 .v24), .vg (.movz .x .x3 0x6ed0 0), .vg (.movk .x .x3 0x275f 1),
   vop (.dup .s4 .v25 .x3),
   .vg (.movz .x .x3 0x0100 0), .vg (.movk .x .x3 0x0302 1),
   .vg (.movk .x .x3 0x0804 2), .vg (.movk .x .x3 0x0a09 3),
   .vg (.movz .x .x4 0x0c0b 0), .vg (.movk .x .x4 0x0804 1),
   .vg (.movk .x .x4 0x0a09 2), .vg (.movk .x .x4 0x0c0b 3),
   vop (.dup .d2 .v26 .x3), vop (.dup .d2 .v16 .x4), vop (.perm .zip1 .d2 .v26 .v26 .v16)] ++
  (List.range 4).flatMap fun i =>
    inputs.map (fun r => .vg (.ldrq r .x1 (128 * i + 16 * r.index))) ++
    inputs.flatMap (fun r => pack 10 r ++ [vop (.tbl r r .v26)]) ++
    [vop (.ext .v17 .v6 .v7 10)] ++ (inputs.take 6).flatMap (store 6) ++
    store 12 .v6 ++ [.st1 1 .b16 .v17 .x0 true]

/-- Join the 44-bit groups into two 88-bit strings. -/
def pack11 (r lo hi : VReg) : List Instr :=
  pack 11 r ++ pack 11 r.succ ++
  [vop (.shift .sli .d2 r r.succ 44), vop (.shift .ushr .d2 r.succ r.succ 20),
   vop (.perm .zip1 .d2 lo r r.succ), vop (.perm .zip2 .d2 hi r r.succ)]

/-- Four unrolled groups of 88 bytes. The final two stores overlap by five bytes. -/
def d11 : Prog isa := .block <|
  [vop (.movi0 .v24), .vg (.movz .x .x3 0xdda0 0), .vg (.movk .x .x3 0x4ebe 1),
   vop (.dup .s4 .v25 .x3)] ++
  (List.replicate 4 <|
    loadPairs .d2 ++ pack11 .v0 .v17 .v18 ++ pack11 .v2 .v19 .v20 ++
    pack11 .v4 .v21 .v22 ++ pack11 .v6 .v23 .v26 ++ [vop (.ext .v27 .v26 .v26 3)] ++
    ([.v17, .v18, .v19, .v20, .v21, .v22, .v23] : List VReg).flatMap (store 5) ++
    [.st1B8Post .v26 .x0, .vg (.subImm .x .x0 .x0 5), .st1B8Post .v27 .x0]).flatten

end Rind.AArch64.MlKemCompress
