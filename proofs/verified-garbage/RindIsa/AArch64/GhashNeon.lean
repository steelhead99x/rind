-- Copyright 2010-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.AArch64
@[expose] public section

/-! aws-lc's AArch64 NEON GHASH, as emitted by rind's Linux release build.
`admin/prove lean` compares the instructions, relocations and masks with
this program, and `admin/prove vg` cosimulates its instructions. -/

namespace Rind.AArch64.GhashNeon

open VG VG.AArch64

def masksName := "MASKS"

def masks : List (BitVec 32) :=
  [0xffffffff, 0x0000ffff, 0xffffffff, 0, 0x0000ffff, 0, 0, 0]

def vop (o : VOp) : Instr := .vg (.vop o)

/-- One 64-bit carryless product assembled from eight byte-lane PMULLs. -/
def product (d h x : VReg) : List Instr :=
  [.ext8 .v16 h h 1,
   vop (.pmull8 false .v16 .v16 x),
   .ext8 d x x 1,
   vop (.pmull8 false d h d),
   .ext8 .v17 h h 2,
   vop (.pmull8 false .v17 .v17 x),
   .ext8 .v19 x x 2,
   vop (.pmull8 false .v19 h .v19),
   .ext8 .v18 h h 3,
   vop (.logic .eor .v16 .v16 d),
   vop (.pmull8 false .v18 .v18 x),
   .ext8 d x x 3,
   vop (.logic .eor .v17 .v17 .v19),
   vop (.pmull8 false d h d),
   .ext8 .v19 x x 4,
   vop (.logic .eor .v18 .v18 d),
   vop (.pmull8 false .v19 h .v19),
   vop (.perm .zip1 .d2 .v20 .v16 .v17),
   vop (.perm .zip1 .d2 .v22 .v18 .v19),
   vop (.perm .zip2 .d2 .v21 .v16 .v17),
   vop (.perm .zip2 .d2 .v23 .v18 .v19),
   vop (.logic .eor .v20 .v20 .v21),
   vop (.logic .eor .v22 .v22 .v23),
   vop (.logic .and .v21 .v21 .v24),
   vop (.logic .and .v23 .v23 .v25),
   vop (.logic .eor .v20 .v20 .v21),
   vop (.logic .eor .v22 .v22 .v23),
   vop (.perm .zip1 .d2 .v16 .v20 .v21),
   vop (.perm .zip1 .d2 .v18 .v22 .v23),
   vop (.perm .zip2 .d2 .v17 .v20 .v21),
   vop (.perm .zip2 .d2 .v19 .v22 .v23),
   vop (.ext .v16 .v16 .v16 15),
   vop (.ext .v17 .v17 .v17 14),
   vop (.pmull8 false d h x),
   vop (.ext .v19 .v19 .v19 12),
   vop (.ext .v18 .v18 .v18 13),
   vop (.logic .eor .v16 .v16 .v17),
   vop (.logic .eor .v18 .v18 .v19),
   vop (.logic .eor d d .v16),
   vop (.logic .eor d d .v18)]

/-- The three Karatsuba products and the reduction for one input block. -/
def block : List Instr :=
  [.ld1 1 .b16 .v3 .x2 true,
   vop (.rev .rev64b .v3 .v3),
   vop (.ext .v3 .v3 .v3 8),
   vop (.logic .eor .v3 .v3 .v0),
   vop (.insE .d2 .v4 0 .v3 1)] ++
  product .v0 .v5 .v3 ++ [.eor8 .v3 .v3 .v4] ++ product .v1 .v7 .v3 ++ product .v2 .v6 .v4 ++
  [vop (.ext .v16 .v0 .v2 8),
   vop (.logic .eor .v1 .v1 .v0),
   vop (.logic .eor .v1 .v1 .v2),
   vop (.logic .eor .v1 .v1 .v16),
   vop (.insE .d2 .v0 1 .v1 0),
   vop (.shift .shl .d2 .v17 .v0 57),
   vop (.shift .shl .d2 .v18 .v0 62),
   vop (.logic .eor .v18 .v18 .v17),
   vop (.shift .shl .d2 .v17 .v0 63),
   vop (.logic .eor .v18 .v18 .v17),
   vop (.logic .eor .v18 .v18 .v1),
   vop (.insE .d2 .v0 1 .v18 0),
   vop (.insE .d2 .v2 0 .v18 1),
   vop (.shift .ushr .d2 .v18 .v0 1),
   vop (.logic .eor .v2 .v2 .v0),
   vop (.logic .eor .v0 .v0 .v18),
   vop (.shift .ushr .d2 .v18 .v18 6),
   vop (.shift .ushr .d2 .v0 .v0 1),
   vop (.logic .eor .v0 .v0 .v2),
   vop (.logic .eor .v0 .v0 .v18),
   .subsImm .x3 .x3 16]

/-- Hash blocks until the public byte count reaches zero, then store Xi. -/
def prog : Prog isa :=
  .seq (.block [.ld1 1 .b16 .v0 .x0 false, .ld1D .v5 .x1 true, .ld1D .v6 .x1 false,
    .vg (.adrSym .x9 masksName), .ld1 2 .d2 .v24 .x9 false,
    vop (.rev .rev64b .v0 .v0), vop (.ext .v0 .v0 .v0 8), .eor8 .v7 .v5 .v6])
    (.seq (.loop (.block block) (.flags .ne))
      (.block [vop (.rev .rev64b .v0 .v0), vop (.ext .v0 .v0 .v0 8), .st1 1 .b16 .v0 .x0 false]))

end Rind.AArch64.GhashNeon
