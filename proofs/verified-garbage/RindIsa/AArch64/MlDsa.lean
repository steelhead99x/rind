-- Copyright (c) The mldsa-native project authors
-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

module
public import RindIsa.AArch64
@[expose] public section

/-! s2n-bignum's NEON ML-DSA multiply-accumulate blocks. The first row
advances both pointers by 64 bytes, so row i loads at 1024*i - 64. -/

namespace Rind.AArch64.MlDsa

open VG VG.AArch64

def products (op : SMulLong) : List Instr :=
  [.smulLong op false .v24 .v16 .v20, .smulLong op true .v25 .v16 .v20,
   .smulLong op false .v26 .v17 .v21, .smulLong op true .v27 .v17 .v21,
   .smulLong op false .v28 .v18 .v22, .smulLong op true .v29 .v18 .v22,
   .smulLong op false .v30 .v19 .v23, .smulLong op true .v31 .v19 .v23]

def row (off : Nat) : List Instr :=
  [.vg (.ldrq .v16 .x1 off),        .vg (.ldrq .v17 .x1 (off + 16)),
   .vg (.ldrq .v18 .x1 (off + 32)), .vg (.ldrq .v19 .x1 (off + 48)),
   .vg (.ldrq .v20 .x2 off),        .vg (.ldrq .v21 .x2 (off + 16)),
   .vg (.ldrq .v22 .x2 (off + 32)), .vg (.ldrq .v23 .x2 (off + 48))] ++ products .smlal

def reduce (d a b : VReg) : List Instr :=
  [.vg (.vop (.perm .uzp1 .s4 d a b)), .vg (.vop (.mul d d .v1)),
   .smulLong .smlsl false a d .v0, .smulLong .smlsl true b d .v0,
   .vg (.vop (.perm .uzp2 .s4 d a b))]

/-- The inline block of `mldsa_pointwise_acc_l{4,5,7}`, with x0 the
destination and x1 and x2 the two read-only vectors of polynomials. -/
def pointwiseAcc (rows : Nat) : Prog isa :=
  .seq (.block [
    .vg (.movz .w .x3 0xe001 0), .vg (.movk .w .x3 0x7f 1), .vg (.vop (.dup .s4 .v0 .x3)),
    .vg (.movz .w .x3 0x2001 0), .vg (.movk .w .x3 0x380 1), .vg (.vop (.dup .s4 .v1 .x3)),
    .vg (.movz .x .x3 64 0)])
    (.loop (.block (
      [.vg (.ldrq .v17 .x1 16), .vg (.ldrq .v18 .x1 32), .vg (.ldrq .v19 .x1 48), .ldrQPost .v16 .x1 64,
       .vg (.ldrq .v21 .x2 16), .vg (.ldrq .v22 .x2 32), .vg (.ldrq .v23 .x2 48), .ldrQPost .v20 .x2 64] ++
      products .smull ++
      (List.range (rows - 1)).flatMap (fun i => row (960 + 1024 * i)) ++
      reduce .v16 .v24 .v25 ++ reduce .v17 .v26 .v27 ++
      reduce .v18 .v28 .v29 ++ reduce .v19 .v30 .v31 ++
      [.vg (.strq .v17 .x0 16), .vg (.strq .v18 .x0 32), .vg (.strq .v19 .x0 48), .strQPost .v16 .x0 64,
       .subsImm .x3 .x3 4])) (.vg (.nonzero .x .x3)))

end Rind.AArch64.MlDsa
