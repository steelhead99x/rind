(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * Copyright (c) The mldsa-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC
 *)

(* ========================================================================= *)
(* Pointwise multiplication and accumulation of polynomials in ML-DSA NTT    *)
(* ========================================================================= *)

(* s2n-bignum's arm/proofs/mldsa_pointwise_acc_l7.ml, up to its correctness
   proof, about the asm! block in rind's
   low::aarch64::mldsa_pointwise_acc_l7::mldsa_pointwise_acc_l7, without
   upstream's hypothesis that the two inputs do not overlap, which the Rust
   wrapper's two shared borrows do not promise. The routine only reads them.
   Where upstream's tactic steps through all 16 iterations of the loop at
   once, MLDSA_POINTWISE_ACC_L7_BODY steps through one, and
   aarch64/mldsa_pointwise_acc_lib.ml carries it around the loop, which
   needs no disjointness either. See UPSTREAM.md, "s2n-bignum's ML-DSA
   pointwise multiplication theorems assume disjoint inputs".

   The block is upstream's routine without its final RET, since the Rust
   function around it returns, so the theorem ends where the block does. *)

needs "arm/proofs/base.ml";;
needs "common/mlkem_mldsa.ml";;
needs "aarch64/mldsa_pointwise_acc_lib.ml";;

(* admin/prove writes the block's bytes, as rind's release build emits them,
   to aarch64/mldsa_pointwise_acc_l7.bin, and the definition fails unless
   they are these. *)
let mldsa_pointwise_acc_l7_mc = define_assert_word_list "mldsa_pointwise_acc_l7_mc"
  (term_of_bytes (load_file "aarch64/mldsa_pointwise_acc_l7.bin"))
[
  0x529c0023;       (* arm_MOV W3 (rvalue (word 57345)) *)
  0x72a00fe3;       (* arm_MOVK W3 (word 127) 16 *)
  0x4e040c60;       (* arm_DUP_GEN Q0 X3 32 128 *)
  0x52840023;       (* arm_MOV W3 (rvalue (word 8193)) *)
  0x72a07003;       (* arm_MOVK W3 (word 896) 16 *)
  0x4e040c61;       (* arm_DUP_GEN Q1 X3 32 128 *)
  0xd2800803;       (* arm_MOV X3 (rvalue (word 64)) *)
  0x3dc00431;       (* arm_LDR Q17 X1 (Immediate_Offset (word 16)) *)
  0x3dc00832;       (* arm_LDR Q18 X1 (Immediate_Offset (word 32)) *)
  0x3dc00c33;       (* arm_LDR Q19 X1 (Immediate_Offset (word 48)) *)
  0x3cc40430;       (* arm_LDR Q16 X1 (Postimmediate_Offset (word 64)) *)
  0x3dc00455;       (* arm_LDR Q21 X2 (Immediate_Offset (word 16)) *)
  0x3dc00856;       (* arm_LDR Q22 X2 (Immediate_Offset (word 32)) *)
  0x3dc00c57;       (* arm_LDR Q23 X2 (Immediate_Offset (word 48)) *)
  0x3cc40454;       (* arm_LDR Q20 X2 (Postimmediate_Offset (word 64)) *)
  0x0eb4c218;       (* arm_SMULL_VEC Q24 Q16 Q20 32 *)
  0x4eb4c219;       (* arm_SMULL2_VEC Q25 Q16 Q20 32 *)
  0x0eb5c23a;       (* arm_SMULL_VEC Q26 Q17 Q21 32 *)
  0x4eb5c23b;       (* arm_SMULL2_VEC Q27 Q17 Q21 32 *)
  0x0eb6c25c;       (* arm_SMULL_VEC Q28 Q18 Q22 32 *)
  0x4eb6c25d;       (* arm_SMULL2_VEC Q29 Q18 Q22 32 *)
  0x0eb7c27e;       (* arm_SMULL_VEC Q30 Q19 Q23 32 *)
  0x4eb7c27f;       (* arm_SMULL2_VEC Q31 Q19 Q23 32 *)
  0x3dc0f030;       (* arm_LDR Q16 X1 (Immediate_Offset (word 960)) *)
  0x3dc0f431;       (* arm_LDR Q17 X1 (Immediate_Offset (word 976)) *)
  0x3dc0f832;       (* arm_LDR Q18 X1 (Immediate_Offset (word 992)) *)
  0x3dc0fc33;       (* arm_LDR Q19 X1 (Immediate_Offset (word 1008)) *)
  0x3dc0f054;       (* arm_LDR Q20 X2 (Immediate_Offset (word 960)) *)
  0x3dc0f455;       (* arm_LDR Q21 X2 (Immediate_Offset (word 976)) *)
  0x3dc0f856;       (* arm_LDR Q22 X2 (Immediate_Offset (word 992)) *)
  0x3dc0fc57;       (* arm_LDR Q23 X2 (Immediate_Offset (word 1008)) *)
  0x0eb48218;       (* arm_SMLAL_VEC Q24 Q16 Q20 32 *)
  0x4eb48219;       (* arm_SMLAL2_VEC Q25 Q16 Q20 32 *)
  0x0eb5823a;       (* arm_SMLAL_VEC Q26 Q17 Q21 32 *)
  0x4eb5823b;       (* arm_SMLAL2_VEC Q27 Q17 Q21 32 *)
  0x0eb6825c;       (* arm_SMLAL_VEC Q28 Q18 Q22 32 *)
  0x4eb6825d;       (* arm_SMLAL2_VEC Q29 Q18 Q22 32 *)
  0x0eb7827e;       (* arm_SMLAL_VEC Q30 Q19 Q23 32 *)
  0x4eb7827f;       (* arm_SMLAL2_VEC Q31 Q19 Q23 32 *)
  0x3dc1f030;       (* arm_LDR Q16 X1 (Immediate_Offset (word 1984)) *)
  0x3dc1f431;       (* arm_LDR Q17 X1 (Immediate_Offset (word 2000)) *)
  0x3dc1f832;       (* arm_LDR Q18 X1 (Immediate_Offset (word 2016)) *)
  0x3dc1fc33;       (* arm_LDR Q19 X1 (Immediate_Offset (word 2032)) *)
  0x3dc1f054;       (* arm_LDR Q20 X2 (Immediate_Offset (word 1984)) *)
  0x3dc1f455;       (* arm_LDR Q21 X2 (Immediate_Offset (word 2000)) *)
  0x3dc1f856;       (* arm_LDR Q22 X2 (Immediate_Offset (word 2016)) *)
  0x3dc1fc57;       (* arm_LDR Q23 X2 (Immediate_Offset (word 2032)) *)
  0x0eb48218;       (* arm_SMLAL_VEC Q24 Q16 Q20 32 *)
  0x4eb48219;       (* arm_SMLAL2_VEC Q25 Q16 Q20 32 *)
  0x0eb5823a;       (* arm_SMLAL_VEC Q26 Q17 Q21 32 *)
  0x4eb5823b;       (* arm_SMLAL2_VEC Q27 Q17 Q21 32 *)
  0x0eb6825c;       (* arm_SMLAL_VEC Q28 Q18 Q22 32 *)
  0x4eb6825d;       (* arm_SMLAL2_VEC Q29 Q18 Q22 32 *)
  0x0eb7827e;       (* arm_SMLAL_VEC Q30 Q19 Q23 32 *)
  0x4eb7827f;       (* arm_SMLAL2_VEC Q31 Q19 Q23 32 *)
  0x3dc2f030;       (* arm_LDR Q16 X1 (Immediate_Offset (word 3008)) *)
  0x3dc2f431;       (* arm_LDR Q17 X1 (Immediate_Offset (word 3024)) *)
  0x3dc2f832;       (* arm_LDR Q18 X1 (Immediate_Offset (word 3040)) *)
  0x3dc2fc33;       (* arm_LDR Q19 X1 (Immediate_Offset (word 3056)) *)
  0x3dc2f054;       (* arm_LDR Q20 X2 (Immediate_Offset (word 3008)) *)
  0x3dc2f455;       (* arm_LDR Q21 X2 (Immediate_Offset (word 3024)) *)
  0x3dc2f856;       (* arm_LDR Q22 X2 (Immediate_Offset (word 3040)) *)
  0x3dc2fc57;       (* arm_LDR Q23 X2 (Immediate_Offset (word 3056)) *)
  0x0eb48218;       (* arm_SMLAL_VEC Q24 Q16 Q20 32 *)
  0x4eb48219;       (* arm_SMLAL2_VEC Q25 Q16 Q20 32 *)
  0x0eb5823a;       (* arm_SMLAL_VEC Q26 Q17 Q21 32 *)
  0x4eb5823b;       (* arm_SMLAL2_VEC Q27 Q17 Q21 32 *)
  0x0eb6825c;       (* arm_SMLAL_VEC Q28 Q18 Q22 32 *)
  0x4eb6825d;       (* arm_SMLAL2_VEC Q29 Q18 Q22 32 *)
  0x0eb7827e;       (* arm_SMLAL_VEC Q30 Q19 Q23 32 *)
  0x4eb7827f;       (* arm_SMLAL2_VEC Q31 Q19 Q23 32 *)
  0x3dc3f030;       (* arm_LDR Q16 X1 (Immediate_Offset (word 4032)) *)
  0x3dc3f431;       (* arm_LDR Q17 X1 (Immediate_Offset (word 4048)) *)
  0x3dc3f832;       (* arm_LDR Q18 X1 (Immediate_Offset (word 4064)) *)
  0x3dc3fc33;       (* arm_LDR Q19 X1 (Immediate_Offset (word 4080)) *)
  0x3dc3f054;       (* arm_LDR Q20 X2 (Immediate_Offset (word 4032)) *)
  0x3dc3f455;       (* arm_LDR Q21 X2 (Immediate_Offset (word 4048)) *)
  0x3dc3f856;       (* arm_LDR Q22 X2 (Immediate_Offset (word 4064)) *)
  0x3dc3fc57;       (* arm_LDR Q23 X2 (Immediate_Offset (word 4080)) *)
  0x0eb48218;       (* arm_SMLAL_VEC Q24 Q16 Q20 32 *)
  0x4eb48219;       (* arm_SMLAL2_VEC Q25 Q16 Q20 32 *)
  0x0eb5823a;       (* arm_SMLAL_VEC Q26 Q17 Q21 32 *)
  0x4eb5823b;       (* arm_SMLAL2_VEC Q27 Q17 Q21 32 *)
  0x0eb6825c;       (* arm_SMLAL_VEC Q28 Q18 Q22 32 *)
  0x4eb6825d;       (* arm_SMLAL2_VEC Q29 Q18 Q22 32 *)
  0x0eb7827e;       (* arm_SMLAL_VEC Q30 Q19 Q23 32 *)
  0x4eb7827f;       (* arm_SMLAL2_VEC Q31 Q19 Q23 32 *)
  0x3dc4f030;       (* arm_LDR Q16 X1 (Immediate_Offset (word 5056)) *)
  0x3dc4f431;       (* arm_LDR Q17 X1 (Immediate_Offset (word 5072)) *)
  0x3dc4f832;       (* arm_LDR Q18 X1 (Immediate_Offset (word 5088)) *)
  0x3dc4fc33;       (* arm_LDR Q19 X1 (Immediate_Offset (word 5104)) *)
  0x3dc4f054;       (* arm_LDR Q20 X2 (Immediate_Offset (word 5056)) *)
  0x3dc4f455;       (* arm_LDR Q21 X2 (Immediate_Offset (word 5072)) *)
  0x3dc4f856;       (* arm_LDR Q22 X2 (Immediate_Offset (word 5088)) *)
  0x3dc4fc57;       (* arm_LDR Q23 X2 (Immediate_Offset (word 5104)) *)
  0x0eb48218;       (* arm_SMLAL_VEC Q24 Q16 Q20 32 *)
  0x4eb48219;       (* arm_SMLAL2_VEC Q25 Q16 Q20 32 *)
  0x0eb5823a;       (* arm_SMLAL_VEC Q26 Q17 Q21 32 *)
  0x4eb5823b;       (* arm_SMLAL2_VEC Q27 Q17 Q21 32 *)
  0x0eb6825c;       (* arm_SMLAL_VEC Q28 Q18 Q22 32 *)
  0x4eb6825d;       (* arm_SMLAL2_VEC Q29 Q18 Q22 32 *)
  0x0eb7827e;       (* arm_SMLAL_VEC Q30 Q19 Q23 32 *)
  0x4eb7827f;       (* arm_SMLAL2_VEC Q31 Q19 Q23 32 *)
  0x3dc5f030;       (* arm_LDR Q16 X1 (Immediate_Offset (word 6080)) *)
  0x3dc5f431;       (* arm_LDR Q17 X1 (Immediate_Offset (word 6096)) *)
  0x3dc5f832;       (* arm_LDR Q18 X1 (Immediate_Offset (word 6112)) *)
  0x3dc5fc33;       (* arm_LDR Q19 X1 (Immediate_Offset (word 6128)) *)
  0x3dc5f054;       (* arm_LDR Q20 X2 (Immediate_Offset (word 6080)) *)
  0x3dc5f455;       (* arm_LDR Q21 X2 (Immediate_Offset (word 6096)) *)
  0x3dc5f856;       (* arm_LDR Q22 X2 (Immediate_Offset (word 6112)) *)
  0x3dc5fc57;       (* arm_LDR Q23 X2 (Immediate_Offset (word 6128)) *)
  0x0eb48218;       (* arm_SMLAL_VEC Q24 Q16 Q20 32 *)
  0x4eb48219;       (* arm_SMLAL2_VEC Q25 Q16 Q20 32 *)
  0x0eb5823a;       (* arm_SMLAL_VEC Q26 Q17 Q21 32 *)
  0x4eb5823b;       (* arm_SMLAL2_VEC Q27 Q17 Q21 32 *)
  0x0eb6825c;       (* arm_SMLAL_VEC Q28 Q18 Q22 32 *)
  0x4eb6825d;       (* arm_SMLAL2_VEC Q29 Q18 Q22 32 *)
  0x0eb7827e;       (* arm_SMLAL_VEC Q30 Q19 Q23 32 *)
  0x4eb7827f;       (* arm_SMLAL2_VEC Q31 Q19 Q23 32 *)
  0x4e991b10;       (* arm_UZP1 Q16 Q24 Q25 32 *)
  0x4ea19e10;       (* arm_MUL_VEC Q16 Q16 Q1 32 128 *)
  0x0ea0a218;       (* arm_SMLSL_VEC Q24 Q16 Q0 32 *)
  0x4ea0a219;       (* arm_SMLSL2_VEC Q25 Q16 Q0 32 *)
  0x4e995b10;       (* arm_UZP2 Q16 Q24 Q25 32 *)
  0x4e9b1b51;       (* arm_UZP1 Q17 Q26 Q27 32 *)
  0x4ea19e31;       (* arm_MUL_VEC Q17 Q17 Q1 32 128 *)
  0x0ea0a23a;       (* arm_SMLSL_VEC Q26 Q17 Q0 32 *)
  0x4ea0a23b;       (* arm_SMLSL2_VEC Q27 Q17 Q0 32 *)
  0x4e9b5b51;       (* arm_UZP2 Q17 Q26 Q27 32 *)
  0x4e9d1b92;       (* arm_UZP1 Q18 Q28 Q29 32 *)
  0x4ea19e52;       (* arm_MUL_VEC Q18 Q18 Q1 32 128 *)
  0x0ea0a25c;       (* arm_SMLSL_VEC Q28 Q18 Q0 32 *)
  0x4ea0a25d;       (* arm_SMLSL2_VEC Q29 Q18 Q0 32 *)
  0x4e9d5b92;       (* arm_UZP2 Q18 Q28 Q29 32 *)
  0x4e9f1bd3;       (* arm_UZP1 Q19 Q30 Q31 32 *)
  0x4ea19e73;       (* arm_MUL_VEC Q19 Q19 Q1 32 128 *)
  0x0ea0a27e;       (* arm_SMLSL_VEC Q30 Q19 Q0 32 *)
  0x4ea0a27f;       (* arm_SMLSL2_VEC Q31 Q19 Q0 32 *)
  0x4e9f5bd3;       (* arm_UZP2 Q19 Q30 Q31 32 *)
  0x3d800411;       (* arm_STR Q17 X0 (Immediate_Offset (word 16)) *)
  0x3d800812;       (* arm_STR Q18 X0 (Immediate_Offset (word 32)) *)
  0x3d800c13;       (* arm_STR Q19 X0 (Immediate_Offset (word 48)) *)
  0x3c840410;       (* arm_STR Q16 X0 (Postimmediate_Offset (word 64)) *)
  0xf1001063;       (* arm_SUBS X3 X3 (rvalue (word 4)) *)
  0xb5ffeee3        (* arm_CBNZ X3 (word 2096604) *)
];;

let MLDSA_POINTWISE_ACC_L7_EXEC = ARM_MK_EXEC_RULE mldsa_pointwise_acc_l7_mc;;

(* ========================================================================= *)
(* Correctness proof                                                         *)
(* ========================================================================= *)

(* One iteration of the loop, from its pointers ai, bi, and ci, which the
   iterations advance by 64 from a, b, and r: the 16 coefficients it stores at
   ci, from the words at offsets 1024 * k + 4 * j of ai and bi, x k j and
   y k j. *)
let MLDSA_POINTWISE_ACC_L7_BODY = prove
 (`forall ai bi ci (x:num->num->int32) (y:num->num->int32) i pc.
    i < 16 /\
    nonoverlapping (word pc, 0x244) (ci, 64) /\
    (forall k. k < 7 ==> forall j. j < 16 ==> abs(ival(x k j)) <= &8380416) /\
    (forall k. k < 7 ==> forall j. j < 16 ==> abs(ival(y k j)) <= &75423752)
    ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mldsa_pointwise_acc_l7_mc /\
               read PC s = word(pc + 0x1c) /\
               read X0 s = ci /\ read X1 s = ai /\ read X2 s = bi /\
               read X3 s = word(64 - 4 * i) /\
               read Q0 s = word_duplicate (word 8380417:int32) /\
               read Q1 s = word_duplicate (word 58728449:int32) /\
               (forall k. k < 7 ==> forall j. j < 16 ==>
                 read(memory :> bytes32(word_add ai (word(1024 * k + 4 * j)))) s =
                 x k j) /\
               (forall k. k < 7 ==> forall j. j < 16 ==>
                 read(memory :> bytes32(word_add bi (word(1024 * k + 4 * j)))) s =
                 y k j))
          (\s. read PC s = word(pc + 0x240) /\
               read X0 s = word_add ci (word 64) /\
               read X1 s = word_add ai (word 64) /\
               read X2 s = word_add bi (word 64) /\
               read X3 s = word(64 - 4 * (i + 1)) /\
               (forall j. j < 16 ==>
                 let z = read(memory :> bytes32(word_add ci (word(4 * j)))) s in
                 (ival z == (ival(x 0 j) * ival(y 0 j) + ival(x 1 j) * ival(y 1 j) +
                         ival(x 2 j) * ival(y 2 j) + ival(x 3 j) * ival(y 3 j) +
                         ival(x 4 j) * ival(y 4 j) + ival(x 5 j) * ival(y 5 j) +
                         ival(x 6 j) * ival(y 6 j)) *
                            &(inverse_mod 8380417 4294967296)) (mod &8380417) /\
                 abs(ival z) <= &8380416))
          (MAYCHANGE [PC; X0; X1; X2; X3] ,,
           MAYCHANGE [Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(ci, 64)])`,
  MLDSA_ACC_ARM_BODY_TAC MLDSA_POINTWISE_ACC_L7_EXEC 7 137);;

let MLDSA_POINTWISE_ACC_L7_CORRECT = prove
 (`forall r a b x y pc.
    nonoverlapping (word pc, LENGTH mldsa_pointwise_acc_l7_mc) (r, 1024) /\
    nonoverlapping (word pc, LENGTH mldsa_pointwise_acc_l7_mc) (a, 7168) /\
    nonoverlapping (word pc, LENGTH mldsa_pointwise_acc_l7_mc) (b, 7168) /\
    nonoverlapping (r, 1024) (a, 7168) /\
    nonoverlapping (r, 1024) (b, 7168)
    ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mldsa_pointwise_acc_l7_mc /\
               read PC s = word pc /\
               C_ARGUMENTS [r; a; b] s /\
               (forall i. i < 1792 ==> abs(ival(x i)) <= &8380416) /\
               (forall i. i < 1792 ==> abs(ival(y i)) <= &75423752) /\
               (forall i. i < 1792 ==>
                 read(memory :> bytes32(word_add a (word(4 * i)))) s = x i) /\
               (forall i. i < 1792 ==>
                 read(memory :> bytes32(word_add b (word(4 * i)))) s = y i))
          (\s. read PC s = word(pc + 0x244) /\
               (forall i. i < 256 ==>
                 let zi = read(memory :> bytes32(word_add r (word(4 * i)))) s in
                 (ival zi == mldsa_pointwise_acc_l7 (ival o x) (ival o y) i)
                   (mod &8380417) /\
                 abs(ival zi) <= &8380416))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(r, 1024)])`,
  MLDSA_ACC_ARM_CORRECT_TAC MLDSA_POINTWISE_ACC_L7_EXEC 7 mldsa_pointwise_acc_l7
    MLDSA_POINTWISE_ACC_L7_BODY 0x240);;
