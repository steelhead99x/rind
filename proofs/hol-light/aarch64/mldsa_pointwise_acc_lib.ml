(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * Copyright (c) The mldsa-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC
 *)

(* The aarch64 tactics of the ML-DSA multiply-accumulate proofs, over
   common/mldsa_pointwise_acc.ml's. Each block loads its constants into Q0
   and Q1 and 64 into X3, at 0x1c enters a loop that reads 4 * l blocks of
   16 bytes from X1 and from X2, stores 4 at X0, and advances them by 64, and
   at its SUBS and CBNZ counts X3 down by 4 to 0. *)

needs "common/mldsa_pointwise_acc.ml";;

(* Proves the body lemma of an l-polynomial block, its iteration `steps`
   instructions long up to the CBNZ. *)
let MLDSA_ACC_ARM_BODY_TAC exec l steps =
  MLDSA_ACC_BODY_TAC (mldsa_acc_lane l) l exec
    (MLDSA_ACC_MERGE_TAC `s0:armstate` 128
       (List.concat (map (fun k -> map (fun h -> 1024 * k + 16 * h) (0--3))
                         (0--(l-1)))))
    (fun n -> ARM_STEPS_TAC exec [n] THEN
              SIMD_SIMPLIFY_TAC[arm_mldsa_pointwise_montred'])
    steps
    (REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
       CONV_RULE(SIMD_SIMPLIFY_CONV []) o
       CONV_RULE(READ_MEMORY_SPLIT_CONV 2) o
       check (can (term_match [] `read qqq (s:armstate):int128 = xxx`) o
              concl))) THEN
     CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
     CONV_TAC(DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV) THEN
     REWRITE_TAC[WORD_ADD_0] THEN
     ASM_REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[] THEN
     CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
     REWRITE_TAC[ARM_MLDSA_MONTRED_EQ]);;

(* Proves the main theorem of an l-polynomial block whose specification
   spec_def defines, from its body lemma body, its loop's CBNZ at pc2. *)
let MLDSA_ACC_ARM_CORRECT_TAC exec l spec_def body pc2 =
  let spec = repeat rator (lhs(snd(strip_forall(concl spec_def)))) in
  let bytes = mk_small_numeral(1024 * l) and words = mk_small_numeral(256 * l) in
  let inv = subst [spec,`spec:(num->int)->(num->int)->num->int`;
                   bytes,`nbytes:num`; words,`nwords:num`]
   `\i s. read X0 s = word_add c (word(64 * i)) /\
          read X1 s = word_add a (word(64 * i)) /\
          read X2 s = word_add b (word(64 * i)) /\
          read X3 s = word(64 - 4 * i) /\
          read Q0 s = word_duplicate (word 8380417:int32) /\
          read Q1 s = word_duplicate (word 58728449:int32) /\
          read (memory :> bytes(a,nbytes)) s = xn /\
          read (memory :> bytes(b,nbytes)) s = yn /\
          (forall n. n < nwords ==>
             word(xn DIV 2 EXP (32 * n)) = (x:num->int32) n) /\
          (forall n. n < nwords ==>
             word(yn DIV 2 EXP (32 * n)) = (y:num->int32) n) /\
          (forall i'. i' < 16 * i ==>
             let zi = read(memory :> bytes32(word_add c (word(4 * i')))) s in
             (ival zi == spec (ival o x) (ival o y) i') (mod &8380417) /\
             abs(ival zi) <= &8380416)` in
  (* The theorems call the output r; the common tactics call it c. *)
  MAP_EVERY X_GEN_TAC
    [`c:int64`; `a:int64`; `b:int64`;
     `x:num->int32`; `y:num->int32`; `pc:num`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; C_ARGUMENTS;
              NONOVERLAPPING_CLAUSES; ALL; fst exec] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  REWRITE_TAC[SOME_FLAGS; MODIFIABLE_SIMD_REGS] THEN
  GHOST_INTRO_TAC `xn:num` (subst [bytes,`n:num`] `read (memory :> bytes(a,n))`) THEN
  GHOST_INTRO_TAC `yn:num` (subst [bytes,`n:num`] `read (memory :> bytes(b,n))`) THEN
  ENSURES_WHILE_UP_TAC `16` `pc + 0x1c` (mk_binop `(+):num->num->num` `pc:num`
    (mk_small_numeral pc2)) inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (* Into the loop: the constants, and the inputs as flat slices. *)
    REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; LT] THEN
    ENSURES_INIT_TAC "s0" THEN
    MLDSA_ACC_FLAT_TAC `a:int64` `xn:num` `x:num->int32` (256 * l)
      `s0:armstate` THEN
    MLDSA_ACC_FLAT_TAC `b:int64` `yn:num` `y:num->int32` (256 * l)
      `s0:armstate` THEN
    ARM_STEPS_TAC exec (1--7) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV;

    MLDSA_ACC_ITERATION_TAC l spec_def body (ARM_BIGSTEP_TAC exec)
      `:armstate`;

    (* Back to the top: CBNZ, taken while X3 is not yet 0. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(val(word(64 - 4 * i):int64) = 0)` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      SIMP_TAC[MOD_LT; ARITH_RULE `64 - 4 * i < 2 EXP 64`] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ARM_SIM_TAC exec [1];

    (* Out: CBNZ, not taken. *)
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC exec [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];;
