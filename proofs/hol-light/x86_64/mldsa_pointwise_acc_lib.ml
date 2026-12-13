(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC
 *)

(* The x86_64 tactics of the ML-DSA multiply-accumulate proofs, over
   common/mldsa_pointwise_acc.ml's. Each block loads its constants into YMM0
   and YMM1 and zeroes EAX, at 0xf enters a loop that reads 2 * l blocks of
   32 bytes from RSI and from RDX, stores 2 at RDI, and advances them by 64,
   and at its CMP and JB counts EAX to 16. *)

needs "common/mldsa_pointwise_acc.ml";;

(* Proves the body lemma of an l-polynomial block, its iteration `steps`
   instructions long up to the JB. *)
let MLDSA_ACC_X86_BODY_TAC exec l steps =
  MLDSA_ACC_BODY_TAC (mldsa_acc_lane l) l exec
    (MLDSA_ACC_MERGE_TAC `s0:x86state` 256
       (List.concat (map (fun k -> [1024 * k; 1024 * k + 32]) (0--(l-1)))))
    (fun n -> X86_STEPS_TAC exec [n] THEN
              SIMD_SIMPLIFY_TAC[mldsa_pointwise_montred])
    steps
    (REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
       CONV_RULE(READ_MEMORY_SPLIT_CONV 3) o
       check (can (term_match [] `read qqq (s:x86state):int256 = xxx`) o
              concl))) THEN
     CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
     CONV_TAC(DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV) THEN
     REWRITE_TAC[WORD_ADD_0] THEN
     ASM_REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[] THEN
     CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
     CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
     REWRITE_TAC[USHR32_SUBWORD; DUP32_SUBWORD] THEN
     REWRITE_TAC[Q_MUL_COMM; GSYM mldsa_pointwise_montred] THEN
     REWRITE_TAC[WORD_JOIN_SUBWORD]);;

(* Proves the main theorem of an l-polynomial block whose specification
   spec_def defines, from its body lemma body, its loop's JB at pc2. *)
let MLDSA_ACC_X86_CORRECT_TAC exec l spec_def body pc2 =
  let spec = repeat rator (lhs(snd(strip_forall(concl spec_def)))) in
  let bytes = mk_small_numeral(1024 * l) and words = mk_small_numeral(256 * l) in
  let inv = subst [spec,`spec:(num->int)->(num->int)->num->int`;
                   bytes,`nbytes:num`; words,`nwords:num`]
   `\i s. (read RSI s = word_add a (word(64 * i)) /\
           read RDX s = word_add b (word(64 * i)) /\
           read RDI s = word_add c (word(64 * i)) /\
           read RAX s = word i /\
           read YMM0 s = word_duplicate (word 58728449:int32) /\
           read YMM1 s = word_duplicate (word 8380417:int32) /\
           read (memory :> bytes(a,nbytes)) s = xn /\
           read (memory :> bytes(b,nbytes)) s = yn /\
           (forall n. n < nwords ==>
              word(xn DIV 2 EXP (32 * n)) = (x:num->int32) n) /\
           (forall n. n < nwords ==>
              word(yn DIV 2 EXP (32 * n)) = (y:num->int32) n) /\
           (forall i'. i' < 16 * i ==>
              let zi = read(memory :> bytes32(word_add c (word(4 * i')))) s in
              (ival zi == spec (ival o x) (ival o y) i') (mod &8380417) /\
              abs(ival zi) <= &8380416)) /\
          (read CF s <=> i < 16)` in
  MAP_EVERY X_GEN_TAC
    [`c:int64`; `a:int64`; `b:int64`; `consts:int64`;
     `x:num->int32`; `y:num->int32`; `pc:num`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; C_ARGUMENTS;
              NONOVERLAPPING_CLAUSES; ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  REWRITE_TAC[SOME_FLAGS; fst exec] THEN
  GHOST_INTRO_TAC `xn:num` (subst [bytes,`n:num`] `read (memory :> bytes(a,n))`) THEN
  GHOST_INTRO_TAC `yn:num` (subst [bytes,`n:num`] `read (memory :> bytes(b,n))`) THEN
  ENSURES_WHILE_PUP_TAC `16` `pc + 0xf` (mk_binop `(+):num->num->num` `pc:num`
    (mk_small_numeral pc2)) inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (* Into the loop: the constants, and the inputs as flat slices. *)
    REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; LT] THEN
    ENSURES_INIT_TAC "s0" THEN
    MLDSA_ACC_FLAT_TAC `a:int64` `xn:num` `x:num->int32` (256 * l)
      `s0:x86state` THEN
    MLDSA_ACC_FLAT_TAC `b:int64` `yn:num` `y:num->int32` (256 * l)
      `s0:x86state` THEN
    FIRST_X_ASSUM(MP_TAC o CONV_RULE (LAND_CONV WORDLIST_FROM_MEMORY_CONV)) THEN
    REWRITE_TAC[mldsa_pointwise_acc_consts; MAP; CONS_11] THEN
    STRIP_TAC THEN
    MP_TAC(end_itlist CONJ (map (fun n ->
      READ_MEMORY_MERGE_CONV 3 (subst[mk_small_numeral n,`n:num`]
        `read (memory :> bytes256(word_add consts (word n))) s0`)) [0; 32])) THEN
    ASM_REWRITE_TAC[WORD_ADD_0] THEN
    DISCARD_MATCHING_ASSUMPTIONS [`read (memory :> bytes32 consts) s = z`] THEN
    CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN STRIP_TAC THEN
    X86_STEPS_TAC exec (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV;

    MLDSA_ACC_ITERATION_TAC l spec_def body (X86_BIGSTEP_TAC exec)
      `:x86state`;

    (* Back to the top: JB, taken. *)
    REPEAT STRIP_TAC THEN X86_SIM_TAC exec [1];

    (* Out: JB, not taken, and VZEROUPPER. *)
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];;
