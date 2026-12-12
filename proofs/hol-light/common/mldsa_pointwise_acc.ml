(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * Copyright (c) The mldsa-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC
 *)

(* Loop proofs of rind's ML-DSA multiply-accumulate blocks, x86_64's and
   aarch64's mldsa_pointwise_acc_l{4,5,7}, each a loop of 16 iterations.

   Each proof file proves a body lemma, which symbolically executes one
   iteration from its pointers ai, bi, ci, the inputs' blocks at offsets
   1024 * k + 4 * j of ai and bi given as x k j and y k j, to the 16 output
   coefficients it stores at ci, with a frame of those 64 bytes. Its main
   theorem runs the loop by ENSURES_WHILE_PUP_TAC or ENSURES_WHILE_UP_TAC
   with an invariant that holds the two inputs as flat slices,
   `read (memory :> bytes(a,1024 * l)) s = xn`, with the state-free facts
   `word(xn DIV 2 EXP (32 * n)) = x n`, and states the first 16 * i output
   coefficients' congruence and bound. Each iteration reads its blocks from
   the slices, steps over the body lemma with the BIGSTEP tactic, whose frame
   keeps the slices and the outputs already written (as the slice
   `bytes(c,64 * i)`), and reads them back, so no quantified fact about memory
   has to survive a store. *)

(* A word of a flat slice of memory. *)
let MLDSA_ACC_READ_BYTES32 = prove
 (`!(a:int64) k n s.
     4 * n + 4 <= k
     ==> read(memory :> bytes32(word_add a (word(4 * n)))) s =
         word(read(memory :> bytes(a,k)) s DIV 2 EXP (32 * n))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[ARITH_RULE `32 * n = 8 * (4 * n)`; READ_BYTES_DIV] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 = 8 * 4`; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `MIN 4 4 = 4`;
               ARITH_RULE `4 * n + 4 <= k ==> MIN (k - 4 * n) 4 = 4`]);;

(* The input block k's word j of iteration i. *)
let MLDSA_ACC_ADDR = prove
 (`!(p:int64) i k j.
     word_add (word_add p (word(64 * i))) (word(1024 * k + 4 * j)) =
     word_add p (word(4 * (256 * k + 16 * i + j)))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* The output word j of iteration i. *)
let MLDSA_ACC_OUT_ADDR = prove
 (`!(p:int64) i j.
     word_add p (word(4 * (16 * i + j))) =
     word_add (word_add p (word(64 * i))) (word(4 * j))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let MLDSA_ACC_NEXT = prove
 (`!(p:int64) i.
     word_add (word_add p (word(64 * i))) (word 64) =
     word_add p (word(64 * (i + 1)))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* x86_64's VMOVDQA needs each iteration's pointers 32-byte aligned, which
   NORMALIZE_ALIGNED_WORD_CONV shows only for a numeral offset. *)
let MLDSA_ACC_ALIGNED = prove
 (`!(p:int64) i. aligned 32 p ==> aligned 32 (word_add p (word(64 * i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `32 divides 64 * i` MP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `64 * i = 32 * 2 * i`; GSYM MULT_ASSOC] THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
    ASM_MESON_TAC[ALIGNED_WORD_ADD_EQ; ALIGNED_WORD; aligned]]);;

(* ------------------------------------------------------------------------- *)
(* One output coefficient: the Montgomery reduction of a sum of l products.  *)
(* ------------------------------------------------------------------------- *)

let MLDSA_ACC_MONTRED = prove
 (`!s:int64 t.
     ival s = t /\ abs t <= &4424576926285824
     ==> (ival(mldsa_pointwise_montred s) ==
          t * &(inverse_mod 8380417 4294967296)) (mod &8380417) /\
         abs(ival(mldsa_pointwise_montred s)) <= &8380416`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:int64`; `t:int`; `--(&4424576926285824):int`;
                `&4424576926285824:int`] CONGBOUND_MLDSA_POINTWISE_MONTRED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_CONG_REFL] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[INT_MUL_SYM] THEN MATCH_MP_TAC MONO_AND THEN
  REWRITE_TAC[] THEN INT_ARITH_TAC);;

let MLDSA_ACC_MUL = prove
 (`!(x:int32) (y:int32).
     abs(ival x) <= &8380416 /\ abs(ival y) <= &75423752
     ==> ival(word_mul (word_sx x) (word_sx y):int64) = ival x * ival y /\
         abs(ival x * ival y) <= &632082418040832`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:int32`; `y:int32`] IVAL_WORD_MUL_SX32_64) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_ABS_MUL] THEN
  MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `&8380416 * &75423752:int` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INT_LE_MUL2 THEN ASM_REWRITE_TAC[INT_ABS_POS];
    CONV_TAC INT_REDUCE_CONV]);;

let MLDSA_ACC_ADD = prove
 (`!(a:int64) b t u m n.
     (ival a = t /\ abs t <= &m) /\ (ival b = u /\ abs u <= &n) /\
     m + n <= 4611686018427387904
     ==> ival(word_add a b) = t + u /\ abs(t + u) <= &(m + n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; ASM_INT_ARITH_TAC] THEN
  REWRITE_TAC[WORD_RULE `word_add a b:int64 = iword(ival a + ival b)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN
  ASM_INT_ARITH_TAC);;

(* |- ival tm = e /\ abs e <= &n for a sum tm of sign-extended products, from
   the bounds on their factors among ths. *)
let MLDSA_ACC_IVAL_RULE ths =
  let bound t =
    find (fun th -> try rand(rand(lhand(concl th))) = t with Failure _ -> false)
      ths in
  let rec rule tm =
    match tm with
      Comb(Comb(Const("word_add",_),a),b) ->
        let tha = rule a and thb = rule b in
        let t,m = dest_conj(concl tha) and u,n = dest_conj(concl thb) in
        let m = rand(rand m) and n = rand(rand n) in
        let side = EQT_ELIM(NUM_REDUCE_CONV
          (list_mk_comb(`(<=):num->num->bool`,
                        [mk_binop `(+):num->num->num` m n;
                         `4611686018427387904`]))) in
        CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))
          (MP (SPECL [a; b; rand t; rand u; m; n] MLDSA_ACC_ADD)
              (CONJ tha (CONJ thb side)))
    | Comb(Comb(Const("word_mul",_),Comb(_,x)),Comb(_,y)) ->
        MP (SPECL [x; y] MLDSA_ACC_MUL) (CONJ (bound x) (bound y))
    | _ -> failwith "MLDSA_ACC_IVAL_RULE" in
  rule;;

(* The congruence and bound of one output coefficient of an l-polynomial
   block, in the form both targets' stepping leaves it:
   montred(x_{l-1} * y_{l-1} + (... + (x_1 * y_1 + x_0 * y_0))). *)
let mldsa_acc_lane l =
  let var c k = mk_var(c ^ string_of_int k,`:int32`) in
  let xs = map (var "x") (0--(l-1)) and ys = map (var "y") (0--(l-1)) in
  let prod x y = subst [x,`x:int32`; y,`y:int32`]
    `word_mul (word_sx (x:int32)) (word_sx (y:int32)):int64` in
  let s = itlist (fun (x,y) acc -> mk_binop `word_add:int64->int64->int64`
                                     (prod x y) acc)
    (rev(tl(zip xs ys))) (prod (hd xs) (hd ys)) in
  let t = end_itlist (mk_binop `(+):int->int->int`)
    (map2 (fun x y -> subst [x,`x:int32`; y,`y:int32`] `ival(x:int32) * ival(y:int32)`)
       xs ys) in
  let bounds = list_mk_conj
    (map (fun x -> subst [x,`x:int32`] `abs(ival(x:int32)) <= &8380416`) xs @
     map (fun y -> subst [y,`y:int32`] `abs(ival(y:int32)) <= &75423752`) ys) in
  let concl = subst [s,`s:int64`; t,`t:int`]
    `(ival(mldsa_pointwise_montred s) ==
      t * &(inverse_mod 8380417 4294967296)) (mod &8380417) /\
     abs(ival(mldsa_pointwise_montred s)) <= &8380416` in
  prove(list_mk_forall(xs @ ys, mk_imp(bounds,concl)),
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC MLDSA_ACC_MONTRED THEN
    W(fun (asl,w) ->
      MP_TAC(MLDSA_ACC_IVAL_RULE (map snd asl) (rand(lhand(lhand w))))) THEN
    INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The body lemma's proof.                                                   *)
(* ------------------------------------------------------------------------- *)

(* For a body lemma over l polynomials, after `merge` turns the inputs' words
   into the blocks the loop loads, `step n` runs its nth instruction, of
   `steps`, and `finish` rewrites the goal's output words to their values.
   The variables are those the body lemmas quantify. *)
let MLDSA_ACC_BODY_TAC lane l exec merge step steps finish =
  let x = `x:num->num->int32` and y = `y:num->num->int32` in
  let arg f k j = list_mk_comb(f,[mk_small_numeral k; mk_small_numeral j]) in
  MAP_EVERY X_GEN_TAC
    [`ai:int64`; `bi:int64`; `ci:int64`; x; y; `i:num`; `pc:num`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(TOP_DEPTH_CONV EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) o
    check (is_forall o concl))) THEN
  CONV_TAC(RATOR_CONV(LAND_CONV(TOP_DEPTH_CONV EXPAND_CASES_CONV))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS; fst exec] THEN
  ENSURES_INIT_TAC "s0" THEN
  merge THEN
  DISCARD_MATCHING_ASSUMPTIONS [`read (memory :> bytes32 a) s = x`] THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV WORD_REDUCE_CONV)) THEN
  MAP_EVERY step (1--steps) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  finish THEN
  MAP_EVERY (fun j ->
    MP_TAC(SPECL (map (fun k -> arg x k j) (0--(l-1)) @
                  map (fun k -> arg y k j) (0--(l-1))) lane) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
    (0--15) THEN
  ASM_REWRITE_TAC[] THEN
  (* The loop counter, case by case. *)
  UNDISCH_TAC `i < 16` THEN SPEC_TAC(`i:num`,`i:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV THENC INT_REDUCE_CONV);;

(* Merges the input words the body lemma's precondition gives into the
   `bits`-bit blocks at `offsets` of ai and bi, in state s0. *)
let MLDSA_ACC_MERGE_TAC state bits offsets =
  let n = match bits with 128 -> 2 | 256 -> 3 | _ -> failwith "bits" in
  let pat = subst [state,mk_var("s",type_of state)]
    (if bits = 128 then `read (memory :> bytes128(word_add p (word n))) s`
     else `read (memory :> bytes256(word_add p (word n))) s`) in
  MAP_EVERY (fun p ->
    MP_TAC(end_itlist CONJ (map (fun off ->
      READ_MEMORY_MERGE_CONV n
        (subst [mk_small_numeral off,`n:num`; p,`p:int64`] pat)) offsets)) THEN
    ASM_REWRITE_TAC[WORD_ADD_0] THEN
    CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN STRIP_TAC)
   [`ai:int64`; `bi:int64`];;

(* ------------------------------------------------------------------------- *)
(* The main theorem's proof.                                                 *)
(* ------------------------------------------------------------------------- *)

(* From `forall i. i < n ==> read(memory :> bytes32(word_add p (word(4 * i))))
   s = f i` and `read (memory :> bytes(p,4 * n)) s = v` among the
   assumptions, adds `forall i. i < n ==> word(v DIV 2 EXP (32 * i)) = f i`. *)
let MLDSA_ACC_FLAT_TAC p v f n s =
  let k = mk_small_numeral(4 * n) and n = mk_small_numeral n in
  SUBGOAL_THEN (subst [v,`v:num`; f,`f:num->int32`; n,`n:num`]
      `forall i. i < n ==> word(v DIV 2 EXP (32 * i)):int32 = f i`)
    ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      can (term_match [p; f] (subst [p,`p:int64`; f,`f:num->int32`; n,`n:num`]
        `forall i. i < n ==>
           read(memory :> bytes32(word_add p (word(4 * i)))) s = f i`))
        (concl th))) THEN
    MP_TAC(SPECL [p; k; `i:num`; s] MLDSA_ACC_READ_BYTES32) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* Proves iteration i of the loop over l polynomials, whose specification
   spec_def defines, from the body lemma body, which bigstep steps over, in
   states of type state_ty. The variables are those the main theorems
   quantify and their invariants name. *)
let MLDSA_ACC_ITERATION_TAC l spec_def body bigstep state_ty =
  let spec = repeat rator (lhs(snd(strip_forall(concl spec_def)))) in
  let s0 = mk_var("s0",state_ty) and s1 = mk_var("s1",state_ty)
  and x = `x:num->int32` and y = `y:num->int32` in
  let slice = mk_small_numeral(1024 * l) in
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `cn:num` `read (memory :> bytes(c,64 * i))` THEN
  ENSURES_INIT_TAC "s0" THEN
  (* The outputs so far, as a state-free fact about cn. *)
  SUBGOAL_THEN (subst [spec,`spec:(num->int)->(num->int)->num->int`]
   `forall i'. i' < 16 * i ==>
      let zi = word(cn DIV 2 EXP (32 * i')):int32 in
      (ival zi == spec (ival o (x:num->int32)) (ival o (y:num->int32)) i')
        (mod &8380417) /\
      abs(ival zi) <= &8380416`)
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      can (find_term ((=) spec)) (concl th))) THEN
    MP_TAC(SPECL [`c:int64`; `64 * i`; `j:num`; s0] MLDSA_ACC_READ_BYTES32) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The iteration's input words, from the slices. *)
  MAP_EVERY (fun (p,f) ->
    SUBGOAL_THEN (subst [p,`p:int64`; f,`f:num->int32`; s0,mk_var("s0",state_ty);
                         mk_small_numeral l,`l:num`]
     (`forall k. k < l ==> forall j. j < 16 ==>
        read(memory :> bytes32(word_add (word_add p (word(64 * i)))
                                        (word(1024 * k + 4 * j)))) s0 =
        f(256 * k + 16 * i + j)`)) ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[MLDSA_ACC_ADDR] THEN
      MP_TAC(SPECL [p; slice; `256 * k + 16 * i + j`; s0]
        MLDSA_ACC_READ_BYTES32) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC])
   [`a:int64`,x; `b:int64`,y] THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS] (SPECL
    [`word_add (a:int64) (word(64 * i))`; `word_add (b:int64) (word(64 * i))`;
     `word_add (c:int64) (word(64 * i))`;
     `\k j. (x:num->int32)(256 * k + 16 * i + j)`;
     `\k j. (y:num->int32)(256 * k + 16 * i + j)`;
     `i:num`; `pc:num`] body)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_SIMP_TAC[MLDSA_ACC_ALIGNED] THEN NO_TAC;
      REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN NONOVERLAPPING_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  bigstep "s1" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MLDSA_ACC_NEXT]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j < 16 * i` THENL
   [(* Written by an earlier iteration, so read from the slice. *)
    MP_TAC(SPECL [`c:int64`; `64 * i`; `j:num`; s1] MLDSA_ACC_READ_BYTES32) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (* Written by this one. *)
    SUBGOAL_THEN `?k. k < 16 /\ j = 16 * i + k`
      (CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
     [EXISTS_TAC `j - 16 * i` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[MLDSA_ACC_OUT_ADDR] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
      can (find_term ((=) `inverse_mod`)) (concl th) &&
      can (find_term ((=) s1)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    REWRITE_TAC[spec_def; o_THM; INT_CONG_RREM] THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_AC]];;
