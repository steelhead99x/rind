(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* What rind's proofs of AArch32 NEON routines share: 128-bit values and     *)
(* blocks in memory, keeping the terms stepping leaves small, flags,         *)
(* constants the code holds, and traces.                                     *)
(* ========================================================================= *)

needs "aarch32/proofs/base.ml";;
needs "aarch32/proofs/consttime.ml";;

(* ------------------------------------------------------------------------- *)
(* 128-bit values in memory.                                                 *)
(* ------------------------------------------------------------------------- *)

(* A 128-bit load or store is of two 64-bit halves. *)
let READ_BYTES128_HALVES = prove
 (`!(a:int32) s x.
     read (memory :> bytes128 a) s = x
     ==> read (memory :> bytes64 a) s = word_subword x (0,64) /\
         read (memory :> bytes64 (word_add a (word 8))) s =
         word_subword x (64,64)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[]);;

let WORD_ADD_ADD_WORD = prove
 (`!k a b. word_add (word_add k (word a)) (word b):int32 = word_add k (word (a + b))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; WORD_ADD]);;

let WORD_SUB_SUB_WORD = prove
 (`!(k:int32) a b. word_sub (word_sub k (word a)) (word b) = word_sub k (word (a + b))`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let WORD_SUB_WORD_LE = prove
 (`!a b. b <= a ==> word_sub (word a) (word b):int32 = word (a - b)`,
  SIMP_TAC[WORD_SUB]);;

(* VREV64.8 of a block and a swap of its halves reverse its bytes. *)
let REV64_BYTEREVERSE = prove
 (`!b:int128. word_join (word_reversefields 8 (word_subword b (0,64):int64))
                        (word_reversefields 8 (word_subword b (64,64):int64)) =
              word_bytereverse b`,
  GEN_TAC THEN REWRITE_TAC[WORD_BYTEREVERSE_REVERSEFIELDS] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_JOIN; BIT_WORD_SUBWORD;
              BIT_WORD_REVERSEFIELDS; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Blocks in memory, as in proofs/hol-light/x86_64/aes_hw_lib.ml.            *)
(* ------------------------------------------------------------------------- *)

(* blocks_num f j m is the 16m bytes of the blocks f j, ..., f (j + m - 1)
   read as a little-endian number, as memory holds them one after another. *)
let blocks_num = define
 `(!f j. blocks_num (f:num->int128) j 0 = 0) /\
  (!f j m. blocks_num f j (SUC m) =
           val(f j) + 2 EXP 128 * blocks_num f (j + 1) m)`;;

let BLOCKS_ADD_MULT_EXP_EQ = prove
 (`!e x y x' y'. x < e /\ x' < e
                 ==> (x + e * y = x' + e * y' <=> x = x' /\ y = y')`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x + e * y) MOD e = (x' + e * y') MOD e /\
                (x + e * y) DIV e = (x' + e * y') DIV e` MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; MOD_LT; DIV_LT; ADD_CLAUSES]);;

let FORALL_LT_SUC_SPLIT = prove
 (`!P m. (!i. i < SUC m ==> P i) <=> P 0 /\ (!i. i < m ==> P(SUC i))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    STRIP_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[LT_SUC; LT_0]]);;

let READ_BYTES128_VAL = prove
 (`!(a:int32) s x. read (memory :> bytes128 a) s = x <=>
                   read (memory :> bytes(a,16)) s = val(x:int128)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES128_WBYTES] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_READ_WBYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let READ_BYTES64_VAL = prove
 (`!(a:int32) s x. read (memory :> bytes64 a) s = x <=>
                   read (memory :> bytes(a,8)) s = val(x:int64)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_READ_WBYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* 16 or 8 bytes of memory read as a number are that number's word. *)
let READ_BYTES_WORD = prove
 (`(!(a:int32) s n. read (memory :> bytes(a,16)) s = n
                    ==> read (memory :> bytes128 a) s = word n) /\
   (!(a:int32) s n. read (memory :> bytes(a,8)) s = n
                    ==> read (memory :> bytes64 a) s = word n)`,
  REWRITE_TAC[READ_BYTES128_VAL; READ_BYTES64_VAL; VAL_WORD;
              DIMINDEX_128; DIMINDEX_64] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  W(MP_TAC o PART_MATCH lhand READ_BYTES_BOUND o lhand o snd) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let READ_BLOCKS = prove
 (`!m (f:num->int128) j (a:int32) s.
        read (memory :> bytes(a,16 * m)) s = blocks_num f j m <=>
        !i. i < m ==> read (memory :> bytes128(word_add a (word(16 * i)))) s =
                      f(j + i)`,
  INDUCT_TAC THEN REWRITE_TAC[blocks_num; CONJUNCT1 LT; MULT_CLAUSES] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `16 * m + 16 = 16 + 16 * m`; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[ARITH_RULE `8 * 16 = 128`] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BLOCKS_ADD_MULT_EXP_EQ o lhand o snd) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `(f:num->int128) j` VAL_BOUND) THEN
    MP_TAC(ISPECL [`a:int32`; `16`] READ_BYTES_BOUND) THEN
    REWRITE_TAC[DIMINDEX_128] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM READ_BYTES128_VAL] THEN
  REWRITE_TAC[FORALL_LT_SUC_SPLIT] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              ARITH_RULE `(j + 1) + i = SUC(j + i)`]);;

(* The same from block 0, as a theorem states a buffer's blocks. *)
let READ_BLOCKS_0 = prove
 (`!m (f:num->int128) (a:int32) s.
        (!i. i < m ==> read (memory :> bytes128(word_add a (word(16 * i)))) s =
                       f i) <=>
        read (memory :> bytes(a,16 * m)) s = blocks_num f 0 m`,
  REWRITE_TAC[READ_BLOCKS; ADD_CLAUSES]);;

(* A run of m + k blocks is a run of m and the run of k after it. *)
let BLOCKS_APPEND = prove
 (`!(a:int32) m k (f:num->int128) j s.
     read (memory :> bytes(a,16 * (m + k))) s = blocks_num f j (m + k) <=>
     read (memory :> bytes(a,16 * m)) s = blocks_num f j m /\
     read (memory :> bytes(word_add a (word(16 * m)),16 * k)) s =
     blocks_num f (j + m) k`,
  REWRITE_TAC[READ_BLOCKS] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; GSYM ADD_ASSOC;
              GSYM LEFT_ADD_DISTRIB] THEN
  EQ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `i < m:num` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i - m:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `m + i - m = i:num` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]]]);;

let BLOCKS_JOIN = prove
 (`!(a:int32) m k n (f:num->int128) s.
     read (memory :> bytes(a,16 * m)) s = blocks_num f 0 m /\
     read (memory :> bytes(word_add a (word(16 * m)),16 * k)) s =
     blocks_num f m k /\
     n = m + k
     ==> read (memory :> bytes(a,16 * n)) s = blocks_num f 0 n`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[BLOCKS_APPEND; ADD_CLAUSES]);;

(* A run of a numeral count of blocks, block by block. *)
let BLOCKS_EXPAND_CONV =
  GEN_REWRITE_CONV I [READ_BLOCKS] THENC EXPAND_CASES_CONV THENC
  NUM_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0; ADD_CLAUSES];;

(* A list mapped is the sequence of its elements mapped. *)
let MAP_LIST_OF_SEQ_EL = prove
 (`!(f:A->B) l. MAP f l = list_of_seq (\j. f (EL j l)) (LENGTH l)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM LIST_OF_SEQ_EQ_SELF] THEN
  REWRITE_TAC[MAP_LIST_OF_SEQ; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Keeping the terms stepping leaves small.                                  *)
(* ------------------------------------------------------------------------- *)

(* Replaces the assumption `read c s = t` with `read c s = target`, proving
   t = target with tac, so later steps carry target's smaller term. *)
let REPLACE_READ_TAC c target (tac:tactic) =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c'),_)),t) when c' = c ->
        SUBGOAL_THEN (mk_eq(t,target)) (fun eq -> ASSUME_TAC(TRANS th eq))
        THENL [tac; ALL_TAC]
    | _ -> failwith "REPLACE_READ_TAC");;

(* REPLACE_READ_TAC that rewrites t to target in every assumption, so the
   stores of t made before it hold target too. *)
let REPLACE_EVERY_TAC c target (tac:tactic) =
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c'),_)),t) when c' = c ->
        SUBGOAL_THEN (mk_eq(t,target)) SUBST_ALL_TAC THENL [tac; ALL_TAC]
    | _ -> failwith "REPLACE_EVERY_TAC");;

(* Renames the values of the components cs to fresh variables, so stepping
   on doesn't drag along the terms a computation left in scratch registers. *)
let FORGET_READS_TAC cs =
  MAP_EVERY (fun c ->
    FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c'),_)),t)
          when c' = c && not(is_var t) ->
            MP_TAC th THEN SPEC_TAC(t,genvar(type_of t)) THEN
            GEN_TAC THEN DISCH_TAC
      | _ -> failwith "FORGET_READS_TAC")) cs;;

(* Abbreviates the current value of component c as v. *)
let ABBREV_READ_TAC c v =
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c'),_)),t) when c' = c ->
        ABBREV_TAC (mk_eq(mk_var(v,type_of t),t))
    | _ -> failwith "ABBREV_READ_TAC");;

(* Expands the abbreviations vs, from their defining assumptions t = v with
   t not a component's read. *)
let EXPAND_ABBREVS_TAC vs : tactic = fun (asl,w as gl) ->
  let isread t = try fst(dest_const(fst(strip_comb t))) = "read" with Failure _ -> false in
  let ths = filter (fun th -> let c = concl th in
      is_eq c && is_var (rhs c) && mem (fst(dest_var(rhs c))) vs && not (isread (lhs c)))
    (map snd asl) in
  REWRITE_TAC (map SYM ths) gl;;

(* ------------------------------------------------------------------------- *)
(* Addresses in a region that doesn't wrap.                                  *)
(* ------------------------------------------------------------------------- *)

let AARCH32_NOWRAP_VAL = prove
 (`!(a:int32) n z. aarch32_nowrap a n /\ z < n
                   ==> val(word_add a (word z)) = val a + z`,
  REWRITE_TAC[aarch32_nowrap; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `z < 2 EXP 32 /\ val(a:int32) + z < 2 EXP 32` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]]);;

(* The carry and zero flags of a CMP of two such addresses: whether the
   first is at or above the second, and whether they are equal. *)
let AARCH32_NOWRAP_CMP_CF = prove
 (`!(a:int32) n x y.
     aarch32_nowrap a n /\ x < n /\ y < n
     ==> ((&(val(word_add a (word x))) - &(val(word_add a (word y))):int =
           &(val(word_sub (word_add a (word x)) (word_add a (word y))))) <=>
          y <= x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`a:int32`; `n:num`; t] AARCH32_NOWRAP_VAL))
    [`x:num`; `y:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[INT_OF_NUM_LE; LE_ADD_LCANCEL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let AARCH32_NOWRAP_CMP_ZF = prove
 (`!(a:int32) n x y.
     aarch32_nowrap a n /\ x < n /\ y < n
     ==> (val(word_sub (word_add a (word x)) (word_add a (word y))) = 0 <=>
          x = y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`a:int32`; `n:num`; t] AARCH32_NOWRAP_VAL))
    [`x:num`; `y:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN ARITH_TAC);;

(* Decides the flags a CMP of two numeral offsets into a region the
   assumptions say doesn't wrap leaves, so a conditional branch on them
   steps. *)
let AARCH32_NOWRAP_CMP_TAC : tactic = fun (asl,w as gl) ->
  let rules = flat (mapfilter (fun (_,nw) ->
      match concl nw with
        Comb(Comb(Const("aarch32_nowrap",_),a),n) ->
          map (fun lem -> REWRITE_RULE[nw] (SPECL [a; n] lem))
              [AARCH32_NOWRAP_CMP_CF; AARCH32_NOWRAP_CMP_ZF]
      | _ -> failwith "") asl) in
  RULE_ASSUM_TAC(fun th ->
    if is_iff(concl th) then SIMP_RULE(rules @ [ARITH]) th else th) gl;;

(* ------------------------------------------------------------------------- *)
(* Flags of a compare with an immediate.                                     *)
(* ------------------------------------------------------------------------- *)

(* The carry and zero flags a CMP or SUBS of x and the immediate k leaves:
   whether x is at least k, and whether it is k. *)
let AARCH32_CMP_IMM_CF = prove
 (`!(x:int32) k. k < 2 EXP 32
     ==> ((&(val x) - &k:int = &(val(word_sub x (word k)))) <=> k <= val x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  SUBGOAL_THEN `val(word k:int32) = k` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_EQ_EQ; DIMINDEX_32]; ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LE] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INT_RED_CONV)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC);;

let AARCH32_CMP_IMM_ZF = prove
 (`!(x:int32) k. k < 2 EXP 32
     ==> (val(word_sub x (word k)) = 0 <=> val x = k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  SUBGOAL_THEN `val(word k:int32) = k` (SUBST1_TAC o SYM) THENL
   [ASM_REWRITE_TAC[VAL_WORD_EQ_EQ; DIMINDEX_32]; ALL_TAC] THEN
  REWRITE_TAC[VAL_EQ; WORD_VAL]);;

let AARCH32_CMP_IMM_CONV tm =
  let rule lem =
    let th = PART_MATCH (lhand o rand) lem tm in
    MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th)))) in
  try rule AARCH32_CMP_IMM_CF with Failure _ -> rule AARCH32_CMP_IMM_ZF;;

(* Restates the carry and zero flags of a compare with an immediate as
   comparisons of numbers, then rewrites them with ths, such as an
   operand's value and what the assumptions decide, so a conditional
   instruction on them steps. *)
let AARCH32_CMP_FLAGS_TAC ths =
  RULE_ASSUM_TAC(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),f),_)),_)
        when f = `CF` || f = `ZF` ->
          (try REWRITE_RULE ths (CONV_RULE (RAND_CONV AARCH32_CMP_IMM_CONV) th)
           with Failure _ -> th)
    | _ -> th);;

(* ------------------------------------------------------------------------- *)
(* Constants the code holds.                                                 *)
(* ------------------------------------------------------------------------- *)

(* A list of bytes in memory is the number they spell. *)
let READ_BYTELIST_EQ_BYTES = prove
 (`!(x:int32) l k (s:aarch32state).
        read (memory :> bytelist(x,k)) s = l <=>
        LENGTH l = k /\
        read (memory :> bytes(x,k)) s = num_of_bytelist l`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
  MESON_TAC[NUM_OF_BYTELIST_OF_NUM_EQ; BYTELIST_OF_NUM_OF_BYTELIST;
            READ_BYTES_BOUND_ALT; LENGTH_BYTELIST_OF_NUM]);;

let LOADED_BYTES32 = prove
 (`!(s:aarch32state) (a:int32) b0 b1 b2 b3.
     bytes_loaded s a [b0;b1;b2;b3]
     ==> read (memory :> bytes32 a) s = word(num_of_bytelist [b0;b1;b2;b3])`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[bytes32; asword; READ_COMPONENT_COMPOSE; through; read] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN SIMP_TAC[]);;

let LOADED_BYTES64 = prove
 (`!(s:aarch32state) (a:int32) b0 b1 b2 b3 b4 b5 b6 b7.
     bytes_loaded s a [b0;b1;b2;b3;b4;b5;b6;b7]
     ==> read (memory :> bytes64 a) s =
         word(num_of_bytelist [b0;b1;b2;b3;b4;b5;b6;b7])`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[bytes64; asword; READ_COMPONENT_COMPOSE; through; read] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN SIMP_TAC[]);;

(* CODE_READ_WIDTH_RULE n mc off: the n-byte word, n 4 or 8, at pc + off of
   the code mc, with off a multiple of 4, given mc loaded at word pc:
   `aligned_bytes_loaded s (word pc) mc ==>
    read (memory :> bytesn (word (pc + off))) s = word v`. *)
let CODE_READ_WIDTH_RULE n mc off =
  if n <> 4 && n <> 8 then failwith "CODE_READ_WIDTH_RULE: width not 4 or 8" else
  let th = SPECL [`s:aarch32state`; `word pc:int32`; lhs(concl mc);
                  mk_small_numeral off; mk_small_numeral n]
             aligned_bytes_loaded_sub_list in
  let th = CONV_RULE (LAND_CONV (RAND_CONV DIVIDES_CONV) THENC
             RAND_CONV (RAND_CONV (REWRITE_CONV[mc] THENC SUB_LIST_CONV) THENC
                        REWR_CONV aligned_bytes_loaded)) th in
  let lem = if n = 4 then LOADED_BYTES32 else LOADED_BYTES64 in
  let th = MATCH_MP lem (CONJUNCT2 (UNDISCH (REWRITE_RULE[] th))) in
  let th = CONV_RULE (RAND_CONV (RAND_CONV (REWRITE_CONV[num_of_bytelist] THENC
                                            DEPTH_CONV WORD_NUM_RED_CONV THENC
                                            NUM_REDUCE_CONV))) th in
  let th = REWRITE_RULE[GSYM WORD_ADD; ADD_CLAUSES] th in
  GEN_ALL (DISCH_ALL th);;

(* CODE_READ_RULE mc off and CODE_READ32_RULE mc off: the doubleword and
   the word at pc + off of the code mc. *)
let CODE_READ_RULE = CODE_READ_WIDTH_RULE 8;;
let CODE_READ32_RULE = CODE_READ_WIDTH_RULE 4;;

(* ------------------------------------------------------------------------- *)
(* Traces.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* Steps the instructions l of exec for a trace theorem, forgetting each Q
   register's value after each, so no data term grows: no address, branch,
   or event of the routines whose traces this proves reads a vector
   register. *)
let AARCH32_TRACE_STEPS_TAC exec l =
  MAP_EVERY (fun i ->
    AARCH32_STEPS_TAC exec [i] THEN
    DISCARD_ASSUMPTIONS_TAC (fun th ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const(r,_)),_)),_) ->
          String.length r > 1 && r.[0] = 'Q'
      | _ -> false)) l;;

let MEMACCESS_INBOUNDS_NIL = prove
 (`!rr wr. memaccess_inbounds ([]:((A)address_uarch_event)list) rr wr`,
  REWRITE_TAC[memaccess_inbounds_def; ALL]);;

(* Each access of a list of concrete events inside its region, by the
   assumptions. A skipped conditional access has length zero. *)
let AARCH32_CONCRETE_MEMACCESS_TAC : tactic =
  DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN
  REWRITE_TAC[CONTAINED_MODULO_TRIVIAL] THEN
  REPEAT (DISJ1_TAC THEN CONTAINED_ASM_TAC ORELSE DISJ2_TAC ORELSE
          CONTAINED_ASM_TAC) THEN NO_TAC;;

(* A trace of concrete events and others' traces, such as a loop
   iteration's new events before ENUMERATEL i of them: each concrete access
   inside its region by the assumptions, then each other trace by an
   assumption about it, such as the invariant. *)
let AARCH32_LOOP_MEMACCESS_TAC : tactic =
  REPEAT (MATCH_ACCEPT_TAC MEMACCESS_INBOUNDS_NIL ORELSE
    (GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC) ORELSE
    (GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
     [AARCH32_CONCRETE_MEMACCESS_TAC; ALL_TAC])) THEN
  DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC;;

(* Proves tm, memaccess_inbounds e rr' wr', from the assumption
   memaccess_inbounds e rr wr, each of whose regions lies inside one of
   rr' or wr' by the assumptions. *)
let AARCH32_MEMACCESS_WEAKEN_TAC tm : tactic =
  let e = hd(snd(strip_comb tm)) in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let c = concl th in
      if c <> tm && is_comb c &&
         (match strip_comb c with
            Const("memaccess_inbounds",_),e'::_ -> e' = e | _ -> false)
      then MP_TAC th else NO_TAC) THEN
    MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
    REWRITE_TAC[ALL; EX; contained] THEN REPEAT CONJ_TAC THEN
    REPEAT((DISJ1_TAC THEN CONTAINED_ASM_TAC) ORELSE DISJ2_TAC ORELSE
           CONTAINED_ASM_TAC) THEN NO_TAC;
    ALL_TAC];;
