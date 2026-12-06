(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* aws-lc's vpaes_encrypt_key_to_bsaes, as rind's build emits it.            *)
(* ========================================================================= *)

(* The A32 routine `vpaes_encrypt_key_to_bsaes` in rind's
   low::arm::vpaes_armv7, which `NeonKey::new` calls once after key setup to
   convert the schedule in vpaes form to the one bsaes reads. It shares the
   CTR extraction, which holds it and the transform it calls. *)

needs "armv7/vpaes_set_encrypt_key.ml";;
needs "armv7/bsaes_schedule.ml";;

let () =
  let symbols = Bytes.to_string (load_file "armv7/vpaes_ctr32.symbols") in
  if not (List.mem (Printf.sprintf "vpaes_encrypt_key_to_bsaes %d" 0xa50)
                   (String.split_on_char '\n' symbols)) then
    failwith "vpaes_encrypt_key_to_bsaes: expected the entry at offset 0xa50";;

(* ------------------------------------------------------------------------- *)
(* What each round key becomes.                                              *)
(* ------------------------------------------------------------------------- *)

(* The routine's VREV32.8 on a key in vpaes's byte order. *)
let VPAES_REV32_BSAES = prove
 (`!k:int128. usimd4 (word_reversefields 8) (word_bytereverse k) = bsaes_round_key k`,
  GEN_TAC THEN REWRITE_TAC[bsaes_round_key; WORD_BYTEREVERSE_REVERSEFIELDS] THEN
  CONV_TAC AARCH32_SIMD_EXPAND_CONV THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_REVERSEFIELDS;
              DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

(* Round key j of n + 2 as the routine converts x, its 16 bytes at the
   source: the first through the output transform, the middle ones with
   ShiftRows undone, the circulant reapplied, the affine offset removed, and
   the output transform, and the last with ShiftRows undone and 0x63
   removed, each then byte-reversed in each 32-bit word. *)
let vpaes_to_bsaes_key = new_definition
 `vpaes_to_bsaes_key n j (x:int128) : int128 =
    usimd4 (word_reversefields 8)
     (if j = 0 then
        vpaes_transform (word 0xf7974121debe6808ff9f4929d6b66000)
                        (word 0xe10d5db1b05c0ce001edbd5150bcec00) x
      else if j <= n then
        vpaes_transform (word 0xf7974121debe6808ff9f4929d6b66000)
                        (word 0xe10d5db1b05c0ce001edbd5150bcec00)
          (word_xor (vpaes_mix3 (vpaes_tbl x (vpaes_sr j)))
                    (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b))
      else word_xor (vpaes_tbl x (vpaes_sr j))
                    (word 0x63636363636363636363636363636363))`;;

(* On a schedule in vpaes_schedule form, with n odd as key setup writes it,
   the conversion is bsaes_schedule's. *)
let VPAES_TO_BSAES_SCHEDULE = prove
 (`!n ks j. ODD n /\ j < n + 2
            ==> vpaes_to_bsaes_key n j (EL j (vpaes_schedule n ks)) =
                EL j (bsaes_schedule n ks)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VPAES_SCHEDULE_EL; BSAES_SCHEDULE_EL] THEN
  REWRITE_TAC[vpaes_to_bsaes_key; GSYM VPAES_REV32_BSAES] THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[VPAES_TRANSFORM_OPT] THEN
  ASM_CASES_TAC `j <= n` THEN ASM_REWRITE_TAC[VPAES_UNMANGLE_KEY; VPAES_TRANSFORM_OPT] THEN
  SUBGOAL_THEN `j = n + 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC VPAES_UNMANGLE_LAST_KEY THEN
  ASM_REWRITE_TAC[EVEN_ADD; ARITH; NOT_EVEN]);;

(* ------------------------------------------------------------------------- *)
(* The ShiftRows tables and the counter.                                     *)
(* ------------------------------------------------------------------------- *)

let VPAES_MOD4_SUC = prove
 (`!r. (r + 1) MOD 4 = (r MOD 4 + 1) MOD 4`,
  GEN_TAC THEN CONV_TAC(LAND_CONV(ONCE_REWRITE_CONV[GSYM MOD_ADD_MOD])) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* R3 walks the four tables from .Lvpaes_k_sr + 16 upwards, so key j reads
   vpaes_sr j. *)
let VPAES_SR_AT = prove
 (`!s pc r. 128 divides pc /\ aligned_bytes_loaded s (word pc) vpaes_ctr32_mc
            ==> read (memory :> bytes128 (word (pc + 128 + 16 * (r MOD 4)))) s = vpaes_sr r`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[el 2 VPAES_MOD4_LEMMAS] THEN
  SUBGOAL_THEN `r MOD 4 < 4` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`r MOD 4`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[vpaes_sr] THEN CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV EL_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST(map (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) VPAES_SR_LOADS));;

(* Where R3 goes after each table, given the image's 128-byte alignment, as
   VPAES_SHIFT_NEXT has it for key setup's opposite walk. *)
let VPAES_SR_STEPS = map (fun i ->
  let a = 16 * i + 16 in
  let tm = vsubst [mk_small_numeral a,`a:num`] `word_and (word (base + a)) (word 0xffffffbf):int32` in
  let th = INST [`pc + 128`,`base:num`] (DISCH_ALL(VP_ADDR_CONV tm)) in
  let th = CONV_RULE (REWRITE_CONV[GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV) th in
  let bound = UNDISCH(prove(`128 divides pc ==> 128 divides pc + 128`,
     SIMP_TAC[DIVIDES_ADD; DIVIDES_REFL])) in
  let th = MP th bound in
  let lhs' = vsubst [mk_small_numeral (128 + 16*i),`off:num`]
     `word_and (word_add (word (pc + off)) (word 16)) (word 0xffffffbf):int32` in
  DISCH_ALL(TRANS ((RATOR_CONV(RAND_CONV VP_ADDR_CONV)) lhs') th)) (0--3);;

let VPAES_SR_NEXT = prove
 (`!pc r. 128 divides pc
          ==> word_and (word_add (word (pc + 128 + 16 * (r MOD 4))) (word 16))
                       (word 4294967231):int32 =
              word (pc + 128 + 16 * ((r + 1) MOD 4))`,
  ONCE_REWRITE_TAC[VPAES_MOD4_SUC] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `r MOD 4 < 4` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`r MOD 4`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
  FIRST(map (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) VPAES_SR_STEPS));;

(* SUBS's zero flag on the keys left. *)
let BSAES_ZF = prove
 (`!n i. i < n /\ n <= 13
         ==> word_sub (word ((n + 1) - i)) (word 1):int32 = word ((n + 1) - (i + 1)) /\
             ~(val (word ((n + 1) - (i + 1)):int32) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM VP_SUB1; ARITH_RULE `i < n ==> i < n + 1`];
    SUBGOAL_THEN `val (word ((n + 1) - (i + 1)):int32) = (n + 1) - (i + 1)` SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The routine.                                                              *)
(* ------------------------------------------------------------------------- *)

(* Assumes the halves of key j of the source, at the addresses VLD1 reads. *)
let BSAES_SRC_HALVES_TAC j =
  FIRST_ASSUM(fun th ->
    if can (term_match [`src:int32`]
              `read (memory :> bytes(src,l)) s = vpaes_blocks_num f k m`) (concl th)
    then MP_TAC(SPEC j (REWRITE_RULE[VPAES_READ_BLOCKS] th)) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; WORD_ADD_0] THEN
  DISCH_THEN(fun th -> let th' = MATCH_MP VPAES_BYTES128_HALVES th in
    STRIP_ASSUME_TAC th' THEN STRIP_ASSUME_TAC(REWRITE_RULE[VP_ADD_ADD] th'));;

(* The transform's tables, and the call's return inside the code. *)
let BSAES_TRANSFORM_TAC sn x ret =
  W(fun (asl,w) ->
    let e = vpaes_saved_read `read events:aarch32state->aarch32_uarch_event list` (rand w) asl in
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_OPT_LOAD) THEN
    MP_TAC(SPECL [`pc:num`; `word (pc + 1552):int32`;
                  `word 0xf7974121debe6808ff9f4929d6b66000:int128`;
                  `word 0xe10d5db1b05c0ce001edbd5150bcec00:int128`;
                  x; vpaes_at ret; e] VPAES_SCHEDULE_TRANSFORM_CORRECT) THEN
    ASM_REWRITE_TAC[fst VPAES_CTR32_EXEC] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ONCE_REWRITE_TAC[WORD_ADD] THEN MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN
        EXISTS_TAC `0xbe4` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
        CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
        ASM_MESON_TAC[aligned_bytes_loaded_aligned]]; ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC ("s" ^ string_of_int sn) THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV VP_ADDR_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC]);;

(* From after the push to the pop: the round count plus one, then each of the
   n + 2 round keys kv at src converted, to dst. The trace depends only on
   the addresses and n. *)
let BSAES_CORE_GOAL =
 `exists f_events. !e src dst n kv pc.
    (n = 9 \/ n = 11 \/ n = 13) /\ 128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\
    aarch32_nowrap src 244 /\ aarch32_nowrap dst 244 /\
    nonoverlapping (word pc,0xbe4) (dst,244) /\ nonoverlapping (src,244) (dst,244)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = word (pc + 0xa54) /\
           C_ARGUMENTS [dst; src] s /\
           read (memory :> bytes32 (word_add src (word 240))) s = word n /\
           (!j. j < n + 2
                ==> read (memory :> bytes128 (word_add src (word (16 * j)))) s = EL j kv) /\
           read events s = e)
      (\s. read PC s = word (pc + 0xaf4) /\
           read (memory :> bytes32 (word_add dst (word 240))) s = word (n + 1) /\
           (!j. j < n + 2
                ==> read (memory :> bytes128 (word_add dst (word (16 * j)))) s =
                    vpaes_to_bsaes_key n j (EL j kv)) /\
           (?e2. read events s = APPEND e2 e /\ e2 = f_events src dst n pc /\
                 memaccess_inbounds e2 [word pc,0xbe4; src,244] [dst,244]))
      (MAYCHANGE [PC; LR; R0; R1; R2; R3; R11] ,,
       MAYCHANGE [Q0; Q1; Q2; Q9; Q10; Q11; Q12; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(dst,244)] ,,
       MAYCHANGE [events])`;;

(* At the loop's head, after key i: keys 0 to i converted, the next source
   key and table at R1 and R3. *)
let BSAES_INV = `\i s.
   read R0 s = word_add dst (word (16 * (i + 1))) /\
   read R1 s = word_add src (word (16 * (i + 1))) /\
   read R2 s = word ((n + 1) - i) /\
   read R3 s = word (pc + 128 + 16 * ((i + 1) MOD 4)) /\
   read R11 s = word (pc + 1552) /\
   read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
   read Q10 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
   read Q11 s = word 0x63636363636363636363636363636363 /\
   read Q12 s = word 0x0c0f0e0d080b0a090407060500030201 /\
   read (memory :> bytes(src,16 * (n + 2))) s = vpaes_blocks_num (\j. EL j kv) 0 (n + 2) /\
   read (memory :> bytes32 (word_add dst (word 240))) s = word (n + 1) /\
   read (memory :> bytes(dst,16 * (i + 1))) s =
     vpaes_blocks_num (\j. vpaes_to_bsaes_key n j (EL j kv)) 0 (i + 1)`;;

(* The VPAES_SR_AT table, at R3, and the next key of the source, as VLD1
   reads them, with Q1 and Q2 named since VTBL writes them by halves. *)
let BSAES_KEY_IN_TAC j =
  let inst t = vsubst [j,`j:num`] t in
  SUBGOAL_THEN (inst
    `aarch32_nowrap (word_add src (word (16 * j)):int32) 16 /\
     aarch32_nowrap (word_add dst (word (16 * j)):int32) 16 /\
     aarch32_nowrap (word (pc + 128 + 16 * (j MOD 4)):int32) 16`)
    STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ONCE_REWRITE_TAC[WORD_ADD]) THEN
    MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN
    TRY(EXISTS_TAC `244` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC THEN NO_TAC) THEN
    EXISTS_TAC `0xbe4` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN (inst `j MOD 4 < 4`) MP_TAC THENL [ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
    [`q1:int128`,`read Q1`; `q2:int128`,`read Q2`] THEN
  ENSURES_INIT_TAC "s0" THEN TRY STRIP_EXISTS_ASSUM_TAC THEN
  BSAES_SRC_HALVES_TAC j THEN
  MP_TAC(SPECL [`s0:aarch32state`; `pc:num`; j] VPAES_SR_AT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VPAES_BYTES128_HALVES) THEN
  CTR_STEPS_TAC (1--7) THEN
  VP_FOLD_TAC `Q0` (inst `vpaes_tbl (EL j kv) (vpaes_sr j)`) [VPAES_TABLE_ZX] THEN
  ABBREV_TAC (inst `y = vpaes_tbl (EL j kv) (vpaes_sr j)`);;

(* The converted key at dst + 16 * j, from VST1's two doublewords, extends
   the keys converted before it. *)
let BSAES_KEY_OUT_TAC =
  MATCH_MP_TAC VPAES_BLOCKS_SNOC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VPAES_BYTES128_JOIN THEN BETA_TAC THEN REWRITE_TAC[VP_ADD_ADD] THEN
  ASM_REWRITE_TAC[vpaes_to_bsaes_key] THEN
  CONV_TAC(ONCE_DEPTH_CONV AARCH32_SIMD_EXPAND_CONV) THEN REWRITE_TAC[];;

let VPAES_ENCRYPT_KEY_TO_BSAES_CORE = prove
 (BSAES_CORE_GOAL,
  CONCRETIZE_F_EVENTS_TAC
   `\(src:int32) (dst:int32) (n:num) (pc:num).
      APPEND (f_ev_post src dst n pc)
        (APPEND (ENUMERATEL n (f_ev_loop src dst n pc)) (f_ev_entry src dst n pc))
      :(aarch32_uarch_event) list` THEN
  REPEAT META_EXISTS_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst VPAES_CTR32_EXEC; VPAES_KEY_BLOCKS; VPAES_BUF_BLOCKS] THEN
  MAP_EVERY X_GEN_TAC [`e:aarch32_uarch_event list`; `src:int32`; `dst:int32`; `n:num`;
                       `kv:int128 list`; `pc:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(n = 0) /\ n <= 13 /\ ODD n` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `n = 9 \/ n = 11 \/ n = 13` THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `n:num` `pc + 0xa8c` `pc + 0xa8c` BSAES_INV THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* The rounds field, and key 0 through the output transform alone. *)
    ENSURES_INIT_TAC "s0" THEN BSAES_SRC_HALVES_TAC `0` THEN
    CTR_STEPS_TAC (1--3) THEN CTR_CSTEPS_TAC [4] THEN CTR_STEPS_TAC (5--12) THEN
    BSAES_TRANSFORM_TAC 13 `EL 0 (kv:int128 list)` 0xa84 THEN CTR_STEPS_TAC (14--15) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUB_0];
      CONV_TAC NUM_REDUCE_CONV;
      SUBGOAL_THEN `read (memory :> bytes128 dst) s15 = vpaes_to_bsaes_key n 0 (EL 0 kv)`
        MP_TAC THENL
       [MATCH_MP_TAC VPAES_BYTES128_JOIN THEN ASM_REWRITE_TAC[vpaes_to_bsaes_key] THEN
        CONV_TAC(ONCE_DEPTH_CONV AARCH32_SIMD_EXPAND_CONV) THEN REWRITE_TAC[];
        REWRITE_TAC[VPAES_READ_BYTES128_VAL; ONE; vpaes_blocks_num; MULT_CLAUSES;
                    ADD_CLAUSES] THEN
        BETA_TAC THEN REWRITE_TAC[]];
      DISCHARGE_SAFETY_PROPERTY_TAC];

    (* A middle key i + 1: its ShiftRows undone, the circulant, the offset,
       and the output transform. The loop runs while keys remain. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[COND_ID] THEN
    BSAES_KEY_IN_TAC `i + 1` THEN
    CTR_STEPS_TAC [8] THEN
    MP_TAC(SPECL [`n:num`; `i:num`] BSAES_ZF) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th; CONJUNCT2 th])) THEN
    CTR_STEPS_TAC (9--18) THEN
    SUBGOAL_THEN `read Q0 s18 = vpaes_mix3 y`
      (fun th -> FIRST_X_ASSUM (K ALL_TAC o check (fun a -> is_eq (concl a) &&
        lhs (concl a) = lhs (concl th))) THEN ASSUME_TAC th) THENL
     [ASM_REWRITE_TAC[] THEN VPAES_LANES_TAC [vpaes_mix3] THEN
      REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    CTR_STEPS_TAC (19--20) THEN
    BSAES_TRANSFORM_TAC 21
      `word_xor (vpaes_mix3 y) (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b)` 0xadc THEN
    CTR_STEPS_TAC (22--24) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(i + 1 = 0) /\ i + 1 <= n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[VP_ADD_ADD; ARITH_RULE `16 * (i + 1) + 16 = 16 * ((i + 1) + 1)`];
      REWRITE_TAC[VP_ADD_ADD; ARITH_RULE `16 * (i + 1) + 16 = 16 * ((i + 1) + 1)`];
      ASM_SIMP_TAC[VPAES_SR_NEXT];
      BSAES_KEY_OUT_TAC;
      DISCHARGE_SAFETY_PROPERTY_TAC];

    (* The last key n + 1: its ShiftRows undone and 0x63 removed. *)
    REWRITE_TAC[ARITH_RULE `(n + 1) - n = 1`] THEN
    BSAES_KEY_IN_TAC `n + 1` THEN CTR_STEPS_TAC (8--12) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `~(n + 1 = 0) /\ ~(n + 1 <= n)` STRIP_ASSUME_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `n + 2 = (n + 1) + 1`] THEN BSAES_KEY_OUT_TAC;
      DISCHARGE_SAFETY_PROPERTY_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* From entry to return.                                                     *)
(* ------------------------------------------------------------------------- *)

let BSAES_SUB8 = WORD_BLAST `word_sub (sp:int32) (word 8) = word_add sp (word 4294967288)`;;

(* Through the push of R11 and LR into the 8 bytes below SP, and the pop of
   them into R11 and PC. *)
let VPAES_ENCRYPT_KEY_TO_BSAES_SUBROUTINE_CORRECT = prove
 (`exists f_events. !e src dst n kv pc stackpointer returnaddress.
    (n = 9 \/ n = 11 \/ n = 13) /\ 128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\
    aarch32_nowrap src 244 /\ aarch32_nowrap dst 244 /\
    nonoverlapping (word pc,0xbe4) (dst,244) /\ nonoverlapping (src,244) (dst,244) /\
    aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
    aarch32_nowrap (word_sub stackpointer (word 8)) 8 /\
    ALL (nonoverlapping (word_sub stackpointer (word 8),8)) [word pc,0xbe4; src,244; dst,244]
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = word (pc + 0xa50) /\
           read SP s = stackpointer /\ read LR s = returnaddress /\
           C_ARGUMENTS [dst; src] s /\
           read (memory :> bytes32 (word_add src (word 240))) s = word n /\
           (!j. j < n + 2
                ==> read (memory :> bytes128 (word_add src (word (16 * j)))) s = EL j kv) /\
           read events s = e)
      (\s. read PC s = returnaddress /\
           read (memory :> bytes32 (word_add dst (word 240))) s = word (n + 1) /\
           (!j. j < n + 2
                ==> read (memory :> bytes128 (word_add dst (word (16 * j)))) s =
                    vpaes_to_bsaes_key n j (EL j kv)) /\
           (?e2. read events s = APPEND e2 e /\
                 e2 = f_events src dst n pc stackpointer returnaddress /\
                 memaccess_inbounds e2
                   [word pc,0xbe4; src,244; word_sub stackpointer (word 8),8]
                   [dst,244; word_sub stackpointer (word 8),8]))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(dst,244); memory :> bytes(word_sub stackpointer (word 8),8)])`,
  X_CHOOSE_THEN `f_events_callee:int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "core") VPAES_ENCRYPT_KEY_TO_BSAES_CORE THEN
  META_EXISTS_TAC THEN
  REWRITE_TAC[fst VPAES_CTR32_EXEC; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              ALL; SOME_FLAGS; VPAES_KEY_BLOCKS; VPAES_BUF_BLOCKS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS th @ CONJUNCTS(REWRITE_RULE[BSAES_SUB8] th))) THEN
  SUBGOAL_THEN `n <= 13` ASSUME_TAC THENL
   [UNDISCH_TAC `n = 9 \/ n = 11 \/ n = 13` THEN ARITH_TAC; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "init_R11" `R11` THEN
  ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC [1] THEN
  REMOVE_THEN "core" (MP_TAC o SPECL [`read events s1`; `src:int32`; `dst:int32`; `n:num`;
    `kv:int128 list`; `pc:num`]) THEN
  ASM_REWRITE_TAC[SOME_FLAGS; fst VPAES_CTR32_EXEC; C_ARGUMENTS; VPAES_KEY_BLOCKS;
                  VPAES_BUF_BLOCKS] THEN
  AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC "s2" THEN
  CTR_STEPS_TAC [3] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN
  CONJ_TAC THENL
   [SAFE_META_EXISTS_TAC allowed_vars_e THEN CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; ALL_TAC] THEN
    CONJ_TAC THENL [FULL_UNIFY_F_EVENTS_TAC; ALL_TAC] THEN
    REWRITE_TAC[BSAES_SUB8] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;
    REWRITE_TAC[BSAES_SUB8] THEN MONOTONE_MAYCHANGE_TAC]);;

(* With n 9, 11, or 13 and the round keys ks in the form vpaes_schedule puts
   them, the routine leaves bsaes_schedule's, for _bsaes_key_convert. *)
let VPAES_ENCRYPT_KEY_TO_BSAES_FIPS197_SUBROUTINE_CORRECT = prove
 (`exists f_events. !e src dst n ks pc stackpointer returnaddress.
    (n = 9 \/ n = 11 \/ n = 13) /\ 128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\
    aarch32_nowrap src 244 /\ aarch32_nowrap dst 244 /\
    nonoverlapping (word pc,0xbe4) (dst,244) /\ nonoverlapping (src,244) (dst,244) /\
    aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
    aarch32_nowrap (word_sub stackpointer (word 8)) 8 /\
    ALL (nonoverlapping (word_sub stackpointer (word 8),8)) [word pc,0xbe4; src,244; dst,244]
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = word (pc + 0xa50) /\
           read SP s = stackpointer /\ read LR s = returnaddress /\
           C_ARGUMENTS [dst; src] s /\
           read (memory :> bytes32 (word_add src (word 240))) s = word n /\
           (!j. j < n + 2
                ==> read (memory :> bytes128 (word_add src (word (16 * j)))) s =
                    EL j (vpaes_schedule n ks)) /\
           read events s = e)
      (\s. read PC s = returnaddress /\
           read (memory :> bytes32 (word_add dst (word 240))) s = word (n + 1) /\
           (!j. j < n + 2
                ==> read (memory :> bytes128 (word_add dst (word (16 * j)))) s =
                    EL j (bsaes_schedule n ks)) /\
           (?e2. read events s = APPEND e2 e /\
                 e2 = f_events src dst n pc stackpointer returnaddress /\
                 memaccess_inbounds e2
                   [word pc,0xbe4; src,244; word_sub stackpointer (word 8),8]
                   [dst,244; word_sub stackpointer (word 8),8]))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(dst,244); memory :> bytes(word_sub stackpointer (word 8),8)])`,
  X_CHOOSE_THEN `f:int32->int32->num->num->int32->int32->aarch32_uarch_event list`
    (LABEL_TAC "correct") VPAES_ENCRYPT_KEY_TO_BSAES_SUBROUTINE_CORRECT THEN
  EXISTS_TAC `f:int32->int32->num->num->int32->int32->aarch32_uarch_event list` THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ODD n` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1) THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  REMOVE_THEN "correct" (MP_TAC o SPECL [`e:aarch32_uarch_event list`; `src:int32`;
    `dst:int32`; `n:num`; `vpaes_schedule n ks`; `pc:num`; `stackpointer:int32`;
    `returnaddress:int32`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  GEN_TAC THEN REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM VPAES_TO_BSAES_SCHEDULE]);;

(* The trace and its accesses for any key: a function of the addresses and
   the public round count alone. *)
let VPAES_ENCRYPT_KEY_TO_BSAES_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n src dst pc ret sp.
     (n = 9 \/ n = 11 \/ n = 13) /\ 128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\
     aarch32_nowrap src 244 /\ aarch32_nowrap dst 244 /\
     nonoverlapping (word pc,0xbe4) (dst,244) /\ nonoverlapping (src,244) (dst,244) /\
     aarch32_bx_target ret /\ aligned 4 sp /\ aarch32_nowrap (word_sub sp (word 8)) 8 /\
     ALL (nonoverlapping (word_sub sp (word 8),8)) [word pc,0xbe4; src,244; dst,244]
     ==> ?delta. !e. ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = word (pc + 0xa50) /\
            read SP s = sp /\ read LR s = ret /\ C_ARGUMENTS [dst; src] s /\
            read (memory :> bytes32 (word_add src (word 240))) s = word n /\
            read events s = e)
       (\s. read PC s = ret /\ read events s = APPEND delta e /\
            memaccess_inbounds delta [word pc,0xbe4; src,244; word_sub sp (word 8),8]
                                     [dst,244; word_sub sp (word 8),8])
       (\s s'. T)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_THEN `f:int32->int32->num->num->int32->int32->aarch32_uarch_event list`
    (LABEL_TAC "correct") VPAES_ENCRYPT_KEY_TO_BSAES_SUBROUTINE_CORRECT THEN
  EXISTS_TAC `f (src:int32) (dst:int32) (n:num) (pc:num) (sp:int32) (ret:int32)
              :aarch32_uarch_event list` THEN
  X_GEN_TAC `e:aarch32_uarch_event list` THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s0:aarch32state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REMOVE_THEN "correct" (MP_TAC o SPECL [`e:aarch32_uarch_event list`; `src:int32`;
    `dst:int32`; `n:num`;
    `list_of_seq (\j. read (memory :> bytes128 (word_add src (word (16 * j)))) s0) (n + 2)`;
    `pc:num`; `sp:int32`; `ret:int32`]) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:aarch32state`) THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  GEN_TAC THEN REWRITE_TAC[] THEN MESON_TAC[]));;
