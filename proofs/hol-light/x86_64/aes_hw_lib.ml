(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* What rind's proofs of aws-lc's AES-NI routines share: blocks in memory,   *)
(* the key schedule by key size, and stepping SSE code on the YMM registers. *)
(* ========================================================================= *)

needs "x86_64/aes_hw_spec.ml";;

(* blocks_num f j m is the 16m bytes of the blocks f j, ..., f (j + m - 1) read
   as a little-endian number, as memory holds them one after another. *)
let blocks_num = define
 `(!f j. blocks_num (f:num->int128) j 0 = 0) /\
  (!f j m. blocks_num f j (SUC m) = val(f j) + 2 EXP 128 * blocks_num f (j + 1) m)`;;

let aes_key_num = new_definition
 `aes_key_num (ks:int128 list) = blocks_num (\i. EL i ks) 0 (LENGTH ks)`;;

let ADD_MULT_EXP_EQ = prove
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
 (`!(a:int64) s x. read (memory :> bytes128 a) s = x <=>
                   read (memory :> bytes(a,16)) s = val(x:int128)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES128_WBYTES] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_READ_WBYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let READ_BLOCKS = prove
 (`!m (f:num->int128) j (a:int64) s.
        read (memory :> bytes(a,16 * m)) s = blocks_num f j m <=>
        !i. i < m ==> read (memory :> bytes128(word_add a (word(16 * i)))) s =
                      f(j + i)`,
  INDUCT_TAC THEN REWRITE_TAC[blocks_num; CONJUNCT1 LT; MULT_CLAUSES] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `16 * m + 16 = 16 + 16 * m`; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[ARITH_RULE `8 * 16 = 128`] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ADD_MULT_EXP_EQ o lhand o snd) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `(f:num->int128) j` VAL_BOUND) THEN
    MP_TAC(ISPECL [`a:int64`; `16`] READ_BYTES_BOUND) THEN
    REWRITE_TAC[DIMINDEX_128] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM READ_BYTES128_VAL] THEN
  REWRITE_TAC[FORALL_LT_SUC_SPLIT] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              ARITH_RULE `(j + 1) + i = SUC(j + i)`]);;

let READ_KEY = prove
 (`!ks (a:int64) s.
     read (memory :> bytes(a,16 * LENGTH ks)) s = aes_key_num ks <=>
     !i. i < LENGTH ks
         ==> read (memory :> bytes128(word_add a (word(16 * i)))) s = EL i ks`,
  REWRITE_TAC[aes_key_num; READ_BLOCKS; ADD_CLAUSES]);;

let rec SUCS_CONV tm = TRY_CONV (num_CONV THENC RAND_CONV SUCS_CONV) tm;;

(* AES_EXPAND n: a key schedule of n round keys, as its elements. *)
let aes_expand n =
  let ks = `ks:int128 list` in
  let lst = mk_list(map (fun i -> mk_comb(mk_comb(`EL:num->int128 list->int128`,
                       mk_small_numeral i), ks)) (0--(n-1)), `:int128`) in
  let len = mk_eq(`LENGTH(ks:int128 list)`, mk_small_numeral n) in
  let eqth = prove(mk_imp(len, mk_eq(ks, lst)),
    SPEC_TAC(ks,ks) THEN
    GEN_TAC THEN CONV_TAC(LAND_CONV(RAND_CONV SUCS_CONV)) THEN
    REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; IMP_CONJ] THEN
    REPEAT(REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REFL_TAC) in
  let th = UNDISCH eqth in
  let dth = REWRITE_CONV[aes_hw_decrypt; HD; TL; BUTLAST; LAST; NOT_CONS_NIL;
                         aes_hw_dec_rounds]
              (list_mk_comb(`aes_hw_decrypt`, [lst; `x:int128`]))
  and eth = REWRITE_CONV[aes_hw_encrypt; HD; TL; BUTLAST; LAST; NOT_CONS_NIL;
                         aes_hw_rounds]
              (list_mk_comb(`aes_hw_encrypt`, [lst; `x:int128`])) in
  let d = TRANS (AP_THM (AP_TERM `aes_hw_decrypt` th) `x:int128`) dth
  and e = TRANS (AP_THM (AP_TERM `aes_hw_encrypt` th) `x:int128`) eth in
  GEN ks (DISCH len (CONJ (GEN `x:int128` d) (GEN `x:int128` e)));;

let AES_EXPAND_11 = aes_expand 11;;

let AES_EXPAND_13 = aes_expand 13;;

let AES_EXPAND_15 = aes_expand 15;;

let AES_EXPAND_TAC =
  FIRST_ASSUM(fun th ->
    FIRST(map (fun eth g -> REWRITE_TAC[MATCH_MP eth th] g)
              [AES_EXPAND_11; AES_EXPAND_13; AES_EXPAND_15]));;

(* With r IN {9,11,13} and LENGTH ks = r + 2 among the assumptions, splits
   the goal into the three key sizes, with the key schedule read as its round
   keys EL i ks and AES as its rounds. *)
let KEY_CASES_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `LENGTH(ks:int128 list)`
    then REWRITE_TAC[GSYM th] THEN ASSUME_TAC th else failwith "") THEN
  REWRITE_TAC[READ_KEY] THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] `(r:num) IN s`) o concl)) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
  AES_EXPAND_TAC;;

(* Steps from state s(n-1) until the program counter is pc + target, naming
   the states sn, s(n+1), ... *)
let current_offset (asl,w) =
  let s = rand w in
  let pat = mk_eq(mk_comb(`read RIP`, s), `word(pc + k):int64`)
  and pat0 = mk_eq(mk_comb(`read RIP`, s), `word pc:int64`) in
  try let th = snd(find (fun (_,th) -> can (term_match [] pat) (concl th)) asl) in
      dest_small_numeral(rand(rand(rand(concl th))))
  with Failure _ ->
    let _ = find (fun (_,th) -> can (term_match [] pat0) (concl th)) asl in 0;;

let rec X86_STEPS_UNTIL_TAC execth target n (asl,w as g) =
  if current_offset g = target then ALL_TAC g
  else (X86_STEPS_TAC execth [n] THEN
        X86_STEPS_UNTIL_TAC execth target (n + 1)) g;;

(* SSE instructions write an XMM register's low 128 bits and keep the rest of
   its YMM register, so the simulation tracks each YMM register whole, as an
   unknown high half joined to the XMM value. *)
let WORD_SUBWORD_JOIN_128 = prove
 (`(!(h:int128) (l:int128). word_subword (word_join h l:256 word) (0,128):int128 = l) /\
   (!(h:int128) (l:int128). word_subword (word_join h l:256 word) (128,128):int128 = h)`,
  CONV_TAC WORD_BLAST);;

let XMM_YMMS =
  [XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7;
   XMM8; XMM9; XMM10; XMM11; XMM12; XMM13; XMM14; XMM15];;

let YMM_OF_XMM = prove
 (`!(c:(x86state,256 word)component) s x.
     read (c :> zerotop_128) s = x ==> ?h. read c s = word_join (h:int128) x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; zerotop_128; through; read] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `word_subword (read (c:(x86state,256 word)component) (s:x86state)) (128,128):int128` THEN
  CONV_TAC WORD_BLAST);;

let XMM_OF_YMM = prove
 (`!(c:(x86state,256 word)component) s h x.
     read c s = word_join (h:int128) x ==> read (c :> zerotop_128) s = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; zerotop_128; through; read] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC WORD_BLAST);;

let ymm_regs =
  [`YMM0`; `YMM1`; `YMM2`; `YMM3`; `YMM4`; `YMM5`; `YMM6`; `YMM7`;
   `YMM8`; `YMM9`; `YMM10`; `YMM11`; `YMM12`; `YMM13`; `YMM14`; `YMM15`];;

(* For the current state s, each YMM register gets an equation: its known XMM
   value joined to a fresh high half, or a fresh value. *)
let GHOST_YMMS_TAC (asl,w as g) =
  let s = rand w in
  let tac k ymm =
    let xmm = List.nth [`XMM0`; `XMM1`; `XMM2`; `XMM3`; `XMM4`; `XMM5`; `XMM6`;
                        `XMM7`; `XMM8`; `XMM9`; `XMM10`; `XMM11`; `XMM12`;
                        `XMM13`; `XMM14`; `XMM15`] k in
    let pat = mk_eq(mk_comb(mk_comb(`read:(x86state,int128)component->x86state->int128`, xmm), s),
                    `x:int128`) in
    let hv = mk_var("ymmh"^string_of_int k, `:int128`) in
    let yv = mk_var("ymmv"^string_of_int k, `:256 word`) in
    fun (asl,w as g) ->
      try let th = snd(find (fun (_,th) -> can (term_match [] pat) (concl th)) asl) in
          let th' = MATCH_MP YMM_OF_XMM (REWRITE_RULE XMM_YMMS th) in
          X_CHOOSE_THEN (variant (freesl(w::map (concl o snd) asl)) hv) ASSUME_TAC th' g
      with Failure _ ->
        let ex = mk_exists(yv, mk_eq(list_mk_comb(`read:(x86state,256 word)component->x86state->256 word`, [ymm; s]), yv)) in
        (SUBGOAL_THEN ex (X_CHOOSE_THEN (variant (freesl(w::map (concl o snd) asl)) yv) ASSUME_TAC)
         THENL [MESON_TAC[]; ALL_TAC]) g in
  EVERY (List.mapi tac ymm_regs) g;;

(* The XMM values of the current state from its YMM equations. *)
let XMMS_OF_YMMS_TAC (asl,w as g) =
  let s = rand w in
  let pat = mk_eq(mk_comb(`read (c:(x86state,256 word)component)`, s),
                  `word_join (h:int128) (x:int128):256 word`) in
  let ths = mapfilter (fun (_,th) ->
     if can (term_match [] pat) (concl th)
     then let c = rand(rator(lhs(concl th))) in
          if mem c ymm_regs then MATCH_MP XMM_OF_YMM th else fail()
     else fail()) asl in
  MAP_EVERY (ASSUME_TAC o REWRITE_RULE(map SYM XMM_YMMS)) ths g;;

let X86_XSTEPS_TAC execth snums =
  MAP_EVERY (fun n ->
    X86_STEPS_TAC execth [n] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUBWORD_JOIN_128])) snums;;

let rec X86_XSTEPS_UNTIL_TAC execth target n (asl,w as g) =
  if current_offset g = target then ALL_TAC g
  else (X86_XSTEPS_TAC execth [n] THEN
        X86_XSTEPS_UNTIL_TAC execth target (n + 1)) g;;

let xmm_reg i = mk_const("XMM"^string_of_int i,[]);;

let zmm_reg i = mk_const("ZMM"^string_of_int i,[]);;

let read_s c = mk_comb(mk_icomb(`read:(x86state,A)component->x86state->A`, c), `s:x86state`);;

let READ_BLOCKS_CONS = prove
 (`!m (f:num->int128) j (a:int64) s.
        read (memory :> bytes(a,16 * (m + 1))) s = blocks_num f j (m + 1) <=>
        read (memory :> bytes128 a) s = f j /\
        read (memory :> bytes(word_add a (word 16),16 * m)) s =
        blocks_num f (j + 1) m`,
  REWRITE_TAC[READ_BLOCKS; GSYM ADD1; FORALL_LT_SUC_SPLIT] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              ARITH_RULE `16 * i + 16 = 16 + 16 * i`;
              ARITH_RULE `SUC(j + i) = (j + 1) + i`]);;

let READ_BLOCKS_SNOC = prove
 (`!m (f:num->int128) j (a:int64) s.
        read (memory :> bytes(a,16 * (m + 1))) s = blocks_num f j (m + 1) <=>
        read (memory :> bytes(a,16 * m)) s = blocks_num f j m /\
        read (memory :> bytes128 (word_add a (word(16 * m)))) s = f(j + m)`,
  REWRITE_TAC[READ_BLOCKS; ARITH_RULE `i < m + 1 <=> i < m \/ i = m`] THEN
  MESON_TAC[]);;

(* ARITH_TAC over just the assumptions about numbers. *)
let NUM_ASM_ARITH_TAC =
  POP_ASSUM_LIST(fun ths ->
    let ok th =
      let c = concl th in
      let c = if is_neg c then rand c else c in
      frees c <> [] && forall (fun v -> type_of v = `:num`) (frees c) &&
      (is_eq c || is_binary "<" c || is_binary "<=" c) &&
      type_of(lhand c) = `:num` in
    MAP_EVERY MP_TAC (filter ok ths)) THEN ARITH_TAC;;

(* The proofs below are scripts of tactics, each applied to the first goal
   still open, as HOL Light's interactive e applies them. *)
let prove_steps (tm,tacs) =
  match rev_itlist (fun tac gs -> by (VALID tac) gs) tacs
          (mk_goalstate([],tm)) with
    (_,[],just) ->
      let th = just null_inst [] in
      if hyp th = [] && aconv (concl th) tm then th
      else failwith "prove_steps: wrong theorem"
  | _ -> failwith "prove_steps: unsolved goals";;

let READ_KEY_R = prove
 (`!ks (a:int64) s r.
     LENGTH ks = r + 2 /\
     read (memory :> bytes(a,16 * (r + 2))) s = aes_key_num ks
     ==> !i. i < r + 2
             ==> read (memory :> bytes128(word_add a (word(16 * i)))) s =
                 EL i ks`,
  MESON_TAC[READ_KEY]);;

let read_value c s asl =
  rhs(concl(snd(find (fun (_,th) ->
    let t = concl th in
    is_eq t && (let l = lhs t in
                is_comb l && rand l = s && is_comb(rator l) &&
                rand(rator l) = c)) asl)));;

(* Splits on the key size and expands AES into rounds, keeping the key
   schedule's region as it is, for proofs that call the helpers. *)
let KEY_CASES_KEEP_TAC =
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] `(r:num) IN s`) o concl)) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `LENGTH(ks:int128 list)`
    then ASSUME_TAC(CONV_RULE(RAND_CONV NUM_REDUCE_CONV) th)
    else failwith "") THEN
  AES_EXPAND_TAC;;

(* In the current state, the round keys from the key schedule's region. *)
let KEY_READS_TAC (asl,w as g) =
  let s = rand w in
  let th = snd(find (fun (_,th) ->
    can (term_match [] (subst [s,`s:x86state`]
      `read (memory :> bytes (key,16 * (r + 2))) s = aes_key_num ks`)) (concl th)) asl) in
  let r = lhand(rand(rand(rand(rand(lhand(lhs(concl th))))))) in
  let lth = snd(find (fun (_,th) -> concl th =
     mk_eq(`LENGTH(ks:int128 list)`, mk_binop `(+):num->num->num` r `2`)) asl) in
  (MP_TAC(MATCH_MP READ_KEY_R (CONJ lth th)) THEN
   CONV_TAC(LAND_CONV(NUM_REDUCE_CONV THENC EXPAND_CASES_CONV THENC
                      NUM_REDUCE_CONV)) THEN
   REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC) g;;

let WORD_ZX_ROUNDS = prove
 (`!r. r IN {9,11,13}
       ==> word_zx(word r:int32):int64 = word r /\
           word_zx(word_zx(word r:int32):int64):int32 = word r /\
           word_zx(word r:int32):int32 = word r`,
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

let NONOVERLAPPING_KEY = prove
 (`!r (key:int64) x l.
     r IN {9,11,13} /\ nonoverlapping (x,l) (key,256)
     ==> nonoverlapping (x,l) (key,16 * (r + 2))`,
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NONOVERLAPPING_TAC);;

let VAL_WORD_BLOCKS = prove
 (`!n. 16 * n < 2 EXP 64 ==> val(word(16 * n):int64) = 16 * n`,
  SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT]);;

let READ_BYTES_0 = prove
 (`!(a:int64) s. read (memory :> bytes(a,0)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;

(* Ghosts the YMM registers that have no YMM equation in the current state,
   as after a call whose lemma speaks of their XMM values. *)
let REGHOST_YMMS_TAC (asl,w as g) =
  let s = rand w in
  let has_ymm ymm =
    exists (fun (_,th) ->
      let c = concl th in
      is_eq c && (let l = lhs c in
                  is_comb l && rand l = s && is_comb(rator l) &&
                  rand(rator l) = ymm)) asl in
  let tac k ymm =
    let xmm = List.nth [`XMM0`; `XMM1`; `XMM2`; `XMM3`; `XMM4`; `XMM5`; `XMM6`;
                        `XMM7`; `XMM8`; `XMM9`; `XMM10`; `XMM11`; `XMM12`;
                        `XMM13`; `XMM14`; `XMM15`] k in
    let pat = mk_eq(mk_comb(mk_comb(`read:(x86state,int128)component->x86state->int128`, xmm), s),
                    `x:int128`) in
    let hv = mk_var("ymmh"^string_of_int k, `:int128`) in
    let yv = mk_var("ymmv"^string_of_int k, `:256 word`) in
    fun (asl,w as g) ->
      if has_ymm ymm then ALL_TAC g else
      try let th = snd(find (fun (_,th) -> can (term_match [] pat) (concl th)) asl) in
          let th' = MATCH_MP YMM_OF_XMM (REWRITE_RULE XMM_YMMS th) in
          X_CHOOSE_THEN (variant (freesl(w::map (concl o snd) asl)) hv) ASSUME_TAC th' g
      with Failure _ ->
        let ex = mk_exists(yv, mk_eq(list_mk_comb(`read:(x86state,256 word)component->x86state->256 word`, [ymm; s]), yv)) in
        (SUBGOAL_THEN ex (X_CHOOSE_THEN (variant (freesl(w::map (concl o snd) asl)) yv) ASSUME_TAC)
         THENL [MESON_TAC[]; ALL_TAC]) g in
  EVERY (List.mapi tac ymm_regs) g;;

let READ_BLOCKS_0 = prove
 (`!m (f:num->int128) (a:int64) s.
        read (memory :> bytes(a,16 * m)) s = blocks_num f 0 m <=>
        !i. i < m ==> read (memory :> bytes128(word_add a (word(16 * i)))) s = f i`,
  REWRITE_TAC[READ_BLOCKS; ADD_CLAUSES]);;

(* The decryption's frame: rsp aligned down to 16 below the saved rbp, whose
   call slot lies in the 48 bytes below the return address. *)
let WORD_AND_NOT_SUB_16 = prove
 (`!x m:int64. word_and x (word_not m) = word_sub x (word_and x m)`,
  BITBLAST_TAC);;

let VAL_ALIGN_16 = prove
 (`!x:int64. val(word_and x (word 18446744073709551600)) = val x - val x MOD 16`,
  GEN_TAC THEN
  SUBGOAL_THEN `word 18446744073709551600:int64 = word_not(word(2 EXP 4 - 1))` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;
    REWRITE_TAC[WORD_AND_NOT_SUB_16; VAL_WORD_SUB_CASES; VAL_WORD_AND_MASK_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_LE]]);;

let WORD_ALIGN_16 = prove
 (`!x:int64. word_and x (word 18446744073709551600) = word_sub x (word(val x MOD 16))`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_ALIGN_16; VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(x:int64) MOD 16 MOD 2 EXP 64 = val x MOD 16` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN MP_TAC(SPECL [`val(x:int64)`; `16`] MOD_LT_EQ) THEN ARITH_TAC;
    REWRITE_TAC[MOD_LE]]);;

(* The decryption's state after its frame is set up, at 0x654 (the tails of
   one to five blocks) and 0x566 (six or seven): blocks 0 to j - 1 are done,
   m blocks remain from j, and xmm10 holds the block that chains into j. *)
let READ_BLOCKS_SPLIT = prove
 (`!j m (f:num->int128) (a:int64) s.
     read (memory :> bytes(a,16 * (j + m))) s = blocks_num f 0 (j + m) <=>
     read (memory :> bytes(a,16 * j)) s = blocks_num f 0 j /\
     read (memory :> bytes(word_add a (word(16 * j)),16 * m)) s = blocks_num f j m`,
  REWRITE_TAC[READ_BLOCKS; ADD_CLAUSES] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; GSYM LEFT_ADD_DISTRIB] THEN
  REPEAT GEN_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_CASES_TAC `i < j` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i - j:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[ARITH_RULE `~(i < j) ==> j + i - j = i`]]]);;

(* For the tails: the m remaining blocks from j as single blocks at the
   addresses the simulation forms, and the reverse for the written ones. *)
let BLOCKS_EXPAND_CONV =
  REWRITE_CONV[READ_BLOCKS] THENC
  ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
  REWRITE_CONV[WORD_ADD_0; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD_CLAUSES];;

let next_index (asl,w) =
  let s = fst(dest_var(rand w)) in
  int_of_string(String.sub s 1 (String.length s - 1)) + 1;;

let WORD_NUM_REDUCE_CONV =
  DEPTH_CONV(fun t ->
    if is_comb t && is_const(rator t) && fst(dest_const(rator t)) = "word" &&
       is_binary "*" (rand t) && is_numeral(lhand(rand t)) && is_numeral(rand(rand t))
    then RAND_CONV NUM_REDUCE_CONV t else failwith "");;

let READ_BLOCKS_SPLIT_GEN = prove
 (`!k l (f:num->int128) j (a:int64) s.
     read (memory :> bytes(a,16 * (k + l))) s = blocks_num f j (k + l) <=>
     read (memory :> bytes(a,16 * k)) s = blocks_num f j k /\
     read (memory :> bytes(word_add a (word(16 * k)),16 * l)) s = blocks_num f (j + k) l`,
  REWRITE_TAC[READ_BLOCKS] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; GSYM LEFT_ADD_DISTRIB; GSYM ADD_ASSOC] THEN
  REPEAT GEN_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_CASES_TAC `i < k` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i - k:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[ARITH_RULE `~(i < k) ==> k + i - k = i`]]]);;

(* One block in memory as a 128-bit read. *)
let READ_ONE = prove
 (`!(f:num->int128) j (a:int64) s.
     read (memory :> bytes(a,16 * 1)) s = blocks_num f j 1 <=>
     read (memory :> bytes128 a) s = f j`,
  REWRITE_TAC[READ_BLOCKS; ARITH_RULE `i < 1 <=> i = 0`] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0];
    DISCH_TAC THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0]]);;

let READ_ONE16 = REWRITE_RULE[MULT_CLAUSES] READ_ONE;;

let BLOCK_AT = prove
 (`!(a:int64) (f:num->int128) j m s q k.
     read (memory :> bytes(word_add a (word(16 * j)),16 * m)) s = blocks_num f j m /\
     j <= q /\ q + k < j + m
     ==> read (memory :> bytes128(word_add a (word(16 * q + 16 * k)))) s = f(q + k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BLOCKS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(q + k) - j:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  ASM_SIMP_TAC[ARITH_RULE `j <= q ==> 16 * j + 16 * ((q + k) - j) = 16 * q + 16 * k`;
               ARITH_RULE `j <= q ==> j + ((q + k) - j) = q + k`]);;

(* A region a of l1 bytes at the offset k from b lies within b's l2 bytes. *)
let SUB_CONTAINED = prove
 (`!a b:int64 k l1 l2.
     word_sub a b = word k /\ k + l1 <= l2 /\ l2 < 2 EXP 64
     ==> contained (a,l1) (b,l2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(word k:int64) = k` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let NO_SLOT = prove
 (`!(x:int64) l (s:int64) m (t:int64) k.
     nonoverlapping (x,l) (s,m) /\ contained (t,k) (s,m)
     ==> nonoverlapping (x,l) (t,k) /\ nonoverlapping (t,k) (x,l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (x:int64,l) (t,k)` ASSUME_TAC THENL
   [MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`x:int64`; `l:num`; `s:int64`; `m:num`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL];
    ASM_MESON_TAC[NONOVERLAPPING_SYM]]);;

let SUB8 = prove
 (`!x:int64. word_sub x (word 8) = word_add x (word 18446744073709551608)`,
  GEN_TAC THEN
  SUBGOAL_THEN `word 18446744073709551608:int64 = word_neg(word 8)` SUBST1_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV; CONV_TAC WORD_RULE]);;

let ENSURES_WEAKEN = prove
 (`!(P:x86state->bool) Q Q' C C'.
     (!s. Q s ==> Q' s) /\ C subsumed C' /\ ensures x86 P Q C
     ==> ensures x86 P Q' C'`,
  MESON_TAC[ENSURES_POSTCONDITION_THM; ENSURES_FRAME_SUBSUMED]);;

let MOD8_LAST = prove
 (`!m. 8 <= m /\ m < 16 ==> m MOD 8 = m - 8`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC);;

let MOD8_NEXT = prove
 (`!m. 16 <= m ==> (m - 8) MOD 8 = m MOD 8`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m = (m - 8) + 1 * 8` (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD]]);;

(* Drops rbp from a frame whose code saves it and restores it, given
   rbp0, its value on entry, in the precondition. *)
let PRESERVE_RBP_TAC =
  MATCH_MP_TAC(ISPECL [`RBP`; `rbp0:int64`] ENSURES_MAYCHANGE_EXISTING_PRESERVED) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN
    PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[ASSIGNS_THM] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV
     COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV)) THEN
    REFL_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC; GSYM SEQ_ASSOC]];;

