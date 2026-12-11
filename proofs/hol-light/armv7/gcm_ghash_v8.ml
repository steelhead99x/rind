(*
 * Copyright 2014-2020 The OpenSSL Project Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *)

(* ========================================================================= *)
(* aws-lc's gcm_ghash_v8, as rind's build emits it.                         *)
(* ========================================================================= *)

(* The A32 routine `gcm_ghash_v8` in rind's low::arm::ghashv8_armx, which
   armv7 runs for GHASH on the crypto extension, with the table gcm_init_v8
   wrote. Its theorems hold for a caller in A32 or T32, so they cover every
   armv7 target. *)

needs "armv7/lib.ml";;
needs "common/ghash_nist_bridge.ml";;
needs "common/karatsuba_pmul.ml";;

(* admin/prove writes the routine's bytes, as rind's release build for
   armv7-unknown-linux-gnueabihf emits them, to armv7/gcm_ghash_v8.bin, and
   the definition fails unless they are these. The source spells the crypto
   extension's PMULL as .byte, which this names as it disassembles. *)
let gcm_ghash_v8_mc = define_assert_word_list "gcm_ghash_v8_mc"
  (term_of_bytes (load_file "armv7/gcm_ghash_v8.bin"))
[
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xf4200acf; (* vld1.64 {d0, d1}, [r0] *)
  0xe2533020; (* subs r3, r3, #32 *)
  0xe3a0c010; (* mov r12, #16 *)
  0xf46182cd; (* vld1.64 {d24, d25, d26, d27}, [r1]! *)
  0xf2f888e8; (* vext.64 q12, q12, q12, #0x1 *)
  0xf3c66e51; (* vmov.i8 q11, #0xe1 *)
  0xf461cacf; (* vld1.64 {d28, d29}, [r1] *)
  0xf2fcc8ec; (* vext.64 q14, q14, q14, #0x1 *)
  0x03a0c000; (* moveq r12, #0 *)
  0xf2b00840; (* vext.64 q0, q0, q0, #0x1 *)
  0xf4620acd; (* vld1.64 {d16, d17}, [r2]! *)
  0xf2f965f6; (* vshl.i64 q11, q11, #0x39 *)
  0xf3f00060; (* vrev64.8 q8, q8 *)
  0xf3b00040; (* vrev64.8 q0, q0 *)
  0xf2b068e0; (* vext.64 q3, q8, q8, #0x1 *)
  0x3a000032; (* blo 0x110 *)
  0xf4622acc; (* vld1.64 {d18, d19}, [r2], r12 *)
  0xf3f02062; (* vrev64.8 q9, q9 *)
  0xf2b2e8e2; (* vext.64 q7, q9, q9, #0x1 *)
  0xf3066150; (* veor q3, q3, q0 *)
  0xf2a88e8e; (* vmull.p64 q4, d24, d14 *)
  0xf34221de; (* veor q9, q9, q7 *)
  0xf2a9ce8f; (* vmull.p64 q6, d25, d15 *)
  0xea000002; (* b 0x70 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf2f64846; (* vext.64 q10, q3, q3, #0x1 *)
  0xe2533020; (* subs r3, r3, #32 *)
  0xf2ac0e86; (* vmull.p64 q0, d28, d6 *)
  0x33a0c000; (* movlo r12, #0 *)
  0xf2aaaea2; (* vmull.p64 q5, d26, d18 *)
  0xf34441d6; (* veor q10, q10, q3 *)
  0xf2ad4e87; (* vmull.p64 q2, d29, d7 *)
  0xf3000158; (* veor q0, q0, q4 *)
  0xf2ab2ea5; (* vmull.p64 q1, d27, d21 *)
  0xf4620acc; (* vld1.64 {d16, d17}, [r2], r12 *)
  0xf304415c; (* veor q2, q2, q6 *)
  0x03a0c000; (* moveq r12, #0 *)
  0xf302215a; (* veor q1, q1, q5 *)
  0xf2f02844; (* vext.64 q9, q0, q2, #0x1 *)
  0xf3404154; (* veor q10, q0, q2 *)
  0xf3022172; (* veor q1, q1, q9 *)
  0xf4622acc; (* vld1.64 {d18, d19}, [r2], r12 *)
  0xf3f00060; (* vrev64.8 q8, q8 *)
  0xf3022174; (* veor q1, q1, q10 *)
  0xf2e04e26; (* vmull.p64 q10, d0, d22 *)
  0xf3f02062; (* vrev64.8 q9, q9 *)
  0xf2234113; (* vorr d4, d3, d3 *)
  0xf2203110; (* vorr d3, d0, d0 *)
  0xf2b2e8e2; (* vext.64 q7, q9, q9, #0x1 *)
  0xf2b068e0; (* vext.64 q3, q8, q8, #0x1 *)
  0xf3020174; (* veor q0, q1, q10 *)
  0xf2a88e8e; (* vmull.p64 q4, d24, d14 *)
  0xf3066154; (* veor q3, q3, q2 *)
  0xf2f04840; (* vext.64 q10, q0, q0, #0x1 *)
  0xf2a00e26; (* vmull.p64 q0, d0, d22 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf34221de; (* veor q9, q9, q7 *)
  0xf3066150; (* veor q3, q3, q0 *)
  0xf2a9ce8f; (* vmull.p64 q6, d25, d15 *)
  0x2affffdc; (* bhs 0x70 *)
  0xf3044174; (* veor q2, q2, q10 *)
  0xf2b068e0; (* vext.64 q3, q8, q8, #0x1 *)
  0xe2933020; (* adds r3, r3, #32 *)
  0xf3000154; (* veor q0, q0, q2 *)
  0x0a000012; (* beq 0x15c *)
  0xf2f04840; (* vext.64 q10, q0, q0, #0x1 *)
  0xf3066150; (* veor q3, q3, q0 *)
  0xf34021f4; (* veor q9, q8, q10 *)
  0xf2a80e86; (* vmull.p64 q0, d24, d6 *)
  0xf34221d6; (* veor q9, q9, q3 *)
  0xf2a94e87; (* vmull.p64 q2, d25, d7 *)
  0xf2aa2ea2; (* vmull.p64 q1, d26, d18 *)
  0xf2f02844; (* vext.64 q9, q0, q2, #0x1 *)
  0xf3404154; (* veor q10, q0, q2 *)
  0xf3022172; (* veor q1, q1, q9 *)
  0xf3022174; (* veor q1, q1, q10 *)
  0xf2e04e26; (* vmull.p64 q10, d0, d22 *)
  0xf2234113; (* vorr d4, d3, d3 *)
  0xf2203110; (* vorr d3, d0, d0 *)
  0xf3020174; (* veor q0, q1, q10 *)
  0xf2f04840; (* vext.64 q10, q0, q0, #0x1 *)
  0xf2a00e26; (* vmull.p64 q0, d0, d22 *)
  0xf34441d4; (* veor q10, q10, q2 *)
  0xf3000174; (* veor q0, q0, q10 *)
  0xf3b00040; (* vrev64.8 q0, q0 *)
  0xf2b00840; (* vext.64 q0, q0, q0, #0x1 *)
  0xf4000acf; (* vst1.64 {d0, d1}, [r0] *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe12fff1e; (* bx lr *)
];;

let GCM_GHASH_V8_EXEC = AARCH32_MK_EXEC_RULE gcm_ghash_v8_mc;;

(* ------------------------------------------------------------------------- *)
(* Facts about the values the code computes.                                 *)
(* ------------------------------------------------------------------------- *)

(* VEXT of a register with itself by 8 bytes swaps its halves. *)
let WORD_SUBWORD_JOIN_SWAP = prove
 (`!x:int128. word_subword (word_join x x:256 word) (64,128):int128 =
              word_join (word_subword x (0,64):int64) (word_subword x (64,64):int64)`,
  GEN_TAC THEN BITBLAST_TAC);;

let GHASHV8_H2 = prove
 (`!ht. h_power ht 1 = polyval_dot ht ht`,
  REWRITE_TAC[num_CONV `1`; h_power]);;

(* SUBS of 32 sets C unless it borrows and Z when the result is 0. *)
let GHASHV8_SUBS_FLAGS = prove
 (`!m. m < 2 EXP 32
       ==> ((&(val(word m:int32)) - &32:int =
             &(val(word_sub (word m) (word 32):int32))) <=> 32 <= m) /\
           (val(word_sub (word m) (word 32):int32) = 0 <=> m = 32)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32; MOD_LT;
               ARITH_RULE `32 < 2 EXP 32`] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUB] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* The modulo-scheduled loop stops advancing its input pointer, by zeroing
   R12, so that it reads the last block again rather than past the input:
   it reads block MIN i (n - 1) where it would read block i. *)
let GHASHV8_ADDR = prove
 (`!(inp:int32) n i j.
     1 <= n /\ j = i + 1
     ==> word_add (word_add inp (word(16 * MIN i (n - 1))))
                  (if j < n then word 16 else word 0) =
         word_add inp (word(16 * MIN j (n - 1)))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `MIN i (n - 1) = i /\ MIN (i + 1) (n - 1) = i + 1`
     (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[WORD_ADD_ADD_WORD; ARITH_RULE `16 * i + 16 = 16 * (i + 1)`];
    SUBGOAL_THEN `MIN i (n - 1) = n - 1 /\ MIN (i + 1) (n - 1) = n - 1`
     (fun th -> REWRITE_TAC[th; WORD_ADD_0]) THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC]);;

let GHASHV8_R3 = prove
 (`!n k. 32 * (k + 1) <= 16 * n
         ==> word_sub (word(16 * n - 32 * (k + 1))) (word 32):int32 =
             word_sub (word(16 * n)) (word(32 * (k + 2)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WORD_SUB] THEN
  REWRITE_TAC[ARITH_RULE `32 * (k + 2) = 32 * (k + 1) + 32`; WORD_ADD] THEN
  CONV_TAC WORD_RULE);;

(* Folding in one block, or two, extends the fold. *)
let GHASHV8_ACC_STEP1 = prove
 (`!ht a (f:num->int128) m.
     ghash_polyval_acc ht a (list_of_seq f (m + 1)) =
     polyval_dot (word_xor (ghash_polyval_acc ht a (list_of_seq f m)) (f m)) ht`,
  REWRITE_TAC[GSYM ADD1; list_of_seq; GHASH_ACC_APPEND; ghash_polyval_acc]);;

let GHASHV8_ACC_STEP2 = prove
 (`!ht a (f:num->int128) k.
     ghash_polyval_acc ht a (list_of_seq f (2 * k + 2)) =
     ghash_polyval_acc ht (ghash_polyval_acc ht a (list_of_seq f (2 * k)))
                       [f (2 * k); f (2 * k + 1)]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2 * k + 2 = SUC(SUC(2 * k))`] THEN
  REWRITE_TAC[list_of_seq] THEN
  REWRITE_TAC[GHASH_ACC_APPEND; ghash_polyval_acc; ADD1]);;

(* The code's Karatsuba tidy-up and two-phase reduction of the products lo,
   hi, and mid, as its registers hold them, compute Gueron's Proposition 3
   reduction of the 256-bit product Karatsuba's three make. Being linear in
   lo, hi, and mid, this holds for the loop's sums of two products too. *)
let GHASHV8_REDUCE = prove
 (`!lo hi mid:int128.
    let m = word_xor (word_xor mid (word_subword (word_join hi lo:256 word) (64,128):int128))
                     (word_xor lo hi) in
    let x = word_xor (word_join (word_subword lo (0,64):int64) (word_subword m (0,64):int64):int128)
                     (word_pmul (word_subword lo (0,64):int64) (word 13979173243358019584:int64):int128) in
    word_xor (word_pmul (word_subword x (0,64):int64) (word 13979173243358019584:int64):int128)
             (word_xor (word_join (word_subword hi (64,64):int64) (word_subword m (64,64):int64):int128)
                       (word_subword (word_join x x:256 word) (64,128):int128)) =
    polyval_reduce_prop3
     (word_xor (word_xor (word_zx lo:256 word)
                         (word_shl (word_zx (word_xor (word_xor mid lo) hi):256 word) 64))
               (word_shl (word_zx hi:256 word) 128))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[polyval_reduce_prop3] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[PMUL_W_64_128] THEN
  BITBLAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* ARITH_TAC over just the assumptions about numbers with no MIN or DIV. *)
let GHASHV8_ARITH_TAC : tactic = fun (asl,w as gl) ->
  let bad t = can (find_term (fun u -> match u with
    Const(("MIN"|"DIV"|"LENGTH"),_) -> true | _ -> false)) t in
  let numeric th = let c = concl th in let fv = frees c in
    fv <> [] && forall (fun v -> type_of v = `:num`) fv && not (bad c) in
  let ths = filter numeric (map snd asl) in
  (MAP_EVERY MP_TAC ths THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC) gl;;

(* Proves a conditional's value from the numbers. *)
let GHASHV8_FIX_TAC =
  REPEAT COND_CASES_TAC THEN TRY REFL_TAC THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN GHASHV8_ARITH_TAC;;

(* Splits on p, dropping a branch whose numbers contradict. *)
let GHASHV8_SPLIT_TAC p =
  ASM_CASES_TAC p THEN
  TRY(MATCH_MP_TAC(TAUT `F ==> q`) THEN GHASHV8_ARITH_TAC THEN NO_TAC);;

(* Rewrites the flags of state s with the assumptions about numbers, so the
   conditional instructions that read them are decided. *)
let GHASHV8_DECIDE_FLAGS_TAC s : tactic = fun (asl,w as gl) ->
  let cf = mk_comb(`read CF`, s) and zf = mk_comb(`read ZF`, s) in
  let isflag th = let c = concl th in is_iff c && (lhand c = cf || lhand c = zf) in
  let numeric th = let fv = frees (concl th) in
    fv <> [] && forall (fun v -> type_of v = `:num`) fv in
  let hyps = filter (fun th -> not (isflag th) && numeric th) (map snd asl) in
  RULE_ASSUM_TAC(fun th -> if isflag th then REWRITE_RULE hyps th else th) gl;;

(* After the loads of the table and Xi: the values in their simplest form. *)
let GHASHV8_CANON_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUBWORD_JOIN_SWAP]) THEN
  RULE_ASSUM_TAC(CONV_RULE(TRY_CONV(RAND_CONV(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REV64_BYTEREVERSE; AARCH32_JOIN_HALVES]);;

(* A product as the code computes it is the product in the order Karatsuba
   names it. *)
let GHASHV8_PMUL_TAC =
  GEN_REWRITE_TAC LAND_CONV [WORD_PMUL_SYM] THEN BINOP_TAC THEN
  REWRITE_TAC[karatsuba_mid] THEN BITBLAST_TAC;;

(* VREV64.8 of a loaded block, and VEXT of that, as byte reversals. *)
let GHASHV8_REV64_TAC =
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[byteswap128; GSYM REV64_BYTEREVERSE] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[];;
let GHASHV8_VEXT_TAC =
  REWRITE_TAC[WORD_SUBWORD_JOIN_SWAP; byteswap128] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[AARCH32_JOIN_HALVES];;

(* The odd block, from pc + 0x110 with the fold so far in Q0 as a and the
   block, byte-reversed, in Q3 as b, to the store of Xi; k numbers the first
   step. *)
let GHASHV8_TAIL_TAC k =
  AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (k--(k+6)) THEN
  SUBGOAL_THEN `word_xor a b:int128 = word_xor b a` SUBST1_TAC THENL
   [MATCH_ACCEPT_TAC WORD_XOR_SYM; ALL_TAC] THEN
  ABBREV_TAC `y = word_xor (b:int128) a` THEN
  REPLACE_READ_TAC `Q0`
   `word_pmul (word_subword (y:int128) (0,64):int64)
              (word_subword (ht:int128) (0,64):int64):int128`
   (MATCH_ACCEPT_TAC WORD_PMUL_SYM) THEN
  REPLACE_READ_TAC `Q2`
   `word_pmul (word_subword (y:int128) (64,64):int64)
              (word_subword (ht:int128) (64,64):int64):int128`
   (MATCH_ACCEPT_TAC WORD_PMUL_SYM) THEN
  REPLACE_READ_TAC `Q1`
   `word_pmul (word_xor (word_subword (y:int128) (0,64)) (word_subword y (64,64)):int64)
              (word_xor (word_subword (ht:int128) (0,64)) (word_subword ht (64,64)):int64):int128`
   (GEN_REWRITE_TAC LAND_CONV [WORD_PMUL_SYM] THEN BINOP_TAC THEN
    EXPAND_TAC "y" THEN REWRITE_TAC[karatsuba_mid; byteswap128] THEN BITBLAST_TAC) THEN
  ABBREV_TAC `p_lo = word_pmul (word_subword (y:int128) (0,64):int64)
                               (word_subword (ht:int128) (0,64):int64):int128` THEN
  ABBREV_TAC `p_hi = word_pmul (word_subword (y:int128) (64,64):int64)
                               (word_subword (ht:int128) (64,64):int64):int128` THEN
  ABBREV_TAC `p_mid = word_pmul
     (word_xor (word_subword (y:int128) (0,64)) (word_subword y (64,64)):int64)
     (word_xor (word_subword (ht:int128) (0,64)) (word_subword ht (64,64)):int64):int128` THEN
  AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC ((k+7)--(k+18)) THEN
  REPLACE_READ_TAC `Q0` `polyval_dot y ht`
   (REWRITE_TAC[polyval_dot; CONV_RULE(TOP_DEPTH_CONV let_CONV)
                               (SPEC_ALL PMUL_KARATSUBA)] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[polyval_reduce_prop3] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[PMUL_W_64_128] THEN
    BITBLAST_TAC) THEN
  AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC ((k+19)--(k+21)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  ASM_REWRITE_TAC[AARCH32_JOIN_HALVES; WORD_SUBWORD_JOIN_SWAP] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[REV64_BYTEREVERSE];;

(* ------------------------------------------------------------------------- *)
(* The loop.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* The loop's state at its head, pc + 0x70, before pair k, and at its BHS,
   pc + 0xf8, after pair k - 1, as aws-lc modulo-schedules it: Xi XOR block
   2k is in Q3, and the products of block 2k + 1's halves with the key's,
   and the XOR of its halves, are in Q4, Q6, and Q9, each block index
   clamped to the last block. At the BHS, C is set while pairs remain, and
   Q0, Q2, and Q10 hold the fold over blocks 0 to 2k - 1 split in three. *)
let GHASHV8_INV = `\k s.
  (read R0 s = xi /\ read R1 s = word_add htable (word 32) /\
   read R2 s = word_add inp (word(16 * MIN (2 * k + 2) (n - 1))) /\
   read R12 s = (if 2 * k + 2 < n then word 16 else word 0) /\
   read R3 s = word_sub (word(16 * n)) (word(32 * (k + 1))) /\
   read Q11 s = word 257870231182273679357317742937744867328 /\
   read Q12 s = ht /\
   read Q13 s = word_join (karatsuba_mid h2) (karatsuba_mid ht) /\
   read Q14 s = h2 /\
   read (memory :> bytes(inp,16 * n)) s = blocks_num (\i. EL i blocks) 0 n /\
   read Q8 s = byteswap128 (word_bytereverse (EL (MIN (2 * k) (n - 1)) blocks)) /\
   read Q3 s =
   word_xor (ghash_polyval_acc ht (word_bytereverse x)
              (list_of_seq (\j. word_bytereverse (EL j blocks)) (2 * k)))
            (word_bytereverse (EL (MIN (2 * k) (n - 1)) blocks)) /\
   read Q4 s =
   word_pmul (word_subword (word_bytereverse (EL (MIN (2 * k + 1) (n - 1)) blocks)) (0,64):int64)
             (word_subword (ht:int128) (0,64):int64):int128 /\
   read Q6 s =
   word_pmul (word_subword (word_bytereverse (EL (MIN (2 * k + 1) (n - 1)) blocks)) (64,64):int64)
             (word_subword (ht:int128) (64,64):int64):int128 /\
   read Q9 s =
   word_join (karatsuba_mid (word_bytereverse (EL (MIN (2 * k + 1) (n - 1)) blocks)))
             (karatsuba_mid (word_bytereverse (EL (MIN (2 * k + 1) (n - 1)) blocks)))) /\
  (read CF s <=> k < K) /\
  word_xor (read Q0 s) (word_xor (read Q2 s) (read Q10 s)) =
  ghash_polyval_acc ht (word_bytereverse x)
    (list_of_seq (\j. word_bytereverse (EL j blocks)) (2 * k))`;;

(* Pair k's state at pc + 0xa4, past its conditional moves: each Karatsuba
   product the sum of the two the pair needs, block 2k with Xi under H^2
   and block 2k + 1 under H. *)
let GHASHV8_MID = `\s.
   read R0 s = xi /\ read R1 s = word_add htable (word 32) /\
   read R2 s = word_add inp (word(16 * MIN (2 * k + 3) (n - 1))) /\
   read R12 s = (if 2 * k + 4 < n then word 16 else word 0) /\
   read R3 s = word_sub (word(16 * n)) (word(32 * (k + 2))) /\
   (read CF s <=> k + 1 < K) /\
   read Q11 s = word 257870231182273679357317742937744867328 /\
   read Q12 s = ht /\
   read Q13 s = word_join (karatsuba_mid h2) (karatsuba_mid ht) /\
   read Q14 s = h2 /\
   read (memory :> bytes(inp,16 * n)) s = blocks_num (\i. EL i blocks) 0 n /\
   read Q8 s = EL (MIN (2 * k + 2) (n - 1)) blocks /\
   read Q0 s =
   word_xor
    (word_pmul (word_subword (word_xor (ghash_polyval_acc ht (word_bytereverse x)
                    (list_of_seq (\j. word_bytereverse (EL j blocks)) (2 * k)))
                    (word_bytereverse (EL (2 * k) blocks))) (0,64):int64)
               (word_subword (h2:int128) (0,64):int64):int128)
    (word_pmul (word_subword (word_bytereverse (EL (2 * k + 1) blocks)) (0,64):int64)
               (word_subword (ht:int128) (0,64):int64):int128) /\
   read Q2 s =
   word_xor
    (word_pmul (word_subword (word_xor (ghash_polyval_acc ht (word_bytereverse x)
                    (list_of_seq (\j. word_bytereverse (EL j blocks)) (2 * k)))
                    (word_bytereverse (EL (2 * k) blocks))) (64,64):int64)
               (word_subword (h2:int128) (64,64):int64):int128)
    (word_pmul (word_subword (word_bytereverse (EL (2 * k + 1) blocks)) (64,64):int64)
               (word_subword (ht:int128) (64,64):int64):int128) /\
   read Q1 s =
   word_xor
    (word_pmul
      (word_xor
        (word_subword (word_xor (ghash_polyval_acc ht (word_bytereverse x)
           (list_of_seq (\j. word_bytereverse (EL j blocks)) (2 * k)))
           (word_bytereverse (EL (2 * k) blocks))) (0,64))
        (word_subword (word_xor (ghash_polyval_acc ht (word_bytereverse x)
           (list_of_seq (\j. word_bytereverse (EL j blocks)) (2 * k)))
           (word_bytereverse (EL (2 * k) blocks))) (64,64)):int64)
      (word_xor (word_subword (h2:int128) (0,64)) (word_subword h2 (64,64)):int64):int128)
    (word_pmul
      (word_xor (word_subword (word_bytereverse (EL (2 * k + 1) blocks)) (0,64))
                (word_subword (word_bytereverse (EL (2 * k + 1) blocks)) (64,64)):int64)
      (word_xor (word_subword (ht:int128) (0,64)) (word_subword ht (64,64)):int64):int128)`;;

(* From pair k's start to pc + 0xa4. *)
let GHASHV8_SEG1_TAC =
  REPLACE_READ_TAC `R3` `word_sub (word(16 * n)) (word(32 * (k + 2))):int32`
   (MATCH_MP_TAC GHASHV8_R3 THEN GHASHV8_ARITH_TAC) THEN
  AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [3] THEN
  REPLACE_READ_TAC `Q0`
   `word_pmul (word_subword (word_xor acc b0:int128) (0,64):int64)
              (word_subword (h2:int128) (0,64):int64):int128`
   (MATCH_ACCEPT_TAC WORD_PMUL_SYM) THEN
  AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [4] THEN
  REPLACE_READ_TAC `R12` `if 2 * k + 3 < n then word 16 else word 0:int32`
   GHASHV8_FIX_TAC THEN
  AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [5] THEN
  REPLACE_READ_TAC `Q5`
   `word_pmul (word_xor (word_subword (b1:int128) (0,64)) (word_subword b1 (64,64)):int64)
              (word_xor (word_subword (ht:int128) (0,64)) (word_subword ht (64,64)):int64):int128`
   GHASHV8_PMUL_TAC THEN
  AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (6--7) THEN
  REPLACE_READ_TAC `Q2`
   `word_pmul (word_subword (word_xor acc b0:int128) (64,64):int64)
              (word_subword (h2:int128) (64,64):int64):int128`
   (MATCH_ACCEPT_TAC WORD_PMUL_SYM) THEN
  AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (8--9) THEN
  REPLACE_READ_TAC `Q1`
   `word_pmul (word_xor (word_subword (word_xor acc b0:int128) (0,64))
                        (word_subword (word_xor acc b0) (64,64)):int64)
              (word_xor (word_subword (h2:int128) (0,64)) (word_subword h2 (64,64)):int64):int128`
   GHASHV8_PMUL_TAC THEN
  AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [10] THEN
  REPLACE_READ_TAC `Q8` `EL (MIN (2 * k + 2) (n - 1)) blocks:int128`
   (REWRITE_TAC[AARCH32_JOIN_HALVES]) THEN
  REPLACE_READ_TAC `R2` `word_add inp (word(16 * MIN (2 * k + 3) (n - 1))):int32`
   (EXPAND_TAC "a2" THEN MATCH_MP_TAC GHASHV8_ADDR THEN GHASHV8_ARITH_TAC) THEN
  AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (11--12) THEN
  REPLACE_READ_TAC `R12` `if 2 * k + 4 < n then word 16 else word 0:int32`
   GHASHV8_FIX_TAC THEN
  AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [13] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  GHASHV8_ARITH_TAC;;

(* The table's and Xi's 128-bit values as their halves, at the offsets the
   loads compute. *)
let GHASHV8_TABLE_TAC =
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP READ_BYTES128_HALVES o
    check (can (term_match [] `read (memory :> bytes128 a) s = x`) o concl))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 h_power; byteswap128; WORD_ADD_ADD_WORD]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  RULE_ASSUM_TAC(CONV_RULE(TRY_CONV(RAND_CONV(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV))));;

(* Block i's halves, from the blocks' memory, with i < n by f. *)
let GHASHV8_BLOCK_TAC i (f:tactic) =
  FIRST_ASSUM(MP_TAC o SPEC i o REWRITE_RULE[READ_BLOCKS] o
    check (can (term_match [] `read (memory :> bytes(a,l)) s = blocks_num f j m`) o concl)) THEN
  f THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP READ_BYTES128_HALVES);;

(* ------------------------------------------------------------------------- *)
(* The routine.                                                              *)
(* ------------------------------------------------------------------------- *)

(* With Xi's 16 bytes x, the table at htable as gcm_init_v8 writes it for
   the key h, and the n blocks at inp, the routine leaves in Xi SP 800-38D's
   GHASH under h of the blocks from x, every value in a block's byte order.
   rind calls it with at least one block. This runs from past the VPUSH to
   the VPOP. *)
let GCM_GHASH_V8_CORRECT = prove
 (`!xi htable inp n x h blocks pc.
     0 < n /\ 16 * n < 2 EXP 32 /\ LENGTH blocks = n /\
     aarch32_nowrap xi 16 /\ aarch32_nowrap htable 48 /\
     aarch32_nowrap inp (16 * n) /\
     nonoverlapping (word pc,0x170) (xi,16)
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) gcm_ghash_v8_mc /\
               read PC s = word (pc + 0x4) /\
               C_ARGUMENTS [xi; htable; inp; word(16 * n)] s /\
               read (memory :> bytes128 xi) s = x /\
               read (memory :> bytes128 htable) s =
               byteswap128 (h_power (ghash_twist h) 0) /\
               read (memory :> bytes128 (word_add htable (word 16))) s =
               word_join (karatsuba_mid (h_power (ghash_twist h) 1))
                         (karatsuba_mid (h_power (ghash_twist h) 0)) /\
               read (memory :> bytes128 (word_add htable (word 32))) s =
               byteswap128 (h_power (ghash_twist h) 1) /\
               (!i. i < n
                    ==> read (memory :> bytes128 (word_add inp (word(16 * i)))) s =
                        EL i blocks))
          (\s. read PC s = word (pc + 0x168) /\
               read (memory :> bytes128 xi) s =
               word_bytereverse
                (nist_ghash h (word_bytereverse x) (MAP word_bytereverse blocks)))
          (MAYCHANGE [PC; R1; R2; R3; R12] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes128 xi] ,,
           MAYCHANGE [events])`,
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst GCM_GHASH_V8_EXEC;
              NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. (!i. i < n
             ==> read (memory :> bytes128 (word_add inp (word(16 * i)))) s =
                 EL i blocks) <=>
        read (memory :> bytes(inp,16 * n)) s = blocks_num (\i. EL i blocks) 0 n`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[READ_BLOCKS; ADD_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[NIST_GHASH_IS_POLYVAL; GHASHV8_H2] THEN
  ONCE_REWRITE_TAC[MAP_LIST_OF_SEQ_EL] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ht = ghash_twist h` THEN ABBREV_TAC `h2 = polyval_dot ht ht` THEN
  ASM_CASES_TAC `n = 1` THENL
   [(* One block: straight to the odd block's multiply. *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
     [`q0:int128`,`read Q0`; `q1:int128`,`read Q1`; `q2:int128`,`read Q2`;
      `q3:int128`,`read Q3`; `q8:int128`,`read Q8`; `q9:int128`,`read Q9`;
      `q10:int128`,`read Q10`; `q11:int128`,`read Q11`; `q12:int128`,`read Q12`;
      `q13:int128`,`read Q13`; `q14:int128`,`read Q14`] THEN
    ENSURES_INIT_TAC "s0" THEN
    GHASHV8_BLOCK_TAC `0`
     (CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]) THEN
    GHASHV8_TABLE_TAC THEN
    AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (1--16) THEN
    GHASHV8_CANON_TAC THEN
    REPLACE_READ_TAC `Q8` `byteswap128 (word_bytereverse (EL 0 blocks:int128))`
     GHASHV8_REV64_TAC THEN
    ABBREV_TAC `b = word_bytereverse (EL 0 blocks:int128)` THEN
    ABBREV_TAC `a = word_bytereverse (x:int128)` THEN
    REWRITE_TAC[list_of_seq; num_CONV `1`; ghash_polyval_acc; APPEND] THEN
    ASM_REWRITE_TAC[] THEN
    GHASHV8_TAIL_TAC 17;
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `K = n DIV 2` THEN
  SUBGOAL_THEN `n = 2 * K \/ n = 2 * K + 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `2`] DIVISION) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_WHILE_PUP_TAC `K:num` `pc + 0x70` `pc + 0xf8` GHASHV8_INV THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;

    (* Into the loop: Xi and blocks 0 and 1 load, and with just two blocks
       R12 is zeroed so the next pair's loads stay on block 1. *)
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; list_of_seq; ghash_polyval_acc] THEN
    SUBGOAL_THEN `MIN 0 (n - 1) = 0 /\ MIN 1 (n - 1) = 1 /\
                  MIN 2 (n - 1) = (if 2 < n then 2 else 1)`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[MIN] THEN REPEAT CONJ_TAC THEN TRY COND_CASES_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
     [`q0:int128`,`read Q0`; `q1:int128`,`read Q1`; `q2:int128`,`read Q2`;
      `q3:int128`,`read Q3`; `q4:int128`,`read Q4`; `q5:int128`,`read Q5`;
      `q6:int128`,`read Q6`; `q7:int128`,`read Q7`; `q8:int128`,`read Q8`;
      `q9:int128`,`read Q9`; `q10:int128`,`read Q10`; `q11:int128`,`read Q11`;
      `q12:int128`,`read Q12`; `q13:int128`,`read Q13`; `q14:int128`,`read Q14`] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(MP_TAC o SPEC `0` o REWRITE_RULE[READ_BLOCKS] o
      check (can (term_match [] `read (memory :> bytes(a,l)) s = blocks_num f j m`) o concl)) THEN
    FIRST_ASSUM(MP_TAC o SPEC `1` o REWRITE_RULE[READ_BLOCKS] o
      check (can (term_match [] `read (memory :> bytes(a,l)) s = blocks_num f j m`) o concl)) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> 0 < n /\ 1 < n`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP READ_BYTES128_HALVES) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP READ_BYTES128_HALVES) THEN
    GHASHV8_TABLE_TAC THEN
    AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (1--2) THEN
    MP_TAC(SPEC `16 * n` GHASHV8_SUBS_FLAGS) THEN
    ANTS_TAC THENL
     [GHASHV8_ARITH_TAC; DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
    GHASHV8_SPLIT_TAC `32 <= 16 * n` THEN GHASHV8_SPLIT_TAC `16 * n = 32` THEN
    GHASHV8_DECIDE_FLAGS_TAC `s2:aarch32state` THEN
    AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (3--9) THEN
    REPLACE_READ_TAC `R12` `if 2 < n then word 16 else word 0:int32` GHASHV8_FIX_TAC THEN
    AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (10--17) THEN
    REPLACE_READ_TAC `R2` `word_add inp (word (16 * (if 2 < n then 2 else 1))):int32`
     (COND_CASES_TAC THEN REWRITE_TAC[WORD_ADD_0; WORD_ADD_ADD_WORD] THEN
      CONV_TAC NUM_REDUCE_CONV) THEN
    GHASHV8_CANON_TAC THEN
    REPLACE_READ_TAC `Q8` `byteswap128 (word_bytereverse (EL 0 blocks:int128))`
     GHASHV8_REV64_TAC THEN
    AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [18] THEN
    REPLACE_READ_TAC `Q9` `byteswap128 (word_bytereverse (EL 1 blocks:int128))`
     GHASHV8_REV64_TAC THEN
    AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [19] THEN
    REPLACE_READ_TAC `Q7` `word_bytereverse (EL 1 blocks:int128)` GHASHV8_VEXT_TAC THEN
    ABBREV_TAC `b0 = word_bytereverse (EL 0 blocks:int128)` THEN
    ABBREV_TAC `b1 = word_bytereverse (EL 1 blocks:int128)` THEN
    ABBREV_TAC `a0 = word_bytereverse (x:int128)` THEN
    AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [20] THEN
    REPLACE_READ_TAC `Q3` `word_xor a0 b0:int128` (MATCH_ACCEPT_TAC WORD_XOR_SYM) THEN
    AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [21] THEN
    REPLACE_READ_TAC `Q4`
     `word_pmul (word_subword (b1:int128) (0,64):int64)
                (word_subword (ht:int128) (0,64):int64):int128`
     (MATCH_ACCEPT_TAC WORD_PMUL_SYM) THEN
    AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [22] THEN
    REPLACE_READ_TAC `Q9` `word_join (karatsuba_mid b1) (karatsuba_mid b1):int128`
     (REWRITE_TAC[byteswap128; karatsuba_mid] THEN BITBLAST_TAC) THEN
    AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [23] THEN
    REPLACE_READ_TAC `Q6`
     `word_pmul (word_subword (b1:int128) (64,64):int64)
                (word_subword (ht:int128) (64,64):int64):int128`
     (MATCH_ACCEPT_TAC WORD_PMUL_SYM) THEN
    AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [24] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY(FIRST_ASSUM(fun th -> if concl th = `16 * n = 32`
          then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASM_REWRITE_TAC[WORD_SUB_REFL]
          else NO_TAC));

    (* Pair k: blocks 2k and 2k + 1 fold in, by Karatsuba's three products
       of each and one reduction of their sum, while blocks 2k + 2 and
       2k + 3 load for the next pair. *)
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[ARITH_RULE `2 * (k + 1) = 2 * k + 2 /\ 2 * (k + 1) + 1 = 2 * k + 3 /\
                            2 * (k + 1) + 2 = 2 * k + 4 /\ (k + 1) + 1 = k + 2`] THEN
    SUBGOAL_THEN `MIN (2 * k) (n - 1) = 2 * k /\ MIN (2 * k + 1) (n - 1) = 2 * k + 1`
     (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 0xa4` GHASHV8_MID THEN CONJ_TAC THENL
     [(* To pc + 0xa4, split on the flags SUBS sets. *)
      ABBREV_TAC `acc = ghash_polyval_acc ht (word_bytereverse x)
                         (list_of_seq (\j. word_bytereverse (EL j blocks)) (2 * k))` THEN
      ABBREV_TAC `b0 = word_bytereverse (EL (2 * k) blocks:int128)` THEN
      ABBREV_TAC `b1 = word_bytereverse (EL (2 * k + 1) blocks:int128)` THEN
      SUBGOAL_THEN `word_sub (word(16 * n)) (word(32 * (k + 1))):int32 =
                    word(16 * n - 32 * (k + 1))`
       SUBST1_TAC THENL
       [REWRITE_TAC[WORD_SUB] THEN
        SUBGOAL_THEN `32 * (k + 1) <= 16 * n` (fun th -> REWRITE_TAC[th]) THEN
        ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `MIN (2 * k + 2) (n - 1) < n` ASSUME_TAC THENL
       [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `aarch32_nowrap (word_add inp (word(16 * MIN (2 * k + 2) (n - 1))):int32) 16`
      ASSUME_TAC THENL
       [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * n` THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ABBREV_TAC `a2 = word_add inp (word(16 * MIN (2 * k + 2) (n - 1))):int32` THEN
      MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
       [`q0:int128`,`read Q0`; `q1:int128`,`read Q1`; `q2:int128`,`read Q2`;
        `q5:int128`,`read Q5`; `q10:int128`,`read Q10`] THEN
      ENSURES_INIT_TAC "s0" THEN
      GHASHV8_BLOCK_TAC `MIN (2 * k + 2) (n - 1)` (ASM_REWRITE_TAC[ADD_CLAUSES]) THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (1--2) THEN
      MP_TAC(SPEC `16 * n - 32 * (k + 1)` GHASHV8_SUBS_FLAGS) THEN
      ANTS_TAC THENL
       [GHASHV8_ARITH_TAC; DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
      GHASHV8_SPLIT_TAC `32 <= 16 * n - 32 * (k + 1)` THEN
      GHASHV8_SPLIT_TAC `16 * n - 32 * (k + 1) = 32` THEN
      GHASHV8_DECIDE_FLAGS_TAC `s2:aarch32state` THEN GHASHV8_SEG1_TAC;

      (* From pc + 0xa4: the reduction, and the next pair's loads. *)
      REWRITE_TAC[GHASHV8_ACC_STEP2; GHASH_POLYVAL_ACC_2] THEN ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `acc = ghash_polyval_acc ht (word_bytereverse x)
                         (list_of_seq (\j. word_bytereverse (EL j blocks)) (2 * k))` THEN
      ABBREV_TAC `b0 = word_bytereverse (EL (2 * k) blocks:int128)` THEN
      ABBREV_TAC `b1 = word_bytereverse (EL (2 * k + 1) blocks:int128)` THEN
      ABBREV_TAC `acc' = polyval_reduce_prop3
                    (word_xor (word_pmul (word_xor (acc:int128) b0) (h2:int128):256 word)
                              (word_pmul (b1:int128) (ht:int128)))` THEN
      ABBREV_TAC `pl1 = word_pmul (word_subword (word_xor acc b0:int128) (0,64):int64)
                                  (word_subword (h2:int128) (0,64):int64):int128` THEN
      ABBREV_TAC `pl2 = word_pmul (word_subword (b1:int128) (0,64):int64)
                                  (word_subword (ht:int128) (0,64):int64):int128` THEN
      ABBREV_TAC `ph1 = word_pmul (word_subword (word_xor acc b0:int128) (64,64):int64)
                                  (word_subword (h2:int128) (64,64):int64):int128` THEN
      ABBREV_TAC `ph2 = word_pmul (word_subword (b1:int128) (64,64):int64)
                                  (word_subword (ht:int128) (64,64):int64):int128` THEN
      ABBREV_TAC `pm1 = word_pmul (word_xor (word_subword (word_xor acc b0:int128) (0,64))
                                            (word_subword (word_xor acc b0) (64,64)):int64)
                                  (word_xor (word_subword (h2:int128) (0,64))
                                            (word_subword h2 (64,64)):int64):int128` THEN
      ABBREV_TAC `pm2 = word_pmul (word_xor (word_subword (b1:int128) (0,64))
                                            (word_subword b1 (64,64)):int64)
                                  (word_xor (word_subword (ht:int128) (0,64))
                                            (word_subword ht (64,64)):int64):int128` THEN
      SUBGOAL_THEN `MIN (2 * k + 3) (n - 1) < n` ASSUME_TAC THENL
       [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `aarch32_nowrap (word_add inp (word(16 * MIN (2 * k + 3) (n - 1))):int32) 16`
      ASSUME_TAC THENL
       [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * n` THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ABBREV_TAC `a3 = word_add inp (word(16 * MIN (2 * k + 3) (n - 1))):int32` THEN
      MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
       [`q3:int128`,`read Q3`; `q4:int128`,`read Q4`; `q6:int128`,`read Q6`;
        `q7:int128`,`read Q7`; `q9:int128`,`read Q9`; `q10:int128`,`read Q10`] THEN
      ENSURES_INIT_TAC "s0" THEN
      GHASHV8_BLOCK_TAC `MIN (2 * k + 3) (n - 1)` (ASM_REWRITE_TAC[ADD_CLAUSES]) THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (1--4) THEN
      REPLACE_READ_TAC `R2` `word_add inp (word(16 * MIN (2 * k + 4) (n - 1))):int32`
       (EXPAND_TAC "a3" THEN MATCH_MP_TAC GHASHV8_ADDR THEN GHASHV8_ARITH_TAC) THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [5] THEN
      REPLACE_READ_TAC `Q8`
       `byteswap128 (word_bytereverse (EL (MIN (2 * k + 2) (n - 1)) blocks:int128))`
       GHASHV8_REV64_TAC THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (6--8) THEN
      REPLACE_READ_TAC `Q9`
       `byteswap128 (word_bytereverse (EL (MIN (2 * k + 3) (n - 1)) blocks:int128))`
       GHASHV8_REV64_TAC THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (9--12) THEN
      REPLACE_READ_TAC `Q7`
       `word_bytereverse (EL (MIN (2 * k + 3) (n - 1)) blocks:int128)`
       GHASHV8_VEXT_TAC THEN
      REPLACE_READ_TAC `Q3`
       `word_bytereverse (EL (MIN (2 * k + 2) (n - 1)) blocks:int128)`
       GHASHV8_VEXT_TAC THEN
      ABBREV_TAC `b2 = word_bytereverse (EL (MIN (2 * k + 2) (n - 1)) blocks:int128)` THEN
      ABBREV_TAC `b3 = word_bytereverse (EL (MIN (2 * k + 3) (n - 1)) blocks:int128)` THEN
      ABBREV_READ_TAC `Q2` "e2" THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (13--14) THEN
      REPLACE_READ_TAC `Q4`
       `word_pmul (word_subword (b3:int128) (0,64):int64)
                  (word_subword (ht:int128) (0,64):int64):int128`
       (MATCH_ACCEPT_TAC WORD_PMUL_SYM) THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (15--17) THEN
      ABBREV_READ_TAC `Q10` "e10" THEN ABBREV_READ_TAC `Q0` "e0" THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (18--19) THEN
      REPLACE_READ_TAC `Q9` `word_join (karatsuba_mid b3) (karatsuba_mid b3):int128`
       (REWRITE_TAC[byteswap128; karatsuba_mid] THEN BITBLAST_TAC) THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (20--21) THEN
      REPLACE_READ_TAC `Q6`
       `word_pmul (word_subword (b3:int128) (64,64):int64)
                  (word_subword (ht:int128) (64,64):int64):int128`
       (MATCH_ACCEPT_TAC WORD_PMUL_SYM) THEN
      SUBGOAL_THEN `word_xor e0 (word_xor e2 e10) = acc':int128` ASSUME_TAC THENL
       [EXPAND_ABBREVS_TAC ["e0"; "e2"; "e10"] THEN
        REWRITE_TAC[CONV_RULE(TOP_DEPTH_CONV let_CONV) GHASHV8_REDUCE] THEN
        EXPAND_ABBREVS_TAC ["acc'"] THEN AP_TERM_TAC THEN
        REWRITE_TAC[CONV_RULE(TOP_DEPTH_CONV let_CONV) (SPEC_ALL PMUL_KARATSUBA)] THEN
        ASM_REWRITE_TAC[] THEN BITBLAST_TAC; ALL_TAC] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> if concl th = `word_xor e0 (word_xor e2 e10) = acc':int128`
                            then REWRITE_TAC[GSYM th] else NO_TAC) THEN
      BITBLAST_TAC];

    (* Back to the head while pairs remain. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    UNDISCH_TAC `read CF (s0:aarch32state) <=> i < K` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (* Out after K pairs: with n even, the fold's three parts summed and
       stored, else the odd block's multiply first. *)
    REWRITE_TAC[LT_REFL] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THENL
     [SUBGOAL_THEN `MIN (2 * K) (2 * K - 1) = 2 * K - 1 /\
                    MIN (2 * K + 1) (2 * K - 1) = 2 * K - 1`
       (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[MIN] THEN ARITH_TAC; ALL_TAC] THEN
      ABBREV_TAC `a = ghash_polyval_acc ht (word_bytereverse x)
                        (list_of_seq (\j. word_bytereverse (EL j blocks)) (2 * K))` THEN
      MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
       [`q0:int128`,`read Q0`; `q2:int128`,`read Q2`; `q10:int128`,`read Q10`] THEN
      ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (1--4) THEN
      SUBGOAL_THEN `word_add (word_sub (word (16 * 2 * K)) (word (32 * (K + 1))))
                             (word 32):int32 = word 0`
       (fun th -> FIRST_X_ASSUM(MP_TAC o check (fun t -> is_iff (concl t) &&
                    lhand(concl t) = `read ZF s4`)) THEN
                  REWRITE_TAC[th; VAL_WORD_0] THEN DISCH_TAC) THENL
       [REWRITE_TAC[WORD_ADD; WORD_MUL] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [5] THEN
      REPLACE_READ_TAC `Q0` `a:int128` (ASM_REWRITE_TAC[]) THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (6--9) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
      ASM_REWRITE_TAC[AARCH32_JOIN_HALVES; WORD_SUBWORD_JOIN_SWAP] THEN
      CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
      REWRITE_TAC[REV64_BYTEREVERSE];

      REWRITE_TAC[ADD_SUB; MIN; LE_REFL; GHASHV8_ACC_STEP1] THEN BETA_TAC THEN
      ABBREV_TAC `a = ghash_polyval_acc ht (word_bytereverse x)
                        (list_of_seq (\j. word_bytereverse (EL j blocks)) (2 * K))` THEN
      ABBREV_TAC `b = word_bytereverse (EL (2 * K) blocks:int128)` THEN
      MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
       [`q0:int128`,`read Q0`; `q2:int128`,`read Q2`; `q10:int128`,`read Q10`] THEN
      ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC (1--4) THEN
      SUBGOAL_THEN `word_add (word_sub (word (16 * (2 * K + 1))) (word (32 * (K + 1))))
                             (word 32):int32 = word 16`
       (fun th -> FIRST_X_ASSUM(MP_TAC o check (fun t -> is_iff (concl t) &&
                    lhand(concl t) = `read ZF s4`)) THEN
                  REWRITE_TAC[th; VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
                  DISCH_TAC) THENL
       [REWRITE_TAC[WORD_ADD; WORD_MUL] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [5] THEN
      REPLACE_READ_TAC `Q0` `a:int128` (ASM_REWRITE_TAC[]) THEN
      REPLACE_READ_TAC `Q3` `b:int128` GHASHV8_VEXT_TAC THEN
      AARCH32_STEPS_TAC GCM_GHASH_V8_EXEC [6] THEN
      GHASHV8_TAIL_TAC 7]]);;

(* From entry to return, through the VPUSH of D8-D15 into the 64 bytes
   below SP and the VPOP. *)
let GCM_GHASH_V8_SUBROUTINE_CORRECT = prove
 (`!xi htable inp n x h blocks pc stackpointer returnaddress.
     0 < n /\ 16 * n < 2 EXP 32 /\ LENGTH blocks = n /\
     aarch32_nowrap xi 16 /\ aarch32_nowrap htable 48 /\
     aarch32_nowrap inp (16 * n) /\
     nonoverlapping (word pc,0x170) (xi,16) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     aarch32_nowrap (word_sub stackpointer (word 64)) 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,0x170; xi,16; htable,48; inp,16 * n]
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) gcm_ghash_v8_mc /\
               read PC s = word pc /\
               read SP s = stackpointer /\
               read LR s = returnaddress /\
               C_ARGUMENTS [xi; htable; inp; word(16 * n)] s /\
               read (memory :> bytes128 xi) s = x /\
               read (memory :> bytes128 htable) s =
               byteswap128 (h_power (ghash_twist h) 0) /\
               read (memory :> bytes128 (word_add htable (word 16))) s =
               word_join (karatsuba_mid (h_power (ghash_twist h) 1))
                         (karatsuba_mid (h_power (ghash_twist h) 0)) /\
               read (memory :> bytes128 (word_add htable (word 32))) s =
               byteswap128 (h_power (ghash_twist h) 1) /\
               (!i. i < n
                    ==> read (memory :> bytes128 (word_add inp (word(16 * i)))) s =
                        EL i blocks))
          (\s. read PC s = returnaddress /\
               read (memory :> bytes128 xi) s =
               word_bytereverse
                (nist_ghash h (word_bytereverse x) (MAP word_bytereverse blocks)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes128 xi] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64)])`,
  REWRITE_TAC[fst GCM_GHASH_V8_EXEC] THEN
  AARCH32_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(1,2) ~qreglist:`[Q4; Q5; Q6; Q7]`
    GCM_GHASH_V8_EXEC (REWRITE_RULE[fst GCM_GHASH_V8_EXEC] GCM_GHASH_V8_CORRECT)
    `[]:((aarch32state,int32)component)list` 64);;

(* ------------------------------------------------------------------------- *)
(* The trace.                                                                *)
(* ------------------------------------------------------------------------- *)

(* Pair k's events, the newest first: the BHS, which loops while pairs
   remain, after the loads of blocks 2k + 3 and 2k + 2, each clamped to the
   last block. *)
let ghashv8_pair_events = new_definition
 `ghashv8_pair_events n K (inp:int32) pc k =
    [EventJump (word (pc + 0xf8):int32, word (pc + if k + 1 < K then 0x70 else 0xfc));
     EventLoad (word_add inp (word(16 * MIN (2 * k + 3) (n - 1))),16);
     EventLoad (word_add inp (word(16 * MIN (2 * k + 2) (n - 1))),16)]`;;

let GHASHV8_TRACE_STEPS_TAC = AARCH32_TRACE_STEPS_TAC GCM_GHASH_V8_EXEC;;

(* The K pairs of the loop from its head, past the BHS: the trace is a
   function of the block count, the input's address, and pc, and each
   load lands inside the input. *)
let GHASHV8_LOOP_SAFE = prove
 (`!n K inp pc.
     2 <= n /\ (n = 2 * K \/ n = 2 * K + 1) /\ 16 * n < 2 EXP 32 /\
     aarch32_nowrap inp (16 * n)
     ==> !e. ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) gcm_ghash_v8_mc /\
               read PC s = word (pc + 0x70) /\
               read R2 s = word_add inp (word(16 * MIN 2 (n - 1))) /\
               read R12 s = (if 2 < n then word 16 else word 0) /\
               read R3 s = word_sub (word(16 * n)) (word 32) /\
               read events s = e)
          (\s. read PC s = word (pc + 0xfc) /\
               read R3 s = word_sub (word(16 * n)) (word(32 * (K + 1))) /\
               read events s = APPEND (ENUMERATEL K (ghashv8_pair_events n K inp pc)) e /\
               memaccess_inbounds (ENUMERATEL K (ghashv8_pair_events n K inp pc))
                 [inp,16 * n] [])
          (MAYCHANGE [PC; R2; R3; R12] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN GEN_TAC THEN
  SUBGOAL_THEN `0 < K` ASSUME_TAC THENL [GHASHV8_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS; fst GCM_GHASH_V8_EXEC] THEN
  ENSURES_WHILE_UP2_TAC `K:num` `pc + 0x70` `pc + 0xfc`
   `\k s. read R2 s = word_add inp (word(16 * MIN (2 * k + 2) (n - 1))) /\
          read R12 s = (if 2 * k + 2 < n then word 16 else word 0) /\
          read R3 s = word_sub (word(16 * n)) (word(32 * (k + 1))) /\
          read events s = APPEND (ENUMERATEL k (ghashv8_pair_events n K inp pc)) e /\
          memaccess_inbounds (ENUMERATEL k (ghashv8_pair_events n K inp pc))
            [inp,16 * n] []` THEN
  REPEAT CONJ_TAC THENL
   [GHASHV8_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; ENUMERATEL; APPEND] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;

    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `word_sub (word(16 * n)) (word(32 * (k + 1))):int32 =
                  word(16 * n - 32 * (k + 1))` SUBST1_TAC THENL
     [REWRITE_TAC[WORD_SUB] THEN
      SUBGOAL_THEN `32 * (k + 1) <= 16 * n` (fun th -> REWRITE_TAC[th]) THEN
      GHASHV8_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `MIN (2 * k + 2) (n - 1) < n /\ MIN (2 * k + 3) (n - 1) < n`
      STRIP_ASSUME_TAC THENL [REWRITE_TAC[MIN] THEN GHASHV8_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
     [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * n` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC])
     [`aarch32_nowrap (word_add inp (word(16 * MIN (2 * k + 2) (n - 1))):int32) 16`;
      `aarch32_nowrap (word_add inp (word(16 * MIN (2 * k + 3) (n - 1))):int32) 16`] THEN
    ENSURES_INIT_TAC "s0" THEN
    GHASHV8_TRACE_STEPS_TAC (1--2) THEN
    MP_TAC(SPEC `16 * n - 32 * (k + 1)` GHASHV8_SUBS_FLAGS) THEN
    ANTS_TAC THENL
     [GHASHV8_ARITH_TAC; DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
    GHASHV8_SPLIT_TAC `32 <= 16 * n - 32 * (k + 1)` THEN
    GHASHV8_SPLIT_TAC `16 * n - 32 * (k + 1) = 32` THEN
    GHASHV8_DECIDE_FLAGS_TAC `s2:aarch32state` THEN
    REPLACE_READ_TAC `R3` `word_sub (word(16 * n)) (word(32 * (k + 2))):int32`
     (MATCH_MP_TAC GHASHV8_R3 THEN GHASHV8_ARITH_TAC) THEN
    GHASHV8_TRACE_STEPS_TAC (3--4) THEN
    REPLACE_READ_TAC `R12` `if 2 * k + 3 < n then word 16 else word 0:int32`
     GHASHV8_FIX_TAC THEN
    GHASHV8_TRACE_STEPS_TAC (5--10) THEN
    REPLACE_READ_TAC `R2` `word_add inp (word(16 * MIN (2 * k + 3) (n - 1))):int32`
     (MATCH_MP_TAC GHASHV8_ADDR THEN GHASHV8_ARITH_TAC) THEN
    GHASHV8_TRACE_STEPS_TAC (11--12) THEN
    REPLACE_READ_TAC `R12` `if 2 * k + 4 < n then word 16 else word 0:int32`
     GHASHV8_FIX_TAC THEN
    GHASHV8_TRACE_STEPS_TAC (13--17) THEN
    REPLACE_READ_TAC `R2` `word_add inp (word(16 * MIN (2 * k + 4) (n - 1))):int32`
     (MATCH_MP_TAC GHASHV8_ADDR THEN GHASHV8_ARITH_TAC) THEN
    GHASHV8_TRACE_STEPS_TAC (18--35) THEN
    ENSURES_FINAL_STATE_TAC THEN
    GHASHV8_SPLIT_TAC `k + 1 < K` THEN
    ASM_REWRITE_TAC[ENUMERATEL_ADD1; ghashv8_pair_events; APPEND; GSYM APPEND_ASSOC;
                    ARITH_RULE `2 * (k + 1) + 2 = 2 * k + 4 /\ (k + 1) + 1 = k + 2`] THEN
    AARCH32_LOOP_MEMACCESS_TAC;

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* After K pairs of n = 2K or 2K + 1 blocks, the ADDS of 32 to R3 leaves
   zero exactly when n is even. *)
let GHASHV8_TAIL_ZF = prove
 (`!n K. (n = 2 * K \/ n = 2 * K + 1) /\ 16 * n < 2 EXP 32
         ==> (val(word_add (word_sub (word(16 * n)) (word(32 * (K + 1))))
                           (word 32):int32) = 0 <=>
              n = 2 * K)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_add (word_sub (word(16 * n)) (word(32 * (K + 1)))) (word 32):int32 =
                word(16 * n - 32 * K)` SUBST1_TAC THENL
   [SUBGOAL_THEN `word(16 * n):int32 = word_add (word(16 * n - 32 * K)) (word(32 * K))`
     SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `32 * (K + 1) = 32 * K + 32`; WORD_ADD] THEN
    CONV_TAC WORD_RULE;
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `(16 * n - 32 * K) MOD 2 EXP 32 = 16 * n - 32 * K` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

(* An odd count is not 2, which ARITH_RULE cannot see. *)
let GHASHV8_ODD_NE2 = prove
 (`!n k. n = 2 * k + 1 ==> ~(16 * n = 32)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THEN ARITH_TAC);;

(* From entry to return, through the VPUSH of D8-D15 into the 64 bytes
   below SP and the VPOP: the trace is a function of the addresses, the
   block count, SP, pc, and the return address, and every access lands
   inside Xi, the table, the input, or the frame. *)
let GCM_GHASH_V8_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n xi htable inp pc stackpointer returnaddress.
     0 < n /\ 16 * n < 2 EXP 32 /\
     aarch32_nowrap xi 16 /\ aarch32_nowrap htable 48 /\
     aarch32_nowrap inp (16 * n) /\
     nonoverlapping (word pc,0x170) (xi,16) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     aarch32_nowrap (word_sub stackpointer (word 64)) 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,0x170; xi,16; htable,48; inp,16 * n]
     ==> ?delta. !e. ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) gcm_ghash_v8_mc /\
               read PC s = word pc /\
               read SP s = stackpointer /\
               read LR s = returnaddress /\
               C_ARGUMENTS [xi; htable; inp; word(16 * n)] s /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               read events s = APPEND delta e /\
               memaccess_inbounds delta
                 [xi,16; htable,48; inp,16 * n; word_sub stackpointer (word 64),64]
                 [xi,16; word_sub stackpointer (word 64),64])
          (\s s'. T)`,
  let finish =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  REWRITE_TAC[C_ARGUMENTS; ALL; NONOVERLAPPING_CLAUSES; fst GCM_GHASH_V8_EXEC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `xi:int32`; `htable:int32`; `inp:int32`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN X_GEN_TAC `stk:int32` THEN
  X_GEN_TAC `ret:int32` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `n = 1` THENL
   [(* One block: past the loop to the odd block's multiply. *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN GHASHV8_TRACE_STEPS_TAC (1--41) THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= n` ASSUME_TAC THENL [GHASHV8_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add inp (word 16):int32) 16` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * n` THEN
    ASM_REWRITE_TAC[] THEN GHASHV8_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n = 2 * n DIV 2 \/ n = 2 * n DIV 2 + 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `2`] DIVISION) THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `n DIV 2`; `inp:int32`; `pc:num`] GHASHV8_LOOP_SAFE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "loop") THEN
  MP_TAC(SPECL [`n:num`; `n DIV 2`] GHASHV8_TAIL_ZF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* Each case's trace is its own, so the splits on n come before the
     witness; the case's equation for n is consumed, as a rewrite it loops. *)
  let zf = `val(word_add (word_sub (word(16 * n)) (word(32 * (n DIV 2 + 1))))
                         (word 32):int32) = 0` in
  let body z last =
    SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    GHASHV8_TRACE_STEPS_TAC (1--3) THEN
    MP_TAC(SPEC `16 * n` GHASHV8_SUBS_FLAGS) THEN
    ANTS_TAC THENL
     [GHASHV8_ARITH_TAC; DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
    GHASHV8_SPLIT_TAC `32 <= 16 * n` THEN
    GHASHV8_DECIDE_FLAGS_TAC `s3:aarch32state` THEN
    GHASHV8_TRACE_STEPS_TAC (4--10) THEN
    REPLACE_READ_TAC `R12` `if 2 < n then word 16 else word 0:int32` GHASHV8_FIX_TAC THEN
    GHASHV8_TRACE_STEPS_TAC (11--18) THEN
    REPLACE_READ_TAC `R2` `word_add inp (word(16 * MIN 2 (n - 1))):int32`
     (MP_TAC(SPECL [`inp:int32`; `n:num`; `1`; `2`] GHASHV8_ADDR) THEN
      ANTS_TAC THENL [GHASHV8_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `MIN 1 (n - 1) = 1` SUBST1_TAC THENL
       [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN GHASHV8_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
    GHASHV8_TRACE_STEPS_TAC (19--25) THEN
    REMOVE_THEN "loop" (MP_TAC o SPEC `read events s25`) THEN
    ASM_REWRITE_TAC[SOME_FLAGS; fst GCM_GHASH_V8_EXEC] THEN
    AARCH32_BIGSTEP_TAC GCM_GHASH_V8_EXEC "s26" THEN
    GHASHV8_TRACE_STEPS_TAC (27--29) THEN
    (* ZF from z, or, with 16 * n = 32, which rewrote the loop's R3, from z
       with 32 for 16 * n. *)
    FIRST_ASSUM(fun th -> if concl th <> z then NO_TAC else
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
      TRY(FIRST_ASSUM(fun eq -> if concl eq <> `16 * n = 32` then NO_TAC else
            RULE_ASSUM_TAC(REWRITE_RULE[REWRITE_RULE[eq] th])))) THEN
    GHASHV8_TRACE_STEPS_TAC (30--last) THEN finish in
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th <> `n = 2 * n DIV 2` then NO_TAC else
      RULE_ASSUM_TAC(REWRITE_RULE[EQT_INTRO th])) THEN
    (* As (16 * n = 32) <=> T, so the SUBS's step leaves R3 as the loop
       expects it rather than rewriting 16 * n. *)
    ASM_CASES_TAC `16 * n = 32` THEN
    RULE_ASSUM_TAC(fun th -> if concl th = `16 * n = 32` then EQT_INTRO th else th) THEN
    body zf 36;
    FIRST_X_ASSUM(fun th ->
      if concl th <> `n = 2 * n DIV 2 + 1` then NO_TAC else
      ASSUME_TAC(MATCH_MP GHASHV8_ODD_NE2 th) THEN
      RULE_ASSUM_TAC(REWRITE_RULE
        [MATCH_MP (ARITH_RULE `n = 2 * k + 1 ==> ~(n = 2 * k)`) th])) THEN
    body (mk_neg zf) 55]));;
