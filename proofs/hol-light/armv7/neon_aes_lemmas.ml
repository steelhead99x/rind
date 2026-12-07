(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* Byte-lane and contiguous-block lemmas for the ARMv7 NEON AES proofs. *)
needs "armv7/lib.ml";;
needs "armv7/aes_cipher_spec.ml";;

(* Two 128-bit words are equal when their 16 bytes are. *)
let NEON_AES_WORD_EQ_BYTES = prove
 (`!x y:int128.
     x = y <=> !i. i < 16 ==> word_subword x (8 * i,8):byte = word_subword y (8 * i,8)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  BITBLAST_TAC);;

(* NEON_AES_LANE_RULES tm: tm, an equation with `p` free for a lane, proven by conv
   at each of the 16 lanes. *)
let NEON_AES_LANE_RULES conv tm =
  map (fun p ->
         let t = vsubst [mk_small_numeral (8 * p), `p:num`] tm in
         prove(t, REPEAT GEN_TAC THEN CONV_TAC conv))
      (0--15);;

let USIMD16_LANES = NEON_AES_LANE_RULES
  (LAND_CONV (LAND_CONV AARCH32_SIMD_EXPAND_CONV THENC
              TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THENC
   REWRITE_CONV[])
  `!(f:byte->byte) (x:int128). word_subword (usimd16 f x) (p,8) = f (word_subword x (p,8))`;;

let BYTEREVERSE_LANES =
  map (fun p ->
         let t = vsubst [mk_small_numeral (8 * p), `p:num`;
                         mk_small_numeral (8 * (15 - p)), `q:num`]
                  `!x:int128. word_subword (word_bytereverse x) (p,8):byte = word_subword x (q,8)` in
         prove(t, GEN_TAC THEN REWRITE_TAC[WORD_BYTEREVERSE_REVERSEFIELDS] THEN
                  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD_REVERSEFIELDS;
                              DIMINDEX_8; DIMINDEX_128] THEN
                  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV))
      (0--15);;

(* NEON_AES_LANE_EQS conv tm: tm, a term with `x` and `p` free, with p each lane's
   offset, equated with what conv takes it to, generalized over x. *)
let NEON_AES_LANE_EQS conv tm =
  map (fun p -> GEN_ALL (conv (vsubst [mk_small_numeral (8 * p), `p:num`] tm))) (0--15);;

let FIPS_LANE_SIMP_CONV =
  TOP_DEPTH_CONV (WORD_SIMPLE_SUBWORD_CONV ORELSEC EL_CONV ORELSEC let_CONV ORELSEC
                  NUM_RED_CONV ORELSEC BETA_CONV);;

let FIPS_SHIFT_ROWS_LANES = NEON_AES_LANE_EQS
  (LAND_CONV (REWRITE_CONV[fips197_shift_rows; word_join_list_16_8]) THENC FIPS_LANE_SIMP_CONV)
  `word_subword (fips197_shift_rows (x:int128)) (p,8):byte`;;

let FIPS_SUB_BYTES_LANES = NEON_AES_LANE_EQS
  (LAND_CONV (REWRITE_CONV[fips197_sub_bytes; aes_sub_bytes; aes_sub_bytes_select;
                           word_join_list_16_8]) THENC FIPS_LANE_SIMP_CONV)
  `word_subword (fips197_sub_bytes (x:int128)) (p,8):byte`;;

let FIPS_MIX_COLUMNS_LANES = NEON_AES_LANE_EQS
  (LAND_CONV (REWRITE_CONV[fips197_mix_columns; word_join_list_16_8]) THENC
   FIPS_LANE_SIMP_CONV THENC REWRITE_CONV[aes_mix_word] THENC FIPS_LANE_SIMP_CONV)
  `word_subword (fips197_mix_columns (x:int128)) (p,8):byte`;;

let NEON_AES_FIPS_LANES = FIPS_SHIFT_ROWS_LANES @ FIPS_SUB_BYTES_LANES @ FIPS_MIX_COLUMNS_LANES;;

(* A run of blocks encoded as one little-endian memory read. *)
let vpaes_blocks_num = define
 `(!f j. vpaes_blocks_num (f:num->int128) j 0 = 0) /\
  (!f j m. vpaes_blocks_num f j (SUC m) =
           val(f j) + 2 EXP 128 * vpaes_blocks_num f (j + 1) m)`;;

(* Relate the vpaes statements to the shared representation. *)
let VPAES_BLOCKS_NUM = prove
 (`!m f j. vpaes_blocks_num f j m = blocks_num f j m`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[vpaes_blocks_num; blocks_num]);;

let VPAES_FORALL_LT_SUC = FORALL_LT_SUC_SPLIT;;
let VPAES_READ_BYTES128_VAL = READ_BYTES128_VAL;;
let VPAES_READ_BLOCKS = REWRITE_RULE[GSYM VPAES_BLOCKS_NUM] READ_BLOCKS;;

(* A run of i blocks and the block after it. *)
let VPAES_BLOCKS_SNOC = prove
 (`!(a:int32) i (f:num->int128) s.
     read (memory :> bytes(a,16 * i)) s = vpaes_blocks_num f 0 i /\
     read (memory :> bytes128 (word_add a (word(16 * i)))) s = f i
     ==> read (memory :> bytes(a,16 * (i + 1))) s = vpaes_blocks_num f 0 (i + 1)`,
  REWRITE_TAC[VPAES_READ_BLOCKS; ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `i' = i:num` THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;
