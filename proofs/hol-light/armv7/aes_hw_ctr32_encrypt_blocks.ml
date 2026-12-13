(*
 * Copyright 2014-2016 The OpenSSL Project Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *)

(* ========================================================================= *)
(* aws-lc's aes_hw_ctr32_encrypt_blocks, as rind's build emits it.           *)
(* ========================================================================= *)

(* The A32 routine `aes_hw_ctr32_encrypt_blocks` in rind's
   low::arm::aesv8_armx, which armv7 runs for AES-CTR on the crypto
   extension: three counter blocks at a time, then one or two, each
   encrypted and xored into a block in place. Its theorems hold for a caller
   in A32 or T32, so they cover every armv7 target. *)

needs "armv7/aesv8_spec.ml";;
needs "armv7/aes_ctr32_spec.ml";;

(* admin/prove writes the routine's bytes, as rind's release build for
   armv7-unknown-linux-gnueabihf emits them, to
   armv7/aes_hw_ctr32_encrypt_blocks.bin, and the definition fails unless
   they are these. The source spells the crypto extension's instructions as
   .byte, which this names as it disassembles. *)
let aes_hw_ctr32_encrypt_blocks_mc =
  define_assert_word_list "aes_hw_ctr32_encrypt_blocks_mc"
  (term_of_bytes (load_file "armv7/aes_hw_ctr32_encrypt_blocks.bin"))
[
  0xe1a0c00d; (* mov r12, sp *)
  0xe92d47f0; (* push {r4, r5, r6, r7, r8, r9, r10, lr} *)
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe59c4000; (* ldr r4, [r12] *)
  0xe59350f0; (* ldr r5, [r3, #0xf0] *)
  0xe594800c; (* ldr r8, [r4, #0xc] *)
  0xf4240a8f; (* vld1.32 {d0, d1}, [r4] *)
  0xf463028f; (* vld1.32 {d16, d17, d18, d19}, [r3] *)
  0xe2455004; (* sub r5, r5, #4 *)
  0xe3a0c010; (* mov r12, #16 *)
  0xe3520002; (* cmp r2, #2 *)
  0xe0837205; (* add r7, r3, r5, lsl #4 *)
  0xe2455002; (* sub r5, r5, #2 *)
  0xf467828d; (* vld1.32 {d24, d25, d26, d27}, [r7]! *)
  0xf467c28d; (* vld1.32 {d28, d29, d30, d31}, [r7]! *)
  0xf427ea8f; (* vld1.32 {d14, d15}, [r7] *)
  0xe2837020; (* add r7, r3, #32 *)
  0xe1a06005; (* mov r6, r5 *)
  0xe6bf8f38; (* rev r8, r8 *)
  0xe288a001; (* add r10, r8, #1 *)
  0xf220c150; (* vorr q6, q0, q0 *)
  0xe6bfaf3a; (* rev r10, r10 *)
  0xee2dab10; (* vmov.32 d13[1], r10 *)
  0xe2888002; (* add r8, r8, #2 *)
  0xf22c215c; (* vorr q1, q6, q6 *)
  0x9a000056; (* bls 0x1c4 *)
  0xe6bfcf38; (* rev r12, r8 *)
  0xee2dcb10; (* vmov.32 d13[1], r12 *)
  0xe2422003; (* sub r2, r2, #3 *)
  0xf26c415c; (* vorr q10, q6, q6 *)
  0xea000000; (* b 0x80 *)
  0xe320f000; (* nop *)
  0xf3b00320; (* aese q0, q8 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b02320; (* aese q1, q8 *)
  0xf3b02382; (* aesmc q1, q1 *)
  0xf3f04320; (* aese q10, q8 *)
  0xf3f043a4; (* aesmc q10, q10 *)
  0xf4670a8d; (* vld1.32 {d16, d17}, [r7]! *)
  0xe2566002; (* subs r6, r6, #2 *)
  0xf3b00322; (* aese q0, q9 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b02322; (* aese q1, q9 *)
  0xf3b02382; (* aesmc q1, q1 *)
  0xf3f04322; (* aese q10, q9 *)
  0xf3f043a4; (* aesmc q10, q10 *)
  0xf4672a8d; (* vld1.32 {d18, d19}, [r7]! *)
  0xcaffffef; (* bgt 0x80 *)
  0xf3b00320; (* aese q0, q8 *)
  0xf3b08380; (* aesmc q4, q0 *)
  0xf3b02320; (* aese q1, q8 *)
  0xf3b0a382; (* aesmc q5, q1 *)
  0xf4204a0d; (* vld1.8 {d4, d5}, [r0]! *)
  0xe2889001; (* add r9, r8, #1 *)
  0xf3f04320; (* aese q10, q8 *)
  0xf3f043a4; (* aesmc q10, q10 *)
  0xf4206a0d; (* vld1.8 {d6, d7}, [r0]! *)
  0xe6bf9f39; (* rev r9, r9 *)
  0xf3b08322; (* aese q4, q9 *)
  0xf3b08388; (* aesmc q4, q4 *)
  0xf3b0a322; (* aese q5, q9 *)
  0xf3b0a38a; (* aesmc q5, q5 *)
  0xf4606a0d; (* vld1.8 {d22, d23}, [r0]! *)
  0xe1a07003; (* mov r7, r3 *)
  0xf3f04322; (* aese q10, q9 *)
  0xf3f023a4; (* aesmc q9, q10 *)
  0xf3b08328; (* aese q4, q12 *)
  0xf3b08388; (* aesmc q4, q4 *)
  0xf3b0a328; (* aese q5, q12 *)
  0xf3b0a38a; (* aesmc q5, q5 *)
  0xf304415e; (* veor q2, q2, q7 *)
  0xe288a002; (* add r10, r8, #2 *)
  0xf3f02328; (* aese q9, q12 *)
  0xf3f023a2; (* aesmc q9, q9 *)
  0xf306615e; (* veor q3, q3, q7 *)
  0xe2888003; (* add r8, r8, #3 *)
  0xf3b0832a; (* aese q4, q13 *)
  0xf3b08388; (* aesmc q4, q4 *)
  0xf3b0a32a; (* aese q5, q13 *)
  0xf3b0a38a; (* aesmc q5, q5 *)
  0xf34661de; (* veor q11, q11, q7 *)
  0xee2d9b10; (* vmov.32 d13[1], r9 *)
  0xf3f0232a; (* aese q9, q13 *)
  0xf3f023a2; (* aesmc q9, q9 *)
  0xf22c015c; (* vorr q0, q6, q6 *)
  0xe6bfaf3a; (* rev r10, r10 *)
  0xf3b0832c; (* aese q4, q14 *)
  0xf3b08388; (* aesmc q4, q4 *)
  0xee2dab10; (* vmov.32 d13[1], r10 *)
  0xe6bfcf38; (* rev r12, r8 *)
  0xf3b0a32c; (* aese q5, q14 *)
  0xf3b0a38a; (* aesmc q5, q5 *)
  0xf22c215c; (* vorr q1, q6, q6 *)
  0xee2dcb10; (* vmov.32 d13[1], r12 *)
  0xf3f0232c; (* aese q9, q14 *)
  0xf3f023a2; (* aesmc q9, q9 *)
  0xf26c415c; (* vorr q10, q6, q6 *)
  0xe2522003; (* subs r2, r2, #3 *)
  0xf3b0832e; (* aese q4, q15 *)
  0xf3b0a32e; (* aese q5, q15 *)
  0xf3f0232e; (* aese q9, q15 *)
  0xf3044158; (* veor q2, q2, q4 *)
  0xf4670a8d; (* vld1.32 {d16, d17}, [r7]! *)
  0xf4014a0d; (* vst1.8 {d4, d5}, [r1]! *)
  0xf306615a; (* veor q3, q3, q5 *)
  0xe1a06005; (* mov r6, r5 *)
  0xf4016a0d; (* vst1.8 {d6, d7}, [r1]! *)
  0xf34661f2; (* veor q11, q11, q9 *)
  0xf4672a8d; (* vld1.32 {d18, d19}, [r7]! *)
  0xf4416a0d; (* vst1.8 {d22, d23}, [r1]! *)
  0x2affffb0; (* bhs 0x80 *)
  0xe2922003; (* adds r2, r2, #3 *)
  0x0a00002f; (* beq 0x284 *)
  0xe3520001; (* cmp r2, #1 *)
  0xba00002d; (* blt 0x284 *)
  0xe3a0c010; (* mov r12, #16 *)
  0x03a0c000; (* moveq r12, #0 *)
  0xf3b00320; (* aese q0, q8 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b02320; (* aese q1, q8 *)
  0xf3b02382; (* aesmc q1, q1 *)
  0xf4670a8d; (* vld1.32 {d16, d17}, [r7]! *)
  0xe2566002; (* subs r6, r6, #2 *)
  0xf3b00322; (* aese q0, q9 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b02322; (* aese q1, q9 *)
  0xf3b02382; (* aesmc q1, q1 *)
  0xf4672a8d; (* vld1.32 {d18, d19}, [r7]! *)
  0xcaffffef; (* bgt 0x1c4 *)
  0xf3b00320; (* aese q0, q8 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b02320; (* aese q1, q8 *)
  0xf3b02382; (* aesmc q1, q1 *)
  0xf3b00322; (* aese q0, q9 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b02322; (* aese q1, q9 *)
  0xf3b02382; (* aesmc q1, q1 *)
  0xf4204a0c; (* vld1.8 {d4, d5}, [r0], r12 *)
  0xf3b00328; (* aese q0, q12 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b02328; (* aese q1, q12 *)
  0xf3b02382; (* aesmc q1, q1 *)
  0xf4206a0f; (* vld1.8 {d6, d7}, [r0] *)
  0xf3b0032a; (* aese q0, q13 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b0232a; (* aese q1, q13 *)
  0xf3b02382; (* aesmc q1, q1 *)
  0xf304415e; (* veor q2, q2, q7 *)
  0xf3b0032c; (* aese q0, q14 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b0232c; (* aese q1, q14 *)
  0xf3b02382; (* aesmc q1, q1 *)
  0xf306615e; (* veor q3, q3, q7 *)
  0xf3b0032e; (* aese q0, q15 *)
  0xf3b0232e; (* aese q1, q15 *)
  0xf3044150; (* veor q2, q2, q0 *)
  0xf3066152; (* veor q3, q3, q1 *)
  0xf4014a0d; (* vst1.8 {d4, d5}, [r1]! *)
  0xe35c0000; (* cmp r12, #0 *)
  0x0a000000; (* beq 0x284 *)
  0xf4016a0f; (* vst1.8 {d6, d7}, [r1] *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe8bd87f0; (* pop {r4, r5, r6, r7, r8, r9, r10, pc} *)
];;

let AES_HW_CTR32_EXEC = AARCH32_MK_EXEC_RULE aes_hw_ctr32_encrypt_blocks_mc;;

(* ------------------------------------------------------------------------- *)
(* Counter blocks.                                                           *)
(* ------------------------------------------------------------------------- *)

(* The counter word LDR reads from the IV block's last four bytes. *)
let AES_HW_CTR32_TOP32 = prove
 (`!(a:int32) s x. read (memory :> bytes128 a) s = x
     ==> read (memory :> bytes32 (word_add a (word 12))) s =
         word_subword x (96,32)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
    [el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
    [el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN CONV_TAC(ONCE_DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[]);;

(* VMOV's write of a word to lane 1 of D13, the top word of Q6. *)
let AES_HW_CTR32_VMOV = WORD_BLAST
 `!(q:int128) (x:int32).
    word_join (word_insert (word_subword q (64,64):int64) (32,32) x:int64)
              (word_subword q (0,64):int64):int128 =
    word_join x (word_subword q (0,96):96 word)`;;

let AES_HW_CTR32_LOW96 = CONJ
 (WORD_BLAST `!(x:int32) (y:96 word).
                word_subword (word_join x y:int128) (0,96):96 word = y`)
 (WORD_BLAST `!(v:int128).
                word_subword (word_join (word_subword v (64,64):int64)
                                        (word_subword v (0,64):int64):int128)
                             (0,96):96 word =
                word_subword v (0,96)`);;

(* So each VMOV of a counter word leaves a counter block, after the IV as
   loaded or after another counter block. *)
let AES_HW_CTR32_NEXT = prove
 (`(!iv j k.
     word_join
       (word_insert (word_subword (aes_ctr32_block iv j) (64,64):int64) (32,32)
          (word_bytereverse
             (word_add (word_bytereverse (word_subword iv (96,32):int32))
                       (word k)):int32):int64)
       (word_subword (aes_ctr32_block iv j) (0,64):int64) =
     aes_ctr32_block iv k) /\
   (!iv j a b.
     word_join
       (word_insert (word_subword (aes_ctr32_block iv j) (64,64):int64) (32,32)
          (word_bytereverse
             (word_add (word_add (word_bytereverse (word_subword iv (96,32):int32))
                                 (word a)) (word b)):int32):int64)
       (word_subword (aes_ctr32_block iv j) (0,64):int64) =
     aes_ctr32_block iv (a + b)) /\
   (!iv k.
     word_join
       (word_insert
          (word_subword (word_join (word_subword iv (64,64):int64)
                                   (word_subword iv (0,64):int64):int128)
                        (64,64):int64) (32,32)
          (word_bytereverse
             (word_add (word_bytereverse (word_subword iv (96,32):int32))
                       (word k)):int32):int64)
       (word_subword (word_join (word_subword iv (64,64):int64)
                                (word_subword iv (0,64):int64):int128)
                     (0,64):int64) =
     aes_ctr32_block iv k)`,
  REWRITE_TAC[AES_HW_CTR32_VMOV; AES_HW_CTR32_LOW96] THEN
  REWRITE_TAC[aes_ctr32_block; AES_HW_CTR32_LOW96; WORD_ADD_ADD_WORD]);;

(* Steps the instructions l, restating Q6 after each VMOV as the counter
   block it holds, which the VORRs then copy. *)
let AES_HW_CTR32_STEPS_TAC l =
  let q6_tac =
    TRY(FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),_)),_)
          when c = `Q6` ->
            let th' = REWRITE_RULE[AES_HW_CTR32_NEXT] th in
            if concl th' = concl th then NO_TAC else ASSUME_TAC th'
      | _ -> NO_TAC)) in
  MAP_EVERY (fun k -> AARCH32_STEPS_TAC AES_HW_CTR32_EXEC [k] THEN q6_tac) l;;

(* ------------------------------------------------------------------------- *)
(* Blocks.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The routine XORs the last round key into the input before the last
   AESE's output, not into that output first. *)
let AES_HW_CTR32_XOR = WORD_BITWISE_RULE
 `word_xor (word_xor (x:int128) k) b = word_xor x (word_xor b k)`;;

let AES_HW_CTR32_EXPAND l =
  match l with
    11 -> AESV8_EXPAND_11 | 13 -> AESV8_EXPAND_13 | 15 -> AESV8_EXPAND_15
  | _ -> failwith "AES_HW_CTR32_EXPAND";;

(* Normalizes an address buf + c + d to buf + (c + d), as the loads and
   stores form them. *)
let AES_HW_CTR32_ADDR_RULE =
  CONV_RULE(DEPTH_CONV NUM_RED_CONV) o
  REWRITE_RULE[WORD_ADD_ADD_WORD; GSYM ADD_ASSOC];;

(* With l round keys, a block the routine stored, from its two halves, is
   its counter block's cipher XORed into its input. *)
let AES_HW_CTR32_BLOCK_TAC l =
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); WORD_ADD_ADD_WORD;
              GSYM ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `LENGTH(ks:int128 list)`
    then SUBST1_TAC(MATCH_MP (AES_HW_CTR32_EXPAND l) th) else NO_TAC) THEN
  ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN
  CONV_TAC AESV8_CIPHER_CONV THEN REWRITE_TAC[AES_HW_CTR32_XOR];;

(* The halves of the l round keys, from the schedule in memory, which stays
   among the assumptions. *)
let AES_HW_CTR32_KEY_HALVES_TAC l =
  let eq = ARITH_RULE(parse_term(Printf.sprintf "%d = 16 * %d" (16 * l) l)) in
  FIRST_ASSUM(fun th ->
    if can (term_match []
              `read (memory :> bytes(key,k)) s = blocks_num (\i. EL i ks) 0 n`)
           (concl th)
    then ASSUME_TAC(REWRITE_RULE[eq; READ_BLOCKS] th) else NO_TAC) THEN
  AESV8_KEY_HALVES_TAC l;;

(* The halves of the input blocks among the assumptions. *)
let AES_HW_CTR32_INPUT_HALVES_TAC =
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o AES_HW_CTR32_ADDR_RULE o
    MATCH_MP READ_BYTES128_HALVES o
    check (can (term_match [] `read (memory :> bytes128 a) s = inp x`) o concl)));;

(* ------------------------------------------------------------------------- *)
(* The tail: the last one or two blocks, or none.                            *)
(* ------------------------------------------------------------------------- *)

(* From .Laes_ctr32_tail, with n rounds, R2 = r blocks left at a, and
   counter blocks j and j + 1 in Q0 and Q1. With one block left the routine
   loads it twice and stores it once. *)
let aes_hw_ctr32_tail_goal n =
  let l = n + 1 in
  parse_term(Printf.sprintf
  "!a r j key ks inp iv pc.
     LENGTH ks = %d /\\ r <= 2 /\\
     aarch32_nowrap a (16 * r) /\\ aarch32_nowrap key 244 /\\
     nonoverlapping (word pc,0x28c) (a,16 * r) /\\
     nonoverlapping (key,244) (a,16 * r)
     ==> ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\\
           read PC s = word (pc + 0x1c4) /\\
           read R0 s = a /\\ read R1 s = a /\\ read R2 s = word r /\\
           read R6 s = word %d /\\ read R7 s = word_add key (word 32) /\\
           read Q0 s = aes_ctr32_block iv j /\\
           read Q1 s = aes_ctr32_block iv (j + 1) /\\
           read Q8 s = EL 0 ks /\\ read Q9 s = EL 1 ks /\\
           read Q12 s = EL %d ks /\\ read Q13 s = EL %d ks /\\
           read Q14 s = EL %d ks /\\ read Q15 s = EL %d ks /\\
           read Q7 s = EL %d ks /\\
           read (memory :> bytes(key,16 * %d)) s = blocks_num (\\i. EL i ks) 0 %d /\\
           read (memory :> bytes(a,16 * r)) s = blocks_num inp j r)
      (\\s. read PC s = word (pc + 0x284) /\\
           read (memory :> bytes(a,16 * r)) s =
           blocks_num (\\i. word_xor (inp i) (aesv8_encrypt ks (aes_ctr32_block iv i)))
                      j r)
      (MAYCHANGE [PC; R0; R1; R6; R7; R12] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q8; Q9] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(a,16 * r)] ,,
       MAYCHANGE [events])"
    l (n - 6) (n - 4) (n - 3) (n - 2) (n - 1) n l l);;

(* Each pass of the tail's loop starts at .Laes_ctr32_tail, so it reruns
   the CMP and the moves of the load step: (n - 6) / 2 passes of 16
   instructions, then 31 to the store of the first block and the test
   before the second's. *)
let AES_HW_CTR32_TAIL_TAC n =
  let l = n + 1 and passes = (n - 6) / 2 in
  let start r =
    ENSURES_INIT_TAC "s0" THEN AES_HW_CTR32_KEY_HALVES_TAC l THEN
    (if r = 0 then ALL_TAC else
     FIRST_X_ASSUM(fun th ->
       if can (term_match [] `read (memory :> bytes(a,k)) s = blocks_num inp j m`)
              (concl th)
       then STRIP_ASSUME_TAC(CONV_RULE BLOCKS_EXPAND_CONV th) else NO_TAC) THEN
     AES_HW_CTR32_INPUT_HALVES_TAC) in
  REWRITE_TAC[SOME_FLAGS; fst AES_HW_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `r <= 2`)) THEN
  REWRITE_TAC[ARITH_RULE `r <= 2 <=> r = 0 \/ r = 1 \/ r = 2`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)) THENL
   [start 0 THEN AARCH32_STEPS_TAC AES_HW_CTR32_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[blocks_num; MULT_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_BYTES_TRIVIAL];
    start 1 THEN AARCH32_STEPS_TAC AES_HW_CTR32_EXEC (1--(16 * passes + 31)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC BLOCKS_EXPAND_CONV THEN AES_HW_CTR32_BLOCK_TAC l;
    start 2 THEN AARCH32_STEPS_TAC AES_HW_CTR32_EXEC (1--(16 * passes + 32)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC BLOCKS_EXPAND_CONV THEN CONJ_TAC THEN AES_HW_CTR32_BLOCK_TAC l];;

(* ------------------------------------------------------------------------- *)
(* The loop: three blocks at a time.                                         *)
(* ------------------------------------------------------------------------- *)

(* At .Laes_oop3x_ctr32 and at its closing BHS, after i passes: the blocks
   before 3i done and the rest as they were, R2 = nb - 3i - 3 as the SUBS
   counts it, R8 counter block 3i + 2's counter, Q0, Q1, and Q10 counter
   blocks 3i to 3i + 2, and the round keys the loop doesn't reload. *)
let aes_hw_ctr32_inv n =
  let l = n + 1 in
  parse_term(Printf.sprintf
  "\\i s.
     (read R0 s = word_add buf (word (16 * (3 * i))) /\\
      read R1 s = word_add buf (word (16 * (3 * i))) /\\
      read R2 s = word_sub (word nb) (word (3 * i + 3)) /\\
      read R3 s = key /\\
      read R5 s = word %d /\\ read R6 s = word %d /\\
      read R7 s = word_add key (word 32) /\\
      read R8 s = word_add (word_bytereverse (word_subword iv (96,32):int32))
                           (word (3 * i + 2)) /\\
      read Q0 s = aes_ctr32_block iv (3 * i) /\\
      read Q1 s = aes_ctr32_block iv (3 * i + 1) /\\
      read Q10 s = aes_ctr32_block iv (3 * i + 2) /\\
      read Q6 s = aes_ctr32_block iv (3 * i + 2) /\\
      read Q8 s = EL 0 ks /\\ read Q9 s = EL 1 ks /\\
      read Q12 s = EL %d ks /\\ read Q13 s = EL %d ks /\\
      read Q14 s = EL %d ks /\\ read Q15 s = EL %d ks /\\
      read Q7 s = EL %d ks /\\
      read (memory :> bytes(key,16 * %d)) s = blocks_num (\\j. EL j ks) 0 %d /\\
      read (memory :> bytes(buf,16 * (3 * i))) s =
      blocks_num (\\j. word_xor (inp j) (aesv8_encrypt ks (aes_ctr32_block iv j)))
                 0 (3 * i) /\\
      read (memory :> bytes(word_add buf (word (16 * (3 * i))),16 * (nb - 3 * i))) s =
      blocks_num inp (3 * i) (nb - 3 * i)) /\\
     (read CF s <=> 3 * i + 3 <= nb)"
   (n - 6) (n - 6) (n - 4) (n - 3) (n - 2) (n - 1) n l l);;

(* A pass: (n - 6) / 2 passes of the inner loop of 16 instructions, then 62
   to the BHS. *)
let AES_HW_CTR32_BODY_TAC n =
  let l = n + 1 and passes = (n - 6) / 2 in
  let val_th =
    `val(word_sub (word nb) (word (3 * i + 3)):int32) = nb - (3 * i + 3)` in
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `3 * i + 3 <= nb` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add buf (word (16 * (3 * i)))) 48`;
    `aarch32_nowrap (word_add buf (word (16 * (3 * i) + 16))) 32`;
    `aarch32_nowrap (word_add buf (word (16 * (3 * i) + 32))) 16`] THEN
  ENSURES_INIT_TAC "s0" THEN AES_HW_CTR32_KEY_HALVES_TAC l THEN
  (* This pass's three input blocks, and the rest. *)
  SUBGOAL_THEN `nb - 3 * i = 3 + (nb - (3 * i + 3))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if can (term_match []
              `read (memory :> bytes(a,16 * (3 + k))) s = blocks_num inp j (3 + k)`)
           (concl th)
    then let th1,th2 = CONJ_PAIR(REWRITE_RULE[BLOCKS_APPEND] th) in
         ASSUME_TAC(AES_HW_CTR32_ADDR_RULE th2) THEN
         STRIP_ASSUME_TAC(AES_HW_CTR32_ADDR_RULE(CONV_RULE BLOCKS_EXPAND_CONV th1))
    else NO_TAC) THEN
  AES_HW_CTR32_INPUT_HALVES_TAC THEN
  AES_HW_CTR32_STEPS_TAC (1--(16 * passes + 62)) THEN
  (* The SUBS's carry: whether three more blocks are left. *)
  SUBGOAL_THEN val_th ASSUME_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB_WORD_LE] THEN MATCH_MP_TAC VAL_WORD_EQ THEN
    REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  AARCH32_CMP_FLAGS_TAC [ASSUME val_th] THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[ARITH_RULE `3 * (i + 1) = 3 * i + 3`] THEN
  GEN_REWRITE_TAC ONCE_DEPTH_CONV [BLOCKS_APPEND] THEN
  REWRITE_TAC[ARITH_RULE `16 * (3 * i + 3) = 16 * (3 * i) + 48`; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[AARCH32_JOIN_HALVES; WORD_ADD_ADD_WORD; WORD_SUB_SUB_WORD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BLOCKS_EXPAND_CONV) THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REPEAT CONJ_TAC THEN TRY(AES_HW_CTR32_BLOCK_TAC l) THEN ASM_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The routine.                                                              *)
(* ------------------------------------------------------------------------- *)

(* From after the prologue to the epilogue, with n rounds, in place, with
   R12 the caller's stack pointer, where the fifth argument, ivec, is: block
   i of the nb at buf becomes itself XORed with the cipher of counter block
   i after the 16 bytes at ivec. *)
let aes_hw_ctr32_core_goal n =
  let l = n + 1 in
  parse_term(Printf.sprintf
  "!buf nb key ks inp ivec iv pc stackpointer.
     LENGTH ks = %d /\\ 16 * nb < 2 EXP 32 /\\ aligned 4 stackpointer /\\
     aarch32_nowrap buf (16 * nb) /\\ aarch32_nowrap key 244 /\\
     aarch32_nowrap ivec 16 /\\
     nonoverlapping (word pc,0x28c) (buf,16 * nb) /\\
     nonoverlapping (key,244) (buf,16 * nb)
     ==> ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\\
           read PC s = word (pc + 0xc) /\\
           read SP s = stackpointer /\\
           C_ARGUMENTS [buf; buf; word nb; key] s /\\
           read R12 s = word_add stackpointer (word 96) /\\
           read (memory :> bytes32 (word_add stackpointer (word 96))) s = ivec /\\
           read (memory :> bytes128 ivec) s = iv /\\
           read (memory :> bytes32 (word_add key (word 240))) s = word %d /\\
           read (memory :> bytes(key,16 * %d)) s = blocks_num (\\j. EL j ks) 0 %d /\\
           read (memory :> bytes(buf,16 * nb)) s = blocks_num inp 0 nb)
      (\\s. read PC s = word (pc + 0x284) /\\
           read (memory :> bytes(buf,16 * nb)) s =
           blocks_num (\\i. word_xor (inp i) (aesv8_encrypt ks (aes_ctr32_block iv i)))
                      0 nb)
      (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R12] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [events])" l n l l);;

(* The ADDS after the loop, of R2 = nb - 3m - 3 and 3. *)
let AES_HW_CTR32_EXIT_COUNT = prove
 (`!(x:int32) a. word_add (word_sub x (word (a + 3))) (word 3) = word_sub x (word a)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

(* The loads of the counter, keys, and IV, to the CMP of the block count. *)
let AES_HW_CTR32_HEAD_TAC l =
  ENSURES_INIT_TAC "s0" THEN AES_HW_CTR32_KEY_HALVES_TAC l THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `read (memory :> bytes128 ivec) s = iv`) (concl th)
    then STRIP_ASSUME_TAC(MATCH_MP READ_BYTES128_HALVES th) THEN
         ASSUME_TAC(MATCH_MP AES_HW_CTR32_TOP32 th)
    else NO_TAC) THEN
  AARCH32_STEPS_TAC AES_HW_CTR32_EXEC (1--8) THEN
  SUBGOAL_THEN `val (word nb:int32) = nb` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
    ALL_TAC];;

(* The tail's theorem, from the current state, for the r blocks at a from
   block j, landing in state s. *)
let AES_HW_CTR32_TAIL_STEP_TAC tail a r j s =
  RULE_ASSUM_TAC(REWRITE_RULE[AARCH32_JOIN_HALVES]) THEN
  MP_TAC(SPECL [a; r; j; `key:int32`; `ks:int128 list`; `inp:num->int128`;
                `iv:int128`; `pc:num`] tail) THEN
  REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES; ADD_CLAUSES; AES_CTR32_BLOCK_0] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) THEN
    TRY NONOVERLAPPING_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  AARCH32_BIGSTEP_TAC AES_HW_CTR32_EXEC s;;

(* Two blocks or fewer go straight to the tail; otherwise nb DIV 3 passes
   of the loop, then the tail for what's left. *)
let AES_HW_CTR32_CORE_TAC n tail =
  let l = n + 1 in
  let others th = RULE_ASSUM_TAC(fun a ->
    if concl a = concl th then a else REWRITE_RULE[th] a) in
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst AES_HW_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `nb <= 2` THENL
   [AES_HW_CTR32_HEAD_TAC l THEN
    ASM_CASES_TAC `nb = 2` THENL
     [AARCH32_CMP_FLAGS_TAC
        [ASSUME `val (word nb:int32) = nb`; EQT_INTRO(ASSUME `nb = 2`);
         EQT_INTRO(MP (ARITH_RULE `nb = 2 ==> 2 <= nb`) (ASSUME `nb = 2`))] THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `nb = 2`));
      AARCH32_CMP_FLAGS_TAC
        [ASSUME `val (word nb:int32) = nb`; ASSUME `~(nb = 2)`;
         MP (ARITH_RULE `nb <= 2 /\ ~(nb = 2) ==> ~(2 <= nb)`)
            (CONJ (ASSUME `nb <= 2`) (ASSUME `~(nb = 2)`))]] THEN
    AES_HW_CTR32_STEPS_TAC (9--23) THEN
    AES_HW_CTR32_TAIL_STEP_TAC tail `buf:int32` `nb:num` `0` "s24" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?m. 3 * m <= nb /\ nb < 3 * m + 3` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `nb DIV 3` THEN
    MP_TAC(SPECL [`nb:num`; `3`] DIVISION) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_WHILE_PUP_TAC `m:num` `pc + 0x80` `pc + 0x1b8` (aes_hw_ctr32_inv n) THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    (* The counter blocks and round keys for the first pass. *)
    AES_HW_CTR32_HEAD_TAC l THEN
    AARCH32_CMP_FLAGS_TAC
      [ASSUME `val (word nb:int32) = nb`;
       MP (ARITH_RULE `~(nb <= 2) ==> (2 <= nb <=> T) /\ (nb = 2 <=> F)`)
          (ASSUME `~(nb <= 2)`)] THEN
    AES_HW_CTR32_STEPS_TAC (9--28) THEN
    ENSURES_FINAL_STATE_TAC THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    REWRITE_TAC[WORD_ADD_0; SUB_0; AES_CTR32_BLOCK_0; blocks_num;
                READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
    ASM_REWRITE_TAC[AARCH32_JOIN_HALVES; GSYM READ_COMPONENT_COMPOSE] THEN
    ASM_ARITH_TAC;
    AES_HW_CTR32_BODY_TAC n;
    (* Back to the loop while three blocks are left. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `3 * i + 3 <= nb` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN others (ASSUME `3 * i + 3 <= nb`) THEN
    AARCH32_STEPS_TAC AES_HW_CTR32_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    (* After the loop, nb - 3m blocks are left: none, or the tail's. *)
    SUBGOAL_THEN `~(3 * m + 3 <= nb)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN others (ASSUME `~(3 * m + 3 <= nb)`) THEN
    AARCH32_STEPS_TAC AES_HW_CTR32_EXEC (1--2) THEN
    SUBGOAL_THEN `word_add (word_sub (word nb) (word (3 * m + 3))) (word 3):int32 =
                  word (nb - 3 * m)` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[AES_HW_CTR32_EXIT_COUNT] THEN ASM_SIMP_TAC[WORD_SUB_WORD_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `val (word (nb - 3 * m):int32) = nb - 3 * m`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `nb - 3 * m = 0` THENL
     [others (ASSUME `nb - 3 * m = 0`) THEN
      AARCH32_STEPS_TAC AES_HW_CTR32_EXEC [3] THEN
      ENSURES_FINAL_STATE_TAC THEN
      SUBGOAL_THEN `nb = 3 * m` SUBST1_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      others (ASSUME `~(nb - 3 * m = 0)`) THEN
      AARCH32_STEPS_TAC AES_HW_CTR32_EXEC [3] THEN
      AES_HW_CTR32_TAIL_STEP_TAC tail `word_add buf (word (16 * (3 * m))):int32`
        `nb - 3 * m` `3 * m` "s4" THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BLOCKS_JOIN THEN
      MAP_EVERY EXISTS_TAC [`3 * m`; `nb - 3 * m`] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]];;

(* AES-128, AES-192, and AES-256, each with its tail. *)
let AES_HW_CTR32_CORES =
  map (fun n ->
         let tail = prove(aes_hw_ctr32_tail_goal n, AES_HW_CTR32_TAIL_TAC n) in
         n + 1, prove(aes_hw_ctr32_core_goal n, AES_HW_CTR32_CORE_TAC n tail))
      [10; 12; 14];;

let AES_HW_CTR32_ENCRYPT_BLOCKS_CORE_CORRECT = prove
 (`!buf nb key ks inp ivec iv pc stackpointer.
     (LENGTH ks = 11 \/ LENGTH ks = 13 \/ LENGTH ks = 15) /\
     16 * nb < 2 EXP 32 /\ aligned 4 stackpointer /\
     aarch32_nowrap buf (16 * nb) /\ aarch32_nowrap key 244 /\
     aarch32_nowrap ivec 16 /\
     nonoverlapping (word pc,0x28c) (buf,16 * nb) /\
     nonoverlapping (key,244) (buf,16 * nb)
     ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
           read PC s = word (pc + 0xc) /\
           read SP s = stackpointer /\
           C_ARGUMENTS [buf; buf; word nb; key] s /\
           read R12 s = word_add stackpointer (word 96) /\
           read (memory :> bytes32 (word_add stackpointer (word 96))) s = ivec /\
           read (memory :> bytes128 ivec) s = iv /\
           read (memory :> bytes32 (word_add key (word 240))) s =
           word (LENGTH ks - 1) /\
           (!j. j < LENGTH ks
                ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                    EL j ks) /\
           (!i. i < nb
                ==> read (memory :> bytes128 (word_add buf (word(16 * i)))) s =
                    inp i))
      (\s. read PC s = word (pc + 0x284) /\
           (!i. i < nb
                ==> read (memory :> bytes128 (word_add buf (word(16 * i)))) s =
                    word_xor (inp i) (aesv8_encrypt ks (aes_ctr32_block iv i))))
      (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R12] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [events])`,
  REWRITE_TAC[READ_BLOCKS_0] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)
                             STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(fun th ->
    if not (is_eq(concl th) && lhand(concl th) = `LENGTH(ks:int128 list)`)
    then failwith "" else
    let l = dest_small_numeral(rand(concl th)) in
    REWRITE_TAC[th] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
    MP_TAC(SPEC_ALL(assoc l AES_HW_CTR32_CORES)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC));;

(* From entry to return: the prologue's MOV of SP to R12, which addresses
   the fifth argument, ivec, and its push of R4-R10 and LR and VPUSH of
   D8-D15 into the 96 bytes below SP, and the epilogue's pops. In place, as
   rind calls it: block i of the nb at buf becomes itself XORed with the
   cipher of counter block i after the 16 bytes at ivec, under the round
   keys ks that aes_hw_set_encrypt_key writes. *)
let aes_hw_ctr32_subroutine_goal lengths =
  parse_term(Printf.sprintf
  "!buf nb key ks inp ivec iv pc stackpointer returnaddress.
     %s /\\ 16 * nb < 2 EXP 32 /\\
     aarch32_nowrap buf (16 * nb) /\\ aarch32_nowrap key 244 /\\
     aarch32_nowrap ivec 16 /\\
     nonoverlapping (word pc,0x28c) (buf,16 * nb) /\\
     nonoverlapping (key,244) (buf,16 * nb) /\\
     aarch32_bx_target returnaddress /\\ aligned 4 stackpointer /\\
     aarch32_nowrap (word_sub stackpointer (word 96)) 96 /\\
     ALL (nonoverlapping (word_sub stackpointer (word 96),96))
         [word pc,0x28c; key,244; buf,16 * nb; ivec,16; stackpointer,4]
     ==> ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\\
           read PC s = word pc /\\
           read SP s = stackpointer /\\
           read LR s = returnaddress /\\
           C_ARGUMENTS [buf; buf; word nb; key] s /\\
           read (memory :> bytes32 stackpointer) s = ivec /\\
           read (memory :> bytes128 ivec) s = iv /\\
           read (memory :> bytes32 (word_add key (word 240))) s =
           word (LENGTH ks - 1) /\\
           (!j. j < LENGTH ks
                ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                    EL j ks) /\\
           (!i. i < nb
                ==> read (memory :> bytes128 (word_add buf (word(16 * i)))) s =
                    inp i))
      (\\s. read PC s = returnaddress /\\
           (!i. i < nb
                ==> read (memory :> bytes128 (word_add buf (word(16 * i)))) s =
                    word_xor (inp i) (aesv8_encrypt ks (aes_ctr32_block iv i))))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),96)])" lengths);;

(* One length at a time, so the pushes keep the round keys: the bound on
   their region that this gives is arithmetic, which a disjunction isn't. *)
let AES_HW_CTR32_SUBROUTINES =
  map (fun l ->
    l, prove
     (aes_hw_ctr32_subroutine_goal (Printf.sprintf "LENGTH ks = %d" l),
      REWRITE_TAC[fst AES_HW_CTR32_EXEC; READ_BLOCKS_0] THEN
      AARCH32_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(3,2)
        ~qreglist:`[Q4; Q5; Q6; Q7]` AES_HW_CTR32_EXEC
        (REWRITE_RULE[fst AES_HW_CTR32_EXEC; READ_BLOCKS_0]
           AES_HW_CTR32_ENCRYPT_BLOCKS_CORE_CORRECT)
        `[R4; R5; R6; R7; R8; R9; R10]` 96))
    [11; 13; 15];;

let AES_HW_CTR32_ENCRYPT_BLOCKS_SUBROUTINE_CORRECT = prove
 (aes_hw_ctr32_subroutine_goal
    "(LENGTH ks = 11 \\/ LENGTH ks = 13 \\/ LENGTH ks = 15)",
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)
                             ASSUME_TAC) THEN
  FIRST_ASSUM(fun th ->
    if not (is_eq(concl th) && lhand(concl th) = `LENGTH(ks:int128 list)`)
    then failwith "" else
    MATCH_MP_TAC(assoc (dest_small_numeral(rand(concl th)))
                       AES_HW_CTR32_SUBROUTINES) THEN
    ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The trace.                                                                *)
(* ------------------------------------------------------------------------- *)

let AES_HW_CTR32_TRACE_STEPS_TAC = AARCH32_TRACE_STEPS_TAC AES_HW_CTR32_EXEC;;

(* A pass of the loop, from its head to its BHS, for three blocks at a:
   the trace is a function of n, a, key, and pc. *)
let AES_HW_CTR32_PASS_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n a key pc.
     (n = 10 \/ n = 12 \/ n = 14) /\
     aarch32_nowrap a 48 /\ aarch32_nowrap key 244 /\
     nonoverlapping (word pc,0x28c) (a,48) /\ nonoverlapping (key,244) (a,48)
     ==> ?delta. !e x. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
           read PC s = word (pc + 0x80) /\
           read R0 s = a /\ read R1 s = a /\ read R2 s = x /\ read R3 s = key /\
           read R5 s = word (n - 6) /\ read R6 s = word (n - 6) /\
           read R7 s = word_add key (word 32) /\
           read events s = e)
      (\s. read PC s = word (pc + 0x1b8) /\
           read R0 s = word_add a (word 48) /\ read R1 s = word_add a (word 48) /\
           read R2 s = word_sub x (word 3) /\ (read CF s <=> 3 <= val x) /\
           read R3 s = key /\
           read R5 s = word (n - 6) /\ read R6 s = word (n - 6) /\
           read R7 s = word_add key (word 32) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [a,48; key,244] [a,48])
      (MAYCHANGE [PC; R0; R1; R2; R6; R7; R8; R9; R10; R12] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                  Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(a,48)] ,,
       MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst AES_HW_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN AESV8_ROUNDS_TAC (fun n ->
    REPEAT DISCH_TAC THEN
    MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
     [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `48` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC])
     [`aarch32_nowrap (word_add a (word 16):int32) 32`;
      `aarch32_nowrap (word_add a (word 32):int32) 16`] THEN
    SAFE_META_EXISTS_TAC allowed_vars_e THEN REPEAT GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    AES_HW_CTR32_TRACE_STEPS_TAC (1--(16 * ((n - 6) / 2) + 62)) THEN
    AARCH32_CMP_FLAGS_TAC [] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[WORD_ADD_ADD_WORD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_ADD_WORD]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC])));;

(* The tail, from .Laes_ctr32_tail, for the r blocks at a: the trace is a
   function of n, r, a, key, and pc. *)
let AES_HW_CTR32_TAIL_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n r a key pc.
     (n = 10 \/ n = 12 \/ n = 14) /\ r <= 2 /\
     aarch32_nowrap a (16 * r) /\ aarch32_nowrap key 244 /\
     nonoverlapping (word pc,0x28c) (a,16 * r) /\
     nonoverlapping (key,244) (a,16 * r)
     ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
           read PC s = word (pc + 0x1c4) /\
           read R0 s = a /\ read R1 s = a /\ read R2 s = word r /\
           read R6 s = word (n - 6) /\ read R7 s = word_add key (word 32) /\
           read events s = e)
      (\s. read PC s = word (pc + 0x284) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [a,16 * r; key,244] [a,16 * r])
      (MAYCHANGE [PC; R0; R1; R6; R7; R12] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q8; Q9] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(a,16 * r)] ,,
       MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst AES_HW_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN AESV8_ROUNDS_TAC (fun n ->
    REWRITE_TAC[ARITH_RULE `r <= 2 <=> r = 0 \/ r = 1 \/ r = 2`] THEN
    REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    REPEAT DISCH_TAC THENL
    map (fun r ->
      (if r = 2 then
         SUBGOAL_THEN `aarch32_nowrap (word_add a (word 16):int32) 16` ASSUME_TAC THENL
          [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `32` THEN
           ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC]
       else ALL_TAC) THEN
      SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
      ENSURES_INIT_TAC "s0" THEN
      AES_HW_CTR32_TRACE_STEPS_TAC
        (1--(if r = 0 then 2 else 16 * ((n - 6) / 2) + 30 + r)) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC])
    [0; 1; 2])));;

(* Pass i's events, the newest first: the BHS, which loops while passes
   remain, after the pass's own, f of its blocks' address. *)
let aes_hw_ctr32_pass_events = new_definition
 `aes_hw_ctr32_pass_events (f:int32->aarch32_uarch_event list) m (buf:int32) pc i =
    CONS (EventJump (word (pc + 0x1b8):int32,
                     word (pc + if i + 1 < m then 0x80 else 0x1bc)))
         (f (word_add buf (word (48 * i))))`;;

(* The m passes of the loop over the nb blocks at buf, 3m <= nb < 3m + 3,
   from its head past the BHS: the trace is a function of n, m, nb, buf,
   key, and pc. *)
let AES_HW_CTR32_LOOP_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n m nb buf key pc.
     (n = 10 \/ n = 12 \/ n = 14) /\ 0 < m /\ 3 * m <= nb /\ nb < 3 * m + 3 /\
     16 * nb < 2 EXP 32 /\
     aarch32_nowrap buf (16 * nb) /\ aarch32_nowrap key 244 /\
     nonoverlapping (word pc,0x28c) (buf,16 * nb) /\
     nonoverlapping (key,244) (buf,16 * nb)
     ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
           read PC s = word (pc + 0x80) /\
           read R0 s = buf /\ read R1 s = buf /\
           read R2 s = word_sub (word nb) (word 3) /\ read R3 s = key /\
           read R5 s = word (n - 6) /\ read R6 s = word (n - 6) /\
           read R7 s = word_add key (word 32) /\
           read events s = e)
      (\s. read PC s = word (pc + 0x1bc) /\
           read R0 s = word_add buf (word (48 * m)) /\
           read R1 s = word_add buf (word (48 * m)) /\
           read R2 s = word_sub (word nb) (word (3 * m + 3)) /\
           read R6 s = word (n - 6) /\
           read R7 s = word_add key (word 32) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [buf,16 * nb; key,244] [buf,16 * nb])
      (MAYCHANGE [PC; R0; R1; R2; R6; R7; R8; R9; R10; R12] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                  Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC AES_HW_CTR32_PASS_SAFE THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->int32->int32->num->aarch32_uarch_event list`
    (fun th -> LABEL_TAC "pass"
       (GEN `a:int32` (SPECL [`n:num`; `a:int32`; `key:int32`; `pc:num`] th)))) THEN
  let tr = `aes_hw_ctr32_pass_events (\a. f (n:num) a (key:int32) (pc:num)) m buf pc` in
  EXISTS_TAC (list_mk_icomb "ENUMERATEL" [`m:num`; tr]) THEN GEN_TAC THEN
  REWRITE_TAC[SOME_FLAGS; fst AES_HW_CTR32_EXEC] THEN
  ENSURES_WHILE_UP2_TAC `m:num` `pc + 0x80` `pc + 0x1bc`
   (vsubst [tr,`tr:num->aarch32_uarch_event list`]
    `\i s. read R0 s = word_add buf (word (48 * i)) /\
           read R1 s = word_add buf (word (48 * i)) /\
           read R2 s = word_sub (word nb) (word (3 * i + 3)) /\ read R3 s = key /\
           read R5 s = word (n - 6) /\ read R6 s = word (n - 6) /\
           read R7 s = word_add key (word 32) /\
           read events s = APPEND (ENUMERATEL i tr) e /\
           memaccess_inbounds (ENUMERATEL i tr) [buf,16 * nb; key,244] [buf,16 * nb]`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; ENUMERATEL; APPEND] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `aarch32_nowrap (word_add buf (word (48 * i)):int32) 48` ASSUME_TAC THENL
     [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "pass" (MP_TAC o SPEC `word_add buf (word (48 * i)):int32`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`read events s0`; `word_sub (word nb) (word (3 * i + 3)):int32`]) THEN
    ASM_REWRITE_TAC[SOME_FLAGS; fst AES_HW_CTR32_EXEC] THEN
    AARCH32_BIGSTEP_TAC AES_HW_CTR32_EXEC "s1" THEN
    SUBGOAL_THEN `(3 <= val(word_sub (word nb) (word (3 * i + 3)):int32) <=> i + 1 < m)`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [SUBGOAL_THEN `3 * i + 3 <= nb` (fun th -> REWRITE_TAC[MATCH_MP WORD_SUB_WORD_LE th]) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `val(word (nb - (3 * i + 3)):int32) = nb - (3 * i + 3)` SUBST1_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    DISJ_CASES_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
      (SPEC `i + 1 < m` EXCLUDED_MIDDLE) THEN
    AES_HW_CTR32_TRACE_STEPS_TAC [2] THEN
    AARCH32_MEMACCESS_WEAKEN_TAC
      `memaccess_inbounds (f (n:num) (word_add buf (word (48 * i))) (key:int32) (pc:num))
         [buf,16 * nb; key,244] [buf,16 * nb]` THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ENUMERATEL_ADD1; aes_hw_ctr32_pass_events; APPEND; BETA_THM;
                    GSYM APPEND_ASSOC; WORD_ADD_ADD_WORD; WORD_SUB_SUB_WORD;
                    ARITH_RULE `48 * i + 48 = 48 * (i + 1) /\
                                (3 * i + 3) + 3 = 3 * (i + 1) + 3`] THEN
    AARCH32_LOOP_MEMACCESS_TAC;

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]));;

(* From after the prologue to the epilogue, with R12 at the fifth argument,
   ivec, on the caller's stack: two blocks or fewer go to the tail;
   otherwise m passes of the loop, then the tail for the nb - 3m blocks
   left, if any. The trace is a function of n, m, nb, buf, key, ivec, pc,
   and R12. *)
let AES_HW_CTR32_CORE_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n m nb buf key ivec pc argp.
     (n = 10 \/ n = 12 \/ n = 14) /\ 3 * m <= nb /\ nb < 3 * m + 3 /\
     16 * nb < 2 EXP 32 /\ aligned 4 argp /\
     aarch32_nowrap buf (16 * nb) /\ aarch32_nowrap key 244 /\
     aarch32_nowrap ivec 16 /\
     nonoverlapping (word pc,0x28c) (buf,16 * nb) /\
     nonoverlapping (key,244) (buf,16 * nb)
     ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
           read PC s = word (pc + 0xc) /\
           C_ARGUMENTS [buf; buf; word nb; key] s /\
           read R12 s = argp /\
           read (memory :> bytes32 argp) s = ivec /\
           read (memory :> bytes32 (word_add key (word 240))) s = word n /\
           read events s = e)
      (\s. read PC s = word (pc + 0x284) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [buf,16 * nb; key,244; ivec,16; argp,4]
                                    [buf,16 * nb])
      (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R12] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                  Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [events])`,
  let finish =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  (* The loads of the counter, keys, and IV, to the CMP of the block count. *)
  let head =
    SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN AES_HW_CTR32_TRACE_STEPS_TAC (1--8) THEN
    SUBGOAL_THEN `val (word nb:int32) = nb` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
      ALL_TAC] in
  (* The trace theorem of the callee thm for the arguments args, its
     witness named name, as the assumption labelled name. *)
  let callee thm name ty args =
    MP_TAC thm THEN
    DISCH_THEN(X_CHOOSE_THEN (mk_var(name,ty)) (MP_TAC o SPECL args)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
          ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) THEN
      TRY NONOVERLAPPING_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN(LABEL_TAC name)] in
  let tailty = `:num->num->int32->int32->num->aarch32_uarch_event list` in
  let bigstep name s0 s1 =
    REMOVE_THEN name (MP_TAC o SPEC
      (mk_comb(`read events:aarch32state->aarch32_uarch_event list`,
               mk_var(s0,`:aarch32state`)))) THEN
    ASM_REWRITE_TAC[SOME_FLAGS; fst AES_HW_CTR32_EXEC] THEN
    AARCH32_BIGSTEP_TAC AES_HW_CTR32_EXEC s1 in
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst AES_HW_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN AESV8_ROUNDS_TAC (fun n ->
    let nt = mk_small_numeral n in
    let tail r a = callee AES_HW_CTR32_TAIL_SAFE "f_events_callee_tail" tailty
                     [nt; r; a; `key:int32`; `pc:num`] in
    REPEAT DISCH_TAC THEN ASM_CASES_TAC `nb <= 2` THENL
     [(* Two blocks or fewer: the tail does them all. *)
      ASM_CASES_TAC `nb = 2` THEN
      (tail `nb:num` `buf:int32` THEN head THEN
      ((FIRST_X_ASSUM(fun th ->
          if concl th <> `nb = 2` then NO_TAC else
          AARCH32_CMP_FLAGS_TAC
           [ASSUME `val (word nb:int32) = nb`; EQT_INTRO th;
            EQT_INTRO(MP (ARITH_RULE `nb = 2 ==> 2 <= nb`) th)])) ORELSE
       AARCH32_CMP_FLAGS_TAC
        [ASSUME `val (word nb:int32) = nb`; ASSUME `~(nb = 2)`;
         MP (ARITH_RULE `nb <= 2 /\ ~(nb = 2) ==> ~(2 <= nb)`)
            (CONJ (ASSUME `nb <= 2`) (ASSUME `~(nb = 2)`))]) THEN
      AES_HW_CTR32_TRACE_STEPS_TAC (9--23) THEN
      bigstep "f_events_callee_tail" "s23" "s24" THEN finish);

      (* Otherwise m passes, then the tail for what's left, if any. *)
      SUBGOAL_THEN `0 < m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      callee AES_HW_CTR32_LOOP_SAFE "f_events_callee_loop"
        `:num->num->num->int32->int32->num->aarch32_uarch_event list`
        [nt; `m:num`; `nb:num`; `buf:int32`; `key:int32`; `pc:num`] THEN
      let long =
        head THEN
        AARCH32_CMP_FLAGS_TAC
          [ASSUME `val (word nb:int32) = nb`;
           MP (ARITH_RULE `~(nb <= 2) ==> (2 <= nb <=> T) /\ (nb = 2 <=> F)`)
              (ASSUME `~(nb <= 2)`)] THEN
        AES_HW_CTR32_TRACE_STEPS_TAC (9--28) THEN
        bigstep "f_events_callee_loop" "s28" "s29" THEN
        AES_HW_CTR32_TRACE_STEPS_TAC [30] THEN
        SUBGOAL_THEN `word_add (word_sub (word nb) (word (3 * m + 3))) (word 3):int32 =
                      word (nb - 3 * m)` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
         [REWRITE_TAC[AES_HW_CTR32_EXIT_COUNT] THEN ASM_SIMP_TAC[WORD_SUB_WORD_LE];
          ALL_TAC] THEN
        SUBGOAL_THEN `val (word (nb - 3 * m):int32) = nb - 3 * m`
          (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
         [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
          ALL_TAC] in
      ASM_CASES_TAC `nb - 3 * m = 0` THENL
       [long THEN
        RULE_ASSUM_TAC(REWRITE_RULE[EQT_INTRO(ASSUME `nb - 3 * m = 0`)]) THEN
        AES_HW_CTR32_TRACE_STEPS_TAC [31] THEN finish;
        tail `nb - 3 * m` `word_add buf (word (48 * m)):int32` THEN long THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(nb - 3 * m = 0)`]) THEN
        AES_HW_CTR32_TRACE_STEPS_TAC [31] THEN
        bigstep "f_events_callee_tail" "s31" "s32" THEN
        AARCH32_MEMACCESS_WEAKEN_TAC
          (list_mk_comb(`memaccess_inbounds:aarch32_uarch_event list->(int32#num)list->(int32#num)list->bool`,
             [list_mk_comb(mk_var("f_events_callee_tail",tailty),
                [nt; `nb - 3 * m`; `word_add buf (word (48 * m)):int32`; `key:int32`; `pc:num`]);
              `[buf:int32,16 * nb; key:int32,244]`; `[buf:int32,16 * nb]`])) THEN
        finish]])));;

(* From entry to return: the prologue's MOV of SP to R12, which addresses
   the fifth argument, ivec, its push of R4-R10 and LR and VPUSH of D8-D15
   into the 96 bytes below SP, and the epilogue's pops. The trace is a
   function of the rounds n, the block count, the addresses, SP, pc, and
   the return address, and every access lands inside the blocks, the
   schedule, the IV, the stack argument, or the frame. *)
let AES_HW_CTR32_ENCRYPT_BLOCKS_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n nb buf key ivec pc stackpointer returnaddress.
     (n = 10 \/ n = 12 \/ n = 14) /\ 16 * nb < 2 EXP 32 /\
     aarch32_nowrap buf (16 * nb) /\ aarch32_nowrap key 244 /\
     aarch32_nowrap ivec 16 /\
     nonoverlapping (word pc,0x28c) (buf,16 * nb) /\
     nonoverlapping (key,244) (buf,16 * nb) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     aarch32_nowrap (word_sub stackpointer (word 96)) 96 /\
     ALL (nonoverlapping (word_sub stackpointer (word 96),96))
         [word pc,0x28c; key,244; buf,16 * nb; ivec,16; stackpointer,4]
     ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
           read PC s = word pc /\
           read SP s = stackpointer /\
           read LR s = returnaddress /\
           C_ARGUMENTS [buf; buf; word nb; key] s /\
           read (memory :> bytes32 stackpointer) s = ivec /\
           read (memory :> bytes32 (word_add key (word 240))) s = word n /\
           read events s = e)
      (\s. read PC s = returnaddress /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [buf,16 * nb; key,244; ivec,16; stackpointer,4;
              word_sub stackpointer (word 96),96]
             [buf,16 * nb; word_sub stackpointer (word 96),96])
      (\s s'. T)`,
  REWRITE_TAC[C_ARGUMENTS; ALL; NONOVERLAPPING_CLAUSES; fst AES_HW_CTR32_EXEC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `nb:num`; `buf:int32`; `key:int32`; `ivec:int32`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 96 THEN X_GEN_TAC `stk:int32` THEN X_GEN_TAC `ret:int32` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC AES_HW_CTR32_CORE_SAFE THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f_events_callee:num->num->num->int32->int32->int32->num->int32->aarch32_uarch_event list`
    (MP_TAC o SPECL [`n:num`; `nb DIV 3`; `nb:num`; `buf:int32`; `key:int32`;
                     `ivec:int32`; `pc:num`; `word_add stk (word 96):int32`])) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    MP_TAC(SPECL [`nb:num`; `3`] DIVISION) THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    DISCH_THEN(LABEL_TAC "core")] THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  AES_HW_CTR32_TRACE_STEPS_TAC (1--3) THEN
  REMOVE_THEN "core" (MP_TAC o SPEC `read events s3`) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst AES_HW_CTR32_EXEC] THEN
  AARCH32_BIGSTEP_TAC AES_HW_CTR32_EXEC "s4" THEN
  AES_HW_CTR32_TRACE_STEPS_TAC (5--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
