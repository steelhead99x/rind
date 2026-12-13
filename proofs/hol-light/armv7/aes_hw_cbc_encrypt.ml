(*
 * Copyright 2014-2016 The OpenSSL Project Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *)

(* ========================================================================= *)
(* aws-lc's aes_hw_cbc_encrypt, as rind's build emits it.                    *)
(* ========================================================================= *)

(* The A32 routine `aes_hw_cbc_encrypt` in rind's low::arm::aesv8_armx,
   which armv7 runs for AES-CBC on the crypto extension: encryption a block
   at a time, each chained from the last, and decryption three blocks at a
   time, then one or two, each XORed with the ciphertext block before it.
   It leaves the last ciphertext block at ivec. Its theorems hold for a
   caller in A32 or T32, so they cover every armv7 target. *)

needs "armv7/aesv8_spec.ml";;

(* admin/prove writes the routine's bytes, as rind's release build for
   armv7-unknown-linux-gnueabihf emits them, to armv7/aes_hw_cbc_encrypt.bin,
   and the definition fails unless they are these. The source spells the
   crypto extension's instructions as .byte, which this names as it
   disassembles. *)
let aes_hw_cbc_encrypt_mc =
  define_assert_word_list "aes_hw_cbc_encrypt_mc"
  (term_of_bytes (load_file "armv7/aes_hw_cbc_encrypt.bin"))
[
  0xe1a0c00d; (* mov r12, sp *)
  0xe92d41f0; (* push {r4, r5, r6, r7, r8, lr} *)
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe89c0030; (* ldm r12, {r4, r5} *)
  0xe2522010; (* subs r2, r2, #16 *)
  0xe3a08010; (* mov r8, #16 *)
  0x3a0000f8; (* blo 0x400 *)
  0x03a08000; (* moveq r8, #0 *)
  0xe3550000; (* cmp r5, #0 *)
  0xe59350f0; (* ldr r5, [r3, #0xf0] *)
  0xe3c2200f; (* bic r2, r2, #15 *)
  0xf424ca0f; (* vld1.8 {d12, d13}, [r4] *)
  0xf4200a08; (* vld1.8 {d0, d1}, [r0], r8 *)
  0xf463028f; (* vld1.32 {d16, d17, d18, d19}, [r3] *)
  0xe2455006; (* sub r5, r5, #6 *)
  0xe0837205; (* add r7, r3, r5, lsl #4 *)
  0xe2455002; (* sub r5, r5, #2 *)
  0xf467428d; (* vld1.32 {d20, d21, d22, d23}, [r7]! *)
  0xf467828d; (* vld1.32 {d24, d25, d26, d27}, [r7]! *)
  0xf467c28d; (* vld1.32 {d28, d29, d30, d31}, [r7]! *)
  0xf427ea8f; (* vld1.32 {d14, d15}, [r7] *)
  0xe2837020; (* add r7, r3, #32 *)
  0xe1a06005; (* mov r6, r5 *)
  0x0a00005f; (* beq 0x1e0 *)
  0xe3550002; (* cmp r5, #2 *)
  0xf300015c; (* veor q0, q0, q6 *)
  0xf300a1de; (* veor q5, q8, q7 *)
  0x0a00003b; (* beq 0x160 *)
  0xf427428f; (* vld1.32 {d4, d5, d6, d7}, [r7] *)
  0xe2837010; (* add r7, r3, #16 *)
  0xe2836040; (* add r6, r3, #64 *)
  0xe283c050; (* add r12, r3, #80 *)
  0xf3b00320; (* aese q0, q8 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xe283e060; (* add lr, r3, #96 *)
  0xe2833070; (* add r3, r3, #112 *)
  0xea000005; (* b 0xac *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf3b00320; (* aese q0, q8 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf401ca0d; (* vst1.8 {d12, d13}, [r1]! *)
  0xf3b00322; (* aese q0, q9 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b00304; (* aese q0, q2 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf4660a8f; (* vld1.32 {d16, d17}, [r6] *)
  0xe3550004; (* cmp r5, #4 *)
  0xf3b00306; (* aese q0, q3 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf46c2a8f; (* vld1.32 {d18, d19}, [r12] *)
  0x0a000006; (* beq 0xf0 *)
  0xf3b00320; (* aese q0, q8 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf46e0a8f; (* vld1.32 {d16, d17}, [lr] *)
  0xf3b00322; (* aese q0, q9 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf4632a8f; (* vld1.32 {d18, d19}, [r3] *)
  0xe320f000; (* nop *)
  0xf3b00320; (* aese q0, q8 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xe2522010; (* subs r2, r2, #16 *)
  0xf3b00322; (* aese q0, q9 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0x03a08000; (* moveq r8, #0 *)
  0xf3b00324; (* aese q0, q10 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b00326; (* aese q0, q11 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf4600a08; (* vld1.8 {d16, d17}, [r0], r8 *)
  0xf3b00328; (* aese q0, q12 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf34001da; (* veor q8, q8, q5 *)
  0xf3b0032a; (* aese q0, q13 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf4672a8f; (* vld1.32 {d18, d19}, [r7] *)
  0xf3b0032c; (* aese q0, q14 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b0032e; (* aese q0, q15 *)
  0xf300c15e; (* veor q6, q0, q7 *)
  0x2affffd5; (* bhs 0xa0 *)
  0xf401ca0d; (* vst1.8 {d12, d13}, [r1]! *)
  0xea0000aa; (* b 0x3fc *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf427428f; (* vld1.32 {d4, d5, d6, d7}, [r7] *)
  0xf3b00320; (* aese q0, q8 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xea000002; (* b 0x17c *)
  0xf3b00320; (* aese q0, q8 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf401ca0d; (* vst1.8 {d12, d13}, [r1]! *)
  0xf3b00322; (* aese q0, q9 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xe2522010; (* subs r2, r2, #16 *)
  0xf3b00304; (* aese q0, q2 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0x03a08000; (* moveq r8, #0 *)
  0xf3b00306; (* aese q0, q3 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b00324; (* aese q0, q10 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b00326; (* aese q0, q11 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf4600a08; (* vld1.8 {d16, d17}, [r0], r8 *)
  0xf3b00328; (* aese q0, q12 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b0032a; (* aese q0, q13 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf3b0032c; (* aese q0, q14 *)
  0xf3b00380; (* aesmc q0, q0 *)
  0xf34001da; (* veor q8, q8, q5 *)
  0xf3b0032e; (* aese q0, q15 *)
  0xf300c15e; (* veor q6, q0, q7 *)
  0x2affffe5; (* bhs 0x170 *)
  0xf401ca0d; (* vst1.8 {d12, d13}, [r1]! *)
  0xea000086; (* b 0x3fc *)
  0xf4604a0d; (* vld1.8 {d20, d21}, [r0]! *)
  0xe2522020; (* subs r2, r2, #32 *)
  0xe2856002; (* add r6, r5, #2 *)
  0xf2206150; (* vorr q3, q0, q0 *)
  0xf2202150; (* vorr q1, q0, q0 *)
  0xf26461f4; (* vorr q11, q10, q10 *)
  0x3a000050; (* blo 0x340 *)
  0xf22421f4; (* vorr q1, q10, q10 *)
  0xf4604a0d; (* vld1.8 {d20, d21}, [r0]! *)
  0xf2204150; (* vorr q2, q0, q0 *)
  0xf2226152; (* vorr q3, q1, q1 *)
  0xf26461f4; (* vorr q11, q10, q10 *)
  0xf3b00360; (* aesd q0, q8 *)
  0xf3b003c0; (* aesimc q0, q0 *)
  0xf3b02360; (* aesd q1, q8 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f04360; (* aesd q10, q8 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf4670a8d; (* vld1.32 {d16, d17}, [r7]! *)
  0xe2566002; (* subs r6, r6, #2 *)
  0xf3b00362; (* aesd q0, q9 *)
  0xf3b003c0; (* aesimc q0, q0 *)
  0xf3b02362; (* aesd q1, q9 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f04362; (* aesd q10, q9 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf4672a8d; (* vld1.32 {d18, d19}, [r7]! *)
  0xcaffffef; (* bgt 0x210 *)
  0xf3b00360; (* aesd q0, q8 *)
  0xf3b003c0; (* aesimc q0, q0 *)
  0xf3b02360; (* aesd q1, q8 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f04360; (* aesd q10, q8 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf30c815e; (* veor q4, q6, q7 *)
  0xe2522030; (* subs r2, r2, #48 *)
  0xf304a15e; (* veor q5, q2, q7 *)
  0x31a06002; (* movlo r6, r2 *)
  0xf3b00362; (* aesd q0, q9 *)
  0xf3b003c0; (* aesimc q0, q0 *)
  0xf3b02362; (* aesd q1, q9 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f04362; (* aesd q10, q9 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf346215e; (* veor q9, q3, q7 *)
  0xe0800006; (* add r0, r0, r6 *)
  0xf226c1f6; (* vorr q6, q11, q11 *)
  0xe1a07003; (* mov r7, r3 *)
  0xf3b00368; (* aesd q0, q12 *)
  0xf3b003c0; (* aesimc q0, q0 *)
  0xf3b02368; (* aesd q1, q12 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f04368; (* aesd q10, q12 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf4204a0d; (* vld1.8 {d4, d5}, [r0]! *)
  0xf3b0036a; (* aesd q0, q13 *)
  0xf3b003c0; (* aesimc q0, q0 *)
  0xf3b0236a; (* aesd q1, q13 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f0436a; (* aesd q10, q13 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf4206a0d; (* vld1.8 {d6, d7}, [r0]! *)
  0xf3b0036c; (* aesd q0, q14 *)
  0xf3b003c0; (* aesimc q0, q0 *)
  0xf3b0236c; (* aesd q1, q14 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f0436c; (* aesd q10, q14 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf4606a0d; (* vld1.8 {d22, d23}, [r0]! *)
  0xf3b0036e; (* aesd q0, q15 *)
  0xf3b0236e; (* aesd q1, q15 *)
  0xf3f0436e; (* aesd q10, q15 *)
  0xf4670a8d; (* vld1.32 {d16, d17}, [r7]! *)
  0xe2856002; (* add r6, r5, #2 *)
  0xf3088150; (* veor q4, q4, q0 *)
  0xf30aa152; (* veor q5, q5, q1 *)
  0xf34441f2; (* veor q10, q10, q9 *)
  0xf4672a8d; (* vld1.32 {d18, d19}, [r7]! *)
  0xf4018a0d; (* vst1.8 {d8, d9}, [r1]! *)
  0xf2240154; (* vorr q0, q2, q2 *)
  0xf401aa0d; (* vst1.8 {d10, d11}, [r1]! *)
  0xf2262156; (* vorr q1, q3, q3 *)
  0xf4414a0d; (* vst1.8 {d20, d21}, [r1]! *)
  0xf26641f6; (* vorr q10, q11, q11 *)
  0x2affffb6; (* bhs 0x210 *)
  0xe3720030; (* cmn r2, #48 *)
  0x0a00002f; (* beq 0x3fc *)
  0xe320f000; (* nop *)
  0xf3b02360; (* aesd q1, q8 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f04360; (* aesd q10, q8 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf4670a8d; (* vld1.32 {d16, d17}, [r7]! *)
  0xe2566002; (* subs r6, r6, #2 *)
  0xf3b02362; (* aesd q1, q9 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f04362; (* aesd q10, q9 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf4672a8d; (* vld1.32 {d18, d19}, [r7]! *)
  0xcafffff3; (* bgt 0x340 *)
  0xf3b02360; (* aesd q1, q8 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f04360; (* aesd q10, q8 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf3b02362; (* aesd q1, q9 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f04362; (* aesd q10, q9 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf3b02368; (* aesd q1, q12 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f04368; (* aesd q10, q12 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xe3720020; (* cmn r2, #32 *)
  0xf3b0236a; (* aesd q1, q13 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f0436a; (* aesd q10, q13 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf30ca15e; (* veor q5, q6, q7 *)
  0xf3b0236c; (* aesd q1, q14 *)
  0xf3b023c2; (* aesimc q1, q1 *)
  0xf3f0436c; (* aesd q10, q14 *)
  0xf3f043e4; (* aesimc q10, q10 *)
  0xf346215e; (* veor q9, q3, q7 *)
  0xf3b0236e; (* aesd q1, q15 *)
  0xf3f0436e; (* aesd q10, q15 *)
  0x0a000005; (* beq 0x3f0 *)
  0xf30aa152; (* veor q5, q5, q1 *)
  0xf34221f4; (* veor q9, q9, q10 *)
  0xf226c1f6; (* vorr q6, q11, q11 *)
  0xf401aa0d; (* vst1.8 {d10, d11}, [r1]! *)
  0xf4412a0d; (* vst1.8 {d18, d19}, [r1]! *)
  0xea000002; (* b 0x3fc *)
  0xf30aa174; (* veor q5, q5, q10 *)
  0xf226c1f6; (* vorr q6, q11, q11 *)
  0xf401aa0d; (* vst1.8 {d10, d11}, [r1]! *)
  0xf404ca0f; (* vst1.8 {d12, d13}, [r4] *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe8bd81f0; (* pop {r4, r5, r6, r7, r8, pc} *)
];;

let AES_HW_CBC_EXEC = AARCH32_MK_EXEC_RULE aes_hw_cbc_encrypt_mc;;

(* ------------------------------------------------------------------------- *)
(* CBC.                                                                      *)
(* ------------------------------------------------------------------------- *)

(* SP 800-38A's CBC encryption of the blocks inp from iv under the round
   keys ks: ciphertext block i, the cipher of input block i XORed with
   ciphertext block i - 1, or iv for the first. *)
let aes_cbc_encrypt = define
 `(!ks iv (inp:num->int128).
     aes_cbc_encrypt ks iv inp 0 = aesv8_encrypt ks (word_xor (inp 0) iv)) /\
  (!ks iv inp i.
     aes_cbc_encrypt ks iv inp (SUC i) =
     aesv8_encrypt ks (word_xor (inp (SUC i)) (aes_cbc_encrypt ks iv inp i)))`;;

(* Its decryption under the schedule aes_hw_set_decrypt_key writes:
   plaintext block i, the inverse cipher of ciphertext block i XORed with
   ciphertext block i - 1, or iv for the first. *)
let aes_cbc_decrypt = new_definition
 `aes_cbc_decrypt ks iv (inp:num->int128) i =
    word_xor (aesv8_decrypt ks (inp i)) (if i = 0 then iv else inp (i - 1))`;;

let AES_CBC_ENCRYPT = prove
 (`!ks iv inp i.
     aes_cbc_encrypt ks iv inp i =
     aesv8_encrypt ks (word_xor (inp i) (if i = 0 then iv
                                         else aes_cbc_encrypt ks iv inp (i - 1)))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[aes_cbc_encrypt; NOT_SUC; SUC_SUB1]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* BIC of the low four bits leaves a whole number of blocks as it is. *)
let AES_HW_CBC_BIC = prove
 (`!k. word_and (word (16 * k)) (word 4294967280):int32 = word (16 * k)`,
  GEN_TAC THEN
  SUBGOAL_THEN `word (16 * k):int32 = word_shl (word k) 4` SUBST1_TAC THENL
   [REWRITE_TAC[word_shl; VAL_WORD; DIMINDEX_32; WORD_EQ; CONG] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC MOD_DOWN_CONV THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[BITBLAST_RULE
     `word_and (word_shl (x:int32) 4) (word 4294967280) = word_shl x 4`]]);;

(* Encryption XORs the next input block with the first and last round keys
   while the last block's rounds run, and that block's last AESE output
   with it, which is AESE of the input XORed with the last ciphertext block
   under the first round key. *)
let AES_HW_CBC_AESE = prove
 (`!x b k0 kn. aese x (word_xor b (word_xor k0 kn)) =
               aese (word_xor b (word_xor x kn)) k0`,
  REWRITE_TAC[aese] THEN REPEAT GEN_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC WORD_BLAST);;

(* Decryption XORs the last round key into the block before, not into the
   last AESD output. *)
let AES_HW_CBC_XOR = CONJ
 (WORD_BITWISE_RULE
   `word_xor (word_xor (p:int128) k) x = word_xor (word_xor x k) p`)
 (WORD_BITWISE_RULE
   `word_xor (x:int128) (word_xor p k) = word_xor (word_xor x k) p`);;

(* A subtraction that wraps, as the block counts go negative. *)
let AES_HW_CBC_SUB_WRAP = prove
 (`!x y k. y + k = x + 2 EXP 32 ==> word_sub (word x) (word y):int32 = word k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_sub a b = c <=> a = word_add c b:int32`] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  ASM_REWRITE_TAC[WORD_EQ; DIMINDEX_32; CONG] THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[ARITH_RULE `x + 2 EXP 32 = 1 * 2 EXP 32 + x`; MOD_MULT_ADD]);;

(* The decryption's last pass backs R0 up by what R2 falls short, so its
   loads of the next three blocks reread the last three. *)
let AES_HW_CBC_BACKUP = prove
 (`!(buf:int32) a b c e.
     a + b = c + e
     ==> word_add (word_add buf (word a)) (word_sub (word b) (word c)) =
         word_add buf (word e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word e:int32 = word_sub (word_add (word a) (word b)) (word c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
    CONV_TAC WORD_RULE]);;

(* Two differences of numbers, equal as words when equal as numbers. *)
let AES_HW_CBC_SUB_EQ = prove
 (`!a b c d. a + d = c + b
             ==> word_sub (word a) (word b):int32 = word_sub (word c) (word d)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_sub x y = word_sub z w <=> word_add x w = word_add z (y:int32)`] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD]);;

(* Block k of a run of blocks at buf + b, at the address and index the
   caller names. *)
let AES_HW_CBC_READ_BLOCK = prove
 (`!(buf:int32) b m (f:num->int128) j s k e i.
     read (memory :> bytes(word_add buf (word b),16 * m)) s = blocks_num f j m /\
     k < m /\ e = b + 16 * k /\ i = j + k
     ==> read (memory :> bytes128(word_add buf (word e))) s = f i`,
  REWRITE_TAC[READ_BLOCKS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
  ASM_REWRITE_TAC[WORD_ADD_ADD_WORD]);;

(* ------------------------------------------------------------------------- *)
(* Tactics both directions use.                                              *)
(* ------------------------------------------------------------------------- *)

let AES_HW_CBC_KEY_HALVES_TAC l =
  let eq = ARITH_RULE(parse_term(Printf.sprintf "%d = 16 * %d" (16 * l) l)) in
  FIRST_ASSUM(fun th ->
    if can (term_match []
              `read (memory :> bytes(key,k)) s = blocks_num (\i. EL i ks) 0 n`)
           (concl th)
    then ASSUME_TAC(REWRITE_RULE[eq; READ_BLOCKS] th) else NO_TAC) THEN
  AESV8_KEY_HALVES_TAC l;;

(* Proves each term by its tactic and passes the theorems on. *)
let AES_HW_CBC_FACTS_THEN (tms:(term*tactic) list) (k:thm list -> tactic) =
  let rec go tms acc =
    match tms with
      [] -> k (rev acc)
    | (t,tac)::ts -> SUBGOAL_THEN t (fun th -> go ts (th::acc)) THENL [tac; ALL_TAC] in
  go tms [];;

let AES_HW_CBC_ARITH t = t,ASM_ARITH_TAC;;

(* val (word x) = x, for x below 2^32. *)
let AES_HW_CBC_VAL t =
  t,(MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC);;

(* word_sub (word a) (word b) = word c, for b <= a and c = a - b. *)
let AES_HW_CBC_SUB t =
  t,(W(fun (_,w) ->
       let a = rand(lhand(lhand w)) and b = rand(rand(lhand w)) in
       MP_TAC(SPECL [a;b] WORD_SUB_WORD_LE)) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
     AP_TERM_TAC THEN ASM_ARITH_TAC);;

(* Rewrites the goal with each term, proven from the assumptions by
   arithmetic. *)
let AES_HW_CBC_ARITH_REWRITE_TAC tms =
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
    [ASM_ARITH_TAC; POP_ASSUM(fun th -> REWRITE_TAC[th])]) tms;;

(* buf + x + y as buf + (x + y), with the numerals added, as stepping
   writes the addresses of loads and stores. *)
let AES_HW_CBC_ADDR_RULE =
  CONV_RULE(DEPTH_CONV NUM_RED_CONV) o
  REWRITE_RULE[WORD_ADD_ADD_WORD; GSYM ADD_ASSOC];;

(* buf + x = buf + y from x = y. *)
let AES_HW_CBC_ADDR_EQ_TAC =
  REWRITE_TAC[WORD_ADD_ADD_WORD; WORD_ADD_0] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;;

(* Block k of the run of inp at a, as halves, keeping the run. *)
let AES_HW_CBC_NTH_BLOCK_TAC k =
  FIRST_ASSUM(fun th ->
    if can (term_match [`inp:num->int128`]
              `read (memory :> bytes(a,16 * n)) s = blocks_num inp j n`) (concl th)
    then MP_TAC(SPEC k (REWRITE_RULE[READ_BLOCKS] th)) THEN
         ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
         DISCH_THEN(STRIP_ASSUME_TAC o AES_HW_CBC_ADDR_RULE o
                    MATCH_MP READ_BYTES128_HALVES o
                    CONV_RULE(DEPTH_CONV NUM_RED_CONV) o
                    REWRITE_RULE[MULT_CLAUSES; WORD_ADD_0; ADD_CLAUSES])
    else NO_TAC);;

let AES_HW_CBC_EXPAND l =
  match l with
    11 -> AESV8_EXPAND_11 | 13 -> AESV8_EXPAND_13 | 15 -> AESV8_EXPAND_15
  | _ -> failwith "AES_HW_CBC_EXPAND";;

(* aesv8_encrypt or aesv8_decrypt under the l round keys ks, as its rounds. *)
let AES_HW_CBC_CIPHER_TAC l =
  REWRITE_TAC(map (fun c -> AP_TERM c
    (MATCH_MP (AES_HW_CBC_EXPAND l)
       (ASSUME (mk_eq(`LENGTH(ks:int128 list)`, mk_small_numeral l)))))
    [`aesv8_encrypt`; `aesv8_decrypt`]) THEN
  CONV_TAC AESV8_CIPHER_CONV;;

(* From after the prologue: the loads of the stack arguments, the round
   count, ivec, the first block, and the round keys, through the BEQ on the
   direction, with enc_ths deciding the CMP of enc with 0 and one whether
   there is one block. The SUBS of 16 from the byte count borrows only for
   no block, and the BIC leaves 16 (nb - 1) as it is. *)
let AES_HW_CBC_HEAD_TAC one enc_ths last =
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC (1--3) THEN
  AES_HW_CBC_FACTS_THEN
   [AES_HW_CBC_VAL `val (word (16 * nb):int32) = 16 * nb`;
    AES_HW_CBC_ARITH `16 <= 16 * nb <=> T`;
    AES_HW_CBC_ARITH (if one then `16 * nb = 16 <=> T` else `16 * nb = 16 <=> F`);
    AES_HW_CBC_SUB `word_sub (word (16 * nb)) (word 16):int32 = word (16 * nb - 16)`;
    AES_HW_CBC_ARITH `16 * nb - 16 = 16 * (nb - 1)`]
   (fun ths -> AARCH32_CMP_FLAGS_TAC ths THEN
               RULE_ASSUM_TAC(REWRITE_RULE[el 3 ths; el 4 ths])) THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC (4--6) THEN
  AARCH32_CMP_FLAGS_TAC enc_ths THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC (7--8) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[AES_HW_CBC_BIC]) THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC (9--last);;

(* The prologue's starting facts: the round keys, ivec, and the first
   block, as halves. *)
let AES_HW_CBC_START_TAC l =
  ENSURES_INIT_TAC "s0" THEN AES_HW_CBC_KEY_HALVES_TAC l THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `read (memory :> bytes128 ivec) s = iv`) (concl th)
    then STRIP_ASSUME_TAC(MATCH_MP READ_BYTES128_HALVES th) else NO_TAC) THEN
  AES_HW_CBC_NTH_BLOCK_TAC `0`;;

(* No whole block: the SUBS borrows, and the routine returns at once. *)
let AES_HW_CBC_NONE_TAC =
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[MULT_CLAUSES; blocks_num; READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC (1--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Encryption: a block at a time.                                            *)
(* ------------------------------------------------------------------------- *)

(* The pointers to the round keys the loop reloads, which AES-128 doesn't
   need, and R5 = n - 8, which the loop compares with 4. *)
let aes_hw_cbc_enc_regs n =
  if n = 10 then "" else Printf.sprintf
    "read R3 s = word_add key (word 112) /\\ read R5 s = word %d /\\
     read R6 s = word_add key (word 64) /\\ read R7 s = word_add key (word 16) /\\
     read R12 s = word_add key (word 80) /\\ read LR s = word_add key (word 96) /\\" (n - 8);;

(* At the loop's first round of block i (i < nb), after its AESE and AESMC
   with k0: the blocks before i done and the rest as they were, R0 the next
   block to read ahead, which stays at the last one, R8 the step to it, and
   the round keys the loop doesn't reload, k0 XOR kn among them, which
   the read-ahead XORs into the next block. After block nb - 1's rounds,
   at the loop's exit: its ciphertext in Q6, to store to the buffer and to
   ivec. AES-128 needs no pointers to reload keys. *)
let aes_hw_cbc_enc_inv n =
  let l = n + 1 in
  let regs = aes_hw_cbc_enc_regs n in
  parse_term(Printf.sprintf
  "\\i s.
     if i < nb then
       read R0 s = word_add buf (word (16 * MIN (i + 1) (nb - 1))) /\\
       read R1 s = word_add buf (word (16 * i)) /\\
       read R2 s = word (16 * (nb - 1 - i)) /\\
       read R4 s = ivec /\\
       read R8 s = word (if i + 1 < nb then 16 else 0) /\\
       %s
       read Q0 s = aesmc (aese (word_xor (inp i) (if i = 0 then iv
                                 else aes_cbc_encrypt ks iv inp (i - 1))) (EL 0 ks)) /\\
       read Q2 s = EL 2 ks /\\ read Q3 s = EL 3 ks /\\
       read Q5 s = word_xor (EL 0 ks) (EL %d ks) /\\ read Q9 s = EL 1 ks /\\
       read Q10 s = EL %d ks /\\ read Q11 s = EL %d ks /\\
       read Q12 s = EL %d ks /\\ read Q13 s = EL %d ks /\\
       read Q14 s = EL %d ks /\\ read Q15 s = EL %d ks /\\
       read Q7 s = EL %d ks /\\
       read (memory :> bytes(key,16 * %d)) s = blocks_num (\\j. EL j ks) 0 %d /\\
       read (memory :> bytes(buf,16 * i)) s = blocks_num (aes_cbc_encrypt ks iv inp) 0 i /\\
       read (memory :> bytes(word_add buf (word (16 * i)),16 * (nb - i))) s =
       blocks_num inp i (nb - i)
     else
       read R1 s = word_add buf (word (16 * (nb - 1))) /\\
       read R4 s = ivec /\\
       read Q6 s = aes_cbc_encrypt ks iv inp (nb - 1) /\\
       read (memory :> bytes(buf,16 * (nb - 1))) s =
       blocks_num (aes_cbc_encrypt ks iv inp) 0 (nb - 1)"
   regs n (n - 6) (n - 5) (n - 4) (n - 3) (n - 2) (n - 1) n l l);;

(* The loop's first round and its exit, for AES-128 and the others. *)
let aes_hw_cbc_enc_pcs n = if n = 10 then (0x17c,0x1d8) else (0xac,0x148);;

(* The prologue, the XOR of iv into the first block, and its first round. *)
let AES_HW_CBC_ENC_ENTRY_TAC n =
  let l = n + 1 in
  let nsteps = if n = 10 then 29 else 34 in
  SUBGOAL_THEN `1 <= nb` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `nb <= 1` THEN
  REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; SUB_0; WORD_ADD_0; blocks_num;
              READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  W(fun (asl,_) ->
    let one = exists (fun (_,th) -> concl th = `nb <= 1`) asl in
    AES_HW_CBC_ARITH_REWRITE_TAC
     (if one then [`0 < nb <=> T`; `MIN 1 (nb - 1) = 0`; `1 < nb <=> F`]
      else [`0 < nb <=> T`; `MIN 1 (nb - 1) = 1`; `1 < nb <=> T`]) THEN
    AES_HW_CBC_START_TAC l THEN
    REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; ADD_CLAUSES] THEN
    AES_HW_CBC_HEAD_TAC one [EQF_INTRO(ASSUME `~(val (enc:int32) = 0)`); LE_0]
      nsteps THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[AARCH32_JOIN_HALVES]);;

(* A block, from its first round to the next one's or to the loop's exit:
   the SUBS of the bytes left, which zeroes R8 before the read-ahead of the
   last block so it rereads it, and the BHS on its carry. c is "more" when
   two or more blocks follow, "last2" for one, "last" for none. *)
let AES_HW_CBC_ENC_BODY_TAC n c =
  let l = n + 1 in
  let subs_step, nsteps = match n with 10 -> 3,23 | 12 -> 13,32 | _ -> 20,39 in
  let more = c <> "last" in
  let facts = match c with
      "more" -> [`i < nb <=> T`; `i + 1 < nb <=> T`; `(i + 1) + 1 < nb <=> T`;
                `MIN (i + 1) (nb - 1) = i + 1`;
                `MIN ((i + 1) + 1) (nb - 1) = (i + 1) + 1`]
    | "last2" -> [`i < nb <=> T`; `i + 1 < nb <=> T`; `(i + 1) + 1 < nb <=> F`;
                 `MIN (i + 1) (nb - 1) = i + 1`;
                 `MIN ((i + 1) + 1) (nb - 1) = i + 1`]
    | _ -> [`i < nb <=> T`; `i + 1 < nb <=> F`; `MIN (i + 1) (nb - 1) = i`;
            `nb - 1 = i`] in
  let flags = match c with
      "more" -> [`16 <= 16 * (nb - 1 - i) <=> T`; `16 * (nb - 1 - i) = 16 <=> F`]
    | "last2" -> [`16 <= 16 * (nb - 1 - i) <=> T`; `16 * (nb - 1 - i) = 16 <=> T`]
    | _ -> [`16 <= 16 * (nb - 1 - i) <=> F`; `16 * (nb - 1 - i) = 16 <=> F`] in
  let nowraps =
    `aarch32_nowrap (word_add buf (word (16 * i))) 16` ::
    (if more then [`aarch32_nowrap (word_add buf (word (16 * (i + 1)))) 16`] else []) in
  REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
  AES_HW_CBC_ARITH_REWRITE_TAC facts THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC]) nowraps THEN
  ENSURES_INIT_TAC "s0" THEN AES_HW_CBC_KEY_HALVES_TAC l THEN
  (* The next block, which the read-ahead loads, and the rest. *)
  (if more then
     SUBGOAL_THEN `nb - i = 1 + (nb - (i + 1))`
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     FIRST_X_ASSUM(fun th ->
       if can (term_match [`inp:num->int128`]
                 `read (memory :> bytes(a,16 * (1 + k))) s = blocks_num inp j (1 + k)`)
              (concl th)
       then ASSUME_TAC(REWRITE_RULE[WORD_ADD_ADD_WORD;
                                    ARITH_RULE `16 * i + 16 * 1 = 16 * (i + 1)`]
                         (CONJUNCT2(REWRITE_RULE[BLOCKS_APPEND] th)))
       else NO_TAC)
   else ALL_TAC) THEN
  AES_HW_CBC_NTH_BLOCK_TAC `0` THEN
  REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; ADD_CLAUSES] THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC (1--subs_step) THEN
  AES_HW_CBC_FACTS_THEN
    (AES_HW_CBC_VAL `val (word (16 * (nb - 1 - i)):int32) = 16 * (nb - 1 - i)` ::
     map AES_HW_CBC_ARITH flags)
    AARCH32_CMP_FLAGS_TAC THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC
    ((subs_step + 1)--(nsteps + (if more then 3 else 0))) THEN
  ENSURES_FINAL_STATE_TAC THEN
  (if more then
     GEN_REWRITE_TAC ONCE_DEPTH_CONV [BLOCKS_APPEND] THEN REWRITE_TAC[ADD_CLAUSES]
   else ALL_TAC) THEN
  ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN
  CONV_TAC(ONCE_DEPTH_CONV BLOCKS_EXPAND_CONV) THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); WORD_ADD_ADD_WORD] THEN
  ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN
  AES_HW_CBC_CIPHER_TAC l THEN REWRITE_TAC[AES_HW_CBC_AESE] THEN
  REPEAT CONJ_TAC THEN TRY AES_HW_CBC_ADDR_EQ_TAC THEN
  TRY(snd(AES_HW_CBC_SUB `T`));;

(* After the loop: the last block's store, then its store to ivec. *)
let AES_HW_CBC_ENC_EXIT_TAC =
  REWRITE_TAC[LT_REFL] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add buf (word (16 * (nb - 1)))) 16` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BLOCKS_JOIN THEN MAP_EVERY EXISTS_TAC [`nb - 1`; `1`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [CONV_TAC BLOCKS_EXPAND_CONV THEN
      REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); WORD_ADD_ADD_WORD] THEN
      ASM_REWRITE_TAC[AARCH32_JOIN_HALVES];
      ASM_ARITH_TAC];
    REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
    ASM_REWRITE_TAC[AARCH32_JOIN_HALVES]];;

(* For each block, the next one's XOR of iv or the last ciphertext block,
   then its rounds. *)
let AES_HW_CBC_ENC_CORE_TAC n =
  let pc1,pc2 = aes_hw_cbc_enc_pcs n in
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst AES_HW_CBC_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `nb = 0` THENL [AES_HW_CBC_NONE_TAC; ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `nb:num` (parse_term(Printf.sprintf "pc + %d" pc1))
    (parse_term(Printf.sprintf "pc + %d" pc2)) (aes_hw_cbc_enc_inv n) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    AES_HW_CBC_ENC_ENTRY_TAC n;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ABBREV_TAC `p = if i = 0 then iv else aes_cbc_encrypt ks iv inp (i - 1)` THEN
    SUBGOAL_THEN `aes_cbc_encrypt ks iv inp i = aesv8_encrypt ks (word_xor (inp i) p)`
      ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [AES_CBC_ENCRYPT] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `i + 2 < nb` THENL
     [AES_HW_CBC_ENC_BODY_TAC n "more";
      ASM_CASES_TAC `i + 2 = nb` THENL
       [AES_HW_CBC_ENC_BODY_TAC n "last2"; AES_HW_CBC_ENC_BODY_TAC n "last"]];
    AES_HW_CBC_ENC_EXIT_TAC];;

(* ------------------------------------------------------------------------- *)
(* Decryption: three blocks at a time, then one or two.                      *)
(* ------------------------------------------------------------------------- *)

(* From .Lcbc_dec_tail, with n rounds: the r blocks from block j at a, the
   first in Q1 and Q3 if there are two, the last in Q10 and Q11, and block
   j - 1 or iv in Q6. R2 is 16 (r - 3) as the SUBS counts it, and the CMN
   of it and 32 sets Z for one block. *)
let aes_hw_cbc_dec_tail_goal n =
  let l = n + 1 in
  parse_term(Printf.sprintf
  "!a r j key ks inp ivec iv pc.
     LENGTH ks = %d /\\ (r = 1 \\/ r = 2) /\\
     aarch32_nowrap a (16 * r) /\\ aarch32_nowrap key 244 /\\
     aarch32_nowrap ivec 16 /\\
     nonoverlapping (word pc,0x408) (a,16 * r) /\\
     nonoverlapping (word pc,0x408) (ivec,16) /\\
     nonoverlapping (key,244) (a,16 * r) /\\
     nonoverlapping (key,244) (ivec,16) /\\
     nonoverlapping (a,16 * r) (ivec,16)
     ==> ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) aes_hw_cbc_encrypt_mc /\\
           read PC s = word (pc + 0x340) /\\
           read R1 s = a /\\ read R2 s = word_sub (word (16 * r)) (word 48) /\\
           read R4 s = ivec /\\ read R6 s = word %d /\\
           read R7 s = word_add key (word 32) /\\
           (r = 2 ==> read Q1 s = inp j /\\ read Q3 s = inp j) /\\
           read Q10 s = inp (j + r - 1) /\\ read Q11 s = inp (j + r - 1) /\\
           read Q6 s = (if j = 0 then iv else inp (j - 1)) /\\
           read Q8 s = EL 0 ks /\\ read Q9 s = EL 1 ks /\\
           read Q12 s = EL %d ks /\\ read Q13 s = EL %d ks /\\
           read Q14 s = EL %d ks /\\ read Q15 s = EL %d ks /\\
           read Q7 s = EL %d ks /\\
           read (memory :> bytes(key,16 * %d)) s = blocks_num (\\i. EL i ks) 0 %d)
      (\\s. read PC s = word (pc + 0x400) /\\
           read (memory :> bytes(a,16 * r)) s =
           blocks_num (aes_cbc_decrypt ks iv inp) j r /\\
           read (memory :> bytes128 ivec) s = inp (j + r - 1))
      (MAYCHANGE [PC; R1; R6; R7] ,, MAYCHANGE [Q1; Q5; Q6; Q8; Q9; Q10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(a,16 * r)] ,,
       MAYCHANGE [memory :> bytes128 ivec] ,, MAYCHANGE [events])"
    l (n - 6) (n - 4) (n - 3) (n - 2) (n - 1) n l l);;

(* A stored block, from its halves: the routine XORs the last round key
   into the block before, then XORs in the last AESD. *)
let AES_HW_CBC_DEC_BLOCK_TAC l =
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); WORD_ADD_ADD_WORD;
              GSYM ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  ASM_REWRITE_TAC[AARCH32_JOIN_HALVES; aes_cbc_decrypt; ADD_EQ_0; ARITH_EQ; ADD_SUB;
                  ARITH_RULE `(x + 2) - 1 = x + 1`] THEN
  AES_HW_CBC_CIPHER_TAC l THEN
  (MATCH_ACCEPT_TAC(CONJUNCT1 AES_HW_CBC_XOR) ORELSE
   MATCH_ACCEPT_TAC(CONJUNCT2 AES_HW_CBC_XOR));;

(* (n - 6) / 2 passes of the tail's loop of 12 instructions, then 26 to the
   BEQ on one block, then 4 more for one block or 7 for two, each with the
   store to ivec. *)
let AES_HW_CBC_DEC_TAIL_TAC n =
  let l = n + 1 and passes = (n - 6) / 2 in
  let run k =
    ENSURES_INIT_TAC "s0" THEN AES_HW_CBC_KEY_HALVES_TAC l THEN
    AARCH32_STEPS_TAC AES_HW_CBC_EXEC (1--(12 * passes + k)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV BLOCKS_EXPAND_CONV) THEN
    REPEAT CONJ_TAC THEN AES_HW_CBC_DEC_BLOCK_TAC l in
  REWRITE_TAC[SOME_FLAGS; fst AES_HW_CBC_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    ASSUME_TAC STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)) THEN
  (* Numerals only in the precondition, so the postcondition keeps the
     16 * r that BLOCKS_EXPAND_CONV reads. *)
  CONV_TAC(RATOR_CONV(RATOR_CONV(RAND_CONV(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)))) THEN
  REWRITE_TAC[SUB_REFL; ADD_CLAUSES; ARITH_RULE `2 - 1 = 1`] THENL
   [run 30; run 33];;

(* The tail's theorem for r blocks from block j at a, from the state at
   .Lcbc_dec_tail, landing in state s. *)
let AES_HW_CBC_DEC_TAIL_STEP_TAC tail a r j s =
  let r2_eq = (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)
                (mk_comb(mk_comb(`word_sub:int32->int32->int32`,
                   mk_comb(`word:num->int32`,mk_binop `( * ):num->num->num` `16` r)),
                   `word 48:int32`)) in
  RULE_ASSUM_TAC(REWRITE_RULE[AARCH32_JOIN_HALVES]) THEN
  MP_TAC(REWRITE_RULE[ARITH_EQ; SUB_REFL; ADD_CLAUSES; ARITH_RULE `2 - 1 = 1`; r2_eq]
    (SPECL [a; r; j; `key:int32`; `ks:int128 list`; `inp:num->int128`;
            `ivec:int32`; `iv:int128`; `pc:num`] tail)) THEN
  REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) THEN
    TRY NONOVERLAPPING_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  AARCH32_BIGSTEP_TAC AES_HW_CBC_EXEC s;;

(* The prologue's decision of the direction: enc is 0. *)
let AES_HW_CBC_DEC_FLAGS = [LE_0; VAL_WORD_0];;

(* One block or two: the prologue, the decryption's load of the second
   block, or the first again, and the SUBS of 32 from 16 (nb - 1), whose
   borrow sends them to the tail. *)
let AES_HW_CBC_DEC_SHORT_TAC n tail =
  let l = n + 1 in
  ASM_CASES_TAC `nb <= 1` THEN
  W(fun (asl,_) ->
    let one = exists (fun (_,th) -> concl th = `nb <= 1`) asl in
    let r = if one then `1` else `2` in
    let r2 = if one then `word 4294967264:int32` else `word 4294967280:int32` in
    (if one then ALL_TAC else
     SUBGOAL_THEN `2 <= nb` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    AES_HW_CBC_START_TAC l THEN
    (if one then ALL_TAC else AES_HW_CBC_NTH_BLOCK_TAC `1`) THEN
    AES_HW_CBC_HEAD_TAC one AES_HW_CBC_DEC_FLAGS 21 THEN
    AARCH32_STEPS_TAC AES_HW_CBC_EXEC (22--23) THEN
    AES_HW_CBC_FACTS_THEN
     [AES_HW_CBC_VAL `val (word (16 * (nb - 1)):int32) = 16 * (nb - 1)`;
      AES_HW_CBC_ARITH `32 <= 16 * (nb - 1) <=> F`;
      AES_HW_CBC_ARITH `16 * (nb - 1) = 32 <=> F`]
     AARCH32_CMP_FLAGS_TAC THEN
    AARCH32_STEPS_TAC AES_HW_CBC_EXEC (24--28) THEN
    REPLACE_READ_TAC `R2` r2
      (MATCH_MP_TAC AES_HW_CBC_SUB_WRAP THEN ASM_ARITH_TAC) THEN
    (* With nb a numeral, the tail's theorem for its one or two blocks
       matches the state as it is. *)
    SUBGOAL_THEN (mk_eq(`nb:num`,r)) SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    AES_HW_CBC_DEC_TAIL_STEP_TAC tail `buf:int32` r `0` "s29" THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[ARITH_EQ; SUB_REFL; ARITH_RULE `2 - 1 = 1`] THEN
    ASM_REWRITE_TAC[]);;

(* At .Loop3x_cbc_dec and at its closing BHS, after i passes: the blocks
   before 3i done and the rest as they were, and blocks 3i to 3i + 2 in Q0
   to Q3, Q10, and Q11. R0 is past the next three, but at the last pass the
   loads reread the last three, which the MINs say. R2 is 16 (nb - 3 - 3i)
   as the SUBS counts it, below 0 after the last pass. *)
let aes_hw_cbc_dec_inv n =
  let l = n + 1 in
  parse_term(Printf.sprintf
  "\\i s.
     (read R0 s = word_add buf (word (16 * MIN (3 * i + 3) nb)) /\\
      read R1 s = word_add buf (word (16 * (3 * i))) /\\
      read R2 s = word_sub (word (16 * (nb - 3))) (word (48 * i)) /\\
      read R3 s = key /\\ read R4 s = ivec /\\
      read R5 s = word %d /\\ read R6 s = word %d /\\
      read R7 s = word_add key (word 32) /\\
      read Q0 s = inp (MIN (3 * i) (nb - 3)) /\\
      read Q2 s = inp (MIN (3 * i) (nb - 3)) /\\
      read Q1 s = inp (MIN (3 * i + 1) (nb - 2)) /\\
      read Q3 s = inp (MIN (3 * i + 1) (nb - 2)) /\\
      read Q10 s = inp (MIN (3 * i + 2) (nb - 1)) /\\
      read Q11 s = inp (MIN (3 * i + 2) (nb - 1)) /\\
      read Q6 s = (if 3 * i = 0 then iv else inp (3 * i - 1)) /\\
      read Q8 s = EL 0 ks /\\ read Q9 s = EL 1 ks /\\
      read Q12 s = EL %d ks /\\ read Q13 s = EL %d ks /\\
      read Q14 s = EL %d ks /\\ read Q15 s = EL %d ks /\\
      read Q7 s = EL %d ks /\\
      read (memory :> bytes(key,16 * %d)) s = blocks_num (\\j. EL j ks) 0 %d /\\
      read (memory :> bytes(buf,16 * (3 * i))) s =
      blocks_num (aes_cbc_decrypt ks iv inp) 0 (3 * i) /\\
      read (memory :> bytes(word_add buf (word (16 * (3 * i))),16 * (nb - 3 * i))) s =
      blocks_num inp (3 * i) (nb - 3 * i)) /\\
     (read CF s <=> 3 * i + 3 <= nb)"
   (n - 8) (n - 6) (n - 4) (n - 3) (n - 2) (n - 1) n l l);;

(* Three blocks or more: the prologue and the loads of the second and
   third blocks. *)
let AES_HW_CBC_DEC_ENTRY_TAC n =
  let l = n + 1 in
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUB_0; WORD_ADD_0; blocks_num;
              WORD_RULE `word_sub (x:int32) (word 0) = x`;
              READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  AES_HW_CBC_ARITH_REWRITE_TAC
   [`MIN 3 nb = 3`; `MIN 0 (nb - 3) = 0`; `MIN 1 (nb - 2) = 1`; `MIN 2 (nb - 1) = 2`] THEN
  REWRITE_TAC[ARITH_RULE `16 * 3 = 48`] THEN
  AES_HW_CBC_START_TAC l THEN
  AES_HW_CBC_NTH_BLOCK_TAC `1` THEN AES_HW_CBC_NTH_BLOCK_TAC `2` THEN
  AES_HW_CBC_HEAD_TAC false AES_HW_CBC_DEC_FLAGS 21 THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC (22--23) THEN
  AES_HW_CBC_FACTS_THEN
   [AES_HW_CBC_VAL `val (word (16 * (nb - 1)):int32) = 16 * (nb - 1)`;
    AES_HW_CBC_ARITH `32 <= 16 * (nb - 1) <=> T`;
    AES_HW_CBC_SUB `word_sub (word (16 * (nb - 1))) (word 32):int32 =
                    word (16 * (nb - 1) - 32)`;
    AES_HW_CBC_ARITH `16 * (nb - 1) - 32 = 16 * (nb - 3)`]
   (fun ths -> AARCH32_CMP_FLAGS_TAC ths THEN
               RULE_ASSUM_TAC(REWRITE_RULE[el 2 ths; el 3 ths])) THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC (24--33) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[AARCH32_JOIN_HALVES];;

(* The blocks of inp at buf + e for each (e,i), from the run of inp at
   buf + b, as halves. *)
let AES_HW_CBC_LOADS_TAC (eis:(term*term) list) =
  FIRST_ASSUM(fun th ->
    if can (term_match [`inp:num->int128`]
              `read (memory :> bytes(word_add buf (word b),16 * n)) s = blocks_num inp j n`)
           (concl th)
    then MAP_EVERY (fun (e,i) ->
           let b = rand(rand(lhand(rand(rand(lhand(lhand(concl th))))))) in
           let j = lhand(rand(concl th)) and m = rand(rand(concl th)) in
           let k = mk_comb(mk_comb(`(-):num->num->num`,i),j) in
           MP_TAC(SPECL [`buf:int32`; b; m; `inp:num->int128`; j;
                         `s0:aarch32state`; k; e; i] AES_HW_CBC_READ_BLOCK) THEN
           ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
           DISCH_THEN(STRIP_ASSUME_TAC o AES_HW_CBC_ADDR_RULE o
                      MATCH_MP READ_BYTES128_HALVES)) eis
    else NO_TAC);;

(* A pass: (n - 6) / 2 passes of the inner loop of 16 instructions, then 56
   to the BHS, with this pass's three blocks stored and the next three
   loaded. On the last pass the SUBS of 48 borrows, and the MOVLO and ADD
   back R0 up so the loads reread the last three blocks. *)
let AES_HW_CBC_DEC_BODY_TAC n last =
  let l = n + 1 and p = 16 * ((n - 6) / 2) in
  let x = `16 * (nb - 3) - 48 * i` in
  let facts =
    [`MIN (3 * i + 3) nb = 3 * i + 3`; `MIN (3 * i) (nb - 3) = 3 * i`;
     `MIN (3 * i + 1) (nb - 2) = 3 * i + 1`; `MIN (3 * i + 2) (nb - 1) = 3 * i + 2`;
     `3 * i + 3 = 0 <=> F`; `(3 * i + 3) - 1 = 3 * i + 2`] @
    (if last then
      [`MIN ((3 * i + 3) + 3) nb = nb`; `MIN (3 * i + 3) (nb - 3) = nb - 3`;
       `MIN ((3 * i + 3) + 1) (nb - 2) = nb - 2`;
       `MIN ((3 * i + 3) + 2) (nb - 1) = nb - 1`]
     else
      [`MIN ((3 * i + 3) + 3) nb = 3 * i + 6`; `MIN (3 * i + 3) (nb - 3) = 3 * i + 3`;
       `MIN ((3 * i + 3) + 1) (nb - 2) = 3 * i + 4`;
       `MIN ((3 * i + 3) + 2) (nb - 1) = 3 * i + 5`]) in
  let loads =
    if last then
      [`16 * (nb - 3)`,`nb - 3`; `16 * (nb - 3) + 16`,`nb - 2`;
       `16 * (nb - 3) + 32`,`nb - 1`]
    else
      [`16 * (3 * i + 3)`,`3 * i + 3`; `16 * (3 * i + 3) + 16`,`3 * i + 4`;
       `16 * (3 * i + 3) + 32`,`3 * i + 5`] in
  let nowraps =
    [`aarch32_nowrap (word_add buf (word (16 * (3 * i)))) 48`;
     `aarch32_nowrap (word_add buf (word (16 * (3 * i) + 16))) 32`;
     `aarch32_nowrap (word_add buf (word (16 * (3 * i) + 32))) 16`] @
    map (fun (e,_) -> mk_comb(mk_comb(`aarch32_nowrap`,
                        mk_comb(mk_comb(`word_add:int32->int32->int32`,`buf:int32`),
                                mk_comb(`word:num->int32`,e))),`16`)) loads in
  SUBGOAL_THEN `3 * i + 3 <= nb` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  (if last then
     SUBGOAL_THEN `nb < 3 * i + 6` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]
   else ALL_TAC) THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC]) nowraps THEN
  REWRITE_TAC[ARITH_RULE `3 * (i + 1) = 3 * i + 3`] THEN
  AES_HW_CBC_ARITH_REWRITE_TAC facts THEN
  SUBGOAL_THEN (mk_eq(`word_sub (word (16 * (nb - 3))) (word (48 * i)):int32`,
                      mk_comb(`word:num->int32`,x))) SUBST1_TAC THENL
   [snd(AES_HW_CBC_SUB `T`); ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN AES_HW_CBC_KEY_HALVES_TAC l THEN
  AES_HW_CBC_LOADS_TAC loads THEN
  (* The input blocks after this pass's three, which its stores leave as
     they are. *)
  SUBGOAL_THEN `nb - 3 * i = 3 + (nb - (3 * i + 3))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if can (term_match [`inp:num->int128`]
              `read (memory :> bytes(a,16 * (3 + k))) s = blocks_num inp j (3 + k)`)
           (concl th)
    then ASSUME_TAC(REWRITE_RULE[WORD_ADD_ADD_WORD;
                                 ARITH_RULE `16 * (3 * i) + 16 * 3 = 16 * (3 * i + 3)`]
                      (CONJUNCT2(REWRITE_RULE[BLOCKS_APPEND] th)))
    else NO_TAC) THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC (1--(p + 8)) THEN
  AES_HW_CBC_FACTS_THEN
   [AES_HW_CBC_VAL (mk_eq(mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,x)),x));
    AES_HW_CBC_ARITH (mk_eq(mk_binop `(<=):num->num->bool` `48` x,
                            if last then `F` else `T`))]
   AARCH32_CMP_FLAGS_TAC THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC ((p + 9)--(p + 18)) THEN
  (if last then
     REPLACE_READ_TAC `R0` `word_add buf (word (16 * (nb - 3))):int32`
       (MATCH_MP_TAC AES_HW_CBC_BACKUP THEN ASM_ARITH_TAC)
   else ALL_TAC) THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC ((p + 19)--(p + 56)) THEN
  ENSURES_FINAL_STATE_TAC THEN
  GEN_REWRITE_TAC ONCE_DEPTH_CONV [BLOCKS_APPEND] THEN REWRITE_TAC[ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN
  CONV_TAC(ONCE_DEPTH_CONV BLOCKS_EXPAND_CONV) THEN
  REPEAT CONJ_TAC THEN
  TRY(AES_HW_CBC_DEC_BLOCK_TAC l) THEN
  TRY AES_HW_CBC_ADDR_EQ_TAC THEN
  TRY(MATCH_MP_TAC AES_HW_CBC_SUB_EQ THEN ASM_ARITH_TAC) THEN
  ASM_ARITH_TAC;;

(* After the loop, nb - 3m blocks are left: none, so the BEQ goes to the
   store of the last ciphertext block to ivec, or one or two, for the
   tail. *)
let AES_HW_CBC_DEC_EXIT_TAC tail r =
  let others th = RULE_ASSUM_TAC(fun a ->
    if concl a = concl th then a else REWRITE_RULE[th] a) in
  let r2 = match r with
      0 -> `word 4294967248:int32` | 1 -> `word 4294967264:int32`
    | _ -> `word 4294967280:int32` in
  let facts = match r with
      0 -> []
    | 1 -> [`MIN (3 * m + 2) (nb - 1) = 3 * m`]
    | _ -> [`MIN (3 * m + 1) (nb - 2) = 3 * m`; `MIN (3 * m + 2) (nb - 1) = 3 * m + 1`] in
  SUBGOAL_THEN (mk_eq(`word_sub (word (16 * (nb - 3))) (word (48 * m)):int32`, r2))
    SUBST1_TAC THENL [MATCH_MP_TAC AES_HW_CBC_SUB_WRAP THEN ASM_ARITH_TAC; ALL_TAC] THEN
  AES_HW_CBC_ARITH_REWRITE_TAC facts THEN
  ENSURES_INIT_TAC "s0" THEN others (ASSUME `~(3 * m + 3 <= nb)`) THEN
  AARCH32_STEPS_TAC AES_HW_CBC_EXEC (1--4) THEN
  if r = 0 then
    ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN `nb = 3 * m` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
    ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN
    AES_HW_CBC_ARITH_REWRITE_TAC [`3 * m = 0 <=> F`]
  else
    let rt = mk_small_numeral r in
    AES_HW_CBC_DEC_TAIL_STEP_TAC tail `word_add buf (word (16 * (3 * m))):int32`
      rt `3 * m` "s5" THEN
    ENSURES_FINAL_STATE_TAC THEN
    AES_HW_CBC_ARITH_REWRITE_TAC
      [if r = 1 then `nb - 1 = 3 * m` else `nb - 1 = 3 * m + 1`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BLOCKS_JOIN THEN MAP_EVERY EXISTS_TAC [`3 * m`; rt] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;;

(* Two blocks or fewer go straight to the tail; otherwise nb DIV 3 passes
   of the loop, then the tail for what's left, if anything. *)
let AES_HW_CBC_DEC_CORE_TAC n tail =
  let others th = RULE_ASSUM_TAC(fun a ->
    if concl a = concl th then a else REWRITE_RULE[th] a) in
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst AES_HW_CBC_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `nb = 0` THENL [AES_HW_CBC_NONE_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= nb` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `nb <= 2` THENL [AES_HW_CBC_DEC_SHORT_TAC n tail; ALL_TAC] THEN
  SUBGOAL_THEN `3 <= nb` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?m. 3 * m <= nb /\ nb < 3 * m + 3` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `nb DIV 3` THEN
    MP_TAC(SPECL [`nb:num`; `3`] DIVISION) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_WHILE_PUP_TAC `m:num` `pc + 0x210` `pc + 0x330` (aes_hw_cbc_dec_inv n) THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    AES_HW_CBC_DEC_ENTRY_TAC n;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_CASES_TAC `3 * i + 6 <= nb` THENL
     [AES_HW_CBC_DEC_BODY_TAC n false; AES_HW_CBC_DEC_BODY_TAC n true];
    (* Back to the loop while three blocks are left. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `3 * i + 3 <= nb` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN others (ASSUME `3 * i + 3 <= nb`) THEN
    AARCH32_STEPS_TAC AES_HW_CBC_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(3 * m + 3 <= nb)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `nb - 3 * m = 0 \/ nb - 3 * m = 1 \/ nb - 3 * m = 2`
      (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
     [ASM_ARITH_TAC;
      AES_HW_CBC_DEC_EXIT_TAC tail 0;
      AES_HW_CBC_DEC_EXIT_TAC tail 1;
      AES_HW_CBC_DEC_EXIT_TAC tail 2]];;

(* ------------------------------------------------------------------------- *)
(* The routine.                                                              *)
(* ------------------------------------------------------------------------- *)

(* What differs between the directions: the variable enc and its
   hypothesis, the sixth argument, which is enc or 0, the blocks the
   routine writes, and the block it leaves at ivec. *)
let aes_hw_cbc_dir enc =
  if enc then
    "enc ", "~(val (enc:int32) = 0) /\\", "enc", "aes_cbc_encrypt ks iv inp",
    "aes_cbc_encrypt ks iv inp (nb - 1)"
  else "", "", "word 0", "aes_cbc_decrypt ks iv inp", "inp (nb - 1)";;

(* From after the prologue to the epilogue, with n rounds, in place, with
   R12 the caller's stack pointer, where the fifth and sixth arguments,
   ivec and enc, are: the nb blocks at buf become their CBC encryption or
   decryption from the 16 bytes at ivec, which become the last ciphertext
   block. *)
let aes_hw_cbc_core_goal enc n =
  let l = n + 1 in
  let v,h,e,f,last = aes_hw_cbc_dir enc in
  parse_term(Printf.sprintf
  "!buf nb key ks inp ivec iv %spc stackpointer.
     LENGTH ks = %d /\\ 16 * nb < 2 EXP 32 /\\ aligned 4 stackpointer /\\ %s
     aarch32_nowrap buf (16 * nb) /\\ aarch32_nowrap key 244 /\\
     aarch32_nowrap ivec 16 /\\
     aarch32_nowrap (word_add stackpointer (word 88)) 8 /\\
     nonoverlapping (word pc,0x408) (buf,16 * nb) /\\
     nonoverlapping (word pc,0x408) (ivec,16) /\\
     nonoverlapping (key,244) (buf,16 * nb) /\\
     nonoverlapping (key,244) (ivec,16) /\\
     nonoverlapping (buf,16 * nb) (ivec,16)
     ==> ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) aes_hw_cbc_encrypt_mc /\\
           read PC s = word (pc + 0xc) /\\
           read SP s = stackpointer /\\
           C_ARGUMENTS [buf; buf; word (16 * nb); key] s /\\
           read R12 s = word_add stackpointer (word 88) /\\
           read (memory :> bytes32 (word_add stackpointer (word 88))) s = ivec /\\
           read (memory :> bytes32 (word_add stackpointer (word 92))) s = %s /\\
           read (memory :> bytes128 ivec) s = iv /\\
           read (memory :> bytes32 (word_add key (word 240))) s = word %d /\\
           read (memory :> bytes(key,16 * %d)) s = blocks_num (\\j. EL j ks) 0 %d /\\
           read (memory :> bytes(buf,16 * nb)) s = blocks_num inp 0 nb)
      (\\s. read PC s = word (pc + 0x400) /\\
           read (memory :> bytes(buf,16 * nb)) s = blocks_num (%s) 0 nb /\\
           read (memory :> bytes128 ivec) s = (if nb = 0 then iv else %s))
      (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R12; LR] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [memory :> bytes128 ivec] ,, MAYCHANGE [events])"
   v l h e n l l f last);;

(* AES-128, AES-192, and AES-256, each way. *)
let AES_HW_CBC_ENCRYPT_CORES =
  map (fun n -> n + 1, prove(aes_hw_cbc_core_goal true n, AES_HW_CBC_ENC_CORE_TAC n))
      [10; 12; 14];;

let AES_HW_CBC_DECRYPT_CORES =
  map (fun n ->
         let tail = prove(aes_hw_cbc_dec_tail_goal n, AES_HW_CBC_DEC_TAIL_TAC n) in
         n + 1, prove(aes_hw_cbc_core_goal false n, AES_HW_CBC_DEC_CORE_TAC n tail))
      [10; 12; 14];;

(* The cores for any of the three lengths, stating the buffer's and the
   schedule's blocks one by one. *)
let aes_hw_cbc_core_correct_goal enc =
  let v,h,e,f,last = aes_hw_cbc_dir enc in
  parse_term(Printf.sprintf
  "!buf nb key ks inp ivec iv %spc stackpointer.
     (LENGTH ks = 11 \\/ LENGTH ks = 13 \\/ LENGTH ks = 15) /\\
     16 * nb < 2 EXP 32 /\\ aligned 4 stackpointer /\\ %s
     aarch32_nowrap buf (16 * nb) /\\ aarch32_nowrap key 244 /\\
     aarch32_nowrap ivec 16 /\\
     aarch32_nowrap (word_add stackpointer (word 88)) 8 /\\
     nonoverlapping (word pc,0x408) (buf,16 * nb) /\\
     nonoverlapping (word pc,0x408) (ivec,16) /\\
     nonoverlapping (key,244) (buf,16 * nb) /\\
     nonoverlapping (key,244) (ivec,16) /\\
     nonoverlapping (buf,16 * nb) (ivec,16)
     ==> ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) aes_hw_cbc_encrypt_mc /\\
           read PC s = word (pc + 0xc) /\\
           read SP s = stackpointer /\\
           C_ARGUMENTS [buf; buf; word (16 * nb); key] s /\\
           read R12 s = word_add stackpointer (word 88) /\\
           read (memory :> bytes32 (word_add stackpointer (word 88))) s = ivec /\\
           read (memory :> bytes32 (word_add stackpointer (word 92))) s = %s /\\
           read (memory :> bytes128 ivec) s = iv /\\
           read (memory :> bytes32 (word_add key (word 240))) s =
           word (LENGTH ks - 1) /\\
           (!j. j < LENGTH ks
                ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                    EL j ks) /\\
           (!i. i < nb
                ==> read (memory :> bytes128 (word_add buf (word(16 * i)))) s =
                    inp i))
      (\\s. read PC s = word (pc + 0x400) /\\
           (!i. i < nb
                ==> read (memory :> bytes128 (word_add buf (word(16 * i)))) s =
                    %s i) /\\
           read (memory :> bytes128 ivec) s = (if nb = 0 then iv else %s))
      (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R12; LR] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [memory :> bytes128 ivec] ,, MAYCHANGE [events])"
   v h e f last);;

let AES_HW_CBC_CORE_CORRECT_TAC cores =
  REWRITE_TAC[READ_BLOCKS_0; ETA_AX] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)
                             STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(fun th ->
    if not (is_eq(concl th) && lhand(concl th) = `LENGTH(ks:int128 list)`)
    then failwith "" else
    let l = dest_small_numeral(rand(concl th)) in
    REWRITE_TAC[th] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
    MP_TAC(SPEC_ALL(assoc l cores)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

let AES_HW_CBC_ENCRYPT_CORE_CORRECT = prove
 (aes_hw_cbc_core_correct_goal true,
  AES_HW_CBC_CORE_CORRECT_TAC AES_HW_CBC_ENCRYPT_CORES);;

let AES_HW_CBC_DECRYPT_CORE_CORRECT = prove
 (aes_hw_cbc_core_correct_goal false,
  AES_HW_CBC_CORE_CORRECT_TAC AES_HW_CBC_DECRYPT_CORES);;

(* From entry to return: the prologue's MOV of SP to R12, which addresses
   the fifth and sixth arguments, ivec and enc, and its push of R4-R8 and
   LR and VPUSH of D8-D15 into the 88 bytes below SP, and the epilogue's
   pops. In place, as rind calls it: the nb blocks at buf become their CBC
   encryption (enc nonzero) under the round keys ks that
   aes_hw_set_encrypt_key writes, or their decryption (enc 0) under the
   ones aes_hw_set_decrypt_key writes, from the 16 bytes at ivec, which
   become the last ciphertext block. *)
let aes_hw_cbc_subroutine_goal enc lengths =
  let v,h,e,f,last = aes_hw_cbc_dir enc in
  parse_term(Printf.sprintf
  "!buf nb key ks inp ivec iv %spc stackpointer returnaddress.
     %s /\\ 16 * nb < 2 EXP 32 /\\ %s
     aarch32_nowrap buf (16 * nb) /\\ aarch32_nowrap key 244 /\\
     aarch32_nowrap ivec 16 /\\
     nonoverlapping (word pc,0x408) (buf,16 * nb) /\\
     nonoverlapping (word pc,0x408) (ivec,16) /\\
     nonoverlapping (key,244) (buf,16 * nb) /\\
     nonoverlapping (key,244) (ivec,16) /\\
     nonoverlapping (buf,16 * nb) (ivec,16) /\\
     aarch32_bx_target returnaddress /\\ aligned 4 stackpointer /\\
     aarch32_nowrap stackpointer 8 /\\
     aarch32_nowrap (word_sub stackpointer (word 88)) 88 /\\
     ALL (nonoverlapping (word_sub stackpointer (word 88),88))
         [word pc,0x408; key,244; buf,16 * nb; ivec,16; stackpointer,8]
     ==> ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) aes_hw_cbc_encrypt_mc /\\
           read PC s = word pc /\\
           read SP s = stackpointer /\\
           read LR s = returnaddress /\\
           C_ARGUMENTS [buf; buf; word (16 * nb); key] s /\\
           read (memory :> bytes32 stackpointer) s = ivec /\\
           read (memory :> bytes32 (word_add stackpointer (word 4))) s = %s /\\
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
                    %s i) /\\
           read (memory :> bytes128 ivec) s = (if nb = 0 then iv else %s))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [memory :> bytes128 ivec] ,,
       MAYCHANGE [memory :> bytes(word_sub stackpointer (word 88),88)])"
   v lengths h e f last);;

(* One length at a time, so the pushes keep the round keys: the bound on
   their region that this gives is arithmetic, which a disjunction isn't. *)
let AES_HW_CBC_SUBROUTINES enc core =
  map (fun l ->
    l, prove
     (aes_hw_cbc_subroutine_goal enc (Printf.sprintf "LENGTH ks = %d" l),
      REWRITE_TAC[fst AES_HW_CBC_EXEC; READ_BLOCKS_0; ETA_AX] THEN
      AARCH32_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(3,2)
        ~qreglist:`[Q4; Q5; Q6; Q7]` AES_HW_CBC_EXEC
        (REWRITE_RULE[fst AES_HW_CBC_EXEC; READ_BLOCKS_0; ETA_AX] core)
        `[R4; R5; R6; R7; R8]` 88))
    [11; 13; 15];;

let AES_HW_CBC_SUBROUTINE_TAC subroutines =
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)
                             ASSUME_TAC) THEN
  FIRST_ASSUM(fun th ->
    if not (is_eq(concl th) && lhand(concl th) = `LENGTH(ks:int128 list)`)
    then failwith "" else
    MATCH_MP_TAC(assoc (dest_small_numeral(rand(concl th))) subroutines) THEN
    ASM_REWRITE_TAC[]);;

let AES_HW_CBC_ENCRYPT_SUBROUTINE_CORRECT = prove
 (aes_hw_cbc_subroutine_goal true
    "(LENGTH ks = 11 \\/ LENGTH ks = 13 \\/ LENGTH ks = 15)",
  AES_HW_CBC_SUBROUTINE_TAC
    (AES_HW_CBC_SUBROUTINES true AES_HW_CBC_ENCRYPT_CORE_CORRECT));;

let AES_HW_CBC_DECRYPT_SUBROUTINE_CORRECT = prove
 (aes_hw_cbc_subroutine_goal false
    "(LENGTH ks = 11 \\/ LENGTH ks = 13 \\/ LENGTH ks = 15)",
  AES_HW_CBC_SUBROUTINE_TAC
    (AES_HW_CBC_SUBROUTINES false AES_HW_CBC_DECRYPT_CORE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* The trace.                                                                *)
(* ------------------------------------------------------------------------- *)

let AES_HW_CBC_TRACE_STEPS_TAC = AARCH32_TRACE_STEPS_TAC AES_HW_CBC_EXEC;;

let AES_HW_CBC_VAL_EQ = prove
 (`!(x:int32) k. val x = k ==> x = word k`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[WORD_VAL]);;

(* Encryption's block, from its first round to its BHS, with the read-ahead
   of the block at a, R2 = x bytes left before the SUBS, and R8 = d the
   step to the next block, which the MOVEQ zeroes for the last: the trace is
   a function of a, x, d, key, and pc. *)
let aes_hw_cbc_enc_pass_goal n =
  let pc1,pc2 = aes_hw_cbc_enc_pcs n in
  let regs = aes_hw_cbc_enc_regs n in
  parse_term(Printf.sprintf
  "!a x d key pc.
     aarch32_nowrap a 16 /\\ aarch32_nowrap key 244
     ==> ?delta. !e. ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) aes_hw_cbc_encrypt_mc /\\
           read PC s = word (pc + %d) /\\
           read R0 s = a /\\ read R2 s = x /\\ read R8 s = d /\\ %s
           read events s = e)
      (\\s. read PC s = word (pc + %d) /\\
           read R0 s = word_add a (if val x = 16 then word 0 else d) /\\
           read R2 s = word_sub x (word 16) /\\ (read CF s <=> 16 <= val x) /\\
           read R8 s = (if val x = 16 then word 0 else d) /\\ %s
           read events s = APPEND delta e /\\
           memaccess_inbounds delta [a,16; key,244] [])
      (MAYCHANGE [PC; R0; R2; R8] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                  Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
   pc1 regs (pc2 - 4) regs);;

(* The SUBS, of which the MOVEQ reads Z, is the routine's 3rd, 13th, or
   20th instruction from the first round; the BHS follows the pass's 22nd,
   31st, or 38th. With val x = 16 the step already evaluates the carry to
   &0 = &(val(word_sub x (word 16))), which the compare lemma no longer
   matches, so the last block proves it from x = word 16. *)
let AES_HW_CBC_ENC_PASS_TAC n =
  let nsteps,subs = match n with 10 -> 22,3 | 12 -> 31,13 | _ -> 38,20 in
  let case eq =
    SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    AES_HW_CBC_TRACE_STEPS_TAC (1--subs) THEN
    AARCH32_CMP_FLAGS_TAC [eq] THEN
    AES_HW_CBC_TRACE_STEPS_TAC ((subs + 1)--nsteps) THEN
    ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
    ASM_REWRITE_TAC[WORD_ADD_0] THEN
    TRY(CONJ_TAC THENL
     [(fun g -> SUBST1_TAC(MATCH_MP AES_HW_CBC_VAL_EQ eq) g) THEN
      CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV ORELSEC
                          INT_RED_CONV)) THEN NO_TAC;
      ALL_TAC]) THEN
    CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  REWRITE_TAC[SOME_FLAGS; fst AES_HW_CBC_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `val (x:int32) = 16` THEN ASM_REWRITE_TAC[] THENL
   [case (ASSUME `val (x:int32) = 16`);
    case (ASSUME `~(val (x:int32) = 16)`)];;

let AES_HW_CBC_ENC_PASSES_SAFE =
  map (fun n -> n, REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
                     (prove(aes_hw_cbc_enc_pass_goal n, AES_HW_CBC_ENC_PASS_TAC n)))
      [10; 12; 14];;

(* Block i's events, the newest first: while blocks remain, the store of
   block i at the loop's head, after the BHS back to it; at the last, the
   BHS that falls through. *)
let aes_hw_cbc_enc_block_events = new_definition
 `aes_hw_cbc_enc_block_events (g:num->aarch32_uarch_event list) nb (buf:int32)
                              pc bhs back next i =
    APPEND (if i + 1 < nb
            then [EventStore (word_add buf (word (16 * i)),16);
                  EventJump (word (pc + bhs):int32,word (pc + back))]
            else [EventJump (word (pc + bhs):int32,word (pc + next))])
           (g i)`;;

(* The loop over the nb blocks at buf, from the first block's first round
   to its exit: the trace is a function of nb, buf, key, and pc. *)
let aes_hw_cbc_enc_loop_goal n =
  let pc1,pc2 = aes_hw_cbc_enc_pcs n in
  let regs = aes_hw_cbc_enc_regs n in
  parse_term(Printf.sprintf
  "!nb buf key pc.
     1 <= nb /\\ 16 * nb < 2 EXP 32 /\\
     aarch32_nowrap buf (16 * nb) /\\ aarch32_nowrap key 244 /\\
     nonoverlapping (word pc,0x408) (buf,16 * nb)
     ==> ?delta. !e. ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) aes_hw_cbc_encrypt_mc /\\
           read PC s = word (pc + %d) /\\
           read R0 s = word_add buf (word (16 * MIN 1 (nb - 1))) /\\
           read R1 s = buf /\\ read R2 s = word (16 * (nb - 1)) /\\
           read R8 s = word (if 1 < nb then 16 else 0) /\\ %s
           read events s = e)
      (\\s. read PC s = word (pc + %d) /\\
           read R1 s = word_add buf (word (16 * (nb - 1))) /\\
           read events s = APPEND delta e /\\
           memaccess_inbounds delta [buf,16 * nb; key,244] [buf,16 * nb])
      (MAYCHANGE [PC; R0; R1; R2; R8] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                  Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [events])"
   pc1 regs pc2);;

(* Block i, to the next block's first round or the loop's exit. c is "more"
   when two or more blocks follow, "last2" for one, "last" for none, as in
   AES_HW_CBC_ENC_BODY_TAC. *)
let AES_HW_CBC_ENC_LOOP_BODY_TAC c =
  let more = c <> "last" in
  let facts = match c with
      "more" -> [`i < nb <=> T`; `MIN i (nb - 1) = i`; `MIN (i + 1) (nb - 1) = i + 1`;
                `MIN ((i + 1) + 1) (nb - 1) = (i + 1) + 1`;
                `i + 1 < nb <=> T`; `(i + 1) + 1 < nb <=> T`;
                `16 * (nb - 1 - i) = 16 <=> F`; `16 <= 16 * (nb - 1 - i) <=> T`]
    | "last2" -> [`i < nb <=> T`; `MIN i (nb - 1) = i`; `MIN (i + 1) (nb - 1) = i + 1`;
                 `MIN ((i + 1) + 1) (nb - 1) = i + 1`;
                 `i + 1 < nb <=> T`; `(i + 1) + 1 < nb <=> F`;
                 `16 * (nb - 1 - i) = 16 <=> T`; `16 <= 16 * (nb - 1 - i) <=> T`]
    | _ -> [`i < nb <=> T`; `MIN i (nb - 1) = i`; `MIN (i + 1) (nb - 1) = i`;
            `MIN ((i + 1) + 1) (nb - 1) = i`;
            `i + 1 < nb <=> F`; `(i + 1) + 1 < nb <=> F`;
            `16 * (nb - 1 - i) = 16 <=> F`; `16 <= 16 * (nb - 1 - i) <=> F`] in
  let a = if more then `word_add buf (word (16 * (i + 1))):int32`
          else `word_add buf (word (16 * i)):int32` in
  let d = if more then `word 16:int32` else `word 0:int32` in
  AES_HW_CBC_FACTS_THEN (map AES_HW_CBC_ARITH facts)
    (fun ths -> REWRITE_TAC ths THEN MAP_EVERY ASSUME_TAC ths) THEN
  SUBGOAL_THEN `val (word (16 * (nb - 1 - i)):int32) = 16 * (nb - 1 - i)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC])
   (`aarch32_nowrap (word_add buf (word (16 * i)):int32) 16` ::
    (if more then [`aarch32_nowrap (word_add buf (word (16 * (i + 1))):int32) 16`]
     else [])) THEN
  REMOVE_THEN "pass" (MP_TAC o SPECL
    [a; `word (16 * (nb - 1 - i)):int32`; d; `key:int32`; `pc:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `read events s0`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS; fst AES_HW_CBC_EXEC] THEN
  AARCH32_BIGSTEP_TAC AES_HW_CBC_EXEC "s1" THEN
  AES_HW_CBC_TRACE_STEPS_TAC (if more then 2--5 else [2]) THEN
  AARCH32_MEMACCESS_WEAKEN_TAC
    (list_mk_comb(`memaccess_inbounds:aarch32_uarch_event list->(int32#num)list->(int32#num)list->bool`,
       [list_mk_comb(`f:int32->int32->int32->int32->num->aarch32_uarch_event list`,
                     [a; `word (16 * (nb - 1 - i)):int32`; d; `key:int32`; `pc:num`]);
        `[buf:int32,16 * nb; key:int32,244]`; `[buf:int32,16 * nb]`])) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ENUMERATEL_ADD1; aes_hw_cbc_enc_block_events; APPEND; BETA_THM;
                  GSYM APPEND_ASSOC; WORD_ADD_0] THEN
  REPEAT CONJ_TAC THEN
  FIRST [AARCH32_LOOP_MEMACCESS_TAC THEN NO_TAC;
         AES_HW_CBC_ADDR_EQ_TAC;
         snd(AES_HW_CBC_SUB `T`)];;

let AES_HW_CBC_ENC_LOOP_TAC n pass =
  let pc1,pc2 = aes_hw_cbc_enc_pcs n in
  let regs = aes_hw_cbc_enc_regs n in
  let tr = parse_term(Printf.sprintf
    "aes_hw_cbc_enc_block_events
       (\\i. (f:int32->int32->int32->int32->num->aarch32_uarch_event list)
               (word_add buf (word (16 * MIN (i + 1) (nb - 1))))
               (word (16 * (nb - 1 - i))) (word (if i + 1 < nb then 16 else 0))
               key pc)
       nb buf pc %d %d %d" (pc2 - 4) (pc1 - 12) pc2) in
  let inv = vsubst [tr,`tr:num->aarch32_uarch_event list`] (parse_term(Printf.sprintf
    "\\i s. read R0 s = word_add buf (word (16 * MIN (i + 1) (nb - 1))) /\\
          read R1 s = word_add buf (word (16 * MIN i (nb - 1))) /\\
          (i < nb ==> read R2 s = word (16 * (nb - 1 - i))) /\\
          read R8 s = word (if i + 1 < nb then 16 else 0) /\\ %s
          read events s = APPEND (ENUMERATEL i tr) e /\\
          memaccess_inbounds (ENUMERATEL i tr) [buf,16 * nb; key,244] [buf,16 * nb]"
    regs)) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC pass THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int32->int32->int32->int32->num->aarch32_uarch_event list`
    (LABEL_TAC "pass")) THEN
  EXISTS_TAC (list_mk_icomb "ENUMERATEL" [`nb:num`; tr]) THEN GEN_TAC THEN
  REWRITE_TAC[SOME_FLAGS; fst AES_HW_CBC_EXEC] THEN
  ENSURES_WHILE_UP2_TAC `nb:num` (parse_term(Printf.sprintf "pc + %d" pc1))
    (parse_term(Printf.sprintf "pc + %d" pc2)) inv THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUB_0; WORD_ADD_0; ENUMERATEL; APPEND;
                    ARITH_RULE `MIN 0 n = 0`] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `i + 2 < nb` THENL
     [AES_HW_CBC_ENC_LOOP_BODY_TAC "more";
      ASM_CASES_TAC `i + 2 = nb` THENL
       [AES_HW_CBC_ENC_LOOP_BODY_TAC "last2"; AES_HW_CBC_ENC_LOOP_BODY_TAC "last"]];

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN `MIN nb (nb - 1) = nb - 1`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[]];;

let AES_HW_CBC_ENC_LOOPS_SAFE =
  map (fun n -> n, REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
                     (prove(aes_hw_cbc_enc_loop_goal n,
                            AES_HW_CBC_ENC_LOOP_TAC n (assoc n AES_HW_CBC_ENC_PASSES_SAFE))))
      [10; 12; 14];;

(* Decryption's tail, from .Lcbc_dec_tail, for the r blocks at a: the
   trace is a function of n, r, a, key, ivec, and pc. *)
let AES_HW_CBC_DEC_TAIL_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n r a key ivec pc.
     (n = 10 \/ n = 12 \/ n = 14) /\ (r = 1 \/ r = 2) /\
     aarch32_nowrap a (16 * r) /\ aarch32_nowrap key 244 /\
     aarch32_nowrap ivec 16 /\
     nonoverlapping (word pc,0x408) (a,16 * r) /\
     nonoverlapping (word pc,0x408) (ivec,16)
     ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) aes_hw_cbc_encrypt_mc /\
           read PC s = word (pc + 0x340) /\
           read R1 s = a /\ read R2 s = word_sub (word (16 * r)) (word 48) /\
           read R4 s = ivec /\ read R6 s = word (n - 6) /\
           read R7 s = word_add key (word 32) /\
           read events s = e)
      (\s. read PC s = word (pc + 0x400) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [key,244] [a,16 * r; ivec,16])
      (MAYCHANGE [PC; R1; R6; R7] ,, MAYCHANGE [Q1; Q5; Q6; Q8; Q9; Q10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(a,16 * r)] ,,
       MAYCHANGE [memory :> bytes128 ivec] ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst AES_HW_CBC_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN AESV8_ROUNDS_TAC (fun n ->
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
    REPEAT DISCH_TAC THENL
    map (fun r ->
      SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
      ENSURES_INIT_TAC "s0" THEN
      AES_HW_CBC_TRACE_STEPS_TAC
        (1--(12 * ((n - 6) / 2) + (if r = 1 then 30 else 33))) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC])
    [1; 2])));;

(* Decryption's pass, from .Loop3x_cbc_dec to its BHS, storing three blocks
   at b and loading the next three from c: at a, or, when the SUBS of 48
   from R2 = x borrows, backed up by what x falls short. The trace is a
   function of n, a, b, c, x, key, and pc. *)
let AES_HW_CBC_DEC_PASS_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n a b c x key pc.
     (n = 10 \/ n = 12 \/ n = 14) /\
     (48 <= val x ==> c = a) /\
     (~(48 <= val x) ==> c = word_add a (word_sub x (word 48))) /\
     aarch32_nowrap b 48 /\ aarch32_nowrap c 48 /\ aarch32_nowrap key 244 /\
     nonoverlapping (word pc,0x408) (b,48)
     ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) aes_hw_cbc_encrypt_mc /\
           read PC s = word (pc + 0x210) /\
           read R0 s = a /\ read R1 s = b /\ read R2 s = x /\ read R3 s = key /\
           read R5 s = word (n - 8) /\ read R6 s = word (n - 6) /\
           read R7 s = word_add key (word 32) /\
           read events s = e)
      (\s. read PC s = word (pc + 0x330) /\
           read R0 s = word_add c (word 48) /\ read R1 s = word_add b (word 48) /\
           read R2 s = word_sub x (word 48) /\ (read CF s <=> 48 <= val x) /\
           read R3 s = key /\ read R5 s = word (n - 8) /\
           read R6 s = word (n - 6) /\ read R7 s = word_add key (word 32) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [c,48; key,244] [b,48])
      (MAYCHANGE [PC; R0; R1; R2; R6; R7] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                  Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(b,48)] ,,
       MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst AES_HW_CBC_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN AESV8_ROUNDS_TAC (fun n ->
    let p = 16 * ((n - 6) / 2) in
    (* cf decides the SUBS's carry; ceq is c's value, which the ADD to R0
       of R6, zero or x - 48, leaves. *)
    let case cf ceq =
      SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
      ENSURES_INIT_TAC "s0" THEN
      AES_HW_CBC_TRACE_STEPS_TAC (1--(p + 8)) THEN
      AARCH32_CMP_FLAGS_TAC [cf] THEN
      AES_HW_CBC_TRACE_STEPS_TAC ((p + 9)--(p + 18)) THEN
      REPLACE_READ_TAC `R0` `c:int32`
        (REWRITE_TAC[GSYM ceq] THEN TRY(CONV_TAC WORD_RULE)) THEN
      AES_HW_CBC_TRACE_STEPS_TAC ((p + 19)--(p + 56)) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
                     REWRITE_RULE[WORD_ADD_ADD_WORD]) THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
    REWRITE_TAC[IMP_CONJ] THEN
    ASM_CASES_TAC `48 <= val (x:int32)` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_THEN(fun ceq -> REPEAT DISCH_TAC THEN
        case (ASSUME `48 <= val (x:int32)`) (SYM ceq));
      DISCH_THEN(fun ceq -> REPEAT DISCH_TAC THEN
        case (ASSUME `~(48 <= val (x:int32))`) ceq)])));;

(* Pass i's events, the newest first: the BHS, which loops while passes
   remain, after the pass's own. *)
let aes_hw_cbc_dec_pass_events = new_definition
 `aes_hw_cbc_dec_pass_events (g:num->aarch32_uarch_event list) m pc i =
    CONS (EventJump (word (pc + 0x330):int32,
                     word (pc + if i + 1 < m then 0x210 else 0x334)))
         (g i)`;;

(* Decryption's m passes over the nb blocks at buf, 3m <= nb < 3m + 3, from
   .Loop3x_cbc_dec past the BHS: the trace is a function of n, m, nb, buf,
   key, and pc. *)
let AES_HW_CBC_DEC_LOOP_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n m nb buf key pc.
     (n = 10 \/ n = 12 \/ n = 14) /\ 0 < m /\ 3 * m <= nb /\ nb < 3 * m + 3 /\
     16 * nb < 2 EXP 32 /\
     aarch32_nowrap buf (16 * nb) /\ aarch32_nowrap key 244 /\
     nonoverlapping (word pc,0x408) (buf,16 * nb)
     ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) aes_hw_cbc_encrypt_mc /\
           read PC s = word (pc + 0x210) /\
           read R0 s = word_add buf (word 48) /\ read R1 s = buf /\
           read R2 s = word (16 * (nb - 3)) /\ read R3 s = key /\
           read R5 s = word (n - 8) /\ read R6 s = word (n - 6) /\
           read R7 s = word_add key (word 32) /\
           read events s = e)
      (\s. read PC s = word (pc + 0x334) /\
           read R1 s = word_add buf (word (16 * (3 * m))) /\
           read R2 s = word_sub (word (16 * (nb - 3))) (word (48 * m)) /\
           read R6 s = word (n - 6) /\ read R7 s = word_add key (word 32) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [buf,16 * nb; key,244] [buf,16 * nb])
      (MAYCHANGE [PC; R0; R1; R2; R6; R7] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                  Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [events])`,
  let fty = `:num->int32->int32->int32->int32->int32->num->aarch32_uarch_event list` in
  let f = mk_var("f",fty) in
  let tr = vsubst [f,`f:num->int32->int32->int32->int32->int32->num->aarch32_uarch_event list`]
    `aes_hw_cbc_dec_pass_events
       (\i. (f:num->int32->int32->int32->int32->int32->num->aarch32_uarch_event list) n
              (word_add buf (word (16 * MIN (3 * i + 3) nb)))
              (word_add buf (word (16 * (3 * i))))
              (word_add buf (word (16 * MIN (3 * i + 3) (nb - 3))))
              (word (16 * (nb - 3) - 48 * i)) key pc) m pc` in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC AES_HW_CBC_DEC_PASS_SAFE THEN
  DISCH_THEN(X_CHOOSE_THEN f (LABEL_TAC "pass")) THEN
  EXISTS_TAC (list_mk_icomb "ENUMERATEL" [`m:num`; tr]) THEN GEN_TAC THEN
  REWRITE_TAC[SOME_FLAGS; fst AES_HW_CBC_EXEC] THEN
  ENSURES_WHILE_UP2_TAC `m:num` `pc + 0x210` `pc + 0x334`
   (vsubst [tr,`tr:num->aarch32_uarch_event list`]
    `\i s. read R0 s = word_add buf (word (16 * MIN (3 * i + 3) nb)) /\
           read R1 s = word_add buf (word (16 * (3 * i))) /\
           read R2 s = word_sub (word (16 * (nb - 3))) (word (48 * i)) /\
           read R3 s = key /\
           read R5 s = word (n - 8) /\ read R6 s = word (n - 6) /\
           read R7 s = word_add key (word 32) /\
           read events s = APPEND (ENUMERATEL i tr) e /\
           memaccess_inbounds (ENUMERATEL i tr) [buf,16 * nb; key,244] [buf,16 * nb]`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;

    SUBGOAL_THEN `MIN 3 nb = 3` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; ENUMERATEL; APPEND;
                    ARITH_RULE `16 * 3 = 48`;
                    WORD_RULE `word_sub (x:int32) (word 0) = x`] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `3 * i + 3 <= nb` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `word_sub (word (16 * (nb - 3))) (word (48 * i)):int32 =
                  word (16 * (nb - 3) - 48 * i)`
      (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
     [MATCH_MP_TAC WORD_SUB_WORD_LE THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val (word (16 * (nb - 3) - 48 * i):int32) = 16 * (nb - 3) - 48 * i`
      ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
     [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC])
     [`aarch32_nowrap (word_add buf (word (16 * (3 * i))):int32) 48`;
      `aarch32_nowrap (word_add buf (word (16 * MIN (3 * i + 3) (nb - 3))):int32) 48`] THEN
    REMOVE_THEN "pass" (MP_TAC o SPECL
      [`n:num`; `word_add buf (word (16 * MIN (3 * i + 3) nb)):int32`;
       `word_add buf (word (16 * (3 * i))):int32`;
       `word_add buf (word (16 * MIN (3 * i + 3) (nb - 3))):int32`;
       `word (16 * (nb - 3) - 48 * i):int32`; `key:int32`; `pc:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN
      DISCH_TAC THEN
      ((AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC) ORELSE
       (CONV_TAC SYM_CONV THEN MATCH_MP_TAC AES_HW_CBC_BACKUP THEN ASM_ARITH_TAC));
      DISCH_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `read events s0`) THEN
    ASM_REWRITE_TAC[SOME_FLAGS; fst AES_HW_CBC_EXEC] THEN
    AARCH32_BIGSTEP_TAC AES_HW_CBC_EXEC "s1" THEN
    SUBGOAL_THEN `(48 <= 16 * (nb - 3) - 48 * i <=> i + 1 < m)`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISJ_CASES_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
      (SPEC `i + 1 < m` EXCLUDED_MIDDLE) THEN
    AES_HW_CBC_TRACE_STEPS_TAC [2] THEN
    AARCH32_MEMACCESS_WEAKEN_TAC
      (list_mk_comb(`memaccess_inbounds:aarch32_uarch_event list->(int32#num)list->(int32#num)list->bool`,
         [list_mk_comb(f,
            [`n:num`; `word_add buf (word (16 * MIN (3 * i + 3) nb)):int32`;
             `word_add buf (word (16 * (3 * i))):int32`;
             `word_add buf (word (16 * MIN (3 * i + 3) (nb - 3))):int32`;
             `word (16 * (nb - 3) - 48 * i):int32`; `key:int32`; `pc:num`]);
          `[buf:int32,16 * nb; key:int32,244]`; `[buf:int32,16 * nb]`])) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ENUMERATEL_ADD1; aes_hw_cbc_dec_pass_events; APPEND; BETA_THM;
                    GSYM APPEND_ASSOC; WORD_ADD_ADD_WORD] THEN
    REPEAT CONJ_TAC THEN
    FIRST [AARCH32_LOOP_MEMACCESS_TAC THEN NO_TAC;
           AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
           MATCH_MP_TAC AES_HW_CBC_SUB_EQ THEN ASM_ARITH_TAC];

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]));;

(* From after the prologue to the epilogue, with R12 at the fifth and sixth
   arguments, ivec and enc, on the caller's stack: no whole block returns
   at once; otherwise encryption a block at a time, or decryption's two
   blocks or fewer straight to the tail, or its m passes and then the tail
   for the nb - 3m blocks left, if any. The trace is a function of n, enc,
   m, nb, buf, key, ivec, pc, and R12. *)
let AES_HW_CBC_CORE_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n enc m nb buf key ivec pc argp.
     (n = 10 \/ n = 12 \/ n = 14) /\ 3 * m <= nb /\ nb < 3 * m + 3 /\
     16 * nb < 2 EXP 32 /\ aligned 4 argp /\ aarch32_nowrap argp 8 /\
     aarch32_nowrap buf (16 * nb) /\ aarch32_nowrap key 244 /\
     aarch32_nowrap ivec 16 /\
     nonoverlapping (word pc,0x408) (buf,16 * nb) /\
     nonoverlapping (word pc,0x408) (ivec,16)
     ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) aes_hw_cbc_encrypt_mc /\
           read PC s = word (pc + 0xc) /\
           C_ARGUMENTS [buf; buf; word (16 * nb); key] s /\
           read R12 s = argp /\
           read (memory :> bytes32 argp) s = ivec /\
           read (memory :> bytes32 (word_add argp (word 4))) s = enc /\
           read (memory :> bytes32 (word_add key (word 240))) s = word n /\
           read events s = e)
      (\s. read PC s = word (pc + 0x400) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [buf,16 * nb; key,244; ivec,16; argp,8]
                                    [buf,16 * nb; ivec,16])
      (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R12; LR] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                  Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [memory :> bytes128 ivec] ,, MAYCHANGE [events])`,
  let start =
    SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" in
  let finish =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXISTS_E2_TAC allowed_vars_e;
      DISCHARGE_MEMACCESS_INBOUNDS_TAC ORELSE AARCH32_LOOP_MEMACCESS_TAC] in
  (* The trace theorem of the callee thm for the arguments args, its
     witness named name, as the assumption labelled name, with its numbers
     reduced as stepping leaves them. *)
  let callee thm name ty args =
    MP_TAC thm THEN
    DISCH_THEN(X_CHOOSE_THEN (mk_var(name,ty)) (MP_TAC o SPECL args)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
          ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) THEN
      TRY NONOVERLAPPING_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN(LABEL_TAC name)] in
  let bigstep name s0 s1 =
    REMOVE_THEN name (MP_TAC o SPEC
      (mk_comb(`read events:aarch32state->aarch32_uarch_event list`,
               mk_var(s0,`:aarch32state`)))) THEN
    ASM_REWRITE_TAC[SOME_FLAGS; fst AES_HW_CBC_EXEC; MULT_CLAUSES; WORD_ADD_0] THEN
    AARCH32_BIGSTEP_TAC AES_HW_CBC_EXEC s1 in
  let memaccess f args rd wr =
    list_mk_comb(`memaccess_inbounds:aarch32_uarch_event list->(int32#num)list->(int32#num)list->bool`,
                 [list_mk_comb(f,args); rd; wr]) in
  let tailty = `:num->num->int32->int32->int32->num->aarch32_uarch_event list` in
  let loopty = `:num->num->num->int32->int32->num->aarch32_uarch_event list` in
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst AES_HW_CBC_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN AESV8_ROUNDS_TAC (fun n ->
    let nt = mk_small_numeral n in
    let tail r a =
      callee AES_HW_CBC_DEC_TAIL_SAFE "f_events_callee_tail" tailty
        [nt; r; a; `key:int32`; `ivec:int32`; `pc:num`] in
    (* Encryption: the prologue and the first block's first round, then the
       loop, then the last block's stores to the buffer and to ivec. *)
    let enc =
      ASM_CASES_TAC `nb <= 1` THEN
      W(fun (asl,_) ->
        let one = exists (fun (_,th) -> concl th = `nb <= 1`) asl in
        let nsteps = if n = 10 then 29 else 34 in
        AES_HW_CBC_FACTS_THEN (map AES_HW_CBC_ARITH
          (if one then [`MIN 1 (nb - 1) = 0`; `~(1 < nb)`]
           else [`MIN 1 (nb - 1) = 1`; `1 < nb`])) (MAP_EVERY ASSUME_TAC) THEN
        SUBGOAL_THEN `aarch32_nowrap (word_add buf (word (16 * (nb - 1))):int32) 16`
          ASSUME_TAC THENL
         [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
          ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
        callee (assoc n AES_HW_CBC_ENC_LOOPS_SAFE) "f_events_callee_loop"
          `:num->int32->int32->num->aarch32_uarch_event list`
          [`nb:num`; `buf:int32`; `key:int32`; `pc:num`] THEN
        start THEN
        AES_HW_CBC_HEAD_TAC one [EQF_INTRO(ASSUME `~(val (enc:int32) = 0)`); LE_0]
          nsteps THEN
        RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
        bigstep "f_events_callee_loop" ("s" ^ string_of_int nsteps)
          ("s" ^ string_of_int (nsteps + 1)) THEN
        AES_HW_CBC_TRACE_STEPS_TAC ((nsteps + 2)--(nsteps + 4)) THEN
        finish) in
    (* Decryption: the prologue and the loads of the next blocks, then the
       tail, or the loop and then the tail for what's left, if anything. *)
    let dec =
      FIRST_X_ASSUM(SUBST_ALL_TAC o REWRITE_RULE[VAL_EQ_0] o
                    check (fun th -> concl th = `val (enc:int32) = 0`)) THEN
      let short =
        ASM_CASES_TAC `nb <= 1` THEN
        W(fun (asl,_) ->
          let one = exists (fun (_,th) -> concl th = `nb <= 1`) asl in
          (if one then ALL_TAC else
           SUBGOAL_THEN `2 <= nb` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
          tail `nb:num` `buf:int32` THEN start THEN
          AES_HW_CBC_HEAD_TAC one AES_HW_CBC_DEC_FLAGS 21 THEN
          AARCH32_STEPS_TAC AES_HW_CBC_EXEC (22--23) THEN
          AES_HW_CBC_FACTS_THEN
           [AES_HW_CBC_VAL `val (word (16 * (nb - 1)):int32) = 16 * (nb - 1)`;
            AES_HW_CBC_ARITH `32 <= 16 * (nb - 1) <=> F`;
            AES_HW_CBC_ARITH `16 * (nb - 1) = 32 <=> F`]
           AARCH32_CMP_FLAGS_TAC THEN
          AARCH32_STEPS_TAC AES_HW_CBC_EXEC (24--28) THEN
          REPLACE_READ_TAC `R2` `word_sub (word (16 * nb)) (word 48):int32`
            (MATCH_MP_TAC AES_HW_CBC_SUB_EQ THEN ASM_ARITH_TAC) THEN
          bigstep "f_events_callee_tail" "s28" "s29" THEN finish) in
      let run =
        start THEN
        AES_HW_CBC_HEAD_TAC false AES_HW_CBC_DEC_FLAGS 21 THEN
        AARCH32_STEPS_TAC AES_HW_CBC_EXEC (22--23) THEN
        AES_HW_CBC_FACTS_THEN
         [AES_HW_CBC_VAL `val (word (16 * (nb - 1)):int32) = 16 * (nb - 1)`;
          AES_HW_CBC_ARITH `32 <= 16 * (nb - 1) <=> T`;
          AES_HW_CBC_SUB `word_sub (word (16 * (nb - 1))) (word 32):int32 =
                          word (16 * (nb - 1) - 32)`;
          AES_HW_CBC_ARITH `16 * (nb - 1) - 32 = 16 * (nb - 3)`]
         (fun ths -> AARCH32_CMP_FLAGS_TAC ths THEN
                     RULE_ASSUM_TAC(REWRITE_RULE[el 2 ths; el 3 ths])) THEN
        AARCH32_STEPS_TAC AES_HW_CBC_EXEC (24--33) THEN
        bigstep "f_events_callee_loop" "s33" "s34" in
      (* R2 after the loop, 16 (nb - 3m) - 48 as the SUBS counts it. *)
      let r2 r =
        REPLACE_READ_TAC `R2`
          (match r with 0 -> `word 4294967248:int32` | 1 -> `word 4294967264:int32`
                      | _ -> `word 4294967280:int32`)
          (MATCH_MP_TAC AES_HW_CBC_SUB_WRAP THEN ASM_ARITH_TAC) in
      let left r =
        let rt = mk_small_numeral r and a = `word_add buf (word (16 * (3 * m))):int32` in
        tail rt a THEN run THEN r2 r THEN
        AES_HW_CBC_TRACE_STEPS_TAC (35--37) THEN
        bigstep "f_events_callee_tail" "s37" "s38" THEN
        AARCH32_MEMACCESS_WEAKEN_TAC
          (memaccess (mk_var("f_events_callee_tail",tailty))
             [nt; rt; a; `key:int32`; `ivec:int32`; `pc:num`]
             `[buf:int32,16 * nb; key:int32,244; ivec:int32,16; argp:int32,8]`
             `[buf:int32,16 * nb; ivec:int32,16]`) THEN
        finish in
      ASM_CASES_TAC `nb <= 2` THENL
       [short;
        SUBGOAL_THEN `0 < m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        callee AES_HW_CBC_DEC_LOOP_SAFE "f_events_callee_loop" loopty
          [nt; `m:num`; `nb:num`; `buf:int32`; `key:int32`; `pc:num`] THEN
        SUBGOAL_THEN `nb - 3 * m = 0 \/ nb - 3 * m = 1 \/ nb - 3 * m = 2`
          (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
         [ASM_ARITH_TAC;
          run THEN r2 0 THEN AES_HW_CBC_TRACE_STEPS_TAC (35--37) THEN finish;
          left 1;
          left 2]] in
    REPEAT DISCH_TAC THEN
    ASM_CASES_TAC `nb = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[MULT_CLAUSES] THEN
      start THEN AES_HW_CBC_TRACE_STEPS_TAC (1--4) THEN finish;
      ALL_TAC] THEN
    SUBGOAL_THEN `1 <= nb` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `val (enc:int32) = 0` THENL [dec; enc])));;

(* From entry to return: the prologue's MOV of SP to R12, which addresses
   the fifth and sixth arguments, ivec and enc, its push of R4-R8 and LR and
   VPUSH of D8-D15 into the 88 bytes below SP, and the epilogue's pops. The
   trace is a function of the rounds n, the direction enc, the block count,
   the addresses, SP, pc, and the return address, and every access lands
   inside the blocks, the schedule, ivec, the stack arguments, or the
   frame. *)
let AES_HW_CBC_ENCRYPT_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n enc nb buf key ivec pc stackpointer returnaddress.
     (n = 10 \/ n = 12 \/ n = 14) /\ 16 * nb < 2 EXP 32 /\
     aarch32_nowrap buf (16 * nb) /\ aarch32_nowrap key 244 /\
     aarch32_nowrap ivec 16 /\
     nonoverlapping (word pc,0x408) (buf,16 * nb) /\
     nonoverlapping (word pc,0x408) (ivec,16) /\
     nonoverlapping (key,244) (buf,16 * nb) /\
     nonoverlapping (key,244) (ivec,16) /\
     nonoverlapping (buf,16 * nb) (ivec,16) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     aarch32_nowrap stackpointer 8 /\
     aarch32_nowrap (word_sub stackpointer (word 88)) 88 /\
     ALL (nonoverlapping (word_sub stackpointer (word 88),88))
         [word pc,0x408; key,244; buf,16 * nb; ivec,16; stackpointer,8]
     ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) aes_hw_cbc_encrypt_mc /\
           read PC s = word pc /\
           read SP s = stackpointer /\
           read LR s = returnaddress /\
           C_ARGUMENTS [buf; buf; word (16 * nb); key] s /\
           read (memory :> bytes32 stackpointer) s = ivec /\
           read (memory :> bytes32 (word_add stackpointer (word 4))) s = enc /\
           read (memory :> bytes32 (word_add key (word 240))) s = word n /\
           read events s = e)
      (\s. read PC s = returnaddress /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [buf,16 * nb; key,244; ivec,16; stackpointer,8;
              word_sub stackpointer (word 88),88]
             [buf,16 * nb; ivec,16; word_sub stackpointer (word 88),88])
      (\s s'. T)`,
  REWRITE_TAC[C_ARGUMENTS; ALL; NONOVERLAPPING_CLAUSES; fst AES_HW_CBC_EXEC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `enc:int32`; `nb:num`; `buf:int32`; `key:int32`;
                       `ivec:int32`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 88 THEN X_GEN_TAC `stk:int32` THEN X_GEN_TAC `ret:int32` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC AES_HW_CBC_CORE_SAFE THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f_events_callee:num->int32->num->num->int32->int32->int32->num->int32->aarch32_uarch_event list`
    (MP_TAC o SPECL [`n:num`; `enc:int32`; `nb DIV 3`; `nb:num`; `buf:int32`;
                     `key:int32`; `ivec:int32`; `pc:num`;
                     `word_add stk (word 88):int32`])) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    MP_TAC(SPECL [`nb:num`; `3`] DIVISION) THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    DISCH_THEN(LABEL_TAC "core")] THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  (* The core reads enc at argp + 4, with argp the caller's stk + 88. *)
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV) o
                 REWRITE_RULE[WORD_ADD_ADD_WORD]) THEN
  AES_HW_CBC_TRACE_STEPS_TAC (1--3) THEN
  REMOVE_THEN "core" (MP_TAC o SPEC `read events s3`) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst AES_HW_CBC_EXEC] THEN
  AARCH32_BIGSTEP_TAC AES_HW_CBC_EXEC "s4" THEN
  AES_HW_CBC_TRACE_STEPS_TAC (5--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
