(*
 * Copyright 2014-2020 The OpenSSL Project Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *)

(* ========================================================================= *)
(* aws-lc's gcm_init_v8, as rind's build emits it.                          *)
(* ========================================================================= *)

(* The A32 routine `gcm_init_v8` in rind's low::arm::ghashv8_armx, which
   armv7 runs for GHASH on the crypto extension. Its theorems hold for a
   caller in A32 or T32, so they cover every armv7 target. *)

needs "armv7/lib.ml";;
needs "common/polyval_ghash.ml";;
needs "common/karatsuba_pmul.ml";;

(* admin/prove writes the routine's bytes, as rind's release build for
   armv7-unknown-linux-gnueabihf emits them, to armv7/gcm_init_v8.bin, and
   the definition fails unless they are these. The source spells the crypto
   extension's PMULL as .byte, which this names as it disassembles. *)
let gcm_init_v8_mc = define_assert_word_list "gcm_init_v8_mc"
  (term_of_bytes (load_file "armv7/gcm_init_v8.bin"))
[
  0xf4612acf; (* vld1.64 {d18, d19}, [r1] *)
  0xf3c66e51; (* vmov.i8 q11, #0xe1 *)
  0xf2f965f6; (* vshl.i64 q11, q11, #0x39 *)
  0xf2b268e2; (* vext.64 q3, q9, q9, #0x1 *)
  0xf3c140f6; (* vshr.u64 q10, q11, #0x3f *)
  0xf3fc2c62; (* vdup.32 q9, d18[1] *)
  0xf2f408e6; (* vext.64 q8, q10, q11, #0x1 *)
  0xf3c140d6; (* vshr.u64 q10, q3, #0x3f *)
  0xf2e12072; (* vshr.s32 q9, q9, #0x1f *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf28165d6; (* vshl.i64 q3, q3, #0x1 *)
  0xf2f448e4; (* vext.64 q10, q10, q10, #0x1 *)
  0xf24001f2; (* vand q8, q8, q9 *)
  0xf2266174; (* vorr q3, q3, q10 *)
  0xf3468170; (* veor q12, q3, q8 *)
  0xf2f888e8; (* vext.64 q12, q12, q12, #0x1 *)
  0xf4408acd; (* vst1.64 {d24, d25}, [r0]! *)
  0xf2f808e8; (* vext.64 q8, q12, q12, #0x1 *)
  0xf2a90ea9; (* vmull.p64 q0, d25, d25 *)
  0xf34001f8; (* veor q8, q8, q12 *)
  0xf2a84ea8; (* vmull.p64 q2, d24, d24 *)
  0xf2a02ea0; (* vmull.p64 q1, d16, d16 *)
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
  0xf3402174; (* veor q9, q0, q10 *)
  0xf2f2c8e2; (* vext.64 q14, q9, q9, #0x1 *)
  0xf34221fc; (* veor q9, q9, q14 *)
  0xf2f0a8e2; (* vext.64 q13, q8, q9, #0x1 *)
  0xf440aacd; (* vst1.64 {d26, d27}, [r0]! *)
  0xf440cacd; (* vst1.64 {d28, d29}, [r0]! *)
  0xe12fff1e; (* bx lr *)
];;

let GCM_INIT_V8_EXEC = AARCH32_MK_EXEC_RULE gcm_init_v8_mc;;

(* rind passes H as two words, its first eight bytes as a big-endian number
   and then its last eight, so word_join hi lo is H's big-endian value. The
   routine stores the first three entries of s2n-bignum's htable_mem_4 for
   ht, H twisted as ghash_twist does, H times x modulo POLYVAL's polynomial
   x^128 + x^127 + x^126 + x^121 + 1: ht and ht^2, POLYVAL's product of ht
   by itself, each with its 64-bit halves swapped, and between them their
   Karatsuba middle terms, all that gcm_ghash_v8 reads. *)
let GCM_INIT_V8_CORRECT = prove
 (`!htable hp hi lo pc.
     aarch32_nowrap hp 16 /\ aarch32_nowrap htable 48 /\
     nonoverlapping (word pc,0xa0) (htable,48)
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) gcm_init_v8_mc /\
               read PC s = word pc /\
               C_ARGUMENTS [htable; hp] s /\
               read (memory :> bytes64 hp) s = hi /\
               read (memory :> bytes64 (word_add hp (word 8))) s = lo)
          (\s. read PC s = word (pc + 0x9c) /\
               read (memory :> bytes128 htable) s =
               byteswap128 (h_power (ghash_twist (word_join hi lo)) 0) /\
               read (memory :> bytes128 (word_add htable (word 16))) s =
               word_join (karatsuba_mid (h_power (ghash_twist (word_join hi lo)) 1))
                         (karatsuba_mid (h_power (ghash_twist (word_join hi lo)) 0)) /\
               read (memory :> bytes128 (word_add htable (word 32))) s =
               byteswap128 (h_power (ghash_twist (word_join hi lo)) 1))
          (MAYCHANGE [PC; R0] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
           MAYCHANGE [memory :> bytes(htable,48)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[C_ARGUMENTS; fst GCM_INIT_V8_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `ht = ghash_twist (word_join (hi:int64) (lo:int64))` THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q0:int128`,`read Q0`; `q1:int128`,`read Q1`; `q2:int128`,`read Q2`;
    `q3:int128`,`read Q3`; `q8:int128`,`read Q8`; `q9:int128`,`read Q9`;
    `q10:int128`,`read Q10`; `q11:int128`,`read Q11`; `q12:int128`,`read Q12`;
    `q13:int128`,`read Q13`; `q14:int128`,`read Q14`] THEN
  ENSURES_INIT_TAC "s0" THEN
  (* H twisted, its halves swapped, in Q12. *)
  AARCH32_STEPS_TAC GCM_INIT_V8_EXEC (1--16) THEN
  REPLACE_READ_TAC `Q12` `byteswap128 ht`
   (EXPAND_TAC "ht" THEN
    REWRITE_TAC[byteswap128; ghash_twist; POLYVAL_TWIST_CONST] THEN
    CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
    COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN BITBLAST_TAC) THEN
  FORGET_READS_TAC [`Q3`; `Q8`; `Q9`; `Q10`] THEN
  (* The three Karatsuba products of ht by itself. *)
  AARCH32_STEPS_TAC GCM_INIT_V8_EXEC (17--22) THEN
  ABBREV_TAC `p_lo = word_pmul (word_subword (ht:int128) (0,64):int64)
                               (word_subword ht (0,64):int64):int128` THEN
  ABBREV_TAC `p_hi = word_pmul (word_subword (ht:int128) (64,64):int64)
                               (word_subword ht (64,64):int64):int128` THEN
  ABBREV_TAC `p_mid = word_pmul
                (word_xor (word_subword (ht:int128) (0,64)) (word_subword ht (64,64)):int64)
                (word_xor (word_subword ht (0,64)) (word_subword ht (64,64)):int64):int128` THEN
  REPLACE_READ_TAC `Q0` `p_lo:int128`
   (EXPAND_TAC "p_lo" THEN BINOP_TAC THEN REWRITE_TAC[byteswap128] THEN
    BITBLAST_TAC) THEN
  REPLACE_READ_TAC `Q2` `p_hi:int128`
   (EXPAND_TAC "p_hi" THEN BINOP_TAC THEN REWRITE_TAC[byteswap128] THEN
    BITBLAST_TAC) THEN
  REPLACE_READ_TAC `Q1` `p_mid:int128`
   (EXPAND_TAC "p_mid" THEN BINOP_TAC THEN REWRITE_TAC[byteswap128] THEN
    BITBLAST_TAC) THEN
  REPLACE_READ_TAC `Q8` `word_join (karatsuba_mid ht) (karatsuba_mid ht):int128`
   (REWRITE_TAC[byteswap128; karatsuba_mid] THEN BITBLAST_TAC) THEN
  (* The Karatsuba tidy-up and the reduction, Gueron's Proposition 3. *)
  AARCH32_STEPS_TAC GCM_INIT_V8_EXEC (23--34) THEN
  REPLACE_READ_TAC `Q9` `polyval_dot ht ht`
   (REWRITE_TAC[polyval_dot; CONV_RULE(TOP_DEPTH_CONV let_CONV)
                               (SPEC_ALL PMUL_KARATSUBA)] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[polyval_reduce_prop3] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[PMUL_W_64_128] THEN
    BITBLAST_TAC) THEN
  FORGET_READS_TAC [`Q0`; `Q1`; `Q2`; `Q10`] THEN
  AARCH32_STEPS_TAC GCM_INIT_V8_EXEC (35--39) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); WORD_ADD_ADD_WORD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[num_CONV `1`; h_power; byteswap128; karatsuba_mid] THEN
  SPEC_TAC(`polyval_dot ht ht`,`h2:int128`) THEN GEN_TAC THEN BITBLAST_TAC);;

let GCM_INIT_V8_SUBROUTINE_CORRECT = prove
 (`!htable hp hi lo pc returnaddress.
     aarch32_nowrap hp 16 /\ aarch32_nowrap htable 48 /\
     nonoverlapping (word pc,0xa0) (htable,48) /\
     aarch32_bx_target returnaddress
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) gcm_init_v8_mc /\
               read PC s = word pc /\
               read LR s = returnaddress /\
               C_ARGUMENTS [htable; hp] s /\
               read (memory :> bytes64 hp) s = hi /\
               read (memory :> bytes64 (word_add hp (word 8))) s = lo)
          (\s. read PC s = returnaddress /\
               read (memory :> bytes128 htable) s =
               byteswap128 (h_power (ghash_twist (word_join hi lo)) 0) /\
               read (memory :> bytes128 (word_add htable (word 16))) s =
               word_join (karatsuba_mid (h_power (ghash_twist (word_join hi lo)) 1))
                         (karatsuba_mid (h_power (ghash_twist (word_join hi lo)) 0)) /\
               read (memory :> bytes128 (word_add htable (word 32))) s =
               byteswap128 (h_power (ghash_twist (word_join hi lo)) 1))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(htable,48)])`,
  REWRITE_TAC[fst GCM_INIT_V8_EXEC] THEN
  AARCH32_ADD_RETURN_NOSTACK_TAC GCM_INIT_V8_EXEC
    (REWRITE_RULE[fst GCM_INIT_V8_EXEC] GCM_INIT_V8_CORRECT));;

(* The trace, the load of H, the three stores, and the return, is a
   function of the addresses, pc, and the return address, and every access
   lands inside H or the table. *)
let GCM_INIT_V8_SAFE = prove
 (`exists f_events.
     forall e htable hp pc returnaddress.
       aarch32_nowrap hp 16 /\ aarch32_nowrap htable 48 /\
       nonoverlapping (word pc,0xa0) (htable,48) /\
       aarch32_bx_target returnaddress
       ==> ensures aarch32
            (\s. aligned_bytes_loaded s (word pc) gcm_init_v8_mc /\
                 read PC s = word pc /\
                 read LR s = returnaddress /\
                 C_ARGUMENTS [htable; hp] s /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 exists e2.
                   read events s = APPEND e2 e /\
                   e2 = f_events htable hp pc returnaddress /\
                   memaccess_inbounds e2 [hp,16] [htable,48])
            (\s s'. T)`,
  REWRITE_TAC[C_ARGUMENTS; fst GCM_INIT_V8_EXEC; NONOVERLAPPING_CLAUSES] THEN
  META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_TRACE_STEPS_TAC GCM_INIT_V8_EXEC (1--40) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
