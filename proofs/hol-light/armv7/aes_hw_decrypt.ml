(*
 * Copyright 2014-2016 The OpenSSL Project Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *)

(* ========================================================================= *)
(* aws-lc's aes_hw_decrypt, as rind's build emits it.                        *)
(* ========================================================================= *)

(* The A32 routine `aes_hw_decrypt` in rind's low::arm::aesv8_armx, which
   armv7 runs to decrypt a single block on the crypto extension. Its theorems hold
   for a caller in A32 or T32, so they cover every armv7 target. *)

needs "armv7/aesv8_spec.ml";;

(* admin/prove writes the routine's bytes, as rind's release build for
   armv7-unknown-linux-gnueabihf emits them, to armv7/aes_hw_decrypt.bin,
   and the definition fails unless they are these. The source spells the
   crypto extension's instructions as .byte, which this names as they
   disassemble. *)
let aes_hw_decrypt_mc = define_assert_word_list "aes_hw_decrypt_mc"
  (term_of_bytes (load_file "armv7/aes_hw_decrypt.bin"))
[
  0xe59230f0; (* ldr r3, [r2, #0xf0] *)
  0xf4220a8d; (* vld1.32 {d0, d1}, [r2]! *)
  0xf4204a0f; (* vld1.8 {d4, d5}, [r0] *)
  0xe2433002; (* sub r3, r3, #2 *)
  0xf4222a8d; (* vld1.32 {d2, d3}, [r2]! *)
  0xf3b04340; (* aesd.8 q2, q0 *)
  0xf3b043c4; (* aesimc.8 q2, q2 *)
  0xf4220a8d; (* vld1.32 {d0, d1}, [r2]! *)
  0xe2533002; (* subs r3, r3, #2 *)
  0xf3b04342; (* aesd.8 q2, q1 *)
  0xf3b043c4; (* aesimc.8 q2, q2 *)
  0xf4222a8d; (* vld1.32 {d2, d3}, [r2]! *)
  0xcafffff7; (* bgt 0x14 <_binary_code_bin_start+0x14> *)
  0xf3b04340; (* aesd.8 q2, q0 *)
  0xf3b043c4; (* aesimc.8 q2, q2 *)
  0xf4220a8f; (* vld1.32 {d0, d1}, [r2] *)
  0xf3b04342; (* aesd.8 q2, q1 *)
  0xf3044150; (* veor q2, q2, q0 *)
  0xf4014a0f; (* vst1.8 {d4, d5}, [r1] *)
  0xe12fff1e; (* bx lr *)
];;

let AES_HW_DECRYPT_EXEC = AARCH32_MK_EXEC_RULE aes_hw_decrypt_mc;;

(* The block at inp is x, the n + 1 round keys at key are ks, and the rounds
   field at key + 240 is n, which aes_hw_set_decrypt_key writes as 10, 12,
   or 14; the routine stores aesv8_decrypt ks x at out, which may be inp.
   This holds for any such ks: it is the equivalent inverse cipher only for
   a schedule aes_hw_set_decrypt_key writes, and no theorem here shows it
   inverts aesv8_encrypt. *)
let AES_HW_DECRYPT_CORRECT = prove
 (`!inp out key ks x pc.
     (LENGTH ks = 11 \/ LENGTH ks = 13 \/ LENGTH ks = 15) /\
     aarch32_nowrap inp 16 /\ aarch32_nowrap out 16 /\ aarch32_nowrap key 244 /\
     nonoverlapping (word pc,0x50) (out,16)
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) aes_hw_decrypt_mc /\
               read PC s = word pc /\
               C_ARGUMENTS [inp; out; key] s /\
               read (memory :> bytes128 inp) s = x /\
               read (memory :> bytes32 (word_add key (word 240))) s =
               word (LENGTH ks - 1) /\
               (!j. j < LENGTH ks
                    ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                        EL j ks))
          (\s. read PC s = word (pc + 0x4c) /\
               read (memory :> bytes128 out) s = aesv8_decrypt ks x)
          (MAYCHANGE [PC; R2; R3] ,, MAYCHANGE [Q0; Q1; Q2] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes128 out] ,,
           MAYCHANGE [events])`,
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst AES_HW_DECRYPT_EXEC;
              NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)
                             STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if not (is_eq(concl th) && lhand(concl th) = `LENGTH(ks:int128 list)`)
    then failwith "" else
    let n = dest_small_numeral(rand(concl th)) in
    let eth = match n with 11 -> AESV8_EXPAND_11 | 13 -> AESV8_EXPAND_13
                         | _ -> AESV8_EXPAND_15 in
    REWRITE_TAC[th] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN
    AESV8_KEY_HALVES_TAC n THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP READ_BYTES128_HALVES o
      check (can (term_match [] `read (memory :> bytes128 inp) s = x`) o concl)) THEN
    AARCH32_STEPS_TAC AES_HW_DECRYPT_EXEC (1--(11 + 8 * ((n - 3) / 2))) THEN
    ENSURES_FINAL_STATE_TAC THEN
    SUBST1_TAC(MATCH_MP eth th) THEN
    REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
    ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN
    CONV_TAC AESV8_CIPHER_CONV));;

let AES_HW_DECRYPT_SUBROUTINE_CORRECT = prove
 (`!inp out key ks x pc returnaddress.
     (LENGTH ks = 11 \/ LENGTH ks = 13 \/ LENGTH ks = 15) /\
     aarch32_nowrap inp 16 /\ aarch32_nowrap out 16 /\ aarch32_nowrap key 244 /\
     nonoverlapping (word pc,0x50) (out,16) /\
     aarch32_bx_target returnaddress
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) aes_hw_decrypt_mc /\
               read PC s = word pc /\
               read LR s = returnaddress /\
               C_ARGUMENTS [inp; out; key] s /\
               read (memory :> bytes128 inp) s = x /\
               read (memory :> bytes32 (word_add key (word 240))) s =
               word (LENGTH ks - 1) /\
               (!j. j < LENGTH ks
                    ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                        EL j ks))
          (\s. read PC s = returnaddress /\
               read (memory :> bytes128 out) s = aesv8_decrypt ks x)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes128 out])`,
  REWRITE_TAC[fst AES_HW_DECRYPT_EXEC] THEN
  AARCH32_ADD_RETURN_NOSTACK_TAC AES_HW_DECRYPT_EXEC
    (REWRITE_RULE[fst AES_HW_DECRYPT_EXEC] AES_HW_DECRYPT_CORRECT));;

(* The trace, the loads of the block and the n + 1 round keys, the store,
   and the branches, is a function of the addresses, the rounds field n
   the loop counts down, pc, and the return address, and every access
   lands inside the block, the schedule, or out. *)
let AES_HW_DECRYPT_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n inp out key pc returnaddress.
     (n = 10 \/ n = 12 \/ n = 14) /\
     aarch32_nowrap inp 16 /\ aarch32_nowrap out 16 /\ aarch32_nowrap key 244 /\
     nonoverlapping (word pc,0x50) (out,16) /\
     aarch32_bx_target returnaddress
     ==> ?delta. !e. ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) aes_hw_decrypt_mc /\
               read PC s = word pc /\
               read LR s = returnaddress /\
               C_ARGUMENTS [inp; out; key] s /\
               read (memory :> bytes32 (word_add key (word 240))) s = word n /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               read events s = APPEND delta e /\
               memaccess_inbounds delta [inp,16; key,244] [out,16])
          (\s s'. T)`,
  REWRITE_TAC[C_ARGUMENTS; fst AES_HW_DECRYPT_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)
                             STRIP_ASSUME_TAC)
  THENL map (fun n ->
    SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    AARCH32_TRACE_STEPS_TAC AES_HW_DECRYPT_EXEC (1--(12 + 8 * ((n - 2) / 2))) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC])
  [10; 12; 14]));;
