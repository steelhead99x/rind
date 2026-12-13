(*
 * Copyright 2014-2016 The OpenSSL Project Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *)

(* ========================================================================= *)
(* aws-lc's aes_hw_set_encrypt_key and aes_hw_set_decrypt_key, as rind's    *)
(* build emits them.                                                         *)
(* ========================================================================= *)

(* The A32 routines `aes_hw_set_encrypt_key` and `aes_hw_set_decrypt_key` in
   rind's low::arm::aesv8_armx, which armv7 runs to expand an AES key on the
   crypto extension, the second calling the first then inverting its
   schedule. Their theorems hold for a caller in A32 or T32, so they cover
   every armv7 target. *)

needs "armv7/aesv8_spec.ml";;

(* admin/prove writes the code's bytes, from the round constants 64 bytes
   before aes_hw_set_encrypt_key through the end of aes_hw_set_decrypt_key, as rind's release build for
   armv7-unknown-linux-gnueabihf emits them, to armv7/aes_hw_set_key.bin,
   with aes_hw_set_decrypt_key's bl to aes_hw_set_encrypt_key resolved as
   the linker does, and the definition fails unless they are these: the
   round constants and VTBL mask at 0, aes_hw_set_encrypt_key at 0x40, and
   aes_hw_set_decrypt_key at 0x260. The source spells the crypto
   extension's instructions as .byte, which this names as it
   disassembles. *)
let aes_hw_set_key_mc = define_assert_word_list "aes_hw_set_key_mc"
  (term_of_bytes (load_file "armv7/aes_hw_set_key.bin"))
[
  0x00000001; (* data *)
  0x00000001; (* data *)
  0x00000001; (* data *)
  0x00000001; (* data *)
  0x0c0f0e0d; (* data *)
  0x0c0f0e0d; (* data *)
  0x0c0f0e0d; (* data *)
  0x0c0f0e0d; (* data *)
  0x0000001b; (* data *)
  0x0000001b; (* data *)
  0x0000001b; (* data *)
  0x0000001b; (* data *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe3e03000; (* mvn r3, #0 *)
  0xe3500000; (* cmp r0, #0 *)
  0x0a000080; (* beq 0x250 <_binary_code_bin_start+0x250> *)
  0xe3520000; (* cmp r2, #0 *)
  0x0a00007e; (* beq 0x250 <_binary_code_bin_start+0x250> *)
  0xe3e03001; (* mvn r3, #1 *)
  0xe3510080; (* cmp r1, #128 *)
  0xba00007b; (* blt 0x250 <_binary_code_bin_start+0x250> *)
  0xe3510c01; (* cmp r1, #256 *)
  0xca000079; (* bgt 0x250 <_binary_code_bin_start+0x250> *)
  0xe311003f; (* tst r1, #63 *)
  0x1a000077; (* bne 0x250 <_binary_code_bin_start+0x250> *)
  0xe24f3078; (* sub r3, pc, #120 *)
  0xe35100c0; (* cmp r1, #192 *)
  0xf3000150; (* veor q0, q0, q0 *)
  0xf4206a0d; (* vld1.8 {d6, d7}, [r0]! *)
  0xe3a01008; (* mov r1, #8 *)
  0xf423228d; (* vld1.32 {d2, d3, d4, d5}, [r3]! *)
  0xba000004; (* blt 0xa0 <_binary_code_bin_start+0xa0> *)
  0x0a000033; (* beq 0x160 <_binary_code_bin_start+0x160> *)
  0xea00004e; (* b 0x1d0 <_binary_code_bin_start+0x1d0> *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf3f64904; (* vtbl.8 d20, {d6, d7}, d4 *)
  0xf3f65905; (* vtbl.8 d21, {d6, d7}, d5 *)
  0xf2f02c46; (* vext.32 q9, q0, q3, #0x3 *)
  0xf4026a8d; (* vst1.32 {d6, d7}, [r2]! *)
  0xf3f04300; (* aese.8 q10, q0 *)
  0xe2511001; (* subs r1, r1, #1 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2f02c62; (* vext.32 q9, q0, q9, #0x3 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2f02c62; (* vext.32 q9, q0, q9, #0x3 *)
  0xf34441d2; (* veor q10, q10, q1 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2892552; (* vshl.i8 q1, q1, #0x1 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0x1afffff0; (* bne 0xa0 <_binary_code_bin_start+0xa0> *)
  0xf4232a8f; (* vld1.32 {d2, d3}, [r3] *)
  0xf3f64904; (* vtbl.8 d20, {d6, d7}, d4 *)
  0xf3f65905; (* vtbl.8 d21, {d6, d7}, d5 *)
  0xf2f02c46; (* vext.32 q9, q0, q3, #0x3 *)
  0xf4026a8d; (* vst1.32 {d6, d7}, [r2]! *)
  0xf3f04300; (* aese.8 q10, q0 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2f02c62; (* vext.32 q9, q0, q9, #0x3 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2f02c62; (* vext.32 q9, q0, q9, #0x3 *)
  0xf34441d2; (* veor q10, q10, q1 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2892552; (* vshl.i8 q1, q1, #0x1 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf3f64904; (* vtbl.8 d20, {d6, d7}, d4 *)
  0xf3f65905; (* vtbl.8 d21, {d6, d7}, d5 *)
  0xf2f02c46; (* vext.32 q9, q0, q3, #0x3 *)
  0xf4026a8d; (* vst1.32 {d6, d7}, [r2]! *)
  0xf3f04300; (* aese.8 q10, q0 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2f02c62; (* vext.32 q9, q0, q9, #0x3 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2f02c62; (* vext.32 q9, q0, q9, #0x3 *)
  0xf34441d2; (* veor q10, q10, q1 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf4026a8f; (* vst1.32 {d6, d7}, [r2] *)
  0xe2822050; (* add r2, r2, #80 *)
  0xe3a0c00a; (* mov r12, #10 *)
  0xea00003c; (* b 0x248 <_binary_code_bin_start+0x248> *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf460070d; (* vld1.8 {d16}, [r0]! *)
  0xf2c04e58; (* vmov.i8 q10, #0x8 *)
  0xf4026a8d; (* vst1.32 {d6, d7}, [r2]! *)
  0xf3044864; (* vsub.i8 q2, q2, q10 *)
  0xf3f04984; (* vtbl.8 d20, {d16, d17}, d4 *)
  0xf3f05985; (* vtbl.8 d21, {d16, d17}, d5 *)
  0xf2f02c46; (* vext.32 q9, q0, q3, #0x3 *)
  0xf442078d; (* vst1.32 {d16}, [r2]! *)
  0xf3f04300; (* aese.8 q10, q0 *)
  0xe2511001; (* subs r1, r1, #1 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2f02c62; (* vext.32 q9, q0, q9, #0x3 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2f02c62; (* vext.32 q9, q0, q9, #0x3 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf3fc2c47; (* vdup.32 q9, d7[1] *)
  0xf34221f0; (* veor q9, q9, q8 *)
  0xf34441d2; (* veor q10, q10, q1 *)
  0xf2f00c60; (* vext.32 q8, q0, q8, #0x3 *)
  0xf2892552; (* vshl.i8 q1, q1, #0x1 *)
  0xf34001f2; (* veor q8, q8, q9 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf34001f4; (* veor q8, q8, q10 *)
  0xf4026a8d; (* vst1.32 {d6, d7}, [r2]! *)
  0x1affffea; (* bne 0x170 <_binary_code_bin_start+0x170> *)
  0xe3a0c00c; (* mov r12, #12 *)
  0xe2822020; (* add r2, r2, #32 *)
  0xea00001d; (* b 0x248 <_binary_code_bin_start+0x248> *)
  0xf4600a0f; (* vld1.8 {d16, d17}, [r0] *)
  0xe3a01007; (* mov r1, #7 *)
  0xe3a0c00e; (* mov r12, #14 *)
  0xf4026a8d; (* vst1.32 {d6, d7}, [r2]! *)
  0xf3f04984; (* vtbl.8 d20, {d16, d17}, d4 *)
  0xf3f05985; (* vtbl.8 d21, {d16, d17}, d5 *)
  0xf2f02c46; (* vext.32 q9, q0, q3, #0x3 *)
  0xf4420a8d; (* vst1.32 {d16, d17}, [r2]! *)
  0xf3f04300; (* aese.8 q10, q0 *)
  0xe2511001; (* subs r1, r1, #1 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2f02c62; (* vext.32 q9, q0, q9, #0x3 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2f02c62; (* vext.32 q9, q0, q9, #0x3 *)
  0xf34441d2; (* veor q10, q10, q1 *)
  0xf3066172; (* veor q3, q3, q9 *)
  0xf2892552; (* vshl.i8 q1, q1, #0x1 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf4026a8d; (* vst1.32 {d6, d7}, [r2]! *)
  0x0a000009; (* beq 0x248 <_binary_code_bin_start+0x248> *)
  0xf3fc4c47; (* vdup.32 q10, d7[1] *)
  0xf2f02c60; (* vext.32 q9, q0, q8, #0x3 *)
  0xf3f04300; (* aese.8 q10, q0 *)
  0xf34001f2; (* veor q8, q8, q9 *)
  0xf2f02c62; (* vext.32 q9, q0, q9, #0x3 *)
  0xf34001f2; (* veor q8, q8, q9 *)
  0xf2f02c62; (* vext.32 q9, q0, q9, #0x3 *)
  0xf34001f2; (* veor q8, q8, q9 *)
  0xf34001f4; (* veor q8, q8, q10 *)
  0xeaffffe5; (* b 0x1e0 <_binary_code_bin_start+0x1e0> *)
  0xe582c000; (* str r12, [r2] *)
  0xe3a03000; (* mov r3, #0 *)
  0xe1a00003; (* mov r0, r3 *)
  0xe12fff1e; (* bx lr *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe92d4010; (* push {r4, lr} *)
  0xebffff75; (* bl 0x40 <_binary_code_bin_start+0x40> *)
  0xe3500000; (* cmp r0, #0 *)
  0x1a000012; (* bne 0x2bc <_binary_code_bin_start+0x2bc> *)
  0xe24220f0; (* sub r2, r2, #240 *)
  0xe3e0400f; (* mvn r4, #15 *)
  0xe082020c; (* add r0, r2, r12, lsl #4 *)
  0xf4220a8f; (* vld1.32 {d0, d1}, [r2] *)
  0xf4202a8f; (* vld1.32 {d2, d3}, [r0] *)
  0xf4000a84; (* vst1.32 {d0, d1}, [r0], r4 *)
  0xf4022a8d; (* vst1.32 {d2, d3}, [r2]! *)
  0xf4220a8f; (* vld1.32 {d0, d1}, [r2] *)
  0xf4202a8f; (* vld1.32 {d2, d3}, [r0] *)
  0xf3b003c0; (* aesimc.8 q0, q0 *)
  0xf3b023c2; (* aesimc.8 q1, q1 *)
  0xf4000a84; (* vst1.32 {d0, d1}, [r0], r4 *)
  0xf4022a8d; (* vst1.32 {d2, d3}, [r2]! *)
  0xe1500002; (* cmp r0, r2 *)
  0x8afffff7; (* bhi 0x28c <_binary_code_bin_start+0x28c> *)
  0xf4220a8f; (* vld1.32 {d0, d1}, [r2] *)
  0xf3b003c0; (* aesimc.8 q0, q0 *)
  0xf4000a8f; (* vst1.32 {d0, d1}, [r0] *)
  0xe0200000; (* eor r0, r0, r0 *)
  0xe8bd8010; (* pop {r4, pc} *)
];;

(* admin/prove writes each routine's offset in these bytes in rind's build to
   armv7/aes_hw_set_key.symbols, and this fails unless they are the entries
   the theorems below take, 0x40 and 0x260. *)
let () =
  let symbols =
    String.trim (Bytes.to_string (load_file "armv7/aes_hw_set_key.symbols")) in
  let expected = "aes_hw_set_decrypt_key 608\n\
                  aes_hw_set_encrypt_key 64" in
  if symbols <> expected then
    failwith ("aes_hw_set_key: the routines are at\n" ^ symbols ^
              "\nnot\n" ^ expected);;

let AES_HW_SET_KEY_EXEC = AARCH32_MK_EXEC_RULE aes_hw_set_key_mc;;

(* ------------------------------------------------------------------------- *)
(* What the expansions read.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The round constants and VTBL mask the expansions load from bytes 0 to
   0x30, at pc + n and, as a load's second doubleword, at its base plus 8. *)
let AES_HW_SET_KEY_CONSTS =
  let ths = map (CODE_READ_RULE aes_hw_set_key_mc) [0; 8; 16; 24; 32; 40] in
  ths @ map (fun th -> GEN_ALL(REWRITE_RULE[WORD_ADD] (SPEC_ALL th))) (tl ths);;

(* A user key longer than 16 bytes, whose first 16 bytes and rest the
   expansions load separately. *)
let READ_KEY_SPLIT = prove
 (`!(a:int32) m s k.
     read (memory :> bytes(a,16 + m)) s = k
     ==> read (memory :> bytes128 a) s = word k /\
         read (memory :> bytes(word_add a (word 16),m)) s = k DIV 2 EXP 128`,
  REWRITE_TAC[READ_BYTES128_VAL; VAL_WORD; DIMINDEX_128] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`a:int32`; `16`; `read memory s`] READ_BYTES_BOUND) THEN
  SPEC_TAC(`read (bytes(a:int32,16)) (read memory s)`, `x:num`) THEN
  SPEC_TAC(`read (bytes(word_add a (word 16):int32,m)) (read memory s)`, `y:num`) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `y:num`;
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `x:num`] THEN
  ASM_ARITH_TAC);;

(* Decides the flags of the argument checks, which pass for nonzero
   pointers. *)
let AES_HW_SET_KEY_FLAGS_TAC : tactic = fun (asl,w as gl) ->
  let nz = filter (fun th -> let c = concl th in
      is_neg c && is_eq(rand c) && rand(rand c) = `word 0:int32`) (map snd asl) in
  (RULE_ASSUM_TAC(fun th ->
     if is_iff(concl th) then REWRITE_RULE([WORD_SUB_0; VAL_EQ_0] @ nz) th
     else th)) gl;;

(* Steps from the entry through the instruction before step n + 1, past
   the argument checks. *)
let AES_HW_SET_KEY_START_TAC n =
  AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC (1--2) THEN AES_HW_SET_KEY_FLAGS_TAC THEN
  AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC (3--4) THEN AES_HW_SET_KEY_FLAGS_TAC THEN
  AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC (5--n);;

(* ------------------------------------------------------------------------- *)
(* A step of each expansion.                                                 *)
(* ------------------------------------------------------------------------- *)

let AESV8_KEY192_FST = prove
 (`!q d j. FST (aesv8_key192 q d (SUC j)) =
           aesv8_next_key (FST (aesv8_key192 q d j))
             (aesv8_rot_sub (word_subword (SND (aesv8_key192 q d j)) (32,32)) j)`,
  REWRITE_TAC[aesv8_key192] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;

let AESV8_KEY192_SND = prove
 (`!q d j. SND (aesv8_key192 q d (SUC j)) =
           let x' = aesv8_next_key (FST (aesv8_key192 q d j))
                      (aesv8_rot_sub (word_subword (SND (aesv8_key192 q d j)) (32,32)) j) in
           let w0 = word_xor (word_subword (SND (aesv8_key192 q d j)) (0,32))
                             (word_subword x' (96,32)):int32 in
           word_join (word_xor (word_subword (SND (aesv8_key192 q d j)) (32,32)) w0) w0:int64`,
  REWRITE_TAC[aesv8_key192] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;

let AESV8_KEY256_FST = prove
 (`!a b s. FST (aesv8_key256 a b (SUC s)) =
           aesv8_next_key (FST (aesv8_key256 a b s))
             (aesv8_rot_sub (word_subword (SND (aesv8_key256 a b s)) (96,32)) s)`,
  REWRITE_TAC[aesv8_key256] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;

let AESV8_KEY256_SND = prove
 (`!a b s. SND (aesv8_key256 a b (SUC s)) =
           aesv8_next_key (SND (aesv8_key256 a b s))
             (aes_subword (word_subword (FST (aesv8_key256 a b (SUC s))) (96,32)))`,
  REWRITE_TAC[aesv8_key256] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;

(* Generalizes the subterms matching each pattern, outermost first, so
   bit-blasting treats them as atoms. *)
let AESV8_ATOMS_TAC pats : tactic =
  MAP_EVERY (fun p (asl,w as g) ->
    (MAP_EVERY (fun a -> SPEC_TAC(a, genvar(type_of a)))
       (setify (find_terms (fun t -> can (term_match [] p) t) w)) THEN
     REPEAT GEN_TAC) g) pats;;

(* AESE with a zero key of a word in all four columns: SubWord of it in
   each, since ShiftRows rotates rows whose bytes are all equal. The
   expansions' SubWord. *)
let AESV8_AESE_SPLAT = prove
 (`!w:int32. aese (word_join (word_join w w:int64) (word_join w w:int64)) (word 0) =
             word_join (word_join (aes_subword w) (aes_subword w):int64)
                       (word_join (aes_subword w) (aes_subword w):int64)`,
  GEN_TAC THEN
  REWRITE_TAC[aese; aes_sub_bytes; aes_sub_bytes_select; aes_shift_rows;
              word_join_list_16_8; aes_subword; WORD_XOR_0] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  AESV8_ATOMS_TAC [`aes_sub_byte joined_GF2 x`] THEN BITBLAST_TAC);;

let AESV8_ATOM_PATS =
  [`aes_subword x`; `FST (p:int128#int128)`; `SND (p:int128#int128)`;
   `FST (p:int128#int64)`; `SND (p:int128#int64)`; `aesv8_key128 k n`];;

(* Rewrites the goal's AESE, whose operand the bit-blaster proves is the
   SubWord operand on the right in every column, by AESV8_AESE_SPLAT. *)
let AESV8_AESE_FOLD_TAC : tactic = fun (asl,w as gl) ->
  let ax = find_term (fun t -> match t with
      Comb(Comb(Const("aese",_),_),Comb(Const("word",_),z)) -> z = `0`
    | _ -> false) (lhand w) in
  let x = rand(rator ax) in
  let w0 = rand(find_term (fun t -> match t with
      Comb(Const("aes_subword",_),_) -> true | _ -> false) (rand w)) in
  let splat = subst [w0,`w0:int32`]
    `word_join (word_join (w0:int32) w0:int64) (word_join w0 w0:int64):int128` in
  let eq = prove(mk_eq(x,splat), AESV8_ATOMS_TAC AESV8_ATOM_PATS THEN BITBLAST_TAC) in
  REWRITE_TAC[eq; AESV8_AESE_SPLAT] gl;;

(* Proves a register's value after a step is the round key the spec's
   step gives, unfolding it one step by unfold at the numeral path
   reaches. *)
let AESV8_KEY_STEP_TAC path unfold =
  CONV_TAC(RAND_CONV(path num_CONV)) THEN
  GEN_REWRITE_TAC RAND_CONV [unfold] THEN
  CONV_TAC(RAND_CONV(ONCE_DEPTH_CONV(fun t ->
    if is_comb t && rator t = `SUC` then NUM_SUC_CONV t else failwith ""))) THEN
  REWRITE_TAC[aesv8_next_key; aesv8_rot_sub; aesv8_rcon] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  AESV8_AESE_FOLD_TAC THEN
  AESV8_ATOMS_TAC AESV8_ATOM_PATS THEN BITBLAST_TAC;;

(* AES-192 keeps its last two words in Q8's low half: replaces that half by
   target, proving it with prf, and forgets the high half, which the next
   step reads nothing of. *)
let AESV8_KEY192_D_TAC target (prf:tactic) : tactic = fun (asl,w as gl) ->
  let q8 = `Q8:(aarch32state,int128)component` in
  let th = find (fun th -> let c = concl th in is_eq c &&
     (try rand(rator(lhand c)) = q8 with Failure _ -> false)) (map snd asl) in
  let v = rand(concl th) in
  let lo = mk_comb(mk_comb(`word_subword:int128->num#num->int64`, v), `0,64`) in
  let hi = mk_comb(mk_comb(`word_subword:int128->num#num->int64`, v), `64,64`) in
  (SUBGOAL_THEN (mk_eq(lo,target)) (fun eq ->
     REPLACE_READ_TAC q8 (mk_comb(mk_comb(`word_join:int64->int64->int128`, hi), target))
       (GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM eq] THEN
        REWRITE_TAC[AARCH32_JOIN_HALVES])) THENL
   [prf; ALL_TAC] THEN
   FIRST_X_ASSUM(fun th -> match concl th with
       Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c'),_)),
            Comb(Comb(Const("word_join",_),h),_)) when c' = q8 ->
         MP_TAC th THEN SPEC_TAC(h,genvar(type_of h)) THEN GEN_TAC THEN DISCH_TAC
     | _ -> failwith "AESV8_KEY192_D_TAC")) gl;;

(* The round keys in memory are the schedule's, from the 64-bit halves the
   stores wrote. *)
let AESV8_KEY_MEMORY_TAC : tactic =
  REWRITE_TAC[aesv8_key_schedule] THEN
  TRY(FIRST_ASSUM(fun th ->
        if can (term_match [] `k DIV 2 EXP 128 = kh`) (concl th)
        then REWRITE_TAC[th] else NO_TAC)) THEN
  CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
  SIMP_TAC[EL_LIST_OF_SEQ] THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); WORD_ADD_ADD_WORD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN AESV8_ATOMS_TAC AESV8_ATOM_PATS THEN BITBLAST_TAC;;

(* ------------------------------------------------------------------------- *)
(* aes_hw_set_encrypt_key.                                                   *)
(* ------------------------------------------------------------------------- *)

let AES_HW_SET_KEY_INIT_TAC =
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst AES_HW_SET_KEY_EXEC;
              NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  (* A VTBL writes a D half, which keeps a Q register's value only if it
     has one to keep. *)
  GHOST_INTRO_TAC `q10:int128` `read Q10` THEN
  GHOST_INTRO_TAC `q8:int128` `read Q8` THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th ->
    if fst(strip_comb(concl th)) =
       `aligned_bytes_loaded:aarch32state->int32->byte list->bool`
    then MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th)) AES_HW_SET_KEY_CONSTS
    else NO_TAC);;

(* AES-128: ten steps of a round key each, eight in the loop. *)
let AES_HW_SET_KEY_128_TAC =
  let round r a b =
    AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC (a--b) THEN
    REPLACE_EVERY_TAC `Q3`
      (mk_comb(`aesv8_key128 (word k)`, mk_small_numeral (r + 1)))
      (AESV8_KEY_STEP_TAC RAND_CONV (CONJUNCT2 aesv8_key128)) THEN
    FORGET_READS_TAC [`Q9`; `Q10`] in
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP READ_BYTES128_HALVES o
                MATCH_MP (CONJUNCT1 READ_BYTES_WORD)) THEN
  AES_HW_SET_KEY_START_TAC 19 THEN
  REPLACE_EVERY_TAC `Q3` `aesv8_key128 (word k) 0`
    (REWRITE_TAC[aesv8_key128; AARCH32_JOIN_HALVES]) THEN
  MAP_EVERY (fun r -> round r (20 + 15 * r) (34 + 15 * r)) (0--7) THEN
  AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC [140] THEN
  round 8 141 153 THEN round 9 154 165 THEN
  AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC (166--172);;

(* AES-192: eight steps of six words each, in Q3 and Q8's low half. *)
let AES_HW_SET_KEY_192_TAC =
  let p f n = parse_term (f ^ " (aesv8_key192 (word k) (word kh) " ^
                          string_of_int n ^ ")") in
  let round j a =
    AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC (a--(a+20)) THEN
    REPLACE_EVERY_TAC `Q3` (p "FST" (j + 1))
      (AESV8_KEY_STEP_TAC (RAND_CONV o RAND_CONV) AESV8_KEY192_FST) THEN
    AESV8_KEY192_D_TAC (p "SND" (j + 1))
      (AESV8_KEY_STEP_TAC (RAND_CONV o RAND_CONV) AESV8_KEY192_SND) THEN
    FORGET_READS_TAC [`Q9`; `Q10`] in
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    (REWRITE_RULE[ARITH_RULE `16 + 8 = 24`]
       (SPECL [`ukey:int32`; `8`] READ_KEY_SPLIT))) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP READ_BYTES128_HALVES)
    (ASSUME_TAC o MATCH_MP (CONJUNCT2 READ_BYTES_WORD))) THEN
  ABBREV_TAC `kh = k DIV 2 EXP 128` THEN
  AES_HW_SET_KEY_START_TAC 24 THEN
  REPLACE_EVERY_TAC `Q3` (p "FST" 0)
    (REWRITE_TAC[aesv8_key192; AARCH32_JOIN_HALVES]) THEN
  AESV8_KEY192_D_TAC (p "SND" 0)
    (REWRITE_TAC[aesv8_key192] THEN
     CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[]) THEN
  MAP_EVERY (fun j -> round j (25 + 21 * j)) (0--7) THEN
  AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC (193--198);;

(* AES-256: seven steps of two round keys each, in Q3 and Q8, the last
   leaving Q8's. *)
let AES_HW_SET_KEY_256_TAC =
  let p f n = parse_term (f ^ " (aesv8_key256 (word k) (word kh) " ^
                          string_of_int n ^ ")") in
  let round s a =
    AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC (a--(a+15)) THEN
    REPLACE_EVERY_TAC `Q3` (p "FST" (s + 1))
      (AESV8_KEY_STEP_TAC (RAND_CONV o RAND_CONV) AESV8_KEY256_FST) THEN
    FORGET_READS_TAC [`Q9`; `Q10`] THEN
    (if s = 6 then ALL_TAC else
     AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC ((a+16)--(a+25)) THEN
     REPLACE_READ_TAC `Q8` (p "SND" (s + 1))
       (AESV8_KEY_STEP_TAC (RAND_CONV o RAND_CONV) AESV8_KEY256_SND) THEN
     FORGET_READS_TAC [`Q9`; `Q10`]) in
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    (REWRITE_RULE[ARITH_RULE `16 + 16 = 32`]
       (SPECL [`ukey:int32`; `16`] READ_KEY_SPLIT))) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP READ_BYTES128_HALVES)
    (STRIP_ASSUME_TAC o MATCH_MP READ_BYTES128_HALVES o
     MATCH_MP (CONJUNCT1 READ_BYTES_WORD))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_ADD_WORD]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  ABBREV_TAC `kh = k DIV 2 EXP 128` THEN
  AES_HW_SET_KEY_START_TAC 25 THEN
  REPLACE_EVERY_TAC `Q3` (p "FST" 0)
    (REWRITE_TAC[aesv8_key256; AARCH32_JOIN_HALVES]) THEN
  REPLACE_READ_TAC `Q8` (p "SND" 0)
    (REWRITE_TAC[aesv8_key256; AARCH32_JOIN_HALVES] THEN CONV_TAC NUM_REDUCE_CONV) THEN
  MAP_EVERY (fun s -> round s (26 + 26 * s)) (0--6) THEN
  AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC (198--200);;

(* The user key of nk = 4, 6, or 8 words at ukey is k; the routine writes
   its nk + 7 round keys at key, then nk + 6, the rounds, at key + 240, and
   returns 0. It leaves R2 at key + 240 and R12 at the rounds, which
   aes_hw_set_decrypt_key reads. The routine refuses a null pointer, which
   rind never passes. *)
let AES_HW_SET_ENCRYPT_KEY_CORRECT = prove
 (`!ukey nk key k pc.
     (nk = 4 \/ nk = 6 \/ nk = 8) /\ ~(ukey = word 0) /\ ~(key = word 0) /\
     aarch32_nowrap ukey (4 * nk) /\ aarch32_nowrap key 244 /\
     aarch32_nowrap (word pc) 0x2c0 /\ nonoverlapping (word pc,0x2c0) (key,244)
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) aes_hw_set_key_mc /\
               read PC s = word (pc + 0x40) /\
               C_ARGUMENTS [ukey; word (32 * nk); key] s /\
               read (memory :> bytes(ukey,4 * nk)) s = k)
          (\s. read PC s = word (pc + 0x254) /\ read R0 s = word 0 /\
               read R2 s = word_add key (word 240) /\ read R12 s = word (nk + 6) /\
               read (memory :> bytes32 (word_add key (word 240))) s = word (nk + 6) /\
               (!j. j < nk + 7
                    ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                        EL j (aesv8_key_schedule nk k)))
          (MAYCHANGE [PC; R0; R1; R2; R3; R12] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q8; Q9; Q10] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(key,244)] ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN AES_HW_SET_KEY_INIT_TAC THENL
   [AES_HW_SET_KEY_128_TAC; AES_HW_SET_KEY_192_TAC; AES_HW_SET_KEY_256_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN AESV8_KEY_MEMORY_TAC);;

let AES_HW_SET_ENCRYPT_KEY_SUBROUTINE_CORRECT = prove
 (`!ukey nk key k pc returnaddress.
     (nk = 4 \/ nk = 6 \/ nk = 8) /\ ~(ukey = word 0) /\ ~(key = word 0) /\
     aarch32_nowrap ukey (4 * nk) /\ aarch32_nowrap key 244 /\
     aarch32_nowrap (word pc) 0x2c0 /\ nonoverlapping (word pc,0x2c0) (key,244) /\
     aarch32_bx_target returnaddress
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) aes_hw_set_key_mc /\
               read PC s = word (pc + 0x40) /\
               read LR s = returnaddress /\
               C_ARGUMENTS [ukey; word (32 * nk); key] s /\
               read (memory :> bytes(ukey,4 * nk)) s = k)
          (\s. read PC s = returnaddress /\ C_RETURN s = word 0 /\
               read (memory :> bytes32 (word_add key (word 240))) s = word (nk + 6) /\
               (!j. j < nk + 7
                    ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                        EL j (aesv8_key_schedule nk k)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(key,244)])`,
  REWRITE_TAC[fst AES_HW_SET_KEY_EXEC] THEN
  AARCH32_ADD_RETURN_NOSTACK_TAC AES_HW_SET_KEY_EXEC
    (REWRITE_RULE[fst AES_HW_SET_KEY_EXEC] AES_HW_SET_ENCRYPT_KEY_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* aes_hw_set_decrypt_key.                                                   *)
(* ------------------------------------------------------------------------- *)

(* The decryption schedule in memory, from the 64-bit halves the stores
   wrote. *)
let AESV8_DEC_KEY_MEMORY_TAC : tactic =
  REWRITE_TAC[aesv8_dec_key_schedule] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[EL_LIST_OF_SEQ] THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); WORD_ADD_ADD_WORD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES];;

(* After the bl into aes_hw_set_encrypt_key, which the theorem above
   covers, the routine swaps the schedule's round keys end for end,
   applying AESIMC to all but the outer two, nk / 2 + 2 pairs in its loop
   and the middle one after it. *)
let AES_HW_SET_DECRYPT_KEY_TAC nk =
  let iters = nk / 2 + 2 in
  ENSURES_INIT_TAC "s0" THEN
  (* The return address the bl leaves, an A32 one. *)
  SUBGOAL_THEN `aarch32_bx_target (word (pc + 0x268):int32)` ASSUME_TAC THENL
   [REWRITE_TAC[aarch32_bx_target] THEN DISJ1_TAC THEN
    REWRITE_TAC[WORD_ADD] THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN CONJ_TAC THENL
     [ASM_MESON_TAC[aligned_bytes_loaded_aligned];
      REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC [1] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "ensures"
    with Failure _ -> false)) THEN
  AARCH32_BIGSTEP_TAC AES_HW_SET_KEY_EXEC "s2" THEN
  AESV8_KEY_HALVES_TAC (nk + 7) THEN
  AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC (3--12) THEN
  MAP_EVERY (fun i ->
    AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC ((13 + 8 * i)--(19 + 8 * i)) THEN
    AARCH32_NOWRAP_CMP_TAC THEN
    AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC [20 + 8 * i]) (0--(iters - 1)) THEN
  AARCH32_STEPS_TAC AES_HW_SET_KEY_EXEC ((13 + 8 * iters)--(16 + 8 * iters)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN AESV8_DEC_KEY_MEMORY_TAC;;

(* From after its prologue's push to before its epilogue's pop, under the
   encryption key theorem's conditions, aes_hw_set_decrypt_key writes the
   decryption schedule and returns 0. *)
let AES_HW_SET_DECRYPT_KEY_CORRECT = prove
 (`!ukey nk key k pc.
     (nk = 4 \/ nk = 6 \/ nk = 8) /\ ~(ukey = word 0) /\ ~(key = word 0) /\
     aarch32_nowrap ukey (4 * nk) /\ aarch32_nowrap key 244 /\
     aarch32_nowrap (word pc) 0x2c0 /\ nonoverlapping (word pc,0x2c0) (key,244)
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) aes_hw_set_key_mc /\
               read PC s = word (pc + 0x264) /\
               C_ARGUMENTS [ukey; word (32 * nk); key] s /\
               read (memory :> bytes(ukey,4 * nk)) s = k)
          (\s. read PC s = word (pc + 0x2bc) /\ read R0 s = word 0 /\
               read (memory :> bytes32 (word_add key (word 240))) s = word (nk + 6) /\
               (!j. j < nk + 7
                    ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                        EL j (aesv8_dec_key_schedule nk k)))
          (MAYCHANGE [PC; R0; R1; R2; R3; R4; R12; LR] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q8; Q9; Q10] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(key,244)] ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP (SPECL [`ukey:int32`; `nk:num`; `key:int32`; `k:num`; `pc:num`]
                       AES_HW_SET_ENCRYPT_KEY_CORRECT) th) THEN
    MP_TAC th) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst AES_HW_SET_KEY_EXEC;
              NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THENL
   [AES_HW_SET_DECRYPT_KEY_TAC 4; AES_HW_SET_DECRYPT_KEY_TAC 6;
    AES_HW_SET_DECRYPT_KEY_TAC 8]);;

let AES_HW_SET_DECRYPT_KEY_SUBROUTINE_CORRECT = prove
 (`!ukey nk key k pc stackpointer returnaddress.
     (nk = 4 \/ nk = 6 \/ nk = 8) /\ ~(ukey = word 0) /\ ~(key = word 0) /\
     aarch32_nowrap ukey (4 * nk) /\ aarch32_nowrap key 244 /\
     aarch32_nowrap (word pc) 0x2c0 /\ nonoverlapping (word pc,0x2c0) (key,244) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     aarch32_nowrap (word_sub stackpointer (word 8)) 8 /\
     ALL (nonoverlapping (word_sub stackpointer (word 8),8))
         [word pc,0x2c0; ukey,4 * nk; key,244]
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) aes_hw_set_key_mc /\
               read PC s = word (pc + 0x260) /\
               read SP s = stackpointer /\
               read LR s = returnaddress /\
               C_ARGUMENTS [ukey; word (32 * nk); key] s /\
               read (memory :> bytes(ukey,4 * nk)) s = k)
          (\s. read PC s = returnaddress /\ C_RETURN s = word 0 /\
               read (memory :> bytes32 (word_add key (word 240))) s = word (nk + 6) /\
               (!j. j < nk + 7
                    ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                        EL j (aesv8_dec_key_schedule nk k)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(key,244)] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 8),8)])`,
  REWRITE_TAC[fst AES_HW_SET_KEY_EXEC] THEN
  AARCH32_ADD_RETURN_STACK_TAC AES_HW_SET_KEY_EXEC
    (REWRITE_RULE[fst AES_HW_SET_KEY_EXEC] AES_HW_SET_DECRYPT_KEY_CORRECT)
    `[R4]` 8);;

(* ------------------------------------------------------------------------- *)
(* Traces.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* From aes_hw_set_encrypt_key's entry to its return, as its own caller or
   aes_hw_set_decrypt_key's bl calls it: the trace, the argument checks'
   branches, the loads of the user key and the round constants, the stores
   of the round keys and the rounds, and the branches, is a function of
   the addresses, the key length, pc, and the return address. It leaves
   R0, R2, and R12 as the functional theorem says, which
   aes_hw_set_decrypt_key reads. *)
let AES_HW_SET_ENCRYPT_KEY_CALL_SAFE = prove
 (`!nk. nk = 4 \/ nk = 6 \/ nk = 8
        ==> ?f_events. !e ukey key pc returnaddress.
          ~(ukey = word 0) /\ ~(key = word 0) /\
          aarch32_nowrap ukey (4 * nk) /\ aarch32_nowrap key 244 /\
          aarch32_nowrap (word pc) 0x2c0 /\ nonoverlapping (word pc,0x2c0) (key,244) /\
          aarch32_bx_target returnaddress
          ==> ensures aarch32
               (\s. aligned_bytes_loaded s (word pc) aes_hw_set_key_mc /\
                    read PC s = word (pc + 0x40) /\
                    read LR s = returnaddress /\
                    C_ARGUMENTS [ukey; word (32 * nk); key] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\ read R0 s = word 0 /\
                    read R2 s = word_add key (word 240) /\
                    read R12 s = word (nk + 6) /\
                    ?e2. read events s = APPEND e2 e /\
                         e2 = f_events ukey key pc returnaddress /\
                         memaccess_inbounds e2 [word pc,0x2c0; ukey,4 * nk] [key,244])
               (MAYCHANGE [PC; R0; R1; R2; R3; R12] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q8; Q9; Q10] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(key,244)] ,,
                MAYCHANGE [events])`,
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THENL
  map (fun steps ->
    META_EXISTS_TAC THEN
    REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst AES_HW_SET_KEY_EXEC;
                NONOVERLAPPING_CLAUSES] THEN
    REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    AARCH32_TRACE_STEPS_TAC AES_HW_SET_KEY_EXEC (1--2) THEN AES_HW_SET_KEY_FLAGS_TAC THEN
    AARCH32_TRACE_STEPS_TAC AES_HW_SET_KEY_EXEC (3--4) THEN AES_HW_SET_KEY_FLAGS_TAC THEN
    AARCH32_TRACE_STEPS_TAC AES_HW_SET_KEY_EXEC (5--steps) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC)
  [173; 199; 201]);;

(* The trace is a function of the addresses, the key length, pc, and the
   return address, and every access lands inside the user key, the round
   constants, or the schedule. *)
let AES_HW_SET_ENCRYPT_KEY_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!nk ukey key pc returnaddress.
     (nk = 4 \/ nk = 6 \/ nk = 8) /\ ~(ukey = word 0) /\ ~(key = word 0) /\
     aarch32_nowrap ukey (4 * nk) /\ aarch32_nowrap key 244 /\
     aarch32_nowrap (word pc) 0x2c0 /\ nonoverlapping (word pc,0x2c0) (key,244) /\
     aarch32_bx_target returnaddress
     ==> ?delta. !e. ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) aes_hw_set_key_mc /\
               read PC s = word (pc + 0x40) /\
               read LR s = returnaddress /\
               C_ARGUMENTS [ukey; word (32 * nk); key] s /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               read events s = APPEND delta e /\
               memaccess_inbounds delta [word pc,0x2c0; ukey,4 * nk] [key,244])
          (\s s'. T)`,
  REWRITE_TAC[C_ARGUMENTS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP AES_HW_SET_ENCRYPT_KEY_CALL_SAFE) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f_events_callee:int32->int32->num->int32->aarch32_uarch_event list`
    (LABEL_TAC "callee")) THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "callee" (MP_TAC o SPECL
    [`read events s0`; `ukey:int32`; `key:int32`; `pc:num`; `returnaddress:int32`]) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst AES_HW_SET_KEY_EXEC] THEN
  AARCH32_BIGSTEP_TAC AES_HW_SET_KEY_EXEC "s1" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

(* aes_hw_set_decrypt_key: its push of R4 and LR into the 8 bytes below
   SP, its call of aes_hw_set_encrypt_key, its swap of the round keys end
   for end (the first and last before the loop, nk / 2 + 2 pairs in it,
   then the middle key), and its pop. The trace is
   a function of the addresses, the key length, SP, pc, and the return
   address. *)
let AES_HW_SET_DECRYPT_KEY_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!nk ukey key pc stackpointer returnaddress.
     (nk = 4 \/ nk = 6 \/ nk = 8) /\ ~(ukey = word 0) /\ ~(key = word 0) /\
     aarch32_nowrap ukey (4 * nk) /\ aarch32_nowrap key 244 /\
     aarch32_nowrap (word pc) 0x2c0 /\ nonoverlapping (word pc,0x2c0) (key,244) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     aarch32_nowrap (word_sub stackpointer (word 8)) 8 /\
     ALL (nonoverlapping (word_sub stackpointer (word 8),8))
         [word pc,0x2c0; ukey,4 * nk; key,244]
     ==> ?delta. !e. ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) aes_hw_set_key_mc /\
               read PC s = word (pc + 0x260) /\
               read SP s = stackpointer /\
               read LR s = returnaddress /\
               C_ARGUMENTS [ukey; word (32 * nk); key] s /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               read events s = APPEND delta e /\
               memaccess_inbounds delta
                 [word pc,0x2c0; ukey,4 * nk; key,244; word_sub stackpointer (word 8),8]
                 [key,244; word_sub stackpointer (word 8),8])
          (\s s'. T)`,
  REWRITE_TAC[C_ARGUMENTS; ALL; fst AES_HW_SET_KEY_EXEC] THEN
  MAP_EVERY X_GEN_TAC [`nk:num`; `ukey:int32`; `key:int32`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 8 THEN X_GEN_TAC `stk:int32` THEN X_GEN_TAC `ret:int32` THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP AES_HW_SET_ENCRYPT_KEY_CALL_SAFE (CONJUNCT1 th)) THEN
    MP_TAC th) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN
    `f_events_callee:int32->int32->num->int32->aarch32_uarch_event list`
    (LABEL_TAC "callee")) THENL
  map (fun nk ->
    let iters = nk / 2 + 2 in
    SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aarch32_bx_target (word (pc + 0x268):int32)` ASSUME_TAC THENL
     [REWRITE_TAC[aarch32_bx_target] THEN DISJ1_TAC THEN
      REWRITE_TAC[WORD_ADD] THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN CONJ_TAC THENL
       [ASM_MESON_TAC[aligned_bytes_loaded_aligned];
        REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
        CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    AARCH32_TRACE_STEPS_TAC AES_HW_SET_KEY_EXEC (1--2) THEN
    REMOVE_THEN "callee" (MP_TAC o SPECL
      [`read events s2`; `ukey:int32`; `key:int32`; `pc:num`; `word (pc + 0x268):int32`]) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
    AARCH32_BIGSTEP_TAC AES_HW_SET_KEY_EXEC "s3" THEN
    AARCH32_TRACE_STEPS_TAC AES_HW_SET_KEY_EXEC (4--12) THEN
    MAP_EVERY (fun i ->
      AARCH32_TRACE_STEPS_TAC AES_HW_SET_KEY_EXEC ((13 + 8 * i)--(19 + 8 * i)) THEN
      AARCH32_NOWRAP_CMP_TAC THEN
      AARCH32_TRACE_STEPS_TAC AES_HW_SET_KEY_EXEC [20 + 8 * i]) (0--(iters - 1)) THEN
    AARCH32_TRACE_STEPS_TAC AES_HW_SET_KEY_EXEC ((13 + 8 * iters)--(17 + 8 * iters)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC])
  [4; 6; 8]));;
