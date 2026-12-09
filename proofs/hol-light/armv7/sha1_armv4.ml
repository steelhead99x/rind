(*
 * Copyright 2007-2016 The OpenSSL Project Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *)

(* The three entries share the round constants between the integer and NEON
   routines. Bind the whole range and all three entry offsets to the release
   object, including the padding before the crypto-extension routine. *)
needs "aarch32/proofs/base.ml";;
needs "aarch32/proofs/consttime.ml";;
needs "armv7/lib.ml";;
needs "sha1_spec.ml";;

let sha1_armv4_mc = define_assert_word_list "sha1_armv4_mc"
  (term_of_bytes (load_file "armv7/sha1_armv4.bin"))
[
  0xe92d5ff0; (* push {r4, r5, r6, r7, r8, r9, r10, r11, r12, lr} *)
  0xe0812302; (* add r2, r1, r2, lsl #6 *)
  0xe89000f8; (* ldm r0, {r3, r4, r5, r6, r7} *)
  0xe59f84ec; (* ldr r8, [pc, #0x4ec] *)
  0xe1a0e00d; (* mov lr, sp *)
  0xe24dd03c; (* sub sp, sp, #60 *)
  0xe1a05f65; (* ror r5, r5, #30 *)
  0xe1a06f66; (* ror r6, r6, #30 *)
  0xe1a07f67; (* ror r7, r7, #30 *)
  0xe4919004; (* ldr r9, [r1], #4 *)
  0xe0887167; (* add r7, r8, r7, ror #2 *)
  0xe025a006; (* eor r10, r5, r6 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe6bf9f39; (* rev r9, r9 *)
  0xe004a16a; (* and r10, r4, r10, ror #2 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe02aa166; (* eor r10, r10, r6, ror #2 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe087700a; (* add r7, r7, r10 *)
  0xe4919004; (* ldr r9, [r1], #4 *)
  0xe0886166; (* add r6, r8, r6, ror #2 *)
  0xe024a005; (* eor r10, r4, r5 *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe6bf9f39; (* rev r9, r9 *)
  0xe003a16a; (* and r10, r3, r10, ror #2 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe02aa165; (* eor r10, r10, r5, ror #2 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe4919004; (* ldr r9, [r1], #4 *)
  0xe0885165; (* add r5, r8, r5, ror #2 *)
  0xe023a004; (* eor r10, r3, r4 *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe6bf9f39; (* rev r9, r9 *)
  0xe007a16a; (* and r10, r7, r10, ror #2 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe02aa164; (* eor r10, r10, r4, ror #2 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe085500a; (* add r5, r5, r10 *)
  0xe4919004; (* ldr r9, [r1], #4 *)
  0xe0884164; (* add r4, r8, r4, ror #2 *)
  0xe027a003; (* eor r10, r7, r3 *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe6bf9f39; (* rev r9, r9 *)
  0xe006a16a; (* and r10, r6, r10, ror #2 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe02aa163; (* eor r10, r10, r3, ror #2 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe084400a; (* add r4, r4, r10 *)
  0xe4919004; (* ldr r9, [r1], #4 *)
  0xe0883163; (* add r3, r8, r3, ror #2 *)
  0xe026a007; (* eor r10, r6, r7 *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe6bf9f39; (* rev r9, r9 *)
  0xe005a16a; (* and r10, r5, r10, ror #2 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe02aa167; (* eor r10, r10, r7, ror #2 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe083300a; (* add r3, r3, r10 *)
  0xe13e000d; (* teq lr, sp *)
  0x1affffcb; (* bne 0x24 *)
  0xe24dd064; (* sub sp, sp, #100 *)
  0xe4919004; (* ldr r9, [r1], #4 *)
  0xe0887167; (* add r7, r8, r7, ror #2 *)
  0xe025a006; (* eor r10, r5, r6 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe6bf9f39; (* rev r9, r9 *)
  0xe004a16a; (* and r10, r4, r10, ror #2 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe02aa166; (* eor r10, r10, r6, ror #2 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe087700a; (* add r7, r7, r10 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0886166; (* add r6, r8, r6, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe024a005; (* eor r10, r4, r5 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe003a16a; (* and r10, r3, r10, ror #2 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe02aa165; (* eor r10, r10, r5, ror #2 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0885165; (* add r5, r8, r5, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe023a004; (* eor r10, r3, r4 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe007a16a; (* and r10, r7, r10, ror #2 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe02aa164; (* eor r10, r10, r4, ror #2 *)
  0xe085500a; (* add r5, r5, r10 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0884164; (* add r4, r8, r4, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe027a003; (* eor r10, r7, r3 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe006a16a; (* and r10, r6, r10, ror #2 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe02aa163; (* eor r10, r10, r3, ror #2 *)
  0xe084400a; (* add r4, r4, r10 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0883163; (* add r3, r8, r3, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe026a007; (* eor r10, r6, r7 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe005a16a; (* and r10, r5, r10, ror #2 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe02aa167; (* eor r10, r10, r7, ror #2 *)
  0xe083300a; (* add r3, r3, r10 *)
  0xe59f82dc; (* ldr r8, [pc, #0x2dc] *)
  0xe37d0000; (* cmn sp, #0 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0887167; (* add r7, r8, r7, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe025a006; (* eor r10, r5, r6 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe024a16a; (* eor r10, r4, r10, ror #2 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe087700a; (* add r7, r7, r10 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0886166; (* add r6, r8, r6, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe024a005; (* eor r10, r4, r5 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe023a16a; (* eor r10, r3, r10, ror #2 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0885165; (* add r5, r8, r5, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe023a004; (* eor r10, r3, r4 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe027a16a; (* eor r10, r7, r10, ror #2 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe085500a; (* add r5, r5, r10 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0884164; (* add r4, r8, r4, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe027a003; (* eor r10, r7, r3 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe026a16a; (* eor r10, r6, r10, ror #2 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe084400a; (* add r4, r4, r10 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0883163; (* add r3, r8, r3, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe026a007; (* eor r10, r6, r7 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe025a16a; (* eor r10, r5, r10, ror #2 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe083300a; (* add r3, r3, r10 *)
  0xe13e000d; (* teq lr, sp *)
  0x1affffb2; (* bne 0x228 *)
  0x2a00005c; (* bhs 0x4d4 *)
  0xe59f81a0; (* ldr r8, [pc, #0x1a0] *)
  0xe24dd050; (* sub sp, sp, #80 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0887167; (* add r7, r8, r7, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe025a006; (* eor r10, r5, r6 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe004a16a; (* and r10, r4, r10, ror #2 *)
  0xe005b006; (* and r11, r5, r6 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe087700a; (* add r7, r7, r10 *)
  0xe087716b; (* add r7, r7, r11, ror #2 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0886166; (* add r6, r8, r6, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe024a005; (* eor r10, r4, r5 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe003a16a; (* and r10, r3, r10, ror #2 *)
  0xe004b005; (* and r11, r4, r5 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe086616b; (* add r6, r6, r11, ror #2 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0885165; (* add r5, r8, r5, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe023a004; (* eor r10, r3, r4 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe007a16a; (* and r10, r7, r10, ror #2 *)
  0xe003b004; (* and r11, r3, r4 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe085500a; (* add r5, r5, r10 *)
  0xe085516b; (* add r5, r5, r11, ror #2 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0884164; (* add r4, r8, r4, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe027a003; (* eor r10, r7, r3 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe006a16a; (* and r10, r6, r10, ror #2 *)
  0xe007b003; (* and r11, r7, r3 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe084400a; (* add r4, r4, r10 *)
  0xe084416b; (* add r4, r4, r11, ror #2 *)
  0xe59e903c; (* ldr r9, [lr, #0x3c] *)
  0xe59ea034; (* ldr r10, [lr, #0x34] *)
  0xe59eb01c; (* ldr r11, [lr, #0x1c] *)
  0xe0883163; (* add r3, r8, r3, ror #2 *)
  0xe59ec008; (* ldr r12, [lr, #0x8] *)
  0xe029900a; (* eor r9, r9, r10 *)
  0xe02bb00c; (* eor r11, r11, r12 *)
  0xe026a007; (* eor r10, r6, r7 *)
  0xe1a09fe9; (* ror r9, r9, #31 *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe0299feb; (* eor r9, r9, r11, ror #31 *)
  0xe52e9004; (* str r9, [lr, #-0x4]! *)
  0xe005a16a; (* and r10, r5, r10, ror #2 *)
  0xe006b007; (* and r11, r6, r7 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe083300a; (* add r3, r3, r10 *)
  0xe083316b; (* add r3, r3, r11, ror #2 *)
  0xe13e000d; (* teq lr, sp *)
  0x1affffa8; (* bne 0x368 *)
  0xe59f8040; (* ldr r8, [pc, #0x40] *)
  0xe24dd050; (* sub sp, sp, #80 *)
  0xe35d0000; (* cmp sp, #0 *)
  0xeaffff54; (* b 0x228 *)
  0xe28ddd05; (* add sp, sp, #320 *)
  0xe8901f00; (* ldm r0, {r8, r9, r10, r11, r12} *)
  0xe0883003; (* add r3, r8, r3 *)
  0xe0894004; (* add r4, r9, r4 *)
  0xe08a5165; (* add r5, r10, r5, ror #2 *)
  0xe08b6166; (* add r6, r11, r6, ror #2 *)
  0xe08c7167; (* add r7, r12, r7, ror #2 *)
  0xe88000f8; (* stm r0, {r3, r4, r5, r6, r7} *)
  0xe1310002; (* teq r1, r2 *)
  0x1afffec3; (* bne 0xc *)
  0xe8bd9ff0; (* pop {r4, r5, r6, r7, r8, r9, r10, r11, r12, pc} *)
  0x5a827999; (* K[0] *)
  0x6ed9eba1; (* K[1] *)
  0x8f1bbcdc; (* K[2] *)
  0xca62c1d6; (* K[3] *)
  0xe92d5ff0; (* push {r4, r5, r6, r7, r8, r9, r10, r11, r12, lr} *)
  0xe0812302; (* add r2, r1, r2, lsl #6 *)
  0xe1a0e00d; (* mov lr, sp *)
  0xe24dc040; (* sub r12, sp, #64 *)
  0xe24f8028; (* sub r8, pc, #40 *)
  0xe3ccc00f; (* bic r12, r12, #15 *)
  0xe89000f8; (* ldm r0, {r3, r4, r5, r6, r7} *)
  0xe1a0d00c; (* mov sp, r12 *)
  0xf421020d; (* vld1.8 {d0, d1, d2, d3}, [r1]! *)
  0xf34ee1fe; (* veor q15, q15, q15 *)
  0xf421420d; (* vld1.8 {d4, d5, d6, d7}, [r1]! *)
  0xf4e8ccbd; (* vld1.32 {d28[], d29[]}, [r8:32]! *)
  0xf3b000c0; (* vrev32.8 q0, q0 *)
  0xf3b020c2; (* vrev32.8 q1, q1 *)
  0xf3b040c4; (* vrev32.8 q2, q2 *)
  0xf260086c; (* vadd.i32 q8, q0, q14 *)
  0xf3b060c6; (* vrev32.8 q3, q3 *)
  0xf262286c; (* vadd.i32 q9, q1, q14 *)
  0xf44c0aad; (* vst1.32 {d16, d17}, [r12:128]! *)
  0xf264486c; (* vadd.i32 q10, q2, q14 *)
  0xf44c2aad; (* vst1.32 {d18, d19}, [r12:128]! *)
  0xf44c4aad; (* vst1.32 {d20, d21}, [r12:128]! *)
  0xe59d9000; (* ldr r9, [sp] *)
  0xf2f00842; (* vext.64 q8, q0, q1, #0x1 *)
  0xe1c6a004; (* bic r10, r6, r4 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe005b004; (* and r11, r5, r4 *)
  0xf266a86c; (* vadd.i32 q13, q3, q14 *)
  0xe59d9004; (* ldr r9, [sp, #0x4] *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xf2f6846e; (* vext.32 q12, q3, q15, #0x1 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xf34001d0; (* veor q8, q8, q0 *)
  0xe1c5a003; (* bic r10, r5, r3 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xf34881d4; (* veor q12, q12, q2 *)
  0xe004b003; (* and r11, r4, r3 *)
  0xe59d9008; (* ldr r9, [sp, #0x8] *)
  0xf34881f0; (* veor q12, q12, q8 *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe24cc040; (* sub r12, r12, #64 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xf2fea4e8; (* vext.32 q13, q15, q12, #0x1 *)
  0xe1c4a007; (* bic r10, r4, r7 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xf26808e8; (* vadd.i32 q8, q12, q12 *)
  0xe003b007; (* and r11, r3, r7 *)
  0xe59d900c; (* ldr r9, [sp, #0xc] *)
  0xf3e10478; (* vsri.32 q8, q12, #0x1f *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xf3e2807a; (* vshr.u32 q12, q13, #0x1e *)
  0xe085500b; (* add r5, r5, r11 *)
  0xe1c3a006; (* bic r10, r3, r6 *)
  0xf2e2a57a; (* vshl.i32 q13, q13, #0x2 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe007b006; (* and r11, r7, r6 *)
  0xf34001f8; (* veor q8, q8, q12 *)
  0xe59d9010; (* ldr r9, [sp, #0x10] *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xf34001fa; (* veor q8, q8, q13 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xf2f22844; (* vext.64 q9, q1, q2, #0x1 *)
  0xe1c7a005; (* bic r10, r7, r5 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe006b005; (* and r11, r6, r5 *)
  0xf260a8ec; (* vadd.i32 q13, q8, q14 *)
  0xe59d9014; (* ldr r9, [sp, #0x14] *)
  0xf4e8ccbd; (* vld1.32 {d28[], d29[]}, [r8:32]! *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xf2f084ee; (* vext.32 q12, q8, q15, #0x1 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xf34221d2; (* veor q9, q9, q1 *)
  0xe1c6a004; (* bic r10, r6, r4 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xf34881d6; (* veor q12, q12, q3 *)
  0xe005b004; (* and r11, r5, r4 *)
  0xe59d9018; (* ldr r9, [sp, #0x18] *)
  0xf34881f2; (* veor q12, q12, q9 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xf2fea4e8; (* vext.32 q13, q15, q12, #0x1 *)
  0xe1c5a003; (* bic r10, r5, r3 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xf26828e8; (* vadd.i32 q9, q12, q12 *)
  0xe004b003; (* and r11, r4, r3 *)
  0xe59d901c; (* ldr r9, [sp, #0x1c] *)
  0xf3e12478; (* vsri.32 q9, q12, #0x1f *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xf3e2807a; (* vshr.u32 q12, q13, #0x1e *)
  0xe086600b; (* add r6, r6, r11 *)
  0xe1c4a007; (* bic r10, r4, r7 *)
  0xf2e2a57a; (* vshl.i32 q13, q13, #0x2 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe003b007; (* and r11, r3, r7 *)
  0xf34221f8; (* veor q9, q9, q12 *)
  0xe59d9020; (* ldr r9, [sp, #0x20] *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xf34221fa; (* veor q9, q9, q13 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xf2f44846; (* vext.64 q10, q2, q3, #0x1 *)
  0xe1c3a006; (* bic r10, r3, r6 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe007b006; (* and r11, r7, r6 *)
  0xf262a8ec; (* vadd.i32 q13, q9, q14 *)
  0xe59d9024; (* ldr r9, [sp, #0x24] *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xf2f284ee; (* vext.32 q12, q9, q15, #0x1 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xf34441d4; (* veor q10, q10, q2 *)
  0xe1c7a005; (* bic r10, r7, r5 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xf34881f0; (* veor q12, q12, q8 *)
  0xe006b005; (* and r11, r6, r5 *)
  0xe59d9028; (* ldr r9, [sp, #0x28] *)
  0xf34881f4; (* veor q12, q12, q10 *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xf2fea4e8; (* vext.32 q13, q15, q12, #0x1 *)
  0xe1c6a004; (* bic r10, r6, r4 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xf26848e8; (* vadd.i32 q10, q12, q12 *)
  0xe005b004; (* and r11, r5, r4 *)
  0xe59d902c; (* ldr r9, [sp, #0x2c] *)
  0xf3e14478; (* vsri.32 q10, q12, #0x1f *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xf3e2807a; (* vshr.u32 q12, q13, #0x1e *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe1c5a003; (* bic r10, r5, r3 *)
  0xf2e2a57a; (* vshl.i32 q13, q13, #0x2 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe004b003; (* and r11, r4, r3 *)
  0xf34441f8; (* veor q10, q10, q12 *)
  0xe59d9030; (* ldr r9, [sp, #0x30] *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xf34441fa; (* veor q10, q10, q13 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xf2f66860; (* vext.64 q11, q3, q8, #0x1 *)
  0xe1c4a007; (* bic r10, r4, r7 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe003b007; (* and r11, r3, r7 *)
  0xf264a8ec; (* vadd.i32 q13, q10, q14 *)
  0xe59d9034; (* ldr r9, [sp, #0x34] *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xf2f484ee; (* vext.32 q12, q10, q15, #0x1 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xf34661d6; (* veor q11, q11, q3 *)
  0xe1c3a006; (* bic r10, r3, r6 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xf34881f2; (* veor q12, q12, q9 *)
  0xe007b006; (* and r11, r7, r6 *)
  0xe59d9038; (* ldr r9, [sp, #0x38] *)
  0xf34881f6; (* veor q12, q12, q11 *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xf2fea4e8; (* vext.32 q13, q15, q12, #0x1 *)
  0xe1c7a005; (* bic r10, r7, r5 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xf26868e8; (* vadd.i32 q11, q12, q12 *)
  0xe006b005; (* and r11, r6, r5 *)
  0xe59d903c; (* ldr r9, [sp, #0x3c] *)
  0xf3e16478; (* vsri.32 q11, q12, #0x1f *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xf3e2807a; (* vshr.u32 q12, q13, #0x1e *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe1c6a004; (* bic r10, r6, r4 *)
  0xf2e2a57a; (* vshl.i32 q13, q13, #0x2 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe005b004; (* and r11, r5, r4 *)
  0xf34661f8; (* veor q11, q11, q12 *)
  0xe59d9000; (* ldr r9, [sp] *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xf34661fa; (* veor q11, q11, q13 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xf2f488e6; (* vext.64 q12, q10, q11, #0x1 *)
  0xe1c5a003; (* bic r10, r5, r3 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe004b003; (* and r11, r4, r3 *)
  0xf3000170; (* veor q0, q0, q8 *)
  0xe59d9004; (* ldr r9, [sp, #0x4] *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xf3000152; (* veor q0, q0, q1 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xf266a8ec; (* vadd.i32 q13, q11, q14 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xe1c4a007; (* bic r10, r4, r7 *)
  0xf34881d0; (* veor q12, q12, q0 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe003b007; (* and r11, r3, r7 *)
  0xf3a20078; (* vshr.u32 q0, q12, #0x1e *)
  0xe59d9008; (* ldr r9, [sp, #0x8] *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe24cc040; (* sub r12, r12, #64 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xf3a20578; (* vsli.32 q0, q12, #0x2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xe1c3a006; (* bic r10, r3, r6 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe007b006; (* and r11, r7, r6 *)
  0xe59d900c; (* ldr r9, [sp, #0xc] *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xe1c7a005; (* bic r10, r7, r5 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe006b005; (* and r11, r6, r5 *)
  0xe59d9010; (* ldr r9, [sp, #0x10] *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xf2f688c0; (* vext.64 q12, q11, q0, #0x1 *)
  0xe024a006; (* eor r10, r4, r6 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe59d9014; (* ldr r9, [sp, #0x14] *)
  0xf3022172; (* veor q1, q1, q9 *)
  0xe02ab005; (* eor r11, r10, r5 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xf3022154; (* veor q1, q1, q2 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xf260a86c; (* vadd.i32 q13, q0, q14 *)
  0xe023a005; (* eor r10, r3, r5 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xf34881d2; (* veor q12, q12, q1 *)
  0xe59d9018; (* ldr r9, [sp, #0x18] *)
  0xe02ab004; (* eor r11, r10, r4 *)
  0xf3a22078; (* vshr.u32 q1, q12, #0x1e *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe086600b; (* add r6, r6, r11 *)
  0xe027a004; (* eor r10, r7, r4 *)
  0xf3a22578; (* vsli.32 q1, q12, #0x2 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe59d901c; (* ldr r9, [sp, #0x1c] *)
  0xe02ab003; (* eor r11, r10, r3 *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xe026a003; (* eor r10, r6, r3 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe59d9020; (* ldr r9, [sp, #0x20] *)
  0xe02ab007; (* eor r11, r10, r7 *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xf2f08842; (* vext.64 q12, q0, q1, #0x1 *)
  0xe025a007; (* eor r10, r5, r7 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe59d9024; (* ldr r9, [sp, #0x24] *)
  0xf3044174; (* veor q2, q2, q10 *)
  0xe02ab006; (* eor r11, r10, r6 *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xf3044156; (* veor q2, q2, q3 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xf262a86c; (* vadd.i32 q13, q1, q14 *)
  0xe024a006; (* eor r10, r4, r6 *)
  0xf4e8ccbd; (* vld1.32 {d28[], d29[]}, [r8:32]! *)
  0xe0877009; (* add r7, r7, r9 *)
  0xf34881d4; (* veor q12, q12, q2 *)
  0xe59d9028; (* ldr r9, [sp, #0x28] *)
  0xe02ab005; (* eor r11, r10, r5 *)
  0xf3a24078; (* vshr.u32 q2, q12, #0x1e *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe023a005; (* eor r10, r3, r5 *)
  0xf3a24578; (* vsli.32 q2, q12, #0x2 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe59d902c; (* ldr r9, [sp, #0x2c] *)
  0xe02ab004; (* eor r11, r10, r4 *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xe027a004; (* eor r10, r7, r4 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe59d9030; (* ldr r9, [sp, #0x30] *)
  0xe02ab003; (* eor r11, r10, r3 *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xf2f28844; (* vext.64 q12, q1, q2, #0x1 *)
  0xe026a003; (* eor r10, r6, r3 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe59d9034; (* ldr r9, [sp, #0x34] *)
  0xf3066176; (* veor q3, q3, q11 *)
  0xe02ab007; (* eor r11, r10, r7 *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xf3066170; (* veor q3, q3, q8 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xf264a86c; (* vadd.i32 q13, q2, q14 *)
  0xe025a007; (* eor r10, r5, r7 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xf34881d6; (* veor q12, q12, q3 *)
  0xe59d9038; (* ldr r9, [sp, #0x38] *)
  0xe02ab006; (* eor r11, r10, r6 *)
  0xf3a26078; (* vshr.u32 q3, q12, #0x1e *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe024a006; (* eor r10, r4, r6 *)
  0xf3a26578; (* vsli.32 q3, q12, #0x2 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe59d903c; (* ldr r9, [sp, #0x3c] *)
  0xe02ab005; (* eor r11, r10, r5 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe023a005; (* eor r10, r3, r5 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe59d9000; (* ldr r9, [sp] *)
  0xe02ab004; (* eor r11, r10, r4 *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xf2f48846; (* vext.64 q12, q2, q3, #0x1 *)
  0xe027a004; (* eor r10, r7, r4 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe59d9004; (* ldr r9, [sp, #0x4] *)
  0xf34001d0; (* veor q8, q8, q0 *)
  0xe02ab003; (* eor r11, r10, r3 *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xf34001f2; (* veor q8, q8, q9 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xf266a86c; (* vadd.i32 q13, q3, q14 *)
  0xe026a003; (* eor r10, r6, r3 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xf34881f0; (* veor q12, q12, q8 *)
  0xe59d9008; (* ldr r9, [sp, #0x8] *)
  0xe02ab007; (* eor r11, r10, r7 *)
  0xf3e20078; (* vshr.u32 q8, q12, #0x1e *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe24cc040; (* sub r12, r12, #64 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xe025a007; (* eor r10, r5, r7 *)
  0xf3e20578; (* vsli.32 q8, q12, #0x2 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe59d900c; (* ldr r9, [sp, #0xc] *)
  0xe02ab006; (* eor r11, r10, r6 *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe024a006; (* eor r10, r4, r6 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe59d9010; (* ldr r9, [sp, #0x10] *)
  0xe02ab005; (* eor r11, r10, r5 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xf2f68860; (* vext.64 q12, q3, q8, #0x1 *)
  0xe023a005; (* eor r10, r3, r5 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe59d9014; (* ldr r9, [sp, #0x14] *)
  0xf34221d2; (* veor q9, q9, q1 *)
  0xe02ab004; (* eor r11, r10, r4 *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xf34221f4; (* veor q9, q9, q10 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xf260a8ec; (* vadd.i32 q13, q8, q14 *)
  0xe027a004; (* eor r10, r7, r4 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xf34881f2; (* veor q12, q12, q9 *)
  0xe59d9018; (* ldr r9, [sp, #0x18] *)
  0xe02ab003; (* eor r11, r10, r3 *)
  0xf3e22078; (* vshr.u32 q9, q12, #0x1e *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe085500b; (* add r5, r5, r11 *)
  0xe026a003; (* eor r10, r6, r3 *)
  0xf3e22578; (* vsli.32 q9, q12, #0x2 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe59d901c; (* ldr r9, [sp, #0x1c] *)
  0xe02ab007; (* eor r11, r10, r7 *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xe025a007; (* eor r10, r5, r7 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe59d9020; (* ldr r9, [sp, #0x20] *)
  0xe02ab006; (* eor r11, r10, r6 *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xf2f088e2; (* vext.64 q12, q8, q9, #0x1 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe005a006; (* and r10, r5, r6 *)
  0xe59d9024; (* ldr r9, [sp, #0x24] *)
  0xf34441d4; (* veor q10, q10, q2 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe025b006; (* eor r11, r5, r6 *)
  0xf34441f6; (* veor q10, q10, q11 *)
  0xe087700a; (* add r7, r7, r10 *)
  0xe00bb004; (* and r11, r11, r4 *)
  0xf262a8ec; (* vadd.i32 q13, q9, q14 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xf34881f4; (* veor q12, q12, q10 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe004a005; (* and r10, r4, r5 *)
  0xf3e24078; (* vshr.u32 q10, q12, #0x1e *)
  0xe59d9028; (* ldr r9, [sp, #0x28] *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe024b005; (* eor r11, r4, r5 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xf3e24578; (* vsli.32 q10, q12, #0x2 *)
  0xe00bb003; (* and r11, r11, r3 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe003a004; (* and r10, r3, r4 *)
  0xe59d902c; (* ldr r9, [sp, #0x2c] *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe023b004; (* eor r11, r3, r4 *)
  0xe085500a; (* add r5, r5, r10 *)
  0xe00bb007; (* and r11, r11, r7 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe007a003; (* and r10, r7, r3 *)
  0xe59d9030; (* ldr r9, [sp, #0x30] *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe027b003; (* eor r11, r7, r3 *)
  0xe084400a; (* add r4, r4, r10 *)
  0xe00bb006; (* and r11, r11, r6 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xf2f288e4; (* vext.64 q12, q9, q10, #0x1 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe006a007; (* and r10, r6, r7 *)
  0xe59d9034; (* ldr r9, [sp, #0x34] *)
  0xf34661d6; (* veor q11, q11, q3 *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe026b007; (* eor r11, r6, r7 *)
  0xf34661d0; (* veor q11, q11, q0 *)
  0xe083300a; (* add r3, r3, r10 *)
  0xe00bb005; (* and r11, r11, r5 *)
  0xf264a8ec; (* vadd.i32 q13, q10, q14 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xf4e8ccbd; (* vld1.32 {d28[], d29[]}, [r8:32]! *)
  0xe083300b; (* add r3, r3, r11 *)
  0xf34881f6; (* veor q12, q12, q11 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe005a006; (* and r10, r5, r6 *)
  0xf3e26078; (* vshr.u32 q11, q12, #0x1e *)
  0xe59d9038; (* ldr r9, [sp, #0x38] *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe025b006; (* eor r11, r5, r6 *)
  0xe087700a; (* add r7, r7, r10 *)
  0xf3e26578; (* vsli.32 q11, q12, #0x2 *)
  0xe00bb004; (* and r11, r11, r4 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe004a005; (* and r10, r4, r5 *)
  0xe59d903c; (* ldr r9, [sp, #0x3c] *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe024b005; (* eor r11, r4, r5 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe00bb003; (* and r11, r11, r3 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe003a004; (* and r10, r3, r4 *)
  0xe59d9000; (* ldr r9, [sp] *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe023b004; (* eor r11, r3, r4 *)
  0xe085500a; (* add r5, r5, r10 *)
  0xe00bb007; (* and r11, r11, r7 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xf2f488e6; (* vext.64 q12, q10, q11, #0x1 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe007a003; (* and r10, r7, r3 *)
  0xe59d9004; (* ldr r9, [sp, #0x4] *)
  0xf3000170; (* veor q0, q0, q8 *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe027b003; (* eor r11, r7, r3 *)
  0xf3000152; (* veor q0, q0, q1 *)
  0xe084400a; (* add r4, r4, r10 *)
  0xe00bb006; (* and r11, r11, r6 *)
  0xf266a8ec; (* vadd.i32 q13, q11, q14 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xf34881d0; (* veor q12, q12, q0 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe006a007; (* and r10, r6, r7 *)
  0xf3a20078; (* vshr.u32 q0, q12, #0x1e *)
  0xe59d9008; (* ldr r9, [sp, #0x8] *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe24cc040; (* sub r12, r12, #64 *)
  0xe026b007; (* eor r11, r6, r7 *)
  0xe083300a; (* add r3, r3, r10 *)
  0xf3a20578; (* vsli.32 q0, q12, #0x2 *)
  0xe00bb005; (* and r11, r11, r5 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe005a006; (* and r10, r5, r6 *)
  0xe59d900c; (* ldr r9, [sp, #0xc] *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe025b006; (* eor r11, r5, r6 *)
  0xe087700a; (* add r7, r7, r10 *)
  0xe00bb004; (* and r11, r11, r4 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe004a005; (* and r10, r4, r5 *)
  0xe59d9010; (* ldr r9, [sp, #0x10] *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe024b005; (* eor r11, r4, r5 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe00bb003; (* and r11, r11, r3 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xf2f688c0; (* vext.64 q12, q11, q0, #0x1 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe003a004; (* and r10, r3, r4 *)
  0xe59d9014; (* ldr r9, [sp, #0x14] *)
  0xf3022172; (* veor q1, q1, q9 *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe023b004; (* eor r11, r3, r4 *)
  0xf3022154; (* veor q1, q1, q2 *)
  0xe085500a; (* add r5, r5, r10 *)
  0xe00bb007; (* and r11, r11, r7 *)
  0xf260a86c; (* vadd.i32 q13, q0, q14 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xf34881d2; (* veor q12, q12, q1 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe007a003; (* and r10, r7, r3 *)
  0xf3a22078; (* vshr.u32 q1, q12, #0x1e *)
  0xe59d9018; (* ldr r9, [sp, #0x18] *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe027b003; (* eor r11, r7, r3 *)
  0xe084400a; (* add r4, r4, r10 *)
  0xf3a22578; (* vsli.32 q1, q12, #0x2 *)
  0xe00bb006; (* and r11, r11, r6 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe006a007; (* and r10, r6, r7 *)
  0xe59d901c; (* ldr r9, [sp, #0x1c] *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe026b007; (* eor r11, r6, r7 *)
  0xe083300a; (* add r3, r3, r10 *)
  0xe00bb005; (* and r11, r11, r5 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe005a006; (* and r10, r5, r6 *)
  0xe59d9020; (* ldr r9, [sp, #0x20] *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe025b006; (* eor r11, r5, r6 *)
  0xe087700a; (* add r7, r7, r10 *)
  0xe00bb004; (* and r11, r11, r4 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xf2f08842; (* vext.64 q12, q0, q1, #0x1 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe004a005; (* and r10, r4, r5 *)
  0xe59d9024; (* ldr r9, [sp, #0x24] *)
  0xf3044174; (* veor q2, q2, q10 *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe024b005; (* eor r11, r4, r5 *)
  0xf3044156; (* veor q2, q2, q3 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe00bb003; (* and r11, r11, r3 *)
  0xf262a86c; (* vadd.i32 q13, q1, q14 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xf34881d4; (* veor q12, q12, q2 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe003a004; (* and r10, r3, r4 *)
  0xf3a24078; (* vshr.u32 q2, q12, #0x1e *)
  0xe59d9028; (* ldr r9, [sp, #0x28] *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe023b004; (* eor r11, r3, r4 *)
  0xe085500a; (* add r5, r5, r10 *)
  0xf3a24578; (* vsli.32 q2, q12, #0x2 *)
  0xe00bb007; (* and r11, r11, r7 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe007a003; (* and r10, r7, r3 *)
  0xe59d902c; (* ldr r9, [sp, #0x2c] *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe027b003; (* eor r11, r7, r3 *)
  0xe084400a; (* add r4, r4, r10 *)
  0xe00bb006; (* and r11, r11, r6 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe006a007; (* and r10, r6, r7 *)
  0xe59d9030; (* ldr r9, [sp, #0x30] *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe026b007; (* eor r11, r6, r7 *)
  0xe083300a; (* add r3, r3, r10 *)
  0xe00bb005; (* and r11, r11, r5 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xf2f28844; (* vext.64 q12, q1, q2, #0x1 *)
  0xe024a006; (* eor r10, r4, r6 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe59d9034; (* ldr r9, [sp, #0x34] *)
  0xf3066176; (* veor q3, q3, q11 *)
  0xe02ab005; (* eor r11, r10, r5 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xf3066170; (* veor q3, q3, q8 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xf264a86c; (* vadd.i32 q13, q2, q14 *)
  0xe023a005; (* eor r10, r3, r5 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xf34881d6; (* veor q12, q12, q3 *)
  0xe59d9038; (* ldr r9, [sp, #0x38] *)
  0xe02ab004; (* eor r11, r10, r4 *)
  0xf3a26078; (* vshr.u32 q3, q12, #0x1e *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe086600b; (* add r6, r6, r11 *)
  0xe027a004; (* eor r10, r7, r4 *)
  0xf3a26578; (* vsli.32 q3, q12, #0x2 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe59d903c; (* ldr r9, [sp, #0x3c] *)
  0xe02ab003; (* eor r11, r10, r3 *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xe026a003; (* eor r10, r6, r3 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe59d9000; (* ldr r9, [sp] *)
  0xe02ab007; (* eor r11, r10, r7 *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xf266a86c; (* vadd.i32 q13, q3, q14 *)
  0xe025a007; (* eor r10, r5, r7 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xf44caaad; (* vst1.32 {d26, d27}, [r12:128]! *)
  0xe24cc040; (* sub r12, r12, #64 *)
  0xe1310002; (* teq r1, r2 *)
  0xe2488010; (* sub r8, r8, #16 *)
  0x02411040; (* subeq r1, r1, #64 *)
  0xf421020d; (* vld1.8 {d0, d1, d2, d3}, [r1]! *)
  0xe59d9004; (* ldr r9, [sp, #0x4] *)
  0xe02ab006; (* eor r11, r10, r6 *)
  0xf421420d; (* vld1.8 {d4, d5, d6, d7}, [r1]! *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xf4e8ccbd; (* vld1.32 {d28[], d29[]}, [r8:32]! *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe024a006; (* eor r10, r4, r6 *)
  0xf3b000c0; (* vrev32.8 q0, q0 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe59d9008; (* ldr r9, [sp, #0x8] *)
  0xe02ab005; (* eor r11, r10, r5 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe023a005; (* eor r10, r3, r5 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe59d900c; (* ldr r9, [sp, #0xc] *)
  0xe02ab004; (* eor r11, r10, r4 *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xe027a004; (* eor r10, r7, r4 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe59d9010; (* ldr r9, [sp, #0x10] *)
  0xe02ab003; (* eor r11, r10, r3 *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xf3b020c2; (* vrev32.8 q1, q1 *)
  0xe026a003; (* eor r10, r6, r3 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xf260086c; (* vadd.i32 q8, q0, q14 *)
  0xe59d9014; (* ldr r9, [sp, #0x14] *)
  0xe02ab007; (* eor r11, r10, r7 *)
  0xf44c0aad; (* vst1.32 {d16, d17}, [r12:128]! *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xe025a007; (* eor r10, r5, r7 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe59d9018; (* ldr r9, [sp, #0x18] *)
  0xe02ab006; (* eor r11, r10, r6 *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe024a006; (* eor r10, r4, r6 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe59d901c; (* ldr r9, [sp, #0x1c] *)
  0xe02ab005; (* eor r11, r10, r5 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe023a005; (* eor r10, r3, r5 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xe59d9020; (* ldr r9, [sp, #0x20] *)
  0xe02ab004; (* eor r11, r10, r4 *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xf3b040c4; (* vrev32.8 q2, q2 *)
  0xe027a004; (* eor r10, r7, r4 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xf262286c; (* vadd.i32 q9, q1, q14 *)
  0xe59d9024; (* ldr r9, [sp, #0x24] *)
  0xe02ab003; (* eor r11, r10, r3 *)
  0xf44c2aad; (* vst1.32 {d18, d19}, [r12:128]! *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xe026a003; (* eor r10, r6, r3 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe59d9028; (* ldr r9, [sp, #0x28] *)
  0xe02ab007; (* eor r11, r10, r7 *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xe025a007; (* eor r10, r5, r7 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe59d902c; (* ldr r9, [sp, #0x2c] *)
  0xe02ab006; (* eor r11, r10, r6 *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe024a006; (* eor r10, r4, r6 *)
  0xe0877009; (* add r7, r7, r9 *)
  0xe59d9030; (* ldr r9, [sp, #0x30] *)
  0xe02ab005; (* eor r11, r10, r5 *)
  0xe0877de3; (* add r7, r7, r3, ror #27 *)
  0xe1a04164; (* ror r4, r4, #2 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xf3b060c6; (* vrev32.8 q3, q3 *)
  0xe023a005; (* eor r10, r3, r5 *)
  0xe0866009; (* add r6, r6, r9 *)
  0xf264486c; (* vadd.i32 q10, q2, q14 *)
  0xe59d9034; (* ldr r9, [sp, #0x34] *)
  0xe02ab004; (* eor r11, r10, r4 *)
  0xf44c4aad; (* vst1.32 {d20, d21}, [r12:128]! *)
  0xe0866de7; (* add r6, r6, r7, ror #27 *)
  0xe1a03163; (* ror r3, r3, #2 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xe027a004; (* eor r10, r7, r4 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe59d9038; (* ldr r9, [sp, #0x38] *)
  0xe02ab003; (* eor r11, r10, r3 *)
  0xe0855de6; (* add r5, r5, r6, ror #27 *)
  0xe1a07167; (* ror r7, r7, #2 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xe026a003; (* eor r10, r6, r3 *)
  0xe0844009; (* add r4, r4, r9 *)
  0xe59d903c; (* ldr r9, [sp, #0x3c] *)
  0xe02ab007; (* eor r11, r10, r7 *)
  0xe0844de5; (* add r4, r4, r5, ror #27 *)
  0xe1a06166; (* ror r6, r6, #2 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xe025a007; (* eor r10, r5, r7 *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe02ab006; (* eor r11, r10, r6 *)
  0xe0833de4; (* add r3, r3, r4, ror #27 *)
  0xe1a05165; (* ror r5, r5, #2 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe8901e00; (* ldm r0, {r9, r10, r11, r12} *)
  0xe0833009; (* add r3, r3, r9 *)
  0xe5909010; (* ldr r9, [r0, #0x10] *)
  0xe084400a; (* add r4, r4, r10 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xe086600c; (* add r6, r6, r12 *)
  0x01a0d00e; (* moveq sp, lr *)
  0xe0877009; (* add r7, r7, r9 *)
  0x159d9000; (* ldrne r9, [sp] *)
  0xe88000f8; (* stm r0, {r3, r4, r5, r6, r7} *)
  0x128dc030; (* addne r12, sp, #48 *)
  0x1afffcd6; (* bne 0x56c *)
  0xe8bd9ff0; (* pop {r4, r5, r6, r7, r8, r9, r10, r11, r12, pc} *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xf3022152; (* veor q1, q1, q1 *)
  0xe24f3ed3; (* sub r3, pc, #3376 *)
  0xf4200a8d; (* vld1.32 {d0, d1}, [r0]! *)
  0xf4a0280f; (* vld1.32 {d2[0]}, [r0] *)
  0xe2400010; (* sub r0, r0, #16 *)
  0xf4e30cbd; (* vld1.32 {d16[], d17[]}, [r3:32]! *)
  0xf4e32cbd; (* vld1.32 {d18[], d19[]}, [r3:32]! *)
  0xf4e34cbd; (* vld1.32 {d20[], d21[]}, [r3:32]! *)
  0xf4e36cbf; (* vld1.32 {d22[], d23[]}, [r3:32] *)
  0xf421820d; (* vld1.8 {d8, d9, d10, d11}, [r1]! *)
  0xf421c20d; (* vld1.8 {d12, d13, d14, d15}, [r1]! *)
  0xf3b080c8; (* vrev32.8 q4, q4 *)
  0xf3b0a0ca; (* vrev32.8 q5, q5 *)
  0xf26088c8; (* vadd.i32 q12, q8, q4 *)
  0xf3b0c0cc; (* vrev32.8 q6, q6 *)
  0xf260c150; (* vorr q14, q0, q0 *)
  0xe2522001; (* subs r2, r2, #1 *)
  0xf260a8ca; (* vadd.i32 q13, q8, q5 *)
  0xf3b0e0ce; (* vrev32.8 q7, q7 *)
  0xf3b962c0; (* sha1h q3, q0 *)
  0xf2020c68; (* sha1c q0, q1, q12 *)
  0xf26088cc; (* vadd.i32 q12, q8, q6 *)
  0xf23a8c4c; (* sha1su0 q4, q5, q6 *)
  0xf3b942c0; (* sha1h q2, q0 *)
  0xf2060c6a; (* sha1c q0, q3, q13 *)
  0xf260a8ce; (* vadd.i32 q13, q8, q7 *)
  0xf3ba838e; (* sha1su1 q4, q7 *)
  0xf23cac4e; (* sha1su0 q5, q6, q7 *)
  0xf3b962c0; (* sha1h q3, q0 *)
  0xf2040c68; (* sha1c q0, q2, q12 *)
  0xf26088c8; (* vadd.i32 q12, q8, q4 *)
  0xf3baa388; (* sha1su1 q5, q4 *)
  0xf23ecc48; (* sha1su0 q6, q7, q4 *)
  0xf3b942c0; (* sha1h q2, q0 *)
  0xf2060c6a; (* sha1c q0, q3, q13 *)
  0xf262a8ca; (* vadd.i32 q13, q9, q5 *)
  0xf3bac38a; (* sha1su1 q6, q5 *)
  0xf238ec4a; (* sha1su0 q7, q4, q5 *)
  0xf3b962c0; (* sha1h q3, q0 *)
  0xf2040c68; (* sha1c q0, q2, q12 *)
  0xf26288cc; (* vadd.i32 q12, q9, q6 *)
  0xf3bae38c; (* sha1su1 q7, q6 *)
  0xf23a8c4c; (* sha1su0 q4, q5, q6 *)
  0xf3b942c0; (* sha1h q2, q0 *)
  0xf2160c6a; (* sha1p q0, q3, q13 *)
  0xf262a8ce; (* vadd.i32 q13, q9, q7 *)
  0xf3ba838e; (* sha1su1 q4, q7 *)
  0xf23cac4e; (* sha1su0 q5, q6, q7 *)
  0xf3b962c0; (* sha1h q3, q0 *)
  0xf2140c68; (* sha1p q0, q2, q12 *)
  0xf26288c8; (* vadd.i32 q12, q9, q4 *)
  0xf3baa388; (* sha1su1 q5, q4 *)
  0xf23ecc48; (* sha1su0 q6, q7, q4 *)
  0xf3b942c0; (* sha1h q2, q0 *)
  0xf2160c6a; (* sha1p q0, q3, q13 *)
  0xf262a8ca; (* vadd.i32 q13, q9, q5 *)
  0xf3bac38a; (* sha1su1 q6, q5 *)
  0xf238ec4a; (* sha1su0 q7, q4, q5 *)
  0xf3b962c0; (* sha1h q3, q0 *)
  0xf2140c68; (* sha1p q0, q2, q12 *)
  0xf26488cc; (* vadd.i32 q12, q10, q6 *)
  0xf3bae38c; (* sha1su1 q7, q6 *)
  0xf23a8c4c; (* sha1su0 q4, q5, q6 *)
  0xf3b942c0; (* sha1h q2, q0 *)
  0xf2160c6a; (* sha1p q0, q3, q13 *)
  0xf264a8ce; (* vadd.i32 q13, q10, q7 *)
  0xf3ba838e; (* sha1su1 q4, q7 *)
  0xf23cac4e; (* sha1su0 q5, q6, q7 *)
  0xf3b962c0; (* sha1h q3, q0 *)
  0xf2240c68; (* sha1m q0, q2, q12 *)
  0xf26488c8; (* vadd.i32 q12, q10, q4 *)
  0xf3baa388; (* sha1su1 q5, q4 *)
  0xf23ecc48; (* sha1su0 q6, q7, q4 *)
  0xf3b942c0; (* sha1h q2, q0 *)
  0xf2260c6a; (* sha1m q0, q3, q13 *)
  0xf264a8ca; (* vadd.i32 q13, q10, q5 *)
  0xf3bac38a; (* sha1su1 q6, q5 *)
  0xf238ec4a; (* sha1su0 q7, q4, q5 *)
  0xf3b962c0; (* sha1h q3, q0 *)
  0xf2240c68; (* sha1m q0, q2, q12 *)
  0xf26488cc; (* vadd.i32 q12, q10, q6 *)
  0xf3bae38c; (* sha1su1 q7, q6 *)
  0xf23a8c4c; (* sha1su0 q4, q5, q6 *)
  0xf3b942c0; (* sha1h q2, q0 *)
  0xf2260c6a; (* sha1m q0, q3, q13 *)
  0xf266a8ce; (* vadd.i32 q13, q11, q7 *)
  0xf3ba838e; (* sha1su1 q4, q7 *)
  0xf23cac4e; (* sha1su0 q5, q6, q7 *)
  0xf3b962c0; (* sha1h q3, q0 *)
  0xf2240c68; (* sha1m q0, q2, q12 *)
  0xf26688c8; (* vadd.i32 q12, q11, q4 *)
  0xf3baa388; (* sha1su1 q5, q4 *)
  0xf23ecc48; (* sha1su0 q6, q7, q4 *)
  0xf3b942c0; (* sha1h q2, q0 *)
  0xf2160c6a; (* sha1p q0, q3, q13 *)
  0xf266a8ca; (* vadd.i32 q13, q11, q5 *)
  0xf3bac38a; (* sha1su1 q6, q5 *)
  0xf238ec4a; (* sha1su0 q7, q4, q5 *)
  0xf3b962c0; (* sha1h q3, q0 *)
  0xf2140c68; (* sha1p q0, q2, q12 *)
  0xf26688cc; (* vadd.i32 q12, q11, q6 *)
  0xf3bae38c; (* sha1su1 q7, q6 *)
  0xf3b942c0; (* sha1h q2, q0 *)
  0xf2160c6a; (* sha1p q0, q3, q13 *)
  0xf266a8ce; (* vadd.i32 q13, q11, q7 *)
  0xf3b962c0; (* sha1h q3, q0 *)
  0xf2140c68; (* sha1p q0, q2, q12 *)
  0xf3b942c0; (* sha1h q2, q0 *)
  0xf2160c6a; (* sha1p q0, q3, q13 *)
  0xf2222844; (* vadd.i32 q1, q1, q2 *)
  0xf220086c; (* vadd.i32 q0, q0, q14 *)
  0x1affff98; (* bne 0x1248 *)
  0xf4000a8d; (* vst1.32 {d0, d1}, [r0]! *)
  0xf480280f; (* vst1.32 {d2[0]}, [r0] *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe12fff1e; (* bx lr *)
];;

let () =
  let symbols = String.trim (Bytes.to_string (load_file "armv7/sha1_armv4.symbols")) in
  let expected = "sha1_block_data_order_hw 4640\n\
                  sha1_block_data_order_neon 1296\n\
                  sha1_block_data_order_nohw 0" in
  if symbols <> expected then failwith ("sha1_armv4: unexpected entries\n" ^ symbols);;

let SHA1_ARMV4_EXEC = AARCH32_MK_EXEC_RULE sha1_armv4_mc;;

(* The least significant lane holds the first state or schedule word. *)
let sha1_quad = new_definition
 `sha1_quad (a:int32) (b:int32) (c:int32) (d:int32) : int128 =
    word_join (word_join d c:int64) (word_join b a:int64)`;;

let sha1_pack = new_definition
 `sha1_pack (h:int32 list) : 160 word =
    word_join (EL 4 h) (sha1_quad (EL 0 h) (EL 1 h) (EL 2 h) (EL 3 h))`;;

(* The insert changes B to ROL(B,30), then the 160-bit rotate moves the
   updated E into A. Keep the arithmetic sum opaque to the lane proof. *)
let SHA1_ROUND_PACKED = prove
 (`!f h i w. sha1_round f i w (sha1_pack h) =
       sha1_pack (sha1_working_step f (word_subword w (32*i,32)) h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sha1_round; sha1_pack; sha1_working_step;
                                  sha1_quad] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  SPEC_TAC(`word_add (EL 4 h:int32) (word_add (word_rol (EL 0 h) 5)
             (word_add (f (EL 1 h) (EL 2 h) (EL 3 h))
                       (word_subword (w:int128) (32*i,32))))`,`a:int32`) THEN
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

(* SHA1H supplies E for the next group of four. *)
let SHA1_FOUR_ROUNDS = prove
 (`!f h w0 w1 w2 w3.
     let h' = sha1_working_step f w3 (sha1_working_step f w2
                (sha1_working_step f w1 (sha1_working_step f w0 h))) in
     let x = sha1_quad (EL 0 h) (EL 1 h) (EL 2 h) (EL 3 h) in
     sha1hash f x (EL 4 h) (sha1_quad w0 w1 w2 w3) =
       sha1_quad (EL 0 h') (EL 1 h') (EL 2 h') (EL 3 h') /\
     sha1h x = (word_zx (EL 4 h'):int128)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONJ_TAC THENL
   [REWRITE_TAC[sha1hash; GSYM sha1_pack; SHA1_ROUND_PACKED] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[sha1_pack; sha1_quad] THEN
    CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REFL_TAC;
    REWRITE_TAC[sha1h; sha1_working_step; sha1_quad] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REFL_TAC]);;

(* SHA1SU0 and SHA1SU1 extend sixteen consecutive schedule words by four.
   The fourth new word depends on the first new word. *)
let SHA1_SCHEDULE_FOUR = prove
 (`!a b c d e f g h i j k l m n p q:int32.
     let step = \u v w x:int32. word_rol (word_xor x
                                    (word_xor w (word_xor v u))) 1 in
     let w0 = step a c i n in
     sha1su1 (sha1su0 (sha1_quad a b c d) (sha1_quad e f g h)
                      (sha1_quad i j k l)) (sha1_quad m n p q) =
     sha1_quad w0 (step b d j p) (step c e k q) (step d f l w0)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[sha1su1; sha1su0; sha1_quad; usimd4; usimd2] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  BITBLAST_TAC);;

(* The four-lane schedule update at every position, including the fourth
   lane's use of W[t+16]. *)
let sha1_schedule_quad = new_definition
 `sha1_schedule_quad m t =
    sha1_quad (sha1_msg_schedule m t) (sha1_msg_schedule m (t+1))
              (sha1_msg_schedule m (t+2)) (sha1_msg_schedule m (t+3))`;;

let SHA1_SCHEDULE_SU = prove
 (`!m t. sha1su1 (sha1su0 (sha1_schedule_quad m t)
                         (sha1_schedule_quad m (t+4))
                         (sha1_schedule_quad m (t+8)))
                 (sha1_schedule_quad m (t+12)) =
         sha1_schedule_quad m (t+16)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sha1_schedule_quad; GSYM ADD_ASSOC;
    CONV_RULE(TOP_DEPTH_CONV let_CONV) SHA1_SCHEDULE_FOUR] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  let expand i =
    let th = REWR_CONV sha1_msg_schedule
      (mk_comb(`sha1_msg_schedule m`,mk_binop `(+):num->num->num`
                                      `t:num` (mk_small_numeral i))) in
    let later = ARITH_RULE(parse_term(Printf.sprintf "~(t + %d < 16)" i)) in
    let subs = map (fun j -> ARITH_RULE (parse_term
      (Printf.sprintf "(t + %d) - %d = t + %d" i j (i-j)))) [3;8;14;16] in
    REWRITE_RULE(later::ADD_CLAUSES::subs) th in
  REWRITE_TAC(map (GSYM o expand) (16--19)));;

let sha1_abcd = new_definition
 `sha1_abcd h = sha1_quad (EL 0 h) (EL 1 h) (EL 2 h) (EL 3 h)`;;

let sha1_e = new_definition `sha1_e (h:int32 list) : int128 = word_zx (EL 4 h)`;;

let SHA1_HW_FUNCTION = prove
 (`!t. sha1_f t = if t < 20 then sha_choose
                  else if 40 <= t /\ t < 60 then sha_maj else sha1_parity`,
  GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; sha1_f; sha1_parity]);;

(* A theorem for each group in the loop. The specialization checks the
   choice of C, P or M and the immediate constant against FIPS 180-4 for
   each of its four rounds. *)
let SHA1_HW_GROUPS =
  let four = CONV_RULE(TOP_DEPTH_CONV let_CONV) SHA1_FOUR_ROUNDS in
  let groups t =
    let instruction,constant =
      if t < 20 then "sha1c","0x5a827999"
      else if t < 40 then "sha1p","0x6ed9eba1"
      else if t < 60 then "sha1m","0x8f1bbcdc"
      else "sha1p","0xca62c1d6" in
    let rounds n = Printf.sprintf "(sha1_compress_rounds m h %d)" n
    and kw j = Printf.sprintf "(word_add (word %s) (sha1_msg_schedule m %d))"
                              constant (t+j) in
    let goal = parse_term(Printf.sprintf
      "!m h. %s (sha1_abcd %s) (sha1_e %s) (sha1_quad %s %s %s %s) =
             sha1_abcd %s /\\ sha1h (sha1_abcd %s) = sha1_e %s"
      instruction (rounds t) (rounds t) (kw 0) (kw 1) (kw 2) (kw 3)
      (rounds (t+4)) (rounds t) (rounds (t+4))) in
    let succ j =
      let th = INST [mk_small_numeral j,`t:num`] (CONJUNCT2 sha1_compress_rounds) in
      CONV_RULE(LAND_CONV(RAND_CONV NUM_RED_CONV)) th in
    prove(goal,
      REPEAT GEN_TAC THEN REWRITE_TAC[sha1_abcd; sha1_e; sha1c; sha1p; sha1m] THEN
      CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
      REWRITE_TAC(map succ (t--(t+3))) THEN REWRITE_TAC[SHA1_HW_FUNCTION; sha1_k] THEN
      CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN
      MATCH_ACCEPT_TAC four) in
  map (fun i -> groups (4*i)) (0--19);;

(* Big-endian message words as VLD1.8 reads each eight-byte pair. *)
let sha1_hw_message = new_definition
 `sha1_hw_message (blk:int32) (m:int32 list) (s:aarch32state) <=>
    !j. j < 8 ==> read (memory :> bytes64 (word_add blk (word (8*j)))) s =
      word_join (word_bytereverse (EL (2*j+1) m)) (word_bytereverse (EL (2*j) m))`;;

let SHA1_HW_INPUT_WORDS =
  map (fun j ->
    let t = mk_small_numeral j in
    let th = SPEC t (REWRITE_RULE[sha1_hw_message]
                      (ASSUME `sha1_hw_message blk m s0`)) in
    REWRITE_RULE[WORD_ADD_0] (CONV_RULE(DEPTH_CONV NUM_RED_CONV) th)) (0--7);;

let SHA1_HW_REVERSE = prove
 (`!x:int32. word_reversefields 8 (word_bytereverse x) = x`,
  GEN_TAC THEN REWRITE_TAC[WORD_BYTEREVERSE_REVERSEFIELDS] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_REVERSEFIELDS; DIMINDEX_32] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let SHA1_HW_FOLD =
  let nums = DEPTH_CONV NUM_RED_CONV in
  let sched i =
    CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (REWRITE_RULE[sha1_schedule_quad] (SPECL [`m:int32 list`;mk_small_numeral (4*i)]
                                           SHA1_SCHEDULE_SU)) in
  let first t = GSYM(CONV_RULE(RAND_CONV(nums THENC REWRITE_CONV[]))
      (REWR_CONV sha1_msg_schedule (mk_comb(`sha1_msg_schedule m`,mk_small_numeral t)))) in
  map first (0--15) @ map sched (0--15) @
  flat(map (fun th -> CONJUNCTS (REWRITE_RULE[CONJUNCT1 sha1_compress_rounds]
         (SPECL [`m:int32 list`;`h:int32 list`] th))) SHA1_HW_GROUPS);;

let SHA1_HW_LANES =
  let sub i = prove
    (parse_term(Printf.sprintf
      "!a b c d. word_subword (sha1_quad a b c d) (%d,32):int32 = %s"
      (32*i) (List.nth ["a";"b";"c";"d"] i)),
     REWRITE_TAC[sha1_quad] THEN CONV_TAC WORD_BLAST) in
  map sub (0--3);;

let SHA1_HW_NORM_TAC =
  let qreg th = match lhs(concl th) with
    | Comb(Comb(Const("read",_),Const(n,_)),_) -> String.starts_with ~prefix:"Q" n
    | _ -> false in
  let norm = TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV THENC
    REWRITE_CONV(SHA1_HW_LANES @ [WORD_OR_REFL; SHA1_HW_REVERSE; GSYM sha1_quad]) THENC
    DEPTH_CONV WORD_RED_CONV THENC REWRITE_CONV SHA1_HW_FOLD in
  RULE_ASSUM_TAC(fun th -> if can (check qreg) th then
    CONV_RULE(RAND_CONV norm) th else th);;


let SHA1_HW_COUNTER = prove
 (`!n. 0 < n /\ n < 2 EXP 32
       ==> word_sub (word n) (word 1):int32 = word(n-1) /\
           (val(word_sub (word n) (word 1):int32) = 0 <=> n = 1)`,
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB; ARITH_RULE `0 < n ==> 1 <= n`];
    REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_EQ; DIMINDEX_32; CONG] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `1 < 2 EXP 32`]]);;

let SHA1_HW_E_QUAD = prove
 (`!h. sha1_e h = sha1_quad (EL 4 h) (word 0) (word 0) (word 0)`,
  REWRITE_TAC[sha1_e; sha1_quad] THEN CONV_TAC WORD_BLAST);;
(* The full straight-line body, including both 32-byte loads, the block
   counter decrement, all 80 rounds and addition of the incoming state. *)
let SHA1_HW_BLOCK = prove
 (`!pc blk n m h.
     0 < n /\ n < 2 EXP 32 /\ aarch32_nowrap blk 64
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\
            read PC s = word (pc + 0x1248) /\
            read R1 s = blk /\ read R2 s = word n /\
            read Q0 s = sha1_abcd h /\ read Q1 s = sha1_e h /\
            read Q8 s = word 0x5a8279995a8279995a8279995a827999 /\
            read Q9 s = word 0x6ed9eba16ed9eba16ed9eba16ed9eba1 /\
            read Q10 s = word 0x8f1bbcdc8f1bbcdc8f1bbcdc8f1bbcdc /\
            read Q11 s = word 0xca62c1d6ca62c1d6ca62c1d6ca62c1d6 /\
            sha1_hw_message blk m s)
       (\s. read PC s = word (pc + 0x13e0) /\
            read R1 s = word_add blk (word 64) /\ read R2 s = word (n - 1) /\
            (read ZF s <=> n = 1) /\
            read Q0 s = sha1_abcd (sha1_block m h) /\
            read Q1 s = sha1_e (sha1_block m h))
       (MAYCHANGE [PC;R1;R2] ,, MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q12;Q13;Q14] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst SHA1_ARMV4_EXEC] THEN REPEAT STRIP_TAC THEN
  VAL_INT32_TAC `n:num` THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY ASSUME_TAC SHA1_HW_INPUT_WORDS THEN
  MAP_EVERY (fun i -> AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [i] THEN SHA1_HW_NORM_TAC)
            (1--102) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `n:num` SHA1_HW_COUNTER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[sha1_abcd; SHA1_HW_E_QUAD; sha1_block] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC(SHA1_HW_LANES @ [WORD_ADD_0; WORD_ADD_SYM]));;

(* A single message region survives the routine's stores to the state and
   its stack frame. Each 32-bit digit is a big-endian message word. *)
let sha1_armv4_input = new_definition
 `sha1_armv4_input (D:num) n (m:num->int32 list) <=>
    !i j. i < n /\ j < 16 ==>
       word(D DIV 2 EXP (32*(16*i+j))):int32 = word_bytereverse (EL j (m i))`;;

let SHA1_DATA_WORD = prove
 (`!(s:aarch32state) (data:int32) K D k.
     read (memory :> bytes(data,K)) s = D /\ k + 4 <= K
     ==> read (memory :> bytes32 (word_add data (word k))) s =
         word(D DIV 2 EXP (8 * k))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes32; asword; through; read] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 = 8 * 4`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let SHA1_BLOCK_FROM_INPUT = prove
 (`!s data n D m i. sha1_armv4_input D n m /\ i < n /\
     read (memory :> bytes(data,64*n)) s = D ==>
     sha1_hw_message (word_add data (word (64*i))) (m i) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sha1_armv4_input; sha1_hw_message] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 READ_MEMORY_BYTESIZED_SPLIT))] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  BINOP_TAC THENL
   [MP_TAC(SPECL [`s:aarch32state`;`data:int32`;`64*n`;`D:num`;`64*i+(8*j+4)`] SHA1_DATA_WORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ARITH_RULE `8*(64*i+(8*j+4)) = 32*(16*i+(2*j+1))`];
    MP_TAC(SPECL [`s:aarch32state`;`data:int32`;`64*n`;`D:num`;`64*i+8*j`] SHA1_DATA_WORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ARITH_RULE `8*(64*i+8*j) = 32*(16*i+2*j)`]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let sha1_hw_kregs = new_definition
 `sha1_hw_kregs s <=>
      read Q8 s = word 0x5a8279995a8279995a8279995a827999 /\
      read Q9 s = word 0x6ed9eba16ed9eba16ed9eba16ed9eba1 /\
      read Q10 s = word 0x8f1bbcdc8f1bbcdc8f1bbcdc8f1bbcdc /\
      read Q11 s = word 0xca62c1d6ca62c1d6ca62c1d6ca62c1d6`;;

(* Memory is read-only over this loop. The counter and input pointer
   advance once per block; the four broadcast constants survive. *)
let SHA1_HW_LOOP = prove
 (`!pc data n D m h. 0 < n /\ 64*n < 2 EXP 32 /\ aarch32_nowrap data (64*n) /\
     sha1_armv4_input D n m ==>
     ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\
            read PC s = word (pc+0x1248) /\
            read R1 s = data /\ read R2 s = word n /\
            read (memory :> bytes(data,64*n)) s = D /\ sha1_hw_kregs s /\
            read Q0 s = sha1_abcd h /\ read Q1 s = sha1_e h)
       (\s. read PC s = word (pc+0x13e4) /\
            read Q0 s = sha1_abcd (sha1_hash_blocks m h n) /\
            read Q1 s = sha1_e (sha1_hash_blocks m h n))
       (MAYCHANGE [PC;R1;R2] ,, MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q12;Q13;Q14] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst SHA1_ARMV4_EXEC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `n:num` `pc+0x1248` `pc+0x13e0`
   `\i s. (read R1 s = word_add data (word (64*i)) /\ read R2 s = word(n-i) /\
           read (memory :> bytes(data,64*n)) s = D /\ sha1_hw_kregs s /\
           read Q0 s = sha1_abcd (sha1_hash_blocks m h i) /\
           read Q1 s = sha1_e (sha1_hash_blocks m h i)) /\ (read ZF s <=> i = n)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; CONJUNCT1 sha1_hash_blocks];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[sha1_hw_kregs] THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPECL [`s0:aarch32state`; `data:int32`; `n:num`; `D:num`; `m:num->int32 list`; `i:num`]
                 SHA1_BLOCK_FROM_INPUT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pc:num`;`word_add data (word (64*i)):int32`;`n-i:num`;
                  `(m:num->int32 list) i`;`sha1_hash_blocks m h i`] SHA1_HW_BLOCK) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
      MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `64*n` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN DISCH_THEN(MP_TAC o REWRITE_RULE[SOME_FLAGS]) THEN
    AARCH32_BIGSTEP_TAC SHA1_ARMV4_EXEC "s1" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT2 sha1_hash_blocks; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
      ARITH_RULE `64*(i+1)=64*i+64`; ARITH_RULE `n-(i+1)=(n-i)-1`] THEN ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[sha1_hw_kregs] THEN ENSURES_INIT_TAC "s0" THEN
    UNDISCH_TAC `read ZF (s0:aarch32state) <=> (i:num) = n` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* `aligned_bytes_loaded s (word pc) sha1_armv4_mc ==>
    read (memory :> bytes32 (word_add (word pc) (word off))) s = word v`,
   the address of a shared round constant (off > 0; offset 0 gives `word pc`). *)
let SHA1_READ_RULE off =
  REWRITE_RULE[WORD_ADD] (CODE_READ32_RULE sha1_armv4_mc off);;

let SHA1_HW_CONSTANTS = map (fun k ->
  let th = SHA1_READ_RULE (1280+k) in
  if k = 0 then REWRITE_RULE[GSYM WORD_ADD] th else
  let shift = prove(parse_term(Printf.sprintf
    "!pc. word_add (word pc) (word %d):int32 = word_add (word(pc+1280)) (word %d)"
    (1280+k) k), REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV) in
  REWRITE_RULE[shift] th) [0;4;8;12];;

let SHA1_HW_LOAD_E = prove
 (`!e:int32. word_join (word 0:int64) (word_insert (word 0:int64) (0,32) e:int64):int128 =
               word_zx e`, CONV_TAC WORD_BLAST);;

let sha1_hw_state = new_definition
 `sha1_hw_state state (h:int32 list) (s:aarch32state) <=>
    read (memory :> bytes64 state) s = word_join (EL 1 h) (EL 0 h) /\
    read (memory :> bytes64 (word_add state (word 8))) s = word_join (EL 3 h) (EL 2 h) /\
    read (memory :> bytes32 (word_add state (word 16))) s = EL 4 h`;;

let SHA1_HW_CORE = prove
 (`!state data n D m h pc.
     0 < n /\ 64*n < 2 EXP 32 /\ aligned 4 (word pc:int32) /\
     aarch32_nowrap (word pc) 0x13f4 /\ aarch32_nowrap state 20 /\
     aarch32_nowrap data (64*n) /\ nonoverlapping (word pc,0x13f4) (state,20) /\
     sha1_armv4_input D n m
     ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\
          read PC s = word (pc+0x1224) /\ C_ARGUMENTS [state;data;word n] s /\
          read (memory :> bytes(data,64*n)) s = D /\ sha1_hw_state state h s)
     (\s. read PC s = word(pc+0x13ec) /\ sha1_hw_state state (sha1_hash_blocks m h n) s)
     (MAYCHANGE [PC;R0;R1;R2;R3] ,,
      MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(state,20)])`,
  REWRITE_TAC[C_ARGUMENTS; sha1_hw_state; SOME_FLAGS; fst SHA1_ARMV4_EXEC;
              NONOVERLAPPING_CLAUSES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun th -> MP_TAC(SPECL [`pc:num`;`s0:aarch32state`] th)) SHA1_HW_CONSTANTS THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  AARCH32_STEPS_TAC SHA1_ARMV4_EXEC (1--9) THEN
  MP_TAC(SPECL [`pc:num`;`data:int32`;`n:num`;`D:num`;`m:num->int32 list`;`h:int32 list`]
               SHA1_HW_LOOP) THEN
  ASM_REWRITE_TAC[sha1_hw_kregs; SOME_FLAGS; sha1_abcd; sha1_e; sha1_quad] THEN
  AARCH32_BIGSTEP_TAC SHA1_ARMV4_EXEC "s10" THEN
  TRY(REWRITE_TAC[SHA1_HW_LOAD_E] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
  AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [11;12] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[]);;


(* Saving D8-D15 uses the 64 bytes below SP. The two epilogue instructions
   restore the four callee-saved Q registers and interwork with the caller. *)
let SHA1_BLOCK_DATA_ORDER_HW_SUBROUTINE_CORRECT = prove
 (`!state data n D m h pc stackpointer returnaddress.
     0 < n /\ 64*n < 2 EXP 32 /\ aligned 4 (word pc:int32) /\
     aarch32_nowrap (word pc) 0x13f4 /\ aarch32_nowrap state 20 /\
     aarch32_nowrap data (64*n) /\ nonoverlapping (word pc,0x13f4) (state,20) /\
     sha1_armv4_input D n m /\ aarch32_bx_target returnaddress /\
     aligned 4 stackpointer /\ aarch32_nowrap (word_sub stackpointer (word 64)) 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,0x13f4; state,20; data,64*n]
     ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\
          read PC s = word(pc+0x1220) /\ read SP s = stackpointer /\
          read LR s = returnaddress /\ C_ARGUMENTS [state;data;word n] s /\
          read (memory :> bytes(data,64*n)) s = D /\ sha1_hw_state state h s)
     (\s. read PC s = returnaddress /\ sha1_hw_state state (sha1_hash_blocks m h n) s)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(state,20); memory :> bytes(word_sub stackpointer (word 64),64)])`,
  REWRITE_TAC[fst SHA1_ARMV4_EXEC; sha1_hw_state] THEN
  AARCH32_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(1,2) ~qreglist:`[Q4;Q5;Q6;Q7]`
    SHA1_ARMV4_EXEC (REWRITE_RULE[fst SHA1_ARMV4_EXEC; sha1_hw_state] SHA1_HW_CORE)
    `[]:((aarch32state,int32)component)list` 64);;

(* In the integer routine R3-R7 contain the working variables in rotating
   order. C, D and E have an implicit right rotation by two bits. *)
let SHA1_NOHW_BITS = prove
 (`(!b c d:int32. word_xor (word_and b (word_ror (word_xor c d) 2)) (word_ror d 2) =
      sha_choose b (word_ror c 2) (word_ror d 2)) /\
   (!b c d:int32. word_xor b (word_ror (word_xor c d) 2) =
      word_xor b (word_xor (word_ror c 2) (word_ror d 2))) /\
   (!b c d:int32. word_add (word_and b (word_ror (word_xor c d) 2))
                          (word_ror (word_and c d) 2) =
      sha_maj b (word_ror c 2) (word_ror d 2)) /\
   (!a b c d:int32. word_xor (word_ror (word_xor a b) 31) (word_ror (word_xor c d) 31) =
      word_rol (word_xor d (word_xor c (word_xor b a))) 1) /\
   (!x:int32. word_ror (word_ror x 30) 2 = x) /\
   (!x:int32. word_rol x 30 = word_ror x 2) /\
   (!x:int32. word_ror x 27 = word_rol x 5) /\
   (!x:int32. word_bytereverse (word_bytereverse x) = x)`,
  REWRITE_TAC[sha_choose; sha_maj] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* Express the older working variables through the round that made A. *)
let SHA1_WORKING_SHIFT = prove
 (`!m h t.
      EL 1 (sha1_compress_rounds m h (t+1)) = EL 0 (sha1_compress_rounds m h t) /\
      EL 2 (sha1_compress_rounds m h (t+1)) = word_ror (EL 1 (sha1_compress_rounds m h t)) 2 /\
      EL 3 (sha1_compress_rounds m h (t+1)) = EL 2 (sha1_compress_rounds m h t) /\
      EL 4 (sha1_compress_rounds m h (t+1)) = EL 3 (sha1_compress_rounds m h t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT2 sha1_compress_rounds; sha1_working_step] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[SHA1_NOHW_BITS]);;

let sha1_rounds_at t = mk_comb(`sha1_compress_rounds m h`,mk_small_numeral t);;
let sha1_word_at k l = mk_comb(mk_comb(`EL:num->int32 list->int32`,mk_small_numeral k),l);;

let sha1_register t k =
  if k < t then sha1_word_at 0 (sha1_rounds_at (t-k)) else
  let x = sha1_word_at (k-t) `h:int32 list` in
  if k-t < 2 then x else vsubst [x,`x:int32`] `word_ror (x:int32) 30`;;

let rec SHA1_STATE_WORD t k =
  let tm = sha1_word_at k (sha1_rounds_at t) in
  if t = 0 then REWRITE_CONV[CONJUNCT1 sha1_compress_rounds] tm
  else if k = 0 then REFL tm else
  let th = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
             (SPECL [`m:int32 list`;`h:int32 list`;mk_small_numeral(t-1)] SHA1_WORKING_SHIFT) in
  REWRITE_CONV[th; SHA1_STATE_WORD (t-1) (k-1)] tm;;

(* The next A is the sum in the machine's order. For majority the machine
   adds the two disjoint terms separately. *)
let sha1_nohw_step t =
  let s = sha1_rounds_at t in
  let a,b,c,d,e = sha1_register t 0,sha1_register t 1,sha1_register t 2,
                   sha1_register t 3,sha1_register t 4 in
  let at v = mk_comb(v,mk_small_numeral t) in
  let k = rhs(concl((REWRITE_CONV[sha1_k] THENC NUM_REDUCE_CONV) (at `sha1_k`))) in
  let w = at `sha1_msg_schedule m` in
  let sum = vsubst [a,`a:int32`;e,`e:int32`;k,`k:int32`;w,`w:int32`]
            `word_add (word_add (word_add k (word_ror e 2)) (word_ror a 27)) w:int32` in
  let expr = vsubst [sum,`x:int32`;b,`b:int32`;c,`c:int32`;d,`d:int32`]
    (if t < 20 then `word_add x (word_xor (word_and b (word_ror (word_xor c d) 2)) (word_ror d 2)):int32`
     else if 40 <= t && t < 60 then `word_add (word_add x (word_and b (word_ror (word_xor c d) 2)))
                                               (word_ror (word_and c d) 2):int32`
     else `word_add x (word_xor b (word_ror (word_xor c d) 2)):int32`) in
  let step = CONV_RULE(LAND_CONV(RAND_CONV NUM_ADD_CONV))
    (INST [mk_small_numeral t,`t:num`] (CONJUNCT2 sha1_compress_rounds)) in
  let form = GSYM(CONV_RULE(RAND_CONV(REWRITE_CONV[sha1_working_step]))
                    (AP_TERM (rator (sha1_word_at 0 s)) step)) in
  let start = CONV_RULE(LAND_CONV(DEPTH_CONV EL_CONV)) form in
  let expand = CONV_RULE(LAND_CONV(REWRITE_CONV[sha1_f;sha1_k] THENC NUM_REDUCE_CONV THENC
                      REWRITE_CONV(map (SHA1_STATE_WORD t) (0--4)))) start in
  TRANS (prove(mk_eq(expr,lhs(concl expand)),
          REWRITE_TAC[GSYM WORD_ADD_ASSOC; SHA1_NOHW_BITS] THEN CONV_TAC WORD_RULE)) expand;;

let SHA1_NOHW_ROUNDS = map sha1_nohw_step (0--79);;

(* Words 16 through 79 combine the two rotate-and-XOR pairs loaded from
   the descending schedule. *)
let SHA1_NOHW_SCHEDULE =
  let w t = mk_comb(`sha1_msg_schedule m`,mk_small_numeral t) in
  map (fun t ->
    let lhs = vsubst [w(t-16),`a:int32`; w(t-14),`b:int32`;
                      w(t-8),`c:int32`; w(t-3),`d:int32`]
               `word_xor (word_ror (word_xor a b) 31) (word_ror (word_xor c d) 31):int32` in
    prove(mk_eq(lhs,w t),CONV_TAC(RAND_CONV(REWR_CONV sha1_msg_schedule)) THEN
      CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[SHA1_NOHW_BITS])) (16--79);;

let SHA1_NOHW_FEED =
  map (fun k ->
    let x = sha1_register 80 k in
    let y = if k < 2 then x else vsubst[x,`x:int32`] `word_ror (x:int32) 2` in
    let eq = mk_eq(mk_binop `word_add:int32->int32->int32` (sha1_word_at k `h:int32 list`) y,
                   sha1_word_at k `sha1_block m h`) in
    prove(eq,REWRITE_TAC[sha1_block] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[SHA1_STATE_WORD 80 k; WORD_ADD_SYM])) (0--4);;

(* ------------------------------------------------------------------------- *)
(* The integer routine, sha1_block_data_order_nohw.                          *)
(* ------------------------------------------------------------------------- *)

(* Each of the three round loops ends with TEQ of LR, the descending
   schedule pointer, against SP; the others are SP-relative constants. *)
let SHA1_NOHW_TEQ = prove
 (`(!sp:int32 a b. val(word_xor (word_add sp (word a)) (word_add sp (word b))) = 0 <=>
                   (word a:int32) = word b) /\
   (!sp:int32 a. val(word_xor (word_add sp (word a)) sp) = 0 <=> (word a:int32) = word 0)`,
  REWRITE_TAC[VAL_EQ_0; WORD_XOR_EQ_0] THEN CONJ_TAC THENL
   [MESON_TAC[WORD_RULE `word_sub (word_add (sp:int32) a) sp = a`]; CONV_TAC WORD_RULE]);;

(* The block's last TEQ, of the next block's address against the end. *)
let SHA1_NOHW_LAST = prove
 (`!data i n.
     i < n /\ 64 * n < 2 EXP 32
     ==> (val(word_xor (word_add (word_add data (word (64 * i))) (word 64))
                       (word_add data (word (64 * n))):int32) = 0 <=> i + 1 = n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_XOR_EQ_0; GSYM WORD_ADD_ASSOC] THEN
  REWRITE_TAC[MESON[WORD_RULE `word_sub (word_add (d:int32) a) d = a`]
               `word_add (d:int32) a = word_add d b <=> a = b`] THEN
  REWRITE_TAC[GSYM WORD_ADD; WORD_EQ; DIMINDEX_32; CONG] THEN
  SUBGOAL_THEN `64 * i + 64 < 2 EXP 32` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC);;

let SHA1_NOHW_SHL6 = prove
 (`!n. word_shl (word n:int32) 6 = word (64 * n)`,
  GEN_TAC THEN REWRITE_TAC[word_shl; VAL_WORD; DIMINDEX_32; WORD_EQ; CONG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[MULT_SYM]);;

(* Block i's words, as the schedule's first sixteen. *)
let SHA1_NOHW_BLOCK_WORDS = prove
 (`!(s:aarch32state) data n D m i.
     sha1_armv4_input D n m /\ i < n /\ read (memory :> bytes(data,64 * n)) s = D
     ==> !j. j < 16
             ==> read (memory :> bytes32 (word_add (word_add data (word (64 * i)))
                                                   (word (4 * j)))) s =
                 word_bytereverse (sha1_msg_schedule (m i) j)`,
  REWRITE_TAC[sha1_armv4_input] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  MP_TAC(SPECL [`s:aarch32state`; `data:int32`; `64 * n`; `D:num`; `64 * i + 4 * j`]
               SHA1_DATA_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * (64 * i + 4 * j) = 32 * (16 * i + j)`] THEN
  ONCE_REWRITE_TAC[sha1_msg_schedule] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Pointers as a base plus a constant, and the working registers' values in
   the spec's terms, so each round's lemma applies as the code reaches it. *)
let SHA1_NOHW_NORM_TAC =
  let rules = SHA1_NOHW_ROUNDS @ SHA1_NOHW_SCHEDULE @ SHA1_NOHW_FEED @
              [last(CONJUNCTS SHA1_NOHW_BITS)] in
  let sub = WORD_RULE `!x:int32 n. word_sub x (word n) = word_add x (word_neg (word n))` in
  let norm = TOP_DEPTH_CONV(GEN_REWRITE_CONV I rules) THENC
    REWRITE_CONV[sub] THENC DEPTH_CONV WORD_RED_CONV THENC
    REWRITE_CONV[WORD_ADD_ASSOC_CONSTS] THENC DEPTH_CONV(NUM_ADD_CONV ORELSEC WORD_RED_CONV)
    THENC REWRITE_CONV[WORD_ADD_0] in
  let regs = ["R0";"R1";"R2";"R3";"R4";"R5";"R6";"R7";"R8";"R9";"R10";"R11";"R12";"SP";"LR"] in
  RULE_ASSUM_TAC(fun th -> match concl th with
    | Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const(n,_)),_)),_)
      when mem n regs -> CONV_RULE(RAND_CONV norm) th
    | _ -> th);;

(* Resolves each loop's TEQ and the carry CMN and CMP set for the shared
   loop of rounds 20-39 and 60-79, so its branches step. *)
let SHA1_NOHW_PC_TAC =
  let conv = REWRITE_CONV[SHA1_NOHW_TEQ; WORD_XOR_REFL; ADD_0; WORD_SUB_0; INT_SUB_RZERO] THENC
             DEPTH_CONV WORD_RED_CONV THENC REWRITE_CONV[] in
  RULE_ASSUM_TAC(fun th -> match concl th with
    | Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),f),_)),_)
        when f = `PC` || f = `ZF` || f = `CF` -> CONV_RULE(RAND_CONV conv) th
    | _ -> th);;

let SHA1_NOHW_STEPS_TAC ns =
  MAP_EVERY (fun i -> AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [i] THEN
                      SHA1_NOHW_NORM_TAC THEN SHA1_NOHW_PC_TAC) ns;;

let sha1_nohw_words base h =
  String.concat " /\\ " (map (fun k ->
    Printf.sprintf "read (memory :> bytes32 (%s)) s = EL %d (%s)"
      (if k = 0 then base else Printf.sprintf "word_add %s (word %d)" base (4 * k))
      k h) (0--4));;

let sha1_nohw_regs h =
  String.concat " /\\ " (map (fun k ->
    Printf.sprintf "read R%d s = EL %d (%s)" (3 + k) k h) (0--4));;

(* Prove the trace and functional result in one execution. The existential
   witness is outside every input, including the state words and message,
   and its arguments name just the public values it may use. *)
let sha1_trace_goal trace goal =
  let xs,b = strip_forall goal in
  let premise,b = dest_imp b in
  let ensures,args = strip_comb b in
  let step,p,q,c = match args with [a;b;c;d] -> a,b,c,d
                    | _ -> failwith "expected an ensures goal" in
  let e = `e:aarch32_uarch_event list` in
  let with_events pred value =
    let s,body = dest_abs pred in
    let observed = mk_comb(`read events:aarch32state->aarch32_uarch_event list`,s) in
    mk_abs(s,mk_conj(body,mk_eq(observed,value))) in
  let after = list_mk_icomb "APPEND" [trace;e] in
  let result = list_mk_comb(ensures,[step;with_events p e;with_events q after;c]) in
  list_mk_exists (subtract (frees trace) xs,
    list_mk_forall(xs@[e],mk_imp(premise,result)));;

(* Dropping the event postcondition recovers the functional contract for
   every initial event history. *)
let SHA1_FORGET_TRACE = prove
 (`!step (observe:S->E) P Q C (add:E->E).
     (!e. ensures step (\s. P s /\ observe s = e)
                       (\s. Q s /\ observe s = add e) C)
     ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:S` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`observe (s:S):E`; `s:S`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  SIMP_TAC[]);;

(* Splits the events a proof reaches, CONS and APPEND around the initial
   history e, as one list before e, which the witness then unifies with. *)
let sha1_events_split e tm =
  let rec before t =
    if t = e then mk_list([],hd(snd(dest_type(type_of e)))) else
    match strip_comb t with
    | Const("CONS",_),[h;t'] -> mk_icomb(mk_icomb(`CONS:A->A list->A list`,h),before t')
    | Const("APPEND",_),[a;t'] -> list_mk_icomb "APPEND" [a;before t']
    | _ -> failwith "sha1_events_split" in
  prove(mk_eq(tm,list_mk_icomb "APPEND" [before tm;e]),
        REWRITE_TAC[APPEND; GSYM APPEND_ASSOC]);;

let SHA1_TRACE_WITNESS_TAC : tactic = fun (asl,w as gl) ->
  let e = rand(rand w) in
  (CONV_TAC(LAND_CONV(sha1_events_split e)) THEN
   AP_THM_TAC THEN AP_TERM_TAC THEN UNIFY_F_EVENTS_TAC) gl;;

let sha1_forget_trace th =
  let xs,_ = strip_forall(concl th) in
  let th = SPECL xs th in
  let h,_ = dest_imp(concl th) in
  GENL (butlast xs) (DISCH h
    (MATCH_MP SHA1_FORGET_TRACE (GEN (last xs) (UNDISCH th))));;

(* One block, from the loop's head at 0xc to its branch at 0x4f8: the state,
   in memory and in R3-R7, compresses block i. The 320-byte frame holds the
   descending schedule. *)
let SHA1_NOHW_BLOCK_GOAL =
  let h0 = "sha1_hash_blocks m hh i" and h1 = "sha1_hash_blocks m hh (i + 1)" in
  parse_term (Printf.sprintf
 "!pc sp state data n D m hh i.
   i < n /\\ 64 * n < 2 EXP 32 /\\
   aarch32_nowrap (word pc:int32) 0x13f4 /\\ aarch32_nowrap data (64 * n) /\\
   aarch32_nowrap state 20 /\\ aligned 4 state /\\
   aarch32_nowrap sp 320 /\\ aligned 4 sp /\\
   nonoverlapping (word pc,0x13f4) (state,20) /\\
   nonoverlapping (word pc,0x13f4) (sp,320) /\\
   nonoverlapping (sp,320) (state,20) /\\
   nonoverlapping (data,64 * n) (sp,320) /\\
   nonoverlapping (data,64 * n) (state,20) /\\
   sha1_armv4_input D n m
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\\
         read PC s = word (pc + 0xc) /\\ read SP s = word_add sp (word 320) /\\
         read R0 s = state /\\ read R1 s = word_add data (word (64 * i)) /\\
         read R2 s = word_add data (word (64 * n)) /\\
         read (memory :> bytes(data,64 * n)) s = D /\\ %s /\\ %s)
    (\\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\\
         read PC s = word (pc + 0x4f8) /\\
         (read SP s = word_add sp (word 320) /\\
          read R0 s = state /\\ read R1 s = word_add data (word (64 * (i + 1))) /\\
          read R2 s = word_add data (word (64 * n)) /\\
          read (memory :> bytes(data,64 * n)) s = D /\\ %s /\\ %s) /\\
         (read ZF s <=> i + 1 = n))
    (MAYCHANGE [PC; SP; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(sp,320); memory :> bytes(state,20)] ,,
     MAYCHANGE [events])"
  (sha1_nohw_words "state" h0) (sha1_nohw_regs h0)
  (sha1_nohw_words "state" h1) (sha1_nohw_regs h1));;

(* Reads block i's words and the first round constant, after showing the
   block disjoint from the frame and the state. *)
let SHA1_NOHW_BLOCK_SETUP_TAC =
  REWRITE_TAC[SOME_FLAGS; fst SHA1_ARMV4_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2 sha1_hash_blocks] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add data (word (64 * i)):int32) 64`
  ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `64 * n` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add data (word (64 * (i + 1))):int32 =
                word_add (word_add data (word (64 * i))) (word 64)`
  SUBST1_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; WORD_ADD; GSYM WORD_ADD_ASSOC] THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_add data (word (64 * i)):int32,64) (sp,320) /\
                nonoverlapping (word_add data (word (64 * i)):int32,64) (state,20)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`s0:aarch32state`; `data:int32`; `n:num`; `D:num`; `m:num->int32 list`;
                `i:num`] SHA1_NOHW_BLOCK_WORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun j ->
    ASSUME_TAC(REWRITE_RULE[WORD_ADD_0]
      (CONV_RULE(DEPTH_CONV NUM_RED_CONV) (MP (SPEC (mk_small_numeral j) th)
         (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool`
            (mk_small_numeral j) `16`))))))) (0--15)) THEN
  MAP_EVERY (fun j -> MP_TAC(SPECL [`pc:num`;`s0:aarch32state`]
               (REWRITE_RULE[GSYM WORD_ADD] (SHA1_READ_RULE (1280+4*j))))) (0--3) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `blk = word_add data (word (64 * i)):int32` THEN
  ABBREV_TAC `h = sha1_hash_blocks m hh i` THEN
  ABBREV_TAC `w = (m:num->int32 list) i`;;

(* The block's 1,220 instructions, through the loops of each twenty rounds
   unrolled, the feed-forward and the TEQ of the next block's address. *)
let SHA1_NOHW_BLOCK_TRACE = new_specification ["sha1_nohw_block_events"] (prove
 (sha1_trace_goal
   `f (pc:num) (sp:int32) (state:int32) (data:int32) (i:num):aarch32_uarch_event list`
   SHA1_NOHW_BLOCK_GOAL,
  META_EXISTS_TAC THEN SHA1_NOHW_BLOCK_SETUP_TAC THEN
  SHA1_NOHW_STEPS_TAC (1--1220) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "blk" THEN ASM_SIMP_TAC[SHA1_NOHW_LAST] THEN EXPAND_TAC "blk" THEN
  SHA1_TRACE_WITNESS_TAC));;

let SHA1_NOHW_BLOCK = sha1_forget_trace SHA1_NOHW_BLOCK_TRACE;;

(* From the loop's head, after the prologue, to its exit, over the message
   as one region, which stepping keeps. *)
let sha1_init_list = "[h0; h1; h2; h3; h4]";;

let sha1_plain_words base =
  String.concat " /\\ " (map (fun k ->
    Printf.sprintf "read (memory :> bytes32 (%s)) s = h%d"
      (if k = 0 then base else Printf.sprintf "word_add %s (word %d)" base (4 * k)) k) (0--4));;

let SHA1_NOHW_CORE_GOAL =
  let hn = "sha1_hash_blocks m " ^ sha1_init_list ^ " n" in
  parse_term (Printf.sprintf
 "!pc sp state data n D m h0 h1 h2 h3 h4.
   0 < n /\\ 64 * n < 2 EXP 32 /\\
   aarch32_nowrap (word pc:int32) 0x13f4 /\\ aarch32_nowrap data (64 * n) /\\
   aarch32_nowrap state 20 /\\ aligned 4 state /\\
   aarch32_nowrap sp 320 /\\ aligned 4 sp /\\
   nonoverlapping (word pc,0x13f4) (state,20) /\\
   nonoverlapping (word pc,0x13f4) (sp,320) /\\
   nonoverlapping (sp,320) (state,20) /\\
   nonoverlapping (data,64 * n) (sp,320) /\\
   nonoverlapping (data,64 * n) (state,20) /\\
   sha1_armv4_input D n m
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\\
         read PC s = word (pc + 0xc) /\\ read SP s = word_add sp (word 320) /\\
         read R0 s = state /\\ read R1 s = data /\\
         read R2 s = word_add data (word (64 * n)) /\\
         read (memory :> bytes(data,64 * n)) s = D /\\ %s /\\
         read R3 s = h0 /\\ read R4 s = h1 /\\ read R5 s = h2 /\\
         read R6 s = h3 /\\ read R7 s = h4)
    (\\s. read PC s = word (pc + 0x4fc) /\\ read SP s = word_add sp (word 320) /\\ %s)
    (MAYCHANGE [PC; SP; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(sp,320); memory :> bytes(state,20)] ,,
     MAYCHANGE [events])"
  (sha1_plain_words "state") (sha1_nohw_words "state" hn));;

(* At the loop's head after i blocks, and at its branch with the flag. *)
let SHA1_NOHW_INV =
  let hi = "sha1_hash_blocks m " ^ sha1_init_list ^ " i" in
  parse_term (Printf.sprintf
 "\\i s. (read SP s = word_add sp (word 320) /\\ read R0 s = state /\\
         read R1 s = word_add data (word (64 * i)) /\\
         read R2 s = word_add data (word (64 * n)) /\\
         read (memory :> bytes(data,64 * n)) s = D /\\ %s /\\ %s) /\\
        (read ZF s <=> i = n)"
  (sha1_nohw_words "state" hi) (sha1_nohw_regs hi));;

(* Each iteration appends the block's observations and the loop branch. *)
let sha1_armv4_loop_events = new_recursive_definition num_RECURSION
 `(sha1_armv4_loop_events head branch done_pc body n 0 = []) /\
  (sha1_armv4_loop_events head branch done_pc body n (SUC i) =
   CONS (EventJump (word branch:int32,word (if SUC i = n then done_pc else head)))
     (APPEND (body i) (sha1_armv4_loop_events head branch done_pc body n i)))`;;

(* The trace loop runs the branch in its iteration, so its head needs only
   the data invariant and the event history. *)
let sha1_trace_inv inv trace =
  let args,body = strip_abs inv in
  let observed = mk_comb(`read events:aarch32state->aarch32_uarch_event list`,last args) in
  let history = list_mk_icomb "APPEND" [trace;`e:aarch32_uarch_event list`] in
  list_mk_abs(args,mk_conj(fst(dest_conj body),mk_eq(observed,history)));;

let sha1_nohw_loop_events =
 `sha1_armv4_loop_events (pc + 0xc) (pc + 0x4f8) (pc + 0x4fc)
    (sha1_nohw_block_events pc sp state data) n`;;

(* The block's postcondition is the intermediate assertion. It keeps the
   code loaded, so the branch steps from it. *)
let SHA1_BLOCK_THEN_BRANCH_TAC block =
  MP_TAC block THEN ASM_REWRITE_TAC[SOME_FLAGS; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(fun th ->
    let _,args = strip_comb(concl th) in
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC (el 2 args) THEN
    CONJ_TAC THENL [MAYCHANGE_IDEMPOT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[GSYM CONJ_ASSOC] THEN ACCEPT_TAC th; ALL_TAC]) THEN
  ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ADD1; sha1_armv4_loop_events; APPEND; GSYM APPEND_ASSOC] THEN
  REWRITE_TAC[ADD1] THEN
  ASM_CASES_TAC `i + 1 = n` THEN
  ASM_SIMP_TAC[ARITH_RULE `i < n ==> (i + 1 < n <=> ~(i + 1 = n))`];;

let SHA1_NOHW_CORE_TRACE = prove
 (sha1_trace_goal (mk_comb(sha1_nohw_loop_events,`n:num`)) SHA1_NOHW_CORE_GOAL,
  REWRITE_TAC[SOME_FLAGS; fst SHA1_ARMV4_EXEC; GSYM CONJ_ASSOC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `n:num` `pc + 0xc` `pc + 0x4fc`
    (sha1_trace_inv SHA1_NOHW_INV (mk_comb(sha1_nohw_loop_events,`i:num`))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; CONJUNCT1 sha1_hash_blocks;
                sha1_armv4_loop_events; APPEND] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SHA1_BLOCK_THEN_BRANCH_TAC
   (SPECL [`pc:num`; `sp:int32`; `state:int32`; `data:int32`; `n:num`; `D:num`;
           `m:num->int32 list`; `[h0;h1;h2;h3;h4]:int32 list`; `i:num`;
           list_mk_icomb "APPEND" [mk_comb(sha1_nohw_loop_events,`i:num`);
                                  `e:aarch32_uarch_event list`]]
          SHA1_NOHW_BLOCK_TRACE));;

let SHA1_NOHW_CORE = sha1_forget_trace SHA1_NOHW_CORE_TRACE;;

(* From the routine's entry to its return. The prologue pushes R4-R12 and
   LR into the 40 bytes below SP, and the rounds' frame takes the 320 below
   those; the epilogue pops the return address into PC. The proof names the
   frame by its base, the stack pointer less 360. *)
let SHA1_BLOCK_DATA_ORDER_NOHW_GOAL =
  let hn = "sha1_hash_blocks m " ^ sha1_init_list ^ " n" in
  parse_term (Printf.sprintf
 "!state data n D m h0 h1 h2 h3 h4 pc stackpointer returnaddress.
   0 < n /\\ 64 * n < 2 EXP 32 /\\
   aarch32_nowrap (word pc:int32) 0x13f4 /\\ aarch32_nowrap data (64 * n) /\\
   aarch32_nowrap state 20 /\\ aligned 4 state /\\
   nonoverlapping (word pc,0x13f4) (state,20) /\\
   nonoverlapping (data,64 * n) (state,20) /\\
   sha1_armv4_input D n m /\\
   aarch32_bx_target returnaddress /\\ aligned 4 stackpointer /\\
   aarch32_nowrap (word_sub stackpointer (word 360)) 360 /\\
   nonoverlapping (word_sub stackpointer (word 360),360) (word pc,0x13f4) /\\
   nonoverlapping (word_sub stackpointer (word 360),360) (state,20) /\\
   nonoverlapping (word_sub stackpointer (word 360),360) (data,64 * n)
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\\
         read PC s = word pc /\\
         read SP s = stackpointer /\\ read LR s = returnaddress /\\
         C_ARGUMENTS [state; data; word n] s /\\
         read (memory :> bytes(data,64 * n)) s = D /\\ %s)
    (\\s. read PC s = returnaddress /\\ %s)
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(state,20);
                memory :> bytes(word_sub stackpointer (word 360),360)])"
  (sha1_plain_words "state") (sha1_nohw_words "state" hn));;

(* The pop observes the saved registers and the return address. Only its
   final jump observes the latter. *)
let sha1_nohw_trace =
  let loop = vsubst [`word_sub stackpointer (word 360):int32`,`sp:int32`]
                    (mk_comb(sha1_nohw_loop_events,`n:num`)) in
  vsubst [loop,`loop:aarch32_uarch_event list`]
   `CONS (EventJump (word (pc + 0x4fc):int32,returnaddress))
     (CONS (EventLoad (word_sub stackpointer (word 40),40))
       (APPEND loop [EventLoad (state,20); EventStore (word_sub stackpointer (word 40),40)]))`;;

let SHA1_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_TRACE = prove
 (sha1_trace_goal sha1_nohw_trace SHA1_BLOCK_DATA_ORDER_NOHW_GOAL,
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              fst SHA1_ARMV4_EXEC] THEN
  REPEAT GEN_TAC THEN
  SPEC_TAC(`returnaddress:int32`,`returnaddress:int32`) THEN
  SPEC_TAC(`stackpointer:int32`,`stackpointer:int32`) THEN
  WORD_FORALL_OFFSET_TAC 360 THEN X_GEN_TAC `sp:int32` THEN
  X_GEN_TAC `returnaddress:int32` THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
    [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `R11`] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC SHA1_ARMV4_EXEC (1--3) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SHA1_NOHW_SHL6]) THEN
  MP_TAC(SPECL [`pc:num`; `sp:int32`; `state:int32`; `data:int32`; `n:num`; `D:num`;
                `m:num->int32 list`; `h0:int32`; `h1:int32`; `h2:int32`; `h3:int32`;
                `h4:int32`; `read events (s3:aarch32state)`] SHA1_NOHW_CORE_TRACE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THENL
     [MP_TAC(SPECL [`sp:int32`; `360`; `0`; `320`] AARCH32_NOWRAP_OFFSET) THEN
      ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV;
      ALIGNED_WORD_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[SOME_FLAGS]) THEN
  AARCH32_BIGSTEP_TAC SHA1_ARMV4_EXEC "s4" THEN
  AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [5] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND; GSYM APPEND_ASSOC]);;

let SHA1_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_CORRECT = sha1_forget_trace SHA1_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_TRACE;;

(* ------------------------------------------------------------------------- *)
(* The NEON routine, sha1_block_data_order_neon.                             *)
(* ------------------------------------------------------------------------- *)

(* The NEON routine keeps the working variables' true values in R3-R7 and
   computes choice, parity and majority in these forms. *)
let SHA1_NEON_BITS = prove
 (`(!b c d:int32. word_xor (word_and c b) (word_and d (word_not b)) = sha_choose b c d) /\
   (!b c d:int32. word_xor (word_xor b d) c = word_xor b (word_xor c d)) /\
   (!x b c d:int32. word_add (word_add x (word_and c d)) (word_and (word_xor c d) b) =
                    word_add x (sha_maj b c d))`,
  REWRITE_TAC[sha_choose; sha_maj] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_BLAST) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`word_and c d:int32`; `word_and (word_xor c d) b:int32`] WORD_ADD_OR) THEN
  ANTS_TAC THENL [CONV_TAC WORD_BLAST; DISCH_THEN SUBST1_TAC] THEN CONV_TAC WORD_BLAST);;

let sha1_beta_all tm = rhs(concl(DEPTH_CONV BETA_CONV tm));;

let sha1_neon_step t =
  let s = sha1_rounds_at t in
  let reg k = rhs(concl(SHA1_STATE_WORD t k)) in
  let a,b,c,d,e = reg 0,reg 1,reg 2,reg 3,reg 4 in
  let at v = mk_comb(v,mk_small_numeral t) in
  let k = rhs(concl((REWRITE_CONV[sha1_k] THENC NUM_REDUCE_CONV) (at `sha1_k`))) in
  let w = at `sha1_msg_schedule m` in
  let f = if t < 20 then `sha_choose:int32->int32->int32->int32`
          else if 40 <= t && t < 60 then `sha_maj:int32->int32->int32->int32`
          else `\x y z:int32. word_xor x (word_xor y z)` in
  let fv = sha1_beta_all (list_mk_comb(f,[b;c;d])) in
  let expr = vsubst [a,`a:int32`;e,`e:int32`;k,`k:int32`;w,`w:int32`;fv,`f:int32`]
    `word_add (word_add (word_add e (word_add w k)) (word_ror a 27)) f:int32` in
  let goal = mk_eq(expr, sha1_word_at 0 (sha1_rounds_at (t+1))) in
  let step = CONV_RULE(LAND_CONV(RAND_CONV NUM_ADD_CONV))
    (INST [mk_small_numeral t,`t:num`] (CONJUNCT2 sha1_compress_rounds)) in
  prove(goal,
    REWRITE_TAC[step; sha1_working_step; sha1_f; sha1_k] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC(map (SHA1_STATE_WORD t) (0--4)) THEN
    REWRITE_TAC[SHA1_NOHW_BITS] THEN CONV_TAC WORD_RULE);;

let SHA1_NEON_ROUNDS = map sha1_neon_step (0--79);;

(* Its feed-forward adds the incoming state second. *)
let SHA1_NEON_FEED =
  map (fun k ->
    let x = rhs(concl(SHA1_STATE_WORD 80 k)) in
    let eq = mk_eq(mk_binop `word_add:int32->int32->int32` x (sha1_word_at k `h:int32 list`),
                   sha1_word_at k `sha1_block m h`) in
    prove(eq,REWRITE_TAC[sha1_block] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[SHA1_STATE_WORD 80 k])) (0--4);;

(* The schedule's lane operations: VEXT's windows, lanewise XOR, and the
   rotate VADD and VSRI build. *)
let SHA1_QUAD_ZERO = prove
 (`word 0:int128 = sha1_quad (word 0) (word 0) (word 0) (word 0)`,
  REWRITE_TAC[sha1_quad] THEN CONV_TAC WORD_BLAST);;
let SHA1_QUAD_EXT = prove
 (`(!a b c d e f g h:int32.
      word_subword (word_join (sha1_quad e f g h) (sha1_quad a b c d):256 word) (32,128) =
      sha1_quad b c d e) /\
   (!a b c d e f g h:int32.
      word_subword (word_join (sha1_quad e f g h) (sha1_quad a b c d):256 word) (64,128) =
      sha1_quad c d e f)`,
  REWRITE_TAC[sha1_quad] THEN CONV_TAC WORD_BLAST);;
let SHA1_QUAD_XOR = prove
 (`!a b c d a' b' c' d':int32.
      word_xor (sha1_quad a b c d) (sha1_quad a' b' c' d') =
      sha1_quad (word_xor a a') (word_xor b b') (word_xor c c') (word_xor d d')`,
  REWRITE_TAC[sha1_quad] THEN CONV_TAC WORD_BLAST);;
let SHA1_NEON_ROL = prove
 (`(!x:int32. word_or (word_ushr x 31) (word_and (word_add x x) (word 4294967294)) =
              word_rol x 1) /\
   (!x t:int32. word_xor (word_xor x (word_ushr t 30)) (word_shl t 2) =
                word_xor x (word_rol (word_rol t 1) 1)) /\
   (!x:int32. word_or (word_shl x 2) (word_and (word_ushr x 30) (word 3)) = word_rol x 2)`,
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[WORD_RULE `word_add x x:int32 = word_shl x 1`] THEN CONV_TAC WORD_BLAST;
    CONV_TAC WORD_BLAST; CONV_TAC WORD_BLAST]);;

(* Words 16 through 79 as the lanes compute them: the first three lanes
   rotate their XOR, and the last adds the rotate of the first lane's new
   word, which it needs before it exists. *)
let SHA1_SCHEDULE_32 = prove
 (`!a b c d e f g h i j:int32.
     word_rol (word_xor (word_rol (word_xor a (word_xor b (word_xor c d))) 1)
              (word_xor (word_rol (word_xor b (word_xor e (word_xor f g))) 1)
              (word_xor (word_rol (word_xor c (word_xor f (word_xor h i))) 1)
                        (word_rol (word_xor d (word_xor g (word_xor i j))) 1)))) 1 =
     word_rol (word_xor a (word_xor (word_xor j e) h)) 2`,
  let rol_xor = CONJ (WORD_BLAST `!x y:int32. word_rol (word_xor x y) 1 =
                                              word_xor (word_rol x 1) (word_rol y 1)`)
                     (WORD_BLAST `!x y:int32. word_rol (word_xor x y) 2 =
                                              word_xor (word_rol x 2) (word_rol y 2)`)
  and rol_rol = WORD_BLAST `!x:int32. word_rol (word_rol x 1) 1 = word_rol x 2` in
  REWRITE_TAC[rol_xor; rol_rol] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_XOR] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC TAUT);;

let SHA1_NEON_SCHEDULE =
  let w t = mk_comb(`sha1_msg_schedule m`,mk_small_numeral t) in
  let unfold t = CONV_RULE(RAND_CONV(DEPTH_CONV NUM_RED_CONV THENC REWRITE_CONV[]))
                   (REWR_CONV sha1_msg_schedule (w t)) in
  let rule t tm = prove(tm, CONV_TAC(RAND_CONV(REWR_CONV sha1_msg_schedule)) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN CONV_TAC WORD_BLAST) in
  (* From 32 on, the routine uses W[t] = ROL(W[t-6] ^ W[t-16] ^ W[t-28] ^
     W[t-32], 2), which unfolding the recurrence twice gives. *)
  let rule32 t =
    let gen = SPECL (map (fun k -> w(t-k)) [6;11;17;19;16;22;24;28;30;32]) SHA1_SCHEDULE_32 in
    let unf = (REWR_CONV(unfold t) THENC
               ONCE_REWRITE_CONV(map unfold [t-3; t-8; t-14; t-16])) (w t) in
    SYM(TRANS unf gen) in
  flat(map (fun t ->
    let s = [w(t-3),`a:int32`; w(t-8),`b:int32`; w(t-14),`c:int32`; w(t-16),`d:int32`] in
    [rule t (mk_eq(vsubst s `word_rol (word_xor (word_xor a b) (word_xor c d)) 1:int32`, w t));
     rule t (mk_eq(vsubst s `word_xor (word_rol (word_xor b (word_xor c d)) 1)
                                        (word_rol a 1):int32`, w t))] @
    (if t >= 32 then [rule32 t] else [])) (16--79));;

(* A vector value as quads of named words. *)
let SHA1_QUAD_HALVES = prove
 (`(!a b c d:int32. word_subword (sha1_quad a b c d) (0,64):int64 = word_join b a) /\
   (!a b c d:int32. word_subword (sha1_quad a b c d) (64,64):int64 = word_join d c) /\
   (!c d:int32. word_join (word_join d c:int64) (word 0:int64):int128 =
                sha1_quad (word 0) (word 0) c d) /\
   (!a b:int32. word_join (word 0:int64) (word_join b a:int64):int128 =
                sha1_quad a b (word 0) (word 0))`,
  REWRITE_TAC[sha1_quad] THEN CONV_TAC WORD_BLAST);;

(* Both of XOR's zero laws. `common/polyval_ghash.ml`, which the GHASH
   proofs load before this one, rebinds HOL Light's WORD_XOR_0 to the right
   law alone. *)
let SHA1_XOR_0 = prove
 (`(!x:int32. word_xor (word 0) x = x) /\ (!x:int32. word_xor x (word 0) = x)`,
  CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let SHA1_NEON_LANE_CONV =
  let rules = CONJUNCTS SHA1_QUAD_EXT @ [SHA1_QUAD_XOR] @ SHA1_HW_LANES @
              CONJUNCTS SHA1_QUAD_HALVES @
              [SHA1_HW_REVERSE; GSYM sha1_quad] @ CONJUNCTS SHA1_NEON_ROL @
              CONJUNCTS SHA1_XOR_0 @ SHA1_NEON_SCHEDULE in
  REWRITE_CONV[SHA1_QUAD_ZERO] THENC
  TOP_DEPTH_CONV(FIRST_CONV[GEN_REWRITE_CONV I rules; WORD_SIMPLE_SUBWORD_CONV;
                            WORD_RED_CONV]) THENC
  REWRITE_CONV[GSYM SHA1_QUAD_ZERO];;

let sha1_is_vec_fact th =
  try (match lhs(concl th) with
         Comb(Comb(Const("read",_),Const(n,_)),_) -> n.[0] = 'Q'
       | Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),Comb(Const("bytes64",_),_))),_) -> true
       | _ -> false)
  with Failure _ -> false;;

let SHA1_NEON_Q_TAC =
  RULE_ASSUM_TAC(fun th -> if sha1_is_vec_fact th then
    CONV_RULE(RAND_CONV SHA1_NEON_LANE_CONV) th else th);;

(* A doubleword VST1 stores to the frame at sp as its two words. *)
let SHA1_NEON_SPLIT64 = prove
 (`!(a:int32) (s:aarch32state) (x1:int32) (x0:int32).
     read (memory :> bytes64 a) s = word_join x1 x0
     ==> read (memory :> bytes32 a) s = x0 /\
         read (memory :> bytes32 (word_add a (word 4))) s = x1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 READ_MEMORY_BYTESIZED_SPLIT))] THEN
  DISCH_THEN(fun th -> MP_TAC(AP_TERM `\x:int64. word_subword x (0,32):int32` th) THEN
                       MP_TAC(AP_TERM `\x:int64. word_subword x (32,32):int32` th)) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[WORD_BLAST `!x:int32. word_subword x (0,32):int32 = x`] THEN SIMP_TAC[]);;

let sha1_ptr_conv =
  let sub = WORD_RULE `!x:int32 n. word_sub x (word n) = word_add x (word_neg (word n))` in
  REWRITE_CONV[sub] THENC DEPTH_CONV WORD_RED_CONV THENC
  REWRITE_CONV[WORD_ADD_ASSOC_CONSTS] THENC DEPTH_CONV(NUM_ADD_CONV ORELSEC WORD_RED_CONV)
  THENC REWRITE_CONV[WORD_ADD_0];;

let sha1_is_frame64 th =
  try (match lhs(concl th) with
         Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),Comb(Const("bytes64",_),a))),_) ->
           free_in `sp:int32` a
       | _ -> false)
  with Failure _ -> false;;

let SHA1_NEON_SPLIT_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if sha1_is_frame64 th then
      MAP_EVERY (ASSUME_TAC o
                 CONV_RULE(LAND_CONV(RATOR_CONV(RAND_CONV(RAND_CONV(RAND_CONV sha1_ptr_conv))))))
        (CONJUNCTS(MATCH_MP SHA1_NEON_SPLIT64 th))
    else failwith "SHA1_NEON_SPLIT_TAC"));;

(* R8 walks the four round constants and steps back to the first. *)
let SHA1_NEON_K_PTR = prove
 (`word_sub (word (pc + 1296)) (word 16):int32 = word (pc + 1280)`,
  REWRITE_TAC[ARITH_RULE `pc + 1296 = (pc + 1280) + 16`; GSYM WORD_ADD] THEN
  CONV_TAC WORD_RULE);;

let SHA1_NEON_REG_TAC =
  let rules = SHA1_NEON_ROUNDS @ SHA1_NEON_FEED @ [last(CONJUNCTS SHA1_NOHW_BITS)] in
  let k_conv = REWRITE_CONV[SHA1_NEON_K_PTR; GSYM WORD_ADD; GSYM ADD_ASSOC] THENC
               NUM_REDUCE_CONV in
  let norm = REWRITE_CONV(CONJUNCTS SHA1_NEON_BITS) THENC
             TOP_DEPTH_CONV(GEN_REWRITE_CONV I rules) THENC sha1_ptr_conv in
  let regs = ["R0";"R1";"R2";"R3";"R4";"R5";"R6";"R7";"R9";"R10";"R11";"R12";"SP";"LR"] in
  RULE_ASSUM_TAC(fun th -> match concl th with
    | Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const(n,_)),_)),_) ->
        if mem n regs then CONV_RULE(RAND_CONV norm) th
        else if n = "R8" then CONV_RULE(RAND_CONV k_conv) th else th
    | _ -> th);;

let SHA1_NEON_STEP_TAC n =
  AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [n] THEN SHA1_NEON_REG_TAC THEN
  SHA1_NEON_Q_TAC THEN SHA1_NEON_SPLIT_TAC;;

(* The loop's state at its head: the hash so far in R3-R7 and the state,
   the block's words in Q0-Q3, and its first twelve words plus their round
   constant in the frame. *)
let sha1_neon_kw blk t =
  Printf.sprintf "word_add (EL %d (%s)) (word 1518500249)" t blk;;

let sha1_neon_frame blk =
  String.concat " /\\ " (map (fun t ->
    Printf.sprintf "read (memory :> bytes32 (%s)) s = %s"
      (if t = 0 then "sp" else Printf.sprintf "word_add sp (word %d)" (4 * t))
      (sha1_neon_kw blk t)) (0--11));;

let sha1_neon_quads blk =
  String.concat " /\\ " (map (fun k ->
    Printf.sprintf "read Q%d s = sha1_quad (EL %d (%s)) (EL %d (%s)) (EL %d (%s)) (EL %d (%s))"
      k (4*k) blk (4*k+1) blk (4*k+2) blk (4*k+3) blk) (0--3));;

let sha1_neon_common ix =
  let h = "sha1_hash_blocks m hh (" ^ ix ^ ")" in
  "read R0 s = state /\\ read R2 s = word_add data (word (64 * n)) /\\ read LR s = osp /\\ " ^
  "read (memory :> bytes(data,64 * n)) s = D /\\ " ^
  sha1_nohw_words "state" h ^ " /\\ " ^ sha1_nohw_regs h;;

let sha1_neon_next ix =
  let blk = "(m:num->int32 list) (" ^ ix ^ ")" in
  Printf.sprintf
   "read SP s = sp /\\ read R1 s = word_add data (word (64 * ((%s) + 1))) /\\
    read R12 s = word_add sp (word 48) /\\ read R8 s = word (pc + 1284) /\\
    read Q14 s = word 120307984533734248163305686770175343001 /\\ read Q15 s = word 0 /\\
    read R9 s = %s /\\ %s /\\ %s"
   ix (sha1_neon_kw blk 0) (sha1_neon_quads blk) (sha1_neon_frame blk);;

let sha1_neon_hyps =
 "64 * n < 2 EXP 32 /\\ aligned 16 (word pc:int32) /\\
   aarch32_nowrap (word pc:int32) 0x13f4 /\\ aarch32_nowrap data (64 * n) /\\
   aarch32_nowrap state 20 /\\ aligned 4 state /\\
   aarch32_nowrap sp 64 /\\ aligned 16 sp /\\ aligned 4 osp /\\ aarch32_nowrap osp 40 /\\
   nonoverlapping (word pc,0x13f4) (state,20) /\\
   nonoverlapping (word pc,0x13f4) (sp,64) /\\
   nonoverlapping (sp,64) (state,20) /\\
   nonoverlapping (data,64 * n) (sp,64) /\\
   nonoverlapping (data,64 * n) (state,20) /\\
   sha1_armv4_input D n m";;

(* One block, from the loop's head at 0x56c to its branch at 0x120c: the
   state compresses block i, and unless it was the last, the next block is
   loaded; after the last, SP is restored. *)
let SHA1_NEON_BLOCK_GOAL = parse_term (Printf.sprintf
 "!pc sp state data n D m hh i osp.
   i < n /\\ %s
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\\
         read PC s = word (pc + 0x56c) /\\ %s /\\ %s)
    (\\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\\
         read PC s = word (pc + 0x120c) /\\
         (%s /\\ (if i + 1 = n then read SP s = osp else %s)) /\\
         (read ZF s <=> i + 1 = n))
    (MAYCHANGE [PC; SP; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(sp,64); memory :> bytes(state,20)] ,,
     MAYCHANGE [events])"
  sha1_neon_hyps (sha1_neon_common "i") (sha1_neon_next "i")
  (sha1_neon_common "i + 1") (sha1_neon_next "i + 1"));;

(* Names the block's words as the schedule's first and reads the round
   constants. *)
let SHA1_NEON_FIRST =
  map (fun t -> GSYM(CONV_RULE(RAND_CONV(DEPTH_CONV NUM_RED_CONV THENC REWRITE_CONV[]))
      (REWR_CONV sha1_msg_schedule (mk_comb(`sha1_msg_schedule w`,mk_small_numeral t)))))
    (0--15);;

let SHA1_NEON_BLOCK_SETUP_TAC =
  REWRITE_TAC[SOME_FLAGS; fst SHA1_ARMV4_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2 sha1_hash_blocks] THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q8:int128`,`read Q8`; `q9:int128`,`read Q9`; `q10:int128`,`read Q10`;
    `q11:int128`,`read Q11`; `q12:int128`,`read Q12`; `q13:int128`,`read Q13`] THEN
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `h = sha1_hash_blocks m hh i` THEN
  ABBREV_TAC `w = (m:num->int32 list) i` THEN
  RULE_ASSUM_TAC(fun th -> if free_in `w:int32 list` (concl th) &&
                              not (free_in `h:int32 list` (concl th))
                           then REWRITE_RULE SHA1_NEON_FIRST th else th) THEN
  MAP_EVERY (fun j -> MP_TAC(SPECL [`pc:num`;`s0:aarch32state`]
               (REWRITE_RULE[GSYM WORD_ADD] (SHA1_READ_RULE (1280+4*j))))) (0--3) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC;;

(* TEQ of the next block's address and the end. *)
let SHA1_NEON_XOR_LAST = prove
 (`!data i n. i < n /\ 64 * n < 2 EXP 32
     ==> (val (word_xor (word_add data (word (64 * (i + 1))))
                        (word_add data (word (64 * n))):int32) = 0 <=> i + 1 = n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES; WORD_ADD; WORD_ADD_ASSOC] THEN
  ASM_SIMP_TAC[REWRITE_RULE[WORD_ADD_ASSOC] SHA1_NOHW_LAST]);;

let SHA1_NEON_NEXT_PTR = prove
 (`!data k. word_add (word_add data (word (64 * k))) (word 64):int32 =
            word_add data (word (64 * (k + 1)))`,
  REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES; WORD_ADD; WORD_ADD_ASSOC]);;

let sha1_is_zf th = can (term_match [] `read ZF s <=> b`) (concl th);;

(* Block j's message as the doublewords VLD1 reads. *)
let SHA1_NEON_MESSAGE_TAC s j =
  MP_TAC(SPECL [s; `data:int32`; `n:num`; `D:num`; `m:num->int32 list`; j]
               SHA1_BLOCK_FROM_INPUT) THEN
  ASM_REWRITE_TAC[sha1_hw_message] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun k ->
    ASSUME_TAC(REWRITE_RULE[WORD_ADD_0]
      (CONV_RULE(DEPTH_CONV NUM_RED_CONV) (MP (SPEC (mk_small_numeral k) th)
         (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool`
            (mk_small_numeral k) `8`))))))) (0--7));;

(* After the last block, the routine reloads it, harmlessly. *)
let SHA1_NEON_LAST_TAC s =
  FIRST_X_ASSUM(MP_TAC o check sha1_is_zf) THEN
  REWRITE_TAC[ASSUME `i + 1 = n`] THEN DISCH_TAC THEN
  REWRITE_TAC[ASSUME `i + 1 = n`] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add data (word (64 * i)):int32) 64` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `64 * n` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SHA1_NEON_MESSAGE_TAC s `i:num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM SHA1_NEON_NEXT_PTR]) THEN
  ABBREV_TAC `blk0 = word_add data (word (64 * i)):int32` THEN
  FIRST_X_ASSUM(ASSUME_TAC o EQT_INTRO o check (fun th -> concl th = mk_comb(`read ZF`,s)));;

(* Otherwise it loads the next. *)
let SHA1_NEON_MORE_TAC s =
  FIRST_X_ASSUM(ASSUME_TAC o EQF_INTRO o REWRITE_RULE[ASSUME `~(i + 1 = n)`] o
                check sha1_is_zf) THEN
  REWRITE_TAC[ASSUME `~(i + 1 = n)`] THEN
  SUBGOAL_THEN `i + 1 < n` ASSUME_TAC THENL
   [MP_TAC(CONJ (ASSUME `i < n`) (ASSUME `~(i + 1 = n)`)) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add data (word (64 * (i + 1))):int32) 64` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `64 * n` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SHA1_NEON_MESSAGE_TAC s `i + 1` THEN
  ABBREV_TAC `blk1 = word_add data (word (64 * (i + 1))):int32`;;

(* The NEON routine's `ldrne r9, [sp]` is conditional, and an armv7 proof
   gives each conditional access a range: on the last block SP is already
   restored, and the skipped load records SP's new value with length zero.
   So the NEON theorems also bound their traces. sha1_safe_goal states
   sha1_trace_goal's claim and, given `bound` of the premise, that every
   load of the witness lies inside one of the regions rr and every store
   inside one of ww. *)
let sha1_safe_goal trace bound rr ww goal =
  let fs,body = strip_exists (sha1_trace_goal trace goal) in
  let claim = mk_imp(bound,list_mk_icomb "memaccess_inbounds" [trace;rr;ww]) in
  let xs = filter (fun v -> mem v (frees claim)) (fst(strip_forall goal)) in
  list_mk_exists(fs,mk_conj(body,list_mk_forall(xs,claim)));;

let sha1_neon_reads = `[sp:int32,64; state,20; data,64 * n; word (pc + 0x500):int32,16]`;;
let sha1_neon_writes = `[sp:int32,64; state:int32,20]`;;

(* The block's 808 instructions: 80 rounds, which schedule the next words
   as they go and load the next block in the last sixteen, then the
   feed-forward. Its accesses stay in the frame, the state, the message,
   and the four round constants. *)
let SHA1_NEON_BLOCK_TRACE,SHA1_NEON_BLOCK_SAFE =
  CONJ_PAIR(new_specification ["sha1_neon_block_events"] (prove
 (sha1_safe_goal
   `f (pc:num) (sp:int32) (state:int32) (data:int32) (n:num) (i:num) (osp:int32)
      :aarch32_uarch_event list`
   `i < n` sha1_neon_reads sha1_neon_writes SHA1_NEON_BLOCK_GOAL,
  CONCRETIZE_F_EVENTS_TAC
   `\(pc:num) (sp:int32) (state:int32) (data:int32) (n:num) (i:num) (osp:int32).
      if i + 1 = n then f_ev_last pc sp state data n i osp
      else f_ev_more pc sp state data n i osp :aarch32_uarch_event list` THEN
  REPEAT META_EXISTS_TAC THEN CONJ_TAC THENL
   [SHA1_NEON_BLOCK_SETUP_TAC THEN
    MAP_EVERY SHA1_NEON_STEP_TAC (1--673) THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      REWRITE_RULE[MP (SPECL [`data:int32`;`i:num`;`n:num`] SHA1_NEON_XOR_LAST)
                      (CONJ (ASSUME `i < n`) (ASSUME `64 * n < 2 EXP 32`))] o
      check sha1_is_zf) THEN
    ASM_CASES_TAC `i + 1 = n` THENL
     [SHA1_NEON_LAST_TAC `s673:aarch32state`; SHA1_NEON_MORE_TAC `s673:aarch32state`] THEN
    MAP_EVERY SHA1_NEON_STEP_TAC (674--808) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY(EXPAND_TAC "blk1" THEN REWRITE_TAC[SHA1_NEON_NEXT_PTR]) THEN
    TRY(EXPAND_TAC "blk0") THEN SHA1_TRACE_WITNESS_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN BETA_TAC THEN
    AARCH32_CONCRETE_MEMACCESS_TAC])));;

let SHA1_NEON_BLOCK = sha1_forget_trace SHA1_NEON_BLOCK_TRACE;;

(* From the loop's head, after the prologue, to its exit. *)
let SHA1_NEON_CORE_GOAL =
  let hn = "sha1_hash_blocks m " ^ sha1_init_list ^ " n" in
  parse_term (Printf.sprintf
 "!pc sp state data n D m h0 h1 h2 h3 h4 osp.
   0 < n /\\ %s
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\\
         read PC s = word (pc + 0x56c) /\\
         read R0 s = state /\\ read R2 s = word_add data (word (64 * n)) /\\
         read LR s = osp /\\ read (memory :> bytes(data,64 * n)) s = D /\\ %s /\\
         read R3 s = h0 /\\ read R4 s = h1 /\\ read R5 s = h2 /\\
         read R6 s = h3 /\\ read R7 s = h4 /\\ %s)
    (\\s. read PC s = word (pc + 0x1210) /\\ read SP s = osp /\\ %s)
    (MAYCHANGE [PC; SP; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(sp,64); memory :> bytes(state,20)] ,,
     MAYCHANGE [events])"
  sha1_neon_hyps (sha1_plain_words "state")
  (sha1_neon_next "0")
  (sha1_nohw_words "state" hn));;

let SHA1_NEON_INV =
  vsubst [parse_term ("(" ^ sha1_init_list ^ "):int32 list"),`hh:int32 list`]
   (parse_term (Printf.sprintf
     "\\i s. (%s /\\ (if i = n then read SP s = osp else %s)) /\\ (read ZF s <=> i = n)"
     (sha1_neon_common "i") (sha1_neon_next "i")));;

let sha1_neon_loop_events =
 `sha1_armv4_loop_events (pc + 0x56c) (pc + 0x120c) (pc + 0x1210)
    (\j. sha1_neon_block_events pc sp state data n j osp) n`;;

let SHA1_NEON_CORE_TRACE = prove
 (sha1_trace_goal (mk_comb(sha1_neon_loop_events,`n:num`)) SHA1_NEON_CORE_GOAL,
  REWRITE_TAC[SOME_FLAGS; fst SHA1_ARMV4_EXEC; GSYM CONJ_ASSOC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `n:num` `pc + 0x56c` `pc + 0x1210`
    (sha1_trace_inv SHA1_NEON_INV (mk_comb(sha1_neon_loop_events,`i:num`))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[MATCH_MP (ARITH_RULE `0 < n ==> (0 = n <=> F)`) (ASSUME `0 < n`)] THEN
    REWRITE_TAC[CONJUNCT1 sha1_hash_blocks; sha1_armv4_loop_events; APPEND] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[MATCH_MP LT_IMP_NE (ASSUME `i < n`)] THEN
  SHA1_BLOCK_THEN_BRANCH_TAC
   (SPECL [`pc:num`; `sp:int32`; `state:int32`; `data:int32`; `n:num`; `D:num`;
           `m:num->int32 list`; parse_term ("(" ^ sha1_init_list ^ "):int32 list");
           `i:num`; `osp:int32`;
           list_mk_icomb "APPEND" [mk_comb(sha1_neon_loop_events,`i:num`);
                                  `e:aarch32_uarch_event list`]] SHA1_NEON_BLOCK_TRACE));;

let SHA1_NEON_CORE = sha1_forget_trace SHA1_NEON_CORE_TRACE;;

(* A loop's branches access no memory, so its blocks' bounds bound it. *)
let SHA1_LOOP_EVENTS_SAFE = prove
 (`!head branch done_pc body n rr ww k.
     (!i. i < k ==> memaccess_inbounds (body i:aarch32_uarch_event list) rr ww)
     ==> memaccess_inbounds (sha1_armv4_loop_events head branch done_pc body n k) rr ww`,
  REPLICATE_TAC 7 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[sha1_armv4_loop_events; MEMACCESS_INBOUNDS_NIL] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[MEMACCESS_INBOUNDS_CONS] THEN
  REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THENL
   [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN ARITH_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let SHA1_NEON_CORE_SAFE = prove
 (list_mk_forall([`pc:num`; `sp:int32`; `state:int32`; `data:int32`; `n:num`; `osp:int32`],
    list_mk_icomb "memaccess_inbounds"
      [mk_comb(sha1_neon_loop_events,`n:num`); sha1_neon_reads; sha1_neon_writes]),
  REPEAT GEN_TAC THEN MATCH_MP_TAC SHA1_LOOP_EVENTS_SAFE THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SHA1_NEON_BLOCK_SAFE THEN ASM_REWRITE_TAC[]);;

(* BIC's rounding down to 16 subtracts the low four bits. *)
let SHA1_NEON_ALIGN_DOWN = prove
 (`!y:int32. word_and y (word 4294967280) = word_sub y (word_and y (word 15)) /\
             val(word_and y (word 15)) <= 15 /\
             aligned 16 (word_and y (word 4294967280))`,
  GEN_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(prove(`!a b y:int32. word_add a b = y ==> a = word_sub y b`,
                       REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
                       CONV_TAC WORD_RULE)) THEN
    MP_TAC(ISPECL [`word_and y (word 4294967280):int32`; `word_and y (word 15):int32`]
                  WORD_ADD_OR) THEN
    ANTS_TAC THENL [CONV_TAC WORD_BLAST; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC WORD_BLAST;
    MP_TAC(ISPECL [`y:int32`; `word 15:int32`] (CONJUNCT2 VAL_WORD_AND_LE)) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[aligned; DIMINDEX_32; DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(ISPECL [`word_and y (word 4294967280):int32`; `4`] VAL_WORD_AND_MASK_WORD) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[VAL_EQ_0] THEN CONV_TAC WORD_BLAST]);;

(* The frame's base, from the base of the 120 bytes below the stack pointer:
   up to 16 bytes above it, and aligned to 16. *)
let SHA1_NEON_FRAME_BASE = prove
 (`!sp:int32. ?d. word_and (word_add sp (word 16)) (word 4294967280) = word_add sp (word d) /\
                  d <= 16 /\ aligned 16 (word_add sp (word d))`,
  GEN_TAC THEN
  MP_TAC(SPEC `word_add sp (word 16):int32` SHA1_NEON_ALIGN_DOWN) THEN
  ABBREV_TAC `b = word_and (word_add sp (word 16)) (word 15):int32` THEN
  STRIP_TAC THEN EXISTS_TAC `16 - val(b:int32)` THEN
  SUBGOAL_THEN `word_add (sp:int32) (word (16 - val(b:int32))) =
                word_and (word_add sp (word 16)) (word 4294967280)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB; ARITH_RULE `x <= 15 ==> x <= 16`; WORD_VAL] THEN
    CONV_TAC WORD_RULE;
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* From the routine's entry to its return. The prologue pushes R4-R12 and
   LR into the 40 bytes below SP, puts the 64-byte frame below them at an
   address aligned to 16, which can leave up to 15 bytes between, and loads
   the first block; the epilogue restores SP and pops, the return address
   into PC. The proof names the 120 bytes below SP by their base. *)
let SHA1_BLOCK_DATA_ORDER_NEON_GOAL =
  let hn = "sha1_hash_blocks m " ^ sha1_init_list ^ " n" in
  parse_term (Printf.sprintf
 "!state data n D m h0 h1 h2 h3 h4 pc stackpointer returnaddress.
   0 < n /\\ 64 * n < 2 EXP 32 /\\ aligned 16 (word pc:int32) /\\
   aarch32_nowrap (word pc:int32) 0x13f4 /\\ aarch32_nowrap data (64 * n) /\\
   aarch32_nowrap state 20 /\\ aligned 4 state /\\
   nonoverlapping (word pc,0x13f4) (state,20) /\\
   nonoverlapping (data,64 * n) (state,20) /\\
   sha1_armv4_input D n m /\\
   aarch32_bx_target returnaddress /\\ aligned 4 stackpointer /\\
   aarch32_nowrap (word_sub stackpointer (word 120)) 120 /\\
   nonoverlapping (word_sub stackpointer (word 120),120) (word pc,0x13f4) /\\
   nonoverlapping (word_sub stackpointer (word 120),120) (state,20) /\\
   nonoverlapping (word_sub stackpointer (word 120),120) (data,64 * n)
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\\
         read PC s = word (pc + 0x510) /\\
         read SP s = stackpointer /\\ read LR s = returnaddress /\\
         C_ARGUMENTS [state; data; word n] s /\\
         read (memory :> bytes(data,64 * n)) s = D /\\ %s)
    (\\s. read PC s = returnaddress /\\ %s)
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(state,20);
                memory :> bytes(word_sub stackpointer (word 120),120)])"
  (sha1_plain_words "state") (sha1_nohw_words "state" hn));;

(* The routine's own accesses: the pushed registers, the state, the first
   block, the first round constant, and the frame. The loop's frame lies
   inside the 120 bytes below SP. *)
let SHA1_NEON_SUBROUTINE_SAFE_TAC =
  let reads = `[stk:int32,120; state,20; data,64 * n; word (pc + 0x500):int32,16]`
  and writes = `[stk:int32,120; state:int32,20]` in
  REPEAT GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
  SPEC_TAC(`word_sub stackpointer (word 120):int32`,`stk:int32`) THEN GEN_TAC THEN
  X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC (SPEC `stk:int32` SHA1_NEON_FRAME_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`pc:num`; `word_add stk (word d):int32`; `state:int32`; `data:int32`;
                `n:num`; `word_add stk (word 80):int32`] SHA1_NEON_CORE_SAFE) THEN
  DISCH_THEN(fun th ->
    let e = hd(snd(strip_comb(concl th))) in
    ASSUME_TAC th THEN
    AARCH32_MEMACCESS_WEAKEN_TAC (list_mk_icomb "memaccess_inbounds" [e;reads;writes])) THEN
  AARCH32_LOOP_MEMACCESS_TAC;;

(* The pop observes the saved registers, and its jump the return address. *)
let SHA1_BLOCK_DATA_ORDER_NEON_SUBROUTINE_TRACE,SHA1_BLOCK_DATA_ORDER_NEON_SUBROUTINE_SAFE =
  CONJ_PAIR(new_specification ["sha1_neon_events"] (prove
 (sha1_safe_goal
   `f (pc:num) (state:int32) (data:int32) (n:num) (word_sub stackpointer (word 120):int32)
      (returnaddress:int32):aarch32_uarch_event list`
   `0 < n`
   `[word_sub stackpointer (word 120):int32,120; state,20; data,64 * n;
     word (pc + 0x500):int32,16]`
   `[word_sub stackpointer (word 120):int32,120; state:int32,20]`
   SHA1_BLOCK_DATA_ORDER_NEON_GOAL,
  META_EXISTS_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                fst SHA1_ARMV4_EXEC] THEN
    REPEAT GEN_TAC THEN
    SPEC_TAC(`returnaddress:int32`,`returnaddress:int32`) THEN
    SPEC_TAC(`stackpointer:int32`,`stackpointer:int32`) THEN
    WORD_FORALL_OFFSET_TAC 120 THEN X_GEN_TAC `stk:int32` THEN
    X_GEN_TAC `returnaddress:int32` THEN STRIP_TAC THEN
    X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC (SPEC `stk:int32` SHA1_NEON_FRAME_BASE) THEN
    SUBGOAL_THEN `aarch32_nowrap (word_add stk (word d):int32) 64 /\
                  nonoverlapping (word pc,0x13f4) (word_add stk (word d):int32,64) /\
                  nonoverlapping (word_add stk (word d):int32,64) (state,20) /\
                  nonoverlapping (data,64 * n) (word_add stk (word d):int32,64) /\
                  nonoverlapping (word_add stk (word d):int32,64) (word_add stk (word 80),40) /\
                  aarch32_nowrap (word_add stk (word 80):int32) 40 /\
                  aligned 4 (word_add stk (word 80):int32)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`stk:int32`; `120`; `d:num`; `64`] AARCH32_NOWRAP_OFFSET) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
        NONOVERLAPPING_TAC; NONOVERLAPPING_TAC; NONOVERLAPPING_TAC; NONOVERLAPPING_TAC;
        MP_TAC(SPECL [`stk:int32`; `120`; `80`; `40`] AARCH32_NOWRAP_OFFSET) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
        ALIGNED_WORD_TAC];
      ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
      [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `R11`] THEN
    ENSURES_INIT_TAC "s0" THEN
    SHA1_NEON_MESSAGE_TAC `s0:aarch32state` `0` THEN
    MAP_EVERY (fun j -> MP_TAC(SPECL [`pc:num`;`s0:aarch32state`]
                 (REWRITE_RULE[GSYM WORD_ADD] (SHA1_READ_RULE (1280+4*j))))) (0--3) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY SHA1_NEON_STEP_TAC (1--8) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SHA1_NOHW_SHL6]) THEN
    ABBREV_TAC `sp = word_add stk (word d):int32` THEN
    MAP_EVERY SHA1_NEON_STEP_TAC (9--23) THEN
    MP_TAC(REWRITE_RULE[ARITH_RULE `64 * (0 + 1) = 64`]
            (SPECL [`pc:num`; `sp:int32`; `state:int32`; `data:int32`; `n:num`; `D:num`;
                    `m:num->int32 list`; `h0:int32`; `h1:int32`; `h2:int32`; `h3:int32`;
                    `h4:int32`; `word_add stk (word 80):int32`;
                    `read events (s23:aarch32state)`] SHA1_NEON_CORE_TRACE)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o REWRITE_RULE[SOME_FLAGS]) THEN
    AARCH32_BIGSTEP_TAC SHA1_ARMV4_EXEC "s24" THEN
    AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [25] THEN
    UNDISCH_THEN `word_add stk (word d):int32 = sp` (SUBST_ALL_TAC o SYM) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN `word_and (word_add stk (word 16)) (word 4294967280):int32 = word_add stk (word d)`
      (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add stk (word 120)) (word 120):int32 = stk`] THEN
    SHA1_TRACE_WITNESS_TAC;
    SHA1_NEON_SUBROUTINE_SAFE_TAC])));;

let SHA1_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT =
  sha1_forget_trace SHA1_BLOCK_DATA_ORDER_NEON_SUBROUTINE_TRACE;;

(* ------------------------------------------------------------------------- *)
(* The crypto extension routine's trace.                                     *)
(* ------------------------------------------------------------------------- *)

(* The vector registers' values never reach a branch or an address, so the
   trace proof drops their equations as it steps. *)
let sha1_is_q_fact th =
  match concl th with
  | Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const(n,_)),_)),_) ->
      String.length n > 1 && n.[0] = 'Q'
  | _ -> false;;

(* One block, from the loop's head at 0x1248 to its branch at 0x13e0. *)
let SHA1_HW_BLOCK_TRACE = new_specification ["sha1_hw_block_events"] (prove
 (sha1_trace_goal `f (pc:num) (data:int32) (i:num):aarch32_uarch_event list`
   `!pc data n i.
     i < n /\ 64 * n < 2 EXP 32 /\ aarch32_nowrap data (64 * n)
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\
            read PC s = word (pc + 0x1248) /\
            read R1 s = word_add data (word (64 * i)) /\ read R2 s = word (n - i))
       (\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\
            read PC s = word (pc + 0x13e0) /\
            (read R1 s = word_add data (word (64 * (i + 1))) /\
             read R2 s = word (n - (i + 1))) /\
            (read ZF s <=> i + 1 = n))
       (MAYCHANGE [PC; R1; R2] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q12; Q13; Q14] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS; fst SHA1_ARMV4_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add data (word (64 * i)):int32) 64` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `64 * n` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `n - i:num` SHA1_HW_COUNTER) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let a,b = CONJ_PAIR th in
    ASSUME_TAC a THEN ASSUME_TAC(REWRITE_RULE[a] b)) THEN
  ASM_SIMP_TAC[ARITH_RULE `i < n ==> (i + 1 = n <=> n - i = 1)`;
               ARITH_RULE `n - (i + 1) = n - i - 1`;
               WORD_RULE `word_add data (word (64 * (i + 1))):int32 =
                          word_add (word_add data (word (64 * i))) (word 64)`] THEN
  ABBREV_TAC `blk = word_add data (word (64 * i)):int32` THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun j -> AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [j] THEN
                      DISCARD_ASSUMPTIONS_TAC sha1_is_q_fact) (1--102) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "blk" THEN SHA1_TRACE_WITNESS_TAC));;

let sha1_hw_loop_events =
 `sha1_armv4_loop_events (pc + 0x1248) (pc + 0x13e0) (pc + 0x13e4)
    (sha1_hw_block_events pc data) n`;;

(* Every block of the loop. *)
let SHA1_HW_LOOP_TRACE = prove
 (sha1_trace_goal (mk_comb(sha1_hw_loop_events,`n:num`))
   `!pc data n.
     0 < n /\ 64 * n < 2 EXP 32 /\ aarch32_nowrap data (64 * n)
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\
            read PC s = word (pc + 0x1248) /\
            read R1 s = data /\ read R2 s = word n)
       (\s. read PC s = word (pc + 0x13e4))
       (MAYCHANGE [PC; R1; R2] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q12; Q13; Q14] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst SHA1_ARMV4_EXEC; GSYM CONJ_ASSOC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `n:num` `pc + 0x1248` `pc + 0x13e4`
    (sha1_trace_inv
      `\i s. (read R1 s = word_add data (word (64 * i)) /\ read R2 s = word (n - i)) /\
             (read ZF s <=> i = n)`
      (mk_comb(sha1_hw_loop_events,`i:num`))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; sha1_armv4_loop_events; APPEND];
    ALL_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SHA1_BLOCK_THEN_BRANCH_TAC
   (SPECL [`pc:num`; `data:int32`; `n:num`; `i:num`;
           list_mk_icomb "APPEND" [mk_comb(sha1_hw_loop_events,`i:num`);
                                  `e:aarch32_uarch_event list`]]
          SHA1_HW_BLOCK_TRACE));;

(* From the instruction after VPUSH through the state's store. *)
let SHA1_HW_CORE_TRACE = new_specification ["sha1_hw_core_events"] (prove
 (sha1_trace_goal `f (pc:num) (state:int32) (data:int32) (n:num):aarch32_uarch_event list`
   `!pc state data n.
     0 < n /\ 64 * n < 2 EXP 32 /\ aligned 4 (word pc:int32) /\
     aarch32_nowrap (word pc) 0x13f4 /\ aarch32_nowrap state 20 /\
     aarch32_nowrap data (64 * n) /\ nonoverlapping (word pc,0x13f4) (state,20)
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\
            read PC s = word (pc + 0x1224) /\ C_ARGUMENTS [state; data; word n] s)
       (\s. read PC s = word (pc + 0x13ec))
       (MAYCHANGE [PC; R0; R1; R2; R3] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(state,20)] ,,
        MAYCHANGE [events])`,
  META_EXISTS_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst SHA1_ARMV4_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun j -> AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [j] THEN
                      DISCARD_ASSUMPTIONS_TAC sha1_is_q_fact) (1--9) THEN
  MP_TAC(SPECL [`pc:num`; `data:int32`; `n:num`; `read events (s9:aarch32state)`]
               SHA1_HW_LOOP_TRACE) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN
  AARCH32_BIGSTEP_TAC SHA1_ARMV4_EXEC "s10" THEN
  AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [11; 12] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SHA1_TRACE_WITNESS_TAC));;

(* VPUSH and VPOP observe the 64 bytes below SP, and BX LR, the routine's
   last event, the caller's return address. *)
let SHA1_BLOCK_DATA_ORDER_HW_SUBROUTINE_TRACE = new_specification ["sha1_hw_events"] (prove
 (sha1_trace_goal
   `f (pc:num) (state:int32) (data:int32) (n:num) (word_sub stackpointer (word 64):int32)
      (returnaddress:int32):aarch32_uarch_event list`
   `!pc state data n stackpointer returnaddress.
     0 < n /\ 64 * n < 2 EXP 32 /\ aligned 4 (word pc:int32) /\
     aarch32_nowrap (word pc) 0x13f4 /\ aarch32_nowrap state 20 /\
     aarch32_nowrap data (64 * n) /\ nonoverlapping (word pc,0x13f4) (state,20) /\
     aarch32_bx_target returnaddress /\
     aligned 4 stackpointer /\ aarch32_nowrap (word_sub stackpointer (word 64)) 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,0x13f4; state,20; data,64 * n]
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) sha1_armv4_mc /\
            read PC s = word (pc + 0x1220) /\ read SP s = stackpointer /\
            read LR s = returnaddress /\ C_ARGUMENTS [state; data; word n] s)
       (\s. read PC s = returnaddress)
       (MAYCHANGE [PC; SP; R0; R1; R2; R3] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
        MAYCHANGE SOME_FLAGS ,,
        MAYCHANGE [memory :> bytes(state,20);
                   memory :> bytes(word_sub stackpointer (word 64),64)] ,,
        MAYCHANGE [events])`,
  META_EXISTS_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst SHA1_ARMV4_EXEC; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN
  SPEC_TAC(`returnaddress:int32`,`returnaddress:int32`) THEN
  SPEC_TAC(`stackpointer:int32`,`stackpointer:int32`) THEN
  WORD_FORALL_OFFSET_TAC 64 THEN X_GEN_TAC `sp:int32` THEN
  X_GEN_TAC `returnaddress:int32` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [1] THEN
  MP_TAC(SPECL [`pc:num`; `state:int32`; `data:int32`; `n:num`;
                `read events (s1:aarch32state)`] SHA1_HW_CORE_TRACE) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  AARCH32_BIGSTEP_TAC SHA1_ARMV4_EXEC "s2" THEN
  AARCH32_STEPS_TAC SHA1_ARMV4_EXEC [3; 4] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add sp (word 64)) (word 64):int32 = sp`] THEN
  SHA1_TRACE_WITNESS_TAC));;
