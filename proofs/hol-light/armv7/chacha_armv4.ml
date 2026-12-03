(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* aws-lc's chacha-armv4, as rind's build emits it.                          *)
(* ========================================================================= *)

(* The A32 code rind's low::arm::chacha_armv4 assembles from aws-lc's
   chacha-armv4: the constants .Lchacha_sigma and .Lchacha_one, which only
   assembler-local labels name, and the routines ChaCha20_ctr32_nohw and
   ChaCha20_ctr32_neon, which reach the constants through an ADR. The NEON
   routine hands a remainder of 128 bytes or fewer to the integer routine's
   loop. So the code these theorems are about is the whole of it, from the
   constants at pc. Each theorem holds for a caller in A32 or T32, so it
   covers every armv7 target.

   CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT: the integer routine, called in
   place on a nonempty buffer, as rind's chacha20_ctr32 calls it, leaves
   the buffer s2n-bignum's RFC 8439 spec, chacha20_encrypt, under the key,
   the 32-bit block counter, which wraps, and the nonce. *)

needs "aarch32/proofs/base.ml";;
needs "common/chacha20poly1305.ml";;

(* admin/prove writes the code's bytes, from the 32 bytes of constants
   before ChaCha20_ctr32_nohw through the end of ChaCha20_ctr32_neon, as
   rind's release build for armv7-unknown-linux-gnueabihf emits them, to
   armv7/chacha_armv4.bin, and the definition fails unless they are these:
   the constants at 0, ChaCha20_ctr32_nohw at 0x20, and
   ChaCha20_ctr32_neon at 0x400. *)
let chacha_armv4_mc = define_assert_word_list "chacha_armv4_mc"
  (term_of_bytes (load_file "armv7/chacha_armv4.bin"))
[
  0x61707865; (* data *)
  0x3320646e; (* data *)
  0x79622d32; (* data *)
  0x6b206574; (* data *)
  0x00000001; (* data *)
  0x00000000; (* data *)
  0x00000000; (* data *)
  0x00000000; (* data *)
  0xe59dc000; (* ldr r12, [sp] *)
  0xe92d4ff7; (* push {r0, r1, r2, r4, r5, r6, r7, r8, r9, r10, r11, lr} *)
  0xe24fe030; (* sub lr, pc, #48 *)
  0xe89c00f0; (* ldm r12, {r4, r5, r6, r7} *)
  0xe24dd040; (* sub sp, sp, #64 *)
  0xe92d00f0; (* push {r4, r5, r6, r7} *)
  0xe8930ff0; (* ldm r3, {r4, r5, r6, r7, r8, r9, r10, r11} *)
  0xe89e000f; (* ldm lr, {r0, r1, r2, r3} *)
  0xe92d0ff0; (* push {r4, r5, r6, r7, r8, r9, r10, r11} *)
  0xe92d000f; (* push {r0, r1, r2, r3} *)
  0xe58da068; (* str r10, [sp, #0x68] *)
  0xe58db06c; (* str r11, [sp, #0x6c] *)
  0xea000006; (* b 0x70 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe89d03ff; (* ldm sp, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe58db088; (* str r11, [sp, #0x88] *)
  0xe58dc084; (* str r12, [sp, #0x84] *)
  0xe58de080; (* str lr, [sp, #0x80] *)
  0xe59db03c; (* ldr r11, [sp, #0x3c] *)
  0xe59dc030; (* ldr r12, [sp, #0x30] *)
  0xe59da034; (* ldr r10, [sp, #0x34] *)
  0xe59de038; (* ldr lr, [sp, #0x38] *)
  0xe58db07c; (* str r11, [sp, #0x7c] *)
  0xe3a0b00a; (* mov r11, #10 *)
  0xea000000; (* b 0x90 *)
  0xe320f000; (* nop *)
  0xe25bb001; (* subs r11, r11, #1 *)
  0xe0800004; (* add r0, r0, r4 *)
  0xe1a0c86c; (* ror r12, r12, #16 *)
  0xe0811005; (* add r1, r1, r5 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xe02cc860; (* eor r12, r12, r0, ror #16 *)
  0xe02aa861; (* eor r10, r10, r1, ror #16 *)
  0xe088800c; (* add r8, r8, r12 *)
  0xe1a04a64; (* ror r4, r4, #20 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xe1a05a65; (* ror r5, r5, #20 *)
  0xe0244a68; (* eor r4, r4, r8, ror #20 *)
  0xe0255a69; (* eor r5, r5, r9, ror #20 *)
  0xe0800004; (* add r0, r0, r4 *)
  0xe1a0cc6c; (* ror r12, r12, #24 *)
  0xe0811005; (* add r1, r1, r5 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xe02ccc60; (* eor r12, r12, r0, ror #24 *)
  0xe02aac61; (* eor r10, r10, r1, ror #24 *)
  0xe088800c; (* add r8, r8, r12 *)
  0xe1a04ce4; (* ror r4, r4, #25 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xe1a05ce5; (* ror r5, r5, #25 *)
  0xe58da074; (* str r10, [sp, #0x74] *)
  0xe59da07c; (* ldr r10, [sp, #0x7c] *)
  0xe0244ce8; (* eor r4, r4, r8, ror #25 *)
  0xe0255ce9; (* eor r5, r5, r9, ror #25 *)
  0xe58d8060; (* str r8, [sp, #0x60] *)
  0xe59d8068; (* ldr r8, [sp, #0x68] *)
  0xe0822006; (* add r2, r2, r6 *)
  0xe1a0e86e; (* ror lr, lr, #16 *)
  0xe58d9064; (* str r9, [sp, #0x64] *)
  0xe59d906c; (* ldr r9, [sp, #0x6c] *)
  0xe0833007; (* add r3, r3, r7 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xe02ee862; (* eor lr, lr, r2, ror #16 *)
  0xe02aa863; (* eor r10, r10, r3, ror #16 *)
  0xe088800e; (* add r8, r8, lr *)
  0xe1a06a66; (* ror r6, r6, #20 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xe1a07a67; (* ror r7, r7, #20 *)
  0xe0266a68; (* eor r6, r6, r8, ror #20 *)
  0xe0277a69; (* eor r7, r7, r9, ror #20 *)
  0xe0822006; (* add r2, r2, r6 *)
  0xe1a0ec6e; (* ror lr, lr, #24 *)
  0xe0833007; (* add r3, r3, r7 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xe02eec62; (* eor lr, lr, r2, ror #24 *)
  0xe02aac63; (* eor r10, r10, r3, ror #24 *)
  0xe088800e; (* add r8, r8, lr *)
  0xe1a06ce6; (* ror r6, r6, #25 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xe1a07ce7; (* ror r7, r7, #25 *)
  0xe0266ce8; (* eor r6, r6, r8, ror #25 *)
  0xe0277ce9; (* eor r7, r7, r9, ror #25 *)
  0xe0800005; (* add r0, r0, r5 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xe0811006; (* add r1, r1, r6 *)
  0xe1a0c86c; (* ror r12, r12, #16 *)
  0xe02aa860; (* eor r10, r10, r0, ror #16 *)
  0xe02cc861; (* eor r12, r12, r1, ror #16 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xe1a05a65; (* ror r5, r5, #20 *)
  0xe089900c; (* add r9, r9, r12 *)
  0xe1a06a66; (* ror r6, r6, #20 *)
  0xe0255a68; (* eor r5, r5, r8, ror #20 *)
  0xe0266a69; (* eor r6, r6, r9, ror #20 *)
  0xe0800005; (* add r0, r0, r5 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xe0811006; (* add r1, r1, r6 *)
  0xe1a0cc6c; (* ror r12, r12, #24 *)
  0xe02aac60; (* eor r10, r10, r0, ror #24 *)
  0xe02ccc61; (* eor r12, r12, r1, ror #24 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xe1a05ce5; (* ror r5, r5, #25 *)
  0xe58da07c; (* str r10, [sp, #0x7c] *)
  0xe59da074; (* ldr r10, [sp, #0x74] *)
  0xe089900c; (* add r9, r9, r12 *)
  0xe1a06ce6; (* ror r6, r6, #25 *)
  0xe0255ce8; (* eor r5, r5, r8, ror #25 *)
  0xe0266ce9; (* eor r6, r6, r9, ror #25 *)
  0xe58d8068; (* str r8, [sp, #0x68] *)
  0xe59d8060; (* ldr r8, [sp, #0x60] *)
  0xe0822007; (* add r2, r2, r7 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xe58d906c; (* str r9, [sp, #0x6c] *)
  0xe59d9064; (* ldr r9, [sp, #0x64] *)
  0xe0833004; (* add r3, r3, r4 *)
  0xe1a0e86e; (* ror lr, lr, #16 *)
  0xe02aa862; (* eor r10, r10, r2, ror #16 *)
  0xe02ee863; (* eor lr, lr, r3, ror #16 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xe1a07a67; (* ror r7, r7, #20 *)
  0xe089900e; (* add r9, r9, lr *)
  0xe1a04a64; (* ror r4, r4, #20 *)
  0xe0277a68; (* eor r7, r7, r8, ror #20 *)
  0xe0244a69; (* eor r4, r4, r9, ror #20 *)
  0xe0822007; (* add r2, r2, r7 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xe0833004; (* add r3, r3, r4 *)
  0xe1a0ec6e; (* ror lr, lr, #24 *)
  0xe02aac62; (* eor r10, r10, r2, ror #24 *)
  0xe02eec63; (* eor lr, lr, r3, ror #24 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xe1a07ce7; (* ror r7, r7, #25 *)
  0xe089900e; (* add r9, r9, lr *)
  0xe1a04ce4; (* ror r4, r4, #25 *)
  0xe0277ce8; (* eor r7, r7, r8, ror #25 *)
  0xe0244ce9; (* eor r4, r4, r9, ror #25 *)
  0x1affff91; (* bne 0x90 *)
  0xe59db088; (* ldr r11, [sp, #0x88] *)
  0xe58d8060; (* str r8, [sp, #0x60] *)
  0xe58d9064; (* str r9, [sp, #0x64] *)
  0xe58dc070; (* str r12, [sp, #0x70] *)
  0xe58da074; (* str r10, [sp, #0x74] *)
  0xe58de078; (* str lr, [sp, #0x78] *)
  0xe35b0040; (* cmp r11, #64 *)
  0x328dc000; (* addlo r12, sp, #0 *)
  0x259dc084; (* ldrhs r12, [sp, #0x84] *)
  0x328de000; (* addlo lr, sp, #0 *)
  0x259de080; (* ldrhs lr, [sp, #0x80] *)
  0xe59d8000; (* ldr r8, [sp] *)
  0xe59d9004; (* ldr r9, [sp, #0x4] *)
  0xe59da008; (* ldr r10, [sp, #0x8] *)
  0xe59db00c; (* ldr r11, [sp, #0xc] *)
  0xe0800008; (* add r0, r0, r8 *)
  0xe0811009; (* add r1, r1, r9 *)
  0x249c8010; (* ldrhs r8, [r12], #16 *)
  0x251c900c; (* ldrhs r9, [r12, #-0xc] *)
  0xe082200a; (* add r2, r2, r10 *)
  0xe083300b; (* add r3, r3, r11 *)
  0x251ca008; (* ldrhs r10, [r12, #-0x8] *)
  0x251cb004; (* ldrhs r11, [r12, #-0x4] *)
  0x20200008; (* eorhs r0, r0, r8 *)
  0x20211009; (* eorhs r1, r1, r9 *)
  0xe28d8010; (* add r8, sp, #16 *)
  0xe48e0010; (* str r0, [lr], #16 *)
  0x2022200a; (* eorhs r2, r2, r10 *)
  0x2023300b; (* eorhs r3, r3, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe50e100c; (* str r1, [lr, #-0xc] *)
  0xe50e2008; (* str r2, [lr, #-0x8] *)
  0xe50e3004; (* str r3, [lr, #-0x4] *)
  0xe0844008; (* add r4, r4, r8 *)
  0xe0855009; (* add r5, r5, r9 *)
  0x249c8010; (* ldrhs r8, [r12], #16 *)
  0x251c900c; (* ldrhs r9, [r12, #-0xc] *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe087700b; (* add r7, r7, r11 *)
  0x251ca008; (* ldrhs r10, [r12, #-0x8] *)
  0x251cb004; (* ldrhs r11, [r12, #-0x4] *)
  0x20244008; (* eorhs r4, r4, r8 *)
  0x20255009; (* eorhs r5, r5, r9 *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xe48e4010; (* str r4, [lr], #16 *)
  0x2026600a; (* eorhs r6, r6, r10 *)
  0x2027700b; (* eorhs r7, r7, r11 *)
  0xe50e500c; (* str r5, [lr, #-0xc] *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe50e6008; (* str r6, [lr, #-0x8] *)
  0xe28d0060; (* add r0, sp, #96 *)
  0xe50e7004; (* str r7, [lr, #-0x4] *)
  0xe89000ff; (* ldm r0, {r0, r1, r2, r3, r4, r5, r6, r7} *)
  0xe0800008; (* add r0, r0, r8 *)
  0xe0811009; (* add r1, r1, r9 *)
  0x249c8010; (* ldrhs r8, [r12], #16 *)
  0x251c900c; (* ldrhs r9, [r12, #-0xc] *)
  0x858da068; (* strhi r10, [sp, #0x68] *)
  0x858db06c; (* strhi r11, [sp, #0x6c] *)
  0xe082200a; (* add r2, r2, r10 *)
  0xe083300b; (* add r3, r3, r11 *)
  0x251ca008; (* ldrhs r10, [r12, #-0x8] *)
  0x251cb004; (* ldrhs r11, [r12, #-0x4] *)
  0x20200008; (* eorhs r0, r0, r8 *)
  0x20211009; (* eorhs r1, r1, r9 *)
  0xe28d8030; (* add r8, sp, #48 *)
  0xe48e0010; (* str r0, [lr], #16 *)
  0x2022200a; (* eorhs r2, r2, r10 *)
  0x2023300b; (* eorhs r3, r3, r11 *)
  0xe50e100c; (* str r1, [lr, #-0xc] *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe50e2008; (* str r2, [lr, #-0x8] *)
  0xe50e3004; (* str r3, [lr, #-0x4] *)
  0xe0844008; (* add r4, r4, r8 *)
  0xe0855009; (* add r5, r5, r9 *)
  0x82888001; (* addhi r8, r8, #1 *)
  0x858d8030; (* strhi r8, [sp, #0x30] *)
  0x249c8010; (* ldrhs r8, [r12], #16 *)
  0x251c900c; (* ldrhs r9, [r12, #-0xc] *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe087700b; (* add r7, r7, r11 *)
  0x251ca008; (* ldrhs r10, [r12, #-0x8] *)
  0x251cb004; (* ldrhs r11, [r12, #-0x4] *)
  0x20244008; (* eorhs r4, r4, r8 *)
  0x20255009; (* eorhs r5, r5, r9 *)
  0x159d8088; (* ldrne r8, [sp, #0x88] *)
  0x2026600a; (* eorhs r6, r6, r10 *)
  0x2027700b; (* eorhs r7, r7, r11 *)
  0xe48e4010; (* str r4, [lr], #16 *)
  0xe50e500c; (* str r5, [lr, #-0xc] *)
  0x2248b040; (* subhs r11, r8, #64 *)
  0xe50e6008; (* str r6, [lr, #-0x8] *)
  0xe50e7004; (* str r7, [lr, #-0x4] *)
  0x8affff27; (* bhi 0x60 *)
  0x0a000008; (* beq 0x3e8 *)
  0xe59dc084; (* ldr r12, [sp, #0x84] *)
  0xe28d9000; (* add r9, sp, #0 *)
  0xe59de080; (* ldr lr, [sp, #0x80] *)
  0xe4d9a001; (* ldrb r10, [r9], #1 *)
  0xe4dcb001; (* ldrb r11, [r12], #1 *)
  0xe2588001; (* subs r8, r8, #1 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe4ceb001; (* strb r11, [lr], #1 *)
  0x1afffff9; (* bne 0x3d0 *)
  0xe28dd08c; (* add sp, sp, #140 *)
  0xe8bd8ff0; (* pop {r4, r5, r6, r7, r8, r9, r10, r11, pc} *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe59dc000; (* ldr r12, [sp] *)
  0xe92d4ff7; (* push {r0, r1, r2, r4, r5, r6, r7, r8, r9, r10, r11, lr} *)
  0xe24fee41; (* sub lr, pc, #1040 *)
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe92d000f; (* push {r0, r1, r2, r3} *)
  0xf423228f; (* vld1.32 {d2, d3, d4, d5}, [r3] *)
  0xe8930ff0; (* ldm r3, {r4, r5, r6, r7, r8, r9, r10, r11} *)
  0xe24dd080; (* sub sp, sp, #128 *)
  0xf42c6a8f; (* vld1.32 {d6, d7}, [r12] *)
  0xe28dc020; (* add r12, sp, #32 *)
  0xe89e000f; (* ldm lr, {r0, r1, r2, r3} *)
  0xf42e0a8d; (* vld1.32 {d0, d1}, [lr]! *)
  0xf46e8a8f; (* vld1.32 {d24, d25}, [lr] *)
  0xf40c428f; (* vst1.32 {d4, d5, d6, d7}, [r12] *)
  0xf40d028f; (* vst1.32 {d0, d1, d2, d3}, [sp] *)
  0xe58da068; (* str r10, [sp, #0x68] *)
  0xe58db06c; (* str r11, [sp, #0x6c] *)
  0xf2e1a538; (* vshl.i32 d26, d24, #0x1 *)
  0xedcd8b10; (* vstr d24, [sp, #64] *)
  0xf2e2c538; (* vshl.i32 d28, d24, #0x2 *)
  0xedcdab12; (* vstr d26, [sp, #72] *)
  0xf2208150; (* vorr q4, q0, q0 *)
  0xedcdcb14; (* vstr d28, [sp, #80] *)
  0xf2600150; (* vorr q8, q0, q0 *)
  0xf222a152; (* vorr q5, q1, q1 *)
  0xf2622152; (* vorr q9, q1, q1 *)
  0xea00000a; (* b 0x498 *)
  0xe320f000; (* nop *)
  0xe89d03ff; (* ldm sp, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe35b0080; (* cmp r11, #128 *)
  0x9a00017c; (* bls 0xa70 *)
  0xf2208150; (* vorr q4, q0, q0 *)
  0xe58db088; (* str r11, [sp, #0x88] *)
  0xf2600150; (* vorr q8, q0, q0 *)
  0xe58dc084; (* str r12, [sp, #0x84] *)
  0xf222a152; (* vorr q5, q1, q1 *)
  0xe58de080; (* str lr, [sp, #0x80] *)
  0xf2622152; (* vorr q9, q1, q1 *)
  0xe59db03c; (* ldr r11, [sp, #0x3c] *)
  0xf226e868; (* vadd.i32 q7, q3, q12 *)
  0xe59dc030; (* ldr r12, [sp, #0x30] *)
  0xf224c154; (* vorr q6, q2, q2 *)
  0xe59da034; (* ldr r10, [sp, #0x34] *)
  0xf2644154; (* vorr q10, q2, q2 *)
  0xe59de038; (* ldr lr, [sp, #0x38] *)
  0xf26e6868; (* vadd.i32 q11, q7, q12 *)
  0xe58db07c; (* str r11, [sp, #0x7c] *)
  0xe3a0b00a; (* mov r11, #10 *)
  0xe28cc003; (* add r12, r12, #3 *)
  0xea000001; (* b 0x4d0 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe25bb001; (* subs r11, r11, #1 *)
  0xf2200842; (* vadd.i32 q0, q0, q1 *)
  0xe0800004; (* add r0, r0, r4 *)
  0xf228884a; (* vadd.i32 q4, q4, q5 *)
  0xe1a0c86c; (* ror r12, r12, #16 *)
  0xf26008e2; (* vadd.i32 q8, q8, q9 *)
  0xe0811005; (* add r1, r1, r5 *)
  0xf3066150; (* veor q3, q3, q0 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xf30ee158; (* veor q7, q7, q4 *)
  0xe02cc860; (* eor r12, r12, r0, ror #16 *)
  0xf34661f0; (* veor q11, q11, q8 *)
  0xe02aa861; (* eor r10, r10, r1, ror #16 *)
  0xf3b460c6; (* vrev32.16 q3, q3 *)
  0xe088800c; (* add r8, r8, r12 *)
  0xf3b4e0ce; (* vrev32.16 q7, q7 *)
  0xe1a04a64; (* ror r4, r4, #20 *)
  0xf3f460e6; (* vrev32.16 q11, q11 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xf2244846; (* vadd.i32 q2, q2, q3 *)
  0xe1a05a65; (* ror r5, r5, #20 *)
  0xf22cc84e; (* vadd.i32 q6, q6, q7 *)
  0xe0244a68; (* eor r4, r4, r8, ror #20 *)
  0xf26448e6; (* vadd.i32 q10, q10, q11 *)
  0xe0255a69; (* eor r5, r5, r9, ror #20 *)
  0xf3428154; (* veor q12, q1, q2 *)
  0xe0800004; (* add r0, r0, r4 *)
  0xf34aa15c; (* veor q13, q5, q6 *)
  0xe1a0cc6c; (* ror r12, r12, #24 *)
  0xf342c1f4; (* veor q14, q9, q10 *)
  0xe0811005; (* add r1, r1, r5 *)
  0xf3ac2078; (* vshr.u32 q1, q12, #0x14 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xf3aca07a; (* vshr.u32 q5, q13, #0x14 *)
  0xe02ccc60; (* eor r12, r12, r0, ror #24 *)
  0xf3ec207c; (* vshr.u32 q9, q14, #0x14 *)
  0xe02aac61; (* eor r10, r10, r1, ror #24 *)
  0xf3ac2578; (* vsli.32 q1, q12, #0xc *)
  0xe088800c; (* add r8, r8, r12 *)
  0xf3aca57a; (* vsli.32 q5, q13, #0xc *)
  0xe1a04ce4; (* ror r4, r4, #25 *)
  0xf3ec257c; (* vsli.32 q9, q14, #0xc *)
  0xe089900a; (* add r9, r9, r10 *)
  0xf2200842; (* vadd.i32 q0, q0, q1 *)
  0xe1a05ce5; (* ror r5, r5, #25 *)
  0xf228884a; (* vadd.i32 q4, q4, q5 *)
  0xe58da074; (* str r10, [sp, #0x74] *)
  0xf26008e2; (* vadd.i32 q8, q8, q9 *)
  0xe59da07c; (* ldr r10, [sp, #0x7c] *)
  0xf3468150; (* veor q12, q3, q0 *)
  0xe0244ce8; (* eor r4, r4, r8, ror #25 *)
  0xf34ea158; (* veor q13, q7, q4 *)
  0xe0255ce9; (* eor r5, r5, r9, ror #25 *)
  0xf346c1f0; (* veor q14, q11, q8 *)
  0xe58d8060; (* str r8, [sp, #0x60] *)
  0xf3a86078; (* vshr.u32 q3, q12, #0x18 *)
  0xe59d8068; (* ldr r8, [sp, #0x68] *)
  0xf3a8e07a; (* vshr.u32 q7, q13, #0x18 *)
  0xe0822006; (* add r2, r2, r6 *)
  0xf3e8607c; (* vshr.u32 q11, q14, #0x18 *)
  0xe1a0e86e; (* ror lr, lr, #16 *)
  0xf3a86578; (* vsli.32 q3, q12, #0x8 *)
  0xe58d9064; (* str r9, [sp, #0x64] *)
  0xf3a8e57a; (* vsli.32 q7, q13, #0x8 *)
  0xe59d906c; (* ldr r9, [sp, #0x6c] *)
  0xf3e8657c; (* vsli.32 q11, q14, #0x8 *)
  0xe0833007; (* add r3, r3, r7 *)
  0xf2244846; (* vadd.i32 q2, q2, q3 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xf22cc84e; (* vadd.i32 q6, q6, q7 *)
  0xe02ee862; (* eor lr, lr, r2, ror #16 *)
  0xf26448e6; (* vadd.i32 q10, q10, q11 *)
  0xe02aa863; (* eor r10, r10, r3, ror #16 *)
  0xf3428154; (* veor q12, q1, q2 *)
  0xe088800e; (* add r8, r8, lr *)
  0xf34aa15c; (* veor q13, q5, q6 *)
  0xe1a06a66; (* ror r6, r6, #20 *)
  0xf342c1f4; (* veor q14, q9, q10 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xf3a72078; (* vshr.u32 q1, q12, #0x19 *)
  0xe1a07a67; (* ror r7, r7, #20 *)
  0xf3a7a07a; (* vshr.u32 q5, q13, #0x19 *)
  0xe0266a68; (* eor r6, r6, r8, ror #20 *)
  0xf3e7207c; (* vshr.u32 q9, q14, #0x19 *)
  0xe0277a69; (* eor r7, r7, r9, ror #20 *)
  0xf3a72578; (* vsli.32 q1, q12, #0x7 *)
  0xe0822006; (* add r2, r2, r6 *)
  0xf3a7a57a; (* vsli.32 q5, q13, #0x7 *)
  0xe1a0ec6e; (* ror lr, lr, #24 *)
  0xf3e7257c; (* vsli.32 q9, q14, #0x7 *)
  0xe0833007; (* add r3, r3, r7 *)
  0xf2b44844; (* vext.64 q2, q2, q2, #0x1 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xf2bcc84c; (* vext.64 q6, q6, q6, #0x1 *)
  0xe02eec62; (* eor lr, lr, r2, ror #24 *)
  0xf2f448e4; (* vext.64 q10, q10, q10, #0x1 *)
  0xe02aac63; (* eor r10, r10, r3, ror #24 *)
  0xf2b22442; (* vext.32 q1, q1, q1, #0x1 *)
  0xe088800e; (* add r8, r8, lr *)
  0xf2baa44a; (* vext.32 q5, q5, q5, #0x1 *)
  0xe1a06ce6; (* ror r6, r6, #25 *)
  0xf2f224e2; (* vext.32 q9, q9, q9, #0x1 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xf2b66c46; (* vext.32 q3, q3, q3, #0x3 *)
  0xe1a07ce7; (* ror r7, r7, #25 *)
  0xf2beec4e; (* vext.32 q7, q7, q7, #0x3 *)
  0xe0266ce8; (* eor r6, r6, r8, ror #25 *)
  0xf2f66ce6; (* vext.32 q11, q11, q11, #0x3 *)
  0xe0277ce9; (* eor r7, r7, r9, ror #25 *)
  0xf2200842; (* vadd.i32 q0, q0, q1 *)
  0xe0800005; (* add r0, r0, r5 *)
  0xf228884a; (* vadd.i32 q4, q4, q5 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xf26008e2; (* vadd.i32 q8, q8, q9 *)
  0xe0811006; (* add r1, r1, r6 *)
  0xf3066150; (* veor q3, q3, q0 *)
  0xe1a0c86c; (* ror r12, r12, #16 *)
  0xf30ee158; (* veor q7, q7, q4 *)
  0xe02aa860; (* eor r10, r10, r0, ror #16 *)
  0xf34661f0; (* veor q11, q11, q8 *)
  0xe02cc861; (* eor r12, r12, r1, ror #16 *)
  0xf3b460c6; (* vrev32.16 q3, q3 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xf3b4e0ce; (* vrev32.16 q7, q7 *)
  0xe1a05a65; (* ror r5, r5, #20 *)
  0xf3f460e6; (* vrev32.16 q11, q11 *)
  0xe089900c; (* add r9, r9, r12 *)
  0xf2244846; (* vadd.i32 q2, q2, q3 *)
  0xe1a06a66; (* ror r6, r6, #20 *)
  0xf22cc84e; (* vadd.i32 q6, q6, q7 *)
  0xe0255a68; (* eor r5, r5, r8, ror #20 *)
  0xf26448e6; (* vadd.i32 q10, q10, q11 *)
  0xe0266a69; (* eor r6, r6, r9, ror #20 *)
  0xf3428154; (* veor q12, q1, q2 *)
  0xe0800005; (* add r0, r0, r5 *)
  0xf34aa15c; (* veor q13, q5, q6 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xf342c1f4; (* veor q14, q9, q10 *)
  0xe0811006; (* add r1, r1, r6 *)
  0xf3ac2078; (* vshr.u32 q1, q12, #0x14 *)
  0xe1a0cc6c; (* ror r12, r12, #24 *)
  0xf3aca07a; (* vshr.u32 q5, q13, #0x14 *)
  0xe02aac60; (* eor r10, r10, r0, ror #24 *)
  0xf3ec207c; (* vshr.u32 q9, q14, #0x14 *)
  0xe02ccc61; (* eor r12, r12, r1, ror #24 *)
  0xf3ac2578; (* vsli.32 q1, q12, #0xc *)
  0xe088800a; (* add r8, r8, r10 *)
  0xf3aca57a; (* vsli.32 q5, q13, #0xc *)
  0xe1a05ce5; (* ror r5, r5, #25 *)
  0xf3ec257c; (* vsli.32 q9, q14, #0xc *)
  0xe58da07c; (* str r10, [sp, #0x7c] *)
  0xf2200842; (* vadd.i32 q0, q0, q1 *)
  0xe59da074; (* ldr r10, [sp, #0x74] *)
  0xf228884a; (* vadd.i32 q4, q4, q5 *)
  0xe089900c; (* add r9, r9, r12 *)
  0xf26008e2; (* vadd.i32 q8, q8, q9 *)
  0xe1a06ce6; (* ror r6, r6, #25 *)
  0xf3468150; (* veor q12, q3, q0 *)
  0xe0255ce8; (* eor r5, r5, r8, ror #25 *)
  0xf34ea158; (* veor q13, q7, q4 *)
  0xe0266ce9; (* eor r6, r6, r9, ror #25 *)
  0xf346c1f0; (* veor q14, q11, q8 *)
  0xe58d8068; (* str r8, [sp, #0x68] *)
  0xf3a86078; (* vshr.u32 q3, q12, #0x18 *)
  0xe59d8060; (* ldr r8, [sp, #0x60] *)
  0xf3a8e07a; (* vshr.u32 q7, q13, #0x18 *)
  0xe0822007; (* add r2, r2, r7 *)
  0xf3e8607c; (* vshr.u32 q11, q14, #0x18 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xf3a86578; (* vsli.32 q3, q12, #0x8 *)
  0xe58d906c; (* str r9, [sp, #0x6c] *)
  0xf3a8e57a; (* vsli.32 q7, q13, #0x8 *)
  0xe59d9064; (* ldr r9, [sp, #0x64] *)
  0xf3e8657c; (* vsli.32 q11, q14, #0x8 *)
  0xe0833004; (* add r3, r3, r4 *)
  0xf2244846; (* vadd.i32 q2, q2, q3 *)
  0xe1a0e86e; (* ror lr, lr, #16 *)
  0xf22cc84e; (* vadd.i32 q6, q6, q7 *)
  0xe02aa862; (* eor r10, r10, r2, ror #16 *)
  0xf26448e6; (* vadd.i32 q10, q10, q11 *)
  0xe02ee863; (* eor lr, lr, r3, ror #16 *)
  0xf3428154; (* veor q12, q1, q2 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xf34aa15c; (* veor q13, q5, q6 *)
  0xe1a07a67; (* ror r7, r7, #20 *)
  0xf342c1f4; (* veor q14, q9, q10 *)
  0xe089900e; (* add r9, r9, lr *)
  0xf3a72078; (* vshr.u32 q1, q12, #0x19 *)
  0xe1a04a64; (* ror r4, r4, #20 *)
  0xf3a7a07a; (* vshr.u32 q5, q13, #0x19 *)
  0xe0277a68; (* eor r7, r7, r8, ror #20 *)
  0xf3e7207c; (* vshr.u32 q9, q14, #0x19 *)
  0xe0244a69; (* eor r4, r4, r9, ror #20 *)
  0xf3a72578; (* vsli.32 q1, q12, #0x7 *)
  0xe0822007; (* add r2, r2, r7 *)
  0xf3a7a57a; (* vsli.32 q5, q13, #0x7 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xf3e7257c; (* vsli.32 q9, q14, #0x7 *)
  0xe0833004; (* add r3, r3, r4 *)
  0xf2b44844; (* vext.64 q2, q2, q2, #0x1 *)
  0xe1a0ec6e; (* ror lr, lr, #24 *)
  0xf2bcc84c; (* vext.64 q6, q6, q6, #0x1 *)
  0xe02aac62; (* eor r10, r10, r2, ror #24 *)
  0xf2f448e4; (* vext.64 q10, q10, q10, #0x1 *)
  0xe02eec63; (* eor lr, lr, r3, ror #24 *)
  0xf2b22c42; (* vext.32 q1, q1, q1, #0x3 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xf2baac4a; (* vext.32 q5, q5, q5, #0x3 *)
  0xe1a07ce7; (* ror r7, r7, #25 *)
  0xf2f22ce2; (* vext.32 q9, q9, q9, #0x3 *)
  0xe089900e; (* add r9, r9, lr *)
  0xf2b66446; (* vext.32 q3, q3, q3, #0x1 *)
  0xe1a04ce4; (* ror r4, r4, #25 *)
  0xf2bee44e; (* vext.32 q7, q7, q7, #0x1 *)
  0xe0277ce8; (* eor r7, r7, r8, ror #25 *)
  0xf2f664e6; (* vext.32 q11, q11, q11, #0x1 *)
  0xe0244ce9; (* eor r4, r4, r9, ror #25 *)
  0x1affff25; (* bne 0x4d0 *)
  0xe28db020; (* add r11, sp, #32 *)
  0xf46d828f; (* vld1.32 {d24, d25, d26, d27}, [sp] *)
  0xf46bc28f; (* vld1.32 {d28, d29, d30, d31}, [r11] *)
  0xe59db088; (* ldr r11, [sp, #0x88] *)
  0xe58d8060; (* str r8, [sp, #0x60] *)
  0xe58d9064; (* str r9, [sp, #0x64] *)
  0xe58dc070; (* str r12, [sp, #0x70] *)
  0xe58da074; (* str r10, [sp, #0x74] *)
  0xe58de078; (* str lr, [sp, #0x78] *)
  0xe59dc084; (* ldr r12, [sp, #0x84] *)
  0xe59de080; (* ldr lr, [sp, #0x80] *)
  0xf2200868; (* vadd.i32 q0, q0, q12 *)
  0xf2288868; (* vadd.i32 q4, q4, q12 *)
  0xf26008e8; (* vadd.i32 q8, q8, q12 *)
  0xeddd8b10; (* vldr d24, [sp, #64] *)
  0xf222286a; (* vadd.i32 q1, q1, q13 *)
  0xf22aa86a; (* vadd.i32 q5, q5, q13 *)
  0xf26228ea; (* vadd.i32 q9, q9, q13 *)
  0xedddab12; (* vldr d26, [sp, #72] *)
  0xf224486c; (* vadd.i32 q2, q2, q14 *)
  0xf22cc86c; (* vadd.i32 q6, q6, q14 *)
  0xf26448ec; (* vadd.i32 q10, q10, q14 *)
  0xf22ee828; (* vadd.i32 d14, d14, d24 *)
  0xf26668aa; (* vadd.i32 d22, d22, d26 *)
  0xf226686e; (* vadd.i32 q3, q3, q15 *)
  0xf22ee86e; (* vadd.i32 q7, q7, q15 *)
  0xf26668ee; (* vadd.i32 q11, q11, q15 *)
  0xe35b0c01; (* cmp r11, #256 *)
  0x3a000084; (* blo 0xac0 *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xe1a0b00d; (* mov r11, sp *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3000178; (* veor q0, q0, q12 *)
  0xf302217a; (* veor q1, q1, q13 *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf304417c; (* veor q2, q2, q14 *)
  0xf306617e; (* veor q3, q3, q15 *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3088178; (* veor q4, q4, q12 *)
  0xf40e020d; (* vst1.8 {d0, d1, d2, d3}, [lr]! *)
  0xf30aa17a; (* veor q5, q5, q13 *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf30cc17c; (* veor q6, q6, q14 *)
  0xf40e420d; (* vst1.8 {d4, d5, d6, d7}, [lr]! *)
  0xf30ee17e; (* veor q7, q7, q15 *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf34001f8; (* veor q8, q8, q12 *)
  0xf42b028d; (* vld1.32 {d0, d1, d2, d3}, [r11]! *)
  0xf34991b9; (* veor d25, d25, d25 *)
  0xeddd8b14; (* vldr d24, [sp, #80] *)
  0xf34221fa; (* veor q9, q9, q13 *)
  0xf42b428f; (* vld1.32 {d4, d5, d6, d7}, [r11] *)
  0xf34441fc; (* veor q10, q10, q14 *)
  0xf40e820d; (* vst1.8 {d8, d9, d10, d11}, [lr]! *)
  0xf34661fe; (* veor q11, q11, q15 *)
  0xf40ec20d; (* vst1.8 {d12, d13, d14, d15}, [lr]! *)
  0xf2266828; (* vadd.i32 d6, d6, d24 *)
  0xeddd8b10; (* vldr d24, [sp, #64] *)
  0xe89d0f00; (* ldm sp, {r8, r9, r10, r11} *)
  0xe0800008; (* add r0, r0, r8 *)
  0xe49c8010; (* ldr r8, [r12], #16 *)
  0xf44e020d; (* vst1.8 {d16, d17, d18, d19}, [lr]! *)
  0xe0811009; (* add r1, r1, r9 *)
  0xe51c900c; (* ldr r9, [r12, #-0xc] *)
  0xf44e420d; (* vst1.8 {d20, d21, d22, d23}, [lr]! *)
  0xe082200a; (* add r2, r2, r10 *)
  0xe51ca008; (* ldr r10, [r12, #-0x8] *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe51cb004; (* ldr r11, [r12, #-0x4] *)
  0xe0200008; (* eor r0, r0, r8 *)
  0xe28d8010; (* add r8, sp, #16 *)
  0xe0211009; (* eor r1, r1, r9 *)
  0xe48e0010; (* str r0, [lr], #16 *)
  0xe022200a; (* eor r2, r2, r10 *)
  0xe50e100c; (* str r1, [lr, #-0xc] *)
  0xe023300b; (* eor r3, r3, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe50e2008; (* str r2, [lr, #-0x8] *)
  0xe50e3004; (* str r3, [lr, #-0x4] *)
  0xe0844008; (* add r4, r4, r8 *)
  0xe49c8010; (* ldr r8, [r12], #16 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe51c900c; (* ldr r9, [r12, #-0xc] *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe51ca008; (* ldr r10, [r12, #-0x8] *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe51cb004; (* ldr r11, [r12, #-0x4] *)
  0xe0244008; (* eor r4, r4, r8 *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xe0255009; (* eor r5, r5, r9 *)
  0xe48e4010; (* str r4, [lr], #16 *)
  0xe026600a; (* eor r6, r6, r10 *)
  0xe50e500c; (* str r5, [lr, #-0xc] *)
  0xe027700b; (* eor r7, r7, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe50e6008; (* str r6, [lr, #-0x8] *)
  0xe28d0060; (* add r0, sp, #96 *)
  0xe50e7004; (* str r7, [lr, #-0x4] *)
  0xe89000ff; (* ldm r0, {r0, r1, r2, r3, r4, r5, r6, r7} *)
  0xe0800008; (* add r0, r0, r8 *)
  0xe49c8010; (* ldr r8, [r12], #16 *)
  0xe0811009; (* add r1, r1, r9 *)
  0xe51c900c; (* ldr r9, [r12, #-0xc] *)
  0x858da068; (* strhi r10, [sp, #0x68] *)
  0xe082200a; (* add r2, r2, r10 *)
  0xe51ca008; (* ldr r10, [r12, #-0x8] *)
  0x858db06c; (* strhi r11, [sp, #0x6c] *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe51cb004; (* ldr r11, [r12, #-0x4] *)
  0xe0200008; (* eor r0, r0, r8 *)
  0xe28d8030; (* add r8, sp, #48 *)
  0xe0211009; (* eor r1, r1, r9 *)
  0xe48e0010; (* str r0, [lr], #16 *)
  0xe022200a; (* eor r2, r2, r10 *)
  0xe50e100c; (* str r1, [lr, #-0xc] *)
  0xe023300b; (* eor r3, r3, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe50e2008; (* str r2, [lr, #-0x8] *)
  0xe50e3004; (* str r3, [lr, #-0x4] *)
  0xe0844008; (* add r4, r4, r8 *)
  0xe2888004; (* add r8, r8, #4 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe58d8030; (* str r8, [sp, #0x30] *)
  0xe49c8010; (* ldr r8, [r12], #16 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe2844003; (* add r4, r4, #3 *)
  0xe51c900c; (* ldr r9, [r12, #-0xc] *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe51ca008; (* ldr r10, [r12, #-0x8] *)
  0xe51cb004; (* ldr r11, [r12, #-0x4] *)
  0xe0244008; (* eor r4, r4, r8 *)
  0x859d8088; (* ldrhi r8, [sp, #0x88] *)
  0xe0255009; (* eor r5, r5, r9 *)
  0xe026600a; (* eor r6, r6, r10 *)
  0xe48e4010; (* str r4, [lr], #16 *)
  0xe027700b; (* eor r7, r7, r11 *)
  0xe50e500c; (* str r5, [lr, #-0xc] *)
  0xe248bc01; (* sub r11, r8, #256 *)
  0xe50e6008; (* str r6, [lr, #-0x8] *)
  0xe50e7004; (* str r7, [lr, #-0x4] *)
  0x8afffe80; (* bhi 0x470 *)
  0xea000086; (* b 0xc8c *)
  0xe58db0d8; (* str r11, [sp, #0xd8] *)
  0xe28db090; (* add r11, sp, #144 *)
  0xe58dc0d4; (* str r12, [sp, #0xd4] *)
  0xe58de0d0; (* str lr, [sp, #0xd0] *)
  0xe59dc068; (* ldr r12, [sp, #0x68] *)
  0xe59de06c; (* ldr lr, [sp, #0x6c] *)
  0xec9b8b10; (* vldmia r11, {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe58dc0b8; (* str r12, [sp, #0xb8] *)
  0xe58de0bc; (* str lr, [sp, #0xbc] *)
  0xe59db03c; (* ldr r11, [sp, #0x3c] *)
  0xe59dc030; (* ldr r12, [sp, #0x30] *)
  0xe59da034; (* ldr r10, [sp, #0x34] *)
  0xe59de038; (* ldr lr, [sp, #0x38] *)
  0xe58db0cc; (* str r11, [sp, #0xcc] *)
  0xe28db050; (* add r11, sp, #80 *)
  0xf40b028d; (* vst1.32 {d0, d1, d2, d3}, [r11]! *)
  0xe28dd050; (* add sp, sp, #80 *)
  0xf40b428f; (* vst1.32 {d4, d5, d6, d7}, [r11] *)
  0xe3a0b00a; (* mov r11, #10 *)
  0xeafffd73; (* b 0x90 *)
  0xe35b00c0; (* cmp r11, #192 *)
  0x2a000031; (* bhs 0xb90 *)
  0xe35b0080; (* cmp r11, #128 *)
  0x2a000017; (* bhs 0xb30 *)
  0xe35b0040; (* cmp r11, #64 *)
  0x2a000005; (* bhs 0xaf0 *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xf40d020f; (* vst1.8 {d0, d1, d2, d3}, [sp] *)
  0xe28da000; (* add r10, sp, #0 *)
  0xf408420f; (* vst1.8 {d4, d5, d6, d7}, [r8] *)
  0xea000061; (* b 0xc74 *)
  0xe320f000; (* nop *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3000178; (* veor q0, q0, q12 *)
  0xf302217a; (* veor q1, q1, q13 *)
  0xf304417c; (* veor q2, q2, q14 *)
  0xf306617e; (* veor q3, q3, q15 *)
  0xf40e020d; (* vst1.8 {d0, d1, d2, d3}, [lr]! *)
  0xf40e420d; (* vst1.8 {d4, d5, d6, d7}, [lr]! *)
  0x0a00005d; (* beq 0xc8c *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xf40d820f; (* vst1.8 {d8, d9, d10, d11}, [sp] *)
  0xe28da000; (* add r10, sp, #0 *)
  0xf408c20f; (* vst1.8 {d12, d13, d14, d15}, [r8] *)
  0xe24bb040; (* sub r11, r11, #64 *)
  0xea000051; (* b 0xc74 *)
  0xe320f000; (* nop *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3000178; (* veor q0, q0, q12 *)
  0xf302217a; (* veor q1, q1, q13 *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf304417c; (* veor q2, q2, q14 *)
  0xf306617e; (* veor q3, q3, q15 *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3088178; (* veor q4, q4, q12 *)
  0xf30aa17a; (* veor q5, q5, q13 *)
  0xf40e020d; (* vst1.8 {d0, d1, d2, d3}, [lr]! *)
  0xf30cc17c; (* veor q6, q6, q14 *)
  0xf40e420d; (* vst1.8 {d4, d5, d6, d7}, [lr]! *)
  0xf30ee17e; (* veor q7, q7, q15 *)
  0xf40e820d; (* vst1.8 {d8, d9, d10, d11}, [lr]! *)
  0xf40ec20d; (* vst1.8 {d12, d13, d14, d15}, [lr]! *)
  0x0a000045; (* beq 0xc8c *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xf44d020f; (* vst1.8 {d16, d17, d18, d19}, [sp] *)
  0xe28da000; (* add r10, sp, #0 *)
  0xf448420f; (* vst1.8 {d20, d21, d22, d23}, [r8] *)
  0xe24bb080; (* sub r11, r11, #128 *)
  0xea000039; (* b 0xc74 *)
  0xe320f000; (* nop *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3000178; (* veor q0, q0, q12 *)
  0xf302217a; (* veor q1, q1, q13 *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf304417c; (* veor q2, q2, q14 *)
  0xf306617e; (* veor q3, q3, q15 *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3088178; (* veor q4, q4, q12 *)
  0xf30aa17a; (* veor q5, q5, q13 *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf30cc17c; (* veor q6, q6, q14 *)
  0xf40e020d; (* vst1.8 {d0, d1, d2, d3}, [lr]! *)
  0xf30ee17e; (* veor q7, q7, q15 *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf34001f8; (* veor q8, q8, q12 *)
  0xf40e420d; (* vst1.8 {d4, d5, d6, d7}, [lr]! *)
  0xf34221fa; (* veor q9, q9, q13 *)
  0xf40e820d; (* vst1.8 {d8, d9, d10, d11}, [lr]! *)
  0xf34441fc; (* veor q10, q10, q14 *)
  0xf40ec20d; (* vst1.8 {d12, d13, d14, d15}, [lr]! *)
  0xf34661fe; (* veor q11, q11, q15 *)
  0xf44e020d; (* vst1.8 {d16, d17, d18, d19}, [lr]! *)
  0xf44e420d; (* vst1.8 {d20, d21, d22, d23}, [lr]! *)
  0x0a000025; (* beq 0xc8c *)
  0xe89d0f00; (* ldm sp, {r8, r9, r10, r11} *)
  0xe0800008; (* add r0, r0, r8 *)
  0xe28d8010; (* add r8, sp, #16 *)
  0xe0811009; (* add r1, r1, r9 *)
  0xe082200a; (* add r2, r2, r10 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe0844008; (* add r4, r4, r8 *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe88d00ff; (* stm sp, {r0, r1, r2, r3, r4, r5, r6, r7} *)
  0xe28d0060; (* add r0, sp, #96 *)
  0xe89000ff; (* ldm r0, {r0, r1, r2, r3, r4, r5, r6, r7} *)
  0xe0800008; (* add r0, r0, r8 *)
  0xe28d8030; (* add r8, sp, #48 *)
  0xe0811009; (* add r1, r1, r9 *)
  0xe082200a; (* add r2, r2, r10 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe0844008; (* add r4, r4, r8 *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe2844003; (* add r4, r4, #3 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe59db088; (* ldr r11, [sp, #0x88] *)
  0xe88800ff; (* stm r8, {r0, r1, r2, r3, r4, r5, r6, r7} *)
  0xe28da000; (* add r10, sp, #0 *)
  0xe24bb0c0; (* sub r11, r11, #192 *)
  0xe4da8001; (* ldrb r8, [r10], #1 *)
  0xe4dc9001; (* ldrb r9, [r12], #1 *)
  0xe25bb001; (* subs r11, r11, #1 *)
  0xe0288009; (* eor r8, r8, r9 *)
  0xe4ce8001; (* strb r8, [lr], #1 *)
  0x1afffff9; (* bne 0xc74 *)
  0xe28dd090; (* add sp, sp, #144 *)
  0xec9d8b10; (* vldmia sp, {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe28dd04c; (* add sp, sp, #76 *)
  0xe8bd8ff0; (* pop {r4, r5, r6, r7, r8, r9, r10, r11, pc} *)
];;

let CHACHA_EXEC = AARCH32_MK_EXEC_RULE chacha_armv4_mc;;

(* admin/prove writes ChaCha20_ctr32_neon's offset from the constants in
   rind's build to armv7/chacha_armv4.offset, and this fails unless it is
   0x400, the entry the NEON routine's theorems will take. *)
let () =
  let offset =
    int_of_string (String.trim (Bytes.to_string
                                 (load_file "armv7/chacha_armv4.offset"))) in
  if offset <> 0x400 then
    failwith ("chacha_armv4: ChaCha20_ctr32_neon is at " ^
              string_of_int offset ^ ", not 0x400");;

(* ------------------------------------------------------------------------- *)
(* One double round, the integer loop's body, 0x90 to 0x244.                 *)
(* ------------------------------------------------------------------------- *)

(* Where the integer loop keeps word k of the state: words 0 to 9 in R0 to
   R9, 12, 13, and 14 in R12, R10, and LR, and 10, 11, and 15 in the stack's
   words 26, 27, and 31. *)
let chacha_loc k =
  if k < 10 then Printf.sprintf "read R%d s" k
  else if k = 10 then "read (memory :> bytes32 (word_add stk (word 104))) s"
  else if k = 11 then "read (memory :> bytes32 (word_add stk (word 108))) s"
  else if k = 12 then "read R12 s" else if k = 13 then "read R10 s"
  else if k = 14 then "read LR s"
  else "read (memory :> bytes32 (word_add stk (word 124))) s";;

let chacha_rows f =
  String.concat " /\\ " (map (fun k -> chacha_loc k ^ " = " ^ f k) (0--15));;

let chacha_xs k = Printf.sprintf "(x%d:int32)" k;;

let chacha_xlist = "[" ^ String.concat "; " (map chacha_xs (0--15)) ^ "]";;

let chacha_els t k = Printf.sprintf "EL %d (%s)" k t;;

(* RFC 8439's rotations as the code computes them: each rotation of an XOR
   as the XOR of the rotations right. *)
let CHACHA_ROT_XOR = prove
 (`!x y:int32.
     word_rol (word_xor x y) 16 = word_xor (word_ror x 16) (word_ror y 16) /\
     word_rol (word_xor x y) 12 = word_xor (word_ror x 20) (word_ror y 20) /\
     word_rol (word_xor x y) 8 = word_xor (word_ror x 24) (word_ror y 24) /\
     word_rol (word_xor x y) 7 = word_xor (word_ror x 25) (word_ror y 25)`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN BITBLAST_TAC);;

let CHACHA_DR_GOAL = parse_term (Printf.sprintf
 "!pc stk k %s.
   aligned 4 (stk:int32) /\\
   nonoverlapping (word_add stk (word 96):int32,32) (word pc:int32,0xc9c)
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\\
         read PC s = word(pc + 0x90) /\\ read SP s = stk /\\ read R11 s = k /\\ %s)
    (\\s. read PC s = word(pc + 0x244) /\\ read SP s = stk /\\
         read R11 s = word_sub k (word 1) /\\
         (read ZF s <=> word_sub k (word 1) = word 0) /\\ %s)
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(word_add stk (word 96),32)] ,,
     MAYCHANGE [events])"
  (String.concat " " (map (fun k -> "x" ^ string_of_int k) (0--15)))
  (chacha_rows chacha_xs)
  (chacha_rows (fun k -> chacha_els ("chacha20_double_round " ^ chacha_xlist) k)));;

(* RFC 8439's double round of the words, as the code computes it. *)
let CHACHA_DR_SPEC =
  (REWRITE_CONV[chacha20_double_round] THENC
   REWRITE_CONV[chacha20_quarter_round; CHACHA_ROT_XOR] THENC
   TOP_DEPTH_CONV let_CONV THENC DEPTH_CONV EL_CONV)
  (parse_term ("chacha20_double_round " ^ chacha_xlist));;

let CHACHA_DR = prove
 (CHACHA_DR_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC CHACHA_EXEC (1--109) THEN
  ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[CHACHA_DR_SPEC] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN ASM_REWRITE_TAC[VAL_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The ten double rounds, from the loop's head with R11 = 10 to its exit.    *)
(* ------------------------------------------------------------------------- *)

let CHACHA_ROUNDS_FRAME =
  "MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
   MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(word_add stk (word 96),32)] ,,
   MAYCHANGE [events]";;

let CHACHA_ROUNDS_GOAL = parse_term (Printf.sprintf
 "!pc stk (t:int32 list).
   aligned 4 (stk:int32) /\\
   nonoverlapping (word_add stk (word 96):int32,32) (word pc:int32,0xc9c)
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\\
         read PC s = word(pc + 0x90) /\\ read SP s = stk /\\ read R11 s = word 10 /\\ %s)
    (\\s. read PC s = word(pc + 0x248) /\\ read SP s = stk /\\ %s)
    (%s)"
  (chacha_rows (chacha_els "t"))
  (chacha_rows (chacha_els "chacha20_rounds 10 t")) CHACHA_ROUNDS_FRAME);;

let CHACHA_ROUNDS_INV = parse_term (Printf.sprintf
  "\\i s. (read SP s = stk /\\ read R11 s = word (10 - i) /\\ %s) /\\
         (read ZF s <=> i = 10)"
  (chacha_rows (chacha_els "chacha20_rounds i t")));;

let CHACHA_DR_ELS = prove
 (`!l. chacha20_double_round
         [EL 0 l; EL 1 l; EL 2 l; EL 3 l; EL 4 l; EL 5 l; EL 6 l; EL 7 l;
          EL 8 l; EL 9 l; EL 10 l; EL 11 l; EL 12 l; EL 13 l; EL 14 l; EL 15 l] =
       chacha20_double_round (l:int32 list)`,
  GEN_TAC THEN REWRITE_TAC[chacha20_double_round] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN REFL_TAC);;

let CHACHA_DR_AT i =
  INST (map (fun k -> parse_term (chacha_els ("chacha20_rounds " ^ i ^ " t") k),
                      parse_term (chacha_xs k)) (0--15))
       (SPEC_ALL CHACHA_DR);;

let CHACHA_ROUNDS = prove
 (CHACHA_ROUNDS_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `10` `pc + 0x90` `pc + 0x244` CHACHA_ROUNDS_INV THEN
  REWRITE_TAC[ARITH] THEN REPEAT CONJ_TAC THENL
   [(* Into the loop. *)
    REWRITE_TAC[chacha20_rounds; SUB_0] THEN ENSURES_INIT_TAC "s0" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    (* A double round, and the count. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[fst CHACHA_EXEC] THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(REWRITE_RULE[SOME_FLAGS]
      (SPEC `word (10 - i):int32` (GEN `k:int32` (CHACHA_DR_AT "i")))) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s1" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CHACHA_DR_ELS; GSYM(CONJUNCT2 chacha20_rounds)]) THEN
    ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[GSYM ADD1] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `i < 10` THEN SPEC_TAC(`i:num`,`i:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN REWRITE_TAC[];
    (* Back to the head. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC CHACHA_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[];
    (* Out of the loop. *)
    ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC CHACHA_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* RFC 8439's keystream byte by byte.                                        *)
(* ------------------------------------------------------------------------- *)

let EL_MAP2_LE = prove
 (`!(f:A->B->C) l1 l2 p.
     p < LENGTH l1 /\ LENGTH l1 <= LENGTH l2
     ==> EL p (MAP2 f l1 l2) = f (EL p l1) (EL p l2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  X_GEN_TAC `l2:B list` THEN STRUCT_CASES_TAC(ISPEC `l2:B list` list_CASES) THEN
  REWRITE_TAC[LENGTH; LE_SUC; ARITH_RULE `~(SUC n <= 0)`] THEN
  INDUCT_TAC THEN REWRITE_TAC[MAP2_DEF; EL; HD; TL; LT_SUC; LE_SUC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let LENGTH_MAP2_LE = prove
 (`!(f:A->B->C) l1 l2. LENGTH (MAP2 f l1 l2) = LENGTH l1`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP2_DEF; LENGTH]);;

let EL_BYTELIST_OF_NUM = prove
 (`!k n r. r < k ==> EL r (bytelist_of_num k n) = word((n DIV 256 EXP r) MOD 256)`,
  INDUCT_TAC THEN REWRITE_TAC[CONJUNCT1 LT; bytelist_of_num] THEN
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; EXP; DIV_1; LT_SUC] THEN
  ASM_SIMP_TAC[DIV_DIV; MULT_SYM]);;

(* The words of a block before they are serialized. *)
let chacha20_block_words = new_definition
 `chacha20_block_words key counter nonce =
    let s = chacha20_state key counter nonce in
    MAP2 word_add (chacha20_rounds 10 s) s`;;

let EL_ITLIST_WORDS = prove
 (`!ws r. r < 4 * LENGTH ws
          ==> EL r (ITLIST (\w l. APPEND (bytelist_of_num 4 (val(w:int32))) l) ws []) =
              word_subword (EL (r DIV 4) ws) (8 * (r MOD 4),8):byte`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; MULT_CLAUSES; CONJUNCT1 LT; ITLIST] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  REWRITE_TAC[EL_APPEND; LENGTH_BYTELIST_OF_NUM] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[EL_BYTELIST_OF_NUM; DIV_LT; MOD_LT; EL; HD] THEN
    REWRITE_TAC[word_subword; EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_X_ASSUM(MP_TAC o SPEC `r - 4`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `r DIV 4 = SUC((r - 4) DIV 4) /\ r MOD 4 = (r - 4) MOD 4`
     (fun th -> REWRITE_TAC[th; EL; TL]) THEN
    SUBGOAL_THEN `r = (r - 4) + 1 * 4`
     (fun th -> GEN_REWRITE_TAC (BINOP_CONV o LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM_ARITH_TAC; SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; ARITH_EQ] THEN ARITH_TAC]]);;

let LENGTH_CHACHA20_DOUBLE_ROUND = prove
 (`!s. LENGTH (chacha20_double_round s) = 16`,
  GEN_TAC THEN REWRITE_TAC[chacha20_double_round; chacha20_quarter_round] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let LENGTH_CHACHA20_STATE = prove
 (`!key counter nonce. LENGTH (chacha20_state key counter nonce) = 16`,
  REWRITE_TAC[chacha20_state; chacha20_words; LENGTH_APPEND; LENGTH; LENGTH_LIST_OF_SEQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let LENGTH_CHACHA20_BLOCK_WORDS = prove
 (`!key counter nonce. LENGTH (chacha20_block_words key counter nonce) = 16`,
  REWRITE_TAC[chacha20_block_words; LENGTH_MAP2_LE] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[LENGTH_MAP2_LE; ARITH_RULE `10 = SUC 9`; chacha20_rounds;
              LENGTH_CHACHA20_DOUBLE_ROUND]);;

let CHACHA20_BLOCK_WORDS = prove
 (`!key counter nonce.
     chacha20_block key counter nonce =
     ITLIST (\w l. APPEND (bytelist_of_num 4 (val(w:int32))) l)
            (chacha20_block_words key counter nonce) []`,
  REWRITE_TAC[chacha20_block; chacha20_block_words] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

let EL_CHACHA20_BLOCK = prove
 (`!key counter nonce r.
     r < 64 ==> EL r (chacha20_block key counter nonce) =
                word_subword (EL (r DIV 4) (chacha20_block_words key counter nonce))
                             (8 * (r MOD 4),8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CHACHA20_BLOCK_WORDS] THEN
  MATCH_MP_TAC EL_ITLIST_WORDS THEN
  ASM_REWRITE_TAC[LENGTH_CHACHA20_BLOCK_WORDS] THEN ASM_ARITH_TAC);;

let LENGTH_ITLIST_WORDS = prove
 (`!ws. LENGTH (ITLIST (\w l. APPEND (bytelist_of_num 4 (val(w:int32))) l) ws []) =
        4 * LENGTH ws`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; LENGTH; LENGTH_APPEND; LENGTH_BYTELIST_OF_NUM] THEN ARITH_TAC);;

let LENGTH_CHACHA20_BLOCK = prove
 (`!key counter nonce. LENGTH (chacha20_block key counter nonce) = 64`,
  REWRITE_TAC[CHACHA20_BLOCK_WORDS; LENGTH_ITLIST_WORDS; LENGTH_CHACHA20_BLOCK_WORDS] THEN
  ARITH_TAC);;

let LENGTH_CHACHA20_KEYSTREAM = prove
 (`!key counter nonce n. LENGTH (chacha20_keystream key counter nonce n) = 64 * n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[chacha20_keystream; LENGTH; LENGTH_APPEND; LENGTH_CHACHA20_BLOCK] THEN
  ARITH_TAC);;

let EL_CHACHA20_KEYSTREAM = prove
 (`!key counter nonce n p.
     p < 64 * n
     ==> EL p (chacha20_keystream key counter nonce n) =
         EL (p MOD 64) (chacha20_block key (word_add counter (word (p DIV 64))) nonce)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[MULT_CLAUSES; CONJUNCT1 LT; chacha20_keystream] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  REWRITE_TAC[EL_APPEND; LENGTH_CHACHA20_KEYSTREAM] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `p DIV 64 = n /\ p MOD 64 = p - 64 * n` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_ARITH_TAC);;

(* Byte p of the keystream from block counter on. *)
let chacha20_kbyte = new_definition
 `chacha20_kbyte key counter nonce p =
    word_subword (EL ((p MOD 64) DIV 4)
                     (chacha20_block_words key (word_add counter (word (p DIV 64))) nonce))
                 (8 * (p MOD 4),8):byte`;;

let CHACHA20_ENCRYPT_BYTE = prove
 (`!key counter nonce msg p.
     p < LENGTH msg
     ==> EL p (chacha20_encrypt key counter nonce msg) =
         word_xor (EL p msg) (chacha20_kbyte key counter nonce p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[chacha20_encrypt] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EL_MAP2_LE o lhand o snd) THEN
  REWRITE_TAC[LENGTH_CHACHA20_KEYSTREAM] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[EL_CHACHA20_KEYSTREAM; ARITH_RULE `p < l ==> p < 64 * ((l + 63) DIV 64)`;
               EL_CHACHA20_BLOCK; MOD_LT_EQ; ARITH_EQ; chacha20_kbyte] THEN
  REWRITE_TAC[MOD_MOD; ARITH_RULE `64 = 4 * 16`; GSYM MOD_MOD_EXP_MIN] THEN
  MP_TAC(SPECL [`p:num`; `4`; `16`] MOD_MOD) THEN REWRITE_TAC[ARITH_RULE `4 * 16 = 64`] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Memory as bytes: chacha_bnum f p k is the k bytes f p, ..., f (p + k - 1)  *)
(* read little-endian.                                                       *)
(* ------------------------------------------------------------------------- *)

let chacha_bnum = define
 `(!f p. chacha_bnum (f:num->byte) p 0 = 0) /\
  (!f p k. chacha_bnum f p (SUC k) = val(f p) + 256 * chacha_bnum f (p + 1) k)`;;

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

let CHACHA_BNUM_BOUND = prove
 (`!k f p. chacha_bnum f p k < 2 EXP (8 * k)`,
  INDUCT_TAC THEN REWRITE_TAC[chacha_bnum] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `(f:num->byte) p` VAL_BOUND) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:num->byte`; `p + 1`]) THEN
  REWRITE_TAC[DIMINDEX_8; ARITH_RULE `8 * SUC k = 8 * k + 8`; EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `256 * (chacha_bnum (f:num->byte) (p + 1) k + 1) <= 2 EXP (8 * k) * 256`
   MP_TAC THENL [ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
                 ASM_ARITH_TAC]);;

let CHACHA_BNUM_ADD = prove
 (`!k l f p. chacha_bnum f p (k + l) =
             chacha_bnum f p k + 2 EXP (8 * k) * chacha_bnum f (p + k) l`,
  INDUCT_TAC THEN REWRITE_TAC[chacha_bnum; ADD_CLAUSES; MULT_CLAUSES; EXP] THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * SUC k = 8 + 8 * k`; EXP_ADD] THEN
  REWRITE_TAC[ARITH_RULE `(p + 1) + k = SUC(p + k)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUM_RING);;

let CHACHA_BNUM_EQ = prove
 (`!k f g p. (!i. i < k ==> f(p + i) = g(p + i))
             ==> chacha_bnum f p k = chacha_bnum g p k`,
  INDUCT_TAC THEN REWRITE_TAC[chacha_bnum] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ADD_CLAUSES; LT_0] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
  ASM_REWRITE_TAC[LT_SUC; ARITH_RULE `(p + 1) + i = p + SUC i`]);;

(* Byte i of the sum. *)
let CHACHA_BNUM_BYTE = prove
 (`!k f p i. i < k
             ==> (chacha_bnum f p k DIV 2 EXP (8 * i)) MOD 256 = val(f(p + i):byte)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE `i < k ==> k = i + SUC(k - i - 1)`)) THEN
  REWRITE_TAC[CHACHA_BNUM_ADD; chacha_bnum] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ; CHACHA_BNUM_BOUND; DIV_LT; ADD_CLAUSES] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; GSYM DIMINDEX_8; VAL_BOUND]);;

let CHACHA_BNUM_1 = prove
 (`!f p. chacha_bnum f p 1 = val(f p:byte)`,
  REWRITE_TAC[num_CONV `1`; chacha_bnum; MULT_CLAUSES; ADD_CLAUSES]);;

(* The bytes at a and on are f p and on. *)
let READ_CHACHA_BNUM = prove
 (`!k f p (a:int32) s.
        read (memory :> bytes(a,k)) s = chacha_bnum f p k <=>
        !i. i < k ==> read (memory :> bytes8(word_add a (word i))) s = f(p + i)`,
  INDUCT_TAC THEN REWRITE_TAC[chacha_bnum; CONJUNCT1 LT] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC k = 1 + k`; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; READ_MEMORY_BYTES_BYTES8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ADD_MULT_EXP_EQ o lhand o snd) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `read (memory :> bytes8 a) s` VAL_BOUND) THEN
    MP_TAC(ISPEC `(f:num->byte) p` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[VAL_EQ; GSYM ADD1; FORALL_LT_SUC_SPLIT] THEN
  REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `1 + i = SUC i`; ARITH_RULE `(p + 1) + i = SUC(p + i)`] THEN
  REWRITE_TAC[FORALL_LT_SUC_SPLIT; ADD_CLAUSES; WORD_ADD_0]);;

let READ_CHACHA_BNUM_SPLIT = prove
 (`!k l f p (a:int32) s.
        read (memory :> bytes(a,k + l)) s = chacha_bnum f p (k + l) <=>
        read (memory :> bytes(a,k)) s = chacha_bnum f p k /\
        read (memory :> bytes(word_add a (word k),l)) s = chacha_bnum f (p + k) l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE; CHACHA_BNUM_ADD] THEN
  MATCH_MP_TAC ADD_MULT_EXP_EQ THEN
  REWRITE_TAC[READ_BYTES_BOUND; CHACHA_BNUM_BOUND]);;

let READ_BYTES32_VAL = prove
 (`!(a:int32) s x. read (memory :> bytes32 a) s = x <=>
                   read (memory :> bytes(a,4)) s = val(x:int32)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_READ_WBYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* A word. *)
let READ_CHACHA_BNUM_4 = prove
 (`!f p (a:int32) s.
        read (memory :> bytes(a,4)) s = chacha_bnum f p 4 <=>
        read (memory :> bytes32 a) s = word(chacha_bnum f p 4)`,
  REWRITE_TAC[READ_BYTES32_VAL] THEN REPEAT GEN_TAC THEN
  SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT; CHACHA_BNUM_BOUND;
           ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`]);;

let READ_CHACHA_BNUM_WORDS = prove
 (`!m f p (a:int32) s.
        read (memory :> bytes(a,4 * m)) s = chacha_bnum f p (4 * m) <=>
        !q. q < m ==> read (memory :> bytes32(word_add a (word(4 * q)))) s =
                      word(chacha_bnum f (p + 4 * q) 4)`,
  INDUCT_TAC THEN REWRITE_TAC[chacha_bnum; CONJUNCT1 LT; MULT_CLAUSES] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `4 * m + 4 = 4 + 4 * m`; READ_CHACHA_BNUM_SPLIT] THEN
  ASM_REWRITE_TAC[READ_CHACHA_BNUM_4; FORALL_LT_SUC_SPLIT] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `(p + 4) + 4 * i = p + 4 * SUC i`;
              ARITH_RULE `4 + 4 * i = 4 * SUC i`]);;

(* A 32-bit word is its 4 bytes. *)
let WORD_EQ_BYTES_32 = prove
 (`!x y:int32. (!i. i < 4 ==> word_subword x (8 * i,8):byte = word_subword y (8 * i,8))
               ==> x = y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT; DIMINDEX_32] THEN
  X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b DIV 8`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `bit (b MOD 8):byte->bool`) THEN
  REWRITE_TAC[BIT_WORD_SUBWORD; DIMINDEX_8; DIMINDEX_32] THEN
  SUBGOAL_THEN `8 * b DIV 8 + b MOD 8 = b /\ b MOD 8 < MIN 8 8` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ARITH_RULE `MIN 8 8 = 8`] THEN MP_TAC(SPECL [`b:num`; `8`] DIVISION) THEN
  ARITH_TAC);;

let WORD_SUBWORD_CHACHA_BNUM = prove
 (`!f p i. i < 4 ==> word_subword (word(chacha_bnum f p 4):int32) (8 * i,8):byte = f(p + i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_subword; VAL_WORD; DIMINDEX_32] THEN
  SIMP_TAC[MOD_LT; CHACHA_BNUM_BOUND; ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 8 = 256`] THEN ASM_SIMP_TAC[CHACHA_BNUM_BYTE; WORD_VAL]);;

let CHACHA_BNUM_XOR = prove
 (`!f g p. word_xor (word(chacha_bnum f p 4)) (word(chacha_bnum g p 4)):int32 =
           word(chacha_bnum (\i. word_xor (f i) (g i)) p 4)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC WORD_EQ_BYTES_32 THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[WORD_SUBWORD_XOR; WORD_SUBWORD_CHACHA_BNUM]);;

(* Keystream word k of block i, as memory holds it. *)
let CHACHA20_KWORD = prove
 (`!key counter nonce i k.
     k < 16
     ==> EL k (chacha20_block_words key (word_add counter (word i)) nonce) =
         word(chacha_bnum (chacha20_kbyte key counter nonce) (64 * i + 4 * k) 4)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC WORD_EQ_BYTES_32 THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[WORD_SUBWORD_CHACHA_BNUM; chacha20_kbyte] THEN
  SUBGOAL_THEN `((64 * i + 4 * k) + j) MOD 64 = 4 * k + j` ASSUME_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((64 * i + 4 * k) + j) DIV 64 = i /\ (4 * k + j) DIV 4 = k /\
                ((64 * i + 4 * k) + j) MOD 4 = j` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `4 * k + j` THEN ASM_ARITH_TAC;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `j:num` THEN ASM_ARITH_TAC;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `16 * i + k` THEN ASM_ARITH_TAC];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A block's output, from the rounds' exit at 0x248: the keystream words,    *)
(* the rounds' words y plus the input's t, XORed into the buffer's words m   *)
(* at a, or onto the stack for a last partial block.                         *)
(* ------------------------------------------------------------------------- *)

(* The carry and zero flags of `cmp r, #c` on r = word m, as m compares with c. *)
let CHACHA_CMP = prove
 (`!m c. m < 2 EXP 32 /\ c < 2 EXP 32
         ==> ((&(val(word m:int32)) - &c:int = &(val(word_sub (word m) (word c):int32))) <=>
              c <= m) /\
             (val(word_sub (word m) (word c):int32) = 0 <=> m = c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT] THEN
  REWRITE_TAC[VAL_WORD_SUB; VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT] THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `c <= m` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(m + 2 EXP 32 - c) MOD 2 EXP 32 = m - c` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
        ASM_SIMP_TAC[INT_OF_NUM_SUB] THEN INT_ARITH_TAC];
      SUBGOAL_THEN `(m + 2 EXP 32 - c) MOD 2 EXP 32 = m + 2 EXP 32 - c` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        REWRITE_TAC[GSYM INT_OF_NUM_SUB; INT_OF_NUM_EQ] THEN
        ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; ARITH_RULE `~(c <= m) /\ c < 2 EXP 32 ==> c <= m + 2 EXP 32`] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_OF_NUM_POW] THEN
        UNDISCH_TAC `~(c <= m)` THEN REWRITE_TAC[NOT_LE; GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC]];
    ASM_CASES_TAC `c <= m` THENL
     [SUBGOAL_THEN `(m + 2 EXP 32 - c) MOD 2 EXP 32 = m - c` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
      SUBGOAL_THEN `(m + 2 EXP 32 - c) MOD 2 EXP 32 = m + 2 EXP 32 - c` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]]);;

(* Decides the flags `cmp r, #c` left in the assumptions, for r = word m:
   CHACHA_CMP, then each of `facts`, by arithmetic, so the conditional
   instructions after it step. *)
let CHACHA_FLAGS_TAC m c facts =
  let is_flag a = can (term_match [] `read CF s <=> x`) (concl a) ||
                  can (term_match [] `read ZF s <=> x`) (concl a) in
  MP_TAC(SPECL [m; c] CHACHA_CMP) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(fun a -> if is_flag a then REWRITE_RULE[th] a else a)) THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t (fun th ->
      let th' = if is_neg t then EQF_INTRO th else EQT_INTRO th in
      RULE_ASSUM_TAC(fun a -> if is_flag a then REWRITE_RULE[th'] a else a))
    THENL [ASM_ARITH_TAC; ALL_TAC]) facts;;

(* The input state's copy in the stack's first 16 words. *)
let chacha_copy k = if k = 0 then "read (memory :> bytes32 stk) s"
  else Printf.sprintf "read (memory :> bytes32 (word_add stk (word %d))) s" (4 * k);;
let chacha_copies f = String.concat " /\\ " (map (fun k -> chacha_copy k ^ " = " ^ f k) (0--15));;

let chacha_vs v k = Printf.sprintf "(%s%d:int32)" v k;;
let chacha_mem_a k = if k = 0 then "read (memory :> bytes32 a) s"
  else Printf.sprintf "read (memory :> bytes32 (word_add a (word %d))) s" (4 * k);;
let chacha_mems f = String.concat " /\\ " (map (fun k -> chacha_mem_a k ^ " = " ^ f k) (0--15));;
let chacha_next k = if k = 12 then "word_add (t12:int32) (word 1)" else chacha_vs "t" k;;
let chacha_out k = Printf.sprintf "word_xor (word_add (y%d:int32) (t%d:int32)) (m%d:int32)" k k k;;
let chacha_ks k = Printf.sprintf "word_add (y%d:int32) (t%d:int32)" k k;;
let chacha_vars vs = String.concat " " (List.concat (map (fun v -> map (fun k -> v ^ string_of_int k) (0--15)) vs));;

(* The stack's words 32, 33, and 34 hold the output and input pointers,
   which rind passes equal, and the bytes left, d. *)
let CHACHA_OUT_HYPS =
  "aligned 4 (stk:int32) /\\ aarch32_nowrap stk 140 /\\ d < 2 EXP 32 /\\ aarch32_nowrap (a:int32) 64 /\\
   nonoverlapping (stk,140) (word pc:int32,0xc9c) /\\
   nonoverlapping (a,64) (stk,140) /\\ nonoverlapping (a,64) (word pc:int32,0xc9c)";;
let CHACHA_OUT_PRE = Printf.sprintf
  "aligned_bytes_loaded s (word pc) chacha_armv4_mc /\\ read PC s = word(pc + 0x248) /\\
   read SP s = stk /\\ %s /\\ %s /\\
   read (memory :> bytes32 (word_add stk (word 128))) s = a /\\
   read (memory :> bytes32 (word_add stk (word 132))) s = a /\\
   read (memory :> bytes32 (word_add stk (word 136))) s = word d"
  (chacha_rows (chacha_vs "y")) (chacha_copies (chacha_vs "t"));;
let CHACHA_OUT_FRAME =
  "MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
   MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(a,64); memory :> bytes(stk,140)] ,,
   MAYCHANGE [events]";;

(* More than 64 bytes left: the block's 64, then back to the loop's head
   with the next block's state, the counter one more. *)
let CHACHA_OUT_HI = prove
 (parse_term (Printf.sprintf
  "!pc stk a d %s.
     %s /\\ 64 < d
     ==> ensures aarch32
      (\\s. %s /\\ %s)
      (\\s. read PC s = word(pc + 0x90) /\\ read SP s = stk /\\ read R11 s = word 10 /\\
           %s /\\ %s /\\
           read (memory :> bytes32 (word_add stk (word 128))) s = word_add a (word 64) /\\
           read (memory :> bytes32 (word_add stk (word 132))) s = word_add a (word 64) /\\
           read (memory :> bytes32 (word_add stk (word 136))) s = word (d - 64) /\\ %s)
      (%s)"
  (chacha_vars ["y"; "t"; "m"]) CHACHA_OUT_HYPS CHACHA_OUT_PRE (chacha_mems (chacha_vs "m"))
  (chacha_rows chacha_next) (chacha_copies chacha_next) (chacha_mems chacha_out) CHACHA_OUT_FRAME),
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (1--7) THEN
  CHACHA_FLAGS_TAC `d:num` `64` [`64 <= d`; `~(d = 64)`] THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (8--105) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB; LT_IMP_LE]);;

(* Exactly 64 bytes left: the block's 64, then out of the loop. *)
let CHACHA_OUT_EQ = prove
 (parse_term (Printf.sprintf
  "!pc stk a d %s.
     %s /\\ d = 64
     ==> ensures aarch32
      (\\s. %s /\\ %s)
      (\\s. read PC s = word(pc + 0x3e8) /\\ read SP s = stk /\\ %s)
      (%s)"
  (chacha_vars ["y"; "t"; "m"]) CHACHA_OUT_HYPS CHACHA_OUT_PRE (chacha_mems (chacha_vs "m"))
  (chacha_mems chacha_out) CHACHA_OUT_FRAME),
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (1--7) THEN
  CHACHA_FLAGS_TAC `d:num` `64` [`64 <= d`; `d = 64`] THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (8--95) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* Fewer than 64 bytes left: the keystream block over the input's copy on
   the stack, the buffer untouched, to the byte loop at 0x3c4. *)
let CHACHA_OUT_LO = prove
 (parse_term (Printf.sprintf
  "!pc stk a d %s.
     aligned 4 (stk:int32) /\\ aarch32_nowrap stk 140 /\\ d < 2 EXP 32 /\\
     nonoverlapping (stk,140) (word pc:int32,0xc9c) /\\ 0 < d /\\ d < 64
     ==> ensures aarch32
      (\\s. %s)
      (\\s. read PC s = word(pc + 0x3c4) /\\ read SP s = stk /\\ read R8 s = word d /\\ %s /\\
           read (memory :> bytes32 (word_add stk (word 128))) s = a /\\
           read (memory :> bytes32 (word_add stk (word 132))) s = a)
      (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(stk,140)] ,, MAYCHANGE [events])"
  (chacha_vars ["y"; "t"]) CHACHA_OUT_PRE (chacha_copies chacha_ks)),
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (1--7) THEN
  CHACHA_FLAGS_TAC `d:num` `64` [`~(64 <= d)`; `~(d = 64)`] THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (8--95) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The last r bytes, 0 < r < 64, one at a time against the stack's block,     *)
(* 0x3c4 to 0x3e8.                                                           *)
(* ------------------------------------------------------------------------- *)

let CHACHA_BYTES_GOAL = `!pc stk a r mf kf p.
  0 < r /\ r < 64 /\ aligned 4 (stk:int32) /\ aarch32_nowrap stk 140 /\ aarch32_nowrap (a:int32) r /\
  nonoverlapping (stk,140) (word pc:int32,0xc9c) /\
  nonoverlapping (a,r) (stk,140) /\ nonoverlapping (a,r) (word pc:int32,0xc9c)
  ==> ensures aarch32
   (\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\
        read PC s = word(pc + 0x3c4) /\ read SP s = stk /\ read R8 s = word r /\
        read (memory :> bytes32 (word_add stk (word 128))) s = a /\
        read (memory :> bytes32 (word_add stk (word 132))) s = a /\
        read (memory :> bytes(stk,64)) s = chacha_bnum kf p 64 /\
        read (memory :> bytes(a,r)) s = chacha_bnum mf p r)
   (\s. read PC s = word(pc + 0x3e8) /\ read SP s = stk /\
        read (memory :> bytes(a,r)) s = chacha_bnum (\j. word_xor (mf j) (kf j)) p r)
   (MAYCHANGE [PC; R8; R9; R10; R11; R12; LR] ,, MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes(a,r)] ,, MAYCHANGE [events])`;;

let CHACHA_BYTES_INV = `\i s.
  (read SP s = stk /\ read R12 s = word_add a (word i) /\ read LR s = word_add a (word i) /\
   read R9 s = word_add stk (word i) /\ read R8 s = word(r - i) /\
   read (memory :> bytes(stk,64)) s = chacha_bnum kf p 64 /\
   read (memory :> bytes(a,i)) s = chacha_bnum (\j. word_xor (mf j) (kf j)) p i /\
   read (memory :> bytes(word_add a (word i),r - i)) s = chacha_bnum mf (p + i) (r - i)) /\
  (read ZF s <=> i = r)`;;
let CHACHA_BYTES = prove
 (CHACHA_BYTES_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `r:num` `pc + 0x3d0` `pc + 0x3e4` CHACHA_BYTES_INV THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    (* Into the loop. *)
    REWRITE_TAC[SUB_0; ADD_CLAUSES; WORD_ADD_0; chacha_bnum; READ_COMPONENT_COMPOSE;
                READ_BYTES_TRIVIAL] THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC CHACHA_EXEC (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    (* Byte i. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `i < r ==> r - i = 1 + (r - (i + 1))`] THEN
    REWRITE_TAC[READ_CHACHA_BNUM_SPLIT] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read (memory :> bytes8(word_add a (word i))) s0 = mf(p + i) /\
                  read (memory :> bytes8(word_add stk (word i))) s0 = kf(p + i)`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (can (term_match [] `read (memory :> bytes(x,1)) s = y`) o concl)) THEN
        REWRITE_TAC[READ_MEMORY_BYTES_BYTES8; CHACHA_BNUM_1; VAL_EQ];
        FIRST_ASSUM(MP_TAC o check (can (term_match [] `read (memory :> bytes(stk,64)) s = y`) o concl)) THEN
        REWRITE_TAC[READ_CHACHA_BNUM] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(ASSUME `aarch32_nowrap (a:int32) r`) THEN REWRITE_TAC[aarch32_nowrap] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `nonoverlapping (word_add a (word i):int32,1) (word pc,0xc9c) /\
      nonoverlapping (word_add a (word i):int32,1) (a,i) /\
      nonoverlapping (word_add a (word i):int32,1) (stk,140) /\
      nonoverlapping (word_add a (word i):int32,1)
                     (word_add (word_add a (word i)) (word 1),r - (i + 1))`
     STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    AARCH32_STEPS_TAC CHACHA_EXEC (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN `word_sub (word (1 + r - (i + 1))) (word 1):int32 = word (r - (i + 1))`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; GSYM ADD_ASSOC]) THEN
    REWRITE_TAC[CHACHA_BNUM_1; READ_MEMORY_BYTES_BYTES8; VAL_EQ; GSYM ADD_ASSOC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [CONV_TAC WORD_BLAST;
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
      SUBGOAL_THEN `r - (i + 1) < 2 EXP 32` (fun th -> SIMP_TAC[th; MOD_LT]) THEN
      ASM_ARITH_TAC];
    (* Back to the top. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(i = r)`]) THEN
    AARCH32_STEPS_TAC CHACHA_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    (* Out of the loop. *)
    ENSURES_INIT_TAC "s0" THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    AARCH32_STEPS_TAC CHACHA_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUB_REFL; READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]]);;

(* ------------------------------------------------------------------------- *)
(* The loop over blocks, from block i's head at 0x90.                        *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_STATE_EXPLICIT =
  let th = (REWRITE_CONV[chacha20_state; chacha20_words] THENC
            ONCE_DEPTH_CONV LIST_OF_SEQ_CONV THENC NUM_REDUCE_CONV THENC
            REWRITE_CONV[APPEND])
           `chacha20_state key counter nonce` in
  GEN_ALL th;;

let EL_CHACHA20_BLOCK_WORDS = prove
 (`!key counter nonce k.
     k < 16
     ==> EL k (chacha20_block_words key counter nonce) =
         word_add (EL k (chacha20_rounds 10 (chacha20_state key counter nonce)))
                  (EL k (chacha20_state key counter nonce))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[chacha20_block_words] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN MATCH_MP_TAC EL_MAP2_LE THEN
  REWRITE_TAC[ARITH_RULE `10 = SUC 9`; chacha20_rounds; LENGTH_CHACHA20_DOUBLE_ROUND;
              LENGTH_CHACHA20_STATE] THEN
  ASM_ARITH_TAC);;

(* Keystream word k of block i as the rounds' word plus the state's. *)
let CHACHA20_KWORD_SUM = prove
 (`!key counter nonce i k.
     k < 16
     ==> word(chacha_bnum (chacha20_kbyte key counter nonce) (64 * i + 4 * k) 4) =
         word_add (EL k (chacha20_rounds 10 (chacha20_state key (word_add counter (word i)) nonce)))
                  (EL k (chacha20_state key (word_add counter (word i)) nonce))`,
  SIMP_TAC[GSYM CHACHA20_KWORD; EL_CHACHA20_BLOCK_WORDS]);;

let chacha_kword_sum k =
  let th = SPECL [`key:byte list`; `counter:int32`; `nonce:byte list`; `i:num`; mk_small_numeral k]
                 CHACHA20_KWORD_SUM in
  REWRITE_RULE[ADD_CLAUSES]
    (CONV_RULE NUM_REDUCE_CONV (MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th))))));;

let CHACHA_KWORD_SUMS = map chacha_kword_sum (0--15);;

(* The next block's state: the counter one more, the rest the same. *)
let CHACHA20_STATE_NEXT =
  let st c k = Printf.sprintf "EL %d (chacha20_state key %s nonce)" k c in
  let tm = parse_term (String.concat " /\\ " (map (fun k ->
    st "(word_add c (word 1))" k ^ " = " ^
    (if k = 12 then "word_add (" ^ st "c" k ^ ") (word 1)" else st "c" k)) (0--15))) in
  prove(tm, REWRITE_TAC[CHACHA20_STATE_EXPLICIT] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
            REWRITE_TAC[]);;

(* Block i's state: its words in the integer loop's places and the stack's
   copy, the pointers and length past the blocks before it, which are
   encrypted, and the message after them. *)
let chacha_sel i k = Printf.sprintf "EL %d (chacha20_state key (word_add counter (word %s)) nonce)" k i;;
let CHACHA_BLOCK_HYPS =
  "aligned 4 (stk:int32) /\\ aarch32_nowrap stk 140 /\\ n < 2 EXP 32 /\\ aarch32_nowrap (buf:int32) n /\\
   nonoverlapping (stk,140) (word pc:int32,0xc9c) /\\
   nonoverlapping (buf,n) (stk,140) /\\ nonoverlapping (buf,n) (word pc:int32,0xc9c)";;
let chacha_block i = Printf.sprintf
  "\\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\\ read PC s = word(pc + 0x90) /\\
       read SP s = stk /\\ read R11 s = word 10 /\\ %s /\\ %s /\\
       read (memory :> bytes32 (word_add stk (word 128))) s = word_add buf (word(64 * %s)) /\\
       read (memory :> bytes32 (word_add stk (word 132))) s = word_add buf (word(64 * %s)) /\\
       read (memory :> bytes32 (word_add stk (word 136))) s = word(n - 64 * %s) /\\
       read (memory :> bytes(buf,64 * %s)) s =
         chacha_bnum (\\j. word_xor ((mf:num->byte) j) (chacha20_kbyte key counter nonce j)) 0 (64 * %s) /\\
       read (memory :> bytes(word_add buf (word(64 * %s)),n - 64 * %s)) s =
         chacha_bnum mf (64 * %s) (n - 64 * %s)"
  (chacha_rows (chacha_sel i)) (chacha_copies (chacha_sel i)) i i i i i i i i i;;
let CHACHA_BLOCK_FRAME =
  "MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
   MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,n); memory :> bytes(stk,140)] ,,
   MAYCHANGE [events]";;
let CHACHA_STEP_GOAL = parse_term (Printf.sprintf
  "!pc stk buf n key counter nonce mf i.
     %s /\\ 64 * i + 64 < n
     ==> ensures aarch32 (%s) (%s) (%s)"
  CHACHA_BLOCK_HYPS (chacha_block "i") (chacha_block "(i + 1)") CHACHA_BLOCK_FRAME);;

(* Block i's state, its rounds, and its message words, as the output
   lemmas' t, y, and m. *)
let chacha_st = `chacha20_state key (word_add counter (word i)) nonce`;;
let chacha_out_inst =
  let el k t = mk_comb(mk_comb(`EL:num->int32 list->int32`, mk_small_numeral k), t) in
  let mo k = if k = 0 then `64 * i` else mk_binop `(+):num->num->num` `64 * i` (mk_small_numeral(4*k)) in
  [`word_add buf (word(64 * i)):int32`,`a:int32`; `n - 64 * i`,`d:num`] @
  map (fun k -> el k (mk_comb(`chacha20_rounds 10`, chacha_st)), mk_var("y"^string_of_int k, `:int32`)) (0--15) @
  map (fun k -> el k chacha_st, mk_var("t"^string_of_int k, `:int32`)) (0--15) @
  map (fun k -> mk_comb(`word:num->int32`, list_mk_comb(`chacha_bnum`, [`mf:num->byte`; mo k; `4`])),
                mk_var("m"^string_of_int k, `:int32`)) (0--15);;

(* Block i's 64 bytes of message, n - 64 i > 64 or = 64, as 16 words. *)
let CHACHA_MSG_WORDS_TAC =
  FIRST_X_ASSUM(MP_TAC o check (can (term_match []
    `read (memory :> bytes(word_add buf (word(64 * i)),n - 64 * i)) s = x`) o concl)) THEN
  SUBGOAL_THEN `n - 64 * i = 4 * 16 + (n - 64 * i - 64)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_CHACHA_BNUM_SPLIT; READ_CHACHA_BNUM_WORDS] THEN
  CONV_TAC(LAND_CONV(LAND_CONV(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV))) THEN
  REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC;;

let CHACHA_ROUNDS_AT =
  REWRITE_RULE[SOME_FLAGS] (SPECL [`pc:num`; `stk:int32`; chacha_st] CHACHA_ROUNDS);;

let READ_CHACHA_BNUM_64 = CONV_RULE NUM_REDUCE_CONV (SPEC `16` READ_CHACHA_BNUM_WORDS);;

(* The output lemmas' hypotheses for block i's 64 bytes. *)
let CHACHA_OUT_ANTS_TAC =
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    NONOVERLAPPING_TAC; NONOVERLAPPING_TAC];;

(* The goal's bytes(buf,64 i + 64) from those before block i and block i's
   words, each the message word XOR the keystream word. *)
let CHACHA_BLOCK_BYTES_TAC =
  REWRITE_TAC[READ_CHACHA_BNUM_SPLIT; ADD_CLAUSES] THEN ASM_REWRITE_TAC[READ_CHACHA_BNUM_64] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES; GSYM CHACHA_BNUM_XOR; ETA_AX] THEN
  REWRITE_TAC CHACHA_KWORD_SUMS THEN ASM_REWRITE_TAC[WORD_XOR_SYM];;

(* The next block's pointer and counter as the output lemma leaves them. *)
let CHACHA_NEXT_ADDRS = prove
 (`word_add (buf:int32) (word (64 * i + 64)) = word_add (word_add buf (word (64 * i))) (word 64) /\
   word_add (counter:int32) (word (i + 1)) = word_add (word_add counter (word i)) (word 1)`,
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]);;

let CHACHA_STEP = prove
 (CHACHA_STEP_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `aarch32_nowrap (buf:int32) n`) THEN REWRITE_TAC[aarch32_nowrap] THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN CHACHA_MSG_WORDS_TAC THEN
  MP_TAC CHACHA_ROUNDS_AT THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s1" THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS] (INST chacha_out_inst (SPEC_ALL CHACHA_OUT_HI))) THEN
  ANTS_TAC THENL [CHACHA_OUT_ANTS_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s2" THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[ARITH_RULE `64 * (i + 1) = 64 * i + 64`;
              ARITH_RULE `n - (64 * i + 64) = n - 64 * i - 64`; CHACHA_NEXT_ADDRS] THEN
  REWRITE_TAC[CHACHA20_STATE_NEXT] THEN ASM_REWRITE_TAC[] THEN CHACHA_BLOCK_BYTES_TAC);;

(* Out of the loop at 0x3e8, the whole buffer encrypted. *)
let CHACHA_DONE = "\\s. read PC s = word(pc + 0x3e8) /\\ read SP s = stk /\\
       read (memory :> bytes(buf,n)) s =
       chacha_bnum (\\j. word_xor ((mf:num->byte) j) (chacha20_kbyte key counter nonce j)) 0 n";;

let CHACHA_LAST_GOAL = parse_term (Printf.sprintf
  "!pc stk buf n key counter nonce mf i.
     %s /\\ 64 * i < n /\\ n <= 64 * i + 64
     ==> ensures aarch32 (%s) (%s) (%s)"
  CHACHA_BLOCK_HYPS (chacha_block "i") CHACHA_DONE CHACHA_BLOCK_FRAME);;

(* The last block: fewer than 64 bytes, or 64. *)
let CHACHA_BYTES_AT =
  INST [`word_add buf (word(64 * i)):int32`,`a:int32`; `n - 64 * i`,`r:num`; `64 * i`,`p:num`;
        `chacha20_kbyte key counter nonce`,`kf:num->byte`] (SPEC_ALL CHACHA_BYTES);;

let CHACHA_LAST = prove
 (CHACHA_LAST_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `aarch32_nowrap (buf:int32) n`) THEN REWRITE_TAC[aarch32_nowrap] THEN DISCH_TAC THEN
  ASM_CASES_TAC `n < 64 * i + 64` THENL
   [(* Fewer than 64 bytes: the block to the stack, then the bytes. *)
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC CHACHA_ROUNDS_AT THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s1" THEN
    MP_TAC(REWRITE_RULE[SOME_FLAGS] (INST chacha_out_inst (SPEC_ALL CHACHA_OUT_LO))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s2" THEN
    SUBGOAL_THEN `read (memory :> bytes(stk,64)) s2 =
                  chacha_bnum (chacha20_kbyte key counter nonce) (64 * i) 64` ASSUME_TAC THENL
     [REWRITE_TAC[READ_CHACHA_BNUM_64] THEN
      CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) THEN
      REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN REWRITE_TAC CHACHA_KWORD_SUMS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC CHACHA_BYTES_AT THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THENL
       [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC;
        NONOVERLAPPING_TAC; NONOVERLAPPING_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s3" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `n = 64 * i + (n - 64 * i)`
     (fun th -> GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[READ_CHACHA_BNUM_SPLIT; ADD_CLAUSES] THEN ASM_REWRITE_TAC[];
    (* A whole block. *)
    ENSURES_INIT_TAC "s0" THEN CHACHA_MSG_WORDS_TAC THEN
    MP_TAC CHACHA_ROUNDS_AT THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s1" THEN
    MP_TAC(REWRITE_RULE[SOME_FLAGS] (INST chacha_out_inst (SPEC_ALL CHACHA_OUT_EQ))) THEN
    ANTS_TAC THENL [CHACHA_OUT_ANTS_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s2" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `n = 64 * i + 64`
     (fun th -> GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    CHACHA_BLOCK_BYTES_TAC]);;

(* The loop, from block i to the end, by induction on the blocks after i. *)
let CHACHA_LOOP_GOAL = parse_term (Printf.sprintf
  "!k pc stk buf n key counter nonce mf i.
     %s /\\ 64 * i < n /\\ n <= 64 * (i + k + 1)
     ==> ensures aarch32 (%s) (%s) (%s)"
  CHACHA_BLOCK_HYPS (chacha_block "i") CHACHA_DONE CHACHA_BLOCK_FRAME);;

let CHACHA_LOOP = prove
 (CHACHA_LOOP_GOAL,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n <= 64 * i + 64` THEN
  TRY(MATCH_MP_TAC CHACHA_LAST THEN ASM_REWRITE_TAC[] THEN NO_TAC) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC (parse_term (chacha_block "(i + 1)")) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;
    MATCH_MP_TAC CHACHA_STEP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
(* ------------------------------------------------------------------------- *)
(* The inputs: byte lists in memory as chacha_bnum, and the constants.       *)
(* ------------------------------------------------------------------------- *)

let CHACHA_BNUM_LIST = prove
 (`!l f p. (!i. i < LENGTH l ==> f(p + i) = EL i l)
           ==> chacha_bnum f p (LENGTH l) = num_of_bytelist l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; chacha_bnum; num_of_bytelist] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_0; ADD_CLAUSES; EL; HD] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
  ASM_REWRITE_TAC[LT_SUC; EL; TL; ARITH_RULE `(p + 1) + i = p + SUC i`]);;

let EL_SUB_LIST_CHACHA = prove
 (`!(l:A list) p k i. i < k /\ p + k <= LENGTH l ==> EL i (SUB_LIST(p,k) l) = EL (p + i) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH] THENL [ARITH_TAC; ALL_TAC] THEN
  INDUCT_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[LT] THEN INDUCT_TAC THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; EL; HD; TL] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `k:num`; `i:num`]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; EL; TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let CHACHA_BNUM_SUB_LIST = prove
 (`!l p k. p + k <= LENGTH l
           ==> num_of_bytelist(SUB_LIST(p,k) l) = chacha_bnum (\i. EL i l) p k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`SUB_LIST(p,k) (l:byte list)`; `\i. EL i (l:byte list)`; `p:num`]
         CHACHA_BNUM_LIST) THEN
  REWRITE_TAC[LENGTH_SUB_LIST] THEN
  SUBGOAL_THEN `MIN k (LENGTH(l:byte list) - p) = k` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC EL_SUB_LIST_CHACHA THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let CHACHA_BNUM_BYTELIST = prove
 (`!l. num_of_bytelist l = chacha_bnum (\i. EL i l) 0 (LENGTH l)`,
  GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CHACHA_BNUM_LIST THEN
  REWRITE_TAC[ADD_CLAUSES]);;

(* RFC 8439's initial state with the key and nonce words as chacha_bnum. *)
let CHACHA20_STATE_BNUM =
  let th = SPEC_ALL CHACHA20_STATE_EXPLICIT in
  let pat = `num_of_bytelist(SUB_LIST(p,4) (l:byte list))` in
  let subs = map (fun t -> let i = term_match [] pat t in
                    instantiate i `chacha_bnum (\i. EL i (l:byte list)) p 4`, t)
                 (find_terms (can (term_match [] pat)) (rand(concl th))) in
  let tm = mk_imp(`LENGTH(key:byte list) = 32 /\ LENGTH(nonce:byte list) = 12`,
                  mk_eq(lhs(concl th), subst subs (rand(concl th)))) in
  prove(list_mk_forall(frees tm, tm),
    REPEAT STRIP_TAC THEN REWRITE_TAC[CHACHA20_STATE_EXPLICIT] THEN
    ASM_SIMP_TAC[CHACHA_BNUM_SUB_LIST; ARITH]);;

(* The 4 m bytes at an address in the assumptions as m words. *)
let CHACHA_WORDS_TAC t m =
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] t) o concl)) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE (mk_eq(mk_small_numeral(4*m), mk_binop `( * ):num->num->num` `4` (mk_small_numeral m)))] THEN
  REWRITE_TAC[READ_CHACHA_BNUM_WORDS] THEN
  CONV_TAC(LAND_CONV(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV)) THEN
  REWRITE_TAC[WORD_ADD_0; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN STRIP_TAC;;

(* The inputs' lengths into their reads, keeping the lengths themselves. *)
let CHACHA_LEN_TAC =
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && can (term_match [] `LENGTH(l:A list)`) (lhs(concl th)) then th
    else REWRITE_RULE[ASSUME `LENGTH(key:byte list) = 32`; ASSUME `LENGTH(nonce:byte list) = 12`;
                      ASSUME `LENGTH(msg:byte list) = n`] th);;

(* A conversion on an ensures theorem's precondition. *)
let CHACHA_PRE_CONV conv = RAND_CONV(RATOR_CONV(RATOR_CONV(RAND_CONV conv)));;

(* The constants' words, .Lchacha_sigma, which the code reads at pc. *)
let CHACHA_READ_BYTELIST_EQ_BYTES = prove
 (`!(x:int32) l k (s:aarch32state).
        read (memory :> bytelist(x,k)) s = l <=>
        LENGTH l = k /\
        read (memory :> bytes(x,k)) s = num_of_bytelist l`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
  MESON_TAC[NUM_OF_BYTELIST_OF_NUM_EQ; BYTELIST_OF_NUM_OF_BYTELIST;
            READ_BYTES_BOUND_ALT; LENGTH_BYTELIST_OF_NUM]);;

let CHACHA_LOADED_BYTES32 = prove
 (`!(s:aarch32state) (a:int32) b0 b1 b2 b3.
     bytes_loaded s a [b0;b1;b2;b3]
     ==> read (memory :> bytes32 a) s = word(num_of_bytelist [b0;b1;b2;b3])`,
  REWRITE_TAC[bytes_loaded; CHACHA_READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[bytes32; asword; READ_COMPONENT_COMPOSE; through; read] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN SIMP_TAC[]);;

(* `aligned_bytes_loaded s (word pc) chacha_armv4_mc ==>
    read (memory :> bytes32 (word_add (word pc) (word off))) s = word v`,
   the address as LDM forms it. *)
let CHACHA_READ_RULE off =
  let th = SPECL [`s:aarch32state`; `word pc:int32`; `chacha_armv4_mc`;
                  mk_small_numeral off; `4`] aligned_bytes_loaded_sub_list in
  let th = CONV_RULE (LAND_CONV (RAND_CONV DIVIDES_CONV) THENC
             RAND_CONV (RAND_CONV (REWRITE_CONV[chacha_armv4_mc] THENC SUB_LIST_CONV) THENC
                        REWR_CONV aligned_bytes_loaded)) th in
  let th = MATCH_MP CHACHA_LOADED_BYTES32 (CONJUNCT2 (UNDISCH (REWRITE_RULE[] th))) in
  let th = CONV_RULE (RAND_CONV (RAND_CONV (REWRITE_CONV[num_of_bytelist] THENC
                                            DEPTH_CONV WORD_NUM_RED_CONV THENC
                                            NUM_REDUCE_CONV))) th in
  GEN_ALL (DISCH_ALL th);;

let CHACHA_SIGMA = map (REWRITE_RULE[WORD_ADD_0] o CHACHA_READ_RULE) [0; 4; 8; 12];;

(* ------------------------------------------------------------------------- *)
(* The whole integer routine, as rind calls it: in place, on a nonempty      *)
(* buffer.                                                                   *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_CTR32_NOHW_SUBROUTINE_GOAL =
 `!buf n keyp cnp key counter nonce msg pc stackpointer returnaddress.
   0 < n /\ n < 2 EXP 32 /\ aarch32_nowrap buf n /\ aarch32_nowrap (word pc:int32) 0xc9c /\
   aligned 4 keyp /\ aarch32_nowrap keyp 32 /\ aligned 4 cnp /\ aarch32_nowrap cnp 16 /\
   aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
   aarch32_nowrap (word_sub stackpointer (word 176)) 176 /\
   ALL (nonoverlapping (word_sub stackpointer (word 176),176))
       [(word pc,0xc9c); (buf,n); (keyp,32); (cnp,16)] /\
   nonoverlapping (buf,n) (word pc,0xc9c)
   ==> ensures aarch32
        (\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\
             read PC s = word(pc + 0x20) /\ read SP s = stackpointer /\
             read LR s = returnaddress /\
             C_ARGUMENTS [buf; buf; word n; keyp] s /\
             read (memory :> bytes32 stackpointer) s = cnp /\
             read (memory :> bytelist(keyp,32)) s = key /\
             read (memory :> bytes32 cnp) s = counter /\
             read (memory :> bytelist(word_add cnp (word 4),12)) s = nonce /\
             read (memory :> bytelist(buf,n)) s = msg)
        (\s. read PC s = returnaddress /\
             read (memory :> bytelist(buf,n)) s = chacha20_encrypt key counter nonce msg)
        (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(buf,n);
                    memory :> bytes(word_sub stackpointer (word 176),176)])`;;

(* The loop from block 0, with the key and nonce as their words. *)
let READ_MEMORY_BYTES_0 = prove
 (`!(a:int32) s. read (memory :> bytes(a,0)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;

let CHACHA_LOOP_0 =
  REWRITE_RULE[SUB_0; WORD_ADD_0; ADD_CLAUSES; MULT_CLAUSES; READ_MEMORY_BYTES_0;
               CONJUNCT1 chacha_bnum]
   (BETA_RULE(INST [`n:num`,`k:num`; `\i. EL i (msg:byte list)`,`mf:num->byte`; `0`,`i:num`]
                   (SPEC_ALL CHACHA_LOOP)));;

(* The prologue saves R0-R2 and R4-R11 and LR below the caller's stack
   pointer, then builds the input state's copy and the loop's places below
   them; the epilogue pops R4-R11 and returns through the saved LR. The
   constants are read after the stores, whose nonoverlapping with them the
   step cannot show for their pc-relative addresses. *)
let CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT = prove
 (CHACHA20_CTR32_NOHW_SUBROUTINE_GOAL,
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN SPEC_TAC(`stackpointer:int32`,`stackpointer:int32`) THEN
  WORD_FORALL_OFFSET_TAC 176 THEN X_GEN_TAC `stk:int32` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV)) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
    [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `R11`] THEN
  REWRITE_TAC[CHACHA_READ_BYTELIST_EQ_BYTES; CHACHA_BNUM_BYTELIST] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ENSURES_INIT_TAC "s0" THEN CHACHA_LEN_TAC THEN
  CHACHA_WORDS_TAC `read (memory :> bytes (keyp,32)) s0 = x` 8 THEN
  CHACHA_WORDS_TAC `read (memory :> bytes (word_add cnp (word 4),12)) s0 = x` 3 THEN
  (* The prologue, to block 0's head. *)
  AARCH32_STEPS_TAC CHACHA_EXEC (1--7) THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) CHACHA_SIGMA THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (8--20) THEN
  (* The loop. *)
  MP_TAC(CONV_RULE(CHACHA_PRE_CONV(
    REWRITE_CONV[MP (SPEC_ALL CHACHA20_STATE_BNUM)
                    (CONJ (ASSUME `LENGTH(key:byte list) = 32`) (ASSUME `LENGTH(nonce:byte list) = 12`))] THENC
    DEPTH_CONV EL_CONV)) CHACHA_LOOP_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN TRY NONOVERLAPPING_TAC THEN
    UNDISCH_TAC `aarch32_nowrap (stk:int32) 176` THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s21" THEN
  (* The epilogue, and RFC 8439's encryption byte by byte. *)
  AARCH32_STEPS_TAC CHACHA_EXEC (22--23) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `LENGTH (chacha20_encrypt key counter nonce msg) = n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[chacha20_encrypt; LENGTH_MAP2_LE]; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC CHACHA_BNUM_EQ THEN REWRITE_TAC[ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CHACHA20_ENCRYPT_BYTE]);;
