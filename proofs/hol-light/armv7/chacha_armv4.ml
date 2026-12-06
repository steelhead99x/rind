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

   CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT covers nonempty buffers and
   CHACHA20_CTR32_NEON_SUBROUTINE_CORRECT covers buffers of at least 192
   bytes, as rind's chacha20_ctr32 calls them. Each routine encrypts in
   place according to s2n-bignum's RFC 8439 spec, chacha20_encrypt, under
   the key, wrapping 32-bit block counter and nonce. *)

needs "aarch32/proofs/base.ml";;
needs "aarch32/proofs/consttime.ml";;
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
   0x400, the entry in CHACHA20_CTR32_NEON_SUBROUTINE_CORRECT. *)
let () =
  let offset =
    int_of_string (String.trim (Bytes.to_string
                                 (load_file "armv7/chacha_armv4.offset"))) in
  if offset <> 0x400 then
    failwith ("chacha_armv4: ChaCha20_ctr32_neon is at " ^
              string_of_int offset ^ ", not 0x400");;

(* ------------------------------------------------------------------------- *)
(* The double-round and byte-loop traces of both routines.                   *)
(* ------------------------------------------------------------------------- *)

(* Both round bodies spill the same integer registers into the same stack
   slots. The interleaved NEON operations introduce no additional events.
   The model prepends events, so the last load is first in this list. *)
let chacha_round_events = new_definition
 `chacha_round_events (stk:int32) =
   [EventLoad (word_add stk (word 100),4); EventStore (word_add stk (word 108),4);
    EventLoad (word_add stk (word 96),4);  EventStore (word_add stk (word 104),4);
    EventLoad (word_add stk (word 116),4); EventStore (word_add stk (word 124),4);
    EventLoad (word_add stk (word 108),4); EventStore (word_add stk (word 100),4);
    EventLoad (word_add stk (word 104),4); EventStore (word_add stk (word 96),4);
    EventLoad (word_add stk (word 124),4); EventStore (word_add stk (word 116),4)]`;;

let CHACHA_ROUND_INBOUNDS = prove
 (`!stk. memaccess_inbounds (chacha_round_events stk)
            [word_add stk (word 96),32] [word_add stk (word 96),32]`,
  GEN_TAC THEN REWRITE_TAC[chacha_round_events] THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

(* Stop before BNE so each iteration can select its public successor. Only
   the loop counter, its zero flag, and SP need values at this cut point. *)
let chacha_round_safe entry branch simd =
  let frame = if simd then
    "MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7;
                Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,," else "" in
  prove(parse_term (Printf.sprintf
   "!e pc stk k.
    aligned 4 (stk:int32) /\\
    nonoverlapping (word_add stk (word 96),32) (word pc:int32,0xc9c)
    ==> ensures aarch32
     (\\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\\
          read PC s = word(pc + %d) /\\ read SP s = stk /\\
          read R11 s = k /\\ read events s = e)
     (\\s. read PC s = word(pc + %d) /\\ read SP s = stk /\\
          read R11 s = word_sub k (word 1) /\\
          (read ZF s <=> word_sub k (word 1) = word 0) /\\
          read events s = APPEND (chacha_round_events stk) e)
     (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
      %s MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(word_add stk (word 96),32)] ,,
      MAYCHANGE [events])" entry branch frame),
    REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC CHACHA_EXEC (1--((branch - entry) / 4)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_EQ_0; chacha_round_events; APPEND]);;

let CHACHA_NOHW_ROUND_SAFE = chacha_round_safe 0x90 0x244 false;;
let CHACHA_NEON_ROUND_SAFE = chacha_round_safe 0x4d0 0x834 true;;

let CHACHA_LOOP_DECREMENT = prove
 (`!r i. i < r ==> word_sub (word(r-i)) (word 1):int32 = word(r-(i+1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_RULE
    `word_sub (word x) (word 1):int32 = word y <=> word x:int32 = word(y+1)`] THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let CHACHA_REWRITE_ZF_TAC ths =
  RULE_ASSUM_TAC(fun th ->
    if can (term_match [] `read ZF s <=> b`) (concl th)
    then REWRITE_RULE ths th else th);;

(* Nine taken back edges, then the fall-through on the tenth double round. *)
let chacha_rounds_events = new_definition
 `chacha_rounds_events count (head:int32) branch exit stk =
    ENUMERATEL count (\i. CONS (EventJump (branch,if i + 1 < 10 then head else exit))
                                (chacha_round_events stk))`;;

let CHACHA_ROUNDS_INBOUNDS = prove
 (`!count head branch exit stk.
    memaccess_inbounds (chacha_rounds_events count head branch exit stk)
                       [word_add stk (word 96),32] [word_add stk (word 96),32]`,
  REWRITE_TAC[chacha_rounds_events] THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[ENUMERATEL; MEMACCESS_INBOUNDS_APPEND] THENL
   [DISCHARGE_MEMACCESS_INBOUNDS_TAC;
    ONCE_REWRITE_TAC[MEMACCESS_INBOUNDS_CONS] THEN
    REWRITE_TAC[CHACHA_ROUND_INBOUNDS] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let chacha_rounds_safe entry branch round =
  let pc_at off = parse_term (Printf.sprintf "pc + %d" off) in
  let head,edge,exit = pc_at entry,pc_at branch,pc_at (branch+4) in
  let trace = list_mk_comb (`chacha_rounds_events`,
    [`i:num`; mk_icomb(`word:num->int32`,head); mk_icomb(`word:num->int32`,edge);
     mk_icomb(`word:num->int32`,exit); `stk:int32`]) in
  let invariant = mk_abs(`i:num`,vsubst [trace,`tr:aarch32_uarch_event list`]
   `\s. read SP s = stk /\ read R11 s = word(10 - i) /\
        read events s = APPEND tr e`) in
  let _,body = strip_forall(concl round) in
  let hyps,ens = dest_imp body in
  let op,args = strip_comb ens in
  let pre = vsubst [`word 10:int32`,`k:int32`] (el 1 args) in
  let post = vsubst [exit,`dest:num`; vsubst [`10`,`i:num`] trace,`tr:aarch32_uarch_event list`]
    `\s. read PC s = word dest /\ read SP s = stk /\ read events s = APPEND tr e` in
  let goal = mk_imp(hyps,list_mk_comb(op,[hd args; pre; post; last args])) in
  prove(list_mk_forall([`e:aarch32_uarch_event list`; `pc:num`; `stk:int32`],goal),
    REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
    ENSURES_WHILE_UP2_TAC `10` head exit invariant THEN
    REWRITE_TAC[ARITH; chacha_rounds_events; CONJUNCT1 ENUMERATEL; APPEND] THEN
    REPEAT CONJ_TAC THENL
     [ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[fst CHACHA_EXEC] THEN ENSURES_INIT_TAC "s0" THEN
      MP_TAC(SPECL [`read events s0`; `pc:num`; `stk:int32`; `word(10-i):int32`] round) THEN
      ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s1" THEN
      SUBGOAL_THEN `word_sub (word(10-i)) (word 1):int32 = word(10-(i+1))`
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
       [ASM_SIMP_TAC[CHACHA_LOOP_DECREMENT]; ALL_TAC] THEN
      SUBGOAL_THEN `word(10-(i+1)):int32 = word 0 <=> ~(i+1 < 10)`
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
       [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_32] THEN
        SIMP_TAC[MOD_LT; ARITH_RULE `10-(i+1) < 2 EXP 32`] THEN ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `i + 1 < 10` THEN
      FIRST_ASSUM(fun th -> CHACHA_REWRITE_ZF_TAC [th]) THEN
      AARCH32_STEPS_TAC CHACHA_EXEC [2] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[ENUMERATEL_ADD1; APPEND; GSYM APPEND_ASSOC];
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let CHACHA_NOHW_ROUNDS_SAFE = chacha_rounds_safe 0x90 0x244 CHACHA_NOHW_ROUND_SAFE;;
let CHACHA_NEON_ROUNDS_SAFE = chacha_rounds_safe 0x4d0 0x834 CHACHA_NEON_ROUND_SAFE;;

(* The two byte tails differ only in their registers and code addresses.
   Both read one byte each from the stack and the in-place buffer, write
   the latter, and take the back edge exactly while bytes remain. *)
let chacha_tail_events = new_definition
 `chacha_tail_events count r (head:int32) branch exit a stk =
    ENUMERATEL count
     (\i. [EventJump (branch,if i + 1 < r then head else exit);
           EventStore (word_add a (word i),1);
           EventLoad (word_add a (word i),1);
           EventLoad (word_add stk (word i),1)])`;;

let CHACHA_TAIL_INBOUNDS = prove
 (`!i r head branch exit a stk. i <= r ==>
     memaccess_inbounds (chacha_tail_events i r head branch exit a stk)
                        [(a,r); (stk,r)] [(a,r)]`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[chacha_tail_events; ENUMERATEL; MEMACCESS_INBOUNDS_APPEND] THENL
   [DISCHARGE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`r:num`; `head:int32`; `branch:int32`;
                                   `exit:int32`; `a:int32`; `stk:int32`]) THEN
    ASM_SIMP_TAC[chacha_tail_events; ARITH_RULE `SUC i <= r ==> i <= r`] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let chacha_tail_safe entry scratch count =
  let pc_at off = parse_term (Printf.sprintf "pc + %d" off) in
  let head,edge,exit = pc_at entry,pc_at (entry+20),pc_at (entry+24) in
  let trace = list_mk_comb (`chacha_tail_events`,
    [`i:num`; `r:num`; mk_icomb(`word:num->int32`,head); mk_icomb(`word:num->int32`,edge);
     mk_icomb(`word:num->int32`,exit); `a:int32`; `stk:int32`]) in
  let inv = vsubst [trace,`tr:aarch32_uarch_event list`; scratch,`p:(aarch32state,int32)component`;
                    count,`c:(aarch32state,int32)component`]
    `\s. read p s = word_add (stk:int32) (word i) /\ read R12 s = word_add a (word i) /\
         read LR s = word_add a (word i) /\ read c s = (word(r-i):int32) /\
         read events s = APPEND tr e` in
  let goal = vsubst [head,`head:num`; exit,`exit:num`; vsubst [`r:num`,`i:num`] trace,`tr:aarch32_uarch_event list`;
                     scratch,`p:(aarch32state,int32)component`; count,`c:(aarch32state,int32)component`]
   `0 < r /\ r < 64 /\ nonoverlapping (a,r) (word pc:int32,0xc9c)
    ==> ensures aarch32
         (\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\ read PC s = word head /\
              read p s = (stk:int32) /\ read R12 s = a /\ read LR s = a /\
              read c s = (word r:int32) /\ read events s = e)
         (\s. read PC s = word exit /\ read events s = APPEND tr e)
         (MAYCHANGE [PC; R8; R9; R10; R11; R12; LR] ,, MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes(a,r)] ,, MAYCHANGE [events])` in
  prove(list_mk_forall([`e:aarch32_uarch_event list`; `pc:num`; `stk:int32`; `a:int32`; `r:num`],goal),
    REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
    ENSURES_WHILE_UP2_TAC `r:num` head exit (mk_abs(`i:num`,inv)) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < r ==> ~(r = 0)`; SUB_0; WORD_ADD_0;
                 chacha_tail_events; CONJUNCT1 ENUMERATEL; APPEND] THEN
    REPEAT CONJ_TAC THENL
     [ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `nonoverlapping (word_add a (word i):int32,1) (word pc,0xc9c)`
        ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
      AARCH32_STEPS_TAC CHACHA_EXEC (1--5) THEN
      SUBGOAL_THEN `word_sub (word(r-i)) (word 1):int32 = word(r-(i+1))`
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
       [ASM_SIMP_TAC[CHACHA_LOOP_DECREMENT]; ALL_TAC] THEN
      VAL_INT32_TAC `r-(i+1)` THEN
      ASM_CASES_TAC `i+1 < r` THENL
       [SUBGOAL_THEN `~(r-(i+1) = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC];
        SUBGOAL_THEN `r-(i+1) = 0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]] THEN
      FIRST_ASSUM(fun th -> CHACHA_REWRITE_ZF_TAC
        [ASSUME `val(word(r-(i+1)):int32) = r-(i+1)`; th]) THEN
      AARCH32_STEPS_TAC CHACHA_EXEC [6] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[ENUMERATEL_ADD1; APPEND; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD];
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let CHACHA_NOHW_TAIL_SAFE = chacha_tail_safe 0x3d0 `R9` `R8`;;
let CHACHA_NEON_TAIL_SAFE = chacha_tail_safe 0xc74 `R10` `R11`;;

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

(* A skipped load still contributes an event at its effective address. Its
   zero-length range is contained even when the address is below the frame. *)
let CHACHA_INBOUNDS_TAC =
  REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
  (DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC ORELSE
   (REWRITE_TAC[memaccess_inbounds_def; ALL; EX; CONTAINED_MODULO_TRIVIAL] THEN
    REPEAT CONJ_TAC THEN
    REPEAT ((DISJ1_TAC THEN CONTAINED_TAC) ORELSE DISJ2_TAC ORELSE CONTAINED_TAC)));;

(* A full block either returns to the round loop with updated pointers or
   finishes. A short block materializes the keystream on the stack and
   feeds the two public pointers to the byte loop. *)
let CHACHA_NOHW_OUTPUT_SAFE = prove
 (`!pc stk a d.
    aligned 4 stk /\ aarch32_nowrap stk 140 /\ 0 < d /\ d < 2 EXP 32 /\
    aarch32_nowrap a d /\ nonoverlapping (stk,140) (word pc:int32,0xc9c) /\
    nonoverlapping (a,d) (stk,140) /\ nonoverlapping (a,d) (word pc,0xc9c)
    ==> ?delta. !e. ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\
          read PC s = word(pc + 0x248) /\ read SP s = stk /\
          read (memory :> bytes32 (word_add stk (word 128))) s = a /\
          read (memory :> bytes32 (word_add stk (word 132))) s = a /\
          read (memory :> bytes32 (word_add stk (word 136))) s = word d /\
          read events s = e)
     (\s. read PC s = word(pc + (if 64 < d then 0x90 else 0x3e8)) /\ read SP s = stk /\
          (64 < d ==>
           read R11 s = word 10 /\
           read (memory :> bytes32 (word_add stk (word 128))) s = word_add a (word 64) /\
           read (memory :> bytes32 (word_add stk (word 132))) s = word_add a (word 64) /\
           read (memory :> bytes32 (word_add stk (word 136))) s = word(d-64)) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [(a,d); (stk,140)] [(a,d); (stk,140)])
     (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(a,d); memory :> bytes(stk,140)] ,,
      MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `64 < d` THENL [ALL_TAC; ASM_CASES_TAC `d = 64`] THENL
   [X_META_EXISTS_TAC `more:aarch32_uarch_event list`;
    X_META_EXISTS_TAC `full:aarch32_uarch_event list`;
    X_META_EXISTS_TAC `partial:aarch32_uarch_event list`] THEN
  X_GEN_TAC `e:aarch32_uarch_event list` THEN
  ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (1--7) THENL
   [CHACHA_FLAGS_TAC `d:num` `64` [`64 <= d`; `~(d = 64)`] THEN
    SUBGOAL_THEN `aarch32_nowrap (a:int32) 64` ASSUME_TAC THENL
     [UNDISCH_TAC `aarch32_nowrap (a:int32) d` THEN REWRITE_TAC[aarch32_nowrap] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    AARCH32_STEPS_TAC CHACHA_EXEC (8--105);
    CHACHA_FLAGS_TAC `64` `64` [`64 <= 64`; `64 = 64`] THEN
    AARCH32_STEPS_TAC CHACHA_EXEC (8--95);
    CHACHA_FLAGS_TAC `d:num` `64` [`~(64 <= d)`; `~(d = 64)`] THEN
    AARCH32_STEPS_TAC CHACHA_EXEC (8--98) THEN
    MP_TAC(SPECL [`read events s98`; `pc:num`; `stk:int32`; `a:int32`; `d:num`]
      CHACHA_NOHW_TAIL_SAFE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s99" THEN
    SUBGOAL_THEN `d < 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`d:num`; `d:num`; `word(pc+0x3d0):int32`; `word(pc+0x3e4):int32`;
                  `word(pc+0x3e8):int32`; `a:int32`; `stk:int32`] CHACHA_TAIL_INBOUNDS) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB; LT_IMP_LE] THEN
  (CONJ_TAC THENL [EXISTS_E2_TAC (ref [`pc:num`; `stk:int32`; `a:int32`; `d:num`]); ALL_TAC]) THEN
  CHACHA_INBOUNDS_TAC);;

(* From the round head to the epilogue, removing one full block before
   invoking the induction hypothesis on the remaining suffix. *)
let CHACHA_SUFFIX_NOWRAP = prove
 (`!a d k. aarch32_nowrap a d /\ k < d
          ==> aarch32_nowrap (word_add a (word k)) (d-k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN
  EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let CHACHA_NOHW_LOOP_SAFE = prove
 (`!d pc stk a.
    aligned 4 stk /\ aarch32_nowrap stk 140 /\ 0 < d /\ d < 2 EXP 32 /\
    aarch32_nowrap a d /\ nonoverlapping (stk,140) (word pc:int32,0xc9c) /\
    nonoverlapping (a,d) (stk,140) /\ nonoverlapping (a,d) (word pc,0xc9c)
    ==> ?delta. !e. ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\
          read PC s = word(pc+0x90) /\ read SP s = stk /\ read R11 s = word 10 /\
          read (memory :> bytes32 (word_add stk (word 128))) s = a /\
          read (memory :> bytes32 (word_add stk (word 132))) s = a /\
          read (memory :> bytes32 (word_add stk (word 136))) s = word d /\
          read events s = e)
     (\s. read PC s = word(pc+0x3e8) /\ read SP s = stk /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [(a,d); (stk,140)] [(a,d); (stk,140)])
     (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(a,d); memory :> bytes(stk,140)] ,,
      MAYCHANGE [events])`,
  let rounds = `chacha_rounds_events 10 (word(pc+0x90)) (word(pc+0x244)) (word(pc+0x248)) stk` in
  let output = `output:aarch32_uarch_event list` in
  let first = list_mk_icomb "APPEND" [output;rounds] in
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `stk:int32`; `a:int32`; `d:num`] CHACHA_NOHW_OUTPUT_SAFE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN output (LABEL_TAC "output")) THEN
  ASM_CASES_TAC `64 < d` THENL
   [USE_THEN "ih" (MP_TAC o SPEC `d-64`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(MP_TAC o SPECL
      [`pc:num`; `stk:int32`; `word_add a (word 64):int32`])] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
      TRY NONOVERLAPPING_TAC THEN
      MATCH_MP_TAC CHACHA_SUFFIX_NOWRAP THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `suffix:aarch32_uarch_event list` (LABEL_TAC "suffix"))] THEN
    EXISTS_TAC(list_mk_icomb "APPEND" [`suffix:aarch32_uarch_event list`;first]);
    EXISTS_TAC first] THEN
  X_GEN_TAC `e:aarch32_uarch_event list` THEN REWRITE_TAC[SOME_FLAGS; fst CHACHA_EXEC] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`e:aarch32_uarch_event list`; `pc:num`; `stk:int32`] CHACHA_NOHW_ROUNDS_SAFE) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC]) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s1" THEN
  REMOVE_THEN "output" (MP_TAC o SPEC `read events s1`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s2" THENL
   [REMOVE_THEN "suffix" (MP_TAC o SPEC `read events s2`) THEN
    ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s3";
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC; MEMACCESS_INBOUNDS_APPEND] THEN
  MP_TAC(SPECL [`10`; `word(pc+0x90):int32`; `word(pc+0x244):int32`;
                `word(pc+0x248):int32`; `stk:int32`] CHACHA_ROUNDS_INBOUNDS) THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

(* At the NEON output, the public length chooses zero to four complete
   blocks, followed, for a partial block, by the byte loop. *)
let CHACHA_NEON_OUTPUT_SAFE = prove
 (`!pc stk a d.
    aligned 4 stk /\ aarch32_nowrap stk 140 /\ 0 < d /\ d < 2 EXP 32 /\
    aarch32_nowrap a d /\ nonoverlapping (stk,140) (word pc:int32,0xc9c) /\
    nonoverlapping (a,d) (stk,140) /\ nonoverlapping (a,d) (word pc,0xc9c)
    ==> ?delta. !e. ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\ read PC s = word(pc+0x838) /\
          read SP s = stk /\
          read (memory :> bytes32 (word_add stk (word 128))) s = a /\
          read (memory :> bytes32 (word_add stk (word 132))) s = a /\
          read (memory :> bytes32 (word_add stk (word 136))) s = word d /\ read events s = e)
     (\s. read PC s = word(pc + (if 256 < d then 0x470 else 0xc8c)) /\ read SP s = stk /\
          (256 < d ==> read R11 s = word(d-256) /\ read R12 s = word_add a (word 256) /\
                       read LR s = word_add a (word 256)) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [(a,d); (stk,140)] [(a,d); (stk,140)])
     (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(a,d); memory :> bytes(stk,140)] ,,
      MAYCHANGE [events])`,
  let at = mk_small_numeral in
  let steps p q = AARCH32_STEPS_TAC CHACHA_EXEC ((p / 4)--(q / 4)) in
  let bounds k partial =
    if partial then
      if k = 256 then `256 < d`
      else vsubst [at k,`lo:num`; at(k+64),`hi:num`] `lo < d /\ d < hi`
    else mk_eq(`d:num`,at k) in
  let sizes = [0,true; 64,false; 64,true; 128,false; 128,true;
               192,false; 192,true; 256,false; 256,true] in
  let path (k,partial) =
    let cmp c =
      let ge = vsubst [at c,`c:num`] `c <= d` and eq = mk_eq(`d:num`,at c) in
      CHACHA_FLAGS_TAC `d:num` (at c)
        [(if k >= c then ge else mk_neg ge); (if k = c && not partial then eq else mk_neg eq)] in
    let byte_tail last =
      let len = if k = 0 then `d:num` else vsubst [at k,`k:num`] `d-k:num` in
      let buf = if k = 0 then `a:int32` else vsubst [at k,`k:num`] `word_add a (word k):int32` in
      let pos = parse_term(Printf.sprintf "read events s%d" (last/4)) in
      MP_TAC(SPECL [pos; `pc:num`; `stk:int32`; buf; len] CHACHA_NEON_TAIL_SAFE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN NONOVERLAPPING_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[SOME_FLAGS; WORD_SUB] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s1000" THEN
      MP_TAC(SPECL [len;len; `word(pc+0xc74):int32`; `word(pc+0xc88):int32`;
                    `word(pc+0xc8c):int32`; buf; `stk:int32`] CHACHA_TAIL_INBOUNDS) THEN
      REWRITE_TAC[LE_REFL] THEN DISCH_TAC in
    let tail_path =
      if k = 256 then steps 0x8ac 0xa68 THEN (if partial then ALL_TAC else steps 0xa6c 0xa6c)
      else
        let rec select = function
          | [] -> steps 0xad8 0xae8 THEN byte_tail 0xae8
          | (c,test,first,beq,last)::cs ->
              steps test test THEN cmp c THEN steps (test+4) (test+4) THEN
              (if c > k then select cs
               else steps first beq THEN
                    (if partial then steps (beq+4) last THEN byte_tail last else ALL_TAC)) in
        select [192,0xac0,0xb90,0xbf0,0xc70; 128,0xac8,0xb30,0xb70,0xb88;
                64,0xad0,0xaf0,0xb10,0xb28] in
    X_META_EXISTS_TAC (genvar `:aarch32_uarch_event list`) THEN GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN steps 0x838 0x8a4 THEN cmp 256 THEN steps 0x8a8 0x8a8 THEN
    (if 0 < k then SUBGOAL_THEN (vsubst [at k,`k:num`] `k <= d`) ASSUME_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] else ALL_TAC) THEN
    tail_path THEN ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN (if k = 256 && partial then `256 < d` else `~(256 < d)`) ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[WORD_SUB; LT_IMP_LE] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_E2_TAC(ref [`pc:num`; `stk:int32`; `a:int32`; `d:num`]);
      CHACHA_INBOUNDS_TAC] in
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (list_mk_disj (map (fun (k,p) -> bounds k p) sizes))
    (REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THENL
   (ASM_ARITH_TAC :: map path sizes));;

(* The back edge reloads the integer state and either prepares the next
   four-block batch or takes the handoff with its three public registers
   still holding the new length and pointers. *)
let CHACHA_NEON_OUTER_SAFE = prove
 (`!pc stk a d. aligned 4 stk /\ aarch32_nowrap stk 140 /\ d < 2 EXP 32 /\
    nonoverlapping (stk,140) (word pc:int32,0xc9c) ==>
    ?delta. !e. ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\ read PC s = word(pc+0x470) /\
          read SP s = stk /\ read R11 s = word d /\ read R12 s = a /\ read LR s = a /\
          read events s = e)
     (\s. read PC s = word(pc + (if d <= 128 then 0xa70 else 0x4d0)) /\ read SP s = stk /\
          (if d <= 128 then read R11 s = word d /\ read R12 s = a /\ read LR s = a
           else read R11 s = word 10 /\
                read (memory :> bytes32 (word_add stk (word 128))) s = a /\
                read (memory :> bytes32 (word_add stk (word 132))) s = a /\
                read (memory :> bytes32 (word_add stk (word 136))) s = word d) /\
          read events s = APPEND delta e /\ memaccess_inbounds delta [(stk,140)] [(stk,140)])
     (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(stk,140)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `128 < d` THENL [ALL_TAC; ASM_CASES_TAC `d = 128`] THENL
   [X_META_EXISTS_TAC `next:aarch32_uarch_event list`;
    X_META_EXISTS_TAC `equal:aarch32_uarch_event list`;
    X_META_EXISTS_TAC `handoff:aarch32_uarch_event list`] THEN
  X_GEN_TAC `e:aarch32_uarch_event list` THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC CHACHA_EXEC [1;2] THENL
   [CHACHA_FLAGS_TAC `d:num` `128` [`128 <= d`; `~(d = 128)`] THEN
    AARCH32_STEPS_TAC CHACHA_EXEC (3--22);
    CHACHA_FLAGS_TAC `d:num` `128` [`128 <= d`; `d = 128`] THEN AARCH32_STEPS_TAC CHACHA_EXEC [3];
    CHACHA_FLAGS_TAC `d:num` `128` [`~(128 <= d)`; `~(d = 128)`] THEN AARCH32_STEPS_TAC CHACHA_EXEC [3]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN
  (CONJ_TAC THENL
    [EXISTS_E2_TAC(ref [`pc:num`; `stk:int32`; `a:int32`; `d:num`]);
     DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

(* A nonzero remainder here means the back edge chose the integer loop.
   Quantifying it before the machine state makes the choice public too. *)
let CHACHA_NEON_LOOP_SAFE = prove
 (`!d pc stk a.
    aligned 4 stk /\ aarch32_nowrap stk 140 /\ 0 < d /\ d < 2 EXP 32 /\
    aarch32_nowrap a d /\ nonoverlapping (stk,140) (word pc:int32,0xc9c) /\
    nonoverlapping (a,d) (stk,140) /\ nonoverlapping (a,d) (word pc,0xc9c)
    ==> ?rest delta. rest <= d /\ rest <= 128 /\ !e. ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\ read PC s = word(pc+0x4d0) /\
          read SP s = stk /\ read R11 s = word 10 /\
          read (memory :> bytes32 (word_add stk (word 128))) s = a /\
          read (memory :> bytes32 (word_add stk (word 132))) s = a /\
          read (memory :> bytes32 (word_add stk (word 136))) s = word d /\ read events s = e)
     (\s. read PC s = word(pc + (if rest = 0 then 0xc8c else 0xa70)) /\ read SP s = stk /\
          (~(rest = 0) ==> read R11 s = word rest /\ read R12 s = word_add a (word(d-rest)) /\
                           read LR s = word_add a (word(d-rest))) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [(a,d); (stk,140)] [(a,d); (stk,140)])
     (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(a,d); memory :> bytes(stk,140)] ,,
      MAYCHANGE [events])`,
  let rounds = `chacha_rounds_events 10 (word(pc+0x4d0)) (word(pc+0x834)) (word(pc+0x838)) stk` in
  let output = `output:aarch32_uarch_event list` and outer = `outer:aarch32_uarch_event list` in
  let suffix = `suffix:aarch32_uarch_event list` in
  let append x y = list_mk_icomb "APPEND" [x;y] in
  let start = append output rounds in
  let enter = append outer start in
  let use label src dst =
    REMOVE_THEN label (MP_TAC o SPEC (parse_term("read events " ^ src))) THEN
    ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC dst in
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `stk:int32`; `a:int32`; `d:num`] CHACHA_NEON_OUTPUT_SAFE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN output (LABEL_TAC "output")) THEN
  ASM_CASES_TAC `256 < d` THENL
   [MP_TAC(SPECL [`pc:num`; `stk:int32`; `word_add a (word 256):int32`; `d-256`] CHACHA_NEON_OUTER_SAFE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN outer (LABEL_TAC "outer")) THEN
    ASM_CASES_TAC `d-256 <= 128` THENL
     [EXISTS_TAC `d-256` THEN EXISTS_TAC enter THEN
      SUBGOAL_THEN `~(d-256=0) /\ d-(d-256)=256` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC];
      USE_THEN "ih" (MP_TAC o SPEC `d-256`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(MP_TAC o SPECL
       [`pc:num`; `stk:int32`; `word_add a (word 256):int32`])] THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
        TRY NONOVERLAPPING_TAC THEN MATCH_MP_TAC CHACHA_SUFFIX_NOWRAP THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `rest:num` (X_CHOOSE_THEN suffix
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "suffix")))))] THEN
      EXISTS_TAC `rest:num` THEN EXISTS_TAC(append suffix enter) THEN
      SUBGOAL_THEN `rest <= d /\ 256 + ((d-256)-rest) = d-rest` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC]];
    EXISTS_TAC `0` THEN EXISTS_TAC start] THEN
  ASM_REWRITE_TAC[LE_0; ARITH_RULE `d-256 <= d`] THEN
  X_GEN_TAC `e:aarch32_uarch_event list` THEN REWRITE_TAC[SOME_FLAGS; fst CHACHA_EXEC] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`e:aarch32_uarch_event list`; `pc:num`; `stk:int32`] CHACHA_NEON_ROUNDS_SAFE) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC]) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s1" THEN
  use "output" "s1" "s2" THENL
   [use "outer" "s2" "s3";
    use "outer" "s2" "s3" THEN use "suffix" "s3" "s4" THEN
    ASM_CASES_TAC `rest=0` THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) THEN
    FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(fun a -> if a = th then a else REWRITE_RULE[th] a));
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC; MEMACCESS_INBOUNDS_APPEND] THEN
  MP_TAC(SPECL [`10`; `word(pc+0x4d0):int32`; `word(pc+0x834):int32`;
                `word(pc+0x838):int32`; `stk:int32`] CHACHA_ROUNDS_INBOUNDS) THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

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
(* Both routines finish a partial block with the same six instructions, in
   different registers. The integer routine first loads its three pointers. *)
let CHACHA_BYTES_LOOP_TAC head branch inv enter =
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `r:num` head branch inv THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    (* Into the loop. *)
    REWRITE_TAC[SUB_0; ADD_CLAUSES; WORD_ADD_0; chacha_bnum; READ_COMPONENT_COMPOSE;
                READ_BYTES_TRIVIAL] THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    ENSURES_INIT_TAC "s0" THEN enter THEN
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
      nonoverlapping (word_add a (word i):int32,1) (stk,64) /\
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
    REWRITE_TAC[SUB_REFL; READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]];;

let CHACHA_BYTES = prove
 (CHACHA_BYTES_GOAL,
  CHACHA_BYTES_LOOP_TAC `pc + 0x3d0` `pc + 0x3e4` CHACHA_BYTES_INV
    (AARCH32_STEPS_TAC CHACHA_EXEC (1--3)));;

let CHACHA_NEON_BYTES = prove
 (`!pc stk a r mf kf p.
    0 < r /\ r < 64 /\ aarch32_nowrap (a:int32) r /\
    nonoverlapping (a,r) (stk:int32,64) /\ nonoverlapping (a,r) (word pc:int32,0xc9c)
    ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\
          read PC s = word(pc + 0xc74) /\ read SP s = stk /\ read R10 s = stk /\
          read R12 s = a /\ read LR s = a /\ read R11 s = word r /\
          read (memory :> bytes(stk,64)) s = chacha_bnum kf p 64 /\
          read (memory :> bytes(a,r)) s = chacha_bnum mf p r)
     (\s. read PC s = word(pc + 0xc8c) /\ read SP s = stk /\
          read (memory :> bytes(a,r)) s = chacha_bnum (\j. word_xor (mf j) (kf j)) p r)
     (MAYCHANGE [PC; R8; R9; R10; R11; R12; LR] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(a,r)] ,, MAYCHANGE [events])`,
  CHACHA_BYTES_LOOP_TAC `pc + 0xc74` `pc + 0xc88`
    (subst [`R10`,`R9`; `R11`,`R8`] CHACHA_BYTES_INV) ALL_TAC);;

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

let chacha20_ctr32_subroutine_goal length entry frame =
  let vs,body = strip_forall
 `!buf n keyp cnp key counter nonce msg pc stackpointer returnaddress.
   allowed /\ n < 2 EXP 32 /\ aarch32_nowrap buf n /\ aarch32_nowrap (word pc:int32) 0xc9c /\
   aligned 4 keyp /\ aarch32_nowrap keyp 32 /\ aligned 4 cnp /\ aarch32_nowrap cnp 16 /\
   aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
   aarch32_nowrap (word_sub stackpointer (word framesize)) framesize /\
   ALL (nonoverlapping (word_sub stackpointer (word framesize),framesize))
       [(word pc,0xc9c); (buf,n); (keyp,32); (cnp,16)] /\
   nonoverlapping (buf,n) (word pc,0xc9c)
   ==> ensures aarch32
        (\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\
             read PC s = word(pc + offset) /\ read SP s = stackpointer /\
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
                    memory :> bytes(word_sub stackpointer (word framesize),framesize)])` in
  list_mk_forall(vs,vsubst [length,`allowed:bool`; mk_small_numeral entry,`offset:num`;
                            mk_small_numeral frame,`framesize:num`] body);;

let CHACHA20_CTR32_NOHW_SUBROUTINE_GOAL = chacha20_ctr32_subroutine_goal `0 < n` 0x20 176;;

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

let chacha_subroutine_safe_goal entry frame constants =
  vsubst [mk_small_numeral entry,`entry:num`; mk_small_numeral frame,`frame:num`;
          mk_small_numeral constants,`constants:num`]
  `!buf n keyp cnp pc returnaddress stackpointer.
   0 < n /\ n < 2 EXP 32 /\ aarch32_nowrap buf n /\ aarch32_nowrap (word pc:int32) 0xc9c /\
   aligned 4 keyp /\ aarch32_nowrap keyp 32 /\ aligned 4 cnp /\ aarch32_nowrap cnp 16 /\
   aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
   aarch32_nowrap (word_sub stackpointer (word frame)) frame /\
   ALL (nonoverlapping (word_sub stackpointer (word frame),frame))
       [(word pc,0xc9c); (buf,n); (keyp,32); (cnp,16)] /\
   nonoverlapping (buf,n) (word pc,0xc9c)
   ==> ?delta. !e. ensures aarch32
        (\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\
             read PC s = word(pc + entry) /\ read SP s = stackpointer /\
             read LR s = returnaddress /\ C_ARGUMENTS [buf; buf; word n; keyp] s /\
             read (memory :> bytes32 stackpointer) s = cnp /\ read events s = e)
        (\s. read PC s = returnaddress /\ read events s = APPEND delta e /\
             memaccess_inbounds delta
               [(buf,n); (keyp,32); (cnp,16); (word pc,constants);
                (word_sub stackpointer (word frame),frame); (stackpointer,4)]
               [(buf,n); (word_sub stackpointer (word frame),frame)])
        (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(buf,n); memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

let CHACHA20_CTR32_NOHW_SUBROUTINE_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (chacha_subroutine_safe_goal 0x20 176 16,
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS] THEN
  MAP_EVERY X_GEN_TAC [`buf:int32`; `n:num`; `keyp:int32`; `cnp:int32`; `pc:num`; `returnaddress:int32`] THEN
  WORD_FORALL_OFFSET_TAC 176 THEN X_GEN_TAC `stk:int32` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV)) THEN
  MP_TAC(SPECL [`n:num`; `pc:num`; `stk:int32`; `buf:int32`] CHACHA_NOHW_LOOP_SAFE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN
    UNDISCH_TAC `aarch32_nowrap (stk:int32) 176` THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `looptrace:aarch32_uarch_event list` (LABEL_TAC "loop"))] THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
    [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `R11`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (1--20) THEN
  REMOVE_THEN "loop" (MP_TAC o SPEC `read events s20`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s21" THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (22--23) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

let CHACHA20_CTR32_NEON_SUBROUTINE_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (chacha_subroutine_safe_goal 0x400 256 32,
  (* Concrete instruction events alternate with the NEON and scalar loop
     traces. Expose each concrete prefix as an append before factoring out e. *)
  let rec prefixes tm =
    if is_comb tm then
      (TRY_CONV CONS_TO_APPEND_CONV THENC RAND_CONV prefixes) tm
    else REFL tm in
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS] THEN
  MAP_EVERY X_GEN_TAC [`buf:int32`; `n:num`; `keyp:int32`; `cnp:int32`; `pc:num`; `returnaddress:int32`] THEN
  WORD_FORALL_OFFSET_TAC 256 THEN X_GEN_TAC `stk:int32` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV)) THEN
  MP_TAC(SPECL [`n:num`; `pc:num`; `stk:int32`; `buf:int32`] CHACHA_NEON_LOOP_SAFE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN
    UNDISCH_TAC `aarch32_nowrap (stk:int32) 256` THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `rest:num` (X_CHOOSE_THEN `looptrace:aarch32_uarch_event list`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loop")))))] THEN
  ASM_CASES_TAC `rest = 0` THENL
   [X_META_EXISTS_TAC `direct:aarch32_uarch_event list`;
    MP_TAC(SPECL [`rest:num`; `pc:num`; `word_add stk (word 80):int32`;
                  `word_add buf (word(n-rest)):int32`] CHACHA_NOHW_LOOP_SAFE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY (ALIGNED_WORD_TAC THEN NO_TAC) THEN TRY ASM_ARITH_TAC THEN
      TRY (MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN
           FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th)) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC)) THEN
      NONOVERLAPPING_TAC;
      DISCH_THEN(X_CHOOSE_THEN `scalartrace:aarch32_uarch_event list` (LABEL_TAC "scalar"))] THEN
    X_META_EXISTS_TAC `handoff:aarch32_uarch_event list`] THEN
  GEN_TAC THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
    [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `R11`; `Q4`; `Q5`; `Q6`; `Q7`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (1--39) THEN
  REMOVE_THEN "loop" (MP_TAC o SPEC `read events s39`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s40" THENL
   [AARCH32_STEPS_TAC CHACHA_EXEC (41--44);
    AARCH32_STEPS_TAC CHACHA_EXEC (41--60) THEN
    REMOVE_THEN "scalar" (MP_TAC o SPEC `read events s60`) THEN
    ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s61" THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
      AARCH32_STEPS_TAC CHACHA_EXEC (62--63)]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN
  (CONJ_TAC THENL
    [CONV_TAC (LAND_CONV prefixes) THEN REWRITE_TAC[APPEND_ASSOC] THEN
     EXISTS_E2_TAC(ref [`buf:int32`; `n:num`; `keyp:int32`; `cnp:int32`; `pc:num`; `stk:int32`;
                        `returnaddress:int32`; `rest:num`; `looptrace:aarch32_uarch_event list`;
                        `scalartrace:aarch32_uarch_event list`]);
     CHACHA_INBOUNDS_TAC])));;

(* ------------------------------------------------------------------------- *)
(* .Lchacha_oop_neon keeps three independent states in Q0-Q11, one row      *)
(* per register, and interleaves them with a fourth in the integer loop's   *)
(* register and stack layout.                                               *)
(* ------------------------------------------------------------------------- *)

let chacha_quad = new_definition
 `chacha_quad (a:int32) (b:int32) (c:int32) (d:int32) : int128 =
    word_join (word_join d c:int64) (word_join b a:int64)`;;

(* The three VEXT offsets rotate rows for the diagonal rounds, then put
   them back in column order. *)
let CHACHA_NEON_EXT = map (fun n ->
  let lanes = [`a:int32`; `b:int32`; `c:int32`; `d:int32`] in
  let q i = list_mk_comb(`chacha_quad`,map (fun k -> el ((k+i) mod 4) lanes) (0--3)) in
  let tm = subst [q 0,`v:int128`; q n,`w:int128`; mk_small_numeral(32*n),`k:num`]
    `word_subword (word_join (v:int128) v:256 word) (k,128) = (w:int128)` in
  GEN_ALL(prove(tm,REWRITE_TAC[chacha_quad] THEN CONV_TAC WORD_BLAST))) [1;2;3];;

let CHACHA_NEON_XOR = prove
 (`!a b c d e f g h.
     word_xor (chacha_quad a b c d) (chacha_quad e f g h) =
     chacha_quad (word_xor a e) (word_xor b f) (word_xor c g) (word_xor d h)`,
  REWRITE_TAC[chacha_quad] THEN CONV_TAC WORD_BLAST);;

let CHACHA_NEON_REV16 = prove
 (`!x:int32. word_reversefields 16 x = word_rol x 16`,
  GEN_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_REVERSEFIELDS; BIT_WORD_ROL; DIMINDEX_32] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* VSHR followed by VSLI forms the other three rotations in each lane. *)
let CHACHA_NEON_ROTATES = map (fun n ->
  let tm = subst [mk_small_numeral n,`n:num`; mk_small_numeral(32-n),`m:num`;
                  mk_small_numeral((1 lsl n)-1),`mask:num`]
    `!x:int32. word_or (word_shl x n) (word_and (word_ushr x m) (word mask)) =
               word_rol x n` in
  prove(tm,CONV_TAC WORD_BLAST)) [12;8;7];;

let CHACHA_NEON_LANE_CONV =
  REWRITE_CONV(CHACHA_NEON_XOR::CHACHA_NEON_EXT) THENC
  REWRITE_CONV[chacha_quad] THENC TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV THENC
  DEPTH_CONV WORD_NUM_RED_CONV THENC
  REWRITE_CONV(GSYM chacha_quad::CHACHA_NEON_REV16::CHACHA_NEON_ROTATES);;

let CHACHA_NEON_STEP_TAC n =
  AARCH32_STEPS_TAC CHACHA_EXEC [n] THEN
  RULE_ASSUM_TAC(fun th -> match concl th with
    | Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const(q,_)),_)),v)
      when q.[0] = 'Q' && not (is_comb v && fst(strip_comb v) = `chacha_quad`) ->
        CONV_RULE(RAND_CONV CHACHA_NEON_LANE_CONV) th
    | _ -> th);;

let chacha_neon_word j k = Printf.sprintf "(x%d_%d:int32)" j k;;
let chacha_neon_list j =
  "[" ^ String.concat "; " (map (chacha_neon_word j) (0--15)) ^ "]";;

let chacha_neon_rows f =
  let vector q =
    Printf.sprintf "read Q%d s = chacha_quad %s" q (String.concat " "
      (map (fun l -> "(" ^ f (q / 4) (4*(q mod 4)+l) ^ ")") (0--3))) in
  String.concat " /\\ " (map vector (0--11) @ [chacha_rows (f 3)]);;

let chacha_neon_rounds_frame =
  "MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
   MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
   MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(word_add stk (word 96),32)] ,,
   MAYCHANGE [events]";;

let chacha_neon_rounds_goal pre count post flags rows_in rows_out =
  let goal = parse_term (Printf.sprintf
   "aligned 4 (stk:int32) /\\
    nonoverlapping (word_add stk (word 96):int32,32) (word pc:int32,0xc9c)
    ==> ensures aarch32
     (\\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\\
          read PC s = word(pc + %s) /\\ read SP s = stk /\\ read R11 s = %s /\\ %s)
     (\\s. read PC s = word(pc + %s) /\\ read SP s = stk /\\ %s %s)
     (%s)" pre count (chacha_neon_rows rows_in) post flags
     (chacha_neon_rows rows_out) chacha_neon_rounds_frame) in
  list_mk_forall(frees goal,goal);;

let CHACHA_NEON_DR_GOAL = chacha_neon_rounds_goal "0x4d0" "k" "0x834"
  "read R11 s = word_sub k (word 1) /\\
   (read ZF s <=> word_sub k (word 1) = word 0) /\\"
  chacha_neon_word
  (fun j -> chacha_els ("chacha20_double_round " ^ chacha_neon_list j));;

let CHACHA_NEON_DR = prove
 (CHACHA_NEON_DR_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY CHACHA_NEON_STEP_TAC (1--217) THEN ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[CHACHA_DR_SPEC] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  ASM_REWRITE_TAC[VAL_EQ_0] THEN REWRITE_TAC[CHACHA_ROT_XOR]);;

let chacha_neon_state j = "t" ^ string_of_int j;;
let chacha_neon_rounds i j = "chacha20_rounds " ^ i ^ " " ^ chacha_neon_state j;;

let CHACHA_NEON_ROUNDS_GOAL = chacha_neon_rounds_goal "0x4d0" "word 10" "0x838" ""
  (fun j -> chacha_els (chacha_neon_state j)) (fun j -> chacha_els (chacha_neon_rounds "10" j));;

let CHACHA_NEON_ROUNDS_INV = parse_term (Printf.sprintf
  "\\i s. (read SP s = stk /\\ read R11 s = word (10 - i) /\\ %s) /\\
          (read ZF s <=> i = 10)"
  (chacha_neon_rows (fun j -> chacha_els (chacha_neon_rounds "i" j))));;

let CHACHA_NEON_DR_AT =
  let words j = map (fun k -> parse_term (chacha_els (chacha_neon_rounds "i" j) k),
                              parse_term (chacha_neon_word j k)) (0--15) in
  INST ((`word(10 - i):int32`,`k:int32`)::List.concat(map words (0--3)))
       (SPEC_ALL CHACHA_NEON_DR);;

let CHACHA_NEON_ROUNDS = prove
 (CHACHA_NEON_ROUNDS_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `10` `pc + 0x4d0` `pc + 0x834` CHACHA_NEON_ROUNDS_INV THEN
  REWRITE_TAC[ARITH] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[chacha20_rounds; SUB_0] THEN ENSURES_INIT_TAC "s0" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[fst CHACHA_EXEC] THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(REWRITE_RULE[SOME_FLAGS] CHACHA_NEON_DR_AT) THEN ASM_REWRITE_TAC[] THEN
    AARCH32_BIGSTEP_TAC CHACHA_EXEC "s1" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CHACHA_DR_ELS; GSYM(CONJUNCT2 chacha20_rounds)]) THEN
    ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[GSYM ADD1] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `i < 10` THEN SPEC_TAC(`i:num`,`i:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC CHACHA_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC CHACHA_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* VST1 writes doublewords in the NEON frame. LDR and LDM in the scalar
   loop subsequently see their low and high words at consecutive addresses. *)
let CHACHA_NEON_STORED_PAIR = prove
 (`!(s:aarch32state) (a:int32) (v:int64).
     read (memory :> bytes64 a) s = v
     ==> read (memory :> bytes32 a) s = word_subword v (0,32) /\
         read (memory :> bytes32 (word_add a (word 4))) s = word_subword v (32,32)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 READ_MEMORY_BYTESIZED_SPLIT))] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST);;

let CHACHA_NEON_STORED_WORDS_TAC (asl,w as g) =
  let split th =
    if not (can (term_match [] `read (memory :> bytes64 a) (s:aarch32state) = x`) (concl th))
    then failwith "split" else
    let th = CONV_RULE(RAND_CONV(REWRITE_CONV[chacha_quad] THENC
                                 TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) th in
    map (CONV_RULE(RAND_CONV(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV THENC
                             DEPTH_CONV WORD_NUM_RED_CONV)))
        (CONJUNCTS(MATCH_MP CHACHA_NEON_STORED_PAIR th)) in
  MAP_EVERY (ASSUME_TAC o CONV_RULE
    (LAND_CONV(RATOR_CONV(RAND_CONV(RAND_CONV(RAND_CONV
      (REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0] THENC NUM_REDUCE_CONV)))))))
    (List.concat(mapfilter (split o snd) asl)) g;;

let chacha_neon_quad_row words row =
  "chacha_quad " ^ String.concat " " (map (fun j -> "(" ^ words (4*row+j) ^ ")") (0--3));;

let chacha_neon_saved_d d = Printf.sprintf
  "read (memory :> bytes64 (word_add stk (word %d))) s = d%d" (144 + 8*(d-8)) d;;

let chacha_neon_restored_q q = Printf.sprintf
  "read Q%d s = (word_join (d%d:int64) (d%d:int64):int128)" q (2*q+1) (2*q);;

(* After a four-block group, 1..128 remaining bytes go to the integer loop.
   The first ten words are live in R0-R9. The two VST1s move the next
   block's complete input state onto the new frame, 80 bytes above stk.
   VLDM restores D8-D15 before those stores overwrite their save area. *)
let CHACHA_NEON_HANDOFF_GOAL =
  let word = chacha_vs "t" in
  let input = map (fun k -> chacha_loc k ^ " = " ^ word k) (0--11) @
    map (fun k -> chacha_copy k ^ " = " ^ word k) (12--15) @
    map (fun q -> Printf.sprintf "read Q%d s = %s" q (chacha_neon_quad_row word q)) (0--3) @
    map chacha_neon_saved_d (8--15) in
  let goal = parse_term (Printf.sprintf
   "aligned 4 (stk:int32) /\\ aarch32_nowrap stk 220 /\\
    nonoverlapping (stk,220) (word pc:int32,0xc9c)
    ==> ensures aarch32
     (\\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\\
          read PC s = word(pc + 0xa70) /\\ read SP s = stk /\\ read R12 s = a /\\
          read LR s = a /\\ read R11 s = len /\\ %s)
     (\\s. read PC s = word(pc + 0x90) /\\
          read SP s = word_add stk (word 80) /\\ read R11 s = word 10 /\\
          read (memory :> bytes32 (word_add (word_add stk (word 80)) (word 128))) s = a /\\
          read (memory :> bytes32 (word_add (word_add stk (word 80)) (word 132))) s = a /\\
          read (memory :> bytes32 (word_add (word_add stk (word 80)) (word 136))) s = len /\\
          %s /\\ (\\stk:int32. %s) (word_add stk (word 80)))
     (MAYCHANGE [PC; SP; R10; R11; R12; LR] ,, MAYCHANGE [Q4; Q5; Q6; Q7] ,,
      MAYCHANGE [memory :> bytes(word_add stk (word 80),140)] ,, MAYCHANGE [events])"
    (String.concat " /\\ " input)
    (String.concat " /\\ " (map chacha_neon_restored_q (4--7)))
    (String.concat " /\\ " [chacha_rows word; chacha_copies word])) in
  list_mk_forall(frees goal,goal);;

let CHACHA_NEON_HANDOFF = prove
 (CHACHA_NEON_HANDOFF_GOAL,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (1--20) THEN
  CHACHA_NEON_STORED_WORDS_TAC THEN ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[]);;

(* Keystream feed-forward and in-place output, over words at fixed offsets.
   Each transfer is relative to a or stk. The outer loop instantiates a
   only after these instruction-level theorems have been proved. *)
let chacha_neon_at base off =
  if off = 0 then base else Printf.sprintf "(word_add %s (word %d))" base off;;

let chacha_neon_mem width base off =
  Printf.sprintf "read (memory :> bytes%d %s) s" width (chacha_neon_at base off);;

let chacha_neon_words base count f =
  map (fun k -> chacha_neon_mem 32 base (4*k) ^ " = " ^ f k) (0--(count-1));;

let chacha_neon_t k = Printf.sprintf "(t %d:int32)" k;;
let chacha_neon_y j k = Printf.sprintf "(y %d %d:int32)" j k;;
let chacha_neon_m k = Printf.sprintf "(m %d:int32)" k;;

let chacha_neon_counter j k =
  if k <> 12 || j = 0 then chacha_neon_t k
  else Printf.sprintf "(word_add (t 12:int32) (word %d))" j;;

let chacha_neon_sum j k = Printf.sprintf "(word_add %s %s)"
  (chacha_neon_y j k) (chacha_neon_counter j k);;

let chacha_neon_output k = Printf.sprintf "word_xor %s %s"
  (chacha_neon_sum (k/16) (k mod 16)) (chacha_neon_m k);;

(* A complete group either returns or sets up the next four counters. A
   shorter group has 129..255 bytes: the wrapper enters at 192 or more,
   and the back edge sends lengths up to 128 to the integer loop. *)
type chacha_neon_output_case = More_groups | Last_group | Three_blocks
                            | Partial_fourth | Partial_third;;

let chacha_neon_full_blocks = function
  | More_groups | Last_group -> 4 | Three_blocks | Partial_fourth -> 3 | Partial_third -> 2;;

let chacha_neon_small_counters = map (fun (off,n) ->
  Printf.sprintf "%s = word %d" (chacha_neon_mem 64 "stk" off) n) [64,1;72,2;80,4];;

let chacha_neon_out_goal case =
  let blocks = chacha_neon_full_blocks case in
  let bounds = match case with
    | More_groups -> "256 < d" | Last_group -> "d = 256" | Three_blocks -> "d = 192"
    | Partial_fourth -> "192 < d /\\ d < 256" | Partial_third -> "128 < d /\\ d < 192" in
  let ptr = chacha_neon_at "a" (64*blocks) in
  let stop,extra = match case with
    | More_groups -> "0x470", [
        "read R11 s = word(d - 256)"; "read R12 s = " ^ ptr; "read LR s = " ^ ptr;
        "read Q12 s = word 1"; chacha_neon_mem 32 "stk" 104 ^ " = t 10";
        chacha_neon_mem 32 "stk" 108 ^ " = t 11"] @
        map (fun q -> Printf.sprintf "read Q%d s = %s" q
          (chacha_neon_quad_row (chacha_neon_counter 4) q)) (0--3) @
        chacha_neon_words "stk" 16 (chacha_neon_counter 4) @ chacha_neon_small_counters
    | Last_group | Three_blocks -> "0xc8c", []
    | Partial_fourth | Partial_third -> "0xc74", [
        Printf.sprintf "read R11 s = word(d - %d)" (64*blocks);
        "read R12 s = " ^ ptr; "read LR s = " ^ ptr; "read R10 s = stk"] @
        chacha_neon_words "stk" 16 (chacha_neon_sum blocks) in
  let before = [chacha_neon_rows chacha_neon_y;
                chacha_neon_mem 32 "stk" 128 ^ " = a"; chacha_neon_mem 32 "stk" 132 ^ " = a";
                chacha_neon_mem 32 "stk" 136 ^ " = word d"] @ chacha_neon_small_counters @
               chacha_neon_words "stk" 16 chacha_neon_t @
               chacha_neon_words "a" (16*blocks) chacha_neon_m in
  let goal = parse_term (Printf.sprintf
   "aligned 4 (stk:int32) /\\ aarch32_nowrap stk 144 /\\ d < 2 EXP 32 /\\ %s /\\
    aarch32_nowrap (a:int32) d /\\ nonoverlapping (stk,144) (word pc:int32,0xc9c) /\\
    nonoverlapping (a,d) (stk,144) /\\ nonoverlapping (a,d) (word pc:int32,0xc9c)
    ==> ensures aarch32
     (\\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\\
          read PC s = word(pc + 0x838) /\\ read SP s = stk /\\ %s)
     (\\s. read PC s = word(pc + %s) /\\ read SP s = stk /\\ %s)
     (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(stk,144); memory :> bytes(a,%d)] ,,
      MAYCHANGE [events])" bounds (String.concat " /\\ " before) stop
      (String.concat " /\\ " (extra @ chacha_neon_words "a" (16*blocks) chacha_neon_output))
      (64*blocks)) in
  list_mk_forall(frees goal,goal);;

(* VLD1 consumes adjacent words as doublewords. *)
let CHACHA_NEON_LOAD_PAIRS_TAC state base pairs =
  MAP_EVERY (fun j ->
    let addr = parse_term(chacha_neon_at base (8*j) ^ ":int32") in
    let tm = vsubst [addr,`a:int32`;state,`s:aarch32state`] `read (memory :> bytes64 a) s` in
    W(fun (asl,_) ->
      let th = (REWRITE_CONV[CONJUNCT1(CONJUNCT2(CONJUNCT2 READ_MEMORY_BYTESIZED_SPLIT));
                             GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
                NUM_REDUCE_CONV THENC REWRITE_CONV(map snd asl)) tm in
      ASSUME_TAC th)) (0--(pairs-1));;

let chacha_neon_out_proof case =
  let blocks = chacha_neon_full_blocks case in
  let steps first last = MAP_EVERY CHACHA_NEON_STEP_TAC (first--last) in
  let flags n cf zf =
    let fact b t = if b then t else mk_neg t in
    CHACHA_FLAGS_TAC `d:num` (mk_small_numeral n)
      [fact cf (mk_binop `(<=):num->num->bool` (mk_small_numeral n) `d:num`);
       fact zf (mk_eq(`d:num`,mk_small_numeral n))] in
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  CHACHA_NEON_LOAD_PAIRS_TAC `s0:aarch32state` "stk" 8 THEN
  CHACHA_NEON_LOAD_PAIRS_TAC `s0:aarch32state` "a" (8*blocks) THEN
  steps 1 28 THEN flags 256 (blocks=4) (case=Last_group) THEN steps 29 29 THEN
  (match case with
   | More_groups -> steps 30 141
   | Last_group -> steps 30 142
   | Three_blocks | Partial_fourth | Partial_third ->
       steps 30 30 THEN flags 192 (blocks=3) (case=Three_blocks) THEN steps 31 31 THEN
       (if case=Partial_third then steps 32 32 THEN flags 128 true false THEN steps 33 33 THEN
                                   steps 34 56
        else if case=Three_blocks then steps 32 56 else steps 32 88)) THEN
  CHACHA_NEON_STORED_WORDS_TAC THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_ADD_0; WORD_XOR_SYM; WORD_ADD_ASSOC] THEN
  ASM_SIMP_TAC[WORD_SUB; LT_IMP_LE] THEN REWRITE_TAC[WORD_ADD_AC];;

let CHACHA_NEON_OUT = map (fun c -> c,prove(chacha_neon_out_goal c,chacha_neon_out_proof c))
  [More_groups; Last_group; Three_blocks; Partial_fourth; Partial_third];;

(* At the common entry the first state is in Q0-Q3. The first two rows
   have already been copied to the other vector states. Only the low lane
   of Q12 is one, so the additions advance the counter without carrying
   into the nonce. *)
let CHACHA_NEON_ENTER_GOAL =
  let regs = map (fun q -> Printf.sprintf "read Q%d s = %s" q
    (chacha_neon_quad_row chacha_neon_t (q mod 4))) [0;1;2;3;4;5;8;9] in
  let integer = map (fun k -> chacha_loc k ^ " = " ^ chacha_neon_t k) (0--11) in
  let last = map (fun k -> chacha_copy k ^ " = " ^ chacha_neon_t k) (12--15) in
  let goal = parse_term (Printf.sprintf
   "aligned 4 (stk:int32) /\\ nonoverlapping (stk,128) (word pc:int32,0xc9c)
    ==> ensures aarch32
     (\\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\\
          read PC s = word(pc + 0x498) /\\ read SP s = stk /\\ read Q12 s = word 1 /\\ %s)
     (\\s. read PC s = word(pc + 0x4d0) /\\ read SP s = stk /\\ read R11 s = word 10 /\\ %s)
     (MAYCHANGE [PC; R10; R11; R12; LR] ,, MAYCHANGE [Q6; Q7; Q10; Q11] ,,
      MAYCHANGE [memory :> bytes32 (word_add stk (word 124))] ,, MAYCHANGE [events])"
    (String.concat " /\\ " (regs @ integer @ last)) (chacha_neon_rows chacha_neon_counter)) in
  list_mk_forall(frees goal,goal);;

let CHACHA_NEON_ENTER = prove
 (CHACHA_NEON_ENTER_GOAL,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY CHACHA_NEON_STEP_TAC (1--12) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_ADD_0; WORD_OR_REFL; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV);;

(* Blocks i through i+3 use consecutive 32-bit counters. All words except
   word 12 of the initial states agree, including across counter wrap. *)
let chacha_neon_index j = if j=0 then "i" else Printf.sprintf "(i + %d)" j;;
let chacha_neon_st j = Printf.sprintf "chacha20_state key (word_add counter (word %s)) nonce"
  (chacha_neon_index j);;
let chacha_neon_state_word j k = chacha_els (chacha_neon_st j) k;;

let CHACHA_NEON_COUNTERS = List.concat(map (fun j -> map (fun k ->
  let tm = parse_term (chacha_neon_state_word j k ^ " = " ^
    (if k=12 then Printf.sprintf "word_add (%s) (word %d)" (chacha_neon_state_word 0 k) j
     else chacha_neon_state_word 0 k)) in
  prove(tm,REWRITE_TAC[CHACHA20_STATE_EXPLICIT] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
           REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC])) (0--15)) (1--4));;

let CHACHA_NEON_KWORDS = List.concat(map (fun j -> map (fun k ->
  let index = parse_term(chacha_neon_index j ^ ":num") in
  let addr = mk_binop `(+):num->num->num`
     (mk_binop `(*):num->num->num` `64` index) (mk_small_numeral(4*k)) in
  let target = if j=0 && k=0 then `64 * i` else
    mk_binop `(+):num->num->num` `64 * i` (mk_small_numeral(64*j+4*k)) in
  let th = INST [index,`i:num`] (el k CHACHA_KWORD_SUMS) in
  REWRITE_RULE(ARITH_RULE(mk_eq(addr,target)) ::
    ARITH_RULE(mk_eq(mk_binop `(*):num->num->num` `64` index,
                      if j=0 then `64*i` else mk_binop `(+):num->num->num` `64*i`
                        (mk_small_numeral(64*j)))) :: CHACHA_NEON_COUNTERS) th) (0--15)) (0--3));;

let chacha_neon_insts =
  [`\k. EL k (chacha20_state key (word_add counter (word i)) nonce)`,`t:num->int32`;
   `\j k. EL k (chacha20_rounds 10 (chacha20_state key (word_add counter (word (i+j))) nonce))`,
   `y:num->num->int32`;
   `\k. word(chacha_bnum mf (64*i+4*k) 4):int32`,`m:num->int32`;
   `word_add buf (word(64*i)):int32`,`a:int32`; `n-64*i`,`d:num`];;

let CHACHA_NEON_ENTER_AT =
  REWRITE_RULE[SOME_FLAGS] (BETA_RULE(INST chacha_neon_insts (SPEC_ALL CHACHA_NEON_ENTER)));;

let CHACHA_NEON_ROUNDS_AT = REWRITE_RULE[SOME_FLAGS]
  (INST (map (fun j -> parse_term(chacha_neon_st j),mk_var(chacha_neon_state j,`:int32 list`))
         (0--3)) (SPEC_ALL CHACHA_NEON_ROUNDS));;

let chacha_neon_out_at case =
  REWRITE_RULE[SOME_FLAGS; ADD_CLAUSES; WORD_ADD_0]
    (CONV_RULE NUM_REDUCE_CONV
      (BETA_RULE(INST chacha_neon_insts (SPEC_ALL (assoc case CHACHA_NEON_OUT)))));;

let chacha_neon_common =
  "aligned 4 (stk:int32) /\\ aarch32_nowrap stk 256 /\\
   n < 2 EXP 32 /\\ aarch32_nowrap (buf:int32) n /\\
   nonoverlapping (stk,256) (word pc:int32,0xc9c) /\\
   nonoverlapping (buf,n) (stk,256) /\\ nonoverlapping (buf,n) (word pc:int32,0xc9c)";;

let chacha_neon_frame =
  "MAYCHANGE [PC; SP; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
   MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
   MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(stk,220); memory :> bytes(buf,n)] ,,
   MAYCHANGE [events]";;

let chacha_neon_buf i = Printf.sprintf
  "read (memory :> bytes(buf,64 * %s)) s =
   chacha_bnum (\\j. word_xor ((mf:num->byte) j) (chacha20_kbyte key counter nonce j)) 0 (64 * %s) /\\
   read (memory :> bytes(word_add buf (word(64 * %s)),n - 64 * %s)) s =
   chacha_bnum mf (64 * %s) (n - 64 * %s)" i i i i i i;;

(* The first two rows are already copied. The stack holds the full initial
   state, the shifts of the one constant and the caller's D8-D15. *)
let chacha_neon_group i =
  let t k = chacha_sel i k in
  let ptr = Printf.sprintf "word_add buf (word(64 * %s))" i in
  let components = [
    "aligned_bytes_loaded s (word pc) chacha_armv4_mc";
    "read PC s = word(pc + 0x498)"; "read SP s = stk"; "read Q12 s = word 1";
    chacha_neon_mem 32 "stk" 128 ^ " = " ^ ptr; chacha_neon_mem 32 "stk" 132 ^ " = " ^ ptr;
    chacha_neon_mem 32 "stk" 136 ^ " = word(n - 64 * " ^ i ^ ")";
    chacha_neon_buf i] @ chacha_neon_small_counters @ map chacha_neon_saved_d (8--15) @
    map (fun k -> chacha_loc k ^ " = " ^ t k) (0--11) @ chacha_neon_words "stk" 16 t @
    map (fun q -> Printf.sprintf "read Q%d s = %s" q (chacha_neon_quad_row t (q mod 4)))
      [0;1;2;3;4;5;8;9] in
  "\\s. " ^ String.concat " /\\ " components;;

let chacha_neon_done =
  "\\s. (read PC s = word(pc + 0xc98) \\/ read PC s = word(pc + 0x3ec)) /\\
        read SP s = word_add stk (word 220) /\\
        read (memory :> bytes(buf,n)) s =
        chacha_bnum (\\j. word_xor ((mf:num->byte) j) (chacha20_kbyte key counter nonce j)) 0 n /\\ " ^
  String.concat " /\\ " (map chacha_neon_restored_q (4--7));;

let chacha_neon_ensures extra pre post =
  let t = parse_term (Printf.sprintf "%s /\\ %s ==> ensures aarch32 (%s) (%s) (%s)"
                          chacha_neon_common extra pre post chacha_neon_frame) in
  list_mk_forall(frees t,t);;

(* Split the untouched suffix at the boundary of the fixed-size writes.
   Keeping the remaining bytes as a separate fact preserves them across the
   output theorem's frame. *)
let CHACHA_NEON_MSG_WORDS_TAC blocks =
  let bytes = mk_small_numeral(64*blocks) and words = mk_small_numeral(16*blocks) in
  let split = subst [bytes,`k:num`;words,`w:num`] `n-64*i = 4*w + (n-64*i-k)` in
  FIRST_X_ASSUM(MP_TAC o check (can (term_match []
    `read (memory :> bytes(word_add buf (word(64 * i)),n - 64 * i)) s = x`) o concl)) THEN
  SUBGOAL_THEN split (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_CHACHA_BNUM_SPLIT; READ_CHACHA_BNUM_WORDS] THEN
  CONV_TAC(LAND_CONV(LAND_CONV(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV))) THEN
  REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC;;

let CHACHA_NEON_GROUP_TAC case =
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `aarch32_nowrap (buf:int32) n`) THEN REWRITE_TAC[aarch32_nowrap] THEN DISCH_TAC THEN
  SUBGOAL_THEN `aarch32_nowrap stk 144 /\
                aarch32_nowrap (word_add buf (word(64*i)):int32) (n-64*i)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ASSUME `aarch32_nowrap (stk:int32) 256`) THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
      MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN CHACHA_NEON_MSG_WORDS_TAC (chacha_neon_full_blocks case) THEN
  MP_TAC CHACHA_NEON_ENTER_AT THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s1" THEN
  MP_TAC(CONV_RULE(CHACHA_PRE_CONV(REWRITE_CONV CHACHA_NEON_COUNTERS)) CHACHA_NEON_ROUNDS_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s2" THEN
  MP_TAC(chacha_neon_out_at case) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s3";;

let chacha_neon_count blocks = mk_small_numeral (64*blocks);;

let CHACHA_NEON_PREFIX_TAC blocks =
  let bytes = chacha_neon_count blocks in
  let goal = subst [bytes,`b:num`]
    `read (memory :> bytes(buf,64*i+b)) s3 =
     chacha_bnum (\j. word_xor (mf j) (chacha20_kbyte key counter nonce j)) 0 (64*i+b)` in
  let chunks = CONV_RULE NUM_REDUCE_CONV (SPEC (mk_small_numeral(16*blocks)) READ_CHACHA_BNUM_WORDS) in
  SUBGOAL_THEN goal ASSUME_TAC THENL
   [REWRITE_TAC[READ_CHACHA_BNUM_SPLIT; ADD_CLAUSES] THEN ASM_REWRITE_TAC[chunks] THEN
    CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) THEN
    REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES; GSYM CHACHA_BNUM_XOR; ETA_AX] THEN
    REWRITE_TAC CHACHA_NEON_KWORDS THEN ASM_REWRITE_TAC[WORD_XOR_SYM];
    ALL_TAC];;

let CHACHA_NEON_NEXT_PTR = prove
 (`word_add (buf:int32) (word(64*(i+4))) =
   word_add (word_add buf (word(64*i))) (word 256)`,
  REWRITE_TAC[ARITH_RULE `64*(i+4) = 64*i+256`; WORD_ADD; WORD_ADD_ASSOC]);;

let CHACHA_NEON_MORE_GOAL = chacha_neon_ensures "64*i + 384 < n"
  (chacha_neon_group "i") (chacha_neon_group "(i+4)");;

let CHACHA_NEON_MORE = prove
 (CHACHA_NEON_MORE_GOAL,
  CHACHA_NEON_GROUP_TAC More_groups THEN CHACHA_NEON_PREFIX_TAC 4 THEN
  MAP_EVERY CHACHA_NEON_STEP_TAC (4--5) THEN
  CHACHA_FLAGS_TAC `n-64*i-256` `128` [`128 <= n-64*i-256`; `~(n-64*i-256 = 128)`] THEN
  MAP_EVERY CHACHA_NEON_STEP_TAC (6--13) THEN ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[CHACHA_NEON_NEXT_PTR; ARITH_RULE `64*(i+4) = 64*i+256`;
              ARITH_RULE `n-(a+b) = n-a-b`] THEN REWRITE_TAC CHACHA_NEON_COUNTERS THEN
  ASM_REWRITE_TAC[WORD_OR_REFL]);;

(* The byte loop uses the next block of keystream stored at stk. *)
let CHACHA_NEON_SHORT_TAC blocks =
  let bytes = chacha_neon_count blocks in
  let pos = mk_binop `(+):num->num->num` `64*i` bytes in
  let addr = mk_binop `word_add:int32->int32->int32` `word_add buf (word(64*i)):int32`
                     (mk_comb(`word:num->int32`,bytes)) in
  let len = mk_binop `(-):num->num->num` `n-64*i` bytes in
  let at = INST [addr,`a:int32`;len,`r:num`;pos,`p:num`;
                 `chacha20_kbyte key counter nonce`,`kf:num->byte`] (SPEC_ALL CHACHA_NEON_BYTES) in
  SUBGOAL_THEN (vsubst [pos,`p:num`]
    `read (memory :> bytes(stk,64)) s3 = chacha_bnum (chacha20_kbyte key counter nonce) p 64`)
    ASSUME_TAC THENL
   [REWRITE_TAC[READ_CHACHA_BNUM_64] THEN CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) THEN
    REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC CHACHA_NEON_KWORDS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC at THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s4" THEN
  SUBGOAL_THEN `read (memory :> bytes(buf,n)) s4 =
                chacha_bnum (\j. word_xor (mf j) (chacha20_kbyte key counter nonce j)) 0 n`
    ASSUME_TAC THENL
   [SUBGOAL_THEN (mk_eq(`n:num`,mk_binop `(+):num->num->num` pos len))
       (fun th -> GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC I [READ_CHACHA_BNUM_SPLIT] THEN
    REWRITE_TAC[ADD_CLAUSES; WORD_ADD; WORD_ADD_ASSOC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let chacha_neon_last case =
  let blocks = chacha_neon_full_blocks case in
  let partial = case=Partial_fourth || case=Partial_third in
  let bound = match case with
    | Last_group -> "n = 64*i + 256" | Three_blocks -> "n = 64*i + 192"
    | Partial_fourth -> "64*i + 192 < n /\\ n < 64*i + 256"
    | Partial_third -> "64*i + 128 < n /\\ n < 64*i + 192"
    | More_groups -> failwith "chacha_neon_last" in
  prove(chacha_neon_ensures bound (chacha_neon_group "i") chacha_neon_done,
    CHACHA_NEON_GROUP_TAC case THEN CHACHA_NEON_PREFIX_TAC blocks THEN
    (if partial then CHACHA_NEON_SHORT_TAC blocks THEN AARCH32_STEPS_TAC CHACHA_EXEC (5--7)
     else AARCH32_STEPS_TAC CHACHA_EXEC (4--6)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_ASSOC; WORD_ADD]) THEN ASM_REWRITE_TAC[]);;

let CHACHA_NEON_LAST = map chacha_neon_last [Partial_third; Three_blocks; Partial_fourth; Last_group];;

(* LDM precedes the length test, so the integer handoff already has the
   first ten words of the next block in R0-R9, including at exactly 128. *)
let CHACHA_NEON_BREAK_TEST =
  let regs = map (fun k -> chacha_loc k ^ " = " ^ chacha_neon_t k) (0--9) in
  let goal = parse_term (Printf.sprintf
    "aligned 4 (stk:int32) /\\ aarch32_nowrap stk 40 /\\ r <= 128
     ==> ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\\
           read PC s = word(pc + 0x470) /\\ read SP s = stk /\\ read R11 s = word r /\\ %s)
      (\\s. read PC s = word(pc + 0xa70) /\\ %s)
      (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
     (String.concat " /\\ " (chacha_neon_words "stk" 10 chacha_neon_t))
     (String.concat " /\\ " regs)) in
  prove(list_mk_forall(frees goal,goal),
    REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC CHACHA_EXEC (1--2) THEN ASM_CASES_TAC `r=128` THENL
     [CHACHA_FLAGS_TAC `r:num` `128` [`128 <= r`; `r=128`];
      CHACHA_FLAGS_TAC `r:num` `128` [`~(128 <= r)`; `~(r=128)`]] THEN
    AARCH32_STEPS_TAC CHACHA_EXEC [3] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CHACHA_NEON_BREAK_TEST_AT = REWRITE_RULE[SOME_FLAGS]
  (BETA_RULE(INST [`\k. EL k (chacha20_state key (word_add counter (word i)) nonce)`,`t:num->int32`;
                   `n-64*i-256`,`r:num`] (SPEC_ALL CHACHA_NEON_BREAK_TEST)));;

let CHACHA_NEON_HANDOFF_AT =
  let words = map (fun k -> parse_term(chacha_neon_state_word 4 k),
                            mk_var("t" ^ string_of_int k,`:int32`)) (0--15) in
  CONV_RULE(CHACHA_PRE_CONV(REWRITE_CONV CHACHA_NEON_COUNTERS))
    (INST ([`word_add (word_add buf (word(64*i))) (word 256):int32`,`a:int32`;
            `word(n-64*i-256):int32`,`len:int32`] @ words) (SPEC_ALL CHACHA_NEON_HANDOFF));;

let CHACHA_NEON_SCALAR_LOOP =
  INST [`word_add stk (word 80):int32`,`stk:int32`; `i+4`,`i:num`; `1`,`k:num`]
       (SPEC_ALL CHACHA_LOOP);;

let CHACHA_NEON_BREAK_GOAL = chacha_neon_ensures "64*i + 256 < n /\\ n <= 64*i + 384"
  (chacha_neon_group "i") chacha_neon_done;;

let CHACHA_NEON_BREAK = prove
 (CHACHA_NEON_BREAK_GOAL,
  CHACHA_NEON_GROUP_TAC More_groups THEN CHACHA_NEON_PREFIX_TAC 4 THEN
  MP_TAC CHACHA_NEON_BREAK_TEST_AT THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    MP_TAC(ASSUME `aarch32_nowrap (stk:int32) 256`) THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s6" THEN
  MP_TAC CHACHA_NEON_HANDOFF_AT THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    MP_TAC(ASSUME `aarch32_nowrap (stk:int32) 256`) THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s7" THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS] CHACHA_NEON_SCALAR_LOOP) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC NORMALIZE_ALIGNED_WORD_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN TRY ASM_ARITH_TAC THEN
    MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `256` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[CHACHA_NEON_NEXT_PTR; ARITH_RULE `64*(i+4) = 64*i+256`; ARITH_RULE `n-(a+b) = n-a-b`] THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s8" THEN
  AARCH32_STEPS_TAC CHACHA_EXEC [9] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CHACHA_NEON_FINISH = prove
 (chacha_neon_ensures "64*i + 128 < n /\\ n <= 64*i + 384"
    (chacha_neon_group "i") chacha_neon_done,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun bound -> ASM_CASES_TAC bound THEN
    TRY(FIRST (map (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC THEN NO_TAC)
                   (CHACHA_NEON_BREAK::CHACHA_NEON_LAST))))
    [`n < 64*i + 192`; `n = 64*i + 192`; `n < 64*i + 256`; `n = 64*i + 256`]);;

let CHACHA_NEON_LOOP_GOAL =
  let t = chacha_neon_ensures "64*i + 128 < n /\\ n <= 64*i + 256*(k+1) + 128"
              (chacha_neon_group "i") chacha_neon_done in
  let vs,body = strip_forall t in
  list_mk_forall(`k:num`::(subtract vs [`k:num`]),body);;

let CHACHA_NEON_LOOP = prove
 (CHACHA_NEON_LOOP_GOAL,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRY(MATCH_MP_TAC CHACHA_NEON_FINISH THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC THEN NO_TAC) THEN
  ASM_CASES_TAC `64*i + 384 < n` THENL
   [MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC (parse_term(chacha_neon_group "(i+4)")) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;
      MATCH_MP_TAC CHACHA_NEON_MORE THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    MATCH_MP_TAC CHACHA_NEON_FINISH THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let CHACHA_NEON_SAVED_Q = prove
 (`!q:int128. word_join (word_subword q (64,64):int64) (word_subword q (0,64):int64) = q`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_CTR32_NEON_SUBROUTINE_GOAL = chacha20_ctr32_subroutine_goal `192 <= n` 0x400 256;;

let CHACHA_NEON_INIT =
  [`n:num`,`k:num`; `0`,`i:num`; `\i. EL i (msg:byte list)`,`mf:num->byte`] @
  map (fun d ->
    let q = mk_var("init_Q" ^ string_of_int(d/2),`:int128`) in
    vsubst [q,`q:int128`; mk_small_numeral(64*(d mod 2)),`k:num`]
           `word_subword (q:int128) (k,64):int64`, mk_var("d" ^ string_of_int d,`:int64`)) (8--15);;

let CHACHA_NEON_LOOP_0 = REWRITE_RULE[SUB_0; WORD_ADD_0; ADD_CLAUSES; MULT_CLAUSES;
    READ_MEMORY_BYTES_0; CONJUNCT1 chacha_bnum; CHACHA_NEON_SAVED_Q]
  (BETA_RULE(INST CHACHA_NEON_INIT (SPEC_ALL CHACHA_NEON_LOOP)));;

(* VLD1 reads the constants in pairs of words. The step conversion may
   combine a fixed offset and word pc into a single word. *)
let CHACHA_NEON_CONST_PAIRS =
  let loaded = ASSUME `aligned_bytes_loaded s (word pc) chacha_armv4_mc` in
  let words = map (fun th -> REWRITE_RULE[GSYM WORD_ADD] (MATCH_MP th loaded))
                  (CHACHA_SIGMA @ map CHACHA_READ_RULE [16;20;24;28]) in
  List.concat(map (fun off ->
    let tm = parse_term(chacha_neon_mem 64 "(word pc)" off) in
    let th = (REWRITE_CONV[CONJUNCT1(CONJUNCT2(CONJUNCT2 READ_MEMORY_BYTESIZED_SPLIT));
                           GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
              NUM_REDUCE_CONV THENC REWRITE_CONV words THENC DEPTH_CONV WORD_NUM_RED_CONV) tm in
    let th = GEN_ALL(DISCH_ALL th) in [th; REWRITE_RULE[GSYM WORD_ADD] th]) [0;8;16;24]);;

let CHACHA_NEON_PROLOGUE_TAC =
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN SPEC_TAC(`stackpointer:int32`,`stackpointer:int32`) THEN
  WORD_FORALL_OFFSET_TAC 256 THEN X_GEN_TAC `stk:int32` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV)) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
    [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `R11`; `Q4`; `Q5`; `Q6`; `Q7`] THEN
  GHOST_INTRO_TAC `q13:int128` `read Q13` THEN GHOST_INTRO_TAC `q14:int128` `read Q14` THEN
  REWRITE_TAC[CHACHA_READ_BYTELIST_EQ_BYTES; CHACHA_BNUM_BYTELIST] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ENSURES_INIT_TAC "s0" THEN CHACHA_LEN_TAC THEN
  CHACHA_WORDS_TAC `read (memory :> bytes (keyp,32)) s0 = x` 8 THEN
  CHACHA_WORDS_TAC `read (memory :> bytes (word_add cnp (word 4),12)) s0 = x` 3 THEN
  AARCH32_STEPS_TAC CHACHA_EXEC (1--5) THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) (CHACHA_SIGMA @ CHACHA_NEON_CONST_PAIRS) THEN
  CHACHA_NEON_LOAD_PAIRS_TAC `s5:aarch32state` "keyp" 4 THEN
  CHACHA_NEON_LOAD_PAIRS_TAC `s5:aarch32state` "cnp" 2 THEN
  MAP_EVERY CHACHA_NEON_STEP_TAC (6--27) THEN CHACHA_NEON_STORED_WORDS_TAC;;

(* Both exits pop the saved integer registers and return. *)
let CHACHA_NEON_RETURN_TAC =
  AARCH32_STEPS_TAC CHACHA_EXEC [29] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `LENGTH (chacha20_encrypt key counter nonce msg) = n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[chacha20_encrypt; LENGTH_MAP2_LE]; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC CHACHA_BNUM_EQ THEN REWRITE_TAC[ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CHACHA20_ENCRYPT_BYTE];;

let CHACHA20_CTR32_NEON_SUBROUTINE_CORRECT = prove
 (CHACHA20_CTR32_NEON_SUBROUTINE_GOAL,
  CHACHA_NEON_PROLOGUE_TAC THEN
  MP_TAC(CONV_RULE(CHACHA_PRE_CONV(
    REWRITE_CONV[MP (SPEC_ALL CHACHA20_STATE_BNUM)
                    (CONJ (ASSUME `LENGTH(key:byte list) = 32`) (ASSUME `LENGTH(nonce:byte list) = 12`))] THENC
    DEPTH_CONV EL_CONV)) CHACHA_NEON_LOOP_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s28" THENL
   [REWRITE_TAC[chacha_quad] THEN CONV_TAC WORD_BLAST;
    CHACHA_NEON_RETURN_TAC; CHACHA_NEON_RETURN_TAC]);;
