(*
 * Copyright (c) 2014, Google Inc.
 * SPDX-License-Identifier: ISC
 *)

(* aws-lc's two-lane Poly1305 routines, from the first instruction of
   openssl_poly1305_neon2_blocks through the return of
   openssl_poly1305_neon2_addmulmod in rind's A32 release build. *)

needs "aarch32/proofs/base.ml";;
needs "aarch32/proofs/consttime.ml";;
needs "armv7/poly1305_limbs.ml";;

let poly1305_arm_mc = define_assert_word_list "poly1305_arm_mc"
  (term_of_bytes (load_file "armv7/poly1305_arm.bin"))
[
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe1a0c00d; (* mov r12, sp *)
  0xe24dd0c0; (* sub sp, sp, #192 *)
  0xe3cdd01f; (* bic sp, sp, #31 *)
  0xe1a03003; (* mov r3, r3 *)
  0xf421070d; (* vld1.8 {d0}, [r1]! *)
  0xf4212a0d; (* vld1.8 {d2, d3}, [r1]! *)
  0xf4214a0d; (* vld1.8 {d4, d5}, [r1]! *)
  0xe2811008; (* add r1, r1, #8 *)
  0xf421670d; (* vld1.8 {d6}, [r1]! *)
  0xf4218a0d; (* vld1.8 {d8, d9}, [r1]! *)
  0xf421aa0d; (* vld1.8 {d10, d11}, [r1]! *)
  0xf280ce7f; (* vmov.i64 q6, #0xffffffff *)
  0xf280ee71; (* vmov.i64 q7, #0xff *)
  0xf4600a2d; (* vld1.8 {d16, d17}, [r0:128]! *)
  0xf4602a2d; (* vld1.8 {d18, d19}, [r0:128]! *)
  0xf460471f; (* vld1.8 {d20}, [r0:64] *)
  0xe2400020; (* sub r0, r0, #32 *)
  0xf3bac0dc; (* vshr.u64 q6, q6, #0x6 *)
  0xf3b9e0de; (* vshr.u64 q7, q7, #0x7 *)
  0xf2e26552; (* vshl.i32 q11, q1, #0x2 *)
  0xf2e28554; (* vshl.i32 q12, q2, #0x2 *)
  0xf26668c2; (* vadd.i32 q11, q11, q1 *)
  0xf26888c4; (* vadd.i32 q12, q12, q2 *)
  0xf298e5de; (* vshl.i64 q7, q7, #0x18 *)
  0xf2e2a558; (* vshl.i32 q13, q4, #0x2 *)
  0xf2e2c55a; (* vshl.i32 q14, q5, #0x2 *)
  0xf26aa8c8; (* vadd.i32 q13, q13, q4 *)
  0xf26cc8ca; (* vadd.i32 q14, q14, q5 *)
  0xe28d1000; (* add r1, sp, #0 *)
  0xf401ea2f; (* vst1.8 {d14, d15}, [r1:128] *)
  0xf26ee15e; (* vorr q15, q7, q7 *)
  0xf22ee15e; (* vorr q7, q7, q7 *)
  0xe28d1010; (* add r1, sp, #16 *)
  0xf4010a2f; (* vst1.8 {d0, d1}, [r1:128] *)
  0xe28d1020; (* add r1, sp, #32 *)
  0xf4012a2f; (* vst1.8 {d2, d3}, [r1:128] *)
  0xe28d1030; (* add r1, sp, #48 *)
  0xf4014a2f; (* vst1.8 {d4, d5}, [r1:128] *)
  0xe28d1060; (* add r1, sp, #96 *)
  0xf4016a2f; (* vst1.8 {d6, d7}, [r1:128] *)
  0xe28d1070; (* add r1, sp, #112 *)
  0xf4018a2f; (* vst1.8 {d8, d9}, [r1:128] *)
  0xe28d1080; (* add r1, sp, #128 *)
  0xf401aa2f; (* vst1.8 {d10, d11}, [r1:128] *)
  0xe28d1040; (* add r1, sp, #64 *)
  0xf4416a2f; (* vst1.8 {d22, d23}, [r1:128] *)
  0xe28d1050; (* add r1, sp, #80 *)
  0xf4418a2f; (* vst1.8 {d24, d25}, [r1:128] *)
  0xe28d1090; (* add r1, sp, #144 *)
  0xf441aa2f; (* vst1.8 {d26, d27}, [r1:128] *)
  0xe28d10a0; (* add r1, sp, #160 *)
  0xf441ca2f; (* vst1.8 {d28, d29}, [r1:128] *)
  0xe3530040; (* cmp r3, #64 *)
  0x9a000087; (* bls 0x2fc *)
  0xe2821020; (* add r1, r2, #32 *)
  0xf4210a0d; (* vld1.8 {d0, d1}, [r1]! *)
  0xf4212a0d; (* vld1.8 {d2, d3}, [r1]! *)
  0xf3e0e88b; (* vmlal.u32 q15, d16, d11 *)
  0xe28d2070; (* add r2, sp, #112 *)
  0xf4224a2f; (* vld1.8 {d4, d5}, [r2:128] *)
  0xf3e1e88a; (* vmlal.u32 q15, d17, d10 *)
  0xe28d2060; (* add r2, sp, #96 *)
  0xf4226a2f; (* vld1.8 {d6, d7}, [r2:128] *)
  0xf3e2e885; (* vmlal.u32 q15, d18, d5 *)
  0xf3ba1083; (* vtrn.32 d1, d3 *)
  0xf3e3e884; (* vmlal.u32 q15, d19, d4 *)
  0xf3e4e886; (* vmlal.u32 q15, d20, d6 *)
  0xf3b28a13; (* vshll.u32 q4, d3, #0x12 *)
  0xf3ba0082; (* vtrn.32 d0, d2 *)
  0xf3a0888a; (* vmlal.u32 q4, d16, d10 *)
  0xf3a18885; (* vmlal.u32 q4, d17, d5 *)
  0xf2bee400; (* vext.32 d14, d14, d0, #0x1 *)
  0xf3a28884; (* vmlal.u32 q4, d18, d4 *)
  0xe2411040; (* sub r1, r1, #64 *)
  0xf3a38886; (* vmlal.u32 q4, d19, d6 *)
  0xe28d20a0; (* add r2, sp, #160 *)
  0xf422aa2f; (* vld1.8 {d10, d11}, [r2:128] *)
  0xf3a4888b; (* vmlal.u32 q4, d20, d11 *)
  0xf3b8e04e; (* vrev64.32 q7, q7 *)
  0xf3ecaa11; (* vshll.u32 q13, d1, #0xc *)
  0xf4616a0d; (* vld1.8 {d22, d23}, [r1]! *)
  0xf3e0a885; (* vmlal.u32 q13, d16, d5 *)
  0xf3e1a884; (* vmlal.u32 q13, d17, d4 *)
  0xf3e2a886; (* vmlal.u32 q13, d18, d6 *)
  0xf3e3a88b; (* vmlal.u32 q13, d19, d11 *)
  0xf3e4a88a; (* vmlal.u32 q13, d20, d10 *)
  0xf2b0f40f; (* vext.32 d15, d0, d15, #0x1 *)
  0xf3e6ca12; (* vshll.u32 q14, d2, #0x6 *)
  0xf3e0c884; (* vmlal.u32 q14, d16, d4 *)
  0xf3e1c886; (* vmlal.u32 q14, d17, d6 *)
  0xf3e2c88b; (* vmlal.u32 q14, d18, d11 *)
  0xf3e3c88a; (* vmlal.u32 q14, d19, d10 *)
  0xe28d2090; (* add r2, sp, #144 *)
  0xf4220a2f; (* vld1.8 {d0, d1}, [r2:128] *)
  0xf3e4c881; (* vmlal.u32 q14, d20, d1 *)
  0xf4212a0d; (* vld1.8 {d2, d3}, [r1]! *)
  0xe2811020; (* add r1, r1, #32 *)
  0xf3a4e880; (* vmlal.u32 q7, d20, d0 *)
  0xf3a2e88a; (* vmlal.u32 q7, d18, d10 *)
  0xf3b22027; (* vswp d2, d23 *)
  0xf3a3e881; (* vmlal.u32 q7, d19, d1 *)
  0xf3a0e886; (* vmlal.u32 q7, d16, d6 *)
  0xf39860d2; (* vshr.u64 q3, q1, #0x28 *)
  0xf2b60482; (* vext.32 d0, d22, d2, #0x1 *)
  0xf2f23812; (* vshrn.i64 d19, q1, #0xe *)
  0xf2b71483; (* vext.32 d1, d23, d3, #0x1 *)
  0xf2e65836; (* vshrn.i64 d21, q11, #0x1a *)
  0xf2f644a6; (* vext.32 d20, d22, d22, #0x1 *)
  0xf3a1e88b; (* vmlal.u32 q7, d17, d11 *)
  0xf2f444a7; (* vext.32 d20, d20, d23, #0x1 *)
  0xf2ec2810; (* vshrn.i64 d18, q0, #0x14 *)
  0xf3ba6087; (* vtrn.32 d6, d7 *)
  0xf3c7477c; (* vbic.i32 q10, #0xfc000000 *)
  0xe28d2030; (* add r2, sp, #48 *)
  0xf4224a2f; (* vld1.8 {d4, d5}, [r2:128] *)
  0xf3c7277c; (* vbic.i32 q9, #0xfc000000 *)
  0xe28d2020; (* add r2, sp, #32 *)
  0xf4222a2f; (* vld1.8 {d2, d3}, [r2:128] *)
  0xf2806751; (* vorr.i32 q3, #0x1000000 *)
  0xe28d2010; (* add r2, sp, #16 *)
  0xf4220a2f; (* vld1.8 {d0, d1}, [r2:128] *)
  0xf3e4e885; (* vmlal.u32 q15, d20, d5 *)
  0xf3e5e884; (* vmlal.u32 q15, d21, d4 *)
  0xf3e2e883; (* vmlal.u32 q15, d18, d3 *)
  0xf3e3e882; (* vmlal.u32 q15, d19, d2 *)
  0xf3e6e800; (* vmlal.u32 q15, d6, d0 *)
  0xe28d2050; (* add r2, sp, #80 *)
  0xf4628a2f; (* vld1.8 {d24, d25}, [r2:128] *)
  0xf3a48884; (* vmlal.u32 q4, d20, d4 *)
  0xf3a58883; (* vmlal.u32 q4, d21, d3 *)
  0xf3a28882; (* vmlal.u32 q4, d18, d2 *)
  0xf3a38880; (* vmlal.u32 q4, d19, d0 *)
  0xf3a68829; (* vmlal.u32 q4, d6, d25 *)
  0xe28d2040; (* add r2, sp, #64 *)
  0xf4626a2f; (* vld1.8 {d22, d23}, [r2:128] *)
  0xf3a6e826; (* vmlal.u32 q7, d6, d22 *)
  0xf3a2e8a8; (* vmlal.u32 q7, d18, d24 *)
  0xf3a3e8a7; (* vmlal.u32 q7, d19, d23 *)
  0xf3a4e880; (* vmlal.u32 q7, d20, d0 *)
  0xf3a5e8a9; (* vmlal.u32 q7, d21, d25 *)
  0xf3e4c882; (* vmlal.u32 q14, d20, d2 *)
  0xf3e5c880; (* vmlal.u32 q14, d21, d0 *)
  0xf3e2c8a9; (* vmlal.u32 q14, d18, d25 *)
  0xf3e3c8a8; (* vmlal.u32 q14, d19, d24 *)
  0xf3e6c827; (* vmlal.u32 q14, d6, d23 *)
  0xf3e4a883; (* vmlal.u32 q13, d20, d3 *)
  0xf3e5a882; (* vmlal.u32 q13, d21, d2 *)
  0xf3e2a880; (* vmlal.u32 q13, d18, d0 *)
  0xf3e3a8a9; (* vmlal.u32 q13, d19, d25 *)
  0xf3e6a828; (* vmlal.u32 q13, d6, d24 *)
  0xe28d2000; (* add r2, sp, #0 *)
  0xf3a660de; (* vshr.u64 q3, q7, #0x1a *)
  0xe2433040; (* sub r3, r3, #64 *)
  0xf20ea15c; (* vand q5, q7, q6 *)
  0xf23c68c6; (* vadd.i64 q3, q14, q3 *)
  0xf3a6e0d8; (* vshr.u64 q7, q4, #0x1a *)
  0xf208815c; (* vand q4, q4, q6 *)
  0xf23ee8ce; (* vadd.i64 q7, q15, q7 *)
  0xf462ea2f; (* vld1.8 {d30, d31}, [r2:128] *)
  0xf3e600d6; (* vshr.u64 q8, q3, #0x1a *)
  0xf206615c; (* vand q3, q3, q6 *)
  0xf3e620de; (* vshr.u64 q9, q7, #0x1a *)
  0xf27a08e0; (* vadd.i64 q8, q13, q8 *)
  0xf24e415c; (* vand q10, q7, q6 *)
  0xf23aa862; (* vadd.i64 q5, q5, q9 *)
  0xf422ea2f; (* vld1.8 {d14, d15}, [r2:128] *)
  0xe28d2080; (* add r2, sp, #128 *)
  0xf2c225f2; (* vshl.i64 q9, q9, #0x2 *)
  0xf3e6a0f0; (* vshr.u64 q13, q8, #0x1a *)
  0xf27ac862; (* vadd.i64 q14, q5, q9 *)
  0xf422aa2f; (* vld1.8 {d10, d11}, [r2:128] *)
  0xf24021dc; (* vand q9, q8, q6 *)
  0xf238886a; (* vadd.i64 q4, q4, q13 *)
  0xe2811020; (* add r1, r1, #32 *)
  0xf3e6a0fc; (* vshr.u64 q13, q14, #0x1a *)
  0xf3fa20a3; (* vtrn.32 d18, d19 *)
  0xf24c01dc; (* vand q8, q14, q6 *)
  0xf236686a; (* vadd.i64 q3, q3, q13 *)
  0xf3e6a0d8; (* vshr.u64 q13, q4, #0x1a *)
  0xf3fa00a1; (* vtrn.32 d16, d17 *)
  0xf208815c; (* vand q4, q4, q6 *)
  0xf3ba6087; (* vtrn.32 d6, d7 *)
  0xf27448ea; (* vadd.i64 q10, q10, q13 *)
  0xf3ba8089; (* vtrn.32 d8, d9 *)
  0xf2f61006; (* vext.32 d17, d6, d6, #0x0 *)
  0xf2f83008; (* vext.32 d19, d8, d8, #0x0 *)
  0xf3fa40a5; (* vtrn.32 d20, d21 *)
  0xe3530040; (* cmp r3, #64 *)
  0x8affff79; (* bhi 0xe0 *)
  0xe2412020; (* sub r2, r1, #32 *)
  0xe3530020; (* cmp r3, #32 *)
  0x9a000045; (* bls 0x41c *)
  0xe28d1000; (* add r1, sp, #0 *)
  0xf4218a2f; (* vld1.8 {d8, d9}, [r1:128] *)
  0xf421aa2f; (* vld1.8 {d10, d11}, [r1:128] *)
  0xf422ea0d; (* vld1.8 {d14, d15}, [r2]! *)
  0xf3a08885; (* vmlal.u32 q4, d16, d5 *)
  0xf462aa0d; (* vld1.8 {d26, d27}, [r2]! *)
  0xf3a18884; (* vmlal.u32 q4, d17, d4 *)
  0xf2ba640e; (* vext.32 d6, d10, d14, #0x1 *)
  0xf3a28883; (* vmlal.u32 q4, d18, d3 *)
  0xf2ba742a; (* vext.32 d7, d10, d26, #0x1 *)
  0xf3a38882; (* vmlal.u32 q4, d19, d2 *)
  0xf3b86046; (* vrev64.32 q3, q3 *)
  0xf3a48880; (* vmlal.u32 q4, d20, d0 *)
  0xf3a468a6; (* vmlal.u32 q3, d20, d22 *)
  0xf3a268a8; (* vmlal.u32 q3, d18, d24 *)
  0xf3a368a7; (* vmlal.u32 q3, d19, d23 *)
  0xf3bae0ea; (* vtrn.32 q7, q13 *)
  0xf3a06880; (* vmlal.u32 q3, d16, d0 *)
  0xf3b2aa3b; (* vshll.u32 q5, d27, #0x12 *)
  0xf3a168a9; (* vmlal.u32 q3, d17, d25 *)
  0xf3a0a884; (* vmlal.u32 q5, d16, d4 *)
  0xf3a1a883; (* vmlal.u32 q5, d17, d3 *)
  0xf3a2a882; (* vmlal.u32 q5, d18, d2 *)
  0xf3a3a880; (* vmlal.u32 q5, d19, d0 *)
  0xf3e6aa3a; (* vshll.u32 q13, d26, #0x6 *)
  0xf3a4a8a9; (* vmlal.u32 q5, d20, d25 *)
  0xf3e0a882; (* vmlal.u32 q13, d16, d2 *)
  0xf3e1a880; (* vmlal.u32 q13, d17, d0 *)
  0xf3e2a8a9; (* vmlal.u32 q13, d18, d25 *)
  0xf3e3a8a8; (* vmlal.u32 q13, d19, d24 *)
  0xf3acea1f; (* vshll.u32 q7, d15, #0xc *)
  0xf3e4a8a7; (* vmlal.u32 q13, d20, d23 *)
  0xf3a0e883; (* vmlal.u32 q7, d16, d3 *)
  0xf3a1e882; (* vmlal.u32 q7, d17, d2 *)
  0xf3a2e880; (* vmlal.u32 q7, d18, d0 *)
  0xf3a3e8a9; (* vmlal.u32 q7, d19, d25 *)
  0xf3a4e8a8; (* vmlal.u32 q7, d20, d24 *)
  0xf3e600d6; (* vshr.u64 q8, q3, #0x1a *)
  0xf206615c; (* vand q3, q3, q6 *)
  0xf27a08e0; (* vadd.i64 q8, q13, q8 *)
  0xf3e620da; (* vshr.u64 q9, q5, #0x1a *)
  0xf20aa15c; (* vand q5, q5, q6 *)
  0xf2388862; (* vadd.i64 q4, q4, q9 *)
  0xf3e620f0; (* vshr.u64 q9, q8, #0x1a *)
  0xf24041dc; (* vand q10, q8, q6 *)
  0xf3e600d8; (* vshr.u64 q8, q4, #0x1a *)
  0xf23ee862; (* vadd.i64 q7, q7, q9 *)
  0xf208815c; (* vand q4, q4, q6 *)
  0xf2366860; (* vadd.i64 q3, q3, q8 *)
  0xf2c205f0; (* vshl.i64 q8, q8, #0x2 *)
  0xf3e6a0de; (* vshr.u64 q13, q7, #0x1a *)
  0xf2366860; (* vadd.i64 q3, q3, q8 *)
  0xf24e215c; (* vand q9, q7, q6 *)
  0xf23aa86a; (* vadd.i64 q5, q5, q13 *)
  0xf3a6e0d6; (* vshr.u64 q7, q3, #0x1a *)
  0xf246015c; (* vand q8, q3, q6 *)
  0xf23468ce; (* vadd.i64 q3, q10, q7 *)
  0xf3a6e0da; (* vshr.u64 q7, q5, #0x1a *)
  0xf20aa15c; (* vand q5, q5, q6 *)
  0xf278484e; (* vadd.i64 q10, q4, q7 *)
  0xe2433020; (* sub r3, r3, #32 *)
  0xf3fa00a1; (* vtrn.32 d16, d17 *)
  0xf3fa20a3; (* vtrn.32 d18, d19 *)
  0xf3ba6087; (* vtrn.32 d6, d7 *)
  0xf3baa08b; (* vtrn.32 d10, d11 *)
  0xf3fa40a5; (* vtrn.32 d20, d21 *)
  0xf2f61006; (* vext.32 d17, d6, d6, #0x0 *)
  0xf2fa300a; (* vext.32 d19, d10, d10, #0x0 *)
  0xe3530020; (* cmp r3, #32 *)
  0x8affffb9; (* bhi 0x304 *)
  0xf4400a0d; (* vst1.8 {d16, d17}, [r0]! *)
  0xf4402a0d; (* vst1.8 {d18, d19}, [r0]! *)
  0xf440470f; (* vst1.8 {d20}, [r0] *)
  0xe1a00003; (* mov r0, r3 *)
  0xe1a0d00c; (* mov sp, r12 *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe12fff1e; (* bx lr *)
  (* openssl_poly1305_neon2_addmulmod *)
  0xe24dd000; (* sub sp, sp, #0 *)
  0xf2800e7f; (* vmov.i64 q0, #0xffffffff *)
  0xf4222a2d; (* vld1.8 {d2, d3}, [r2:128]! *)
  0xf2a24552; (* vshl.i32 q2, q1, #0x2 *)
  0xf4226a2d; (* vld1.8 {d6, d7}, [r2:128]! *)
  0xf2e20556; (* vshl.i32 q8, q3, #0x2 *)
  0xf462271f; (* vld1.8 {d18}, [r2:64] *)
  0xf2e24572; (* vshl.i32 q10, q9, #0x2 *)
  0xf4616a2d; (* vld1.8 {d22, d23}, [r1:128]! *)
  0xf2244842; (* vadd.i32 q2, q2, q1 *)
  0xf4618a2d; (* vld1.8 {d24, d25}, [r1:128]! *)
  0xf26008c6; (* vadd.i32 q8, q8, q3 *)
  0xf26448e2; (* vadd.i32 q10, q10, q9 *)
  0xf463aa2d; (* vld1.8 {d26, d27}, [r3:128]! *)
  0xf26668ea; (* vadd.i32 q11, q11, q13 *)
  0xf463aa2d; (* vld1.8 {d26, d27}, [r3:128]! *)
  0xf26888ea; (* vadd.i32 q12, q12, q13 *)
  0xf461a71f; (* vld1.8 {d26}, [r1:64] *)
  0xf3ba00d0; (* vshr.u64 q0, q0, #0x6 *)
  0xf463c71f; (* vld1.8 {d28}, [r3:64] *)
  0xf26aa8ec; (* vadd.i32 q13, q13, q14 *)
  0xf3e6cc82; (* vmull.u32 q14, d22, d2 *)
  0xf3e7c8a4; (* vmlal.u32 q14, d23, d20 *)
  0xf3e8c8a1; (* vmlal.u32 q14, d24, d17 *)
  0xf3e9c8a0; (* vmlal.u32 q14, d25, d16 *)
  0xf3eac885; (* vmlal.u32 q14, d26, d5 *)
  0xf3a64c83; (* vmull.u32 q2, d22, d3 *)
  0xf3a74882; (* vmlal.u32 q2, d23, d2 *)
  0xf3a848a4; (* vmlal.u32 q2, d24, d20 *)
  0xf3a948a1; (* vmlal.u32 q2, d25, d17 *)
  0xf3aa48a0; (* vmlal.u32 q2, d26, d16 *)
  0xf3e6ec86; (* vmull.u32 q15, d22, d6 *)
  0xf3e7e883; (* vmlal.u32 q15, d23, d3 *)
  0xf3e8e882; (* vmlal.u32 q15, d24, d2 *)
  0xf3e9e8a4; (* vmlal.u32 q15, d25, d20 *)
  0xf3eae8a1; (* vmlal.u32 q15, d26, d17 *)
  0xf3e60c87; (* vmull.u32 q8, d22, d7 *)
  0xf3e70886; (* vmlal.u32 q8, d23, d6 *)
  0xf3e80883; (* vmlal.u32 q8, d24, d3 *)
  0xf3e90882; (* vmlal.u32 q8, d25, d2 *)
  0xf3ea08a4; (* vmlal.u32 q8, d26, d20 *)
  0xf3e62ca2; (* vmull.u32 q9, d22, d18 *)
  0xf3e72887; (* vmlal.u32 q9, d23, d7 *)
  0xf3e82886; (* vmlal.u32 q9, d24, d6 *)
  0xf3e92883; (* vmlal.u32 q9, d25, d3 *)
  0xf3ea2882; (* vmlal.u32 q9, d26, d2 *)
  0xf3a620fc; (* vshr.u64 q1, q14, #0x1a *)
  0xf20c61d0; (* vand q3, q14, q0 *)
  0xf2342842; (* vadd.i64 q1, q2, q1 *)
  0xf3a640f0; (* vshr.u64 q2, q8, #0x1a *)
  0xf24001d0; (* vand q8, q8, q0 *)
  0xf23248c4; (* vadd.i64 q2, q9, q2 *)
  0xf3e620d2; (* vshr.u64 q9, q1, #0x1a *)
  0xf2022150; (* vand q1, q1, q0 *)
  0xf3e640d4; (* vshr.u64 q10, q2, #0x1a *)
  0xf27e28e2; (* vadd.i64 q9, q15, q9 *)
  0xf2044150; (* vand q2, q2, q0 *)
  0xf2366864; (* vadd.i64 q3, q3, q10 *)
  0xf2c245f4; (* vshl.i64 q10, q10, #0x2 *)
  0xf3e660f2; (* vshr.u64 q11, q9, #0x1a *)
  0xf2366864; (* vadd.i64 q3, q3, q10 *)
  0xf24221d0; (* vand q9, q9, q0 *)
  0xf27008e6; (* vadd.i64 q8, q8, q11 *)
  0xf3e640d6; (* vshr.u64 q10, q3, #0x1a *)
  0xf3fa20a3; (* vtrn.32 d18, d19 *)
  0xf2066150; (* vand q3, q3, q0 *)
  0xf2322864; (* vadd.i64 q1, q1, q10 *)
  0xf3e640f0; (* vshr.u64 q10, q8, #0x1a *)
  0xf3ba6087; (* vtrn.32 d6, d7 *)
  0xf20001d0; (* vand q0, q8, q0 *)
  0xf3ba2083; (* vtrn.32 d2, d3 *)
  0xf2344864; (* vadd.i64 q2, q2, q10 *)
  0xf3ba0081; (* vtrn.32 d0, d1 *)
  0xf2b27002; (* vext.32 d7, d2, d2, #0x0 *)
  0xf2f03000; (* vext.32 d19, d0, d0, #0x0 *)
  0xf3ba4085; (* vtrn.32 d4, d5 *)
  0xf4006a2d; (* vst1.8 {d6, d7}, [r0:128]! *)
  0xf4402a2d; (* vst1.8 {d18, d19}, [r0:128]! *)
  0xf400471f; (* vst1.8 {d4}, [r0:64] *)
  0xe28dd000; (* add sp, sp, #0 *)
  0xe12fff1e; (* bx lr *)
];;

let () =
  let entry = load_file "armv7/poly1305_arm.offset" in
  if int_of_string (String.trim (Bytes.to_string entry)) <> 0x438 then
    failwith "poly1305_arm: unexpected openssl_poly1305_neon2_addmulmod entry";;

let POLY1305_ARM_EXEC = AARCH32_MK_EXEC_RULE poly1305_arm_mc;;

(* Only the first ten words of each Fe1305x2 are accessed. The trace also
   covers the in-place call from finish, where the output and x coincide. *)
let OPENSSL_POLY1305_NEON2_ADDMULMOD_SAFE = prove
 (`exists f_events.
     forall e r x y c pc returnaddress.
       aligned 16 r /\ aligned 16 x /\ aligned 16 y /\ aligned 16 c /\
       aarch32_nowrap r 40 /\ aarch32_nowrap x 40 /\
       aarch32_nowrap y 40 /\ aarch32_nowrap c 40 /\
       nonoverlapping (word pc,0x57c) (r,40) /\ aarch32_bx_target returnaddress
       ==> ensures aarch32
         (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
              read PC s = word (pc + 0x438) /\ read LR s = returnaddress /\
              C_ARGUMENTS [r; x; y; c] s /\ read events s = e)
         (\s. read PC s = returnaddress /\
              exists e2. read events s = APPEND e2 e /\
                         e2 = f_events r x y c pc returnaddress /\
                         memaccess_inbounds e2 [x,40; y,40; c,40] [r,40])
         (\s s'. true)`,
  REWRITE_TAC[C_ARGUMENTS; fst POLY1305_ARM_EXEC; NONOVERLAPPING_CLAUSES] THEN
  META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC POLY1305_ARM_EXEC (1--81) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let poly1305_pair32 = new_definition
 `poly1305_pair32 a b = word_join (word b:int32) (word a:int32):int64`;;

let poly1305_pair64 = new_definition
 `poly1305_pair64 a b = word_join (word b:int64) (word a:int64):int128`;;

let poly1305_memory = new_definition
 `poly1305_memory p (a0,a1,a2,a3,a4) (b0,b1,b2,b3,b4) s <=>
    read (memory :> bytes64 p) s = poly1305_pair32 a0 b0 /\
    read (memory :> bytes64 (word_add p (word 8))) s = poly1305_pair32 a1 b1 /\
    read (memory :> bytes64 (word_add p (word 16))) s = poly1305_pair32 a2 b2 /\
    read (memory :> bytes64 (word_add p (word 24))) s = poly1305_pair32 a3 b3 /\
    read (memory :> bytes64 (word_add p (word 32))) s = poly1305_pair32 a4 b4`;;

let poly1305_products = new_definition
 `poly1305_products (a0,a1,a2,a3,a4) (b0,b1,b2,b3,b4) s <=>
    read Q14 s = poly1305_pair64 a0 b0 /\ read Q2 s = poly1305_pair64 a1 b1 /\
    read Q15 s = poly1305_pair64 a2 b2 /\ read Q8 s = poly1305_pair64 a3 b3 /\
    read Q9 s = poly1305_pair64 a4 b4`;;

(* Keep each register as a pair of natural-number lanes. Truncations are
   discharged using bounds on the inputs of the current straight-line run. *)
let POLY1305_LANE_RULES =
  [GSYM WORD_ADD; GSYM WORD_MUL; WORD_SHL_WORD; WORD_ZX_WORD;
   DIMINDEX_32; DIMINDEX_64; ADD_CLAUSES; MULT_CLAUSES] @
  CONJUNCTS WORD_SUBWORD_AND;;

let POLY1305_LANE_CONV =
  TOP_DEPTH_CONV (WORD_SIMPLE_SUBWORD_CONV ORELSEC WORD_RED_CONV ORELSEC
                  GEN_REWRITE_CONV I POLY1305_LANE_RULES ORELSEC NUM_RED_CONV);;

let POLY1305_STEPS_TAC ns =
  MAP_EVERY (fun n ->
    AARCH32_STEPS_TAC POLY1305_ARM_EXEC [n] THEN
    RULE_ASSUM_TAC (fun th -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const(q,_)),_)),_)
        when String.starts_with ~prefix:"Q" q ->
        CONV_RULE (RAND_CONV POLY1305_LANE_CONV) th
      | _ -> th)) ns;;

let POLY1305_EXACT_PRODUCTS = prove
 (`!pc r x y c xa xb ya yb ca cb.
     aligned 16 x /\ aligned 16 y /\ aligned 16 c /\
     aarch32_nowrap x 40 /\ aarch32_nowrap y 40 /\ aarch32_nowrap c 40 /\
     poly1305_bounded 28 (poly1305_add26 xa ca) /\
     poly1305_bounded 28 (poly1305_add26 xb cb) /\
     poly1305_bounded 27 ya /\ poly1305_bounded 27 yb
     ==> ensures aarch32
        (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
             read PC s = word (pc+0x438) /\ C_ARGUMENTS [r;x;y;c] s /\
             poly1305_memory x xa xb s /\ poly1305_memory y ya yb s /\
             poly1305_memory c ca cb s)
        (\s. read PC s = word (pc+0x4f0) /\
             read Q0 s = poly1305_pair64 (2 EXP 26 - 1) (2 EXP 26 - 1) /\
             poly1305_products (poly1305_convolution (poly1305_add26 xa ca) ya)
                               (poly1305_convolution (poly1305_add26 xb cb) yb) s)
        (MAYCHANGE [PC; R1; R2; R3] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
         MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM; C_ARGUMENTS; poly1305_add26; poly1305_memory;
              poly1305_pair32; poly1305_products; poly1305_pair64;
              poly1305_convolution; poly1305_bounded; fst POLY1305_ARM_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_PRESERVED_TAC "initial_sp" `SP` THEN
  GHOST_INTRO_TAC `q9:int128` `read Q9` THEN
  GHOST_INTRO_TAC `q13:int128` `read Q13` THEN
  GHOST_INTRO_TAC `q14:int128` `read Q14` THEN
  ENSURES_INIT_TAC "s0" THEN POLY1305_STEPS_TAC (1--46) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC POLY1305_LANE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  W(fun (asl,w) ->
    let ths = map snd asl in
    let fits tm =
      match tm with
      | Comb(Comb(Const("MOD",_),x),k) when k = `4294967296` ->
        let hs = filter (is_binary "<" o concl) ths in
        let ith = ARITH_RULE (itlist (curry mk_imp) (map concl hs) (mk_binary "<" (x,k))) in
        MATCH_MP MOD_LT (rev_itlist (fun h th -> MP th h) hs ith)
      | _ -> failwith "not a 32-bit lane" in
    CONV_TAC (DEPTH_CONV fits)) THEN
  REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_REDUCE_CONV) THEN
  TRY REFL_TAC THEN TRY (CONV_TAC WORD_RULE) THEN
  TRY (BINOP_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING) THEN
  MONOTONE_MAYCHANGE_TAC);;

let POLY1305_AND26 = CONV_RULE NUM_REDUCE_CONV
  (SPECL [`x:N word`;`26`] (CONJUNCT1 WORD_AND_MASK_WORD));;

let POLY1305_LOW32 = prove
 (`!n. word_subword (word n:int64) (0,32):int32 = word n`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_64; DIMINDEX_32;
              EXP; DIV_1; MOD_MOD_EXP_MIN; ARITH_RULE `MIN 32 32 = 32`;
              ARITH_RULE `MIN 64 32 = 32`]);;

let POLY1305_AND_JOIN = prove
 (`!(x:int64) (y:int64) (a:int64) (b:int64).
    word_and (word_join x y:int128) (word_join a b) =
      word_join (word_and x a) (word_and y b)`,
  CONV_TAC WORD_BLAST);;

let POLY1305_CARRY_STEPS_TAC ns =
  let conv = TOP_DEPTH_CONV (WORD_SIMPLE_SUBWORD_CONV ORELSEC WORD_RED_CONV ORELSEC
    GEN_REWRITE_CONV I ([POLY1305_LOW32; POLY1305_AND_JOIN; POLY1305_AND26;
                         word_ushr; VAL_WORD] @ POLY1305_LANE_RULES) ORELSEC NUM_RED_CONV) in
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC POLY1305_ARM_EXEC [n] THEN
    RULE_ASSUM_TAC (fun th -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const(q,_)),_)),_)
        when String.starts_with ~prefix:"Q" q -> CONV_RULE (RAND_CONV conv) th
      | _ -> th)) ns;;

let POLY1305_STORE_CARRY = prove
 (`!pc r a b ret. aligned 16 r /\ aarch32_nowrap r 40 /\
     nonoverlapping (word pc,0x57c) (r,40) /\ aarch32_bx_target ret /\
     poly1305_bounded 62 a /\ poly1305_bounded 62 b ==>
      ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
            read PC s = word(pc+0x4f0) /\ read LR s = ret /\ read R0 s = r /\
            read Q0 s = poly1305_pair64 (2 EXP 26 - 1) (2 EXP 26 - 1) /\
            poly1305_products a b s)
       (\s. read PC s = ret /\ poly1305_memory r (poly1305_carry26 a) (poly1305_carry26 b) s)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,40)])`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_memory; poly1305_pair32; poly1305_products;
              poly1305_pair64; poly1305_bounded; poly1305_carry26; LET_DEF; LET_END_DEF;
              NONOVERLAPPING_CLAUSES; fst POLY1305_ARM_EXEC;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_PRESERVED_TAC "initial_sp" `SP` THEN ENSURES_INIT_TAC "s0" THEN
  POLY1305_CARRY_STEPS_TAC (1--35) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  W(fun (asl,w) ->
    let hs = filter (is_binary "<" o concl) (map snd asl) in
    let fits tm = match tm with
      | Comb(Comb(Const("MOD",_),x),k) when k = `18446744073709551616` || k = `4294967296` ->
        let facts = filter (fun th -> intersect (frees x) (frees(concl th)) <> []) hs in
        let ith = ARITH_RULE (itlist (curry mk_imp) (map concl facts) (mk_binary "<" (x,k))) in
        MATCH_MP MOD_LT (rev_itlist (fun h th -> MP th h) facts ith)
      | _ -> failwith "not a fixed-width lane" in
    CONV_TAC (DEPTH_CONV fits)) THEN
  CONV_TAC POLY1305_LANE_CONV THEN
  CONV_TAC (DEPTH_CONV (CHANGED_CONV NUM_NORMALIZE_CONV)) THEN
  REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV (SPECL [`n:num`;`2`;`32`;`26`] MOD_MOD_EXP_MIN)] THEN
  REPEAT CONJ_TAC THEN TRY REFL_TAC THEN TRY (CONV_TAC WORD_RULE) THEN TRY MONOTONE_MAYCHANGE_TAC THEN
  TRY (BINOP_TAC THEN AP_TERM_TAC THEN ARITH_TAC));;

let OPENSSL_POLY1305_NEON2_ADDMULMOD_CORRECT = prove
 (`!pc ret r x y c xa xb ya yb ca cb.
   aligned 16 r /\ aligned 16 x /\ aligned 16 y /\ aligned 16 c /\
   aarch32_nowrap r 40 /\ aarch32_nowrap x 40 /\ aarch32_nowrap y 40 /\
   aarch32_nowrap c 40 /\ nonoverlapping (word pc,0x57c) (r,40) /\
   aarch32_bx_target ret /\ poly1305_bounded 28 (poly1305_add26 xa ca) /\
   poly1305_bounded 28 (poly1305_add26 xb cb) /\
   poly1305_bounded 27 ya /\ poly1305_bounded 27 yb
   ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
           read PC s = word(pc+0x438) /\ read LR s = ret /\ C_ARGUMENTS [r;x;y;c] s /\
           poly1305_memory x xa xb s /\ poly1305_memory y ya yb s /\ poly1305_memory c ca cb s)
      (\s. read PC s = ret /\
           poly1305_memory r (poly1305_addmul26 xa ya ca) (poly1305_addmul26 xb yb cb) s)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,40)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`r:int32`;`x:int32`;`y:int32`;`c:int32`;
                `xa:num#num#num#num#num`;`xb:num#num#num#num#num`;
                `ya:num#num#num#num#num`;`yb:num#num#num#num#num`;
                `ca:num#num#num#num#num`;`cb:num#num#num#num#num`] POLY1305_EXACT_PRODUCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "products") THEN
  MP_TAC(SPECL [`pc:num`;`r:int32`;`poly1305_convolution (poly1305_add26 xa ca) ya`;
                `poly1305_convolution (poly1305_add26 xb cb) yb`;`ret:int32`] POLY1305_STORE_CARRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC (prove(`!a. poly1305_bounded 60 a ==> poly1305_bounded 62 a`,
                        REWRITE_TAC[FORALL_PAIR_THM; poly1305_bounded] THEN ARITH_TAC)) THEN
    ASM_SIMP_TAC[POLY1305_CONVOLUTION_BOUND]; DISCH_THEN(LABEL_TAC "carry")] THEN
  REWRITE_TAC[poly1305_addmul26; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "products" MP_TAC THEN ASM_REWRITE_TAC[C_ARGUMENTS; fst POLY1305_ARM_EXEC] THEN
  AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s1" THEN
  REMOVE_THEN "carry" MP_TAC THEN ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                                                 SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN
  AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s2" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* The last pair is absorbed only with a suffix of 1 to 32 bytes left.
   The two branches test the public byte count. *)
let POLY1305_CMP_FLAGS = prove
 (`!n k. n < 2 EXP 32 /\ k < 2 EXP 32 ==>
    ((&(val (word n:int32)) - &k:int =
        &(val(word_sub (word n:int32) (word k)))) <=> k <= n) /\
    ((val(word_sub (word n:int32) (word k)) = 0) <=> n = k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32; MOD_LT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let POLY1305_COUNT_SUB = prove
 (`!n k. word_sub (word(k+n):int32) (word k) = word n`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let POLY1305_BLOCKS32_SAFE = prove
 (`!pc stk inp n. aligned 16 stk /\ aarch32_nowrap stk 176 /\
     aarch32_nowrap inp 32 /\ 0 < n /\ n <= 32
     ==> ?delta. !e. ensures aarch32
        (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
             read PC s = word(pc+0x304) /\ read SP s = stk /\
             read R2 s = inp /\ read R3 s = word(32+n) /\ read events s = e)
        (\s. read PC s = word(pc+0x41c) /\ read R3 s = word n /\
             read events s = APPEND delta e /\ memaccess_inbounds delta [inp,32; stk,176] [])
        (MAYCHANGE [PC; R1; R2; R3] ,,
         MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC POLY1305_ARM_EXEC (1--68) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POLY1305_COUNT_SUB]) THEN
  AARCH32_STEPS_TAC POLY1305_ARM_EXEC [69] THEN
  SUBGOAL_THEN `~((&(val(word n:int32)) - &32:int =
                       &(val(word_sub (word n:int32) (word 32)))) /\
                    ~(val(word_sub (word n:int32) (word 32)) = 0))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`;`32`] POLY1305_CMP_FLAGS) THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  AARCH32_STEPS_TAC POLY1305_ARM_EXEC [70] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC; CONV_TAC WORD_RULE]);;

(* The callee saves d8-d15 below sp, then rounds its local frame down to
   32-byte alignment. Only the first 176 bytes of that frame are accessed. *)
let POLY1305_BLOCKS_SETUP_SAFE = prove
 (`!pc sp h keys inp n.
    let saved = word_add sp (word 4294967232):int32 in
    let stk = word_and (word_add sp (word 4294967040)) (word 4294967264):int32 in
    aligned 8 sp /\ aligned 16 h /\ aligned 16 stk /\
    aarch32_nowrap h 40 /\ aarch32_nowrap keys 88 /\
    aarch32_nowrap saved 64 /\ aarch32_nowrap stk 176 /\
    nonoverlapping (word pc,0x57c) (saved,64) /\
    nonoverlapping (word pc,0x57c) (stk,176)
    ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word pc /\
           read SP s = sp /\ C_ARGUMENTS [h; keys; inp; word n] s /\ read events s = e)
      (\s. read PC s = word(pc+0xd4) /\ read SP s = stk /\ read R12 s = saved /\
           read R0 s = h /\ read R2 s = inp /\ read R3 s = word n /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [keys,88; h,40] [saved,64; stk,176])
      (MAYCHANGE [PC; SP; R0; R1; R3; R12] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(saved,64); memory :> bytes(stk,176)])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; C_ARGUMENTS; fst POLY1305_ARM_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `fp = word_and (word_add sp (word 4294967040)) (word 4294967264):int32` THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC POLY1305_ARM_EXEC (1--4) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `word_and (word_add sp (word 4294967040)) (word 4294967264):int32 = fp`]) THEN
  AARCH32_STEPS_TAC POLY1305_ARM_EXEC (5--53) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST [REFL_TAC; EXISTS_E2_TAC allowed_vars_e;
    DISCHARGE_MEMACCESS_INBOUNDS_TAC; MONOTONE_MAYCHANGE_TAC]);;


(* With 64 bytes absorbed, R1 points 32 bytes into the next group. *)
let POLY1305_BLOCKS64_BODY_SAFE = prove
 (`!pc stk inp n. aligned 16 stk /\ aarch32_nowrap stk 176 /\
     aarch32_nowrap inp 64 /\ 0 < n /\ 64+n < 2 EXP 32
     ==> ?delta. !e. ensures aarch32
        (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
             read PC s = word(pc+0xe0) /\ read SP s = stk /\
             read R1 s = word_add inp (word 32) /\ read R3 s = word(64+n) /\
             read events s = e)
        (\s. read PC s = word(pc+(if 64 < n then 0xe0 else 0x2f8)) /\ read R3 s = word n /\
             read R1 s = word_add inp (word 96) /\
             read events s = APPEND delta e /\ memaccess_inbounds delta [inp,64; stk,176] [])
        (MAYCHANGE [PC; R1; R2; R3] ,,
         MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC POLY1305_ARM_EXEC (1--132) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POLY1305_COUNT_SUB]) THEN
  AARCH32_STEPS_TAC POLY1305_ARM_EXEC [133] THEN
  SUBGOAL_THEN `((&(val(word n:int32)) - &64:int =
                      &(val(word_sub (word n:int32) (word 64)))) /\
                   ~(val(word_sub (word n:int32) (word 64)) = 0)) <=> 64 < n`
    (fun th -> ASSUME_TAC (REWRITE_RULE[] th)) THENL
   [MP_TAC(SPECL [`n:num`;`64`] POLY1305_CMP_FLAGS) THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC]; ALL_TAC] THEN
  AARCH32_STEPS_TAC POLY1305_ARM_EXEC [134] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[prove(`!q pc. word(pc + (if q then 224 else 760)):int32 =
      (if q then word(pc+224) else word(pc+760))`,
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[])] THEN REPEAT CONJ_TAC THEN
  FIRST [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC; CONV_TAC WORD_RULE]);;

(* Restore the NEON callee-save registers and return the unconsumed length. *)
let POLY1305_BLOCKS_RETURN_SAFE = prove
 (`!pc saved h n ret. aligned 4 saved /\ aarch32_nowrap saved 64 /\
     aarch32_nowrap h 40 /\ nonoverlapping (word pc,0x57c) (h,40) /\
     aarch32_bx_target ret ==> ?delta. !e. ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word(pc+0x41c) /\
            read R12 s = saved /\ read R0 s = h /\ read R3 s = word n /\ read LR s = ret /\
            read events s = e)
       (\s. read PC s = ret /\ read SP s = word_add saved (word 64) /\ read R0 s = word n /\
            read events s = APPEND delta e /\ memaccess_inbounds delta [saved,64] [h,40])
       (MAYCHANGE [PC;R0;SP] ,, MAYCHANGE [Q4;Q5;Q6;Q7] ,,
        MAYCHANGE [memory :> bytes(h,40)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst POLY1305_ARM_EXEC; NONOVERLAPPING_CLAUSES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC POLY1305_ARM_EXEC (1--7) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST [REFL_TAC; EXISTS_E2_TAC allowed_vars_e;
    DISCHARGE_MEMACCESS_INBOUNDS_TAC; MONOTONE_MAYCHANGE_TAC]);;

(* Both forward branches test the public remaining byte count. The 64-byte
   path also advances R1 to the second pair before entering its loop. *)
let poly1305_test count entry taken fall dest =
  let sets_r1 = dest <> fall in
  prove(parse_term (Printf.sprintf
   "!pc inp n e. n < 2 EXP 32 ==> ensures aarch32
     (\\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\\
          read PC s = word(pc+%d) /\\ read R2 s = inp /\\ read R3 s = word n /\\ read events s = e)
     (\\s. read PC s = word(pc+(if %d<n then %d else %d)) /\\ %s
           read events s = CONS (EventJump (word(pc+%d),word(pc+(if %d<n then %d else %d)))) e)
     (MAYCHANGE [PC%s] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
     entry count dest taken
     (if sets_r1 then Printf.sprintf "(%d<n ==> read R1 s = word_add inp (word 32)) /\\" count else "")
     (entry+4) count fall taken (if sets_r1 then ";R1" else "")),
   REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN REPEAT STRIP_TAC THEN
   ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC POLY1305_ARM_EXEC [1] THEN
   let threshold = mk_small_numeral count in
   let guard = subst [threshold,`k:num`]
    `((&(val(word n:int32)) - &k:int = &(val(word_sub (word n:int32) (word k)))) /\
      ~(val(word_sub (word n:int32) (word k))=0)) <=> k<n` in
   SUBGOAL_THEN guard ASSUME_TAC THENL
    [MP_TAC(SPECL [`n:num`;threshold] POLY1305_CMP_FLAGS) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                     DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC]; ALL_TAC] THEN
   ASM_CASES_TAC (mk_binary "<" (threshold,`n:num`)) THENL
    [AARCH32_STEPS_TAC POLY1305_ARM_EXEC (if sets_r1 then [2;3] else [2]);
     AARCH32_STEPS_TAC POLY1305_ARM_EXEC [2]] THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY (CONV_TAC WORD_RULE));;

let POLY1305_TEST64 = poly1305_test 64 0xd4 0x2fc 0xdc 0xe0;;
let POLY1305_TEST32 = poly1305_test 32 0x2fc 0x41c 0x304 0x304;;

let POLY1305_BLOCKS_TAIL_SAFE = prove
 (`!pc stk inp n. aligned 16 stk /\ aarch32_nowrap stk 176 /\ aarch32_nowrap inp n /\ n <= 64
     ==> ?delta. !e. ensures aarch32
        (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word(pc+0x2fc) /\
             read SP s = stk /\ read R2 s = inp /\ read R3 s = word n /\ read events s = e)
        (\s. read PC s = word(pc+0x41c) /\ read R3 s = word(if 32<n then n-32 else n) /\
             read events s = APPEND delta e /\ memaccess_inbounds delta [inp,n; stk,176] [])
        (MAYCHANGE [PC;R1;R2;R3] ,,
         MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n < 2 EXP 32` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `32<n` THENL
   [MP_TAC(SPECL [`pc:num`;`stk:int32`;`inp:int32`;`n-32`] POLY1305_BLOCKS32_SAFE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[aarch32_nowrap]) THEN
                    REWRITE_TAC[aarch32_nowrap] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `body:aarch32_uarch_event list` (LABEL_TAC "body")) THEN
    EXISTS_TAC `APPEND body [EventJump(word(pc+0x300),word(pc+0x304))]:aarch32_uarch_event list`;
    EXISTS_TAC `[EventJump(word(pc+0x300),word(pc+0x41c))]:aarch32_uarch_event list`] THEN
  GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`;`inp:int32`;`n:num`;`e:aarch32_uarch_event list`] POLY1305_TEST32) THEN
  ASM_REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s1" THENL
   [REMOVE_THEN "body" (MP_TAC o SPEC `read events s1`) THEN
    ASM_SIMP_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC; ARITH_RULE `32<n ==> 32+(n-32)=n`] THEN
    AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s2";
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND; MEMACCESS_INBOUNDS_APPEND] THEN
  REPEAT CONJ_TAC THEN FIRST [DISCHARGE_MEMACCESS_INBOUNDS_TAC; MONOTONE_MAYCHANGE_TAC]);;

(* A 64-byte iteration branches on the remaining length. At zero iterations,
   the instruction at 0x2f8 moves the look-ahead pointer back by 32. *)
let POLY1305_BLOCKS64_LOOP_SAFE = prove
 (`!k pc stk inp t. aligned 16 stk /\ aarch32_nowrap stk 176 /\
     aarch32_nowrap inp (64*k+t) /\ 0 < t /\ t <= 64 /\ 64*k+t < 2 EXP 32
     ==> ?delta. !e. ensures aarch32
        (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
             read PC s = word(pc + (if k=0 then 0x2f8 else 0xe0)) /\
             read SP s = stk /\ read R1 s = word_add inp (word 32) /\
             read R3 s = word(64*k+t) /\ read events s = e)
        (\s. read PC s = word(pc+0x2fc) /\ read R2 s = word_add inp (word(64*k)) /\
             read R3 s = word t /\ read events s = APPEND delta e /\
             memaccess_inbounds delta [inp,64*k+t; stk,176] [])
        (MAYCHANGE [PC; R1; R2; R3] ,,
         MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `[]:aarch32_uarch_event list` THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0;
       memaccess_inbounds_def; APPEND; ALL; SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN
    GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC POLY1305_ARM_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE) THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun ih ->
    MP_TAC(SPECL [`pc:num`;`stk:int32`;`word_add inp (word 64):int32`;`t:num`] ih)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `64*SUC k+t` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      UNDISCH_TAC `64*SUC k+t < 2 EXP 32` THEN ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tail:aarch32_uarch_event list` (LABEL_TAC "tail")) THEN
  ABBREV_TAC `rest = 64*k+t` THEN
  SUBGOAL_THEN `64*SUC k + t = 64+rest /\ 0 < rest /\ (64 < rest <=> ~(k=0))`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "rest" THEN
      MAP_EVERY UNDISCH_TAC [`0<t`;`t<=64`] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stk:int32`;`inp:int32`;`rest:num`] POLY1305_BLOCKS64_BODY_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `aarch32_nowrap (inp:int32) (64*SUC k+t)` THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
    EXPAND_TAC "rest" THEN UNDISCH_TAC `64*SUC k+t < 2 EXP 32` THEN ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `body:aarch32_uarch_event list` (LABEL_TAC "body")) THEN
  SUBGOAL_THEN `word_add (word_add inp (word 64)) (word 32):int32 = word_add inp (word 96)` ASSUME_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  ASM_CASES_TAC `k=0` THEN
  EXISTS_TAC `APPEND tail body:aarch32_uarch_event list` THEN GEN_TAC THEN
  REWRITE_TAC[NOT_SUC; SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "body" (MP_TAC o SPEC `read events s0`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s1" THEN
  REMOVE_THEN "tail" (MP_TAC o SPEC `read events s1`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ASSUME `64*k+t = rest`; ARITH] THEN
  AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s3" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND; GSYM APPEND_ASSOC] THEN
  REPEAT CONJ_TAC THEN FIRST [REFL_TAC; EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC;
    REWRITE_TAC[WORD_ADD; MULT_SUC; GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_RULE]);;

let POLY1305_BLOCKS_GROUPS_SAFE = prove
 (`!pc stk inp k t. aligned 16 stk /\ aarch32_nowrap stk 176 /\
     aarch32_nowrap inp (64*k+t) /\ (k=0 \/ 0<t) /\ t<=64 /\ 64*k+t < 2 EXP 32
     ==> ?delta. !e. ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word(pc+0xd4) /\
            read SP s = stk /\ read R2 s = inp /\ read R3 s = word(64*k+t) /\ read events s = e)
       (\s. read PC s = word(pc+0x2fc) /\ read R2 s = word_add inp (word(64*k)) /\
            read R3 s = word t /\ read events s = APPEND delta e /\
            memaccess_inbounds delta [inp,64*k+t; stk,176] [])
       (MAYCHANGE [PC;R1;R2;R3] ,,
        MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `k=0` THENL
   [EXISTS_TAC `[EventJump(word(pc+0xd8),word(pc+0x2fc))]:aarch32_uarch_event list`;
    MP_TAC(SPECL [`k:num`;`pc:num`;`stk:int32`;`inp:int32`;`t:num`] POLY1305_BLOCKS64_LOOP_SAFE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `looptrace:aarch32_uarch_event list` (LABEL_TAC "loop")) THEN
    EXISTS_TAC `APPEND looptrace [EventJump(word(pc+0xd8),word(pc+0xdc))]:aarch32_uarch_event list`] THEN
  SUBGOAL_THEN `(64 < 64*k+t) <=> ~(k=0)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`;`inp:int32`;`64*k+t`;`e:aarch32_uarch_event list`] POLY1305_TEST64) THEN
  ASM_REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s1" THENL
   [ALL_TAC;
    REMOVE_THEN "loop" (MP_TAC o SPEC `read events s1`) THEN
    ASM_REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s2"] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC; MEMACCESS_INBOUNDS_APPEND; APPEND;
                                             WORD_ADD_0; MULT_CLAUSES; ADD_CLAUSES] THEN
  REPEAT CONJ_TAC THEN FIRST [DISCHARGE_MEMACCESS_INBOUNDS_TAC; MONOTONE_MAYCHANGE_TAC]);;

(* k four-block iterations followed by at most one two-block iteration. Both
   input and stack accesses are measured from the pointers at entry. *)
let POLY1305_BLOCKS_CALL_SAFE = prove
 (`!pc sp h keys inp ret k t.
    let saved = word_add sp (word 4294967232):int32 in
    let stk = word_and (word_add sp (word 4294967040)) (word 4294967264):int32 in
    aligned 8 sp /\ aligned 16 h /\ aligned 16 stk /\ aligned 4 saved /\
    aarch32_nowrap h 40 /\ aarch32_nowrap keys 88 /\
    aarch32_nowrap saved 64 /\ aarch32_nowrap stk 176 /\
    nonoverlapping (word pc,0x57c) (saved,64) /\
    nonoverlapping (word pc,0x57c) (stk,176) /\ nonoverlapping (word pc,0x57c) (h,40) /\
    aarch32_nowrap inp (64*k+t) /\ aarch32_bx_target ret /\
    (k=0 \/ 0<t) /\ t<=64 /\ 64*k+t < 2 EXP 32
    ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word pc /\
           read SP s = sp /\ read LR s = ret /\ C_ARGUMENTS [h; keys; inp; word(64*k+t)] s /\
           read events s = e)
      (\s. read PC s = ret /\ read SP s = sp /\ read R0 s = word(if 32<t then t-32 else t) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [h,40; keys,88; inp,64*k+t; stk,176; saved,64] [h,40; stk,176; saved,64])
      (\s s'. T)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `saved = word_add sp (word 4294967232):int32` THEN
  ABBREV_TAC `stk = word_and (word_add sp (word 4294967040)) (word 4294967264):int32` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`pc:num`;`sp:int32`;`h:int32`;`keys:int32`;`inp:int32`;`64*k+t`]
        POLY1305_BLOCKS_SETUP_SAFE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `setup:aarch32_uarch_event list` (LABEL_TAC "setup")) THEN
  MP_TAC(SPECL [`pc:num`;`stk:int32`;`inp:int32`;`k:num`;`t:num`] POLY1305_BLOCKS_GROUPS_SAFE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `groups:aarch32_uarch_event list` (LABEL_TAC "groups")) THEN
  MP_TAC(SPECL [`pc:num`;`stk:int32`;`word_add inp (word (64*k)):int32`;`t:num`] POLY1305_BLOCKS_TAIL_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN
    EXISTS_TAC `64*k+t` THEN ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tail:aarch32_uarch_event list` (LABEL_TAC "tail")) THEN
  MP_TAC(SPECL [`pc:num`;`saved:int32`;`h:int32`;`if 32<t then t-32 else t`;`ret:int32`]
        POLY1305_BLOCKS_RETURN_SAFE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `epilogue:aarch32_uarch_event list` (LABEL_TAC "epilogue")) THEN
  EXISTS_TAC `APPEND epilogue (APPEND tail (APPEND groups setup)):aarch32_uarch_event list` THEN
  GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS; fst POLY1305_ARM_EXEC] THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (label,before,after) ->
    REMOVE_THEN label (MP_TAC o SPEC (parse_term ("read events "^before^":aarch32_uarch_event list"))) THEN
    ASM_REWRITE_TAC[SOME_FLAGS; C_ARGUMENTS; fst POLY1305_ARM_EXEC] THEN
    AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC after)
    ["setup","s0","s1"; "groups","s1","s2"; "tail","s2","s3"; "epilogue","s3","s4"] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC; MEMACCESS_INBOUNDS_APPEND] THEN
  REPEAT CONJ_TAC THEN FIRST [DISCHARGE_MEMACCESS_INBOUNDS_TAC; REWRITE_TAC[GSYM(ASSUME `word_add sp (word 4294967232):int32 = saved`)] THEN CONV_TAC WORD_BLAST]);;

let POLY1305_LENGTH = prove
 (`!n. ?k t. 64*k+t = n /\ (k=0 \/ 0<t) /\ t<=64 /\
         (if 32<t then t-32 else t) = (if n=0 then 0 else (n-1) MOD 32+1)`,
  GEN_TAC THEN ASM_CASES_TAC `n=0` THENL
   [MAP_EVERY EXISTS_TAC [`0`;`0`] THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`(n-1) DIV 64`;`(n-1) MOD 64+1`] THEN
  MP_TAC(SPECL [`n-1`;`64`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  ABBREV_TAC `k=(n-1) DIV 64` THEN ABBREV_TAC `t=(n-1) MOD 64` THEN STRIP_TAC THEN
  ASM_CASES_TAC `32<t+1` THENL
   [SUBGOAL_THEN `(n-1) MOD 32 = t-32` ASSUME_TAC THENL
      [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `2*k+1` THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    SUBGOAL_THEN `(n-1) MOD 32 = t` ASSUME_TAC THENL
      [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `2*k` THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* The precomputation table is two 48-byte Fe1305x2s; the last 8 bytes of
   the second entry are padding and are never accessed. *)
let OPENSSL_POLY1305_NEON2_BLOCKS_SAFE = prove
 (`!pc sp h keys inp ret n.
    let saved = word_add sp (word 4294967232):int32 in
    let stk = word_and (word_add sp (word 4294967040)) (word 4294967264):int32 in
    aligned 8 sp /\ aligned 16 h /\ aligned 16 stk /\ aligned 4 saved /\
    aarch32_nowrap h 40 /\ aarch32_nowrap keys 88 /\
    aarch32_nowrap saved 64 /\ aarch32_nowrap stk 176 /\
    nonoverlapping (word pc,0x57c) (saved,64) /\
    nonoverlapping (word pc,0x57c) (stk,176) /\ nonoverlapping (word pc,0x57c) (h,40) /\
    aarch32_nowrap inp n /\ aarch32_bx_target ret /\ n < 2 EXP 32
    ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word pc /\
           read SP s = sp /\ read LR s = ret /\ C_ARGUMENTS [h; keys; inp; word n] s /\ read events s = e)
      (\s. read PC s = ret /\ read SP s = sp /\ read R0 s = word(if n=0 then 0 else (n-1) MOD 32+1) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [h,40; keys,88; inp,n; stk,176; saved,64] [h,40; stk,176; saved,64])
      (\s s'. T)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` POLY1305_LENGTH) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`pc:num`;`sp:int32`;`h:int32`;`keys:int32`;`inp:int32`;`ret:int32`;`k:num`;`t:num`] POLY1305_BLOCKS_CALL_SAFE) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]);;

(* The blocks routine keeps each accumulator in five NEON lanes. *)
let poly1305_acc_regs = new_definition
 `poly1305_acc_regs (a0,a1,a2,a3,a4) (b0,b1,b2,b3,b4) s <=>
    read Q8 s = (word_join (poly1305_pair32 a1 b1) (poly1305_pair32 a0 b0):int128) /\
    read Q9 s = (word_join (poly1305_pair32 a3 b3) (poly1305_pair32 a2 b2):int128) /\
    (?hi:int64. read Q10 s = (word_join (hi) (poly1305_pair32 a4 b4):int128))`;;
let poly1305_r2_regs = new_definition
 `poly1305_r2_regs (a0,a1,a2,a3,a4) (b0,b1,b2,b3,b4) s <=>
    (?hi:int64. read Q0 s = (word_join (hi) (poly1305_pair32 a0 b0):int128)) /\
    read Q1 s = (word_join (poly1305_pair32 a2 b2) (poly1305_pair32 a1 b1):int128) /\
    read Q2 s = (word_join (poly1305_pair32 a4 b4) (poly1305_pair32 a3 b3):int128) /\
    read Q11 s = (word_join (poly1305_pair32 (5*a2) (5*b2)) (poly1305_pair32 (5*a1) (5*b1)):int128) /\
    read Q12 s = (word_join (poly1305_pair32 (5*a4) (5*b4)) (poly1305_pair32 (5*a3) (5*b3)):int128)`;;
let poly1305_pair_products = new_definition
 `poly1305_pair_products (a0,a1,a2,a3,a4) (b0,b1,b2,b3,b4) s <=>
    read Q3 s = poly1305_pair64 a0 b0 /\
    read Q13 s = poly1305_pair64 a1 b1 /\
    read Q7 s = poly1305_pair64 a2 b2 /\
    read Q5 s = poly1305_pair64 a3 b3 /\
    read Q4 s = poly1305_pair64 a4 b4`;;
let poly1305_msg32 = new_definition
 `poly1305_msg32 p (a0:int32,a1:int32,a2:int32,a3:int32) (b0:int32,b1:int32,b2:int32,b3:int32) s <=>
    read (memory :> bytes64 p) s = word_join a1 a0 /\
    read (memory :> bytes64 (word_add p (word 8))) s = word_join a3 a2 /\
    read (memory :> bytes64 (word_add p (word 16))) s = word_join b1 b0 /\
    read (memory :> bytes64 (word_add p (word 24))) s = word_join b3 b2`;;
let poly1305_msg_digits = new_definition
 `poly1305_msg_digits (a:int32,b:int32,c:int32,d:int32) = poly1305_block_words a b c d`;;

let poly1305_group_products = new_definition
 `poly1305_group_products (a0,a1,a2,a3,a4) (b0,b1,b2,b3,b4) s <=>
    read Q7 s = poly1305_pair64 a0 b0 /\
    read Q14 s = poly1305_pair64 a1 b1 /\
    read Q13 s = poly1305_pair64 a2 b2 /\
    read Q4 s = poly1305_pair64 a3 b3 /\
    read Q15 s = poly1305_pair64 a4 b4`;;
let poly1305_key_table = new_definition
 `poly1305_key_table stk (a0,a1,a2,a3,a4) (b0,b1,b2,b3,b4) (c0,c1,c2,c3,c4) (d0,d1,d2,d3,d4) s <=>
    read (memory :> bytes64 stk) s = word (2 EXP 24) /\
    read (memory :> bytes64 (word_add stk (word 8))) s = word (2 EXP 24) /\
    read (memory :> bytes64 (word_add stk (word 16))) s = poly1305_pair32 a0 b0 /\
    read (memory :> bytes64 (word_add stk (word 32))) s = poly1305_pair32 a1 b1 /\
    read (memory :> bytes64 (word_add stk (word 64))) s = poly1305_pair32 (5*a1) (5*b1) /\
    read (memory :> bytes64 (word_add stk (word 40))) s = poly1305_pair32 a2 b2 /\
    read (memory :> bytes64 (word_add stk (word 72))) s = poly1305_pair32 (5*a2) (5*b2) /\
    read (memory :> bytes64 (word_add stk (word 48))) s = poly1305_pair32 a3 b3 /\
    read (memory :> bytes64 (word_add stk (word 80))) s = poly1305_pair32 (5*a3) (5*b3) /\
    read (memory :> bytes64 (word_add stk (word 56))) s = poly1305_pair32 a4 b4 /\
    read (memory :> bytes64 (word_add stk (word 88))) s = poly1305_pair32 (5*a4) (5*b4) /\
    read (memory :> bytes64 (word_add stk (word 96))) s = poly1305_pair32 c0 d0 /\
    read (memory :> bytes64 (word_add stk (word 112))) s = poly1305_pair32 c1 d1 /\
    read (memory :> bytes64 (word_add stk (word 144))) s = poly1305_pair32 (5*c1) (5*d1) /\
    read (memory :> bytes64 (word_add stk (word 120))) s = poly1305_pair32 c2 d2 /\
    read (memory :> bytes64 (word_add stk (word 152))) s = poly1305_pair32 (5*c2) (5*d2) /\
    read (memory :> bytes64 (word_add stk (word 128))) s = poly1305_pair32 c3 d3 /\
    read (memory :> bytes64 (word_add stk (word 160))) s = poly1305_pair32 (5*c3) (5*d3) /\
    read (memory :> bytes64 (word_add stk (word 136))) s = poly1305_pair32 c4 d4 /\
    read (memory :> bytes64 (word_add stk (word 168))) s = poly1305_pair32 (5*c4) (5*d4)`;;
let poly1305_first_digits = new_definition
 `poly1305_first_digits (a0,a1,a2,a3,a4) (b0,b1,b2,b3,b4) s <=>
    read Q10 s = (word_join (poly1305_pair32 a1 b1) (poly1305_pair32 a0 b0):int128) /\
    read Q9 s = (word_join (poly1305_pair32 a3 b3) (poly1305_pair32 a2 b2):int128) /\
    (?hi:int64. read Q3 s = (word_join (hi) (poly1305_pair32 a4 b4):int128))`;;

let poly1305_r2_live = new_definition
 `poly1305_r2_live (a0,a1,a2,a3,a4) (b0,b1,b2,b3,b4) s <=>
    (?hi:int64. read Q0 s = (word_join (hi) (poly1305_pair32 a0 b0):int128)) /\
    read Q1 s = (word_join (poly1305_pair32 a2 b2) (poly1305_pair32 a1 b1):int128) /\
    read Q2 s = (word_join (poly1305_pair32 a4 b4) (poly1305_pair32 a3 b3):int128)`;;

(* Only limbs 3 and 4 of r^4 are live at the loop head; the other
   digits are reloaded from the stack before use. *)
let poly1305_r4_high = new_definition
 `poly1305_r4_high (a0,a1,a2,a3,a4) (b0,b1,b2,b3,b4) s <=>
    read Q5 s = (word_join (poly1305_pair32 a4 b4) (poly1305_pair32 a3 b3):int128)`;;

(* The 64-byte path splits the first block of each lane before multiplying
   by r². VSHRN and VBIC select its four low digits, and VORR sets bit 128. *)
let POLY1305_SPLIT_BLOCK = prove
 (`!(m:int128).
    poly1305_split26 (val m + 2 EXP 128) =
      (val(word_subword m (0,26):int32), val(word_subword m (26,26):int32),
       val(word_subword m (52,26):int32), val(word_subword m (78,26):int32),
       val(word_subword m (104,24):int32) + 2 EXP 24)`,
  GEN_TAC THEN REWRITE_TAC[poly1305_split26; VAL_WORD_SUBWORD; DIMINDEX_32; PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC (ISPEC `m:int128` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_128] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN
  W(fun (_,w) -> let lhs,_ = dest_eq w in
    let q = if is_binary "MOD" lhs then fst(dest_binary "MOD" lhs) else lhs in
    let d = if is_binary "DIV" q then snd(dest_binary "DIV" q) else `1` in
    let high = mk_numeral (power_num (num 2) (num 128) // dest_numeral d) in
    let th = SPECL [high;`val(m:int128)`;d] (el 2 (CONJUNCTS DIV_MULT_ADD)) in
    REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV th]) THEN
  W(fun (_,w) -> let l,r = dest_eq w in
    if not(is_binary "MOD" l) then ALL_TAC else
    let x,k = dest_binary "MOD" l in
    let n,c = dest_binary "+" x in
    REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV
      (SPECL [mk_numeral(dest_numeral c // dest_numeral k);k;n] (el 2 (CONJUNCTS MOD_MULT_ADD)))]) THEN
  SUBGOAL_THEN `val(m:int128) DIV 2 EXP 104 < 2 EXP 24` MP_TAC THENL
   [REWRITE_TAC[RDIV_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT]]);;

(* The first digit arrives through VEXT and VREV, with zero in the
   high word. Name the shuffle before normalizing the long accumulations. *)
let POLY1305_MSG0_SHUFFLE = prove
 (`!(a:int32) (b:int32).
      word_reversefields 32
        (word_subword (word_join (word_join a b:int64) (word 16777216:int64):int128) (32,64)):int64 =
      word_zx b`, CONV_TAC WORD_BLAST);;

let POLY1305_MIDDLE_PAIR = prove
 (`!(a:int32) (b:int32) (c:int32) (d:int32).
    word_subword (word_join (word_join a b:int64) (word_join c d:int64):int128) (32,64):int64 = word_join b c`,
  CONV_TAC WORD_BLAST);;

let POLY1305_ZX_INPUT = prove
 (`!w:int32. (word_zx w:int64) = word(val w)`, REWRITE_TAC[word_zx]);;

let POLY1305_MSG0_HIGH = prove
 (`!(a:int32) (b:int32). word_subword
   (word_join (word 72057594037927936:int64) (word_join a b:int64):int128) (32,64):int64 = word_zx a`,
  CONV_TAC WORD_BLAST);;

let POLY1305_MSG_CONV =
  TOP_DEPTH_CONV (GEN_REWRITE_CONV I [POLY1305_MSG0_HIGH; POLY1305_MSG0_SHUFFLE; POLY1305_MIDDLE_PAIR; POLY1305_ZX_INPUT] ORELSEC
                  WORD_SIMPLE_SUBWORD_CONV ORELSEC WORD_RED_CONV ORELSEC
                  GEN_REWRITE_CONV I POLY1305_LANE_RULES ORELSEC NUM_RED_CONV);;

let poly1305_words128 = new_definition
 `poly1305_words128 (m:int128) =
      (word_subword m (0,32):int32, word_subword m (32,32):int32,
       word_subword m (64,32):int32, word_subword m (96,32):int32)`;;

let POLY1305_MSG_DIGITS = prove
 (`!m:int128. poly1305_bounded 50 (poly1305_msg_digits (poly1305_words128 m)) /\
             poly1305_radix26 (poly1305_msg_digits (poly1305_words128 m)) = val m + 2 EXP 128`,
  GEN_TAC THEN REWRITE_TAC[poly1305_words128; poly1305_msg_digits; POLY1305_BLOCK_WORDS] THEN
  MP_TAC (AP_TERM `val:int128->num` (prove
   (`word_join (word_join (word_subword (m:int128) (96,32):int32) (word_subword m (64,32):int32):int64)
              (word_join (word_subword m (32,32):int32) (word_subword m (0,32):int32):int64):int128 = m`,
    CONV_TAC WORD_BLAST))) THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_32; DIMINDEX_64; DIMINDEX_128; ARITH] THEN ARITH_TAC);;

let poly1305_pair_step = new_definition
 `poly1305_pair_step h k (m:int128) = poly1305_carry26
    (poly1305_add26 (poly1305_convolution h k) (poly1305_msg_digits (poly1305_words128 m)))`;;

let poly1305_group_step = new_definition
 `poly1305_group_step h k l (m:int128) (n:int128) = poly1305_carry26
    (poly1305_add26 (poly1305_add26 (poly1305_convolution h l)
                                   (poly1305_convolution (poly1305_split26 (val m + 2 EXP 128)) k))
                  (poly1305_msg_digits (poly1305_words128 n)))`;;

let POLY1305_PAIR_STEP = prove
 (`!h k m. poly1305_bounded 28 h /\ poly1305_bounded 27 k ==>
    poly1305_bounded 27 (poly1305_pair_step h k m) /\
    (poly1305_radix26 (poly1305_pair_step h k m) ==
     poly1305_radix26 h * poly1305_radix26 k + val m + 2 EXP 128) (mod (2 EXP 130 - 5))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[poly1305_pair_step; GSYM ADD_ASSOC] THEN
  MP_TAC(SPECL [`h:num#num#num#num#num`;`k:num#num#num#num#num`;
                `poly1305_msg_digits (poly1305_words128 m)`] POLY1305_BLOCK_PAIR26) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; POLY1305_MSG_DIGITS; GSYM ADD_ASSOC]);;

let POLY1305_GROUP_STEP = prove
 (`!h k l m n. poly1305_bounded 28 h /\ poly1305_bounded 27 k /\ poly1305_bounded 27 l ==>
    poly1305_bounded 27 (poly1305_group_step h k l m n) /\
    (poly1305_radix26 (poly1305_group_step h k l m n) ==
     poly1305_radix26 h * poly1305_radix26 l + (val m + 2 EXP 128)*poly1305_radix26 k +
                                             (val n + 2 EXP 128)) (mod (2 EXP 130 - 5))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[poly1305_group_step] THEN
  MP_TAC(ISPEC `m:int128` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_128] THEN DISCH_TAC THEN
  MP_TAC(SPEC `val(m:int128) + 2 EXP 128` POLY1305_SPLIT26) THEN ANTS_TAC THENL
   [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:num#num#num#num#num`;`l:num#num#num#num#num`;
                `poly1305_split26 (val(m:int128) + 2 EXP 128)`;`k:num#num#num#num#num`;
                `poly1305_msg_digits (poly1305_words128 n)`] POLY1305_TWO_BLOCK_PAIRS26) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; POLY1305_MSG_DIGITS] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] `poly1305_bounded 26 x`) o concl)) THEN
  SPEC_TAC (`poly1305_split26 (val(m:int128) + 2 EXP 128)`,`x:num#num#num#num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_bounded] THEN ARITH_TAC);;

(* The input and carry bounds rule out wrap in the NEON lanes. *)
let POLY1305_FITS32_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let fits tm =
      match tm with
      | Comb(Comb(Const("MOD",_),x),k) when k = `4294967296` ->
        let hs = filter (is_binary "<" o concl) ths in
        let ith = ARITH_RULE (itlist (curry mk_imp) (map concl hs) (mk_binary "<" (x,k))) in
        MATCH_MP MOD_LT (rev_itlist (fun h th -> MP th h) hs ith)
      | _ -> failwith "not a 32-bit lane" in
    CONV_TAC (DEPTH_CONV fits));;

let POLY1305_FITS_CARRY_TAC =
  W(fun (asl,w) ->
    let hs = filter (is_binary "<" o concl) (map snd asl) in
    let fits tm = match tm with
      | Comb(Comb(Const("MOD",_),x),k) when k = `18446744073709551616` || k = `4294967296` ->
        let facts = filter (fun th -> intersect (frees x) (frees(concl th)) <> []) hs in
        let ith = ARITH_RULE (itlist (curry mk_imp) (map concl facts) (mk_binary "<" (x,k))) in
        MATCH_MP MOD_LT (rev_itlist (fun h th -> MP th h) facts ith)
      | _ -> failwith "not a fixed-width lane" in
    CONV_TAC (DEPTH_CONV fits));;

let POLY1305_BLOCKS_PREPARE = prove
 (`!pc stk h keys a b k l m n (count:num). aligned 16 h /\ aligned 16 stk /\ aarch32_nowrap h 40 /\
    aarch32_nowrap keys 88 /\ aarch32_nowrap stk 176 /\ nonoverlapping (word pc,0x57c) (stk,176)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word(pc+0x10) /\
           read SP s = stk /\ read R0 s = h /\ read R1 s = keys /\ read R3 s = word count /\
           poly1305_memory h a b s /\ poly1305_memory keys k l s /\
           poly1305_memory (word_add keys (word 48)) m n s)
      (\s. read PC s = word(pc+0xd4) /\ read R0 s = h /\ read R3 s = word count /\
           poly1305_acc_regs a b s /\ poly1305_key_table stk k l m n s /\
           poly1305_r2_regs k l s /\ poly1305_r4_high m n s /\
           read Q6 s = poly1305_pair64 (2 EXP 26 - 1) (2 EXP 26 - 1) /\
           read Q7 s = poly1305_pair64 (2 EXP 24) (2 EXP 24) /\
           read Q15 s = poly1305_pair64 (2 EXP 24) (2 EXP 24))
      (MAYCHANGE [PC; R0; R1; R3] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(stk,176)])`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_CLAUSES; poly1305_memory; poly1305_key_table;
              poly1305_acc_regs; poly1305_r2_regs; poly1305_r4_high; poly1305_pair32; poly1305_pair64;
              fst POLY1305_ARM_EXEC; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun i -> GHOST_INTRO_TAC (mk_var("oldq"^string_of_int i,`:int128`)) (parse_term("read Q"^string_of_int i))) [0;3;10] THEN
  ENSURES_INIT_TAC "s0" THEN POLY1305_STEPS_TAC (1--49) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(W(fun (_,w) -> let q,bod = dest_exists w in
    let lhs,_ = dest_eq bod in EXISTS_TAC (mk_icomb (mk_icomb (`word_subword:int128->num#num->int64`,lhs),`64,64`)) )) THEN
  CONV_TAC POLY1305_LANE_CONV THEN CONV_TAC (DEPTH_CONV (CHANGED_CONV NUM_NORMALIZE_CONV)) THEN REWRITE_TAC[] THEN
  FIRST [REFL_TAC; CONV_TAC WORD_RULE; BINOP_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING;
         MONOTONE_MAYCHANGE_TAC]);;

let POLY1305_PAIR_PRODUCTS = prove
 (`!pc stk inp h j k l m n.
    aligned 16 stk /\ aarch32_nowrap stk 16 /\ aarch32_nowrap inp 32 /\
    poly1305_bounded 28 h /\ poly1305_bounded 28 j /\
    poly1305_bounded 27 k /\ poly1305_bounded 27 l ==>
    ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word(pc+0x304) /\
           read SP s = stk /\ read R2 s = inp /\
           read (memory :> bytes64 stk) s = word(2 EXP 24) /\
           read (memory :> bytes64 (word_add stk (word 8))) s = word(2 EXP 24) /\
           poly1305_acc_regs h j s /\ poly1305_r2_regs k l s /\ poly1305_msg32 inp m n s)
      (\s. read PC s = word(pc+0x398) /\
           poly1305_pair_products (poly1305_add26 (poly1305_convolution h k) (poly1305_msg_digits m))
                                  (poly1305_add26 (poly1305_convolution j l) (poly1305_msg_digits n)) s)
      (MAYCHANGE [PC;R1;R2] ,, MAYCHANGE [Q3;Q4;Q5;Q7;Q13] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_add26; poly1305_acc_regs; poly1305_r2_regs;
              poly1305_msg32; poly1305_msg_digits; poly1305_block_words;
              poly1305_pair32; poly1305_pair_products; poly1305_pair64;
              poly1305_convolution; poly1305_bounded; fst POLY1305_ARM_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun i -> GHOST_INTRO_TAC (mk_var("oldq"^string_of_int i,`:int128`)) (parse_term("read Q"^string_of_int i))) [3;4;5;7;13] THEN
  ENSURES_INIT_TAC "s0" THEN REPEAT(FIRST_X_ASSUM(CHOOSE_THEN ASSUME_TAC)) THEN POLY1305_STEPS_TAC (1--37) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC POLY1305_MSG_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  POLY1305_FITS32_TAC THEN
  REWRITE_TAC[WORD_VAL] THEN
  REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_REDUCE_CONV) THEN
  TRY REFL_TAC THEN TRY (CONV_TAC WORD_RULE) THEN
  TRY (BINOP_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING) THEN
  TRY MONOTONE_MAYCHANGE_TAC );;

let POLY1305_PAIR_CARRY = prove
 (`!pc a b n. poly1305_bounded 62 a /\ poly1305_bounded 62 b ==>
      ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
            read PC s = word(pc+0x398) /\ read R3 s = word(32+n) /\
            read Q6 s = poly1305_pair64 (2 EXP 26 - 1) (2 EXP 26 - 1) /\
            poly1305_pair_products a b s)
       (\s. read PC s = word(pc+0x414) /\ read R3 s = word n /\ poly1305_acc_regs (poly1305_carry26 a) (poly1305_carry26 b) s)
       (MAYCHANGE [PC;R3] ,, MAYCHANGE [Q3;Q4;Q5;Q7;Q8;Q9;Q10;Q13] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_acc_regs; poly1305_pair32; poly1305_pair_products;
              poly1305_pair64; poly1305_bounded; poly1305_carry26; LET_DEF; LET_END_DEF;
              NONOVERLAPPING_CLAUSES; fst POLY1305_ARM_EXEC;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  POLY1305_CARRY_STEPS_TAC (1--31) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[POLY1305_COUNT_SUB] THEN
  REPEAT CONJ_TAC THEN
  TRY(EXISTS_TAC `word_subword (read Q10 s31) (64,64):int64` THEN ASM_REWRITE_TAC[] THEN CONV_TAC POLY1305_LANE_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  POLY1305_FITS_CARRY_TAC THEN
  CONV_TAC POLY1305_LANE_CONV THEN
  CONV_TAC (DEPTH_CONV (CHANGED_CONV NUM_NORMALIZE_CONV)) THEN
  REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV (SPECL [`n:num`;`2`;`32`;`26`] MOD_MOD_EXP_MIN)] THEN
  REPEAT CONJ_TAC THEN TRY REFL_TAC THEN TRY (CONV_TAC WORD_RULE) THEN TRY MONOTONE_MAYCHANGE_TAC THEN
  TRY (BINOP_TAC THEN AP_TERM_TAC THEN ARITH_TAC));;

let POLY1305_PAIR_EXIT = prove
 (`!pc n a b. n<=32 ==> ensures aarch32
   (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word(pc+0x414) /\
        read R3 s = word n /\ poly1305_acc_regs a b s)
   (\s. read PC s = word(pc+0x41c) /\ read R3 s = word n /\ poly1305_acc_regs a b s)
   (MAYCHANGE [PC] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_acc_regs; SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN ASSUME_TAC)) THEN
  AARCH32_STEPS_TAC POLY1305_ARM_EXEC [1] THEN
  MP_TAC(SPECL [`n:num`;`32`] POLY1305_CMP_FLAGS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `n<=32` THEN ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `~((&(val(word n:int32)) - &32:int = &(val(word_sub (word n:int32) (word 32)))) /\
                   ~(val(word_sub (word n:int32) (word 32))=0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  AARCH32_STEPS_TAC POLY1305_ARM_EXEC [2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* Both message blocks are little-endian 128-bit words. The residual byte
   count is in 1..32, so the pair's back edge falls through. *)
let POLY1305_PAIR_CORRECT = prove
 (`!pc stk inp h j k l (m:int128) (b:int128) n.
    aligned 16 stk /\ aarch32_nowrap stk 16 /\ aarch32_nowrap inp 32 /\
    poly1305_bounded 28 h /\ poly1305_bounded 28 j /\
    poly1305_bounded 27 k /\ poly1305_bounded 27 l /\ n <= 32 ==>
    ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word(pc+0x304) /\
           read SP s = stk /\ read R2 s = inp /\ read R3 s = word(32+n) /\
           read (memory :> bytes64 stk) s = word(2 EXP 24) /\
           read (memory :> bytes64 (word_add stk (word 8))) s = word(2 EXP 24) /\
           read Q6 s = poly1305_pair64 (2 EXP 26-1) (2 EXP 26-1) /\
           poly1305_acc_regs h j s /\ poly1305_r2_regs k l s /\
           poly1305_msg32 inp (poly1305_words128 m) (poly1305_words128 b) s)
      (\s. read PC s = word(pc+0x41c) /\ read R3 s = word n /\
           poly1305_acc_regs (poly1305_pair_step h k m) (poly1305_pair_step j l b) s)
      (MAYCHANGE [PC;R1;R2;R3] ,, MAYCHANGE [Q3;Q4;Q5;Q7;Q8;Q9;Q10;Q13] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC; poly1305_pair_step] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`;`stk:int32`;`inp:int32`;`h:num#num#num#num#num`;`j:num#num#num#num#num`;
                `k:num#num#num#num#num`;`l:num#num#num#num#num`;
                `poly1305_words128 m`;`poly1305_words128 b`] POLY1305_PAIR_PRODUCTS) THEN
  ASM_REWRITE_TAC[fst POLY1305_ARM_EXEC] THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s1" THEN
  MP_TAC(SPECL [`pc:num`;`poly1305_add26 (poly1305_convolution h k) (poly1305_msg_digits (poly1305_words128 m))`;
     `poly1305_add26 (poly1305_convolution j l) (poly1305_msg_digits (poly1305_words128 b))`;`n:num`] POLY1305_PAIR_CARRY) THEN
  ANTS_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC POLY1305_ONE_BLOCK_SUM_BOUND THEN
    ASM_SIMP_TAC[POLY1305_CONVOLUTION_BOUND; POLY1305_MSG_DIGITS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[fst POLY1305_ARM_EXEC] THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s2" THEN
  MP_TAC(SPECL [`pc:num`;`n:num`;`poly1305_pair_step h k m`;`poly1305_pair_step j l b`] POLY1305_PAIR_EXIT) THEN
  ASM_REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC; poly1305_pair_step] THEN
  AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s3" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN MONOTONE_MAYCHANGE_TAC);;

let POLY1305_GROUP_HEAD = prove
 (`!pc stk inp h j a b k l (m:int128) (n:int128) u v.
     aligned 16 stk /\ aarch32_nowrap stk 176 /\ aarch32_nowrap inp 64 /\
     poly1305_bounded 28 h /\ poly1305_bounded 28 j /\
     poly1305_bounded 27 k /\ poly1305_bounded 27 l ==>
     ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word(pc+0xe0) /\
           read SP s = stk /\ read R1 s = word_add inp (word 32) /\
           poly1305_acc_regs h j s /\ poly1305_key_table stk a b k l s /\
           poly1305_r4_high k l s /\ read Q7 s = poly1305_pair64 (2 EXP 24) (2 EXP 24) /\
           read Q15 s = poly1305_pair64 (2 EXP 24) (2 EXP 24) /\
           read (memory :> bytes64 inp) s = word_subword m (0,64) /\
           read (memory :> bytes64 (word_add inp (word 8))) s = word_subword m (64,64) /\
           read (memory :> bytes64 (word_add inp (word 16))) s = word_subword n (0,64) /\
           read (memory :> bytes64 (word_add inp (word 24))) s = word_subword n (64,64) /\
           poly1305_msg32 (word_add inp (word 32)) u v s)
      (\s. read PC s = word(pc+0x1e8) /\ read R1 s = word_add inp (word 64) /\
           poly1305_group_products (poly1305_add26 (poly1305_convolution h k) (poly1305_msg_digits u))
                                   (poly1305_add26 (poly1305_convolution j l) (poly1305_msg_digits v)) s /\
           poly1305_first_digits (poly1305_split26 (val m + 2 EXP 128))
                                 (poly1305_split26 (val n + 2 EXP 128)) s /\ poly1305_r2_live a b s)
      (MAYCHANGE [PC;R1;R2] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q7;Q9;Q10;Q11;Q13;Q14;Q15] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_add26; poly1305_group_products; poly1305_r2_live; poly1305_acc_regs;
              poly1305_msg32; poly1305_msg_digits; poly1305_block_words; poly1305_key_table; poly1305_r4_high; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              POLY1305_SPLIT_BLOCK; poly1305_first_digits; poly1305_pair32; poly1305_pair64;
              poly1305_convolution; poly1305_bounded; fst POLY1305_ARM_EXEC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun i -> GHOST_INTRO_TAC (mk_var("oldq"^string_of_int i,`:int128`)) (parse_term("read Q"^string_of_int i))) [0;1;2;3;4;11;13;14] THEN
  GHOST_INTRO_TAC `pad2:int64` `read (memory :> bytes64 (word_add stk (word 24)))` THEN
  GHOST_INTRO_TAC `pad4:int64` `read (memory :> bytes64 (word_add stk (word 104)))` THEN
  ENSURES_INIT_TAC "s0" THEN REPEAT(FIRST_X_ASSUM(CHOOSE_THEN ASSUME_TAC)) THEN
  POLY1305_STEPS_TAC (1--66) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_VAL] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST [REFL_TAC; CONV_TAC WORD_RULE; MONOTONE_MAYCHANGE_TAC] THEN NO_TAC) THEN
  TRY(W(fun (_,w) -> let v,bod = dest_exists w in
    let lhs,_ = dest_eq bod in EXISTS_TAC (mk_icomb (mk_icomb (`word_subword:int128->num#num->int64`,lhs),`64,64`)) )) THEN
  CONV_TAC POLY1305_MSG_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  POLY1305_FITS32_TAC THEN
  REWRITE_TAC[WORD_VAL] THEN
  REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_REDUCE_CONV) THEN
  TRY REFL_TAC THEN TRY (CONV_TAC WORD_RULE) THEN
  TRY (BINOP_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING) THEN
  TRY MONOTONE_MAYCHANGE_TAC THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[WORD_ADD; WORD_VAL] THEN BITBLAST_TAC);;

let POLY1305_FUSED_PRODUCTS = prove
 (`!pc stk h j k l a b c d.
    aligned 16 stk /\ aarch32_nowrap stk 176 /\
    poly1305_bounded 28 h /\ poly1305_bounded 28 j /\ poly1305_bounded 27 k /\ poly1305_bounded 27 l ==>
    ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word(pc+0x1e8) /\
           read SP s = stk /\ poly1305_key_table stk k l c d s /\
           poly1305_group_products a b s /\ poly1305_first_digits h j s /\ poly1305_r2_live k l s)
      (\s. read PC s = word(pc+0x260) /\ read R2 s = stk /\
           poly1305_r2_regs k l s /\
           poly1305_group_products (poly1305_add26 a (poly1305_convolution h k))
                                   (poly1305_add26 b (poly1305_convolution j l)) s)
      (MAYCHANGE [PC;R2] ,, MAYCHANGE [Q4;Q7;Q11;Q12;Q13;Q14;Q15] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_add26; poly1305_group_products; poly1305_r2_regs; poly1305_r2_live;
              poly1305_key_table; poly1305_first_digits; poly1305_pair32; poly1305_pair64;
              poly1305_convolution; poly1305_bounded; fst POLY1305_ARM_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN REPEAT(FIRST_X_ASSUM(CHOOSE_THEN ASSUME_TAC)) THEN
  POLY1305_STEPS_TAC (1--30) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY (W(fun (_,w) -> let _,bod = dest_exists w in
    let lhs,_ = dest_eq bod in EXISTS_TAC (mk_icomb (mk_icomb (`word_subword:int128->num#num->int64`,lhs),`64,64`)))) THEN
  CONV_TAC POLY1305_LANE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  POLY1305_FITS32_TAC THEN
  REWRITE_TAC[WORD_VAL] THEN
  REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_REDUCE_CONV) THEN
  TRY REFL_TAC THEN TRY (CONV_TAC WORD_RULE) THEN
  TRY (BINOP_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING) THEN
  TRY MONOTONE_MAYCHANGE_TAC );;

let POLY1305_FUSED_CARRY = prove
 (`!pc stk a b n p k l m z. aligned 16 stk /\ aarch32_nowrap stk 176 /\ poly1305_bounded 62 a /\ poly1305_bounded 62 b ==>
      ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
            read PC s = word(pc+0x260) /\ read SP s = stk /\ read R2 s = stk /\ read R3 s = word(64+n) /\ read R1 s = p /\
            poly1305_key_table stk k l m z s /\
            read Q6 s = poly1305_pair64 (2 EXP 26 - 1) (2 EXP 26 - 1) /\
            poly1305_group_products a b s)
       (\s. read PC s = word(pc+0x2f0) /\
            read R3 s = word n /\ read R1 s = word_add p (word 32) /\
            poly1305_r4_high m z s /\ read Q7 s = poly1305_pair64 (2 EXP 24) (2 EXP 24) /\
            read Q15 s = poly1305_pair64 (2 EXP 24) (2 EXP 24) /\ poly1305_acc_regs (poly1305_carry26 a) (poly1305_carry26 b) s)
       (MAYCHANGE [PC;R1;R2;R3] ,, MAYCHANGE [Q3;Q4;Q5;Q7;Q8;Q9;Q10;Q13;Q14;Q15] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_acc_regs; poly1305_key_table; poly1305_r4_high; poly1305_pair32; poly1305_group_products;
              poly1305_pair64; poly1305_bounded; poly1305_carry26; LET_DEF; LET_END_DEF;
              NONOVERLAPPING_CLAUSES; fst POLY1305_ARM_EXEC;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  POLY1305_CARRY_STEPS_TAC (1--36) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[POLY1305_COUNT_SUB] THEN
  REPEAT CONJ_TAC THEN
  TRY(EXISTS_TAC `word_subword (read Q10 s36) (64,64):int64` THEN ASM_REWRITE_TAC[] THEN CONV_TAC POLY1305_LANE_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  POLY1305_FITS_CARRY_TAC THEN
  CONV_TAC POLY1305_LANE_CONV THEN
  CONV_TAC (DEPTH_CONV (CHANGED_CONV NUM_NORMALIZE_CONV)) THEN
  REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV (SPECL [`n:num`;`2`;`32`;`26`] MOD_MOD_EXP_MIN)] THEN
  REPEAT CONJ_TAC THEN TRY REFL_TAC THEN TRY (CONV_TAC WORD_RULE) THEN TRY MONOTONE_MAYCHANGE_TAC THEN
  TRY (BINOP_TAC THEN AP_TERM_TAC THEN ARITH_TAC));;

(* The blocks call spills D8-D15 below the incoming SP. Keeping their
   values through the local scratch writes lets the return theorem use
   the AAPCS frame, which preserves Q4-Q7. *)
let poly1305_saved = new_definition
 `poly1305_saved saved (q4:int128) (q5:int128) (q6:int128) (q7:int128) s <=>
    read (memory :> bytes64 saved) s = word_subword q4 (0,64) /\
    read (memory :> bytes64 (word_add saved (word 8))) s = word_subword q4 (64,64) /\
    read (memory :> bytes64 (word_add saved (word 16))) s = word_subword q5 (0,64) /\
    read (memory :> bytes64 (word_add saved (word 24))) s = word_subword q5 (64,64) /\
    read (memory :> bytes64 (word_add saved (word 32))) s = word_subword q6 (0,64) /\
    read (memory :> bytes64 (word_add saved (word 40))) s = word_subword q6 (64,64) /\
    read (memory :> bytes64 (word_add saved (word 48))) s = word_subword q7 (0,64) /\
    read (memory :> bytes64 (word_add saved (word 56))) s = word_subword q7 (64,64)`;;

let POLY1305_BLOCKS_STORE = prove
 (`!pc saved h n ret a b q4 q5 q6 q7. aligned 4 saved /\ aarch32_nowrap saved 64 /\
     aarch32_nowrap h 40 /\ nonoverlapping (word pc,0x57c) (h,40) /\
     nonoverlapping (saved,64) (h,40) /\ aarch32_bx_target ret ==>
     ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word(pc+0x41c) /\
            read R12 s = saved /\ read R0 s = h /\ read R3 s = word n /\ read LR s = ret /\
            poly1305_acc_regs a b s /\ poly1305_saved saved q4 q5 q6 q7 s)
       (\s. read PC s = ret /\ read SP s = word_add saved (word 64) /\ read R0 s = word n /\
            poly1305_memory h a b s /\ read Q4 s = q4 /\ read Q5 s = q5 /\ read Q6 s = q6 /\ read Q7 s = q7)
       (MAYCHANGE [PC;R0;SP] ,, MAYCHANGE [Q4;Q5;Q6;Q7] ,,
        MAYCHANGE [memory :> bytes(h,40)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_saved; poly1305_acc_regs; poly1305_memory; poly1305_pair32;
              fst POLY1305_ARM_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN ASSUME_TAC)) THEN POLY1305_STEPS_TAC (1--7) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN
  REPEAT CONJ_TAC THEN FIRST [CONV_TAC POLY1305_LANE_CONV THEN REFL_TAC; MONOTONE_MAYCHANGE_TAC]);;

(* A product-valued state predicate can be expanded while its digits stay
   symbolic; this exposes individual reads to the frame simplifier. *)
let poly1305_projections th =
  let vs,body = strip_forall(concl th) in
  let f,ps = strip_comb(lhs body) in
  let rec project p v = if is_pair p then
    let a,b = dest_pair p in
    project a (mk_icomb(`FST`,v)) @ project b (mk_icomb(`SND`,v))
    else [v,p] in
  let args = map (fun p -> genvar(type_of p)) ps in
  let subs = flat(map2 project ps args) in
  let ts = map (fun v -> fst(find (fun (_,p) -> p=v) subs)) vs in
  GEN_ALL(REWRITE_RULE[PAIR] (SPECL ts th));;

let POLY1305_READS = map poly1305_projections
  [poly1305_acc_regs; poly1305_r2_regs; poly1305_r2_live; poly1305_r4_high; poly1305_key_table];;

let POLY1305_WORD_HALVES = prove
 (`!m:int128.
   word_join (word_subword m (32,32):int32) (word_subword m (0,32):int32):int64 = word_subword m (0,64) /\
   word_join (word_subword m (96,32):int32) (word_subword m (64,32):int32):int64 = word_subword m (64,64)`,
  GEN_TAC THEN CONJ_TAC THEN BITBLAST_TAC);;

let POLY1305_ADD26_SWAP = prove
 (`!a b c. poly1305_add26 (poly1305_add26 a b) c = poly1305_add26 (poly1305_add26 a c) b`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_add26; PAIR_EQ] THEN ARITH_TAC);;

let POLY1305_GROUP_BOUND = prove
 (`!h a k m n. poly1305_bounded 28 h /\ poly1305_bounded 27 a /\ poly1305_bounded 27 k ==>
    poly1305_bounded 62 (poly1305_add26
       (poly1305_add26 (poly1305_convolution h k) (poly1305_msg_digits (poly1305_words128 n)))
       (poly1305_convolution (poly1305_split26 (val(m:int128)+2 EXP 128)) a))`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[POLY1305_ADD26_SWAP] THEN
   MATCH_MP_TAC POLY1305_BLOCK_SUM_BOUND THEN ASM_SIMP_TAC[POLY1305_CONVOLUTION_BOUND; POLY1305_MSG_DIGITS] THEN
   MATCH_MP_TAC POLY1305_CONVOLUTION_BOUND THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC (prove(`!x. poly1305_bounded 26 x ==> poly1305_bounded 28 x`,
                       REWRITE_TAC[FORALL_PAIR_THM; poly1305_bounded] THEN ARITH_TAC)) THEN
   MP_TAC (SPEC `val(m:int128)+2 EXP 128` POLY1305_SPLIT26) THEN
   MP_TAC(ISPEC `m:int128` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_128] THEN
   DISCH_TAC THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

let POLY1305_HIDE_HIGH = prove
 (`!(hi:int64) (lo:int64). ?h:int64. (word_join hi lo:int128) = word_join h lo`,
  REPEAT GEN_TAC THEN EXISTS_TAC `hi:int64` THEN REFL_TAC);;

let POLY1305_GROUP_CORRECT = prove
 (`!pc stk inp h j a b k l m n u v r.
    aligned 16 stk /\ aarch32_nowrap stk 176 /\ aarch32_nowrap inp 64 /\
    poly1305_bounded 28 h /\ poly1305_bounded 28 j /\
    poly1305_bounded 27 a /\ poly1305_bounded 27 b /\ poly1305_bounded 27 k /\ poly1305_bounded 27 l ==>
    ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word(pc+0xe0) /\
          read SP s = stk /\ read R1 s = word_add inp (word 32) /\ read R3 s = word(64+r) /\
          poly1305_acc_regs h j s /\ poly1305_key_table stk a b k l s /\
          poly1305_r4_high k l s /\ read Q6 s = poly1305_pair64 (2 EXP 26-1) (2 EXP 26-1) /\
          read Q7 s = poly1305_pair64 (2 EXP 24) (2 EXP 24) /\
          read Q15 s = poly1305_pair64 (2 EXP 24) (2 EXP 24) /\
          poly1305_msg32 inp (poly1305_words128 m) (poly1305_words128 n) s /\
          poly1305_msg32 (word_add inp (word 32)) (poly1305_words128 u) (poly1305_words128 v) s)
     (\s. read PC s = word(pc+0x2f0) /\ read R3 s = word r /\ read R1 s = word_add inp (word 96) /\
          poly1305_acc_regs (poly1305_group_step h a k m u) (poly1305_group_step j b l n v) s /\
          poly1305_r2_regs a b s /\ poly1305_r4_high k l s /\
          read Q7 s = poly1305_pair64 (2 EXP 24) (2 EXP 24) /\
          read Q15 s = poly1305_pair64 (2 EXP 24) (2 EXP 24))
     (MAYCHANGE [PC;R1;R2;R3] ,, MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
      MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let path = [`pc:num`;`stk:int32`;`inp:int32`] and
      ds = map (fun x -> mk_var(x,`:num#num#num#num#num`)) ["h";"j";"a";"b";"k";"l"] in
  let msgw = [`m:int128`;`n:int128`;`poly1305_words128 u`;`poly1305_words128 v`] in
  let prep = `poly1305_add26 (poly1305_convolution h k) (poly1305_msg_digits (poly1305_words128 u))` and
      prep2 = `poly1305_add26 (poly1305_convolution j l) (poly1305_msg_digits (poly1305_words128 v))` in
  let split1 = `poly1305_split26(val(m:int128)+2 EXP 128)` and
      split2 = `poly1305_split26(val(n:int128)+2 EXP 128)` in
  let add q d k = list_mk_comb(`poly1305_add26`,[q;list_mk_comb(`poly1305_convolution`,[d;k])]) in
  let reads = fst POLY1305_ARM_EXEC :: POLY1305_READS in
  MP_TAC(SPECL (path@ds@msgw) POLY1305_GROUP_HEAD) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "head") THEN
  MP_TAC(SPECL [`pc:num`;`stk:int32`;split1;split2;el 2 ds;el 3 ds;prep;prep2;el 4 ds;el 5 ds] POLY1305_FUSED_PRODUCTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC (prove(`!x. poly1305_bounded 26 x ==> poly1305_bounded 28 x`,REWRITE_TAC[FORALL_PAIR_THM;poly1305_bounded] THEN ARITH_TAC)) THEN
    MATCH_MP_TAC (REWRITE_RULE[IMP_CONJ] (MESON[POLY1305_SPLIT26] `!x. x<2 EXP 130 ==> poly1305_bounded 26 (poly1305_split26 x)`)) THEN
    MAP_EVERY (MP_TAC o C ISPEC VAL_BOUND) [`m:int128`;`n:int128`] THEN REWRITE_TAC[DIMINDEX_128] THEN ARITH_TAC; DISCH_THEN(LABEL_TAC "products")] THEN
  MP_TAC(SPECL [`pc:num`;`stk:int32`;add prep split1 (el 2 ds);add prep2 split2 (el 3 ds);
                `r:num`;`word_add inp (word 64):int32`;el 2 ds;el 3 ds;el 4 ds;el 5 ds] POLY1305_FUSED_CARRY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[POLY1305_GROUP_BOUND]; DISCH_THEN(LABEL_TAC "carry")] THEN
  REWRITE_TAC(reads @ [poly1305_msg32; poly1305_words128; POLY1305_WORD_HALVES; ONCE_REWRITE_RULE[POLY1305_ADD26_SWAP] poly1305_group_step]) THEN
  ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "head" MP_TAC THEN ASM_REWRITE_TAC(reads @ [poly1305_msg32; poly1305_words128; POLY1305_WORD_HALVES]) THEN
  AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s1" THEN
  REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
  REMOVE_THEN "products" MP_TAC THEN ASM_REWRITE_TAC(reads @ [poly1305_words128]) THEN
  AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s2" THEN
  REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
  REMOVE_THEN "carry" MP_TAC THEN ASM_REWRITE_TAC(reads @ [poly1305_words128]) THEN
  AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s3" THEN
  REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
  REPEAT CONJ_TAC THEN FIRST [CONV_TAC WORD_RULE THEN NO_TAC; MONOTONE_MAYCHANGE_TAC]);;

(* The two paired loads in each 16-byte block are little endian. *)
let poly1305_block_at = new_definition
 `poly1305_block_at mem (p:int32):int128 =
    word_join (read (bytes64 (word_add p (word 8))) mem) (read (bytes64 p) mem)`;;

let POLY1305_MSG_AT = prove
 (`!s inp mem. read memory s = mem ==>
    poly1305_msg32 inp (poly1305_words128 (poly1305_block_at mem inp))
      (poly1305_words128 (poly1305_block_at mem (word_add inp (word 16)))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[poly1305_msg32; poly1305_words128; POLY1305_WORD_HALVES;
                  poly1305_block_at; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ARITH] THEN
  CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[]);;

(* Fold one lane over all four-block iterations. Its first block is at p;
   the other lane starts 16 bytes later. *)
let poly1305_groups = define
 `(poly1305_groups 0 mem p h a k = h) /\
  (poly1305_groups (SUC n) mem p h a k =
    poly1305_groups n mem (word_add p (word 64))
      (poly1305_group_step h a k (poly1305_block_at mem p)
                                  (poly1305_block_at mem (word_add p (word 32)))) a k)`;;

let POLY1305_BOUND_WEAKEN = prove
 (`!x. poly1305_bounded 27 x ==> poly1305_bounded 28 x`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_bounded] THEN ARITH_TAC);;

let POLY1305_GROUPS_BOUND = prove
 (`!n mem p h a k. poly1305_bounded 28 h /\ poly1305_bounded 27 a /\ poly1305_bounded 27 k ==>
   poly1305_bounded 28 (poly1305_groups n mem p h a k) /\
   (~(n=0) ==> poly1305_bounded 27 (poly1305_groups n mem p h a k))`,
  INDUCT_TAC THEN REWRITE_TAC[poly1305_groups; NOT_SUC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `n=0` THEN ASM_SIMP_TAC[poly1305_groups; POLY1305_GROUP_STEP; POLY1305_BOUND_WEAKEN]);;

let POLY1305_GROUP_BRANCH = prove
 (`!pc n. n < 2 EXP 32 ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
         read PC s = word(pc+0x2f0) /\ read R3 s = word n)
    (\s. read PC s = word(pc+(if 64<n then 0xe0 else 0x2f8)))
    (MAYCHANGE [PC] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOME_FLAGS; fst POLY1305_ARM_EXEC] THEN
  ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC POLY1305_ARM_EXEC [1] THEN
  MP_TAC(SPECL [`n:num`;`64`] POLY1305_CMP_FLAGS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; STRIP_TAC] THEN
  SUBGOAL_THEN `((&(val(word n:int32)) - &64:int = &(val(word_sub (word n:int32) (word 64)))) /\
                ~(val(word_sub (word n:int32) (word 64))=0)) <=> 64<n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `64<n` THEN AARCH32_STEPS_TAC POLY1305_ARM_EXEC [2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let POLY1305_GROUPS_LOOP = prove
 (`!n pc stk inp t h j a b k l mem.
   aligned 16 stk /\ aarch32_nowrap stk 176 /\ aarch32_nowrap inp (64*n+t) /\
   0<t /\ t<=64 /\ 64*n+t < 2 EXP 32 /\
   poly1305_bounded 28 h /\ poly1305_bounded 28 j /\ poly1305_bounded 27 a /\
   poly1305_bounded 27 b /\ poly1305_bounded 27 k /\ poly1305_bounded 27 l ==>
   ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
          read PC s = word(pc+(if n=0 then 0x2f8 else 0xe0)) /\ read memory s = mem /\
          read SP s = stk /\ read R1 s = word_add inp (word 32) /\ read R3 s = word(64*n+t) /\
          poly1305_acc_regs h j s /\ poly1305_key_table stk a b k l s /\
          poly1305_r2_regs a b s /\ poly1305_r4_high k l s /\
          read Q6 s = poly1305_pair64 (2 EXP 26-1) (2 EXP 26-1) /\
          read Q7 s = poly1305_pair64 (2 EXP 24) (2 EXP 24) /\
          read Q15 s = poly1305_pair64 (2 EXP 24) (2 EXP 24))
     (\s. read PC s = word(pc+0x2fc) /\ read R2 s = word_add inp (word(64*n)) /\ read R3 s = word t /\
          poly1305_acc_regs (poly1305_groups n mem inp h a k)
            (poly1305_groups n mem (word_add inp (word 16)) j b l) s /\ poly1305_r2_regs a b s)
     (MAYCHANGE [PC;R1;R2;R3] ,,
      MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  let reads = fst POLY1305_ARM_EXEC :: SOME_FLAGS :: POLY1305_READS in
  let norm = [NOT_SUC; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; POLY1305_HIDE_HIGH] in
  let args = map (fun x -> mk_var(x,`:num#num#num#num#num`)) ["h";"j";"a";"b";"k";"l"] in
  let block n = if n=0 then `poly1305_block_at mem inp` else
    subst [mk_small_numeral n,`offset:num`] `poly1305_block_at mem (word_add inp (word offset))` in
  let blks = map block [0;16;32;48] in
  let nxt h a k m u = list_mk_comb(`poly1305_group_step`,[h;a;k;m;u]) in
  let h1 = nxt (el 0 args) (el 2 args) (el 4 args) (el 0 blks) (el 2 blks) and
      h2 = nxt (el 1 args) (el 3 args) (el 5 args) (el 1 blks) (el 3 blks) in
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC(reads @ norm @ [poly1305_groups]) THEN ENSURES_INIT_TAC "s0" THEN
    REPEAT(FIRST_X_ASSUM(CHOOSE_THEN ASSUME_TAC)) THEN AARCH32_STEPS_TAC POLY1305_ARM_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
    REPEAT CONJ_TAC THEN FIRST [CONV_TAC WORD_RULE THEN NO_TAC; MONOTONE_MAYCHANGE_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPECL ([`pc:num`;`stk:int32`;`word_add inp (word 64):int32`;`t:num`;h1;h2] @
              tl(tl args) @ [`mem:int32->byte`]) th)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[POLY1305_BOUND_WEAKEN; POLY1305_GROUP_STEP] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `64*SUC n+t` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_ARITH_TAC]; DISCH_THEN(LABEL_TAC "loop")] THEN
  ABBREV_TAC `rest = 64*n+t` THEN
  SUBGOAL_THEN `64*SUC n+t=64+rest /\ (64<rest <=> ~(n=0)) /\ rest<2 EXP 32 /\ aarch32_nowrap inp 64`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "rest" THEN RULE_ASSUM_TAC(REWRITE_RULE[aarch32_nowrap]) THEN
      REWRITE_TAC[aarch32_nowrap] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL ([`pc:num`;`stk:int32`;`inp:int32`] @ args @ blks @ [`rest:num`]) POLY1305_GROUP_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "body") THEN
  MP_TAC(SPECL [`pc:num`;`rest:num`] POLY1305_GROUP_BRANCH) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "branch") THEN
  ASM_CASES_TAC `n=0` THEN
  REWRITE_TAC(reads @ [NOT_SUC;poly1305_groups]) THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun p -> MP_TAC(SPECL [`s0:aarch32state`;p;`mem:int32->byte`] POLY1305_MSG_AT) THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ARITH] THEN DISCH_TAC)
    [`inp:int32`; `word_add inp (word 32):int32`] THEN
  REMOVE_THEN "body" MP_TAC THEN ASM_REWRITE_TAC reads THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s1" THEN
  REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
  REMOVE_THEN "branch" MP_TAC THEN ASM_REWRITE_TAC reads THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s2" THEN
  REMOVE_THEN "loop" MP_TAC THEN
  ASM_REWRITE_TAC(reads @ [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ARITH]) THEN
  AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s3" THEN REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
  TRY (CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[POLY1305_HIDE_HIGH;GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ARITH] THEN
  REPEAT CONJ_TAC THEN FIRST [REWRITE_TAC[WORD_ADD; MULT_SUC; GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_RULE THEN NO_TAC;
      MONOTONE_MAYCHANGE_TAC]);;

let POLY1305_GROUPS_ENTER = prove
 (`!n pc stk inp t h j a b k l mem.
   aligned 16 stk /\ aarch32_nowrap stk 176 /\ aarch32_nowrap inp (64*n+t) /\
   (n=0 \/ 0<t) /\ t<=64 /\ 64*n+t < 2 EXP 32 /\
   poly1305_bounded 28 h /\ poly1305_bounded 28 j /\ poly1305_bounded 27 a /\
   poly1305_bounded 27 b /\ poly1305_bounded 27 k /\ poly1305_bounded 27 l ==>
   ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
          read PC s = word(pc+0xd4) /\ read memory s = mem /\
          read SP s = stk /\ read R2 s = inp /\ read R3 s = word(64*n+t) /\
          poly1305_acc_regs h j s /\ poly1305_key_table stk a b k l s /\
          poly1305_r2_regs a b s /\ poly1305_r4_high k l s /\
          read Q6 s = poly1305_pair64 (2 EXP 26-1) (2 EXP 26-1) /\
          read Q7 s = poly1305_pair64 (2 EXP 24) (2 EXP 24) /\
          read Q15 s = poly1305_pair64 (2 EXP 24) (2 EXP 24))
     (\s. read PC s = word(pc+0x2fc) /\ read R2 s = word_add inp (word(64*n)) /\ read R3 s = word t /\
          poly1305_acc_regs (poly1305_groups n mem inp h a k)
            (poly1305_groups n mem (word_add inp (word 16)) j b l) s /\ poly1305_r2_regs a b s)
     (MAYCHANGE [PC;R1;R2;R3] ,,
      MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  let reads = fst POLY1305_ARM_EXEC :: SOME_FLAGS :: POLY1305_READS in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(64<64*n+t) <=> ~(n=0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n=0` THENL [ALL_TAC;
    MP_TAC(SPECL ([`n:num`;`pc:num`;`stk:int32`;`inp:int32`;`t:num`] @
          map (fun v->mk_var(v,`:num#num#num#num#num`)) ["h";"j";"a";"b";"k";"l"] @
          [`mem:int32->byte`]) POLY1305_GROUPS_LOOP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN(LABEL_TAC "loop")]] THEN
  REWRITE_TAC reads THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`;`inp:int32`;`64*n+t`;`read events s0`] POLY1305_TEST64) THEN
  ASM_REWRITE_TAC reads THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s1" THENL
   [ALL_TAC; REMOVE_THEN "loop" MP_TAC THEN ASM_REWRITE_TAC reads THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s2" THEN
    REWRITE_TAC[POLY1305_HIDE_HIGH]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[POLY1305_HIDE_HIGH;poly1305_groups;MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0] THEN
  REPEAT CONJ_TAC THEN FIRST [MONOTONE_MAYCHANGE_TAC THEN NO_TAC; ASM_MESON_TAC[]]);;

let poly1305_tail = new_definition
 `poly1305_tail t mem inp h a =
   if 32<t then poly1305_pair_step h a (poly1305_block_at mem inp) else h`;;

let POLY1305_TAIL_CORRECT = prove
 (`!pc stk inp t h j a b mem.
   aligned 16 stk /\ aarch32_nowrap stk 176 /\ aarch32_nowrap inp t /\ t<=64 /\
   poly1305_bounded 28 h /\ poly1305_bounded 28 j /\ poly1305_bounded 27 a /\ poly1305_bounded 27 b ==>
   ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word(pc+0x2fc) /\
          read memory s = mem /\ read SP s = stk /\ read R2 s = inp /\ read R3 s = word t /\
          poly1305_acc_regs h j s /\ poly1305_r2_regs a b s /\
          read Q6 s = poly1305_pair64 (2 EXP 26-1) (2 EXP 26-1) /\
          read (memory :> bytes64 stk) s = word(2 EXP 24) /\
          read (memory :> bytes64 (word_add stk (word 8))) s = word(2 EXP 24))
     (\s. read PC s = word(pc+0x41c) /\ read R3 s = word(if 32<t then t-32 else t) /\
          poly1305_acc_regs (poly1305_tail t mem inp h a)
            (poly1305_tail t mem (word_add inp (word 16)) j b) s)
     (MAYCHANGE [PC;R1;R2;R3] ,, MAYCHANGE [Q3;Q4;Q5;Q7;Q8;Q9;Q10;Q13] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  let reads = fst POLY1305_ARM_EXEC :: SOME_FLAGS :: POLY1305_READS in
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `t<2 EXP 32` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `32<t` THENL
   [MP_TAC(SPECL ([`pc:num`;`stk:int32`;`inp:int32`] @
     map (fun v->mk_var(v,`:num#num#num#num#num`)) ["h";"j";"a";"b"] @
      [`poly1305_block_at mem inp`;`poly1305_block_at mem (word_add inp (word 16))`;`t-32`]) POLY1305_PAIR_CORRECT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[aarch32_nowrap]) THEN
          REWRITE_TAC[aarch32_nowrap] THEN ASM_ARITH_TAC; DISCH_THEN(LABEL_TAC "pair")];ALL_TAC] THEN
  ASM_REWRITE_TAC(reads @ [poly1305_tail]) THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`;`inp:int32`;`t:num`;`read events s0`] POLY1305_TEST32) THEN
  ASM_REWRITE_TAC reads THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s1" THENL
   [MP_TAC(SPECL [`s1:aarch32state`;`inp:int32`;`mem:int32->byte`] POLY1305_MSG_AT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "pair" MP_TAC THEN ASM_SIMP_TAC(reads @ [ARITH_RULE `32<t ==> 32+(t-32)=t`]) THEN
    AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s2" THEN REWRITE_TAC[POLY1305_HIDE_HIGH]; ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
  REPEAT CONJ_TAC THEN FIRST [MONOTONE_MAYCHANGE_TAC THEN NO_TAC; ASM_MESON_TAC[]]);;

let poly1305_run = new_definition
 `poly1305_run n t mem p h a k =
    poly1305_tail t mem (word_add p (word(64*n))) (poly1305_groups n mem p h a k) a`;;

(* A key lane starts at p or at p+16.  Only the 16 bytes fetched by that
   lane need to agree; the final unabsorbed suffix is never read. *)
let POLY1305_BLOCK_AT_EQ = prove
 (`!m1 m2 inp len off. read (bytes(inp,len)) m1 = read (bytes(inp,len)) m2 /\ off+16<=len ==>
      poly1305_block_at m1 (word_add inp (word off)) =
      poly1305_block_at m2 (word_add inp (word off))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTES_EQ] THEN STRIP_TAC THEN
  REWRITE_TAC[poly1305_block_at] THEN BINOP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; BYTES64_WBYTES; VAL_READ_WBYTES; DIMINDEX_64; ARITH; READ_BYTES_EQ] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;VAL_EQ] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let POLY1305_RUN_EQ = prove
 (`!n t m1 m2 inp off h a k. off<=16 /\
    read (bytes(inp,64*n+t)) m1 = read (bytes(inp,64*n+t)) m2 ==>
    poly1305_run n t m1 (word_add inp (word off)) h a k = poly1305_run n t m2 (word_add inp (word off)) h a k`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[poly1305_run;poly1305_groups;poly1305_tail;MULT_CLAUSES;WORD_ADD_0] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC POLY1305_BLOCK_AT_EQ THEN EXISTS_TAC `64*0+t` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!m. poly1305_run (SUC n) t m (word_add inp (word off)) h a k =
    poly1305_run n t m (word_add (word_add inp (word 64)) (word off))
       (poly1305_group_step h a k (poly1305_block_at m (word_add inp (word off)))
                                   (poly1305_block_at m (word_add inp (word (off+32))))) a k` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[poly1305_run;poly1305_groups;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;MULT_SUC] THEN
    REWRITE_TAC[ARITH_RULE `64+off=off+64`; ARITH_RULE `off+(64*n+64)=(off+64)+64*n`; ARITH_RULE `(off+64*n)+64=(off+64)+64*n`]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i+16 <= 64*SUC n+t ==> poly1305_block_at m1 (word_add inp (word i)) =
         poly1305_block_at m2 (word_add inp (word i))` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC POLY1305_BLOCK_AT_EQ THEN EXISTS_TAC `64*SUC n+t` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `off<=16 ==> off+16<=64*SUC n+t /\ (off+32)+16<=64*SUC n+t`] THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC (check (can (find_term (fun t->is_const t && fst(dest_const t)="poly1305_run")) o concl) th)) THEN
  ASM_REWRITE_TAC[READ_BYTES_EQ] THEN RULE_ASSUM_TAC(REWRITE_RULE[READ_BYTES_EQ]) THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* One lane's integer calculation over the field. The fused step uses the
   fourth power for the old accumulator and the square for the first block. *)
let poly1305_groups_value = define
 `(poly1305_groups_value 0 mem inp x a k = x MOD (2 EXP 130 - 5)) /\
  (poly1305_groups_value (SUC n) mem inp x a k =
    poly1305_groups_value n mem (word_add inp (word 64))
      ((x*k+(val(poly1305_block_at mem inp)+2 EXP 128)*a+
             (val(poly1305_block_at mem (word_add inp (word 32)))+2 EXP 128)) MOD (2 EXP 130 - 5)) a k)`;;

let POLY1305_GROUPS_FIELD = prove
 (`!n mem inp h a k x u v. poly1305_bounded 28 h /\ poly1305_bounded 27 a /\ poly1305_bounded 27 k /\
   (poly1305_radix26 h == x) (mod (2 EXP 130-5)) /\
   (poly1305_radix26 a == u) (mod (2 EXP 130-5)) /\
   (poly1305_radix26 k == v) (mod (2 EXP 130-5)) ==>
   (poly1305_radix26 (poly1305_groups n mem inp h a k) ==
     poly1305_groups_value n mem inp x u v) (mod (2 EXP 130-5))`,
  INDUCT_TAC THEN REWRITE_TAC[poly1305_groups;poly1305_groups_value] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[CONG]) THEN ASM_REWRITE_TAC[CONG;MOD_MOD_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC (check (can (find_term(fun t->is_const t && fst(dest_const t)="poly1305_groups_value")) o concl) th)) THEN
  ASM_SIMP_TAC[POLY1305_BOUND_WEAKEN;POLY1305_GROUP_STEP] THEN
  MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC
   `poly1305_radix26 h * poly1305_radix26 k +
    (val(poly1305_block_at mem inp)+2 EXP 128)*poly1305_radix26 a +
    (val(poly1305_block_at mem (word_add inp (word 32)))+2 EXP 128)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[POLY1305_GROUP_STEP]; ALL_TAC] THEN
  REWRITE_TAC[CONG_RMOD] THEN
  REPEAT (MATCH_MP_TAC CONG_ADD ORELSE MATCH_MP_TAC CONG_MULT ORELSE CONJ_TAC) THEN
  ASM_REWRITE_TAC[CONG_REFL]);;

let poly1305_run_value = new_definition
 `poly1305_run_value n t mem p x a k =
   let z = poly1305_groups_value n mem p x a k in
   if 32<t then (z*a+val(poly1305_block_at mem (word_add p (word(64*n))))+2 EXP 128) MOD (2 EXP 130-5)
   else z`;;

let POLY1305_RUN_FIELD = prove
 (`!n t mem p h a k. poly1305_bounded 28 h /\ poly1305_bounded 27 a /\ poly1305_bounded 27 k ==>
   (poly1305_radix26 (poly1305_run n t mem p h a k) ==
      poly1305_run_value n t mem p (poly1305_radix26 h) (poly1305_radix26 a) (poly1305_radix26 k)) (mod (2 EXP 130-5)) /\
   poly1305_bounded 28 (poly1305_run n t mem p h a k) /\
   (~(n=0) \/ 32<t ==> poly1305_bounded 27 (poly1305_run n t mem p h a k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`;`mem:int32->byte`;`p:int32`;`h:num#num#num#num#num`;`a:num#num#num#num#num`;`k:num#num#num#num#num`;
     `poly1305_radix26 h`;`poly1305_radix26 a`;`poly1305_radix26 k`] POLY1305_GROUPS_FIELD) THEN
  ASM_REWRITE_TAC[CONG_REFL] THEN DISCH_TAC THEN REWRITE_TAC[poly1305_run;poly1305_run_value;poly1305_tail;LET_DEF;LET_END_DEF] THEN
  ASM_CASES_TAC `32<t` THEN ASM_SIMP_TAC[POLY1305_GROUPS_BOUND;POLY1305_PAIR_STEP;POLY1305_BOUND_WEAKEN] THEN
  MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `poly1305_radix26 (poly1305_groups n mem p h a k)*poly1305_radix26 a+
       val(poly1305_block_at mem (word_add p (word(64*n))))+2 EXP 128` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[POLY1305_PAIR_STEP;POLY1305_GROUPS_BOUND]; ALL_TAC] THEN
  REWRITE_TAC[CONG_RMOD] THEN
  REPEAT (MATCH_MP_TAC CONG_ADD ORELSE MATCH_MP_TAC CONG_MULT ORELSE CONJ_TAC) THEN ASM_REWRITE_TAC[CONG_REFL]);;

let poly1305_stack_ones = new_definition
 `poly1305_stack_ones (stk:int32) mem <=>
   read (bytes64 stk) mem = word(2 EXP 24) /\ read (bytes64 (word_add stk (word 8))) mem = word(2 EXP 24)`;;
let POLY1305_BLOCKS_CORE = prove
 (`!n pc stk inp t h j a b k l mem.
   aligned 16 stk /\ aarch32_nowrap stk 176 /\ aarch32_nowrap inp (64*n+t) /\
   (n=0 \/ 0<t) /\ t<=64 /\ 64*n+t < 2 EXP 32 /\
   poly1305_bounded 28 h /\ poly1305_bounded 28 j /\ poly1305_bounded 27 a /\
   poly1305_bounded 27 b /\ poly1305_bounded 27 k /\ poly1305_bounded 27 l ==>
   ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\
          read PC s = word(pc+0xd4) /\ read (memory :> bytes(inp,64*n+t)) s = read (bytes(inp,64*n+t)) mem /\
          read SP s = stk /\ read R2 s = inp /\ read R3 s = word(64*n+t) /\
          poly1305_acc_regs h j s /\ poly1305_key_table stk a b k l s /\
          poly1305_r2_regs a b s /\ poly1305_r4_high k l s /\
          read Q6 s = poly1305_pair64 (2 EXP 26-1) (2 EXP 26-1) /\
          read Q7 s = poly1305_pair64 (2 EXP 24) (2 EXP 24) /\
          read Q15 s = poly1305_pair64 (2 EXP 24) (2 EXP 24))
     (\s. read PC s = word(pc+0x41c) /\ read R3 s = word(if 32<t then t-32 else t) /\
          poly1305_acc_regs (poly1305_run n t mem inp h a k)
            (poly1305_run n t mem (word_add inp (word 16)) j b l) s)
     (MAYCHANGE [PC;R1;R2;R3] ,,
      MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  let reads = fst POLY1305_ARM_EXEC :: SOME_FLAGS :: POLY1305_READS in
  let ks = map (fun v->mk_var(v,`:num#num#num#num#num`)) ["h";"j";"a";"b";"k";"l"] in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  GHOST_INTRO_TAC `actual:int32->byte` `read memory` THEN
  REWRITE_TAC (reads @ [READ_COMPONENT_COMPOSE]) THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `poly1305_stack_ones stk actual` ASSUME_TAC THENL
   [REWRITE_TAC[poly1305_stack_ones;GSYM (ASSUME `read memory (s0:aarch32state) = actual`)] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `read (bytes(inp:int32,64*n+t)) actual = read (bytes(inp,64*n+t)) mem` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun (off,h,a,k) -> MP_TAC(SPECL [`n:num`;`t:num`;`actual:int32->byte`;`mem:int32->byte`;`inp:int32`;off;h;a;k] POLY1305_RUN_EQ) THEN
    ASM_REWRITE_TAC[WORD_ADD_0;ARITH] THEN DISCH_THEN(ASSUME_TAC o SYM))
    [`0`,el 0 ks,el 2 ks,el 4 ks; `16`,el 1 ks,el 3 ks,el 5 ks] THEN
  MP_TAC(SPECL ([`n:num`;`pc:num`;`stk:int32`;`inp:int32`;`t:num`] @ ks @ [`actual:int32->byte`]) POLY1305_GROUPS_ENTER) THEN
  ASM_REWRITE_TAC(reads @ [READ_COMPONENT_COMPOSE]) THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s1" THEN
  REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
  TRY (ASM_REWRITE_TAC[GSYM poly1305_stack_ones] THEN NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`;`stk:int32`;`word_add inp (word(64*n)):int32`;`t:num`;
     `poly1305_groups n actual inp h a k`;`poly1305_groups n actual (word_add inp (word 16)) j b l`;
     el 2 ks;el 3 ks;`actual:int32->byte`] POLY1305_TAIL_CORRECT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[POLY1305_GROUPS_BOUND] THEN MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN
    EXISTS_TAC `64*n+t` THEN ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC(reads @ [READ_COMPONENT_COMPOSE; GSYM poly1305_stack_ones]) THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s2" THEN
  REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
  TRY (ASM_REWRITE_TAC[GSYM poly1305_stack_ones] THEN NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[poly1305_run;POLY1305_HIDE_HIGH;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `16+n=n+16`] THEN
  REPEAT CONJ_TAC THEN MONOTONE_MAYCHANGE_TAC);;

let POLY1305_BLOCKS_PROLOGUE = prove
 (`!pc sp q4 q5 q6 q7. let saved = word_add sp (word 4294967232):int32 in
    let stk = word_and (word_add sp (word 4294967040)) (word 4294967264):int32 in
    aligned 8 sp /\ aarch32_nowrap saved 64 /\ nonoverlapping (word pc,0x57c) (saved,64) ==>
    ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word pc /\ read SP s = sp /\ read Q4 s = q4 /\ read Q5 s = q5 /\ read Q6 s = q6 /\ read Q7 s = q7)
    (\s. read PC s = word(pc+0x10) /\ read SP s = stk /\ read R12 s = saved /\ poly1305_saved saved q4 q5 q6 q7 s)
    (MAYCHANGE [PC;SP;R12] ,, MAYCHANGE [memory :> bytes(saved,64)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[poly1305_saved;LET_DEF;LET_END_DEF;fst POLY1305_ARM_EXEC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC POLY1305_ARM_EXEC (1--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ARITH] THEN REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_BLAST THEN NO_TAC; MONOTONE_MAYCHANGE_TAC]);;

let POLY1305_LENGTH_CANONICAL = prove
 (`!len. let n=(len-1) DIV 64 in let t=len-64*n in
   64*n+t=len /\ (n=0 \/ 0<t) /\ t<=64 /\
   (if 32<t then t-32 else t) = (if len=0 then 0 else (len-1) MOD 32+1)`,
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MP_TAC(SPEC `len:num` POLY1305_LENGTH) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `t:num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  SUBGOAL_THEN `(len-1) DIV 64 = k` ASSUME_TAC THENL
   [ASM_CASES_TAC `len=0` THENL [ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `t-1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `len-64*k=t` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

let POLY1305_RESTORE_SP = prove
 (`!sp saved:int32. word_add sp (word 4294967232) = saved ==> word_add saved (word 64) = sp`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[WORD_ADD_0]);;

let POLY1305_CALL_CORRECT = prove
 (`!pc sp h keys inp ret n t x y a b k l mem.
    let saved = word_add sp (word 4294967232):int32 in
    let stk = word_and (word_add sp (word 4294967040)) (word 4294967264):int32 in
    aligned 8 sp /\ aligned 16 h /\ aligned 16 stk /\ aligned 4 saved /\
    aarch32_nowrap h 40 /\ aarch32_nowrap keys 88 /\ aarch32_nowrap inp (64*n+t) /\
    aarch32_nowrap saved 64 /\ aarch32_nowrap stk 176 /\ aarch32_bx_target ret /\
    ALL (nonoverlapping (saved,64)) [word pc,0x57c; h,40; keys,88; inp,64*n+t] /\
    ALL (nonoverlapping (stk,176)) [saved,64; word pc,0x57c; inp,64*n+t] /\
    nonoverlapping (word pc,0x57c) (h,40) /\ (n=0 \/ 0<t) /\ t<=64 /\ 64*n+t < 2 EXP 32 /\
    poly1305_bounded 28 x /\ poly1305_bounded 28 y /\
    poly1305_bounded 27 a /\ poly1305_bounded 27 b /\ poly1305_bounded 27 k /\ poly1305_bounded 27 l ==>
    ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word pc /\
           read SP s = sp /\ read LR s = ret /\ C_ARGUMENTS [h;keys;inp;word(64*n+t)] s /\
           poly1305_memory h x y s /\ poly1305_memory keys a b s /\ poly1305_memory (word_add keys (word 48)) k l s /\
           read (memory :> bytes(inp,64*n+t)) s = read (bytes(inp,64*n+t)) mem)
      (\s. read PC s = ret /\ read SP s = sp /\ read R0 s = word(if 32<t then t-32 else t) /\
           poly1305_memory h (poly1305_run n t mem inp x a k) (poly1305_run n t mem (word_add inp (word 16)) y b l) s)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(h,40); memory :> bytes(saved,64); memory :> bytes(stk,176)])`,
  let reads = fst POLY1305_ARM_EXEC :: SOME_FLAGS :: C_ARGUMENTS :: poly1305_projections poly1305_memory :: POLY1305_READS in
  let ds = map (fun v->mk_var(v,`:num#num#num#num#num`)) ["x";"y";"a";"b";"k";"l"] in
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;ALL] THEN
  ABBREV_TAC `saved = word_add sp (word 4294967232):int32` THEN
  ABBREV_TAC `stk = word_and (word_add sp (word 4294967040)) (word 4294967264):int32` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `nonoverlapping (word pc:int32,0x57c) (word_add sp (word 4294967232):int32,64)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL ([`pc:num`;`stk:int32`;`h:int32`;`keys:int32`] @ ds @ [`64*n+t`]) POLY1305_BLOCKS_PREPARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];DISCH_THEN(LABEL_TAC "prepare")] THEN
  ABBREV_TAC `source = read (bytes(inp:int32,64*n+t)) (mem:int32->byte)` THEN
  (fun src ->
  REWRITE_TAC(reads @ [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ARITH; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c) [`Q4`;`Q5`;`Q6`;`Q7`] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`;`sp:int32`;`init_Q4:int128`;`init_Q5:int128`;`init_Q6:int128`;`init_Q7:int128`] POLY1305_BLOCKS_PROLOGUE) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;fst POLY1305_ARM_EXEC;poly1305_saved] THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s4" THEN
  REMOVE_THEN "prepare" MP_TAC THEN ASM_REWRITE_TAC(reads @ [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ARITH]) THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s5" THEN
  REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
  TRY (ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
  MP_TAC(SPECL ([`n:num`;`pc:num`;`stk:int32`;`inp:int32`;`t:num`] @ ds @ [`mem:int32->byte`]) POLY1305_BLOCKS_CORE) THEN
   ASM_REWRITE_TAC (src :: reads) THEN CONV_TAC NUM_REDUCE_CONV THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s6" THEN
  REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
  TRY (ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`;`saved:int32`;`h:int32`;`if 32<t then t-32 else t`;`ret:int32`;
    `poly1305_run n t mem inp x a k`;`poly1305_run n t mem (word_add inp (word 16)) y b l`;`init_Q4:int128`;`init_Q5:int128`;`init_Q6:int128`;`init_Q7:int128`] POLY1305_BLOCKS_STORE) THEN
   ASM_REWRITE_TAC (poly1305_saved::reads) THEN AARCH32_BIGSTEP_TAC POLY1305_ARM_EXEC "s7" THEN
  REWRITE_TAC[POLY1305_HIDE_HIGH] THEN
  TRY (ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES;POLY1305_HIDE_HIGH] THEN
  REPEAT CONJ_TAC THEN FIRST [MATCH_MP_TAC POLY1305_RESTORE_SP THEN ASM_REWRITE_TAC[] THEN NO_TAC; MONOTONE_MAYCHANGE_TAC]) (ASSUME `read (bytes(inp:int32,64*n+t)) (mem:int32->byte) = source`));;

let OPENSSL_POLY1305_NEON2_BLOCKS_CORRECT = prove
 (`!pc sp h keys inp ret len x y a b k l mem.
    let n = (len-1) DIV 64 in
    let t = len-64*n in
    let saved = word_add sp (word 4294967232):int32 in
    let stk = word_and (word_add sp (word 4294967040)) (word 4294967264):int32 in
    aligned 8 sp /\ aligned 16 h /\ aligned 16 stk /\ aligned 4 saved /\
    aarch32_nowrap h 40 /\ aarch32_nowrap keys 88 /\ aarch32_nowrap inp len /\
    aarch32_nowrap saved 64 /\ aarch32_nowrap stk 176 /\ aarch32_bx_target ret /\
    ALL (nonoverlapping (saved,64)) [word pc,0x57c; h,40; keys,88; inp,len] /\
    ALL (nonoverlapping (stk,176)) [saved,64; word pc,0x57c; inp,len] /\
    nonoverlapping (word pc,0x57c) (h,40) /\ len < 2 EXP 32 /\
    poly1305_bounded 28 x /\ poly1305_bounded 28 y /\
    poly1305_bounded 27 a /\ poly1305_bounded 27 b /\ poly1305_bounded 27 k /\ poly1305_bounded 27 l ==>
    ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) poly1305_arm_mc /\ read PC s = word pc /\
           read SP s = sp /\ read LR s = ret /\ C_ARGUMENTS [h;keys;inp;word len] s /\
           poly1305_memory h x y s /\ poly1305_memory keys a b s /\ poly1305_memory (word_add keys (word 48)) k l s /\
           read (memory :> bytes(inp,len)) s = read (bytes(inp,len)) mem)
      (\s. read PC s = ret /\ read SP s = sp /\ read R0 s = word(if len=0 then 0 else (len-1) MOD 32+1) /\
           poly1305_memory h (poly1305_run n t mem inp x a k) (poly1305_run n t mem (word_add inp (word 16)) y b l) s)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(h,40); memory :> bytes(saved,64); memory :> bytes(stk,176)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPEC `len:num` POLY1305_LENGTH_CANONICAL) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL ([`pc:num`;`sp:int32`;`h:int32`;`keys:int32`;`inp:int32`;`ret:int32`;`(len-1) DIV 64`;`len-64*((len-1) DIV 64)`] @
       map (fun v->mk_var(v,`:num#num#num#num#num`)) ["x";"y";"a";"b";"k";"l"] @ [`mem:int32->byte`]) POLY1305_CALL_CORRECT) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]);;
