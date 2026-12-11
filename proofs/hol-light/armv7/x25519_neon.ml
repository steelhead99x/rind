(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * Copyright 2015 The BoringSSL Authors
 * SPDX-License-Identifier: Apache-2.0
 *)

(* ========================================================================= *)
(* BoringSSL's x25519_NEON, as rind's build emits it.                        *)
(* ========================================================================= *)

(* The A32 routine `x25519_NEON` in rind's low::arm::curve25519, BoringSSL's
   import of SUPERCOP's `neon2` Montgomery ladder, which armv7 runs for
   X25519's shared secret where the CPU has NEON. Its theorems hold for a
   caller in A32 or T32, so they cover every armv7 target.

   The proof goes block by block. Within a block, X25519_XSTEPS_TAC steps
   the model and names each 64-bit lane of the Q registers, so the terms
   stay small; X25519_LIFT_TAC then follows the names from the slots the
   block writes back to its inputs, giving each lane's signed value as an
   integer expression with numeral bounds that rule out overflow, and
   checks that the slots' values are congruent mod p_25519 to the result,
   the carries left as atoms. Between blocks, a slot is five 64-bit words,
   ten signed 32-bit limbs at radix 2^25.5 (x25519_neon_fe), each within a
   bound (x25519_neon_bounded): a multiplication takes limbs within
   2^26 + 2^22 (even) and 2^25 + 2^22 (odd) and leaves them within 2^25 and
   2^24 + 2^8, so the sum or difference of two results is a valid input.

   X25519_NEON_SUBROUTINE_CORRECT is the routine's theorem: it writes
   rfcx25519 of the scalar and the point, RFC 7748's X25519, for a caller
   that leaves it 832 bytes below sp. It composes the blocks' theorems as
   big steps: X25519_NEON_CORE runs from the aligned frame to the epilogue
   through the prologue, the unpack, the ladder's 255 bits, the inversion,
   and the freeze, and the subroutine theorem adds the frame's setup and
   teardown around it.

   The routine, by PC, with slots at playground1 = sp + 32 (r3):
     0x0000-0x0034  frame: vpush q4-q7, sp aligned down to 32, r4-r11 saved
     0x0034-0x00cc  constants at sp + 512..575, 121666 at +0, scalar
                    clamped into sp + 704
     0x00cc-0x02ac  the point unpacked into +48 (x1)
     0x02ac-0x0320  x2 = 1 at +96, z2 = 0 at +144, x3 = x1 at +192,
                    z3 = 1 at +240
     0x0320-0x17f0  the ladder, bit 254 down to 0:
       0x0320-0x0458  conditional swap, then x2 +- z2, x3 +- z3
       0x0458-0x070c  two squarings: +96, +144 to +288, +336
       0x070c-0x0b7c  two multiplications: +240 * +96 to +144,
                      +192 * +144 to +96
       0x0b7c-0x0c10  +288 - +336 to +240; +144 +- +96 to +144, +192
       0x0c10-0x1080  two multiplications: +0 * +240 to +288,
                      +288 * +336 to +96
       0x1080-0x1334  two squarings: +144, +192 in place
       0x1334-0x1370  +336 + +288 to +288
       0x1370-0x17e0  two multiplications: +48 * +144 to +240,
                      +240 * +288 to +144
     0x17f0-0x1f08  x2 / z2 into +144, by an addition chain of 12 rounds,
                    each a squaring loop (its body at 0x18c4-0x1bb4,
                    X25519_NEON_18C4) and a multiplication
     0x1f08-0x206c  +144 frozen and packed into the output
     0x206c-0x2094  r4-r11 and sp restored, d8-d15 popped, and the return *)

needs "aarch32/proofs/base.ml";;
needs "aarch32/proofs/consttime.ml";;
needs "EC/curve25519.ml";;
needs "EC/x25519.ml";;
needs "EC/formulary_xzprojective.ml";;

(* admin/prove writes the routine's bytes, as rind's release build for
   armv7-unknown-linux-gnueabihf emits them, to armv7/x25519_neon.bin, and
   the definition fails unless they are these. *)
let x25519_neon_mc = define_assert_word_list "x25519_neon_mc"
  (term_of_bytes (load_file "armv7/x25519_neon.bin"))
[
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe1a0c00d; (* mov r12, sp *)
  0xe24dde2e; (* sub sp, sp, #736 *)
  0xe3cdd01f; (* bic sp, sp, #31 *)
  0xe1cd40f0; (* strd r4, r5, [sp] *)
  0xe1cd60f8; (* strd r6, r7, [sp, #8] *)
  0xe1cd81f0; (* strd r8, r9, [sp, #16] *)
  0xe1cda1f8; (* strd r10, r11, [sp, #24] *)
  0xe58dc1e0; (* str r12, [sp, #0x1e0] *)
  0xe58de1e4; (* str lr, [sp, #0x1e4] *)
  0xe1a00000; (* mov r0, r0 *)
  0xe1a01001; (* mov r1, r1 *)
  0xe1a02002; (* mov r2, r2 *)
  0xe28d3020; (* add r3, sp, #32 *)
  0xe3a04000; (* mov r4, #0 *)
  0xe3a050fe; (* mov r5, #254 *)
  0xf2800051; (* vmov.i32 q0, #0x1 *)
  0xf3b920d0; (* vshr.u64 q1, q0, #0x7 *)
  0xf3b800d0; (* vshr.u64 q0, q0, #0x8 *)
  0xf2814013; (* vmov.i32 d4, #0x13 *)
  0xf2825016; (* vmov.i32 d5, #0x26 *)
  0xe28d6c02; (* add r6, sp, #512 *)
  0xf4062a2f; (* vst1.8 {d2, d3}, [r6:128] *)
  0xe28d6e21; (* add r6, sp, #528 *)
  0xf4060a2f; (* vst1.8 {d0, d1}, [r6:128] *)
  0xe28d6e22; (* add r6, sp, #544 *)
  0xf4064a2f; (* vst1.8 {d4, d5}, [r6:128] *)
  0xe2836000; (* add r6, r3, #0 *)
  0xf2804050; (* vmov.i32 q2, #0x0 *)
  0xf4064a2d; (* vst1.8 {d4, d5}, [r6:128]! *)
  0xf4064a2d; (* vst1.8 {d4, d5}, [r6:128]! *)
  0xf406471f; (* vst1.8 {d4}, [r6:64] *)
  0xe2836000; (* add r6, r3, #0 *)
  0xe3a07d0f; (* mov r7, #960 *)
  0xe2477002; (* sub r7, r7, #2 *)
  0xe2677000; (* rsb r7, r7, #0 *)
  0xe0477387; (* sub r7, r7, r7, lsl #7 *)
  0xe5867000; (* str r7, [r6] *)
  0xe28d6d0b; (* add r6, sp, #704 *)
  0xf4214a0d; (* vld1.8 {d4, d5}, [r1]! *)
  0xf4216a0f; (* vld1.8 {d6, d7}, [r1] *)
  0xf4064a2d; (* vst1.8 {d4, d5}, [r6:128]! *)
  0xf4066a2f; (* vst1.8 {d6, d7}, [r6:128] *)
  0xe2461010; (* sub r1, r6, #16 *)
  0xe5d16000; (* ldrb r6, [r1] *)
  0xe20660f8; (* and r6, r6, #248 *)
  0xe5c16000; (* strb r6, [r1] *)
  0xe5d1601f; (* ldrb r6, [r1, #0x1f] *)
  0xe206607f; (* and r6, r6, #127 *)
  0xe3866040; (* orr r6, r6, #64 *)
  0xe5c1601f; (* strb r6, [r1, #0x1f] *)
  0xf2804e7f; (* vmov.i64 q2, #0xffffffff *)
  0xf3b960d4; (* vshr.u64 q3, q2, #0x7 *)
  0xf3ba40d4; (* vshr.u64 q2, q2, #0x6 *)
  0xf422870f; (* vld1.8 {d8}, [r2] *)
  0xf422a70f; (* vld1.8 {d10}, [r2] *)
  0xe2822006; (* add r2, r2, #6 *)
  0xf422c70f; (* vld1.8 {d12}, [r2] *)
  0xf422e70f; (* vld1.8 {d14}, [r2] *)
  0xe2822006; (* add r2, r2, #6 *)
  0xf462070f; (* vld1.8 {d16}, [r2] *)
  0xe2822004; (* add r2, r2, #4 *)
  0xf462270f; (* vld1.8 {d18}, [r2] *)
  0xf462470f; (* vld1.8 {d20}, [r2] *)
  0xe2822006; (* add r2, r2, #6 *)
  0xf462670f; (* vld1.8 {d22}, [r2] *)
  0xe2822002; (* add r2, r2, #2 *)
  0xf462870f; (* vld1.8 {d24}, [r2] *)
  0xf462a70f; (* vld1.8 {d26}, [r2] *)
  0xf3a6a0da; (* vshr.u64 q5, q5, #0x1a *)
  0xf3bdc0dc; (* vshr.u64 q6, q6, #0x3 *)
  0xf3a3e0de; (* vshr.u64 q7, q7, #0x1d *)
  0xf3fa00f0; (* vshr.u64 q8, q8, #0x6 *)
  0xf3e740f4; (* vshr.u64 q10, q10, #0x19 *)
  0xf3fd60f6; (* vshr.u64 q11, q11, #0x3 *)
  0xf3f480f8; (* vshr.u64 q12, q12, #0xc *)
  0xf3daa0fa; (* vshr.u64 q13, q13, #0x26 *)
  0xf2088154; (* vand q4, q4, q2 *)
  0xf20cc154; (* vand q6, q6, q2 *)
  0xf24001d4; (* vand q8, q8, q2 *)
  0xf24441d4; (* vand q10, q10, q2 *)
  0xf20841d4; (* vand q2, q12, q2 *)
  0xf20aa156; (* vand q5, q5, q3 *)
  0xf20ee156; (* vand q7, q7, q3 *)
  0xf24221d6; (* vand q9, q9, q3 *)
  0xf24661d6; (* vand q11, q11, q3 *)
  0xf20a61d6; (* vand q3, q13, q3 *)
  0xe2832030; (* add r2, r3, #48 *)
  0xf2788842; (* vadd.i64 q12, q4, q1 *)
  0xf274a8c2; (* vadd.i64 q13, q10, q1 *)
  0xf2e680f8; (* vshr.s64 q12, q12, #0x1a *)
  0xf2e6a0fa; (* vshr.s64 q13, q13, #0x1a *)
  0xf23aa868; (* vadd.i64 q5, q5, q12 *)
  0xf2da85f8; (* vshl.i64 q12, q12, #0x1a *)
  0xf27ac840; (* vadd.i64 q14, q5, q0 *)
  0xf27668ea; (* vadd.i64 q11, q11, q13 *)
  0xf2daa5fa; (* vshl.i64 q13, q13, #0x1a *)
  0xf276e8c0; (* vadd.i64 q15, q11, q0 *)
  0xf3388868; (* vsub.i64 q4, q4, q12 *)
  0xf2e780fc; (* vshr.s64 q12, q14, #0x19 *)
  0xf37448ea; (* vsub.i64 q10, q10, q13 *)
  0xf2e7a0fe; (* vshr.s64 q13, q15, #0x19 *)
  0xf23cc868; (* vadd.i64 q6, q6, q12 *)
  0xf2d985f8; (* vshl.i64 q12, q12, #0x19 *)
  0xf27cc842; (* vadd.i64 q14, q6, q1 *)
  0xf234486a; (* vadd.i64 q2, q2, q13 *)
  0xf33aa868; (* vsub.i64 q5, q5, q12 *)
  0xf2e680fc; (* vshr.s64 q12, q14, #0x1a *)
  0xf2d9a5fa; (* vshl.i64 q13, q13, #0x19 *)
  0xf274c842; (* vadd.i64 q14, q2, q1 *)
  0xf23ee868; (* vadd.i64 q7, q7, q12 *)
  0xf2da85f8; (* vshl.i64 q12, q12, #0x1a *)
  0xf27ee840; (* vadd.i64 q15, q7, q0 *)
  0xf37668ea; (* vsub.i64 q11, q11, q13 *)
  0xf2e6a0fc; (* vshr.s64 q13, q14, #0x1a *)
  0xf33cc868; (* vsub.i64 q6, q6, q12 *)
  0xf2e780fe; (* vshr.s64 q12, q15, #0x19 *)
  0xf236686a; (* vadd.i64 q3, q3, q13 *)
  0xf2daa5fa; (* vshl.i64 q13, q13, #0x1a *)
  0xf276c840; (* vadd.i64 q14, q3, q0 *)
  0xf27008e8; (* vadd.i64 q8, q8, q12 *)
  0xf2d985f8; (* vshl.i64 q12, q12, #0x19 *)
  0xf270e8c2; (* vadd.i64 q15, q8, q1 *)
  0xe2822008; (* add r2, r2, #8 *)
  0xf334486a; (* vsub.i64 q2, q2, q13 *)
  0xf2e7a0fc; (* vshr.s64 q13, q14, #0x19 *)
  0xf33ee868; (* vsub.i64 q7, q7, q12 *)
  0xf2e680fe; (* vshr.s64 q12, q15, #0x1a *)
  0xf27ac8ea; (* vadd.i64 q14, q13, q13 *)
  0xf27228e8; (* vadd.i64 q9, q9, q12 *)
  0xf3bac08e; (* vtrn.32 d12, d14 *)
  0xf2da85f8; (* vshl.i64 q12, q12, #0x1a *)
  0xf3bad08f; (* vtrn.32 d13, d15 *)
  0xf23208c0; (* vadd.i64 q0, q9, q0 *)
  0xf238886c; (* vadd.i64 q4, q4, q14 *)
  0xf402c71d; (* vst1.8 {d12}, [r2:64]! *)
  0xf284c5fa; (* vshl.i64 q6, q13, #0x4 *)
  0xf330e8e8; (* vsub.i64 q7, q8, q12 *)
  0xf2a700d0; (* vshr.s64 q0, q0, #0x19 *)
  0xf238884c; (* vadd.i64 q4, q4, q6 *)
  0xf234c8c0; (* vadd.i64 q6, q10, q0 *)
  0xf29905d0; (* vshl.i64 q0, q0, #0x19 *)
  0xf27c0842; (* vadd.i64 q8, q6, q1 *)
  0xf238886a; (* vadd.i64 q4, q4, q13 *)
  0xf2d945fa; (* vshl.i64 q10, q13, #0x19 *)
  0xf2382842; (* vadd.i64 q1, q4, q1 *)
  0xf33208c0; (* vsub.i64 q0, q9, q0 *)
  0xf2e600f0; (* vshr.s64 q8, q8, #0x1a *)
  0xf3366864; (* vsub.i64 q3, q3, q10 *)
  0xf3bae080; (* vtrn.32 d14, d0 *)
  0xf2a620d2; (* vshr.s64 q1, q1, #0x1a *)
  0xf3baf081; (* vtrn.32 d15, d1 *)
  0xf23608e0; (* vadd.i64 q0, q11, q8 *)
  0xf402e71f; (* vst1.8 {d14}, [r2:64] *)
  0xf29ae5f0; (* vshl.i64 q7, q8, #0x1a *)
  0xf23aa842; (* vadd.i64 q5, q5, q1 *)
  0xf3ba4086; (* vtrn.32 d4, d6 *)
  0xf29a25d2; (* vshl.i64 q1, q1, #0x1a *)
  0xf3ba5087; (* vtrn.32 d5, d7 *)
  0xf33c684e; (* vsub.i64 q3, q6, q7 *)
  0xe2822010; (* add r2, r2, #16 *)
  0xf3382842; (* vsub.i64 q1, q4, q1 *)
  0xf402471f; (* vst1.8 {d4}, [r2:64] *)
  0xf3ba6080; (* vtrn.32 d6, d0 *)
  0xf3ba7081; (* vtrn.32 d7, d1 *)
  0xe2422008; (* sub r2, r2, #8 *)
  0xf3ba208a; (* vtrn.32 d2, d10 *)
  0xf3ba308b; (* vtrn.32 d3, d11 *)
  0xf402671f; (* vst1.8 {d6}, [r2:64] *)
  0xe2422018; (* sub r2, r2, #24 *)
  0xf402271f; (* vst1.8 {d2}, [r2:64] *)
  0xe2832060; (* add r2, r3, #96 *)
  0xf2800050; (* vmov.i32 q0, #0x0 *)
  0xf2802e31; (* vmov.i64 d2, #0xff *)
  0xf2803e30; (* vmov.i64 d3, #0x0 *)
  0xf3b92052; (* vshr.u32 q1, q1, #0x7 *)
  0xf4022a2d; (* vst1.8 {d2, d3}, [r2:128]! *)
  0xf4020a2d; (* vst1.8 {d0, d1}, [r2:128]! *)
  0xf402071f; (* vst1.8 {d0}, [r2:64] *)
  0xe2832090; (* add r2, r3, #144 *)
  0xf2800050; (* vmov.i32 q0, #0x0 *)
  0xf4020a2d; (* vst1.8 {d0, d1}, [r2:128]! *)
  0xf4020a2d; (* vst1.8 {d0, d1}, [r2:128]! *)
  0xf402071f; (* vst1.8 {d0}, [r2:64] *)
  0xe28320f0; (* add r2, r3, #240 *)
  0xf2800050; (* vmov.i32 q0, #0x0 *)
  0xf2802e31; (* vmov.i64 d2, #0xff *)
  0xf2803e30; (* vmov.i64 d3, #0x0 *)
  0xf3b92052; (* vshr.u32 q1, q1, #0x7 *)
  0xf4022a2d; (* vst1.8 {d2, d3}, [r2:128]! *)
  0xf4020a2d; (* vst1.8 {d0, d1}, [r2:128]! *)
  0xf402071f; (* vst1.8 {d0}, [r2:64] *)
  0xe2832030; (* add r2, r3, #48 *)
  0xe28360c0; (* add r6, r3, #192 *)
  0xf4220a2d; (* vld1.8 {d0, d1}, [r2:128]! *)
  0xf4222a2d; (* vld1.8 {d2, d3}, [r2:128]! *)
  0xf422471f; (* vld1.8 {d4}, [r2:64] *)
  0xf4060a2d; (* vst1.8 {d0, d1}, [r6:128]! *)
  0xf4062a2d; (* vst1.8 {d2, d3}, [r6:128]! *)
  0xf406471f; (* vst1.8 {d4}, [r6:64] *)
  0xe1a021a5; (* lsr r2, r5, #3 *)
  0xe2056007; (* and r6, r5, #7 *)
  0xe7d12002; (* ldrb r2, [r1, r2] *)
  0xe1a02632; (* lsr r2, r2, r6 *)
  0xe2022001; (* and r2, r2, #1 *)
  0xe58d51e8; (* str r5, [sp, #0x1e8] *)
  0xe0244002; (* eor r4, r4, r2 *)
  0xe58d21ec; (* str r2, [sp, #0x1ec] *)
  0xe2642000; (* rsb r2, r4, #0 *)
  0xe2834060; (* add r4, r3, #96 *)
  0xe28350c0; (* add r5, r3, #192 *)
  0xe2836090; (* add r6, r3, #144 *)
  0xf4248a2d; (* vld1.8 {d8, d9}, [r4:128]! *)
  0xe28370f0; (* add r7, r3, #240 *)
  0xf425aa2d; (* vld1.8 {d10, d11}, [r5:128]! *)
  0xf308c15a; (* veor q6, q4, q5 *)
  0xf426ea2d; (* vld1.8 {d14, d15}, [r6:128]! *)
  0xeea02b90; (* vdup.32 q8, r2 *)
  0xf4672a2d; (* vld1.8 {d18, d19}, [r7:128]! *)
  0xf34e4172; (* veor q10, q7, q9 *)
  0xf4646a2d; (* vld1.8 {d22, d23}, [r4:128]! *)
  0xf20cc170; (* vand q6, q6, q8 *)
  0xf4658a2d; (* vld1.8 {d24, d25}, [r5:128]! *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf466aa2d; (* vld1.8 {d26, d27}, [r6:128]! *)
  0xf308815c; (* veor q4, q4, q6 *)
  0xf467ca2d; (* vld1.8 {d28, d29}, [r7:128]! *)
  0xf30aa15c; (* veor q5, q5, q6 *)
  0xf424071f; (* vld1.8 {d0}, [r4:64] *)
  0xf30ec174; (* veor q6, q7, q10 *)
  0xf425271f; (* vld1.8 {d2}, [r5:64] *)
  0xf302e1f4; (* veor q7, q9, q10 *)
  0xf426471f; (* vld1.8 {d4}, [r6:64] *)
  0xf34621f8; (* veor q9, q11, q12 *)
  0xf427671f; (* vld1.8 {d6}, [r7:64] *)
  0xf3404152; (* veor q10, q0, q1 *)
  0xe2442020; (* sub r2, r4, #32 *)
  0xf24221f0; (* vand q9, q9, q8 *)
  0xe2454020; (* sub r4, r5, #32 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xe2465020; (* sub r5, r6, #32 *)
  0xf34661f2; (* veor q11, q11, q9 *)
  0xe2476020; (* sub r6, r7, #32 *)
  0xf3000174; (* veor q0, q0, q10 *)
  0xf34821f2; (* veor q9, q12, q9 *)
  0xf3022174; (* veor q1, q1, q10 *)
  0xf34a41fc; (* veor q10, q13, q14 *)
  0xf3448156; (* veor q12, q2, q3 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24801f0; (* vand q8, q12, q8 *)
  0xf34a81f4; (* veor q12, q13, q10 *)
  0xf3044170; (* veor q2, q2, q8 *)
  0xf34c41f4; (* veor q10, q14, q10 *)
  0xf3066170; (* veor q3, q3, q8 *)
  0xf268084c; (* vadd.i32 q8, q4, q6 *)
  0xf328884c; (* vsub.i32 q4, q4, q6 *)
  0xf4420a2d; (* vst1.8 {d16, d17}, [r2:128]! *)
  0xf226c8e8; (* vadd.i32 q6, q11, q12 *)
  0xf4058a2d; (* vst1.8 {d8, d9}, [r5:128]! *)
  0xf32688e8; (* vsub.i32 q4, q11, q12 *)
  0xf402ca2d; (* vst1.8 {d12, d13}, [r2:128]! *)
  0xf220c844; (* vadd.i32 q6, q0, q2 *)
  0xf4058a2d; (* vst1.8 {d8, d9}, [r5:128]! *)
  0xf3200844; (* vsub.i32 q0, q0, q2 *)
  0xf402c71f; (* vst1.8 {d12}, [r2:64] *)
  0xf22a484e; (* vadd.i32 q2, q5, q7 *)
  0xf405071f; (* vst1.8 {d0}, [r5:64] *)
  0xf32a084e; (* vsub.i32 q0, q5, q7 *)
  0xf4044a2d; (* vst1.8 {d4, d5}, [r4:128]! *)
  0xf22248e4; (* vadd.i32 q2, q9, q10 *)
  0xf4060a2d; (* vst1.8 {d0, d1}, [r6:128]! *)
  0xf32208e4; (* vsub.i32 q0, q9, q10 *)
  0xf4044a2d; (* vst1.8 {d4, d5}, [r4:128]! *)
  0xf2224846; (* vadd.i32 q2, q1, q3 *)
  0xf4060a2d; (* vst1.8 {d0, d1}, [r6:128]! *)
  0xf3220846; (* vsub.i32 q0, q1, q3 *)
  0xf404471f; (* vst1.8 {d4}, [r4:64] *)
  0xf406071f; (* vst1.8 {d0}, [r6:64] *)
  0xe28d2e22; (* add r2, sp, #544 *)
  0xe2834060; (* add r4, r3, #96 *)
  0xe2835090; (* add r5, r3, #144 *)
  0xf4220a2f; (* vld1.8 {d0, d1}, [r2:128] *)
  0xf4242a2d; (* vld1.8 {d2, d3}, [r4:128]! *)
  0xf4254a2d; (* vld1.8 {d4, d5}, [r5:128]! *)
  0xf3ba21c4; (* vzip.32 q1, q2 *)
  0xf4246a2d; (* vld1.8 {d6, d7}, [r4:128]! *)
  0xf4258a2d; (* vld1.8 {d8, d9}, [r5:128]! *)
  0xf2a1a552; (* vshl.i32 q5, q1, #0x1 *)
  0xf3ba61c8; (* vzip.32 q3, q4 *)
  0xf2a1c554; (* vshl.i32 q6, q2, #0x1 *)
  0xf424e71f; (* vld1.8 {d14}, [r4:64] *)
  0xf2e10556; (* vshl.i32 q8, q3, #0x1 *)
  0xf425f71f; (* vld1.8 {d15}, [r5:64] *)
  0xf2e12558; (* vshl.i32 q9, q4, #0x1 *)
  0xf2675911; (* vmul.i32 d21, d7, d1 *)
  0xf3bae08f; (* vtrn.32 d14, d15 *)
  0xf2686950; (* vmul.i32 q11, q4, q0 *)
  0xf22e0950; (* vmul.i32 q0, q7, q0 *)
  0xf2e28c02; (* vmull.s32 q12, d2, d2 *)
  0xf2eb8801; (* vmlal.s32 q12, d11, d1 *)
  0xf2ec8800; (* vmlal.s32 q12, d12, d0 *)
  0xf2ed8827; (* vmlal.s32 q12, d13, d23 *)
  0xf2e088a6; (* vmlal.s32 q12, d16, d22 *)
  0xf2e78825; (* vmlal.s32 q12, d7, d21 *)
  0xf2e24c0b; (* vmull.s32 q10, d2, d11 *)
  0xf2e44801; (* vmlal.s32 q10, d4, d1 *)
  0xf2ed4800; (* vmlal.s32 q10, d13, d0 *)
  0xf2e64827; (* vmlal.s32 q10, d6, d23 *)
  0xf2e148a6; (* vmlal.s32 q10, d17, d22 *)
  0xf2eaac04; (* vmull.s32 q13, d10, d4 *)
  0xf2eba803; (* vmlal.s32 q13, d11, d3 *)
  0xf2eda801; (* vmlal.s32 q13, d13, d1 *)
  0xf2e0a880; (* vmlal.s32 q13, d16, d0 *)
  0xf2e1a8a7; (* vmlal.s32 q13, d17, d23 *)
  0xf2e8a826; (* vmlal.s32 q13, d8, d22 *)
  0xf2aa2c05; (* vmull.s32 q1, d10, d5 *)
  0xf2ab2804; (* vmlal.s32 q1, d11, d4 *)
  0xf2a62801; (* vmlal.s32 q1, d6, d1 *)
  0xf2a12880; (* vmlal.s32 q1, d17, d0 *)
  0xf2a82827; (* vmlal.s32 q1, d8, d23 *)
  0xf2eacc06; (* vmull.s32 q14, d10, d6 *)
  0xf2ebc80d; (* vmlal.s32 q14, d11, d13 *)
  0xf2e4c804; (* vmlal.s32 q14, d4, d4 *)
  0xf2e1c881; (* vmlal.s32 q14, d17, d1 *)
  0xf2e2c880; (* vmlal.s32 q14, d18, d0 *)
  0xf2e9c827; (* vmlal.s32 q14, d9, d23 *)
  0xf2ea6c07; (* vmull.s32 q11, d10, d7 *)
  0xf2eb6806; (* vmlal.s32 q11, d11, d6 *)
  0xf2ec6805; (* vmlal.s32 q11, d12, d5 *)
  0xf2e86801; (* vmlal.s32 q11, d8, d1 *)
  0xf2e36880; (* vmlal.s32 q11, d19, d0 *)
  0xf2eaec08; (* vmull.s32 q15, d10, d8 *)
  0xf2ebe821; (* vmlal.s32 q15, d11, d17 *)
  0xf2ece806; (* vmlal.s32 q15, d12, d6 *)
  0xf2ede805; (* vmlal.s32 q15, d13, d5 *)
  0xf2e3e881; (* vmlal.s32 q15, d19, d1 *)
  0xf2eee800; (* vmlal.s32 q15, d14, d0 *)
  0xf2aa4c09; (* vmull.s32 q2, d10, d9 *)
  0xf2ab4808; (* vmlal.s32 q2, d11, d8 *)
  0xf2ac4807; (* vmlal.s32 q2, d12, d7 *)
  0xf2ad4806; (* vmlal.s32 q2, d13, d6 *)
  0xf2ae4801; (* vmlal.s32 q2, d14, d1 *)
  0xf2af0c01; (* vmull.s32 q0, d15, d1 *)
  0xf2aa080e; (* vmlal.s32 q0, d10, d14 *)
  0xf2ab0823; (* vmlal.s32 q0, d11, d19 *)
  0xf2ac0808; (* vmlal.s32 q0, d12, d8 *)
  0xf2ad0821; (* vmlal.s32 q0, d13, d17 *)
  0xf2a60806; (* vmlal.s32 q0, d6, d6 *)
  0xe28d2c02; (* add r2, sp, #512 *)
  0xf4622a2f; (* vld1.8 {d18, d19}, [r2:128] *)
  0xf2a06c87; (* vmull.s32 q3, d16, d7 *)
  0xf2aa680f; (* vmlal.s32 q3, d10, d15 *)
  0xf2ab680e; (* vmlal.s32 q3, d11, d14 *)
  0xf2ac6809; (* vmlal.s32 q3, d12, d9 *)
  0xf2ad6808; (* vmlal.s32 q3, d13, d8 *)
  0xe28d2e21; (* add r2, sp, #528 *)
  0xf4228a2f; (* vld1.8 {d8, d9}, [r2:128] *)
  0xf238a8e2; (* vadd.i64 q5, q12, q9 *)
  0xf23ec8e2; (* vadd.i64 q6, q15, q9 *)
  0xf2a6a0da; (* vshr.s64 q5, q5, #0x1a *)
  0xf2a6c0dc; (* vshr.s64 q6, q6, #0x1a *)
  0xf234e8ca; (* vadd.i64 q7, q10, q5 *)
  0xf29aa5da; (* vshl.i64 q5, q5, #0x1a *)
  0xf27e0848; (* vadd.i64 q8, q7, q4 *)
  0xf234484c; (* vadd.i64 q2, q2, q6 *)
  0xf29ac5dc; (* vshl.i64 q6, q6, #0x1a *)
  0xf2744848; (* vadd.i64 q10, q2, q4 *)
  0xf338a8ca; (* vsub.i64 q5, q12, q5 *)
  0xf2e700f0; (* vshr.s64 q8, q8, #0x19 *)
  0xf33ec8cc; (* vsub.i64 q6, q15, q6 *)
  0xf2e740f4; (* vshr.s64 q10, q10, #0x19 *)
  0xf27a88e0; (* vadd.i64 q12, q13, q8 *)
  0xf2d905f0; (* vshl.i64 q8, q8, #0x19 *)
  0xf278a8e2; (* vadd.i64 q13, q12, q9 *)
  0xf2300864; (* vadd.i64 q0, q0, q10 *)
  0xf33ee860; (* vsub.i64 q7, q7, q8 *)
  0xf2e600fa; (* vshr.s64 q8, q13, #0x1a *)
  0xf2d945f4; (* vshl.i64 q10, q10, #0x19 *)
  0xf270a862; (* vadd.i64 q13, q0, q9 *)
  0xf2322860; (* vadd.i64 q1, q1, q8 *)
  0xf2da05f0; (* vshl.i64 q8, q8, #0x1a *)
  0xf272e848; (* vadd.i64 q15, q1, q4 *)
  0xf3344864; (* vsub.i64 q2, q2, q10 *)
  0xf2e640fa; (* vshr.s64 q10, q13, #0x1a *)
  0xf37808e0; (* vsub.i64 q8, q12, q8 *)
  0xf2e780fe; (* vshr.s64 q12, q15, #0x19 *)
  0xf2366864; (* vadd.i64 q3, q3, q10 *)
  0xf2da45f4; (* vshl.i64 q10, q10, #0x1a *)
  0xf276a848; (* vadd.i64 q13, q3, q4 *)
  0xf27cc8e8; (* vadd.i64 q14, q14, q12 *)
  0xe2832e12; (* add r2, r3, #288 *)
  0xf2d985f8; (* vshl.i64 q12, q12, #0x19 *)
  0xe2834e15; (* add r4, r3, #336 *)
  0xf27ce8e2; (* vadd.i64 q15, q14, q9 *)
  0xe2822008; (* add r2, r2, #8 *)
  0xf3300864; (* vsub.i64 q0, q0, q10 *)
  0xe2844008; (* add r4, r4, #8 *)
  0xf2e740fa; (* vshr.s64 q10, q13, #0x19 *)
  0xf3322868; (* vsub.i64 q1, q1, q12 *)
  0xf2e680fe; (* vshr.s64 q12, q15, #0x1a *)
  0xf274a8e4; (* vadd.i64 q13, q10, q10 *)
  0xf27668e8; (* vadd.i64 q11, q11, q12 *)
  0xf3fa0082; (* vtrn.32 d16, d2 *)
  0xf2da85f8; (* vshl.i64 q12, q12, #0x1a *)
  0xf3fa1083; (* vtrn.32 d17, d3 *)
  0xf23628c8; (* vadd.i64 q1, q11, q4 *)
  0xf23a886a; (* vadd.i64 q4, q5, q13 *)
  0xf442071d; (* vst1.8 {d16}, [r2:64]! *)
  0xf284a5f4; (* vshl.i64 q5, q10, #0x4 *)
  0xf444171d; (* vst1.8 {d17}, [r4:64]! *)
  0xf37c08e8; (* vsub.i64 q8, q14, q12 *)
  0xf2a720d2; (* vshr.s64 q1, q1, #0x19 *)
  0xf238884a; (* vadd.i64 q4, q4, q5 *)
  0xf23ca842; (* vadd.i64 q5, q6, q1 *)
  0xf29925d2; (* vshl.i64 q1, q1, #0x19 *)
  0xf23ac862; (* vadd.i64 q6, q5, q9 *)
  0xf2388864; (* vadd.i64 q4, q4, q10 *)
  0xf2d945f4; (* vshl.i64 q10, q10, #0x19 *)
  0xf2782862; (* vadd.i64 q9, q4, q9 *)
  0xf33628c2; (* vsub.i64 q1, q11, q1 *)
  0xf2a6c0dc; (* vshr.s64 q6, q6, #0x1a *)
  0xf3366864; (* vsub.i64 q3, q3, q10 *)
  0xf3fa0082; (* vtrn.32 d16, d2 *)
  0xf2e620f2; (* vshr.s64 q9, q9, #0x1a *)
  0xf3fa1083; (* vtrn.32 d17, d3 *)
  0xf234284c; (* vadd.i64 q1, q2, q6 *)
  0xf442071f; (* vst1.8 {d16}, [r2:64] *)
  0xf29a45dc; (* vshl.i64 q2, q6, #0x1a *)
  0xf444171f; (* vst1.8 {d17}, [r4:64] *)
  0xf23ec862; (* vadd.i64 q6, q7, q9 *)
  0xf3ba0086; (* vtrn.32 d0, d6 *)
  0xf29ae5f2; (* vshl.i64 q7, q9, #0x1a *)
  0xf3ba1087; (* vtrn.32 d1, d7 *)
  0xf33a4844; (* vsub.i64 q2, q5, q2 *)
  0xe2822010; (* add r2, r2, #16 *)
  0xf338684e; (* vsub.i64 q3, q4, q7 *)
  0xf402071f; (* vst1.8 {d0}, [r2:64] *)
  0xe2844010; (* add r4, r4, #16 *)
  0xf404171f; (* vst1.8 {d1}, [r4:64] *)
  0xf3ba4082; (* vtrn.32 d4, d2 *)
  0xf3ba5083; (* vtrn.32 d5, d3 *)
  0xe2422008; (* sub r2, r2, #8 *)
  0xe2444008; (* sub r4, r4, #8 *)
  0xf3ba608c; (* vtrn.32 d6, d12 *)
  0xf3ba708d; (* vtrn.32 d7, d13 *)
  0xf402471f; (* vst1.8 {d4}, [r2:64] *)
  0xf404571f; (* vst1.8 {d5}, [r4:64] *)
  0xe2422018; (* sub r2, r2, #24 *)
  0xe2444018; (* sub r4, r4, #24 *)
  0xf402671f; (* vst1.8 {d6}, [r2:64] *)
  0xf404771f; (* vst1.8 {d7}, [r4:64] *)
  0xe28320f0; (* add r2, r3, #240 *)
  0xe2834060; (* add r4, r3, #96 *)
  0xf4240a2d; (* vld1.8 {d0, d1}, [r4:128]! *)
  0xf4242a2d; (* vld1.8 {d2, d3}, [r4:128]! *)
  0xf424471f; (* vld1.8 {d4}, [r4:64] *)
  0xe2834090; (* add r4, r3, #144 *)
  0xf4246a2d; (* vld1.8 {d6, d7}, [r4:128]! *)
  0xf3ba00c6; (* vtrn.32 q0, q3 *)
  0xf4248a2d; (* vld1.8 {d8, d9}, [r4:128]! *)
  0xf2a4a550; (* vshl.i32 q5, q0, #0x4 *)
  0xf3ba20c8; (* vtrn.32 q1, q4 *)
  0xf2a4c556; (* vshl.i32 q6, q3, #0x4 *)
  0xf22aa840; (* vadd.i32 q5, q5, q0 *)
  0xf22cc846; (* vadd.i32 q6, q6, q3 *)
  0xf2a4e552; (* vshl.i32 q7, q1, #0x4 *)
  0xf424571f; (* vld1.8 {d5}, [r4:64] *)
  0xf2e40558; (* vshl.i32 q8, q4, #0x4 *)
  0xf3ba4085; (* vtrn.32 d4, d5 *)
  0xf22ee842; (* vadd.i32 q7, q7, q1 *)
  0xf26008c8; (* vadd.i32 q8, q8, q4 *)
  0xf4622a2d; (* vld1.8 {d18, d19}, [r2:128]! *)
  0xf2e44554; (* vshl.i32 q10, q2, #0x4 *)
  0xf4626a2d; (* vld1.8 {d22, d23}, [r2:128]! *)
  0xf26448c4; (* vadd.i32 q10, q10, q2 *)
  0xf462871f; (* vld1.8 {d24}, [r2:64] *)
  0xf22aa840; (* vadd.i32 q5, q5, q0 *)
  0xe28320c0; (* add r2, r3, #192 *)
  0xf462aa2d; (* vld1.8 {d26, d27}, [r2:128]! *)
  0xf22cc846; (* vadd.i32 q6, q6, q3 *)
  0xf462ca2d; (* vld1.8 {d28, d29}, [r2:128]! *)
  0xf26008c8; (* vadd.i32 q8, q8, q4 *)
  0xf462971f; (* vld1.8 {d25}, [r2:64] *)
  0xf26448c4; (* vadd.i32 q10, q10, q2 *)
  0xf3fa20ea; (* vtrn.32 q9, q13 *)
  0xf22ee842; (* vadd.i32 q7, q7, q1 *)
  0xf22aa840; (* vadd.i32 q5, q5, q0 *)
  0xf3fa60ec; (* vtrn.32 q11, q14 *)
  0xf22cc846; (* vadd.i32 q6, q6, q3 *)
  0xe28d2e23; (* add r2, sp, #560 *)
  0xf26448c4; (* vadd.i32 q10, q10, q2 *)
  0xf3fa80a9; (* vtrn.32 d24, d25 *)
  0xf402ca2f; (* vst1.8 {d12, d13}, [r2:128] *)
  0xf2a1c57a; (* vshl.i32 q6, q13, #0x1 *)
  0xe28d2d09; (* add r2, sp, #576 *)
  0xf4424a2f; (* vst1.8 {d20, d21}, [r2:128] *)
  0xf2e1457c; (* vshl.i32 q10, q14, #0x1 *)
  0xe28d2e25; (* add r2, sp, #592 *)
  0xf402ca2f; (* vst1.8 {d12, d13}, [r2:128] *)
  0xf2e1e578; (* vshl.i32 q15, q12, #0x1 *)
  0xf26008c8; (* vadd.i32 q8, q8, q4 *)
  0xf2bfa0ae; (* vext.32 d10, d31, d30, #0x0 *)
  0xf22ee842; (* vadd.i32 q7, q7, q1 *)
  0xe28d2e26; (* add r2, sp, #608 *)
  0xf4420a2f; (* vst1.8 {d16, d17}, [r2:128] *)
  0xf2e20c85; (* vmull.s32 q8, d18, d5 *)
  0xf2ea0884; (* vmlal.s32 q8, d26, d4 *)
  0xf2e30889; (* vmlal.s32 q8, d19, d9 *)
  0xf2eb0883; (* vmlal.s32 q8, d27, d3 *)
  0xf2e60888; (* vmlal.s32 q8, d22, d8 *)
  0xf2ec0882; (* vmlal.s32 q8, d28, d2 *)
  0xf2e70887; (* vmlal.s32 q8, d23, d7 *)
  0xf2ed0881; (* vmlal.s32 q8, d29, d1 *)
  0xf2e80886; (* vmlal.s32 q8, d24, d6 *)
  0xf2e90880; (* vmlal.s32 q8, d25, d0 *)
  0xe28d2e27; (* add r2, sp, #624 *)
  0xf402ea2f; (* vst1.8 {d14, d15}, [r2:128] *)
  0xf2a24c84; (* vmull.s32 q2, d18, d4 *)
  0xf2ac4809; (* vmlal.s32 q2, d12, d9 *)
  0xf2ad4808; (* vmlal.s32 q2, d13, d8 *)
  0xf2a34883; (* vmlal.s32 q2, d19, d3 *)
  0xf2a64882; (* vmlal.s32 q2, d22, d2 *)
  0xf2a74881; (* vmlal.s32 q2, d23, d1 *)
  0xf2a84880; (* vmlal.s32 q2, d24, d0 *)
  0xe28d2d0a; (* add r2, sp, #640 *)
  0xf4424a2f; (* vst1.8 {d20, d21}, [r2:128] *)
  0xf2a2ec89; (* vmull.s32 q7, d18, d9 *)
  0xf2aae883; (* vmlal.s32 q7, d26, d3 *)
  0xf2a3e888; (* vmlal.s32 q7, d19, d8 *)
  0xf2abe882; (* vmlal.s32 q7, d27, d2 *)
  0xf2a6e887; (* vmlal.s32 q7, d22, d7 *)
  0xf2ace881; (* vmlal.s32 q7, d28, d1 *)
  0xf2a7e886; (* vmlal.s32 q7, d23, d6 *)
  0xf2ade880; (* vmlal.s32 q7, d29, d0 *)
  0xe28d2e29; (* add r2, sp, #656 *)
  0xf402aa2f; (* vst1.8 {d10, d11}, [r2:128] *)
  0xf2a2ac83; (* vmull.s32 q5, d18, d3 *)
  0xf2a3a882; (* vmlal.s32 q5, d19, d2 *)
  0xf2a6a881; (* vmlal.s32 q5, d22, d1 *)
  0xf2a7a880; (* vmlal.s32 q5, d23, d0 *)
  0xf2aca808; (* vmlal.s32 q5, d12, d8 *)
  0xe28d2e2a; (* add r2, sp, #672 *)
  0xf4420a2f; (* vst1.8 {d16, d17}, [r2:128] *)
  0xf2a28c88; (* vmull.s32 q4, d18, d8 *)
  0xf2aa8882; (* vmlal.s32 q4, d26, d2 *)
  0xf2a38887; (* vmlal.s32 q4, d19, d7 *)
  0xf2ab8881; (* vmlal.s32 q4, d27, d1 *)
  0xf2a68886; (* vmlal.s32 q4, d22, d6 *)
  0xf2ac8880; (* vmlal.s32 q4, d28, d0 *)
  0xf2e20c87; (* vmull.s32 q8, d18, d7 *)
  0xf2ea0881; (* vmlal.s32 q8, d26, d1 *)
  0xf2e30886; (* vmlal.s32 q8, d19, d6 *)
  0xf2eb0880; (* vmlal.s32 q8, d27, d0 *)
  0xe28d2d09; (* add r2, sp, #576 *)
  0xf4624a2f; (* vld1.8 {d20, d21}, [r2:128] *)
  0xf2a8e8a5; (* vmlal.s32 q7, d24, d21 *)
  0xf2a9e8a4; (* vmlal.s32 q7, d25, d20 *)
  0xf2a788a5; (* vmlal.s32 q4, d23, d21 *)
  0xf2ad88a4; (* vmlal.s32 q4, d29, d20 *)
  0xf2e608a5; (* vmlal.s32 q8, d22, d21 *)
  0xf2ec08a4; (* vmlal.s32 q8, d28, d20 *)
  0xf2a8a8a4; (* vmlal.s32 q5, d24, d20 *)
  0xe28d2d09; (* add r2, sp, #576 *)
  0xf402ea2f; (* vst1.8 {d14, d15}, [r2:128] *)
  0xf2a2ec86; (* vmull.s32 q7, d18, d6 *)
  0xf2aae880; (* vmlal.s32 q7, d26, d0 *)
  0xe28d2e29; (* add r2, sp, #656 *)
  0xf462ea2f; (* vld1.8 {d30, d31}, [r2:128] *)
  0xf2ae48a5; (* vmlal.s32 q2, d30, d21 *)
  0xf2a3e8a5; (* vmlal.s32 q7, d19, d21 *)
  0xf2abe8a4; (* vmlal.s32 q7, d27, d20 *)
  0xe28d2e27; (* add r2, sp, #624 *)
  0xf462aa2f; (* vld1.8 {d26, d27}, [r2:128] *)
  0xf2a988ab; (* vmlal.s32 q4, d25, d27 *)
  0xf2ed08ab; (* vmlal.s32 q8, d29, d27 *)
  0xf2e908aa; (* vmlal.s32 q8, d25, d26 *)
  0xf2ace8ab; (* vmlal.s32 q7, d28, d27 *)
  0xf2ade8aa; (* vmlal.s32 q7, d29, d26 *)
  0xe28d2e26; (* add r2, sp, #608 *)
  0xf462ca2f; (* vld1.8 {d28, d29}, [r2:128] *)
  0xf2a888ad; (* vmlal.s32 q4, d24, d29 *)
  0xf2e708ad; (* vmlal.s32 q8, d23, d29 *)
  0xf2e808ac; (* vmlal.s32 q8, d24, d28 *)
  0xf2a6e8ad; (* vmlal.s32 q7, d22, d29 *)
  0xf2a7e8ac; (* vmlal.s32 q7, d23, d28 *)
  0xe28d2e26; (* add r2, sp, #608 *)
  0xf4028a2f; (* vst1.8 {d8, d9}, [r2:128] *)
  0xe28d2e23; (* add r2, sp, #560 *)
  0xf4228a2f; (* vld1.8 {d8, d9}, [r2:128] *)
  0xf2a8e889; (* vmlal.s32 q7, d24, d9 *)
  0xf2a9e8af; (* vmlal.s32 q7, d25, d31 *)
  0xf2a22c82; (* vmull.s32 q1, d18, d2 *)
  0xf2a32881; (* vmlal.s32 q1, d19, d1 *)
  0xf2a62880; (* vmlal.s32 q1, d22, d0 *)
  0xf2a828ab; (* vmlal.s32 q1, d24, d27 *)
  0xf2a728a4; (* vmlal.s32 q1, d23, d20 *)
  0xf2ac2807; (* vmlal.s32 q1, d12, d7 *)
  0xf2ad2806; (* vmlal.s32 q1, d13, d6 *)
  0xf2a2cc81; (* vmull.s32 q6, d18, d1 *)
  0xf2a3c880; (* vmlal.s32 q6, d19, d0 *)
  0xf2a7c8ab; (* vmlal.s32 q6, d23, d27 *)
  0xf2a6c8a4; (* vmlal.s32 q6, d22, d20 *)
  0xf2a8c8aa; (* vmlal.s32 q6, d24, d26 *)
  0xf2a20c80; (* vmull.s32 q0, d18, d0 *)
  0xf2a608ab; (* vmlal.s32 q0, d22, d27 *)
  0xf2a708aa; (* vmlal.s32 q0, d23, d26 *)
  0xf2a808af; (* vmlal.s32 q0, d24, d31 *)
  0xf2a308a4; (* vmlal.s32 q0, d19, d20 *)
  0xe28d2d0a; (* add r2, sp, #640 *)
  0xf4622a2f; (* vld1.8 {d18, d19}, [r2:128] *)
  0xf2a24887; (* vmlal.s32 q2, d18, d7 *)
  0xf2a34886; (* vmlal.s32 q2, d19, d6 *)
  0xf2a2a886; (* vmlal.s32 q5, d18, d6 *)
  0xf2a3a8a5; (* vmlal.s32 q5, d19, d21 *)
  0xf2a228a5; (* vmlal.s32 q1, d18, d21 *)
  0xf2a328ad; (* vmlal.s32 q1, d19, d29 *)
  0xf2a208ac; (* vmlal.s32 q0, d18, d28 *)
  0xf2a30889; (* vmlal.s32 q0, d19, d9 *)
  0xf2a2c8ad; (* vmlal.s32 q6, d18, d29 *)
  0xf2a3c8ac; (* vmlal.s32 q6, d19, d28 *)
  0xe28d2e25; (* add r2, sp, #592 *)
  0xf4622a2f; (* vld1.8 {d18, d19}, [r2:128] *)
  0xe28d2c02; (* add r2, sp, #512 *)
  0xf4626a2f; (* vld1.8 {d22, d23}, [r2:128] *)
  0xf2a3a887; (* vmlal.s32 q5, d19, d7 *)
  0xf2a208a5; (* vmlal.s32 q0, d18, d21 *)
  0xf2a308ad; (* vmlal.s32 q0, d19, d29 *)
  0xf2a2c886; (* vmlal.s32 q6, d18, d6 *)
  0xe28d2e21; (* add r2, sp, #528 *)
  0xf4226a2f; (* vld1.8 {d6, d7}, [r2:128] *)
  0xf2a3c8a5; (* vmlal.s32 q6, d19, d21 *)
  0xe28d2d09; (* add r2, sp, #576 *)
  0xf4622a2f; (* vld1.8 {d18, d19}, [r2:128] *)
  0xf2ae0888; (* vmlal.s32 q0, d30, d8 *)
  0xe28d2e2a; (* add r2, sp, #672 *)
  0xf4624a2f; (* vld1.8 {d20, d21}, [r2:128] *)
  0xf2aea8ad; (* vmlal.s32 q5, d30, d29 *)
  0xe28d2e26; (* add r2, sp, #608 *)
  0xf4628a2f; (* vld1.8 {d24, d25}, [r2:128] *)
  0xf2ae28ac; (* vmlal.s32 q1, d30, d28 *)
  0xf270a866; (* vadd.i64 q13, q0, q11 *)
  0xf27ac866; (* vadd.i64 q14, q5, q11 *)
  0xf2aec889; (* vmlal.s32 q6, d30, d9 *)
  0xf2a680fa; (* vshr.s64 q4, q13, #0x1a *)
  0xf2e6a0fc; (* vshr.s64 q13, q14, #0x1a *)
  0xf23ee848; (* vadd.i64 q7, q7, q4 *)
  0xf29a85d8; (* vshl.i64 q4, q4, #0x1a *)
  0xf27ec846; (* vadd.i64 q14, q7, q3 *)
  0xf27228ea; (* vadd.i64 q9, q9, q13 *)
  0xf2daa5fa; (* vshl.i64 q13, q13, #0x1a *)
  0xf272e8c6; (* vadd.i64 q15, q9, q3 *)
  0xf3300848; (* vsub.i64 q0, q0, q4 *)
  0xf2a780fc; (* vshr.s64 q4, q14, #0x19 *)
  0xf33aa86a; (* vsub.i64 q5, q5, q13 *)
  0xf2e7a0fe; (* vshr.s64 q13, q15, #0x19 *)
  0xf23cc848; (* vadd.i64 q6, q6, q4 *)
  0xf29985d8; (* vshl.i64 q4, q4, #0x19 *)
  0xf27cc866; (* vadd.i64 q14, q6, q11 *)
  0xf234486a; (* vadd.i64 q2, q2, q13 *)
  0xf33e8848; (* vsub.i64 q4, q7, q4 *)
  0xf2a6e0fc; (* vshr.s64 q7, q14, #0x1a *)
  0xf2d9a5fa; (* vshl.i64 q13, q13, #0x19 *)
  0xf274c866; (* vadd.i64 q14, q2, q11 *)
  0xf27008ce; (* vadd.i64 q8, q8, q7 *)
  0xf29ae5de; (* vshl.i64 q7, q7, #0x1a *)
  0xf270e8c6; (* vadd.i64 q15, q8, q3 *)
  0xf37228ea; (* vsub.i64 q9, q9, q13 *)
  0xf2e6a0fc; (* vshr.s64 q13, q14, #0x1a *)
  0xf33cc84e; (* vsub.i64 q6, q6, q7 *)
  0xf2a7e0fe; (* vshr.s64 q7, q15, #0x19 *)
  0xf27448ea; (* vadd.i64 q10, q10, q13 *)
  0xf2daa5fa; (* vshl.i64 q13, q13, #0x1a *)
  0xf274c8c6; (* vadd.i64 q14, q10, q3 *)
  0xf232284e; (* vadd.i64 q1, q1, q7 *)
  0xe2832090; (* add r2, r3, #144 *)
  0xf299e5de; (* vshl.i64 q7, q7, #0x19 *)
  0xe2834060; (* add r4, r3, #96 *)
  0xf272e866; (* vadd.i64 q15, q1, q11 *)
  0xe2822008; (* add r2, r2, #8 *)
  0xf334486a; (* vsub.i64 q2, q2, q13 *)
  0xe2844008; (* add r4, r4, #8 *)
  0xf2e7a0fc; (* vshr.s64 q13, q14, #0x19 *)
  0xf330e8ce; (* vsub.i64 q7, q8, q7 *)
  0xf2e600fe; (* vshr.s64 q8, q15, #0x1a *)
  0xf27ac8ea; (* vadd.i64 q14, q13, q13 *)
  0xf27888e0; (* vadd.i64 q12, q12, q8 *)
  0xf3bac08e; (* vtrn.32 d12, d14 *)
  0xf2da05f0; (* vshl.i64 q8, q8, #0x1a *)
  0xf3bad08f; (* vtrn.32 d13, d15 *)
  0xf23868c6; (* vadd.i64 q3, q12, q3 *)
  0xf230086c; (* vadd.i64 q0, q0, q14 *)
  0xf402c71d; (* vst1.8 {d12}, [r2:64]! *)
  0xf284e5fa; (* vshl.i64 q7, q13, #0x4 *)
  0xf404d71d; (* vst1.8 {d13}, [r4:64]! *)
  0xf3322860; (* vsub.i64 q1, q1, q8 *)
  0xf2a760d6; (* vshr.s64 q3, q3, #0x19 *)
  0xf230084e; (* vadd.i64 q0, q0, q7 *)
  0xf23aa846; (* vadd.i64 q5, q5, q3 *)
  0xf29965d6; (* vshl.i64 q3, q3, #0x19 *)
  0xf23ac866; (* vadd.i64 q6, q5, q11 *)
  0xf230086a; (* vadd.i64 q0, q0, q13 *)
  0xf299e5fa; (* vshl.i64 q7, q13, #0x19 *)
  0xf2700866; (* vadd.i64 q8, q0, q11 *)
  0xf33868c6; (* vsub.i64 q3, q12, q3 *)
  0xf2a6c0dc; (* vshr.s64 q6, q6, #0x1a *)
  0xf334e8ce; (* vsub.i64 q7, q10, q7 *)
  0xf3ba2086; (* vtrn.32 d2, d6 *)
  0xf2e600f0; (* vshr.s64 q8, q8, #0x1a *)
  0xf3ba3087; (* vtrn.32 d3, d7 *)
  0xf23268cc; (* vadd.i64 q3, q9, q6 *)
  0xf402271f; (* vst1.8 {d2}, [r2:64] *)
  0xf29ac5dc; (* vshl.i64 q6, q6, #0x1a *)
  0xf404371f; (* vst1.8 {d3}, [r4:64] *)
  0xf2382860; (* vadd.i64 q1, q4, q8 *)
  0xf3ba408e; (* vtrn.32 d4, d14 *)
  0xf29a85f0; (* vshl.i64 q4, q8, #0x1a *)
  0xf3ba508f; (* vtrn.32 d5, d15 *)
  0xf33aa84c; (* vsub.i64 q5, q5, q6 *)
  0xe2822010; (* add r2, r2, #16 *)
  0xf3300848; (* vsub.i64 q0, q0, q4 *)
  0xf402471f; (* vst1.8 {d4}, [r2:64] *)
  0xe2844010; (* add r4, r4, #16 *)
  0xf404571f; (* vst1.8 {d5}, [r4:64] *)
  0xf3baa086; (* vtrn.32 d10, d6 *)
  0xf3bab087; (* vtrn.32 d11, d7 *)
  0xe2422008; (* sub r2, r2, #8 *)
  0xe2444008; (* sub r4, r4, #8 *)
  0xf3ba0082; (* vtrn.32 d0, d2 *)
  0xf3ba1083; (* vtrn.32 d1, d3 *)
  0xf402a71f; (* vst1.8 {d10}, [r2:64] *)
  0xf404b71f; (* vst1.8 {d11}, [r4:64] *)
  0xe2422018; (* sub r2, r2, #24 *)
  0xe2444018; (* sub r4, r4, #24 *)
  0xf402071f; (* vst1.8 {d0}, [r2:64] *)
  0xf404171f; (* vst1.8 {d1}, [r4:64] *)
  0xe2832e12; (* add r2, r3, #288 *)
  0xe2834e15; (* add r4, r3, #336 *)
  0xf4220a2d; (* vld1.8 {d0, d1}, [r2:128]! *)
  0xf4242a2d; (* vld1.8 {d2, d3}, [r4:128]! *)
  0xf3200842; (* vsub.i32 q0, q0, q1 *)
  0xf4222a2d; (* vld1.8 {d2, d3}, [r2:128]! *)
  0xf4244a2d; (* vld1.8 {d4, d5}, [r4:128]! *)
  0xf3222844; (* vsub.i32 q1, q1, q2 *)
  0xe28350f0; (* add r5, r3, #240 *)
  0xf422471f; (* vld1.8 {d4}, [r2:64] *)
  0xf424671f; (* vld1.8 {d6}, [r4:64] *)
  0xf3244846; (* vsub.i32 q2, q2, q3 *)
  0xf4050a2d; (* vst1.8 {d0, d1}, [r5:128]! *)
  0xf4052a2d; (* vst1.8 {d2, d3}, [r5:128]! *)
  0xf405471f; (* vst1.8 {d4}, [r5:64] *)
  0xe2832090; (* add r2, r3, #144 *)
  0xe2834060; (* add r4, r3, #96 *)
  0xe2835090; (* add r5, r3, #144 *)
  0xe28360c0; (* add r6, r3, #192 *)
  0xf4220a2d; (* vld1.8 {d0, d1}, [r2:128]! *)
  0xf4242a2d; (* vld1.8 {d2, d3}, [r4:128]! *)
  0xf3204842; (* vsub.i32 q2, q0, q1 *)
  0xf2200842; (* vadd.i32 q0, q0, q1 *)
  0xf4222a2d; (* vld1.8 {d2, d3}, [r2:128]! *)
  0xf4246a2d; (* vld1.8 {d6, d7}, [r4:128]! *)
  0xf3228846; (* vsub.i32 q4, q1, q3 *)
  0xf2222846; (* vadd.i32 q1, q1, q3 *)
  0xf422671f; (* vld1.8 {d6}, [r2:64] *)
  0xf424a71f; (* vld1.8 {d10}, [r4:64] *)
  0xf326c84a; (* vsub.i32 q6, q3, q5 *)
  0xf226684a; (* vadd.i32 q3, q3, q5 *)
  0xf4054a2d; (* vst1.8 {d4, d5}, [r5:128]! *)
  0xf4060a2d; (* vst1.8 {d0, d1}, [r6:128]! *)
  0xf4058a2d; (* vst1.8 {d8, d9}, [r5:128]! *)
  0xf4062a2d; (* vst1.8 {d2, d3}, [r6:128]! *)
  0xf405c71f; (* vst1.8 {d12}, [r5:64] *)
  0xf406671f; (* vst1.8 {d6}, [r6:64] *)
  0xe2832000; (* add r2, r3, #0 *)
  0xe28340f0; (* add r4, r3, #240 *)
  0xf4240a2d; (* vld1.8 {d0, d1}, [r4:128]! *)
  0xf4242a2d; (* vld1.8 {d2, d3}, [r4:128]! *)
  0xf424471f; (* vld1.8 {d4}, [r4:64] *)
  0xe2834e15; (* add r4, r3, #336 *)
  0xf4246a2d; (* vld1.8 {d6, d7}, [r4:128]! *)
  0xf3ba00c6; (* vtrn.32 q0, q3 *)
  0xf4248a2d; (* vld1.8 {d8, d9}, [r4:128]! *)
  0xf2a4a550; (* vshl.i32 q5, q0, #0x4 *)
  0xf3ba20c8; (* vtrn.32 q1, q4 *)
  0xf2a4c556; (* vshl.i32 q6, q3, #0x4 *)
  0xf22aa840; (* vadd.i32 q5, q5, q0 *)
  0xf22cc846; (* vadd.i32 q6, q6, q3 *)
  0xf2a4e552; (* vshl.i32 q7, q1, #0x4 *)
  0xf424571f; (* vld1.8 {d5}, [r4:64] *)
  0xf2e40558; (* vshl.i32 q8, q4, #0x4 *)
  0xf3ba4085; (* vtrn.32 d4, d5 *)
  0xf22ee842; (* vadd.i32 q7, q7, q1 *)
  0xf26008c8; (* vadd.i32 q8, q8, q4 *)
  0xf4622a2d; (* vld1.8 {d18, d19}, [r2:128]! *)
  0xf2e44554; (* vshl.i32 q10, q2, #0x4 *)
  0xf4626a2d; (* vld1.8 {d22, d23}, [r2:128]! *)
  0xf26448c4; (* vadd.i32 q10, q10, q2 *)
  0xf462871f; (* vld1.8 {d24}, [r2:64] *)
  0xf22aa840; (* vadd.i32 q5, q5, q0 *)
  0xe2832e12; (* add r2, r3, #288 *)
  0xf462aa2d; (* vld1.8 {d26, d27}, [r2:128]! *)
  0xf22cc846; (* vadd.i32 q6, q6, q3 *)
  0xf462ca2d; (* vld1.8 {d28, d29}, [r2:128]! *)
  0xf26008c8; (* vadd.i32 q8, q8, q4 *)
  0xf462971f; (* vld1.8 {d25}, [r2:64] *)
  0xf26448c4; (* vadd.i32 q10, q10, q2 *)
  0xf3fa20ea; (* vtrn.32 q9, q13 *)
  0xf22ee842; (* vadd.i32 q7, q7, q1 *)
  0xf22aa840; (* vadd.i32 q5, q5, q0 *)
  0xf3fa60ec; (* vtrn.32 q11, q14 *)
  0xf22cc846; (* vadd.i32 q6, q6, q3 *)
  0xe28d2e23; (* add r2, sp, #560 *)
  0xf26448c4; (* vadd.i32 q10, q10, q2 *)
  0xf3fa80a9; (* vtrn.32 d24, d25 *)
  0xf402ca2f; (* vst1.8 {d12, d13}, [r2:128] *)
  0xf2a1c57a; (* vshl.i32 q6, q13, #0x1 *)
  0xe28d2d09; (* add r2, sp, #576 *)
  0xf4424a2f; (* vst1.8 {d20, d21}, [r2:128] *)
  0xf2e1457c; (* vshl.i32 q10, q14, #0x1 *)
  0xe28d2e25; (* add r2, sp, #592 *)
  0xf402ca2f; (* vst1.8 {d12, d13}, [r2:128] *)
  0xf2e1e578; (* vshl.i32 q15, q12, #0x1 *)
  0xf26008c8; (* vadd.i32 q8, q8, q4 *)
  0xf2bfa0ae; (* vext.32 d10, d31, d30, #0x0 *)
  0xf22ee842; (* vadd.i32 q7, q7, q1 *)
  0xe28d2e26; (* add r2, sp, #608 *)
  0xf4420a2f; (* vst1.8 {d16, d17}, [r2:128] *)
  0xf2e20c85; (* vmull.s32 q8, d18, d5 *)
  0xf2ea0884; (* vmlal.s32 q8, d26, d4 *)
  0xf2e30889; (* vmlal.s32 q8, d19, d9 *)
  0xf2eb0883; (* vmlal.s32 q8, d27, d3 *)
  0xf2e60888; (* vmlal.s32 q8, d22, d8 *)
  0xf2ec0882; (* vmlal.s32 q8, d28, d2 *)
  0xf2e70887; (* vmlal.s32 q8, d23, d7 *)
  0xf2ed0881; (* vmlal.s32 q8, d29, d1 *)
  0xf2e80886; (* vmlal.s32 q8, d24, d6 *)
  0xf2e90880; (* vmlal.s32 q8, d25, d0 *)
  0xe28d2e27; (* add r2, sp, #624 *)
  0xf402ea2f; (* vst1.8 {d14, d15}, [r2:128] *)
  0xf2a24c84; (* vmull.s32 q2, d18, d4 *)
  0xf2ac4809; (* vmlal.s32 q2, d12, d9 *)
  0xf2ad4808; (* vmlal.s32 q2, d13, d8 *)
  0xf2a34883; (* vmlal.s32 q2, d19, d3 *)
  0xf2a64882; (* vmlal.s32 q2, d22, d2 *)
  0xf2a74881; (* vmlal.s32 q2, d23, d1 *)
  0xf2a84880; (* vmlal.s32 q2, d24, d0 *)
  0xe28d2d0a; (* add r2, sp, #640 *)
  0xf4424a2f; (* vst1.8 {d20, d21}, [r2:128] *)
  0xf2a2ec89; (* vmull.s32 q7, d18, d9 *)
  0xf2aae883; (* vmlal.s32 q7, d26, d3 *)
  0xf2a3e888; (* vmlal.s32 q7, d19, d8 *)
  0xf2abe882; (* vmlal.s32 q7, d27, d2 *)
  0xf2a6e887; (* vmlal.s32 q7, d22, d7 *)
  0xf2ace881; (* vmlal.s32 q7, d28, d1 *)
  0xf2a7e886; (* vmlal.s32 q7, d23, d6 *)
  0xf2ade880; (* vmlal.s32 q7, d29, d0 *)
  0xe28d2e29; (* add r2, sp, #656 *)
  0xf402aa2f; (* vst1.8 {d10, d11}, [r2:128] *)
  0xf2a2ac83; (* vmull.s32 q5, d18, d3 *)
  0xf2a3a882; (* vmlal.s32 q5, d19, d2 *)
  0xf2a6a881; (* vmlal.s32 q5, d22, d1 *)
  0xf2a7a880; (* vmlal.s32 q5, d23, d0 *)
  0xf2aca808; (* vmlal.s32 q5, d12, d8 *)
  0xe28d2e2a; (* add r2, sp, #672 *)
  0xf4420a2f; (* vst1.8 {d16, d17}, [r2:128] *)
  0xf2a28c88; (* vmull.s32 q4, d18, d8 *)
  0xf2aa8882; (* vmlal.s32 q4, d26, d2 *)
  0xf2a38887; (* vmlal.s32 q4, d19, d7 *)
  0xf2ab8881; (* vmlal.s32 q4, d27, d1 *)
  0xf2a68886; (* vmlal.s32 q4, d22, d6 *)
  0xf2ac8880; (* vmlal.s32 q4, d28, d0 *)
  0xf2e20c87; (* vmull.s32 q8, d18, d7 *)
  0xf2ea0881; (* vmlal.s32 q8, d26, d1 *)
  0xf2e30886; (* vmlal.s32 q8, d19, d6 *)
  0xf2eb0880; (* vmlal.s32 q8, d27, d0 *)
  0xe28d2d09; (* add r2, sp, #576 *)
  0xf4624a2f; (* vld1.8 {d20, d21}, [r2:128] *)
  0xf2a8e8a5; (* vmlal.s32 q7, d24, d21 *)
  0xf2a9e8a4; (* vmlal.s32 q7, d25, d20 *)
  0xf2a788a5; (* vmlal.s32 q4, d23, d21 *)
  0xf2ad88a4; (* vmlal.s32 q4, d29, d20 *)
  0xf2e608a5; (* vmlal.s32 q8, d22, d21 *)
  0xf2ec08a4; (* vmlal.s32 q8, d28, d20 *)
  0xf2a8a8a4; (* vmlal.s32 q5, d24, d20 *)
  0xe28d2d09; (* add r2, sp, #576 *)
  0xf402ea2f; (* vst1.8 {d14, d15}, [r2:128] *)
  0xf2a2ec86; (* vmull.s32 q7, d18, d6 *)
  0xf2aae880; (* vmlal.s32 q7, d26, d0 *)
  0xe28d2e29; (* add r2, sp, #656 *)
  0xf462ea2f; (* vld1.8 {d30, d31}, [r2:128] *)
  0xf2ae48a5; (* vmlal.s32 q2, d30, d21 *)
  0xf2a3e8a5; (* vmlal.s32 q7, d19, d21 *)
  0xf2abe8a4; (* vmlal.s32 q7, d27, d20 *)
  0xe28d2e27; (* add r2, sp, #624 *)
  0xf462aa2f; (* vld1.8 {d26, d27}, [r2:128] *)
  0xf2a988ab; (* vmlal.s32 q4, d25, d27 *)
  0xf2ed08ab; (* vmlal.s32 q8, d29, d27 *)
  0xf2e908aa; (* vmlal.s32 q8, d25, d26 *)
  0xf2ace8ab; (* vmlal.s32 q7, d28, d27 *)
  0xf2ade8aa; (* vmlal.s32 q7, d29, d26 *)
  0xe28d2e26; (* add r2, sp, #608 *)
  0xf462ca2f; (* vld1.8 {d28, d29}, [r2:128] *)
  0xf2a888ad; (* vmlal.s32 q4, d24, d29 *)
  0xf2e708ad; (* vmlal.s32 q8, d23, d29 *)
  0xf2e808ac; (* vmlal.s32 q8, d24, d28 *)
  0xf2a6e8ad; (* vmlal.s32 q7, d22, d29 *)
  0xf2a7e8ac; (* vmlal.s32 q7, d23, d28 *)
  0xe28d2e26; (* add r2, sp, #608 *)
  0xf4028a2f; (* vst1.8 {d8, d9}, [r2:128] *)
  0xe28d2e23; (* add r2, sp, #560 *)
  0xf4228a2f; (* vld1.8 {d8, d9}, [r2:128] *)
  0xf2a8e889; (* vmlal.s32 q7, d24, d9 *)
  0xf2a9e8af; (* vmlal.s32 q7, d25, d31 *)
  0xf2a22c82; (* vmull.s32 q1, d18, d2 *)
  0xf2a32881; (* vmlal.s32 q1, d19, d1 *)
  0xf2a62880; (* vmlal.s32 q1, d22, d0 *)
  0xf2a828ab; (* vmlal.s32 q1, d24, d27 *)
  0xf2a728a4; (* vmlal.s32 q1, d23, d20 *)
  0xf2ac2807; (* vmlal.s32 q1, d12, d7 *)
  0xf2ad2806; (* vmlal.s32 q1, d13, d6 *)
  0xf2a2cc81; (* vmull.s32 q6, d18, d1 *)
  0xf2a3c880; (* vmlal.s32 q6, d19, d0 *)
  0xf2a7c8ab; (* vmlal.s32 q6, d23, d27 *)
  0xf2a6c8a4; (* vmlal.s32 q6, d22, d20 *)
  0xf2a8c8aa; (* vmlal.s32 q6, d24, d26 *)
  0xf2a20c80; (* vmull.s32 q0, d18, d0 *)
  0xf2a608ab; (* vmlal.s32 q0, d22, d27 *)
  0xf2a708aa; (* vmlal.s32 q0, d23, d26 *)
  0xf2a808af; (* vmlal.s32 q0, d24, d31 *)
  0xf2a308a4; (* vmlal.s32 q0, d19, d20 *)
  0xe28d2d0a; (* add r2, sp, #640 *)
  0xf4622a2f; (* vld1.8 {d18, d19}, [r2:128] *)
  0xf2a24887; (* vmlal.s32 q2, d18, d7 *)
  0xf2a34886; (* vmlal.s32 q2, d19, d6 *)
  0xf2a2a886; (* vmlal.s32 q5, d18, d6 *)
  0xf2a3a8a5; (* vmlal.s32 q5, d19, d21 *)
  0xf2a228a5; (* vmlal.s32 q1, d18, d21 *)
  0xf2a328ad; (* vmlal.s32 q1, d19, d29 *)
  0xf2a208ac; (* vmlal.s32 q0, d18, d28 *)
  0xf2a30889; (* vmlal.s32 q0, d19, d9 *)
  0xf2a2c8ad; (* vmlal.s32 q6, d18, d29 *)
  0xf2a3c8ac; (* vmlal.s32 q6, d19, d28 *)
  0xe28d2e25; (* add r2, sp, #592 *)
  0xf4622a2f; (* vld1.8 {d18, d19}, [r2:128] *)
  0xe28d2c02; (* add r2, sp, #512 *)
  0xf4626a2f; (* vld1.8 {d22, d23}, [r2:128] *)
  0xf2a3a887; (* vmlal.s32 q5, d19, d7 *)
  0xf2a208a5; (* vmlal.s32 q0, d18, d21 *)
  0xf2a308ad; (* vmlal.s32 q0, d19, d29 *)
  0xf2a2c886; (* vmlal.s32 q6, d18, d6 *)
  0xe28d2e21; (* add r2, sp, #528 *)
  0xf4226a2f; (* vld1.8 {d6, d7}, [r2:128] *)
  0xf2a3c8a5; (* vmlal.s32 q6, d19, d21 *)
  0xe28d2d09; (* add r2, sp, #576 *)
  0xf4622a2f; (* vld1.8 {d18, d19}, [r2:128] *)
  0xf2ae0888; (* vmlal.s32 q0, d30, d8 *)
  0xe28d2e2a; (* add r2, sp, #672 *)
  0xf4624a2f; (* vld1.8 {d20, d21}, [r2:128] *)
  0xf2aea8ad; (* vmlal.s32 q5, d30, d29 *)
  0xe28d2e26; (* add r2, sp, #608 *)
  0xf4628a2f; (* vld1.8 {d24, d25}, [r2:128] *)
  0xf2ae28ac; (* vmlal.s32 q1, d30, d28 *)
  0xf270a866; (* vadd.i64 q13, q0, q11 *)
  0xf27ac866; (* vadd.i64 q14, q5, q11 *)
  0xf2aec889; (* vmlal.s32 q6, d30, d9 *)
  0xf2a680fa; (* vshr.s64 q4, q13, #0x1a *)
  0xf2e6a0fc; (* vshr.s64 q13, q14, #0x1a *)
  0xf23ee848; (* vadd.i64 q7, q7, q4 *)
  0xf29a85d8; (* vshl.i64 q4, q4, #0x1a *)
  0xf27ec846; (* vadd.i64 q14, q7, q3 *)
  0xf27228ea; (* vadd.i64 q9, q9, q13 *)
  0xf2daa5fa; (* vshl.i64 q13, q13, #0x1a *)
  0xf272e8c6; (* vadd.i64 q15, q9, q3 *)
  0xf3300848; (* vsub.i64 q0, q0, q4 *)
  0xf2a780fc; (* vshr.s64 q4, q14, #0x19 *)
  0xf33aa86a; (* vsub.i64 q5, q5, q13 *)
  0xf2e7a0fe; (* vshr.s64 q13, q15, #0x19 *)
  0xf23cc848; (* vadd.i64 q6, q6, q4 *)
  0xf29985d8; (* vshl.i64 q4, q4, #0x19 *)
  0xf27cc866; (* vadd.i64 q14, q6, q11 *)
  0xf234486a; (* vadd.i64 q2, q2, q13 *)
  0xf33e8848; (* vsub.i64 q4, q7, q4 *)
  0xf2a6e0fc; (* vshr.s64 q7, q14, #0x1a *)
  0xf2d9a5fa; (* vshl.i64 q13, q13, #0x19 *)
  0xf274c866; (* vadd.i64 q14, q2, q11 *)
  0xf27008ce; (* vadd.i64 q8, q8, q7 *)
  0xf29ae5de; (* vshl.i64 q7, q7, #0x1a *)
  0xf270e8c6; (* vadd.i64 q15, q8, q3 *)
  0xf37228ea; (* vsub.i64 q9, q9, q13 *)
  0xf2e6a0fc; (* vshr.s64 q13, q14, #0x1a *)
  0xf33cc84e; (* vsub.i64 q6, q6, q7 *)
  0xf2a7e0fe; (* vshr.s64 q7, q15, #0x19 *)
  0xf27448ea; (* vadd.i64 q10, q10, q13 *)
  0xf2daa5fa; (* vshl.i64 q13, q13, #0x1a *)
  0xf274c8c6; (* vadd.i64 q14, q10, q3 *)
  0xf232284e; (* vadd.i64 q1, q1, q7 *)
  0xe2832e12; (* add r2, r3, #288 *)
  0xf299e5de; (* vshl.i64 q7, q7, #0x19 *)
  0xe2834060; (* add r4, r3, #96 *)
  0xf272e866; (* vadd.i64 q15, q1, q11 *)
  0xe2822008; (* add r2, r2, #8 *)
  0xf334486a; (* vsub.i64 q2, q2, q13 *)
  0xe2844008; (* add r4, r4, #8 *)
  0xf2e7a0fc; (* vshr.s64 q13, q14, #0x19 *)
  0xf330e8ce; (* vsub.i64 q7, q8, q7 *)
  0xf2e600fe; (* vshr.s64 q8, q15, #0x1a *)
  0xf27ac8ea; (* vadd.i64 q14, q13, q13 *)
  0xf27888e0; (* vadd.i64 q12, q12, q8 *)
  0xf3bac08e; (* vtrn.32 d12, d14 *)
  0xf2da05f0; (* vshl.i64 q8, q8, #0x1a *)
  0xf3bad08f; (* vtrn.32 d13, d15 *)
  0xf23868c6; (* vadd.i64 q3, q12, q3 *)
  0xf230086c; (* vadd.i64 q0, q0, q14 *)
  0xf402c71d; (* vst1.8 {d12}, [r2:64]! *)
  0xf284e5fa; (* vshl.i64 q7, q13, #0x4 *)
  0xf404d71d; (* vst1.8 {d13}, [r4:64]! *)
  0xf3322860; (* vsub.i64 q1, q1, q8 *)
  0xf2a760d6; (* vshr.s64 q3, q3, #0x19 *)
  0xf230084e; (* vadd.i64 q0, q0, q7 *)
  0xf23aa846; (* vadd.i64 q5, q5, q3 *)
  0xf29965d6; (* vshl.i64 q3, q3, #0x19 *)
  0xf23ac866; (* vadd.i64 q6, q5, q11 *)
  0xf230086a; (* vadd.i64 q0, q0, q13 *)
  0xf299e5fa; (* vshl.i64 q7, q13, #0x19 *)
  0xf2700866; (* vadd.i64 q8, q0, q11 *)
  0xf33868c6; (* vsub.i64 q3, q12, q3 *)
  0xf2a6c0dc; (* vshr.s64 q6, q6, #0x1a *)
  0xf334e8ce; (* vsub.i64 q7, q10, q7 *)
  0xf3ba2086; (* vtrn.32 d2, d6 *)
  0xf2e600f0; (* vshr.s64 q8, q8, #0x1a *)
  0xf3ba3087; (* vtrn.32 d3, d7 *)
  0xf23268cc; (* vadd.i64 q3, q9, q6 *)
  0xf402271f; (* vst1.8 {d2}, [r2:64] *)
  0xf29ac5dc; (* vshl.i64 q6, q6, #0x1a *)
  0xf404371f; (* vst1.8 {d3}, [r4:64] *)
  0xf2382860; (* vadd.i64 q1, q4, q8 *)
  0xf3ba408e; (* vtrn.32 d4, d14 *)
  0xf29a85f0; (* vshl.i64 q4, q8, #0x1a *)
  0xf3ba508f; (* vtrn.32 d5, d15 *)
  0xf33aa84c; (* vsub.i64 q5, q5, q6 *)
  0xe2822010; (* add r2, r2, #16 *)
  0xf3300848; (* vsub.i64 q0, q0, q4 *)
  0xf402471f; (* vst1.8 {d4}, [r2:64] *)
  0xe2844010; (* add r4, r4, #16 *)
  0xf404571f; (* vst1.8 {d5}, [r4:64] *)
  0xf3baa086; (* vtrn.32 d10, d6 *)
  0xf3bab087; (* vtrn.32 d11, d7 *)
  0xe2422008; (* sub r2, r2, #8 *)
  0xe2444008; (* sub r4, r4, #8 *)
  0xf3ba0082; (* vtrn.32 d0, d2 *)
  0xf3ba1083; (* vtrn.32 d1, d3 *)
  0xf402a71f; (* vst1.8 {d10}, [r2:64] *)
  0xf404b71f; (* vst1.8 {d11}, [r4:64] *)
  0xe2422018; (* sub r2, r2, #24 *)
  0xe2444018; (* sub r4, r4, #24 *)
  0xf402071f; (* vst1.8 {d0}, [r2:64] *)
  0xf404171f; (* vst1.8 {d1}, [r4:64] *)
  0xe28d2e22; (* add r2, sp, #544 *)
  0xe2834090; (* add r4, r3, #144 *)
  0xe28350c0; (* add r5, r3, #192 *)
  0xf4220a2f; (* vld1.8 {d0, d1}, [r2:128] *)
  0xf4242a2d; (* vld1.8 {d2, d3}, [r4:128]! *)
  0xf4254a2d; (* vld1.8 {d4, d5}, [r5:128]! *)
  0xf3ba21c4; (* vzip.32 q1, q2 *)
  0xf4246a2d; (* vld1.8 {d6, d7}, [r4:128]! *)
  0xf4258a2d; (* vld1.8 {d8, d9}, [r5:128]! *)
  0xf2a1a552; (* vshl.i32 q5, q1, #0x1 *)
  0xf3ba61c8; (* vzip.32 q3, q4 *)
  0xf2a1c554; (* vshl.i32 q6, q2, #0x1 *)
  0xf424e71f; (* vld1.8 {d14}, [r4:64] *)
  0xf2e10556; (* vshl.i32 q8, q3, #0x1 *)
  0xf425f71f; (* vld1.8 {d15}, [r5:64] *)
  0xf2e12558; (* vshl.i32 q9, q4, #0x1 *)
  0xf2675911; (* vmul.i32 d21, d7, d1 *)
  0xf3bae08f; (* vtrn.32 d14, d15 *)
  0xf2686950; (* vmul.i32 q11, q4, q0 *)
  0xf22e0950; (* vmul.i32 q0, q7, q0 *)
  0xf2e28c02; (* vmull.s32 q12, d2, d2 *)
  0xf2eb8801; (* vmlal.s32 q12, d11, d1 *)
  0xf2ec8800; (* vmlal.s32 q12, d12, d0 *)
  0xf2ed8827; (* vmlal.s32 q12, d13, d23 *)
  0xf2e088a6; (* vmlal.s32 q12, d16, d22 *)
  0xf2e78825; (* vmlal.s32 q12, d7, d21 *)
  0xf2e24c0b; (* vmull.s32 q10, d2, d11 *)
  0xf2e44801; (* vmlal.s32 q10, d4, d1 *)
  0xf2ed4800; (* vmlal.s32 q10, d13, d0 *)
  0xf2e64827; (* vmlal.s32 q10, d6, d23 *)
  0xf2e148a6; (* vmlal.s32 q10, d17, d22 *)
  0xf2eaac04; (* vmull.s32 q13, d10, d4 *)
  0xf2eba803; (* vmlal.s32 q13, d11, d3 *)
  0xf2eda801; (* vmlal.s32 q13, d13, d1 *)
  0xf2e0a880; (* vmlal.s32 q13, d16, d0 *)
  0xf2e1a8a7; (* vmlal.s32 q13, d17, d23 *)
  0xf2e8a826; (* vmlal.s32 q13, d8, d22 *)
  0xf2aa2c05; (* vmull.s32 q1, d10, d5 *)
  0xf2ab2804; (* vmlal.s32 q1, d11, d4 *)
  0xf2a62801; (* vmlal.s32 q1, d6, d1 *)
  0xf2a12880; (* vmlal.s32 q1, d17, d0 *)
  0xf2a82827; (* vmlal.s32 q1, d8, d23 *)
  0xf2eacc06; (* vmull.s32 q14, d10, d6 *)
  0xf2ebc80d; (* vmlal.s32 q14, d11, d13 *)
  0xf2e4c804; (* vmlal.s32 q14, d4, d4 *)
  0xf2e1c881; (* vmlal.s32 q14, d17, d1 *)
  0xf2e2c880; (* vmlal.s32 q14, d18, d0 *)
  0xf2e9c827; (* vmlal.s32 q14, d9, d23 *)
  0xf2ea6c07; (* vmull.s32 q11, d10, d7 *)
  0xf2eb6806; (* vmlal.s32 q11, d11, d6 *)
  0xf2ec6805; (* vmlal.s32 q11, d12, d5 *)
  0xf2e86801; (* vmlal.s32 q11, d8, d1 *)
  0xf2e36880; (* vmlal.s32 q11, d19, d0 *)
  0xf2eaec08; (* vmull.s32 q15, d10, d8 *)
  0xf2ebe821; (* vmlal.s32 q15, d11, d17 *)
  0xf2ece806; (* vmlal.s32 q15, d12, d6 *)
  0xf2ede805; (* vmlal.s32 q15, d13, d5 *)
  0xf2e3e881; (* vmlal.s32 q15, d19, d1 *)
  0xf2eee800; (* vmlal.s32 q15, d14, d0 *)
  0xf2aa4c09; (* vmull.s32 q2, d10, d9 *)
  0xf2ab4808; (* vmlal.s32 q2, d11, d8 *)
  0xf2ac4807; (* vmlal.s32 q2, d12, d7 *)
  0xf2ad4806; (* vmlal.s32 q2, d13, d6 *)
  0xf2ae4801; (* vmlal.s32 q2, d14, d1 *)
  0xf2af0c01; (* vmull.s32 q0, d15, d1 *)
  0xf2aa080e; (* vmlal.s32 q0, d10, d14 *)
  0xf2ab0823; (* vmlal.s32 q0, d11, d19 *)
  0xf2ac0808; (* vmlal.s32 q0, d12, d8 *)
  0xf2ad0821; (* vmlal.s32 q0, d13, d17 *)
  0xf2a60806; (* vmlal.s32 q0, d6, d6 *)
  0xe28d2c02; (* add r2, sp, #512 *)
  0xf4622a2f; (* vld1.8 {d18, d19}, [r2:128] *)
  0xf2a06c87; (* vmull.s32 q3, d16, d7 *)
  0xf2aa680f; (* vmlal.s32 q3, d10, d15 *)
  0xf2ab680e; (* vmlal.s32 q3, d11, d14 *)
  0xf2ac6809; (* vmlal.s32 q3, d12, d9 *)
  0xf2ad6808; (* vmlal.s32 q3, d13, d8 *)
  0xe28d2e21; (* add r2, sp, #528 *)
  0xf4228a2f; (* vld1.8 {d8, d9}, [r2:128] *)
  0xf238a8e2; (* vadd.i64 q5, q12, q9 *)
  0xf23ec8e2; (* vadd.i64 q6, q15, q9 *)
  0xf2a6a0da; (* vshr.s64 q5, q5, #0x1a *)
  0xf2a6c0dc; (* vshr.s64 q6, q6, #0x1a *)
  0xf234e8ca; (* vadd.i64 q7, q10, q5 *)
  0xf29aa5da; (* vshl.i64 q5, q5, #0x1a *)
  0xf27e0848; (* vadd.i64 q8, q7, q4 *)
  0xf234484c; (* vadd.i64 q2, q2, q6 *)
  0xf29ac5dc; (* vshl.i64 q6, q6, #0x1a *)
  0xf2744848; (* vadd.i64 q10, q2, q4 *)
  0xf338a8ca; (* vsub.i64 q5, q12, q5 *)
  0xf2e700f0; (* vshr.s64 q8, q8, #0x19 *)
  0xf33ec8cc; (* vsub.i64 q6, q15, q6 *)
  0xf2e740f4; (* vshr.s64 q10, q10, #0x19 *)
  0xf27a88e0; (* vadd.i64 q12, q13, q8 *)
  0xf2d905f0; (* vshl.i64 q8, q8, #0x19 *)
  0xf278a8e2; (* vadd.i64 q13, q12, q9 *)
  0xf2300864; (* vadd.i64 q0, q0, q10 *)
  0xf33ee860; (* vsub.i64 q7, q7, q8 *)
  0xf2e600fa; (* vshr.s64 q8, q13, #0x1a *)
  0xf2d945f4; (* vshl.i64 q10, q10, #0x19 *)
  0xf270a862; (* vadd.i64 q13, q0, q9 *)
  0xf2322860; (* vadd.i64 q1, q1, q8 *)
  0xf2da05f0; (* vshl.i64 q8, q8, #0x1a *)
  0xf272e848; (* vadd.i64 q15, q1, q4 *)
  0xf3344864; (* vsub.i64 q2, q2, q10 *)
  0xf2e640fa; (* vshr.s64 q10, q13, #0x1a *)
  0xf37808e0; (* vsub.i64 q8, q12, q8 *)
  0xf2e780fe; (* vshr.s64 q12, q15, #0x19 *)
  0xf2366864; (* vadd.i64 q3, q3, q10 *)
  0xf2da45f4; (* vshl.i64 q10, q10, #0x1a *)
  0xf276a848; (* vadd.i64 q13, q3, q4 *)
  0xf27cc8e8; (* vadd.i64 q14, q14, q12 *)
  0xe2832090; (* add r2, r3, #144 *)
  0xf2d985f8; (* vshl.i64 q12, q12, #0x19 *)
  0xe28340c0; (* add r4, r3, #192 *)
  0xf27ce8e2; (* vadd.i64 q15, q14, q9 *)
  0xe2822008; (* add r2, r2, #8 *)
  0xf3300864; (* vsub.i64 q0, q0, q10 *)
  0xe2844008; (* add r4, r4, #8 *)
  0xf2e740fa; (* vshr.s64 q10, q13, #0x19 *)
  0xf3322868; (* vsub.i64 q1, q1, q12 *)
  0xf2e680fe; (* vshr.s64 q12, q15, #0x1a *)
  0xf274a8e4; (* vadd.i64 q13, q10, q10 *)
  0xf27668e8; (* vadd.i64 q11, q11, q12 *)
  0xf3fa0082; (* vtrn.32 d16, d2 *)
  0xf2da85f8; (* vshl.i64 q12, q12, #0x1a *)
  0xf3fa1083; (* vtrn.32 d17, d3 *)
  0xf23628c8; (* vadd.i64 q1, q11, q4 *)
  0xf23a886a; (* vadd.i64 q4, q5, q13 *)
  0xf442071d; (* vst1.8 {d16}, [r2:64]! *)
  0xf284a5f4; (* vshl.i64 q5, q10, #0x4 *)
  0xf444171d; (* vst1.8 {d17}, [r4:64]! *)
  0xf37c08e8; (* vsub.i64 q8, q14, q12 *)
  0xf2a720d2; (* vshr.s64 q1, q1, #0x19 *)
  0xf238884a; (* vadd.i64 q4, q4, q5 *)
  0xf23ca842; (* vadd.i64 q5, q6, q1 *)
  0xf29925d2; (* vshl.i64 q1, q1, #0x19 *)
  0xf23ac862; (* vadd.i64 q6, q5, q9 *)
  0xf2388864; (* vadd.i64 q4, q4, q10 *)
  0xf2d945f4; (* vshl.i64 q10, q10, #0x19 *)
  0xf2782862; (* vadd.i64 q9, q4, q9 *)
  0xf33628c2; (* vsub.i64 q1, q11, q1 *)
  0xf2a6c0dc; (* vshr.s64 q6, q6, #0x1a *)
  0xf3366864; (* vsub.i64 q3, q3, q10 *)
  0xf3fa0082; (* vtrn.32 d16, d2 *)
  0xf2e620f2; (* vshr.s64 q9, q9, #0x1a *)
  0xf3fa1083; (* vtrn.32 d17, d3 *)
  0xf234284c; (* vadd.i64 q1, q2, q6 *)
  0xf442071f; (* vst1.8 {d16}, [r2:64] *)
  0xf29a45dc; (* vshl.i64 q2, q6, #0x1a *)
  0xf444171f; (* vst1.8 {d17}, [r4:64] *)
  0xf23ec862; (* vadd.i64 q6, q7, q9 *)
  0xf3ba0086; (* vtrn.32 d0, d6 *)
  0xf29ae5f2; (* vshl.i64 q7, q9, #0x1a *)
  0xf3ba1087; (* vtrn.32 d1, d7 *)
  0xf33a4844; (* vsub.i64 q2, q5, q2 *)
  0xe2822010; (* add r2, r2, #16 *)
  0xf338684e; (* vsub.i64 q3, q4, q7 *)
  0xf402071f; (* vst1.8 {d0}, [r2:64] *)
  0xe2844010; (* add r4, r4, #16 *)
  0xf404171f; (* vst1.8 {d1}, [r4:64] *)
  0xf3ba4082; (* vtrn.32 d4, d2 *)
  0xf3ba5083; (* vtrn.32 d5, d3 *)
  0xe2422008; (* sub r2, r2, #8 *)
  0xe2444008; (* sub r4, r4, #8 *)
  0xf3ba608c; (* vtrn.32 d6, d12 *)
  0xf3ba708d; (* vtrn.32 d7, d13 *)
  0xf402471f; (* vst1.8 {d4}, [r2:64] *)
  0xf404571f; (* vst1.8 {d5}, [r4:64] *)
  0xe2422018; (* sub r2, r2, #24 *)
  0xe2444018; (* sub r4, r4, #24 *)
  0xf402671f; (* vst1.8 {d6}, [r2:64] *)
  0xf404771f; (* vst1.8 {d7}, [r4:64] *)
  0xe2832e15; (* add r2, r3, #336 *)
  0xe2834e12; (* add r4, r3, #288 *)
  0xf4220a2d; (* vld1.8 {d0, d1}, [r2:128]! *)
  0xf4242a2d; (* vld1.8 {d2, d3}, [r4:128]! *)
  0xf2200842; (* vadd.i32 q0, q0, q1 *)
  0xf4222a2d; (* vld1.8 {d2, d3}, [r2:128]! *)
  0xf4244a2d; (* vld1.8 {d4, d5}, [r4:128]! *)
  0xf2222844; (* vadd.i32 q1, q1, q2 *)
  0xe2835e12; (* add r5, r3, #288 *)
  0xf422471f; (* vld1.8 {d4}, [r2:64] *)
  0xf424671f; (* vld1.8 {d6}, [r4:64] *)
  0xf2244846; (* vadd.i32 q2, q2, q3 *)
  0xf4050a2d; (* vst1.8 {d0, d1}, [r5:128]! *)
  0xf4052a2d; (* vst1.8 {d2, d3}, [r5:128]! *)
  0xf405471f; (* vst1.8 {d4}, [r5:64] *)
  0xe2832030; (* add r2, r3, #48 *)
  0xe2834090; (* add r4, r3, #144 *)
  0xf4240a2d; (* vld1.8 {d0, d1}, [r4:128]! *)
  0xf4242a2d; (* vld1.8 {d2, d3}, [r4:128]! *)
  0xf424471f; (* vld1.8 {d4}, [r4:64] *)
  0xe2834e12; (* add r4, r3, #288 *)
  0xf4246a2d; (* vld1.8 {d6, d7}, [r4:128]! *)
  0xf3ba00c6; (* vtrn.32 q0, q3 *)
  0xf4248a2d; (* vld1.8 {d8, d9}, [r4:128]! *)
  0xf2a4a550; (* vshl.i32 q5, q0, #0x4 *)
  0xf3ba20c8; (* vtrn.32 q1, q4 *)
  0xf2a4c556; (* vshl.i32 q6, q3, #0x4 *)
  0xf22aa840; (* vadd.i32 q5, q5, q0 *)
  0xf22cc846; (* vadd.i32 q6, q6, q3 *)
  0xf2a4e552; (* vshl.i32 q7, q1, #0x4 *)
  0xf424571f; (* vld1.8 {d5}, [r4:64] *)
  0xf2e40558; (* vshl.i32 q8, q4, #0x4 *)
  0xf3ba4085; (* vtrn.32 d4, d5 *)
  0xf22ee842; (* vadd.i32 q7, q7, q1 *)
  0xf26008c8; (* vadd.i32 q8, q8, q4 *)
  0xf4622a2d; (* vld1.8 {d18, d19}, [r2:128]! *)
  0xf2e44554; (* vshl.i32 q10, q2, #0x4 *)
  0xf4626a2d; (* vld1.8 {d22, d23}, [r2:128]! *)
  0xf26448c4; (* vadd.i32 q10, q10, q2 *)
  0xf462871f; (* vld1.8 {d24}, [r2:64] *)
  0xf22aa840; (* vadd.i32 q5, q5, q0 *)
  0xe28320f0; (* add r2, r3, #240 *)
  0xf462aa2d; (* vld1.8 {d26, d27}, [r2:128]! *)
  0xf22cc846; (* vadd.i32 q6, q6, q3 *)
  0xf462ca2d; (* vld1.8 {d28, d29}, [r2:128]! *)
  0xf26008c8; (* vadd.i32 q8, q8, q4 *)
  0xf462971f; (* vld1.8 {d25}, [r2:64] *)
  0xf26448c4; (* vadd.i32 q10, q10, q2 *)
  0xf3fa20ea; (* vtrn.32 q9, q13 *)
  0xf22ee842; (* vadd.i32 q7, q7, q1 *)
  0xf22aa840; (* vadd.i32 q5, q5, q0 *)
  0xf3fa60ec; (* vtrn.32 q11, q14 *)
  0xf22cc846; (* vadd.i32 q6, q6, q3 *)
  0xe28d2e23; (* add r2, sp, #560 *)
  0xf26448c4; (* vadd.i32 q10, q10, q2 *)
  0xf3fa80a9; (* vtrn.32 d24, d25 *)
  0xf402ca2f; (* vst1.8 {d12, d13}, [r2:128] *)
  0xf2a1c57a; (* vshl.i32 q6, q13, #0x1 *)
  0xe28d2d09; (* add r2, sp, #576 *)
  0xf4424a2f; (* vst1.8 {d20, d21}, [r2:128] *)
  0xf2e1457c; (* vshl.i32 q10, q14, #0x1 *)
  0xe28d2e25; (* add r2, sp, #592 *)
  0xf402ca2f; (* vst1.8 {d12, d13}, [r2:128] *)
  0xf2e1e578; (* vshl.i32 q15, q12, #0x1 *)
  0xf26008c8; (* vadd.i32 q8, q8, q4 *)
  0xf2bfa0ae; (* vext.32 d10, d31, d30, #0x0 *)
  0xf22ee842; (* vadd.i32 q7, q7, q1 *)
  0xe28d2e26; (* add r2, sp, #608 *)
  0xf4420a2f; (* vst1.8 {d16, d17}, [r2:128] *)
  0xf2e20c85; (* vmull.s32 q8, d18, d5 *)
  0xf2ea0884; (* vmlal.s32 q8, d26, d4 *)
  0xf2e30889; (* vmlal.s32 q8, d19, d9 *)
  0xf2eb0883; (* vmlal.s32 q8, d27, d3 *)
  0xf2e60888; (* vmlal.s32 q8, d22, d8 *)
  0xf2ec0882; (* vmlal.s32 q8, d28, d2 *)
  0xf2e70887; (* vmlal.s32 q8, d23, d7 *)
  0xf2ed0881; (* vmlal.s32 q8, d29, d1 *)
  0xf2e80886; (* vmlal.s32 q8, d24, d6 *)
  0xf2e90880; (* vmlal.s32 q8, d25, d0 *)
  0xe28d2e27; (* add r2, sp, #624 *)
  0xf402ea2f; (* vst1.8 {d14, d15}, [r2:128] *)
  0xf2a24c84; (* vmull.s32 q2, d18, d4 *)
  0xf2ac4809; (* vmlal.s32 q2, d12, d9 *)
  0xf2ad4808; (* vmlal.s32 q2, d13, d8 *)
  0xf2a34883; (* vmlal.s32 q2, d19, d3 *)
  0xf2a64882; (* vmlal.s32 q2, d22, d2 *)
  0xf2a74881; (* vmlal.s32 q2, d23, d1 *)
  0xf2a84880; (* vmlal.s32 q2, d24, d0 *)
  0xe28d2d0a; (* add r2, sp, #640 *)
  0xf4424a2f; (* vst1.8 {d20, d21}, [r2:128] *)
  0xf2a2ec89; (* vmull.s32 q7, d18, d9 *)
  0xf2aae883; (* vmlal.s32 q7, d26, d3 *)
  0xf2a3e888; (* vmlal.s32 q7, d19, d8 *)
  0xf2abe882; (* vmlal.s32 q7, d27, d2 *)
  0xf2a6e887; (* vmlal.s32 q7, d22, d7 *)
  0xf2ace881; (* vmlal.s32 q7, d28, d1 *)
  0xf2a7e886; (* vmlal.s32 q7, d23, d6 *)
  0xf2ade880; (* vmlal.s32 q7, d29, d0 *)
  0xe28d2e29; (* add r2, sp, #656 *)
  0xf402aa2f; (* vst1.8 {d10, d11}, [r2:128] *)
  0xf2a2ac83; (* vmull.s32 q5, d18, d3 *)
  0xf2a3a882; (* vmlal.s32 q5, d19, d2 *)
  0xf2a6a881; (* vmlal.s32 q5, d22, d1 *)
  0xf2a7a880; (* vmlal.s32 q5, d23, d0 *)
  0xf2aca808; (* vmlal.s32 q5, d12, d8 *)
  0xe28d2e2a; (* add r2, sp, #672 *)
  0xf4420a2f; (* vst1.8 {d16, d17}, [r2:128] *)
  0xf2a28c88; (* vmull.s32 q4, d18, d8 *)
  0xf2aa8882; (* vmlal.s32 q4, d26, d2 *)
  0xf2a38887; (* vmlal.s32 q4, d19, d7 *)
  0xf2ab8881; (* vmlal.s32 q4, d27, d1 *)
  0xf2a68886; (* vmlal.s32 q4, d22, d6 *)
  0xf2ac8880; (* vmlal.s32 q4, d28, d0 *)
  0xf2e20c87; (* vmull.s32 q8, d18, d7 *)
  0xf2ea0881; (* vmlal.s32 q8, d26, d1 *)
  0xf2e30886; (* vmlal.s32 q8, d19, d6 *)
  0xf2eb0880; (* vmlal.s32 q8, d27, d0 *)
  0xe28d2d09; (* add r2, sp, #576 *)
  0xf4624a2f; (* vld1.8 {d20, d21}, [r2:128] *)
  0xf2a8e8a5; (* vmlal.s32 q7, d24, d21 *)
  0xf2a9e8a4; (* vmlal.s32 q7, d25, d20 *)
  0xf2a788a5; (* vmlal.s32 q4, d23, d21 *)
  0xf2ad88a4; (* vmlal.s32 q4, d29, d20 *)
  0xf2e608a5; (* vmlal.s32 q8, d22, d21 *)
  0xf2ec08a4; (* vmlal.s32 q8, d28, d20 *)
  0xf2a8a8a4; (* vmlal.s32 q5, d24, d20 *)
  0xe28d2d09; (* add r2, sp, #576 *)
  0xf402ea2f; (* vst1.8 {d14, d15}, [r2:128] *)
  0xf2a2ec86; (* vmull.s32 q7, d18, d6 *)
  0xf2aae880; (* vmlal.s32 q7, d26, d0 *)
  0xe28d2e29; (* add r2, sp, #656 *)
  0xf462ea2f; (* vld1.8 {d30, d31}, [r2:128] *)
  0xf2ae48a5; (* vmlal.s32 q2, d30, d21 *)
  0xf2a3e8a5; (* vmlal.s32 q7, d19, d21 *)
  0xf2abe8a4; (* vmlal.s32 q7, d27, d20 *)
  0xe28d2e27; (* add r2, sp, #624 *)
  0xf462aa2f; (* vld1.8 {d26, d27}, [r2:128] *)
  0xf2a988ab; (* vmlal.s32 q4, d25, d27 *)
  0xf2ed08ab; (* vmlal.s32 q8, d29, d27 *)
  0xf2e908aa; (* vmlal.s32 q8, d25, d26 *)
  0xf2ace8ab; (* vmlal.s32 q7, d28, d27 *)
  0xf2ade8aa; (* vmlal.s32 q7, d29, d26 *)
  0xe28d2e26; (* add r2, sp, #608 *)
  0xf462ca2f; (* vld1.8 {d28, d29}, [r2:128] *)
  0xf2a888ad; (* vmlal.s32 q4, d24, d29 *)
  0xf2e708ad; (* vmlal.s32 q8, d23, d29 *)
  0xf2e808ac; (* vmlal.s32 q8, d24, d28 *)
  0xf2a6e8ad; (* vmlal.s32 q7, d22, d29 *)
  0xf2a7e8ac; (* vmlal.s32 q7, d23, d28 *)
  0xe28d2e26; (* add r2, sp, #608 *)
  0xf4028a2f; (* vst1.8 {d8, d9}, [r2:128] *)
  0xe28d2e23; (* add r2, sp, #560 *)
  0xf4228a2f; (* vld1.8 {d8, d9}, [r2:128] *)
  0xf2a8e889; (* vmlal.s32 q7, d24, d9 *)
  0xf2a9e8af; (* vmlal.s32 q7, d25, d31 *)
  0xf2a22c82; (* vmull.s32 q1, d18, d2 *)
  0xf2a32881; (* vmlal.s32 q1, d19, d1 *)
  0xf2a62880; (* vmlal.s32 q1, d22, d0 *)
  0xf2a828ab; (* vmlal.s32 q1, d24, d27 *)
  0xf2a728a4; (* vmlal.s32 q1, d23, d20 *)
  0xf2ac2807; (* vmlal.s32 q1, d12, d7 *)
  0xf2ad2806; (* vmlal.s32 q1, d13, d6 *)
  0xf2a2cc81; (* vmull.s32 q6, d18, d1 *)
  0xf2a3c880; (* vmlal.s32 q6, d19, d0 *)
  0xf2a7c8ab; (* vmlal.s32 q6, d23, d27 *)
  0xf2a6c8a4; (* vmlal.s32 q6, d22, d20 *)
  0xf2a8c8aa; (* vmlal.s32 q6, d24, d26 *)
  0xf2a20c80; (* vmull.s32 q0, d18, d0 *)
  0xf2a608ab; (* vmlal.s32 q0, d22, d27 *)
  0xf2a708aa; (* vmlal.s32 q0, d23, d26 *)
  0xf2a808af; (* vmlal.s32 q0, d24, d31 *)
  0xf2a308a4; (* vmlal.s32 q0, d19, d20 *)
  0xe28d2d0a; (* add r2, sp, #640 *)
  0xf4622a2f; (* vld1.8 {d18, d19}, [r2:128] *)
  0xf2a24887; (* vmlal.s32 q2, d18, d7 *)
  0xf2a34886; (* vmlal.s32 q2, d19, d6 *)
  0xf2a2a886; (* vmlal.s32 q5, d18, d6 *)
  0xf2a3a8a5; (* vmlal.s32 q5, d19, d21 *)
  0xf2a228a5; (* vmlal.s32 q1, d18, d21 *)
  0xf2a328ad; (* vmlal.s32 q1, d19, d29 *)
  0xf2a208ac; (* vmlal.s32 q0, d18, d28 *)
  0xf2a30889; (* vmlal.s32 q0, d19, d9 *)
  0xf2a2c8ad; (* vmlal.s32 q6, d18, d29 *)
  0xf2a3c8ac; (* vmlal.s32 q6, d19, d28 *)
  0xe28d2e25; (* add r2, sp, #592 *)
  0xf4622a2f; (* vld1.8 {d18, d19}, [r2:128] *)
  0xe28d2c02; (* add r2, sp, #512 *)
  0xf4626a2f; (* vld1.8 {d22, d23}, [r2:128] *)
  0xf2a3a887; (* vmlal.s32 q5, d19, d7 *)
  0xf2a208a5; (* vmlal.s32 q0, d18, d21 *)
  0xf2a308ad; (* vmlal.s32 q0, d19, d29 *)
  0xf2a2c886; (* vmlal.s32 q6, d18, d6 *)
  0xe28d2e21; (* add r2, sp, #528 *)
  0xf4226a2f; (* vld1.8 {d6, d7}, [r2:128] *)
  0xf2a3c8a5; (* vmlal.s32 q6, d19, d21 *)
  0xe28d2d09; (* add r2, sp, #576 *)
  0xf4622a2f; (* vld1.8 {d18, d19}, [r2:128] *)
  0xf2ae0888; (* vmlal.s32 q0, d30, d8 *)
  0xe28d2e2a; (* add r2, sp, #672 *)
  0xf4624a2f; (* vld1.8 {d20, d21}, [r2:128] *)
  0xf2aea8ad; (* vmlal.s32 q5, d30, d29 *)
  0xe28d2e26; (* add r2, sp, #608 *)
  0xf4628a2f; (* vld1.8 {d24, d25}, [r2:128] *)
  0xf2ae28ac; (* vmlal.s32 q1, d30, d28 *)
  0xf270a866; (* vadd.i64 q13, q0, q11 *)
  0xf27ac866; (* vadd.i64 q14, q5, q11 *)
  0xf2aec889; (* vmlal.s32 q6, d30, d9 *)
  0xf2a680fa; (* vshr.s64 q4, q13, #0x1a *)
  0xf2e6a0fc; (* vshr.s64 q13, q14, #0x1a *)
  0xf23ee848; (* vadd.i64 q7, q7, q4 *)
  0xf29a85d8; (* vshl.i64 q4, q4, #0x1a *)
  0xf27ec846; (* vadd.i64 q14, q7, q3 *)
  0xf27228ea; (* vadd.i64 q9, q9, q13 *)
  0xf2daa5fa; (* vshl.i64 q13, q13, #0x1a *)
  0xf272e8c6; (* vadd.i64 q15, q9, q3 *)
  0xf3300848; (* vsub.i64 q0, q0, q4 *)
  0xf2a780fc; (* vshr.s64 q4, q14, #0x19 *)
  0xf33aa86a; (* vsub.i64 q5, q5, q13 *)
  0xf2e7a0fe; (* vshr.s64 q13, q15, #0x19 *)
  0xf23cc848; (* vadd.i64 q6, q6, q4 *)
  0xf29985d8; (* vshl.i64 q4, q4, #0x19 *)
  0xf27cc866; (* vadd.i64 q14, q6, q11 *)
  0xf234486a; (* vadd.i64 q2, q2, q13 *)
  0xf33e8848; (* vsub.i64 q4, q7, q4 *)
  0xf2a6e0fc; (* vshr.s64 q7, q14, #0x1a *)
  0xf2d9a5fa; (* vshl.i64 q13, q13, #0x19 *)
  0xf274c866; (* vadd.i64 q14, q2, q11 *)
  0xf27008ce; (* vadd.i64 q8, q8, q7 *)
  0xf29ae5de; (* vshl.i64 q7, q7, #0x1a *)
  0xf270e8c6; (* vadd.i64 q15, q8, q3 *)
  0xf37228ea; (* vsub.i64 q9, q9, q13 *)
  0xf2e6a0fc; (* vshr.s64 q13, q14, #0x1a *)
  0xf33cc84e; (* vsub.i64 q6, q6, q7 *)
  0xf2a7e0fe; (* vshr.s64 q7, q15, #0x19 *)
  0xf27448ea; (* vadd.i64 q10, q10, q13 *)
  0xf2daa5fa; (* vshl.i64 q13, q13, #0x1a *)
  0xf274c8c6; (* vadd.i64 q14, q10, q3 *)
  0xf232284e; (* vadd.i64 q1, q1, q7 *)
  0xe28320f0; (* add r2, r3, #240 *)
  0xf299e5de; (* vshl.i64 q7, q7, #0x19 *)
  0xe2834090; (* add r4, r3, #144 *)
  0xf272e866; (* vadd.i64 q15, q1, q11 *)
  0xe2822008; (* add r2, r2, #8 *)
  0xf334486a; (* vsub.i64 q2, q2, q13 *)
  0xe2844008; (* add r4, r4, #8 *)
  0xf2e7a0fc; (* vshr.s64 q13, q14, #0x19 *)
  0xf330e8ce; (* vsub.i64 q7, q8, q7 *)
  0xf2e600fe; (* vshr.s64 q8, q15, #0x1a *)
  0xf27ac8ea; (* vadd.i64 q14, q13, q13 *)
  0xf27888e0; (* vadd.i64 q12, q12, q8 *)
  0xf3bac08e; (* vtrn.32 d12, d14 *)
  0xf2da05f0; (* vshl.i64 q8, q8, #0x1a *)
  0xf3bad08f; (* vtrn.32 d13, d15 *)
  0xf23868c6; (* vadd.i64 q3, q12, q3 *)
  0xf230086c; (* vadd.i64 q0, q0, q14 *)
  0xf402c71d; (* vst1.8 {d12}, [r2:64]! *)
  0xf284e5fa; (* vshl.i64 q7, q13, #0x4 *)
  0xf404d71d; (* vst1.8 {d13}, [r4:64]! *)
  0xf3322860; (* vsub.i64 q1, q1, q8 *)
  0xf2a760d6; (* vshr.s64 q3, q3, #0x19 *)
  0xf230084e; (* vadd.i64 q0, q0, q7 *)
  0xf23aa846; (* vadd.i64 q5, q5, q3 *)
  0xf29965d6; (* vshl.i64 q3, q3, #0x19 *)
  0xf23ac866; (* vadd.i64 q6, q5, q11 *)
  0xf230086a; (* vadd.i64 q0, q0, q13 *)
  0xf299e5fa; (* vshl.i64 q7, q13, #0x19 *)
  0xf2700866; (* vadd.i64 q8, q0, q11 *)
  0xf33868c6; (* vsub.i64 q3, q12, q3 *)
  0xf2a6c0dc; (* vshr.s64 q6, q6, #0x1a *)
  0xf334e8ce; (* vsub.i64 q7, q10, q7 *)
  0xf3ba2086; (* vtrn.32 d2, d6 *)
  0xf2e600f0; (* vshr.s64 q8, q8, #0x1a *)
  0xf3ba3087; (* vtrn.32 d3, d7 *)
  0xf23268cc; (* vadd.i64 q3, q9, q6 *)
  0xf402271f; (* vst1.8 {d2}, [r2:64] *)
  0xf29ac5dc; (* vshl.i64 q6, q6, #0x1a *)
  0xf404371f; (* vst1.8 {d3}, [r4:64] *)
  0xf2382860; (* vadd.i64 q1, q4, q8 *)
  0xf3ba408e; (* vtrn.32 d4, d14 *)
  0xf29a85f0; (* vshl.i64 q4, q8, #0x1a *)
  0xf3ba508f; (* vtrn.32 d5, d15 *)
  0xf33aa84c; (* vsub.i64 q5, q5, q6 *)
  0xe2822010; (* add r2, r2, #16 *)
  0xf3300848; (* vsub.i64 q0, q0, q4 *)
  0xf402471f; (* vst1.8 {d4}, [r2:64] *)
  0xe2844010; (* add r4, r4, #16 *)
  0xf404571f; (* vst1.8 {d5}, [r4:64] *)
  0xf3baa086; (* vtrn.32 d10, d6 *)
  0xf3bab087; (* vtrn.32 d11, d7 *)
  0xe2422008; (* sub r2, r2, #8 *)
  0xe2444008; (* sub r4, r4, #8 *)
  0xf3ba0082; (* vtrn.32 d0, d2 *)
  0xf3ba1083; (* vtrn.32 d1, d3 *)
  0xf402a71f; (* vst1.8 {d10}, [r2:64] *)
  0xf404b71f; (* vst1.8 {d11}, [r4:64] *)
  0xe2422018; (* sub r2, r2, #24 *)
  0xe2444018; (* sub r4, r4, #24 *)
  0xf402071f; (* vst1.8 {d0}, [r2:64] *)
  0xf404171f; (* vst1.8 {d1}, [r4:64] *)
  0xe59d21e8; (* ldr r2, [sp, #0x1e8] *)
  0xe59d41ec; (* ldr r4, [sp, #0x1ec] *)
  0xe2525001; (* subs r5, r2, #1 *)
  0xaafffacb; (* bge 0xfc0 <._x25519_mainloop> @ imm = #-0x14d4 *)
  0xe2831090; (* add r1, r3, #144 *)
  0xe2832e15; (* add r2, r3, #336 *)
  0xf4210a2d; (* vld1.8 {d0, d1}, [r1:128]! *)
  0xf4212a2d; (* vld1.8 {d2, d3}, [r1:128]! *)
  0xf421471f; (* vld1.8 {d4}, [r1:64] *)
  0xf4020a2d; (* vst1.8 {d0, d1}, [r2:128]! *)
  0xf4022a2d; (* vst1.8 {d2, d3}, [r2:128]! *)
  0xf402471f; (* vst1.8 {d4}, [r2:64] *)
  0xe3a01000; (* mov r1, #0 *)
  0xe2832090; (* add r2, r3, #144 *)
  0xe3a04000; (* mov r4, #0 *)
  0xe3a05002; (* mov r5, #2 *)
  0xe3510001; (* cmp r1, #1 *)
  0x03a05001; (* moveq r5, #1 *)
  0x02832e15; (* addeq r2, r3, #336 *)
  0x02834030; (* addeq r4, r3, #48 *)
  0xe3510002; (* cmp r1, #2 *)
  0x03a05001; (* moveq r5, #1 *)
  0x02832030; (* addeq r2, r3, #48 *)
  0xe3510003; (* cmp r1, #3 *)
  0x03a05005; (* moveq r5, #5 *)
  0x02834e15; (* addeq r4, r3, #336 *)
  0xe3510004; (* cmp r1, #4 *)
  0x03a0500a; (* moveq r5, #10 *)
  0xe3510005; (* cmp r1, #5 *)
  0x03a05014; (* moveq r5, #20 *)
  0xe3510006; (* cmp r1, #6 *)
  0x03a0500a; (* moveq r5, #10 *)
  0x02832e15; (* addeq r2, r3, #336 *)
  0x02834e15; (* addeq r4, r3, #336 *)
  0xe3510007; (* cmp r1, #7 *)
  0x03a05032; (* moveq r5, #50 *)
  0xe3510008; (* cmp r1, #8 *)
  0x03a05064; (* moveq r5, #100 *)
  0xe3510009; (* cmp r1, #9 *)
  0x03a05032; (* moveq r5, #50 *)
  0x02832e15; (* addeq r2, r3, #336 *)
  0xe351000a; (* cmp r1, #10 *)
  0x03a05005; (* moveq r5, #5 *)
  0x02832030; (* addeq r2, r3, #48 *)
  0xe351000b; (* cmp r1, #11 *)
  0x03a05000; (* moveq r5, #0 *)
  0x02832060; (* addeq r2, r3, #96 *)
  0xe2836090; (* add r6, r3, #144 *)
  0xe2837e12; (* add r7, r3, #288 *)
  0xf4260a2d; (* vld1.8 {d0, d1}, [r6:128]! *)
  0xf4262a2d; (* vld1.8 {d2, d3}, [r6:128]! *)
  0xf426471f; (* vld1.8 {d4}, [r6:64] *)
  0xf4070a2d; (* vst1.8 {d0, d1}, [r7:128]! *)
  0xf4072a2d; (* vst1.8 {d2, d3}, [r7:128]! *)
  0xf407471f; (* vst1.8 {d4}, [r7:64] *)
  0xe3550000; (* cmp r5, #0 *)
  0x0a0000bd; (* beq 0x285c <._x25519_skipsquaringloop> @ imm = #0x2f4 *)
  0xe2836e12; (* add r6, r3, #288 *)
  0xe2837e12; (* add r7, r3, #288 *)
  0xe2838e12; (* add r8, r3, #288 *)
  0xf2810053; (* vmov.i32 q0, #0x13 *)
  0xf2802050; (* vmov.i32 q1, #0x0 *)
  0xf2804051; (* vmov.i32 q2, #0x1 *)
  0xf3ba21c4; (* vzip.32 q1, q2 *)
  0xf4274a2d; (* vld1.8 {d4, d5}, [r7:128]! *)
  0xf4276a2d; (* vld1.8 {d6, d7}, [r7:128]! *)
  0xf427971f; (* vld1.8 {d9}, [r7:64] *)
  0xf426aa2d; (* vld1.8 {d10, d11}, [r6:128]! *)
  0xe28d7e1a; (* add r7, sp, #416 *)
  0xf426ca2d; (* vld1.8 {d12, d13}, [r6:128]! *)
  0xf224e950; (* vmul.i32 q7, q2, q0 *)
  0xf426871f; (* vld1.8 {d8}, [r6:64] *)
  0xf2fb140a; (* vext.32 d17, d11, d10, #0x1 *)
  0xf2662950; (* vmul.i32 q9, q3, q0 *)
  0xf2fa0408; (* vext.32 d16, d10, d8, #0x1 *)
  0xf362444a; (* vshl.u32 q10, q5, q1 *)
  0xf2fe6404; (* vext.32 d22, d14, d4, #0x1 *)
  0xf2f28486; (* vext.32 d24, d18, d6, #0x1 *)
  0xf362a44c; (* vshl.u32 q13, q6, q1 *)
  0xf362c408; (* vshl.u32 d28, d8, d2 *)
  0xf3f86026; (* vrev64.32 d22, d22 *)
  0xf2291911; (* vmul.i32 d1, d9, d1 *)
  0xf3f88028; (* vrev64.32 d24, d24 *)
  0xf2f8d40d; (* vext.32 d29, d8, d13, #0x1 *)
  0xf2b10409; (* vext.32 d0, d1, d9, #0x1 *)
  0xf3b80000; (* vrev64.32 d0, d0 *)
  0xf2b92401; (* vext.32 d2, d9, d1, #0x1 *)
  0xf2ff7405; (* vext.32 d23, d15, d5, #0x1 *)
  0xf2a48c84; (* vmull.s32 q4, d20, d4 *)
  0xf3f87027; (* vrev64.32 d23, d23 *)
  0xf2a58881; (* vmlal.s32 q4, d21, d1 *)
  0xf3b82002; (* vrev64.32 d2, d2 *)
  0xf2aa88a3; (* vmlal.s32 q4, d26, d19 *)
  0xf2b5340f; (* vext.32 d3, d5, d15, #0x1 *)
  0xf2ab88a2; (* vmlal.s32 q4, d27, d18 *)
  0xf3b83003; (* vrev64.32 d3, d3 *)
  0xf2ac888f; (* vmlal.s32 q4, d28, d15 *)
  0xf2bce40b; (* vext.32 d14, d12, d11, #0x1 *)
  0xf2a0aca7; (* vmull.s32 q5, d16, d23 *)
  0xf2bdf40c; (* vext.32 d15, d13, d12, #0x1 *)
  0xf2a1a884; (* vmlal.s32 q5, d17, d4 *)
  0xf407871d; (* vst1.8 {d8}, [r7:64]! *)
  0xf2aea801; (* vmlal.s32 q5, d14, d1 *)
  0xf2b9c008; (* vext.32 d12, d9, d8, #0x0 *)
  0xf2afa823; (* vmlal.s32 q5, d15, d19 *)
  0xf280de30; (* vmov.i64 d13, #0x0 *)
  0xf2ada8a2; (* vmlal.s32 q5, d29, d18 *)
  0xf2f39487; (* vext.32 d25, d19, d7, #0x1 *)
  0xf2a4c885; (* vmlal.s32 q6, d20, d5 *)
  0xf3f89029; (* vrev64.32 d25, d25 *)
  0xf2a5c884; (* vmlal.s32 q6, d21, d4 *)
  0xf407b71d; (* vst1.8 {d11}, [r7:64]! *)
  0xf2aac881; (* vmlal.s32 q6, d26, d1 *)
  0xf2ba900a; (* vext.32 d9, d10, d10, #0x0 *)
  0xf2abc8a3; (* vmlal.s32 q6, d27, d19 *)
  0xf2808e30; (* vmov.i64 d8, #0x0 *)
  0xf2acc8a2; (* vmlal.s32 q6, d28, d18 *)
  0xf2a088a8; (* vmlal.s32 q4, d16, d24 *)
  0xf2a18885; (* vmlal.s32 q4, d17, d5 *)
  0xf2ae8804; (* vmlal.s32 q4, d14, d4 *)
  0xf407c71d; (* vst1.8 {d12}, [r7:64]! *)
  0xf2af8801; (* vmlal.s32 q4, d15, d1 *)
  0xf2bda00c; (* vext.32 d10, d13, d12, #0x0 *)
  0xf2ad88a3; (* vmlal.s32 q4, d29, d19 *)
  0xf280be30; (* vmov.i64 d11, #0x0 *)
  0xf2a4a886; (* vmlal.s32 q5, d20, d6 *)
  0xf2a5a885; (* vmlal.s32 q5, d21, d5 *)
  0xf2aaa884; (* vmlal.s32 q5, d26, d4 *)
  0xf2b8d008; (* vext.32 d13, d8, d8, #0x0 *)
  0xf2aba881; (* vmlal.s32 q5, d27, d1 *)
  0xf280ce30; (* vmov.i64 d12, #0x0 *)
  0xf2aca8a3; (* vmlal.s32 q5, d28, d19 *)
  0xf407971d; (* vst1.8 {d9}, [r7:64]! *)
  0xf2a0c8a9; (* vmlal.s32 q6, d16, d25 *)
  0xf2a1c886; (* vmlal.s32 q6, d17, d6 *)
  0xf407a71f; (* vst1.8 {d10}, [r7:64] *)
  0xf2aec805; (* vmlal.s32 q6, d14, d5 *)
  0xf2bb800a; (* vext.32 d8, d11, d10, #0x0 *)
  0xf2afc804; (* vmlal.s32 q6, d15, d4 *)
  0xf2809e30; (* vmov.i64 d9, #0x0 *)
  0xf2adc881; (* vmlal.s32 q6, d29, d1 *)
  0xf2a48887; (* vmlal.s32 q4, d20, d7 *)
  0xf2a58886; (* vmlal.s32 q4, d21, d6 *)
  0xf2aa8885; (* vmlal.s32 q4, d26, d5 *)
  0xf2bcb00c; (* vext.32 d11, d12, d12, #0x0 *)
  0xf2ab8884; (* vmlal.s32 q4, d27, d4 *)
  0xf280ae30; (* vmov.i64 d10, #0x0 *)
  0xf2ac8881; (* vmlal.s32 q4, d28, d1 *)
  0xf2a0a880; (* vmlal.s32 q5, d16, d0 *)
  0xe2476020; (* sub r6, r7, #32 *)
  0xf2a1a887; (* vmlal.s32 q5, d17, d7 *)
  0xf2aea806; (* vmlal.s32 q5, d14, d6 *)
  0xf2f9e008; (* vext.32 d30, d9, d8, #0x0 *)
  0xf2afa805; (* vmlal.s32 q5, d15, d5 *)
  0xf466f71d; (* vld1.8 {d31}, [r6:64]! *)
  0xf2ada884; (* vmlal.s32 q5, d29, d4 *)
  0xf2e4e880; (* vmlal.s32 q15, d20, d0 *)
  0xf2b60422; (* vext.32 d0, d6, d18, #0x1 *)
  0xf2e5e8a9; (* vmlal.s32 q15, d21, d25 *)
  0xf3b80000; (* vrev64.32 d0, d0 *)
  0xf2eae8a8; (* vmlal.s32 q15, d26, d24 *)
  0xf2b71423; (* vext.32 d1, d7, d19, #0x1 *)
  0xf2ba700a; (* vext.32 d7, d10, d10, #0x0 *)
  0xf2ebe8a7; (* vmlal.s32 q15, d27, d23 *)
  0xf3b81001; (* vrev64.32 d1, d1 *)
  0xf426671f; (* vld1.8 {d6}, [r6:64] *)
  0xf2ece8a6; (* vmlal.s32 q15, d28, d22 *)
  0xf2a06884; (* vmlal.s32 q3, d16, d4 *)
  0xe2866018; (* add r6, r6, #24 *)
  0xf2a16882; (* vmlal.s32 q3, d17, d2 *)
  0xf2bf40ae; (* vext.32 d4, d31, d30, #0x0 *)
  0xf26b111b; (* vorr d17, d11, d11 *)
  0xf2ae6801; (* vmlal.s32 q3, d14, d1 *)
  0xf2bdb00d; (* vext.32 d11, d13, d13, #0x0 *)
  0xf2bed0ae; (* vext.32 d13, d30, d30, #0x0 *)
  0xf2af6800; (* vmlal.s32 q3, d15, d0 *)
  0xf2b81008; (* vext.32 d1, d8, d8, #0x0 *)
  0xf2ad6883; (* vmlal.s32 q3, d29, d3 *)
  0xf426571f; (* vld1.8 {d5}, [r6:64] *)
  0xe2466010; (* sub r6, r6, #16 *)
  0xf2b6a006; (* vext.32 d10, d6, d6, #0x0 *)
  0xf3872e5f; (* vmov.i8 q1, #0xff *)
  0xf29985d2; (* vshl.i64 q4, q1, #0x19 *)
  0xe28d7c02; (* add r7, sp, #512 *)
  0xf427ea2f; (* vld1.8 {d14, d15}, [r7:128] *)
  0xf274284e; (* vadd.i64 q9, q2, q7 *)
  0xf29a25d2; (* vshl.i64 q1, q1, #0x1a *)
  0xf2e640f2; (* vshr.s64 q10, q9, #0x1a *)
  0xf426071d; (* vld1.8 {d0}, [r6:64]! *)
  0xf23aa864; (* vadd.i64 q5, q5, q10 *)
  0xf24221d2; (* vand q9, q9, q1 *)
  0xf466071d; (* vld1.8 {d16}, [r6:64]! *)
  0xe28d6e21; (* add r6, sp, #528 *)
  0xf4664a2f; (* vld1.8 {d20, d21}, [r6:128] *)
  0xf27a6864; (* vadd.i64 q11, q5, q10 *)
  0xf3344862; (* vsub.i64 q2, q2, q9 *)
  0xf2e720f6; (* vshr.s64 q9, q11, #0x19 *)
  0xf2b5c004; (* vext.32 d12, d5, d4, #0x0 *)
  0xf24661d8; (* vand q11, q11, q4 *)
  0xf2300862; (* vadd.i64 q0, q0, q9 *)
  0xf2673117; (* vorr d19, d7, d7 *)
  0xf230684e; (* vadd.i64 q3, q0, q7 *)
  0xf33aa866; (* vsub.i64 q5, q5, q11 *)
  0xf2e660d6; (* vshr.s64 q11, q3, #0x1a *)
  0xf2fb200a; (* vext.32 d18, d11, d10, #0x0 *)
  0xf2066152; (* vand q3, q3, q1 *)
  0xf27008e6; (* vadd.i64 q8, q8, q11 *)
  0xf27068e4; (* vadd.i64 q11, q8, q10 *)
  0xf3300846; (* vsub.i64 q0, q0, q3 *)
  0xf2a760f6; (* vshr.s64 q3, q11, #0x19 *)
  0xf24661d8; (* vand q11, q11, q4 *)
  0xf23c6846; (* vadd.i64 q3, q6, q3 *)
  0xf236c84e; (* vadd.i64 q6, q3, q7 *)
  0xf37008e6; (* vsub.i64 q8, q8, q11 *)
  0xf2e660dc; (* vshr.s64 q11, q6, #0x1a *)
  0xf20cc152; (* vand q6, q6, q1 *)
  0xf27228e6; (* vadd.i64 q9, q9, q11 *)
  0xf27398a5; (* vadd.i64 d25, d19, d21 *)
  0xf336684c; (* vsub.i64 q3, q3, q6 *)
  0xf2e770b9; (* vshr.s64 d23, d25, #0x19 *)
  0xf20881d8; (* vand q4, q12, q4 *)
  0xf27758a7; (* vadd.i64 d21, d23, d23 *)
  0xf2c495b7; (* vshl.i64 d25, d23, #0x4 *)
  0xf27558a7; (* vadd.i64 d21, d21, d23 *)
  0xf27998a5; (* vadd.i64 d25, d25, d21 *)
  0xf2344829; (* vadd.i64 d4, d4, d25 *)
  0xf3ba01e0; (* vzip.32 q0, q8 *)
  0xf234c80e; (* vadd.i64 d12, d4, d14 *)
  0xe2886008; (* add r6, r8, #8 *)
  0xf406071f; (* vst1.8 {d0}, [r6:64] *)
  0xf3733889; (* vsub.i64 d19, d19, d9 *)
  0xe2866010; (* add r6, r6, #16 *)
  0xf446071f; (* vst1.8 {d16}, [r6:64] *)
  0xf2e6609c; (* vshr.s64 d22, d12, #0x1a *)
  0xf20c0152; (* vand q0, q6, q1 *)
  0xf23aa826; (* vadd.i64 d10, d10, d22 *)
  0xf3ba61e2; (* vzip.32 q3, q9 *)
  0xf3344800; (* vsub.i64 d4, d4, d0 *)
  0xe2466008; (* sub r6, r6, #8 *)
  0xf406671f; (* vst1.8 {d6}, [r6:64] *)
  0xe2866010; (* add r6, r6, #16 *)
  0xf446271f; (* vst1.8 {d18}, [r6:64] *)
  0xf3ba41ca; (* vzip.32 q2, q5 *)
  0xe2466020; (* sub r6, r6, #32 *)
  0xf406471f; (* vst1.8 {d4}, [r6:64] *)
  0xe2555001; (* subs r5, r5, #1 *)
  0x8affff41; (* bhi 0x2564 <._x25519_squaringloop> @ imm = #-0x2fc *)
  0xe1a02002; (* mov r2, r2 *)
  0xe2835e12; (* add r5, r3, #288 *)
  0xe2836090; (* add r6, r3, #144 *)
  0xf2810053; (* vmov.i32 q0, #0x13 *)
  0xf2802050; (* vmov.i32 q1, #0x0 *)
  0xf2804051; (* vmov.i32 q2, #0x1 *)
  0xf3ba21c4; (* vzip.32 q1, q2 *)
  0xf4254a2d; (* vld1.8 {d4, d5}, [r5:128]! *)
  0xf4256a2d; (* vld1.8 {d6, d7}, [r5:128]! *)
  0xf425971f; (* vld1.8 {d9}, [r5:64] *)
  0xf422aa2d; (* vld1.8 {d10, d11}, [r2:128]! *)
  0xe28d5e1a; (* add r5, sp, #416 *)
  0xf422ca2d; (* vld1.8 {d12, d13}, [r2:128]! *)
  0xf224e950; (* vmul.i32 q7, q2, q0 *)
  0xf422871f; (* vld1.8 {d8}, [r2:64] *)
  0xf2fb140a; (* vext.32 d17, d11, d10, #0x1 *)
  0xf2662950; (* vmul.i32 q9, q3, q0 *)
  0xf2fa0408; (* vext.32 d16, d10, d8, #0x1 *)
  0xf362444a; (* vshl.u32 q10, q5, q1 *)
  0xf2fe6404; (* vext.32 d22, d14, d4, #0x1 *)
  0xf2f28486; (* vext.32 d24, d18, d6, #0x1 *)
  0xf362a44c; (* vshl.u32 q13, q6, q1 *)
  0xf362c408; (* vshl.u32 d28, d8, d2 *)
  0xf3f86026; (* vrev64.32 d22, d22 *)
  0xf2291911; (* vmul.i32 d1, d9, d1 *)
  0xf3f88028; (* vrev64.32 d24, d24 *)
  0xf2f8d40d; (* vext.32 d29, d8, d13, #0x1 *)
  0xf2b10409; (* vext.32 d0, d1, d9, #0x1 *)
  0xf3b80000; (* vrev64.32 d0, d0 *)
  0xf2b92401; (* vext.32 d2, d9, d1, #0x1 *)
  0xf2ff7405; (* vext.32 d23, d15, d5, #0x1 *)
  0xf2a48c84; (* vmull.s32 q4, d20, d4 *)
  0xf3f87027; (* vrev64.32 d23, d23 *)
  0xf2a58881; (* vmlal.s32 q4, d21, d1 *)
  0xf3b82002; (* vrev64.32 d2, d2 *)
  0xf2aa88a3; (* vmlal.s32 q4, d26, d19 *)
  0xf2b5340f; (* vext.32 d3, d5, d15, #0x1 *)
  0xf2ab88a2; (* vmlal.s32 q4, d27, d18 *)
  0xf3b83003; (* vrev64.32 d3, d3 *)
  0xf2ac888f; (* vmlal.s32 q4, d28, d15 *)
  0xf2bce40b; (* vext.32 d14, d12, d11, #0x1 *)
  0xf2a0aca7; (* vmull.s32 q5, d16, d23 *)
  0xf2bdf40c; (* vext.32 d15, d13, d12, #0x1 *)
  0xf2a1a884; (* vmlal.s32 q5, d17, d4 *)
  0xf405871d; (* vst1.8 {d8}, [r5:64]! *)
  0xf2aea801; (* vmlal.s32 q5, d14, d1 *)
  0xf2b9c008; (* vext.32 d12, d9, d8, #0x0 *)
  0xf2afa823; (* vmlal.s32 q5, d15, d19 *)
  0xf280de30; (* vmov.i64 d13, #0x0 *)
  0xf2ada8a2; (* vmlal.s32 q5, d29, d18 *)
  0xf2f39487; (* vext.32 d25, d19, d7, #0x1 *)
  0xf2a4c885; (* vmlal.s32 q6, d20, d5 *)
  0xf3f89029; (* vrev64.32 d25, d25 *)
  0xf2a5c884; (* vmlal.s32 q6, d21, d4 *)
  0xf405b71d; (* vst1.8 {d11}, [r5:64]! *)
  0xf2aac881; (* vmlal.s32 q6, d26, d1 *)
  0xf2ba900a; (* vext.32 d9, d10, d10, #0x0 *)
  0xf2abc8a3; (* vmlal.s32 q6, d27, d19 *)
  0xf2808e30; (* vmov.i64 d8, #0x0 *)
  0xf2acc8a2; (* vmlal.s32 q6, d28, d18 *)
  0xf2a088a8; (* vmlal.s32 q4, d16, d24 *)
  0xf2a18885; (* vmlal.s32 q4, d17, d5 *)
  0xf2ae8804; (* vmlal.s32 q4, d14, d4 *)
  0xf405c71d; (* vst1.8 {d12}, [r5:64]! *)
  0xf2af8801; (* vmlal.s32 q4, d15, d1 *)
  0xf2bda00c; (* vext.32 d10, d13, d12, #0x0 *)
  0xf2ad88a3; (* vmlal.s32 q4, d29, d19 *)
  0xf280be30; (* vmov.i64 d11, #0x0 *)
  0xf2a4a886; (* vmlal.s32 q5, d20, d6 *)
  0xf2a5a885; (* vmlal.s32 q5, d21, d5 *)
  0xf2aaa884; (* vmlal.s32 q5, d26, d4 *)
  0xf2b8d008; (* vext.32 d13, d8, d8, #0x0 *)
  0xf2aba881; (* vmlal.s32 q5, d27, d1 *)
  0xf280ce30; (* vmov.i64 d12, #0x0 *)
  0xf2aca8a3; (* vmlal.s32 q5, d28, d19 *)
  0xf405971d; (* vst1.8 {d9}, [r5:64]! *)
  0xf2a0c8a9; (* vmlal.s32 q6, d16, d25 *)
  0xf2a1c886; (* vmlal.s32 q6, d17, d6 *)
  0xf405a71f; (* vst1.8 {d10}, [r5:64] *)
  0xf2aec805; (* vmlal.s32 q6, d14, d5 *)
  0xf2bb800a; (* vext.32 d8, d11, d10, #0x0 *)
  0xf2afc804; (* vmlal.s32 q6, d15, d4 *)
  0xf2809e30; (* vmov.i64 d9, #0x0 *)
  0xf2adc881; (* vmlal.s32 q6, d29, d1 *)
  0xf2a48887; (* vmlal.s32 q4, d20, d7 *)
  0xf2a58886; (* vmlal.s32 q4, d21, d6 *)
  0xf2aa8885; (* vmlal.s32 q4, d26, d5 *)
  0xf2bcb00c; (* vext.32 d11, d12, d12, #0x0 *)
  0xf2ab8884; (* vmlal.s32 q4, d27, d4 *)
  0xf280ae30; (* vmov.i64 d10, #0x0 *)
  0xf2ac8881; (* vmlal.s32 q4, d28, d1 *)
  0xf2a0a880; (* vmlal.s32 q5, d16, d0 *)
  0xe2452020; (* sub r2, r5, #32 *)
  0xf2a1a887; (* vmlal.s32 q5, d17, d7 *)
  0xf2aea806; (* vmlal.s32 q5, d14, d6 *)
  0xf2f9e008; (* vext.32 d30, d9, d8, #0x0 *)
  0xf2afa805; (* vmlal.s32 q5, d15, d5 *)
  0xf462f71d; (* vld1.8 {d31}, [r2:64]! *)
  0xf2ada884; (* vmlal.s32 q5, d29, d4 *)
  0xf2e4e880; (* vmlal.s32 q15, d20, d0 *)
  0xf2b60422; (* vext.32 d0, d6, d18, #0x1 *)
  0xf2e5e8a9; (* vmlal.s32 q15, d21, d25 *)
  0xf3b80000; (* vrev64.32 d0, d0 *)
  0xf2eae8a8; (* vmlal.s32 q15, d26, d24 *)
  0xf2b71423; (* vext.32 d1, d7, d19, #0x1 *)
  0xf2ba700a; (* vext.32 d7, d10, d10, #0x0 *)
  0xf2ebe8a7; (* vmlal.s32 q15, d27, d23 *)
  0xf3b81001; (* vrev64.32 d1, d1 *)
  0xf422671f; (* vld1.8 {d6}, [r2:64] *)
  0xf2ece8a6; (* vmlal.s32 q15, d28, d22 *)
  0xf2a06884; (* vmlal.s32 q3, d16, d4 *)
  0xe2822018; (* add r2, r2, #24 *)
  0xf2a16882; (* vmlal.s32 q3, d17, d2 *)
  0xf2bf40ae; (* vext.32 d4, d31, d30, #0x0 *)
  0xf26b111b; (* vorr d17, d11, d11 *)
  0xf2ae6801; (* vmlal.s32 q3, d14, d1 *)
  0xf2bdb00d; (* vext.32 d11, d13, d13, #0x0 *)
  0xf2bed0ae; (* vext.32 d13, d30, d30, #0x0 *)
  0xf2af6800; (* vmlal.s32 q3, d15, d0 *)
  0xf2b81008; (* vext.32 d1, d8, d8, #0x0 *)
  0xf2ad6883; (* vmlal.s32 q3, d29, d3 *)
  0xf422571f; (* vld1.8 {d5}, [r2:64] *)
  0xe2422010; (* sub r2, r2, #16 *)
  0xf2b6a006; (* vext.32 d10, d6, d6, #0x0 *)
  0xf3872e5f; (* vmov.i8 q1, #0xff *)
  0xf29985d2; (* vshl.i64 q4, q1, #0x19 *)
  0xe28d5c02; (* add r5, sp, #512 *)
  0xf425ea2f; (* vld1.8 {d14, d15}, [r5:128] *)
  0xf274284e; (* vadd.i64 q9, q2, q7 *)
  0xf29a25d2; (* vshl.i64 q1, q1, #0x1a *)
  0xf2e640f2; (* vshr.s64 q10, q9, #0x1a *)
  0xf422071d; (* vld1.8 {d0}, [r2:64]! *)
  0xf23aa864; (* vadd.i64 q5, q5, q10 *)
  0xf24221d2; (* vand q9, q9, q1 *)
  0xf462071d; (* vld1.8 {d16}, [r2:64]! *)
  0xe28d2e21; (* add r2, sp, #528 *)
  0xf4624a2f; (* vld1.8 {d20, d21}, [r2:128] *)
  0xf27a6864; (* vadd.i64 q11, q5, q10 *)
  0xf3344862; (* vsub.i64 q2, q2, q9 *)
  0xf2e720f6; (* vshr.s64 q9, q11, #0x19 *)
  0xf2b5c004; (* vext.32 d12, d5, d4, #0x0 *)
  0xf24661d8; (* vand q11, q11, q4 *)
  0xf2300862; (* vadd.i64 q0, q0, q9 *)
  0xf2673117; (* vorr d19, d7, d7 *)
  0xf230684e; (* vadd.i64 q3, q0, q7 *)
  0xf33aa866; (* vsub.i64 q5, q5, q11 *)
  0xf2e660d6; (* vshr.s64 q11, q3, #0x1a *)
  0xf2fb200a; (* vext.32 d18, d11, d10, #0x0 *)
  0xf2066152; (* vand q3, q3, q1 *)
  0xf27008e6; (* vadd.i64 q8, q8, q11 *)
  0xf27068e4; (* vadd.i64 q11, q8, q10 *)
  0xf3300846; (* vsub.i64 q0, q0, q3 *)
  0xf2a760f6; (* vshr.s64 q3, q11, #0x19 *)
  0xf24661d8; (* vand q11, q11, q4 *)
  0xf23c6846; (* vadd.i64 q3, q6, q3 *)
  0xf236c84e; (* vadd.i64 q6, q3, q7 *)
  0xf37008e6; (* vsub.i64 q8, q8, q11 *)
  0xf2e660dc; (* vshr.s64 q11, q6, #0x1a *)
  0xf20cc152; (* vand q6, q6, q1 *)
  0xf27228e6; (* vadd.i64 q9, q9, q11 *)
  0xf27398a5; (* vadd.i64 d25, d19, d21 *)
  0xf336684c; (* vsub.i64 q3, q3, q6 *)
  0xf2e770b9; (* vshr.s64 d23, d25, #0x19 *)
  0xf20881d8; (* vand q4, q12, q4 *)
  0xf27758a7; (* vadd.i64 d21, d23, d23 *)
  0xf2c495b7; (* vshl.i64 d25, d23, #0x4 *)
  0xf27558a7; (* vadd.i64 d21, d21, d23 *)
  0xf27998a5; (* vadd.i64 d25, d25, d21 *)
  0xf2344829; (* vadd.i64 d4, d4, d25 *)
  0xf3ba01e0; (* vzip.32 q0, q8 *)
  0xf234c80e; (* vadd.i64 d12, d4, d14 *)
  0xe2862008; (* add r2, r6, #8 *)
  0xf402071f; (* vst1.8 {d0}, [r2:64] *)
  0xf3733889; (* vsub.i64 d19, d19, d9 *)
  0xe2822010; (* add r2, r2, #16 *)
  0xf442071f; (* vst1.8 {d16}, [r2:64] *)
  0xf2e6609c; (* vshr.s64 d22, d12, #0x1a *)
  0xf20c0152; (* vand q0, q6, q1 *)
  0xf23aa826; (* vadd.i64 d10, d10, d22 *)
  0xf3ba61e2; (* vzip.32 q3, q9 *)
  0xf3344800; (* vsub.i64 d4, d4, d0 *)
  0xe2422008; (* sub r2, r2, #8 *)
  0xf402671f; (* vst1.8 {d6}, [r2:64] *)
  0xe2822010; (* add r2, r2, #16 *)
  0xf442271f; (* vst1.8 {d18}, [r2:64] *)
  0xf3ba41ca; (* vzip.32 q2, q5 *)
  0xe2422020; (* sub r2, r2, #32 *)
  0xf402471f; (* vst1.8 {d4}, [r2:64] *)
  0xe3540000; (* cmp r4, #0 *)
  0x0a000007; (* beq 0x2b74 <._x25519_skippostcopy> @ imm = #0x1c *)
  0xe2832090; (* add r2, r3, #144 *)
  0xe1a04004; (* mov r4, r4 *)
  0xf4220a2d; (* vld1.8 {d0, d1}, [r2:128]! *)
  0xf4222a2d; (* vld1.8 {d2, d3}, [r2:128]! *)
  0xf422471f; (* vld1.8 {d4}, [r2:64] *)
  0xf4040a2d; (* vst1.8 {d0, d1}, [r4:128]! *)
  0xf4042a2d; (* vst1.8 {d2, d3}, [r4:128]! *)
  0xf404471f; (* vst1.8 {d4}, [r4:64] *)
  0xe3510001; (* cmp r1, #1 *)
  0x1a000007; (* bne 0x2b9c <._x25519_skipfinalcopy> @ imm = #0x1c *)
  0xe2832e12; (* add r2, r3, #288 *)
  0xe2834090; (* add r4, r3, #144 *)
  0xf4220a2d; (* vld1.8 {d0, d1}, [r2:128]! *)
  0xf4222a2d; (* vld1.8 {d2, d3}, [r2:128]! *)
  0xf422471f; (* vld1.8 {d4}, [r2:64] *)
  0xf4040a2d; (* vst1.8 {d0, d1}, [r4:128]! *)
  0xf4042a2d; (* vst1.8 {d2, d3}, [r4:128]! *)
  0xf404471f; (* vst1.8 {d4}, [r4:64] *)
  0xe2811001; (* add r1, r1, #1 *)
  0xe351000c; (* cmp r1, #12 *)
  0x3afffe42; (* blo 0x24b4 <._x25519_invertloop> @ imm = #-0x6f8 *)
  0xe2831090; (* add r1, r3, #144 *)
  0xe4912004; (* ldr r2, [r1], #4 *)
  0xe4913004; (* ldr r3, [r1], #4 *)
  0xe4914004; (* ldr r4, [r1], #4 *)
  0xe4915004; (* ldr r5, [r1], #4 *)
  0xe4916004; (* ldr r6, [r1], #4 *)
  0xe4917004; (* ldr r7, [r1], #4 *)
  0xe4918004; (* ldr r8, [r1], #4 *)
  0xe4919004; (* ldr r9, [r1], #4 *)
  0xe491a004; (* ldr r10, [r1], #4 *)
  0xe5911000; (* ldr r1, [r1] *)
  0xe081b201; (* add r11, r1, r1, lsl #4 *)
  0xe08bb081; (* add r11, r11, r1, lsl #1 *)
  0xe28bb401; (* add r11, r11, #16777216 *)
  0xe1a0bccb; (* asr r11, r11, #25 *)
  0xe08bb002; (* add r11, r11, r2 *)
  0xe1a0bd4b; (* asr r11, r11, #26 *)
  0xe08bb003; (* add r11, r11, r3 *)
  0xe1a0bccb; (* asr r11, r11, #25 *)
  0xe08bb004; (* add r11, r11, r4 *)
  0xe1a0bd4b; (* asr r11, r11, #26 *)
  0xe08bb005; (* add r11, r11, r5 *)
  0xe1a0bccb; (* asr r11, r11, #25 *)
  0xe08bb006; (* add r11, r11, r6 *)
  0xe1a0bd4b; (* asr r11, r11, #26 *)
  0xe08bb007; (* add r11, r11, r7 *)
  0xe1a0bccb; (* asr r11, r11, #25 *)
  0xe08bb008; (* add r11, r11, r8 *)
  0xe1a0bd4b; (* asr r11, r11, #26 *)
  0xe08bb009; (* add r11, r11, r9 *)
  0xe1a0bccb; (* asr r11, r11, #25 *)
  0xe08bb00a; (* add r11, r11, r10 *)
  0xe1a0bd4b; (* asr r11, r11, #26 *)
  0xe08bb001; (* add r11, r11, r1 *)
  0xe1a0bccb; (* asr r11, r11, #25 *)
  0xe082200b; (* add r2, r2, r11 *)
  0xe082208b; (* add r2, r2, r11, lsl #1 *)
  0xe082220b; (* add r2, r2, r11, lsl #4 *)
  0xe1a0bd42; (* asr r11, r2, #26 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe0422d0b; (* sub r2, r2, r11, lsl #26 *)
  0xe1a0bcc3; (* asr r11, r3, #25 *)
  0xe084400b; (* add r4, r4, r11 *)
  0xe0433c8b; (* sub r3, r3, r11, lsl #25 *)
  0xe1a0bd44; (* asr r11, r4, #26 *)
  0xe085500b; (* add r5, r5, r11 *)
  0xe0444d0b; (* sub r4, r4, r11, lsl #26 *)
  0xe1a0bcc5; (* asr r11, r5, #25 *)
  0xe086600b; (* add r6, r6, r11 *)
  0xe0455c8b; (* sub r5, r5, r11, lsl #25 *)
  0xe1a0bd46; (* asr r11, r6, #26 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe0466d0b; (* sub r6, r6, r11, lsl #26 *)
  0xe1a0bcc7; (* asr r11, r7, #25 *)
  0xe088800b; (* add r8, r8, r11 *)
  0xe0477c8b; (* sub r7, r7, r11, lsl #25 *)
  0xe1a0bd48; (* asr r11, r8, #26 *)
  0xe089900b; (* add r9, r9, r11 *)
  0xe0488d0b; (* sub r8, r8, r11, lsl #26 *)
  0xe1a0bcc9; (* asr r11, r9, #25 *)
  0xe08aa00b; (* add r10, r10, r11 *)
  0xe0499c8b; (* sub r9, r9, r11, lsl #25 *)
  0xe1a0bd4a; (* asr r11, r10, #26 *)
  0xe081100b; (* add r1, r1, r11 *)
  0xe04aad0b; (* sub r10, r10, r11, lsl #26 *)
  0xe1a0bcc1; (* asr r11, r1, #25 *)
  0xe0411c8b; (* sub r1, r1, r11, lsl #25 *)
  0xe0822d03; (* add r2, r2, r3, lsl #26 *)
  0xe1a03323; (* lsr r3, r3, #6 *)
  0xe0833984; (* add r3, r3, r4, lsl #19 *)
  0xe1a046a4; (* lsr r4, r4, #13 *)
  0xe0844685; (* add r4, r4, r5, lsl #13 *)
  0xe1a059a5; (* lsr r5, r5, #19 *)
  0xe0855306; (* add r5, r5, r6, lsl #6 *)
  0xe0876c88; (* add r6, r7, r8, lsl #25 *)
  0xe1a073a8; (* lsr r7, r8, #7 *)
  0xe0877989; (* add r7, r7, r9, lsl #19 *)
  0xe1a086a9; (* lsr r8, r9, #13 *)
  0xe088860a; (* add r8, r8, r10, lsl #12 *)
  0xe1a09a2a; (* lsr r9, r10, #20 *)
  0xe0891301; (* add r1, r9, r1, lsl #6 *)
  0xe4802004; (* str r2, [r0], #4 *)
  0xe4803004; (* str r3, [r0], #4 *)
  0xe4804004; (* str r4, [r0], #4 *)
  0xe4805004; (* str r5, [r0], #4 *)
  0xe4806004; (* str r6, [r0], #4 *)
  0xe4807004; (* str r7, [r0], #4 *)
  0xe4808004; (* str r8, [r0], #4 *)
  0xe5801000; (* str r1, [r0] *)
  0xe1cd40d0; (* ldrd r4, r5, [sp] *)
  0xe1cd60d8; (* ldrd r6, r7, [sp, #8] *)
  0xe1cd81d0; (* ldrd r8, r9, [sp, #16] *)
  0xe1cda1d8; (* ldrd r10, r11, [sp, #24] *)
  0xe59dc1e0; (* ldr r12, [sp, #0x1e0] *)
  0xe59de1e4; (* ldr lr, [sp, #0x1e4] *)
  0xe3a00000; (* mov r0, #0 *)
  0xe1a0d00c; (* mov sp, r12 *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe12fff1e  (* bx lr *)
];;

let X25519_NEON_EXEC = AARCH32_MK_EXEC_RULE x25519_neon_mc;;

(* ------------------------------------------------------------------------- *)
(* Stepping with each Q register a join of named lanes.                      *)
(* ------------------------------------------------------------------------- *)

let X25519_SPLIT128 = prove
 (`!x:int128. x = word_join (word_subword x (64,64):int64) (word_subword x (0,64):int64)`,
  CONV_TAC WORD_BLAST);;

let X25519_SPLIT64 = prove
 (`!x:int64. x = word_join (word_subword x (32,32):int32) (word_subword x (0,32):int32)`,
  CONV_TAC WORD_BLAST);;

let X25519_STRUCT_RULES = prove
 (`(!x:int64. word_reversefields 32 x =
              word_join (word_subword x (0,32):int32) (word_subword x (32,32):int32)) /\
   (!x:int64. word_join (word_subword x (32,32):int32) (word_subword x (0,32):int32) = x) /\
   (!x:int128. word_join (word_subword x (64,64):int64) (word_subword x (0,64):int64) = x) /\
   (!x:int64. word_shl x 0 = x) /\ (!x:int32. word_shl x 0 = x) /\
   (!x:int64. word_add (word 0) x = x) /\ (!x:int64. word_add x (word 0) = x) /\
   (!x:int32. word_add (word 0) x = x) /\ (!x:int32. word_add x (word 0) = x) /\
   (!x:int64. word_and x (word 0) = word 0) /\ (!x:int64. word_and (word 0) x = word 0) /\
   (!x:int32. word_and x (word 0) = word 0) /\ (!x:int32. word_and (word 0) x = word 0) /\
   (!x:int64. word_and x (word 18446744073709551615) = x) /\
   (!x:int32. word_and x (word 4294967295) = x) /\
   (!x:int64. word_xor x (word 0) = x) /\ (!x:int64. word_xor (word 0) x = x) /\
   (!x y:int64. word_xor x (word_xor x y) = y) /\
   (!x y:int64. word_xor y (word_xor x y) = x)`,
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let X25519_SUBWORD_BITWISE = CONJ WORD_SUBWORD_AND (CONJ WORD_SUBWORD_OR WORD_SUBWORD_XOR);;

let X25519_XNORM_CONV =
  TOP_DEPTH_CONV
   (WORD_SIMPLE_SUBWORD_CONV ORELSEC WORD_RED_CONV ORELSEC
    GEN_REWRITE_CONV I (CONJUNCTS X25519_STRUCT_RULES @ CONJUNCTS X25519_SUBWORD_BITWISE));;

let x25519_arith_ops =
  ["word_add"; "word_sub"; "word_mul"; "word_shl"; "word_ishr"; "word_ushr";
   "word_and"; "word_or"; "word_xor"; "word_not"; "word_neg"; "word_sx"; "word_zx"];;

let x25519_is_arith tm =
  try mem (fst(dest_const(fst(strip_comb tm)))) x25519_arith_ops
  with Failure _ -> false;;

let x25519_is_join tm =
  match tm with Comb(Comb(Const("word_join",_),_),_) -> true | _ -> false;;

let x25519_is_lane_atom tm =
  is_var tm || is_const tm ||
  (match tm with
     Comb(Const("word",_),n) -> is_numeral n
   | Comb(Comb(Const("word_subword",_),v),_) -> is_var v
   | _ -> false);;

(* Rewrites a 128-bit value into a join of 64-bit lanes, each an atom, an
   arithmetic operation, or a join of 32-bit pieces. *)
let rec X25519_LANE_CONV ty tm =
  if x25519_is_lane_atom tm || (x25519_is_arith tm && ty <> `:int128`) then REFL tm
  else if x25519_is_join tm then BINOP_CONV (fun t -> X25519_LANE_CONV (type_of t) t) tm
  else if ty = `:int128` then
    (REWR_CONV X25519_SPLIT128 THENC BINOP_CONV X25519_XNORM_CONV THENC
     BINOP_CONV (fun t -> X25519_LANE_CONV (type_of t) t)) tm
  else if ty = `:int64` then
    (REWR_CONV X25519_SPLIT64 THENC BINOP_CONV X25519_XNORM_CONV THENC
     BINOP_CONV (fun t -> if x25519_is_lane_atom t || x25519_is_arith t then REFL t
                          else failwith ("X25519_LANE_CONV: "^string_of_term t))) tm
  else failwith ("X25519_LANE_CONV: "^string_of_term tm);;

let rec x25519_lanes_to_abbrev tm acc =
  if x25519_is_join tm then x25519_lanes_to_abbrev (lhand tm) (x25519_lanes_to_abbrev (rand tm) acc)
  else if x25519_is_arith tm && not (mem tm acc) then tm::acc else acc;;

let x25519_isq_th th =
  try (match lhand(concl th) with
         Comb(Comb(Const("read",_),Const(n,_)),_) ->
           String.length n >= 2 && String.sub n 0 1 = "Q"
       | _ -> false)
  with Failure _ -> false;;

let x25519_x_counter = ref 0;;

let X25519_XABBREV_TAC : tactic =
  fun (asl,w as gl) ->
    let qths = filter (fun (_,th) -> x25519_isq_th th) asl in
    let tms = itlist (fun (_,th) acc -> x25519_lanes_to_abbrev (rand(concl th)) acc) qths [] in
    let mk tm =
      incr x25519_x_counter;
      ABBREV_TAC (mk_eq(mk_var("x"^string_of_int !x25519_x_counter,type_of tm),tm)) in
    MAP_EVERY mk (rev tms) gl;;

let X25519_XNORM_TAC =
  RULE_ASSUM_TAC(fun th -> if x25519_isq_th th then
     CONV_RULE(RAND_CONV(X25519_XNORM_CONV THENC X25519_LANE_CONV `:int128`)) th else th) THEN
  X25519_XABBREV_TAC;;

let X25519_XSTEPS_TAC execth ns =
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC execth [n] THEN X25519_XNORM_TAC) ns;;

(* Stepping without naming lanes, for code whose lanes cancel, such as a
   conditional swap's. *)
let X25519_XSTEPS_PLAIN_TAC execth ns =
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC execth [n] THEN
    RULE_ASSUM_TAC(fun th -> if x25519_isq_th th then
      CONV_RULE(RAND_CONV(X25519_XNORM_CONV THENC X25519_LANE_CONV `:int128`)) th else th)) ns;;

(* ------------------------------------------------------------------------- *)
(* Signed lane arithmetic without overflow.                                  *)
(* ------------------------------------------------------------------------- *)

let X25519_IVAL_FROM_CONG = prove
 (`!(x:N word) y.
     --(&2 pow (dimindex(:N) - 1)) <= y /\ y < &2 pow (dimindex(:N) - 1) /\
     (ival x == y) (mod (&2 pow dimindex(:N)))
     ==> ival x = y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
  EXISTS_TAC `(&2:int) pow dimindex(:N)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `x:N word` IVAL_BOUND) THEN
  SUBGOAL_THEN `(&2:int) pow dimindex(:N) = &2 * &2 pow (dimindex(:N) - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 INT_POW)] THEN AP_TERM_TAC THEN
    MP_TAC(ISPEC `(:N)` DIMINDEX_GE_1) THEN ARITH_TAC;
    ASM_INT_ARITH_TAC]);;

let x25519_dim_conv = DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV;;

let X25519_IVAL_ADD_64 = prove
 (`!(a:int64) b la ha lb hb.
     la <= ival a /\ ival a <= ha /\ lb <= ival b /\ ival b <= hb /\
     --(&2 pow 63) <= la + lb /\ ha + hb < &2 pow 63
     ==> ival(word_add a b) = ival a + ival b /\
         la + lb <= ival(word_add a b) /\ ival(word_add a b) <= ha + hb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ival(word_add a b:int64) = ival a + ival b` (fun th -> REWRITE_TAC[th] THEN ASM_INT_ARITH_TAC) THEN
  MATCH_MP_TAC X25519_IVAL_FROM_CONG THEN REWRITE_TAC[ICONG_WORD_ADD] THEN
  CONV_TAC x25519_dim_conv THEN ASM_INT_ARITH_TAC);;

let X25519_IVAL_SUB_64 = prove
 (`!(a:int64) b la ha lb hb.
     la <= ival a /\ ival a <= ha /\ lb <= ival b /\ ival b <= hb /\
     --(&2 pow 63) <= la - hb /\ ha - lb < &2 pow 63
     ==> ival(word_sub a b) = ival a - ival b /\
         la - hb <= ival(word_sub a b) /\ ival(word_sub a b) <= ha - lb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ival(word_sub a b:int64) = ival a - ival b` (fun th -> REWRITE_TAC[th] THEN ASM_INT_ARITH_TAC) THEN
  MATCH_MP_TAC X25519_IVAL_FROM_CONG THEN REWRITE_TAC[ICONG_WORD_SUB] THEN
  CONV_TAC x25519_dim_conv THEN ASM_INT_ARITH_TAC);;

let X25519_IVAL_ADD_32 = prove
 (`!(a:int32) b la ha lb hb.
     la <= ival a /\ ival a <= ha /\ lb <= ival b /\ ival b <= hb /\
     --(&2 pow 31) <= la + lb /\ ha + hb < &2 pow 31
     ==> ival(word_add a b) = ival a + ival b /\
         la + lb <= ival(word_add a b) /\ ival(word_add a b) <= ha + hb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ival(word_add a b:int32) = ival a + ival b` (fun th -> REWRITE_TAC[th] THEN ASM_INT_ARITH_TAC) THEN
  MATCH_MP_TAC X25519_IVAL_FROM_CONG THEN REWRITE_TAC[ICONG_WORD_ADD] THEN
  CONV_TAC x25519_dim_conv THEN ASM_INT_ARITH_TAC);;

let X25519_IVAL_SUB_32 = prove
 (`!(a:int32) b la ha lb hb.
     la <= ival a /\ ival a <= ha /\ lb <= ival b /\ ival b <= hb /\
     --(&2 pow 31) <= la - hb /\ ha - lb < &2 pow 31
     ==> ival(word_sub a b) = ival a - ival b /\
         la - hb <= ival(word_sub a b) /\ ival(word_sub a b) <= ha - lb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ival(word_sub a b:int32) = ival a - ival b` (fun th -> REWRITE_TAC[th] THEN ASM_INT_ARITH_TAC) THEN
  MATCH_MP_TAC X25519_IVAL_FROM_CONG THEN REWRITE_TAC[ICONG_WORD_SUB] THEN
  CONV_TAC x25519_dim_conv THEN ASM_INT_ARITH_TAC);;

let X25519_INT_MUL_MCCORMICK = prove
 (`!x y la ha lb hb:int.
     la <= x /\ x <= ha /\ lb <= y /\ y <= hb
     ==> la * y + lb * x - la * lb <= x * y /\ ha * y + hb * x - ha * hb <= x * y /\
         x * y <= hb * x + la * y - la * hb /\ x * y <= ha * y + lb * x - ha * lb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x - la:int`; `y - lb:int`] INT_LE_MUL) THEN
  MP_TAC(SPECL [`ha - x:int`; `hb - y:int`] INT_LE_MUL) THEN
  MP_TAC(SPECL [`x - la:int`; `hb - y:int`] INT_LE_MUL) THEN
  MP_TAC(SPECL [`ha - x:int`; `y - lb:int`] INT_LE_MUL) THEN
  ASM_REWRITE_TAC[INT_SUB_LE] THEN INT_ARITH_TAC);;

(* The interval of a product, for numeral bounds lo and hi that the four
   corner products respect. *)
let X25519_INT_MUL_INTERVAL_RULE (bx:thm) (by:thm) (lo:term) (hi:term) =
  let th = MATCH_MP X25519_INT_MUL_MCCORMICK (end_itlist CONJ (CONJUNCTS bx @ CONJUNCTS by)) in
  let x = rand(lhand(concl bx)) and y = rand(lhand(concl by)) in
  let p = mk_binop `( * ):int->int->int` x y in
  let goal = mk_conj(mk_binop `(<=):int->int->bool` lo p, mk_binop `(<=):int->int->bool` p hi) in
  let imp = prove(itlist (curry mk_imp) [concl th; concl bx; concl by] goal, INT_ARITH_TAC) in
  MP (MP (MP imp th) bx) by;;

let X25519_IVAL_MUL_SX = prove
 (`!(a:int32) (b:int32).
     ival(word_mul (word_sx a:int64) (word_sx b)) = ival a * ival b`,
  let bound_tac =
    MP_TAC(CONV_RULE x25519_dim_conv (ISPEC `a:int32` IVAL_BOUND)) THEN
    MP_TAC(CONV_RULE x25519_dim_conv (ISPEC `b:int32` IVAL_BOUND)) THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`ival(a:int32)`; `ival(b:int32)`; `--((&2:int) pow 31)`; `(&2:int) pow 31`;
                  `--((&2:int) pow 31)`; `(&2:int) pow 31`] X25519_INT_MUL_MCCORMICK) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN ASM_INT_ARITH_TAC in
  REPEAT GEN_TAC THEN MATCH_MP_TAC X25519_IVAL_FROM_CONG THEN
  CONV_TAC x25519_dim_conv THEN REPEAT CONJ_TAC THENL
   [bound_tac; bound_tac;
    MP_TAC(ISPECL [`word_sx (a:int32):int64`; `word_sx (b:int32):int64`] ICONG_WORD_MUL) THEN
    SIMP_TAC[IVAL_WORD_SX; DIMINDEX_32; DIMINDEX_64; ARITH]]);;

let X25519_IVAL_SHL_64 = prove
 (`!(a:int64) k la ha.
     la <= ival a /\ ival a <= ha /\
     --(&2 pow 63) <= &2 pow k * la /\ &2 pow k * ha < &2 pow 63
     ==> ival(word_shl a k) = &2 pow k * ival a /\
         &2 pow k * la <= ival(word_shl a k) /\ ival(word_shl a k) <= &2 pow k * ha`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 pow k * la <= &2 pow k * ival(a:int64) /\ &2 pow k * ival a <= &2 pow k * ha`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN
    ASM_SIMP_TAC[INT_POW_LE; INT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ival(word_shl a k:int64) = &2 pow k * ival a`
   (fun th -> REWRITE_TAC[th] THEN ASM_INT_ARITH_TAC) THEN
  MATCH_MP_TAC X25519_IVAL_FROM_CONG THEN REWRITE_TAC[ICONG_WORD_SHL] THEN
  CONV_TAC x25519_dim_conv THEN ASM_INT_ARITH_TAC);;

let X25519_IVAL_SHL_32 = prove
 (`!(a:int32) k la ha.
     la <= ival a /\ ival a <= ha /\
     --(&2 pow 31) <= &2 pow k * la /\ &2 pow k * ha < &2 pow 31
     ==> ival(word_shl a k) = &2 pow k * ival a /\
         &2 pow k * la <= ival(word_shl a k) /\ ival(word_shl a k) <= &2 pow k * ha`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 pow k * la <= &2 pow k * ival(a:int32) /\ &2 pow k * ival a <= &2 pow k * ha`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN
    ASM_SIMP_TAC[INT_POW_LE; INT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ival(word_shl a k:int32) = &2 pow k * ival a`
   (fun th -> REWRITE_TAC[th] THEN ASM_INT_ARITH_TAC) THEN
  MATCH_MP_TAC X25519_IVAL_FROM_CONG THEN REWRITE_TAC[ICONG_WORD_SHL] THEN
  CONV_TAC x25519_dim_conv THEN ASM_INT_ARITH_TAC);;

(* A 32-bit lane times a small positive constant. *)
let X25519_IVAL_WORD_SMALL_32 = prove
 (`!n. n < 2 EXP 31 ==> ival(word n:int32) = &n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X25519_IVAL_FROM_CONG THEN
  REWRITE_TAC[IVAL_WORD_CONG] THEN CONV_TAC x25519_dim_conv THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LT; INT_ARITH `--(&a:int) <= &b`] THEN
  ASM_REWRITE_TAC[]);;

let X25519_IVAL_MULC_32 = prove
 (`!(a:int32) n la ha.
     n < 2 EXP 31 /\ la <= ival a /\ ival a <= ha /\
     --(&2 pow 31) <= &n * la /\ &n * ha < &2 pow 31
     ==> ival(word_mul a (word n)) = &n * ival a /\
         &n * la <= ival(word_mul a (word n)) /\ ival(word_mul a (word n)) <= &n * ha`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&n * la <= &n * ival(a:int32) /\ &n * ival a <= &n * ha`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ival(word_mul a (word n):int32) = &n * ival a`
   (fun th -> REWRITE_TAC[th] THEN ASM_INT_ARITH_TAC) THEN
  MATCH_MP_TAC X25519_IVAL_FROM_CONG THEN CONV_TAC x25519_dim_conv THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(CONV_RULE x25519_dim_conv (ISPECL [`a:int32`; `word n:int32`] ICONG_WORD_MUL)) THEN
  ASM_SIMP_TAC[X25519_IVAL_WORD_SMALL_32; INT_MUL_SYM]);;

let X25519_IVAL_LOW32 = prove
 (`!(v:int64). --(&2 pow 31) <= ival v /\ ival v < &2 pow 31
               ==> ival(word_subword v (0,32):int32) = ival v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X25519_IVAL_FROM_CONG THEN
  CONV_TAC x25519_dim_conv THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(CONV_RULE x25519_dim_conv (ISPEC `word_subword (v:int64) (0,32):int32` IVAL_VAL_CONG)) THEN
  MP_TAC(CONV_RULE x25519_dim_conv (ISPEC `v:int64` IVAL_VAL_CONG)) THEN
  REWRITE_TAC[VAL_WORD_SUBWORD] THEN CONV_TAC x25519_dim_conv THEN
  REWRITE_TAC[EXP; DIV_1; GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN `(&2:int) pow 64 = &4294967296 * &4294967296 /\ (&2:int) pow 32 = &4294967296`
   (CONJUNCTS_THEN SUBST1_TAC) THENL [INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_CONG_RREM] THEN
  SPEC_TAC(`&(val(v:int64)):int`,`y:int`) THEN SPEC_TAC(`ival(v:int64)`,`a:int`) THEN
  SPEC_TAC(`ival(word_subword (v:int64) (0,32):int32)`,`b:int`) THEN
  SPEC_TAC(`&4294967296:int`,`m:int`) THEN CONV_TAC INTEGER_RULE);;

(* The high-bit masks the carries take: t AND NOT(2^k - 1) is 2^k * floor(t / 2^k). *)
let X25519_IVAL_AND_MASK_RULE k =
  let kt = mk_small_numeral k in
  let pk = Num.power_num (Num.num_of_int 2) (Num.num_of_int k) in
  let qlo = Num.minus_num (Num.power_num (Num.num_of_int 2) (Num.num_of_int (63 - k))) in
  let mask = Num.sub_num (Num.power_num (Num.num_of_int 2) (Num.num_of_int 64)) pk in
  let shl_th = prove
   (vsubst [kt,`k:num`]
     `!t:int64. ival(word_shl (word_ishr t k) k) = &2 pow k * ival(word_ishr t k)`,
    GEN_TAC THEN MATCH_MP_TAC X25519_IVAL_FROM_CONG THEN REWRITE_TAC[ICONG_WORD_SHL] THEN
    CONV_TAC x25519_dim_conv THEN REWRITE_TAC[IVAL_WORD_ISHR] THEN
    MP_TAC(CONV_RULE x25519_dim_conv (ISPEC `t:int64` IVAL_BOUND)) THEN
    MP_TAC(SPECL [`ival(t:int64)`; vsubst [kt,`k:num`] `(&2:int) pow k`] INT_DIVISION) THEN
    REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN CONV_TAC INT_REDUCE_CONV THEN
    SPEC_TAC(mk_comb(mk_comb(`(div):int->int->int`,`ival(t:int64)`),mk_intconst pk),`q:int`) THEN
    SPEC_TAC(`ival(t:int64)`,`x:int`) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN (mk_binop `(<=):int->int->bool` (mk_intconst qlo) `q:int`) MP_TAC THENL
     [ASM_CASES_TAC (mk_binop `(<=):int->int->bool` (mk_intconst qlo) `q:int`) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN (mk_binop `(<=):int->int->bool` `q:int`
                     (mk_intconst (Num.sub_num qlo (Num.num_of_int 1)))) MP_TAC THENL
       [ASM_INT_ARITH_TAC; ALL_TAC] THEN
      ASM_INT_ARITH_TAC;
      ASM_INT_ARITH_TAC]) in
  let eq = prove
   (vsubst [kt,`k:num`; mk_numeral mask,`m:num`]
     `!t:int64. word_and t (word m) = word_shl (word_ishr t k) k`,
    CONV_TAC WORD_BLAST) in
  GEN_ALL(REWRITE_RULE[GSYM eq] (SPEC_ALL shl_th));;

let X25519_IVAL_AND_MASK_26 = X25519_IVAL_AND_MASK_RULE 26;;
let X25519_IVAL_AND_MASK_25 = X25519_IVAL_AND_MASK_RULE 25;;

(* ------------------------------------------------------------------------- *)
(* Lifting the named lanes to integers, with interval bounds.                *)
(* ------------------------------------------------------------------------- *)

let x25519_int_le_tm = `(<=):int->int->bool`;;
let x25519_int_tm n = mk_intconst n;;
let x25519_num2 = Num.num_of_int 2;;
let x25519_pow2 k = Num.power_num x25519_num2 (Num.num_of_int k);;

(* prove for goals whose proofs use theorems that carry the goal's assumptions. *)
let x25519_prove_h (ths:thm list) goal tac =
  let hs = itlist (fun th acc -> union (hyp th) acc) ths [] in
  TAC_PROOF((map (fun h -> ("",ASSUME h)) hs, goal), tac);;

let x25519_mk_ival t = mk_icomb(`ival:N word->int`, t);;

(* |- lo <= x /\ x <= hi for numerals lo, hi: the interval and the theorem. *)
type x25519_bound = { blo : Num.num; bhi : Num.num; bth : thm };;

let x25519_dest_bound th =
  let l,r = dest_conj(concl th) in
  dest_intconst(lhand l), dest_intconst(rand r);;

let x25519_mk_bound th = let lo,hi = x25519_dest_bound th in {blo=lo; bhi=hi; bth=th};;

let x25519_floor_div a b = (* b > 0 *)
  let q = Num.quo_num a b in q;;  (* Num.quo_num is floor division for b > 0 *)

(* The interval of x div 2^k. *)
let X25519_DIV_BOUND_RULE (b:x25519_bound) k =
  let x = rand(lhand(concl b.bth)) in
  let pk = x25519_pow2 k in
  let qlo = x25519_floor_div b.blo pk and qhi = x25519_floor_div b.bhi pk in
  let q = mk_comb(mk_comb(`(div):int->int->int`,x),mk_comb(mk_comb(`(pow):int->num->int`,`&2:int`),mk_small_numeral k)) in
  let goal = mk_conj(mk_binop x25519_int_le_tm (x25519_int_tm qlo) q, mk_binop x25519_int_le_tm q (x25519_int_tm qhi)) in
  let dth = SPECL [x; mk_comb(mk_comb(`(pow):int->num->int`,`&2:int`),mk_small_numeral k)] INT_DIVISION in
  let th = prove(mk_imp(concl b.bth, goal),
    MP_TAC dth THEN REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN CONV_TAC INT_REDUCE_CONV THEN
    SPEC_TAC(mk_comb(mk_comb(`(div):int->int->int`,x),x25519_int_tm pk),`q:int`) THEN
    SPEC_TAC(x,`x:int`) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_CASES_TAC (mk_binop x25519_int_le_tm (x25519_int_tm qlo) `q:int`) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN (mk_binop x25519_int_le_tm `q:int` (x25519_int_tm (Num.sub_num qlo (Num.num_of_int 1)))) MP_TAC THENL
       [ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC];
      ASM_CASES_TAC (mk_binop x25519_int_le_tm `q:int` (x25519_int_tm qhi)) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN (mk_binop x25519_int_le_tm (x25519_int_tm (Num.add_num qhi (Num.num_of_int 1))) `q:int`) MP_TAC THENL
       [ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]]) in
  x25519_mk_bound(MP th b.bth);;

(* Instantiates a lemma `!a b la ha lb hb. P ==> Q` with the operands' bounds
   and proves its numeral side conditions. *)
let X25519_BOUNDED_RULE lemma (args:term list) (bounds:thm list) =
  let th = SPECL args lemma in
  let ants = lhand(concl th) in
  let bconj = map concl (itlist (fun b acc -> CONJUNCTS b @ acc) bounds []) in
  let prove_conj t =
    if mem t bconj then
      find (fun th -> concl th = t) (itlist (fun b acc -> CONJUNCTS b @ acc) bounds [])
    else EQT_ELIM((REWRITE_CONV[] THENC INT_REDUCE_CONV THENC NUM_REDUCE_CONV) t) in
  MP th (end_itlist CONJ (map prove_conj (conjuncts ants)));;

(* State of a lifting run. *)
let x25519_lift_defs : (term, thm) Hashtbl.t = Hashtbl.create 1000;;   (* x |- e = x *)
let x25519_lift_base : (term, x25519_bound) Hashtbl.t = Hashtbl.create 100;;  (* atom bounds *)
let x25519_lift_bound : (term, x25519_bound) Hashtbl.t = Hashtbl.create 1000;;
let x25519_lift_eq : (term, thm) Hashtbl.t = Hashtbl.create 1000;;     (* |- ival t = E *)
let x25519_lift_atoms : (term, unit) Hashtbl.t = Hashtbl.create 100;;  (* terms kept opaque *)
let x25519_lift_names : (term, term) Hashtbl.t = Hashtbl.create 1000;;  (* e |-> x for e = x *)

let x25519_lift_reset asl =
  Hashtbl.reset x25519_lift_defs; Hashtbl.reset x25519_lift_base; Hashtbl.reset x25519_lift_bound;
  Hashtbl.reset x25519_lift_eq; Hashtbl.reset x25519_lift_atoms; Hashtbl.reset x25519_lift_names;
  let lows = Hashtbl.create 50 and highs = Hashtbl.create 50 in
  let is_ival x = is_comb x && is_const(rator x) && fst(dest_const(rator x)) = "ival" in
  List.iter (fun (_,th) ->
    let c = concl th in
    if is_eq c && is_var(rand c) && not(is_var(lhand c)) then
      (Hashtbl.replace x25519_lift_defs (rand c) th; Hashtbl.replace x25519_lift_names (lhand c) (rand c))
    else if is_binop x25519_int_le_tm c then
      (let l,r = dest_binop x25519_int_le_tm c in
       if is_intconst l && is_ival r then Hashtbl.replace lows (rand r) th
       else if is_intconst r && is_ival l then Hashtbl.replace highs (rand l) th)) asl;
  Hashtbl.iter (fun t lth ->
    try let hth = Hashtbl.find highs t in
        Hashtbl.replace x25519_lift_base t (x25519_mk_bound(CONJ lth hth))
    with Not_found -> ()) lows;;

let x25519_ival_word_conv t = (WORD_RED_CONV THENC INT_REDUCE_CONV) (x25519_mk_ival t);;

let x25519_mask_lemma m =
  if m = Num.num_of_string "18446744073642442752" then Some (X25519_IVAL_AND_MASK_26, 26)
  else if m = Num.num_of_string "18446744073675997184" then Some (X25519_IVAL_AND_MASK_25, 25)
  else None;;

let rec x25519_lift (t:term) : x25519_bound =
  try Hashtbl.find x25519_lift_bound t with Not_found ->
  let b = x25519_lift_raw t in Hashtbl.replace x25519_lift_bound t b; b

and x25519_lift_raw t =
  if Hashtbl.mem x25519_lift_base t then Hashtbl.find x25519_lift_base t else
  match t with
    Comb(Const("word",_),n) when is_numeral n ->
      let th = x25519_ival_word_conv t in
      let v = dest_intconst(rand(concl th)) in
      Hashtbl.replace x25519_lift_atoms t ();
      Hashtbl.replace x25519_lift_eq t th;
      x25519_mk_bound(prove(mk_conj(mk_binop x25519_int_le_tm (x25519_int_tm v) (x25519_mk_ival t), mk_binop x25519_int_le_tm (x25519_mk_ival t) (x25519_int_tm v)),
                     REWRITE_TAC[th] THEN INT_ARITH_TAC))
  | Var(_,_) when Hashtbl.mem x25519_lift_defs t ->
      let dth = Hashtbl.find x25519_lift_defs t in   (* e = t *)
      let e = lhand(concl dth) in
      let b = x25519_lift e in
      let rw = GEN_REWRITE_RULE (ONCE_DEPTH_CONV) [dth] in
      (try Hashtbl.replace x25519_lift_eq t (rw (Hashtbl.find x25519_lift_eq e)) with Not_found -> ());
      if Hashtbl.mem x25519_lift_atoms e then Hashtbl.replace x25519_lift_atoms t ();
      x25519_mk_bound(rw b.bth)
  | _ -> x25519_lift_op t

and x25519_lift_op t =
  let f,args = strip_comb t in
  let fn = try fst(dest_const f) with Failure _ -> failwith ("x25519_lift: "^string_of_term t) in
  let w64 = type_of t = `:int64` in
  match fn,args with
    "word_add",[a;b] ->
      let ba = x25519_lift a and bb = x25519_lift b in
      let th = X25519_BOUNDED_RULE (if w64 then X25519_IVAL_ADD_64 else X25519_IVAL_ADD_32)
                 [a; b; x25519_int_tm ba.blo; x25519_int_tm ba.bhi; x25519_int_tm bb.blo; x25519_int_tm bb.bhi] [ba.bth; bb.bth] in
      Hashtbl.replace x25519_lift_eq t (CONJUNCT1 th);
      x25519_mk_bound(CONV_RULE INT_REDUCE_CONV (CONJUNCT2 th))
  | "word_sub",[a;b] ->
      let ba = x25519_lift a and bb = x25519_lift b in
      let th = X25519_BOUNDED_RULE (if w64 then X25519_IVAL_SUB_64 else X25519_IVAL_SUB_32)
                 [a; b; x25519_int_tm ba.blo; x25519_int_tm ba.bhi; x25519_int_tm bb.blo; x25519_int_tm bb.bhi] [ba.bth; bb.bth] in
      Hashtbl.replace x25519_lift_eq t (CONJUNCT1 th);
      let naive = x25519_mk_bound(CONV_RULE INT_REDUCE_CONV (CONJUNCT2 th)) in
      (try x25519_remainder_bound t a b (CONJUNCT1 th) with Failure _ | Not_found -> naive)
  | "word_mul",[Comb(Const("word_sx",_),a); Comb(Const("word_sx",_),b)] when w64 ->
      let ba = x25519_lift a and bb = x25519_lift b in
      let eq = SPECL [a;b] X25519_IVAL_MUL_SX in
      Hashtbl.replace x25519_lift_eq t eq;
      let cs = [Num.mult_num ba.blo bb.blo; Num.mult_num ba.blo bb.bhi; Num.mult_num ba.bhi bb.blo; Num.mult_num ba.bhi bb.bhi] in
      let lo = end_itlist Num.min_num cs and hi = end_itlist Num.max_num cs in
      let pth = X25519_INT_MUL_INTERVAL_RULE ba.bth bb.bth (x25519_int_tm lo) (x25519_int_tm hi) in
      x25519_mk_bound(GEN_REWRITE_RULE (ONCE_DEPTH_CONV) [SYM eq] pth)
  | "word_mul",[a; Comb(Const("word",_),n)] when not w64 ->
      let ba = x25519_lift a in
      let th = X25519_BOUNDED_RULE X25519_IVAL_MULC_32 [a; n; x25519_int_tm ba.blo; x25519_int_tm ba.bhi] [ba.bth] in
      Hashtbl.replace x25519_lift_eq t (CONJUNCT1 th);
      x25519_mk_bound(CONV_RULE INT_REDUCE_CONV (CONJUNCT2 th))
  | "word_shl",[a;k] ->
      let ba = x25519_lift a in
      let th = X25519_BOUNDED_RULE (if w64 then X25519_IVAL_SHL_64 else X25519_IVAL_SHL_32) [a; k; x25519_int_tm ba.blo; x25519_int_tm ba.bhi] [ba.bth] in
      Hashtbl.replace x25519_lift_eq t (CONV_RULE (RAND_CONV INT_REDUCE_CONV) (CONJUNCT1 th));
      x25519_mk_bound(CONV_RULE INT_REDUCE_CONV (CONJUNCT2 th))
  | "word_ishr",[a;k] ->
      let ba = x25519_lift a in
      let eq = ISPECL [a;k] IVAL_WORD_ISHR in
      Hashtbl.replace x25519_lift_atoms t ();
      let db = X25519_DIV_BOUND_RULE ba (dest_small_numeral k) in
      x25519_mk_bound(GEN_REWRITE_RULE (ONCE_DEPTH_CONV) [SYM eq] db.bth)
  | "word_and",[a; Comb(Const("word",_),m)] when w64 ->
      (match x25519_mask_lemma (dest_numeral m) with
         Some (lem,k) ->
           let c = mk_comb(mk_comb(`word_ishr:int64->num->int64`,a),mk_small_numeral k) in
           (* The carry, by the name the code gave it if it computed it. *)
           let eq0 = SPEC a lem in
           let eq,ct =
             try let x = Hashtbl.find x25519_lift_names c in
                 GEN_REWRITE_RULE ONCE_DEPTH_CONV [Hashtbl.find x25519_lift_defs x] eq0, x
             with Not_found -> eq0, c in
           let bc = x25519_lift ct in
           Hashtbl.replace x25519_lift_eq t eq;
           let th = X25519_BOUNDED_RULE X25519_IVAL_SHL_64
                      [ct; mk_small_numeral k; x25519_int_tm bc.blo; x25519_int_tm bc.bhi] [bc.bth] in
           let bth = CONV_RULE INT_REDUCE_CONV (CONJUNCT2 th) in
           let lo,hi = x25519_dest_bound bth in
           let goal = mk_conj(mk_binop x25519_int_le_tm (x25519_int_tm lo) (x25519_mk_ival t),
                              mk_binop x25519_int_le_tm (x25519_mk_ival t) (x25519_int_tm hi)) in
           x25519_mk_bound(x25519_prove_h [eq; bth; th] goal
             (REWRITE_TAC[eq] THEN MP_TAC bth THEN REWRITE_TAC[CONJUNCT1 th] THEN
              CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC))
       | None -> failwith ("x25519_lift: mask "^string_of_term t))
  | "word_subword",[v; p] when not w64 && type_of v = `:int64` && p = `0,32` ->
      let bv = x25519_lift v in
      let lem = SPEC v X25519_IVAL_LOW32 in
      let side = x25519_prove_h [bv.bth] (lhand(concl lem)) (MP_TAC bv.bth THEN INT_ARITH_TAC) in
      let th = MP lem side in
      Hashtbl.replace x25519_lift_eq t th;
      x25519_mk_bound(GEN_REWRITE_RULE (ONCE_DEPTH_CONV) [SYM th] bv.bth)
  | "word_sx",[a] ->
      let ba = x25519_lift a in
      let th = SIMP_RULE[DIMINDEX_32; DIMINDEX_64; ARITH] (ISPEC a IVAL_WORD_SX) in
      Hashtbl.replace x25519_lift_eq t th;
      x25519_mk_bound(GEN_REWRITE_RULE (ONCE_DEPTH_CONV) [SYM th] ba.bth)
  | _ -> failwith ("x25519_lift: unhandled "^string_of_term t)

(* x = a - 2^k * c, where c = (a + K) >> k, the carry, and the code forms
   2^k * c as (a + K) AND mask or as c << k: x is (a + K) mod 2^k less K. *)
and x25519_remainder_bound x a b eqx =
  let eqb = Hashtbl.find x25519_lift_eq b in
  let c = rand(rand(rand(concl eqb))) in
  let cdef = try Some(Hashtbl.find x25519_lift_defs c) with Not_found -> None in
  let ce = match cdef with Some th -> lhand(concl th) | None -> c in
  let tt,kk = match ce with
      Comb(Comb(Const("word_ishr",_),tt),kk) -> tt,kk
    | _ -> failwith "not a carry" in
  let k = dest_small_numeral kk in
  let a',kt = dest_binop `word_add:int64->int64->int64`
                (lhand(concl(Hashtbl.find x25519_lift_defs tt))) in
  if a' <> a then failwith "not a remainder" else
  let kb = x25519_lift kt in
  if kb.blo <> kb.bhi then failwith "not a constant" else
  let kv = kb.blo in
  let eqt = Hashtbl.find x25519_lift_eq tt in
  let eqc0 = ISPECL [tt; kk] IVAL_WORD_ISHR in
  let eqc = match cdef with Some th -> GEN_REWRITE_RULE ONCE_DEPTH_CONV [th] eqc0 | None -> eqc0 in
  let pk = mk_comb(mk_comb(`(pow):int->num->int`,`&2:int`),kk) in
  let dth = CONV_RULE (REWRITE_CONV[INT_ABS_POW; INT_ABS_NUM] THENC INT_REDUCE_CONV)
              (SPECL [x25519_mk_ival tt; pk] INT_DIVISION) in
  let lo = Num.minus_num kv
  and hi = Num.sub_num (Num.sub_num (x25519_pow2 k) (Num.num_of_int 1)) kv in
  let goal = mk_conj(mk_binop x25519_int_le_tm (x25519_int_tm lo) (x25519_mk_ival x),
                     mk_binop x25519_int_le_tm (x25519_mk_ival x) (x25519_int_tm hi)) in
  x25519_mk_bound(x25519_prove_h [eqx; eqb; eqt; eqc; dth; kb.bth] goal
   (MP_TAC eqx THEN MP_TAC eqb THEN MP_TAC eqt THEN MP_TAC eqc THEN MP_TAC dth THEN
    MP_TAC kb.bth THEN CONV_TAC INT_REDUCE_CONV THEN
    SPEC_TAC(mk_comb(mk_comb(`(div):int->int->int`,x25519_mk_ival tt),
                     x25519_int_tm (x25519_pow2 k)),`q:int`) THEN
    REPEAT STRIP_TAC THEN ASM_INT_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* The congruence: expand each output to a polynomial in the atoms, divide   *)
(* the difference by p coefficientwise, and check the identity by INT_RING.  *)
(* ------------------------------------------------------------------------- *)

let X25519_CONG_INTRO = prove
 (`!x y n:int. (?q. x = y + n * q) ==> (x == y) (mod n)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE);;

let rec x25519_find_ivals tm acc =
  match tm with
    Comb(Const("ival",_),t) -> if mem t acc then acc else t::acc
  | Comb(f,x) -> x25519_find_ivals f (x25519_find_ivals x acc)
  | Abs(_,b) -> x25519_find_ivals b acc
  | _ -> acc;;

let x25519_expand_ivals tm =
  let ts = x25519_find_ivals tm [] in
  List.iter (fun t -> if not (Hashtbl.mem x25519_lift_base t) then ignore(x25519_lift t)) ts;
  let eqs = Hashtbl.fold (fun _ th acc -> th::acc) x25519_lift_eq [] in
  REWRITE_CONV eqs tm;;

let x25519_p25519_num = Num.sub_num (x25519_pow2 255) (Num.num_of_int 19);;

let x25519_split_monomial m =
  if is_intconst m then dest_intconst m, `&1:int`
  else if is_binop `( * ):int->int->int` m && is_intconst(lhand m) then dest_intconst(lhand m), rand m
  else Num.num_of_int 1, m;;

let x25519_quotient_by_p d =
  let ms = striplist (dest_binop `(+):int->int->int`) d in
  let qs = map (fun m ->
    let c,mon = x25519_split_monomial m in
    let q = Num.quo_num c x25519_p25519_num in
    if not (Num.eq_num (Num.mult_num q x25519_p25519_num) c) then
      failwith ("x25519_quotient_by_p: "^string_of_term m) else
    if Num.eq_num q (Num.num_of_int 0) then None
    else Some (if mon = `&1:int` then x25519_int_tm q else mk_binop `( * ):int->int->int` (x25519_int_tm q) mon)) ms in
  match List.filter_map (fun x -> x) qs with
    [] -> `&0:int`
  | l -> end_itlist (mk_binop `(+):int->int->int`) l;;

let X25519_CONG_TAC : tactic =
  fun (asl,w as gl) ->
    let eth = x25519_expand_ivals w in
    let w' = rand(concl eth) in
    let x = lhand(rator w') and y = rand(rator w') in
    let d = rand(concl(INT_POLY_CONV (mk_binop `(-):int->int->int` x y))) in
    let q = x25519_quotient_by_p d in
    (GEN_REWRITE_TAC I [eth] THEN MATCH_MP_TAC X25519_CONG_INTRO THEN
     EXISTS_TAC q THEN REWRITE_TAC[p_25519] THEN CONV_TAC INT_RING) gl;;

let X25519_BOUND_TAC : tactic =
  fun (asl,w as gl) ->
    let l,r = dest_binop x25519_int_le_tm w in
    let b = x25519_lift (rand(if is_intconst l then r else l)) in
    (MP_TAC b.bth THEN INT_ARITH_TAC) gl;;

(* Proves a conjunction of limb bounds and congruences of the lanes the
   assumptions name. *)
let X25519_LIFT_TAC : tactic =
  fun (asl,w as gl) ->
    x25519_lift_reset asl;
    (REPEAT CONJ_TAC THEN FIRST [X25519_BOUND_TAC; X25519_CONG_TAC]) gl;;

(* ------------------------------------------------------------------------- *)
(* Field elements in memory.                                                 *)
(* ------------------------------------------------------------------------- *)

(* A field element as neon2 keeps it: ten signed 32-bit limbs, two to each
   64-bit word, at radix 2^25.5's exponents. *)
let x25519_neon_fe = new_definition
 `x25519_neon_fe (d0:int64) (d1:int64) (d2:int64) (d3:int64) (d4:int64) =
    ival(word_subword d0 (0,32):int32) + &2 pow 26 * ival(word_subword d0 (32,32):int32) +
    &2 pow 51 * ival(word_subword d1 (0,32):int32) + &2 pow 77 * ival(word_subword d1 (32,32):int32) +
    &2 pow 102 * ival(word_subword d2 (0,32):int32) + &2 pow 128 * ival(word_subword d2 (32,32):int32) +
    &2 pow 153 * ival(word_subword d3 (0,32):int32) + &2 pow 179 * ival(word_subword d3 (32,32):int32) +
    &2 pow 204 * ival(word_subword d4 (0,32):int32) + &2 pow 230 * ival(word_subword d4 (32,32):int32)`;;

(* Each limb within its bound: b0 for the even limbs, of 26 bits, and b1 for
   the odd, of 25. *)
let x25519_neon_bounded = new_definition
 `x25519_neon_bounded (b0:int) (b1:int) (d0:int64) (d1:int64) (d2:int64) (d3:int64) (d4:int64) <=>
    abs(ival(word_subword d0 (0,32):int32)) <= b0 /\ abs(ival(word_subword d0 (32,32):int32)) <= b1 /\
    abs(ival(word_subword d1 (0,32):int32)) <= b0 /\ abs(ival(word_subword d1 (32,32):int32)) <= b1 /\
    abs(ival(word_subword d2 (0,32):int32)) <= b0 /\ abs(ival(word_subword d2 (32,32):int32)) <= b1 /\
    abs(ival(word_subword d3 (0,32):int32)) <= b0 /\ abs(ival(word_subword d3 (32,32):int32)) <= b1 /\
    abs(ival(word_subword d4 (0,32):int32)) <= b0 /\ abs(ival(word_subword d4 (32,32):int32)) <= b1`;;

(* The steps from the PC after a block's first instruction through its last,
   and the lifting of the slots it writes. *)
let X25519_BLOCK_TAC n =
  REWRITE_TAC[fst X25519_NEON_EXEC; x25519_neon_bounded; INT_ABS_BOUNDS] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X25519_XSTEPS_TAC X25519_NEON_EXEC (1--n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC X25519_XNORM_CONV THEN REWRITE_TAC[x25519_neon_fe] THEN
  CONV_TAC X25519_XNORM_CONV THEN X25519_LIFT_TAC;;

(* The statement of a block from PC pc0 to pc1, all of whose slots are at
   numeral offsets from sp: each input slot (offset, name, bounds) holds the
   words name0..name4 with limbs within bounds; each output slot (offset,
   value, bounds) ends with limbs within bounds, congruent to value; consts
   are (offset, numeral) words it reads; regs are the scalar registers it
   writes, and scratch the further bytes. *)
let x25519_block_goal_ext (evars,ehyps,epre) pc0 pc1 inputs outputs consts regs scratch =
  let word off = Printf.sprintf "read (memory :> bytes64 (word_add stackpointer (word %d))) s" off in
  let slot off = String.concat " " (map (fun i -> "(" ^ word (off + 8 * i) ^ ")") (0--4)) in
  let names n = String.concat " " (map (fun i -> n ^ string_of_int i) (0--4)) in
  let bounded (b0,b1) = "x25519_neon_bounded (&" ^ b0 ^ ") (&" ^ b1 ^ ") " in
  let vars = String.concat " " (evars :: map (fun (_,n,_) -> names n) inputs) in
  let pre_bounds = String.concat "" (map (fun (_,n,b) ->
    bounded b ^ names n ^ " /\\ ") inputs) in
  let pre_slots = String.concat "" (map (fun (off,n,_) ->
    String.concat "" (map (fun i -> word (off + 8 * i) ^ " = " ^ n ^ string_of_int i ^ " /\\ ") (0--4))) inputs) in
  let pre_consts = String.concat "" (map (fun (off,v) -> word off ^ " = word " ^ v ^ " /\\ ") consts) ^
                   String.concat "" (map (fun t -> t ^ " /\\ ") epre) in
  let post = String.concat " /\\ " (map (fun (off,v,b) ->
    bounded b ^ slot off ^ " /\\ " ^
    "(x25519_neon_fe " ^ slot off ^ " == " ^ v ^ ") (mod &p_25519)") outputs) in
  let qs = String.concat " /\\ " (map (fun i -> Printf.sprintf "read Q%d s = v%d" i i) (0--15)) in
  let mem = String.concat "; " (map (fun (off,len) ->
    Printf.sprintf "memory :> bytes(word_add stackpointer (word %d),%d)" off len)
    (map (fun (off,_,_) -> (off,40)) outputs @ scratch)) in
  let tm = Printf.sprintf
   "!pc stackpointer %s v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15.
      aligned 32 stackpointer /\\
      nonoverlapping (word pc,0x2094) (stackpointer,736) /\\
      aarch32_nowrap (word pc) 0x2094 /\\ aarch32_nowrap stackpointer 736 /\\
      %s%sT
      ==> ensures aarch32
           (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
                read PC s = word(pc + %d) /\\
                read R3 s = word_add stackpointer (word 32) /\\ read SP s = stackpointer /\\
                %s%s%s)
           (\\s. read PC s = word(pc + %d) /\\ %s)
           (MAYCHANGE [PC; %s] ,,
            MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
            MAYCHANGE [%s] ,, MAYCHANGE [events])"
    vars (String.concat "" (map (fun t -> t ^ " /\\ ") ehyps)) pre_bounds pc0 pre_slots pre_consts qs pc1 post
    (String.concat "; " regs) mem in
  parse_term tm;;

let x25519_block_goal = x25519_block_goal_ext ("",[],[]);;

let x25519_neon_block pc0 pc1 inputs outputs consts regs scratch =
  prove(x25519_block_goal pc0 pc1 inputs outputs consts regs scratch,
        X25519_BLOCK_TAC ((pc1 - pc0) / 4));;

(* The bounds a multiplication takes (x25519_rin) and leaves (x25519_rout).
   A sum or difference of two of the latter is within the former. *)
let x25519_rin = ("71303168","37748736");;
let x25519_rout = ("33554432","16777472");;

(* The constants the prologue stores: 2^25 and 2^24 in each 64-bit lane, and
   19, 19, 38, 38 in the 32-bit lanes. *)
let x25519_c25 = [512,"33554432"; 520,"33554432"];;
let x25519_c24 = [528,"16777216"; 536,"16777216"];;
let x25519_c19 = [544,"81604378643"; 552,"163208757286"];;

(* ------------------------------------------------------------------------- *)
(* The scalar's bits.                                                        *)
(* ------------------------------------------------------------------------- *)

let X25519_BYTE_OF = prove
 (`!a k n s.
     k < 32 /\ read (memory :> bytes(a:int32,32)) s = n
     ==> read (memory :> bytes8 (word_add a (word k))) s = word((n DIV 2 EXP (8 * k)) MOD 256)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(read (memory :> bytes8 (word_add a (word k):int32)) s) = (n DIV 2 EXP (8 * k)) MOD 256`
   (fun th -> REWRITE_TAC[GSYM th; WORD_VAL]) THEN
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP (8 * 1)`; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k < 32 ==> MIN (32 - k) 1 = 1`]);;

let X25519_SCALAR_INDEX = prove
 (`!i. i < 255
       ==> word_ushr (word i:int32) 3 = word(i DIV 8) /\
           word_and (word i:int32) (word 7) = word(i MOD 8)`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[word_ushr; VAL_WORD; DIMINDEX_32] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < 255 ==> i < 2 EXP 32`] THEN CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(ISPECL [`word i:int32`; `3`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < 255 ==> i < 2 EXP 32`] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X25519_BIT_OF = prove
 (`!nn i. ((nn DIV 2 EXP (8 * i DIV 8)) MOD 256 DIV 2 EXP (i MOD 8)) MOD 2 =
          (nn DIV 2 EXP i) MOD 2`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `i MOD 8 < 8` ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `256 = 2 EXP (i MOD 8) * 2 * 2 EXP (7 - i MOD 8)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 EXP); GSYM EXP_ADD] THEN
    SUBGOAL_THEN `i MOD 8 + SUC (7 - i MOD 8) = 8` SUBST1_TAC THENL
     [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD] THEN
  SIMP_TAC[MOD_MOD; MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
  SUBGOAL_THEN `8 * i DIV 8 + i MOD 8 = i` SUBST1_TAC THENL [ARITH_TAC; REFL_TAC]);;

let X25519_BIT_WORD = prove
 (`!nn i. word_and (word_ushr (word_zx (word ((nn DIV 2 EXP (8 * i DIV 8)) MOD 256):byte):int32)
                             (val (word (i MOD 8):int32) MOD 256)) (word 1) =
          word((nn DIV 2 EXP i) MOD 2)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`word_ushr (word_zx (word ((nn DIV 2 EXP (8 * i DIV 8)) MOD 256):byte):int32)
                             (val (word (i MOD 8):int32) MOD 256)`; `1`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 8 = 256`; ARITH_RULE `2 EXP 32 = 4294967296`; MOD_MOD_REFL] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x MOD 256 < 4294967296`;
           ARITH_RULE `i MOD 8 < 4294967296`; ARITH_RULE `i MOD 8 < 256`] THEN
  REWRITE_TAC[X25519_BIT_OF]);;

let X25519_XOR_BIT = prove
 (`!sw x. sw <= 1 ==> word_xor (word sw:int32) (word(x MOD 2)) = word((sw + x) MOD 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(sw + x) MOD 2 = (sw + x MOD 2) MOD 2` SUBST1_TAC THENL
   [CONV_TAC(BINOP_CONV(ONCE_REWRITE_CONV[GSYM MOD_ADD_MOD])) THEN REWRITE_TAC[MOD_MOD_REFL];
    ALL_TAC] THEN
  MP_TAC(ARITH_RULE `x MOD 2 = 0 \/ x MOD 2 = 1`) THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE `sw <= 1 ==> sw = 0 \/ sw = 1`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The ladder, abstractly.                                                    *)
(* ------------------------------------------------------------------------- *)

(* flipladder through DEPROJECT_LADDER_EVEN are s2n-bignum's, from
   arm/proofs/curve25519_x25519.ml, unchanged: the swapping Montgomery
   ladder over curve25519's xz-projective formulas, and its value at the end
   as the x coordinate of the scalar multiple. *)

let flipladder = define
 `flipladder x n 0 = ((&1,&0),(&x rem &p_25519,&1)) /\
  flipladder x n (i + 1) =
        let (x2,z2),(x3,z3) = flipladder x n i in
        montgomery_xzdouble curve25519
          (if ODD(n DIV 2 EXP (255 - (i + 1))) <=> ODD(n DIV 2 EXP (255 - i))
           then (x2,z2) else (x3,z3)),
        montgomery_xzdiffadd curve25519 (&x,&1) (x2,z2) (x3,z3)`;;

let ladder_x2 = define
  `ladder_x2 x n i = FST(FST(flipladder x n (255 - i)))`;;

let ladder_z2 = define
  `ladder_z2 x n i = SND(FST(flipladder x n (255 - i)))`;;

let ladder_x3 = define
  `ladder_x3 x n i = FST(SND(flipladder x n (255 - i)))`;;

let ladder_z3 = define
  `ladder_z3 x n i = SND(SND(flipladder x n (255 - i)))`;;

let deproject = define
 `deproject (x,z) =
   (x * (if p_25519 divides z then 0 else inverse_mod p_25519 z))
   MOD p_25519`;;

let curve25519x_represents = define
 `curve25519x_represents (f:A ring) P n (X,Z) <=>
        P IN group_carrier(montgomery_group (curve25519x f)) /\
        montgomery_xz f (group_pow (montgomery_group (curve25519x f)) P n)
                        (ring_of_int f X,ring_of_int f Z)`;;

let CURVE25519X_REPRESENTS_DOUBLE = prove
 (`!(f:A ring) P n Q.
        field f /\ ring_char f = p_25519 /\
        curve25519x_represents f P n Q
        ==> curve25519x_represents f P (2 * n)
                (montgomery_xzdouble curve25519 Q)`,
  REWRITE_TAC[FORALL_PAIR_THM; curve25519x_represents] THEN
  MAP_EVERY X_GEN_TAC
   [`f:A ring`; `P:(A#A)option`; `n:num`; `X:int`; `Z:int`] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN
  PURE_REWRITE_TAC[curve25519x_represents] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_of_num (f:A ring) A_25519`; `ring_of_num (f:A ring) 1`;
    `P:(A#A)option`; `n:num`; `ring_of_int f X:A,ring_of_int f Z`]
   MONTGOMERY_XZDOUBLE_GROUP) THEN
  ASM_SIMP_TAC[GSYM curve25519x; MONTGOMERY_NONSINGULAR_CURVE25519X] THEN
  REWRITE_TAC[RING_OF_NUM; p_25519; ARITH_EQ] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[montgomery_xzdouble; curve25519x; curve25519] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[RING_OF_INT_REM] THEN
  REWRITE_TAC[GSYM RING_OF_INT_CLAUSES] THEN
  REWRITE_TAC[RING_OF_INT_OF_NUM]);;

let CURVE25519X_REPRESENTS_DIFFADD_LEFT = prove
 (`!(f:A ring) P n X Qm Qn.
        field f /\ ring_char f = p_25519 /\ ~(&p_25519 divides X) /\
        curve25519x_represents f P 1 (X,&1) /\
        curve25519x_represents f P (n + 1) Qm /\
        curve25519x_represents f P n Qn
        ==> curve25519x_represents f P (2 * n + 1)
                (montgomery_xzdiffadd curve25519 (X,&1) Qm Qn)`,
  REWRITE_TAC[FORALL_PAIR_THM; curve25519x_represents] THEN
  MAP_EVERY X_GEN_TAC
   [`f:A ring`; `P:(A#A)option`; `n:num`; `X:int`;
    `Xm:int`; `Zm:int`; `Xn:int`; `Zn:int`] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN
  PURE_REWRITE_TAC[curve25519x_represents] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_of_num (f:A ring) A_25519`; `ring_of_num (f:A ring) 1`;
    `P:(A#A)option`; `n:num`;
    `ring_of_int f X:A,ring_of_int f (&1)`;
    `ring_of_int f Xm:A,ring_of_int f Zm`;
    `ring_of_int f Xn:A,ring_of_int f Zn`]
   MONTGOMERY_XZDIFFADD_GROUP) THEN
  ASM_SIMP_TAC[GSYM curve25519x; MONTGOMERY_NONSINGULAR_CURVE25519X] THEN
  ASM_REWRITE_TAC[RING_OF_NUM; p_25519; ARITH_EQ] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT_EQ_0] THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_MOD; p_25519] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_MESON_TAC[GROUP_POW_1];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC] THEN
  REWRITE_TAC[montgomery_xzdiffadd; curve25519x; curve25519] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[RING_OF_INT_REM] THEN
  REWRITE_TAC[GSYM RING_OF_INT_CLAUSES] THEN
  REWRITE_TAC[RING_OF_INT_OF_NUM]);;

let CURVE25519X_REPRESENTS_DIFFADD_RIGHT = prove
 (`!(f:A ring) P n X Qm Qn.
        field f /\ ring_char f = p_25519 /\ ~(&p_25519 divides X) /\
        curve25519x_represents f P 1 (X,&1) /\
        curve25519x_represents f P n Qm /\
        curve25519x_represents f P (n + 1) Qn
        ==> curve25519x_represents f P (2 * n + 1)
                (montgomery_xzdiffadd curve25519 (X,&1) Qm Qn)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT
   `p /\ q /\ r /\ s /\ t /\ u <=> p /\ q /\ r /\ s /\ u /\ t`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE25519X_REPRESENTS_DIFFADD_LEFT) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[montgomery_xzdiffadd; curve25519] THEN
  REWRITE_TAC[PAIR_EQ; INTEGER_MOD_RING_CLAUSES] THEN CONJ_TAC THEN
  CONV_TAC INT_REM_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  INT_ARITH_TAC);;

let FLIPLADDER_MAIN = prove
 (`!(f:A ring) P x n i.
        field f /\ ring_char f = p_25519 /\ ~(p_25519 divides x) /\
        curve25519x_represents f P 1 (&x,&1) /\ n < 2 EXP 255 /\ i <= 255
        ==> curve25519x_represents f P (n DIV 2 EXP (255 - i))
                ((if ODD(n DIV 2 EXP (255 - i)) then SND else FST)
                 (flipladder x n i)) /\
            curve25519x_represents f P (n DIV 2 EXP (255 - i) + 1)
                ((if ODD(n DIV 2 EXP (255 - i)) then FST else SND)
                 (flipladder x n i))`,
  REWRITE_TAC[num_divides] THEN REPLICATE_TAC 4 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  INDUCT_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[flipladder] THEN
    ASM_SIMP_TAC[SUB_0; DIV_LT; ARITH_ODD; ADD_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve25519x_represents]) THEN
    SIMP_TAC[curve25519x_represents; group_pow] THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_OF_INT_REM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[CURVE25519X_GROUP; GSYM curve25519x_group] THEN
    REWRITE_TAC[montgomery_xz; RING_OF_INT_1; RING_OF_INT_0] THEN
    REWRITE_TAC[RING_0; RING_1] THEN ASM_MESON_TAC[field];
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC]] THEN
  REWRITE_TAC[flipladder; ADD1] THEN
  ASM_SIMP_TAC[ARITH_RULE
     `SUC i <= 255 ==> 255 - i = SUC(255 - (i + 1))`] THEN
  REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] (CONJUNCT2 EXP)] THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN
  ABBREV_TAC `m = n DIV 2 EXP (255 - (i + 1)) DIV 2` THEN
  MP_TAC(SPECL [`n DIV 2 EXP (255 - (i + 1))`; `2`]
   (CONJUNCT1 DIVISION_SIMP)) THEN
  ASM_REWRITE_TAC[MOD_2_CASES; GSYM NOT_ODD; COND_SWAP] THEN
  MAP_EVERY ABBREV_TAC
   [`b <=> ODD m`; `c <=> ODD(n DIV 2 EXP (255 - (i + 1)))`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MAP_EVERY ASM_CASES_TAC [`b:bool`; `c:bool`] THEN
  ASM_REWRITE_TAC[] THEN LET_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `m * 2 = 2 * m`;
              ARITH_RULE `(2 * m + 1) + 1 = 2 * (m + 1)`] THEN
  ASM_MESON_TAC[CURVE25519X_REPRESENTS_DOUBLE;
        CURVE25519X_REPRESENTS_DIFFADD_LEFT;
        CURVE25519X_REPRESENTS_DIFFADD_RIGHT]);;

let FLIPLADDER_DEGENERATE = prove
 (`!x n i xm zm xn zn.
        p_25519 divides x /\ flipladder x n i = (xm,zm),(xn,zn)
        ==> zm = &0 /\ xn = &0`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[num_divides; GSYM INT_REM_EQ_0] THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[flipladder; PAIR_EQ] THENL
   [MESON_TAC[]; REWRITE_TAC[flipladder; ADD1]] THEN
  REPEAT GEN_TAC THEN LET_TAC THEN
  SUBGOAL_THEN `z2:int = &0 /\ x3:int = &0` MP_TAC THENL
   [ASM_MESON_TAC[]; REPLICATE_TAC 2 (POP_ASSUM(K ALL_TAC))] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[montgomery_xzdouble; curve25519; montgomery_xzdouble;
                  PAIR_EQ; montgomery_xzdiffadd; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_SUB_REFL; INT_POW_ZERO;
              ARITH_EQ; INT_REM_ZERO]);;

let DEPROJECT_LADDER_EVEN = prove
 (`!x n x2 z2.
        n < 2 EXP 255 /\ EVEN n /\
        (&x2 == ladder_x2 x n 0) (mod &p_25519) /\
        (&z2 == ladder_z2 x n 0) (mod &p_25519)
        ==> purex25519(n,x) = deproject(x2,z2)`,
  REWRITE_TAC[ladder_x2; ladder_z2; SUB_0] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PUREX25519_UNIQUE_IMP THEN CONJ_TAC THENL
   [REWRITE_TAC[deproject; p_25519] THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:(int#int)ring`; `Q:((int#int)#(int#int))option`] THEN
  STRIP_TAC THEN ASM_CASES_TAC `p_25519 divides x` THENL
   [MP_TAC(ISPECL [`x:num`; `n:num`; `255`] FLIPLADDER_DEGENERATE) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ladder_x2 x n 0`; `ladder_z2 x n 0`;
      `ladder_x3 x n 0`; `ladder_z3 x n 0`]) THEN
    ASM_REWRITE_TAC[ladder_x2; ladder_z2; ladder_x3; ladder_z3] THEN
    ASM_REWRITE_TAC[SUB_0] THEN DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    ASM_REWRITE_TAC[deproject; num_divides; GSYM INT_CONG_0_DIVIDES] THEN
    REWRITE_TAC[MULT_CLAUSES; MOD_0; RING_OF_NUM_0] THEN
    REWRITE_TAC[curve25519x_group; curve25519x] THEN
    MATCH_MP_TAC MONTGOMERY_XMAP_EQ_0_POW THEN
    ASM_REWRITE_TAC[GSYM curve25519x_group; GSYM curve25519x; RING_OF_NUM] THEN
    ASM_SIMP_TAC[MONTGOMERY_NONSINGULAR_CURVE25519X; RING_OF_NUM_EQ_0] THEN
    REWRITE_TAC[p_25519; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:(int#int)ring`; `Q:((int#int)#(int#int))option`;
                 `x:num`; `n:num`; `255`]
         FLIPLADDER_MAIN) THEN
  ASM_REWRITE_TAC[SUB_REFL; EXP; DIV_1; LE_REFL] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[curve25519x_represents; GROUP_POW_1;
      GSYM curve25519x_group; RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[MONTGOMERY_XZ_XMAP; RING_OF_NUM_EQ_0; RING_OF_NUM];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[GSYM NOT_EVEN]] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[curve25519x_represents] THEN
  ONCE_REWRITE_TAC[GSYM RING_OF_INT_REM] THEN
  ASM_REWRITE_TAC[GSYM curve25519x_group] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o
        GEN_REWRITE_RULE I [GSYM INT_REM_EQ])) THEN
  SUBST1_TAC(SYM(ASSUME `ring_char(f:(int#int)ring) = p_25519`)) THEN
  REWRITE_TAC[RING_OF_INT_REM; RING_OF_INT_OF_NUM] THEN
  SPEC_TAC(`group_pow (curve25519x_group(f:(int#int)ring)) Q n`,
           `P:((int#int)#(int#int))option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  GEN_REWRITE_TAC RAND_CONV [FORALL_PAIR_THM] THEN
  ASM_SIMP_TAC[montgomery_xmap; montgomery_xz; deproject;
               RING_OF_NUM_EQ_0; MULT_CLAUSES; MOD_0; RING_OF_NUM_0] THEN
  X_GEN_TAC `y:int#int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBST1_TAC(SYM(ASSUME `ring_char(f:(int#int)ring) = p_25519`)) THEN
  REWRITE_TAC[RING_OF_NUM_MOD; RING_OF_NUM_MUL; ring_div] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_LINV_UNIQUE THEN
  REWRITE_TAC[RING_OF_NUM; GSYM RING_OF_NUM_1] THEN
  ASM_REWRITE_TAC[GSYM RING_OF_NUM_MUL; RING_OF_NUM_EQ] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ] THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P25519]);;

(* The tactics that finish X25519_LADDER_STEP's four cases: unfold the curve
   operations, then pass each congruence through the shared polynomial
   structure from neon2's operands to flipladder's, where the two
   expressions agree as integer polynomials. *)
let X25519_CONGSUB_TAC =
  REPEAT(FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC; MATCH_ACCEPT_TAC INT_CONG_REFL;
    MATCH_MP_TAC INT_CONG_ADD THEN CONJ_TAC;
    MATCH_MP_TAC INT_CONG_SUB THEN CONJ_TAC;
    MATCH_MP_TAC INT_CONG_MUL THEN CONJ_TAC; MATCH_MP_TAC INT_CONG_POW]);;

let X25519_STEP_FINISH_TAC =
  REWRITE_TAC[curve25519; montgomery_xzdouble; montgomery_xzdiffadd] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; A_25519] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_CONG_RREM] THEN
  REPEAT CONJ_TAC THEN
  W(fun (asl,w) ->
    let l = lhand(rator w) in
    let s = mapfilter (fun (_,th) ->
      let c = concl th in
      if can (term_match [] `(x:int == y) (mod &p_25519)`) c
      then (rand(rator c), lhand(rator c)) else fail()) asl in
    MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC (subst s l) THEN
    CONJ_TAC THENL
     [X25519_CONGSUB_TAC;
      MATCH_MP_TAC(INTEGER_RULE `x:int = y ==> (x == y) (mod n)`) THEN
      INT_ARITH_TAC]);;

(* One iteration of neon2's ladder, as integers: from x2, z2, x3, z3
   congruent to flipladder's at bit i + 1 and b the swap flag, the four
   expressions the iteration computes from the swapped values F, FF, G, GG
   are congruent to flipladder's at bit i. *)
let X25519_LADDER_STEP = prove
 (`!x nn i b X2 Z2 X3 Z3 X1 F FF G GG.
     i < 255 /\
     (b = 1 <=> ~(ODD(nn DIV 2 EXP (i + 1)) <=> ODD(nn DIV 2 EXP i))) /\
     (X2 == ladder_x2 x nn (i + 1)) (mod &p_25519) /\
     (Z2 == ladder_z2 x nn (i + 1)) (mod &p_25519) /\
     (X3 == ladder_x3 x nn (i + 1)) (mod &p_25519) /\
     (Z3 == ladder_z3 x nn (i + 1)) (mod &p_25519) /\
     (X1 == &x) (mod &p_25519) /\
     F = (if b = 1 then X3 else X2) /\ FF = (if b = 1 then Z3 else Z2) /\
     G = (if b = 1 then X2 else X3) /\ GG = (if b = 1 then Z2 else Z3)
     ==> ((F + FF) pow 2 * (F - FF) pow 2 == ladder_x2 x nn i)
         (mod &p_25519) /\
         (((F + FF) pow 2 - (F - FF) pow 2) *
          ((F - FF) pow 2 + &121666 * ((F + FF) pow 2 - (F - FF) pow 2)) ==
          ladder_z2 x nn i) (mod &p_25519) /\
         (((G - GG) * (F + FF) + (G + GG) * (F - FF)) pow 2 ==
          ladder_x3 x nn i) (mod &p_25519) /\
         (X1 * ((G - GG) * (F + FF) - (G + GG) * (F - FF)) pow 2 ==
          ladder_z3 x nn i) (mod &p_25519)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl))) THEN
  REWRITE_TAC[ladder_x2; ladder_x3; ladder_z2; ladder_z3] THEN
  SUBGOAL_THEN `255 - i = ((255 - (i + 1)) + 1)` SUBST1_TAC THENL
   [UNDISCH_TAC `i < 255` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[flipladder] THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 255 ==> 255 - (255 - (i + 1) + 1) = i`;
               ARITH_RULE `i < 255 ==> 255 - (255 - (i + 1)) = i + 1`] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `(x:int == y) (mod &p)`) o concl))) THEN
  ASM_REWRITE_TAC[ladder_x2; ladder_z2; ladder_x3; ladder_z3] THEN
  ASM_CASES_TAC `ODD (nn DIV 2 EXP i)` THEN
  ASM_CASES_TAC `ODD (nn DIV 2 EXP (i + 1))` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN X25519_STEP_FINISH_TAC);;

(* deproject's value, with the inverse by Fermat as z^(p - 2). *)
let X25519_DEPROJECT_FERMAT = prove
 (`!x2 z2 r. r < p_25519 /\ (r == x2 * z2 EXP (p_25519 - 2)) (mod p_25519)
             ==> r = deproject(x2,z2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[deproject] THEN
  MP_TAC PRIME_P25519 THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 <= p_25519` ASSUME_TAC THENL
   [REWRITE_TAC[p_25519] THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `r MOD p_25519` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[MOD_LT]; ALL_TAC] THEN
  REWRITE_TAC[GSYM CONG] THEN
  MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `x2 * z2 EXP (p_25519 - 2)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONG_LMUL THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE `p divides x ==> (x == 0) (mod p)`) THEN
    MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[p_25519] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(z2,p_25519)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  MP_TAC(SPECL [`z2:num`; `p_25519`] FERMAT_LITTLE) THEN ASM_SIMP_TAC[PHI_PRIME] THEN
  MP_TAC(SPECL [`p_25519`; `z2:num`] INVERSE_MOD_RMUL) THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p_25519 - 1 = SUC(p_25519 - 2)` SUBST1_TAC THENL
   [REWRITE_TAC[p_25519] THEN ARITH_TAC; REWRITE_TAC[EXP]] THEN
  UNDISCH_TAC `coprime(z2,p_25519)` THEN CONV_TAC NUMBER_RULE);;

(* The routine's result from the ladder's x2 and z2 at its end: their
   quotient, by z2^(p - 2), is RFC 7748's X25519 of the scalar n and the
   point q. *)
let X25519_NEON_RESULT = prove
 (`!n q X2 Z2 r.
     r < p_25519 /\ (&r == X2 * Z2 pow (p_25519 - 2)) (mod &p_25519) /\
     (X2 == ladder_x2 (q MOD 2 EXP 255)
              (2 EXP 254 + n MOD 2 EXP 254 - n MOD 8) 0) (mod &p_25519) /\
     (Z2 == ladder_z2 (q MOD 2 EXP 255)
              (2 EXP 254 + n MOD 2 EXP 254 - n MOD 8) 0) (mod &p_25519)
     ==> r = rfcx25519(n,q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rfcx25519] THEN
  MP_TAC(SPECL [`q MOD 2 EXP 255`; `2 EXP 254 + n MOD 2 EXP 254 - n MOD 8`;
                `num_of_int(X2 rem &p_25519)`; `num_of_int(Z2 rem &p_25519)`]
    DEPROJECT_LADDER_EVEN) THEN
  SUBGOAL_THEN `!x. &(num_of_int(x rem &p_25519)) = x rem &p_25519`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    REWRITE_TAC[INT_REM_POS_EQ; INT_OF_NUM_EQ; p_25519] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_CONG_LREM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[EVEN_ADD; EVEN_SUB; EVEN_EXP; ARITH; EVEN_MOD_EVEN];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC X25519_DEPROJECT_FERMAT THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN `!x. &(num_of_int(x rem &p_25519)) = x rem &p_25519`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    REWRITE_TAC[INT_REM_POS_EQ; INT_OF_NUM_EQ; p_25519] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[INT_REM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The freeze's arithmetic.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The freeze at 0x1f08 is ref10's fe_tobytes: q, carried up the limbs from
   19 h9 + 2^24, is floor(h / p) for limbs within the bounds a
   multiplication leaves, so h - p q is h reduced. *)
let x25519_freeze_q =
  `((h9:int) + (h8 + (h7 + (h6 + (h5 + (h4 + (h3 + (h2 + (h1 + (h0 +
     (&19 * h9 + &2 pow 24) div &2 pow 25) div &2 pow 26) div &2 pow 25)
     div &2 pow 26) div &2 pow 25) div &2 pow 26) div &2 pow 25)
     div &2 pow 26) div &2 pow 25) div &2 pow 26) div &2 pow 25`;;

let x25519_freeze_h =
  `(h0:int) + &2 pow 26 * h1 + &2 pow 51 * h2 + &2 pow 77 * h3 + &2 pow 102 * h4 +
   &2 pow 128 * h5 + &2 pow 153 * h6 + &2 pow 179 * h7 + &2 pow 204 * h8 +
   &2 pow 230 * h9`;;

let x25519_freeze_bounds =
  `abs(h0:int) <= &33554432 /\ abs(h1:int) <= &16777472 /\
   abs(h2:int) <= &33554432 /\ abs(h3:int) <= &16777472 /\
   abs(h4:int) <= &33554432 /\ abs(h5:int) <= &16777472 /\
   abs(h6:int) <= &33554432 /\ abs(h7:int) <= &16777472 /\
   abs(h8:int) <= &33554432 /\ abs(h9:int) <= &16777472`;;

let X25519_DIV_NEST = prove
 (`!a b m n:int. &0 < m ==> (a + b div m) div n = (m * a + b) div (m * n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM INT_DIV_DIV; INT_LT_IMP_LE] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 INT_DIV_MUL_ADD)) THEN ASM_INT_ARITH_TAC);;

let X25519_FREEZE_NEST = prove
 (mk_eq(x25519_freeze_q,
   mk_comb(mk_comb(`(div):int->int->int`,
     mk_binop `(+):int->int->int`
      (mk_binop `(*):int->int->int` `(&2 pow 25):int` x25519_freeze_h)
      `(&19 * h9 + &2 pow 24):int`), `(&2 pow 280):int`)),
  SIMP_TAC[X25519_DIV_NEST; INT_LT_POW2; GSYM INT_POW_ADD; INT_ADD_ASSOC] THEN
  MATCH_MP_TAC(MESON[] `a:int = b /\ c:int = d ==> a div c = b div d`) THEN
  CONJ_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let X25519_FREEZE_QUOTIENT =
  let has v t = mem v (frees t) in
  let using p tac = REPEAT(FIRST_X_ASSUM(MP_TAC o check (p o concl))) THEN tac in
  let hmax = `&28948464883813549656496512130935609137409082286586117750199235463359380848640:int` in
  let r = mk_binop `(-):int->int->int` x25519_freeze_h
            (mk_binop `(*):int->int->int` `&p_25519:int` x25519_freeze_q) in
  prove
   (list_mk_forall(map (fun i -> mk_var("h" ^ string_of_int i,`:int`)) (0--9),
     mk_imp(x25519_freeze_bounds,
       mk_conj(mk_binop `(<=):int->int->bool` `&0:int` r,
               mk_binop `(<):int->int->bool` r `&p_25519:int`))),
    REPEAT GEN_TAC THEN REWRITE_TAC[INT_ABS_BOUNDS] THEN STRIP_TAC THEN
    REWRITE_TAC[X25519_FREEZE_NEST] THEN
    ABBREV_TAC (mk_eq(`H:int`, x25519_freeze_h)) THEN
    MP_TAC(SPECL [`H:int`; `&p_25519:int`] INT_DIVISION) THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
    ANTS_TAC THENL [REWRITE_TAC[p_25519] THEN ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `Q = H div &p_25519` THEN ABBREV_TAC `R = H rem &p_25519` THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (can (find_term (fun t ->
      t = `(div):int->int->int` || t = `(rem):int->int->int`)) o concl))) THEN
    REWRITE_TAC[p_25519; GSYM INT_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[p_25519; GSYM INT_OF_NUM_CLAUSES]) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV INT_POW_CONV)) THEN
    CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN
    (* |h| < p, so q is -1 or 0. *)
    SUBGOAL_THEN (mk_conj(mk_binop `(<=):int->int->bool` (mk_comb(`(--):int->int`,hmax)) `H:int`,
                          mk_binop `(<=):int->int->bool` `H:int` hmax)) STRIP_ASSUME_TAC THENL
     [using (fun t -> not(has `Q:int` t) && not(has `R:int` t)) INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `--(&2) < Q:int /\ Q < &1` MP_TAC THENL
     [using (fun t -> has `H:int` t && not(has `h0:int` t) || has `R:int` t) INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP (prove
     (`--(&2) < Q:int /\ Q < &1 ==> --(&1) <= Q /\ Q <= &0`,
      REWRITE_TAC[INT_LT_DISCRETE] THEN INT_ARITH_TAC))) THEN
    (* The carried quotient is floor(h / p): the remainder it leaves is
       within the divisor. *)
    W(fun (asl,w) ->
      let dv = find_term (fun t -> try fst(strip_comb t) = `(div):int->int->int`
                                   with Failure _ -> false) w in
      let a = rand(rator dv) and d = rand dv in
      SUBGOAL_THEN (mk_eq(dv,`Q:int`)) SUBST1_TAC THENL
       [MATCH_MP_TAC INT_DIV_UNIQ THEN
        EXISTS_TAC (mk_binop `(-):int->int->int` a (mk_binop `(*):int->int->int` `Q:int` d)) THEN
        REWRITE_TAC[INT_ABS_NUM] THEN ASM_INT_ARITH_TAC;
        using (has `R:int`) INT_ARITH_TAC]));;

(* The freeze's result: with q that quotient, its carries c0..c9 leave limbs
   l0..l9 each within its radix, and those limbs' value is h reduced, since
   it differs from h - p q by 2^255 (q - c9) but both lie in [0, 2^255). *)
let x25519_freeze_r =
  `(l0:int) + &2 pow 26 * l1 + &2 pow 51 * l2 + &2 pow 77 * l3 + &2 pow 102 * l4 +
   &2 pow 128 * l5 + &2 pow 153 * l6 + &2 pow 179 * l7 + &2 pow 204 * l8 +
   &2 pow 230 * l9`;;

let X25519_FREEZE_RESULT =
  let iv n i = mk_var(n ^ string_of_int i,`:int`) in
  let widths = [26;25;26;25;26;25;26;25;26;25] in
  let pw k = mk_binop `(pow):int->num->int` `&2:int` (mk_small_numeral k) in
  let add = mk_binop `(+):int->int->int` and sub = mk_binop `(-):int->int->int`
  and mul = mk_binop `(*):int->int->int` and le = mk_binop `(<=):int->int->bool`
  and lt = mk_binop `(<):int->int->bool` in
  let limb i =
    let a = if i = 0 then add (iv "h" 0) (mul `&19:int` `Q:int`) else add (iv "h" i) (iv "c" (i-1)) in
    let k = el i widths in
    [mk_eq(iv "l" i, sub a (mul (pw k) (iv "c" i))); le `&0:int` (iv "l" i); lt (iv "l" i) (pw k)] in
  let vars = map (iv "h") (0--9) @ [`Q:int`] @ map (iv "c") (0--9) @ map (iv "l") (0--9) in
  let hyps = list_mk_conj(x25519_freeze_bounds :: mk_eq(`Q:int`,x25519_freeze_q) ::
                          List.concat (map limb (0--9))) in
  let r = x25519_freeze_r in
  prove
   (list_mk_forall(vars, mk_imp(hyps,
     list_mk_conj[le `&0:int` r; lt r `&p_25519:int`;
                  vsubst [r,`a:int`; x25519_freeze_h,`b:int`] `(a:int == b) (mod &p_25519)`])),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL (map (iv "h") (0--9)) X25519_FREEZE_QUOTIENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> if lhand(concl th) = `Q:int` then REWRITE_TAC[GSYM th] else failwith "") THEN
    STRIP_TAC THEN
    SUBGOAL_THEN (mk_eq(r, sub (add x25519_freeze_h (mul `&19:int` `Q:int`)) (mul (pw 255) `c9:int`)))
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (mk_conj(le `&0:int` r, lt r (pw 255))) STRIP_ASSUME_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> let c = concl th in
        not(is_eq c) && exists (fun i -> vfree_in (iv "l" i) c) (0--9)))) THEN
      CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN INT_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC (mk_eq(`R:int`, r)) THEN ABBREV_TAC (mk_eq(`H:int`, x25519_freeze_h)) THEN
    REWRITE_TAC[p_25519] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_25519]) THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INT_POW_CONV)) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(NUM_RED_CONV ORELSEC INT_POW_CONV))) THEN
    SUBGOAL_THEN `Q:int = c9` SUBST_ALL_TAC THENL
     [SUBGOAL_THEN `--(&1) < Q - c9:int /\ Q - c9 < &1` MP_TAC THENL
       [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> let c = concl th in
          vfree_in `R:int` c || vfree_in `H:int` c) )) THEN
        INT_ARITH_TAC;
        REWRITE_TAC[INT_LT_DISCRETE] THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC;
      REWRITE_TAC[int_congruent] THEN EXISTS_TAC `--c9:int` THEN ASM_INT_ARITH_TAC]);;

(* The freeze's packing of limbs l0..l9, each nonnegative and within its
   radix, into eight 32-bit words: their value is the limbs'. *)
let X25519_IVAL_NONNEG = prove
 (`!x:int32. &0 <= ival x ==> &(val x) = ival x`,
  GEN_TAC THEN REWRITE_TAC[ival; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32; GSYM INT_OF_NUM_LT] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INT_POW_CONV)) THEN INT_ARITH_TAC);;

let X25519_MOD_SPLIT = prove
 (`!a b m. a < 2 EXP m /\ m <= 32
           ==> (a + 2 EXP m * b) MOD 2 EXP 32 = a + 2 EXP m * (b MOD 2 EXP (32 - m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:num`; `2 EXP (32 - m)`] DIVISION) THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  ABBREV_TAC `q = b DIV 2 EXP (32 - m)` THEN ABBREV_TAC `r = b MOD 2 EXP (32 - m)` THEN
  ABBREV_TAC `k = 2 EXP (32 - m)` THEN ABBREV_TAC `j = 2 EXP m` THEN
  SUBGOAL_THEN `2 EXP 32 = j * k` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["j";"k"] THEN REWRITE_TAC[GSYM EXP_ADD] THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q:num` THEN
  CONJ_TAC THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
  TRANS_TAC LTE_TRANS `j * (r + 1)` THEN CONJ_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC;
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let X25519_ADD_MOD_R = prove
 (`!a b n. (a + b MOD n) MOD n = (a + b) MOD n`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_MOD_REFL]);;

let X25519_PACK =
  let ls = map (fun i -> mk_var("l" ^ string_of_int i,`:int32`)) (0--9) in
  let widths = [26;25;26;25;26;25;26;25;26;25] in
  let hyps = list_mk_conj(List.concat (map2 (fun l k ->
    [mk_binop `(<=):int->int->bool` `&0:int` (mk_comb(`ival:int32->int`,l));
     mk_binop `(<):int->int->bool` (mk_comb(`ival:int32->int`,l))
       (mk_binop `(pow):int->num->int` `&2:int` (mk_small_numeral k))]) ls widths)) in
  prove
   (list_mk_forall(ls, mk_imp(hyps,
     `&(val(word_add l0 (word_shl l1 26)) +
        2 EXP 32 * val(word_add (word_ushr l1 6) (word_shl l2 19)) +
        2 EXP 64 * val(word_add (word_ushr l2 13) (word_shl l3 13)) +
        2 EXP 96 * val(word_add (word_ushr l3 19) (word_shl l4 6)) +
        2 EXP 128 * val(word_add l5 (word_shl l6 25)) +
        2 EXP 160 * val(word_add (word_ushr l6 7) (word_shl l7 19)) +
        2 EXP 192 * val(word_add (word_ushr l7 13) (word_shl l8 12)) +
        2 EXP 224 * val(word_add (word_ushr l8 20) (word_shl l9 6))) =
      ival(l0:int32) + &2 pow 26 * ival(l1:int32) + &2 pow 51 * ival(l2:int32) + &2 pow 77 * ival(l3:int32) +
      &2 pow 102 * ival(l4:int32) + &2 pow 128 * ival(l5:int32) + &2 pow 153 * ival(l6:int32) +
      &2 pow 179 * ival(l7:int32) + &2 pow 204 * ival(l8:int32) + &2 pow 230 * ival(l9:int32)`)),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(fun th -> SUBST_ALL_TAC(GSYM(MATCH_MP X25519_IVAL_NONNEG th)))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_POW; INT_OF_NUM_LT]) THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_SHL; VAL_WORD_USHR; DIMINDEX_32; X25519_ADD_MOD_R] THEN
    W(fun (asl,w) ->
      let ts = find_terms (fun t -> try let x,n = dest_binop `MOD` t in
                 n = `2 EXP 32` && is_binop `(+):num->num->num` x with Failure _ -> false) w in
      MAP_EVERY (fun t ->
        let x = lhand t in let a = lhand x and e = rand x in
        let m = rand(lhand e) and b = rand e in
        let th = SPECL [a; b; m] X25519_MOD_SPLIT in
        MP_TAC th THEN ANTS_TAC THENL
         [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ; GSYM EXP_ADD] THEN
          CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
          DISCH_THEN SUBST1_TAC]) ts) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
    MAP_EVERY (fun (l,k) ->
      MP_TAC(SPECL [mk_comb(`val:int32->num`,mk_var(l,`:int32`)); mk_binop `EXP` `2` (mk_small_numeral k)] DIVISION) THEN
      REWRITE_TAC[EXP_EQ_0; ARITH_EQ])
      ["l1",6; "l2",13; "l3",19; "l6",7; "l7",13; "l8",20] THEN
    SUBGOAL_THEN `val(l4:int32) MOD 2 EXP 26 = val l4 /\ val(l9:int32) MOD 2 EXP 26 = val l9`
      (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The blocks.                                                               *)
(* ------------------------------------------------------------------------- *)

let x25519_consts = x25519_c25 @ x25519_c24 @ x25519_c19;;

let x25519_fe n = "x25519_neon_fe " ^ String.concat " " (map (fun i -> n ^ string_of_int i) (0--4));;

(* The ladder's step, with x2, z2, x3, z3 at playground1 + 96, 144, 192, 240,
   x1 at + 48, and 121666 at + 0. *)

(* Bit i of the clamped scalar at sp + 704 and the swap flag sw, the bit
   before it: r4 becomes their sum mod 2, the flag to swap by, and r2 its
   negation, the mask; i and the bit go to sp + 488 and sp + 492. *)
let X25519_NEON_0320 = prove
 (`!pc stackpointer i sw nn.
    aligned 32 stackpointer /\
    nonoverlapping (word pc,0x2094) (stackpointer,736) /\
    aarch32_nowrap (word pc) 0x2094 /\ aarch32_nowrap stackpointer 736 /\
    i < 255 /\ sw <= 1
    ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\
          read PC s = word(pc + 0x320) /\ read SP s = stackpointer /\
          read R1 s = word_add stackpointer (word 704) /\
          read R4 s = word sw /\ read R5 s = word i /\
          read (memory :> bytes(word_add stackpointer (word 704),32)) s = nn)
     (\s. read PC s = word(pc + 0x344) /\
          read R2 s = word_neg(word((sw + nn DIV 2 EXP i) MOD 2)) /\
          read R4 s = word((sw + nn DIV 2 EXP i) MOD 2) /\
          read (memory :> bytes32 (word_add stackpointer (word 488))) s = word i /\
          read (memory :> bytes32 (word_add stackpointer (word 492))) s =
            word((nn DIV 2 EXP i) MOD 2))
     (MAYCHANGE [PC; R2; R4; R6] ,,
      MAYCHANGE [memory :> bytes(word_add stackpointer (word 488),8)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst X25519_NEON_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`word_add stackpointer (word 704):int32`; `i DIV 8`; `nn:num`; `s0:aarch32state`]
    X25519_BYTE_OF) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))] THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC (1--2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP X25519_SCALAR_INDEX (ASSUME `i < 255`)]) THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC (3--9) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[X25519_BIT_WORD] THEN ASM_SIMP_TAC[X25519_XOR_BIT; WORD_SUB_LZERO]);;

(* The conditional swap by the mask -b in r2, of x2 with x3 and z2 with z3,
   then the sums and differences of the pairs. *)
let X25519_NEON_0344 =
  let sel b x y = "(if " ^ b ^ " = 1 then " ^ x25519_fe y ^ " else " ^ x25519_fe x ^ ")" in
  prove
   (x25519_block_goal_ext ("b",["b <= 1"],["read R2 s = word_neg(word b)"]) 0x344 0x458
     [128,"a",x25519_rout; 176,"c",x25519_rout; 224,"d",x25519_rout; 272,"e",x25519_rout]
     [128,sel "b" "a" "d" ^ " + " ^ sel "b" "c" "e",x25519_rin;
      176,sel "b" "a" "d" ^ " - " ^ sel "b" "c" "e",x25519_rin;
      224,sel "b" "d" "a" ^ " + " ^ sel "b" "e" "c",x25519_rin;
      272,sel "b" "d" "a" ^ " - " ^ sel "b" "e" "c",x25519_rin]
     x25519_consts ["R2";"R4";"R5";"R6";"R7"] [],
    REWRITE_TAC[fst X25519_NEON_EXEC; x25519_neon_bounded; INT_ABS_BOUNDS] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
      MATCH_MP (ARITH_RULE `b <= 1 ==> b = 0 \/ b = 1`)) THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[ARITH_EQ] THEN
    ENSURES_INIT_TAC "s0" THEN X25519_XSTEPS_PLAIN_TAC X25519_NEON_EXEC (1--69) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC X25519_XNORM_CONV THEN REWRITE_TAC[x25519_neon_fe] THEN
    CONV_TAC X25519_XNORM_CONV THEN X25519_LIFT_TAC);;

(* x2 + z2 and x2 - z2 squared. *)
let X25519_NEON_0458 = x25519_neon_block 0x458 0x70c
  [128,"a",x25519_rin; 176,"b",x25519_rin]
  [320,x25519_fe "a" ^ " pow 2",x25519_rout; 368,x25519_fe "b" ^ " pow 2",x25519_rout]
  x25519_consts ["R2";"R4";"R5"] [];;

(* (x3 - z3)(x2 + z2) and (x3 + z3)(x2 - z2). *)
let X25519_NEON_070C = x25519_neon_block 0x70c 0xb7c
  [272,"a",x25519_rin; 128,"b",x25519_rin; 224,"c",x25519_rin; 176,"d",x25519_rin]
  [176,x25519_fe "a" ^ " * " ^ x25519_fe "b",x25519_rout;
   128,x25519_fe "c" ^ " * " ^ x25519_fe "d",x25519_rout]
  x25519_consts ["R2";"R4"] [560,128];;

(* The squares' difference, and the products' difference and sum. *)
let X25519_NEON_0B7C = x25519_neon_block 0xb7c 0xc10
  [320,"a",x25519_rout; 368,"b",x25519_rout; 176,"c",x25519_rout; 128,"d",x25519_rout]
  [272,x25519_fe "a" ^ " - " ^ x25519_fe "b",x25519_rin;
   176,x25519_fe "c" ^ " - " ^ x25519_fe "d",x25519_rin;
   224,x25519_fe "c" ^ " + " ^ x25519_fe "d",x25519_rin]
  x25519_consts ["R2";"R4";"R5";"R6"] [];;

(* 121666 times the squares' difference, and the squares' product. *)
let X25519_NEON_0C10 = x25519_neon_block 0xc10 0x1080
  [32,"a",x25519_rin; 272,"b",x25519_rin; 320,"c",x25519_rin; 368,"d",x25519_rin]
  [320,x25519_fe "a" ^ " * " ^ x25519_fe "b",x25519_rout;
   128,x25519_fe "c" ^ " * " ^ x25519_fe "d",x25519_rout]
  x25519_consts ["R2";"R4"] [560,128];;

(* The products' difference and sum squared. *)
let X25519_NEON_1080 = x25519_neon_block 0x1080 0x1334
  [176,"a",x25519_rin; 224,"b",x25519_rin]
  [176,x25519_fe "a" ^ " pow 2",x25519_rout; 224,x25519_fe "b" ^ " pow 2",x25519_rout]
  x25519_consts ["R2";"R4";"R5"] [];;

(* (x2 - z2)^2 + 121666 times the squares' difference. *)
let X25519_NEON_1334 = x25519_neon_block 0x1334 0x1370
  [368,"a",x25519_rout; 320,"b",x25519_rout]
  [320,x25519_fe "a" ^ " + " ^ x25519_fe "b",x25519_rin]
  x25519_consts ["R2";"R4";"R5"] [];;

(* x1 times the difference squared, and the squares' difference times the
   sum. *)
let X25519_NEON_1370 = x25519_neon_block 0x1370 0x17e0
  [80,"a",x25519_rin; 176,"b",x25519_rin; 272,"c",x25519_rin; 320,"d",x25519_rin]
  [272,x25519_fe "a" ^ " * " ^ x25519_fe "b",x25519_rout;
   176,x25519_fe "c" ^ " * " ^ x25519_fe "d",x25519_rout]
  x25519_consts ["R2";"R4"] [560,128];;

(* The inversion. *)

(* The squaring loop's body: playground1 + 288 squared in place, with
   playground2, at sp + 416, as scratch. *)
let X25519_NEON_18C4 = x25519_neon_block 0x18c4 0x1bb4
  [320,"a",x25519_rin] [320,x25519_fe "a" ^ " pow 2",x25519_rout]
  x25519_consts ["R6";"R7";"R8"] [416,40];;

(* ------------------------------------------------------------------------- *)
(* The ladder's iteration, from the blocks.                                  *)
(* ------------------------------------------------------------------------- *)

let X25519_SWAP_FLAG = prove
 (`!nn i. ((nn DIV 2 EXP (i + 1)) MOD 2 + nn DIV 2 EXP i) MOD 2 = 1 <=>
          ~(ODD(nn DIV 2 EXP (i + 1)) <=> ODD(nn DIV 2 EXP i))`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
  REWRITE_TAC[MOD_MOD_REFL] THEN REWRITE_TAC[MOD_ADD_MOD] THEN
  REWRITE_TAC[GSYM ODD_MOD; ODD_ADD] THEN CONV_TAC TAUT);;

let X25519_MOD2_LE = prove
 (`!x. x MOD 2 <= 1`,
  REWRITE_TAC[ARITH_RULE `n <= 1 <=> n < 2`; MOD_LT_EQ] THEN ARITH_TAC);;

let X25519_WORD_SUC_SUB = prove
 (`!i. word_sub (word (i + 1)) (word 1):int32 = word i`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

(* The flags `subs r5, r2, #1` leaves for the loop's `bge`, taken unless the
   iteration was bit 0's. *)
let X25519_LOOP_FLAGS = prove
 (`!i. i < 255
       ==> ((ival (word_sub (word i) (word 1):int32) < &0 <=>
             ~(ival (word i:int32) - &1 = ival (word_sub (word i) (word 1):int32))) <=>
            0 < i)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[LT_REFL] THENL
   [CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (word i) (word 1):int32 = word(i - 1)` SUBST1_TAC THENL
   [MP_TAC(SPEC `i - 1` X25519_WORD_SUC_SUB) THEN
    ASM_SIMP_TAC[SUB_ADD; ARITH_RULE `~(i = 0) ==> 1 <= i`]; ALL_TAC] THEN
  ASM_SIMP_TAC[X25519_IVAL_WORD_SMALL_32; ARITH_RULE `i < 255 ==> i < 2 EXP 31`;
               ARITH_RULE `i < 255 ==> i - 1 < 2 EXP 31`] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; ARITH_RULE `~(i = 0) ==> 1 <= i`] THEN
  REWRITE_TAC[INT_POS; INT_NOT_LT] THEN ASM_ARITH_TAC);;

let X25519_BOUNDED_WEAKEN = prove
 (`!d0 d1 d2 d3 d4.
     x25519_neon_bounded (&33554432) (&16777472) d0 d1 d2 d3 d4
     ==> x25519_neon_bounded (&71303168) (&37748736) d0 d1 d2 d3 d4`,
  REWRITE_TAC[x25519_neon_bounded] THEN INT_ARITH_TAC);;

(* The slot at playground1 + 0, which holds 121666. *)
let X25519_121666_BOUNDED = prove
 (`x25519_neon_bounded (&71303168) (&37748736)
     (word 121666) (word 0) (word 0) (word 0) (word 0)`,
  REWRITE_TAC[x25519_neon_bounded] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC INT_REDUCE_CONV);;

let X25519_121666_FE = prove
 (`(x25519_neon_fe (word 121666) (word 0) (word 0) (word 0) (word 0) == &121666)
   (mod &p_25519)`,
  REWRITE_TAC[x25519_neon_fe] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_CONG_REFL]);;

let X25519_CONG_TRANS_L = prove
 (`!x y z n:int. (x == y) (mod n) ==> (y == z) (mod n) ==> (x == z) (mod n)`,
  MESON_TAC[INT_CONG_TRANS]);;

let x25519_is_cong c = can (term_match [] `(x:int == y) (mod n)`) c;;

(* The fact `(t == e) (mod n)` among the terms asl, for e other than t. *)
let x25519_cong_of asl t =
  find (fun c -> x25519_is_cong c && lhand(rator c) = t && not(rand(rator c) = t)) asl;;

(* Follows a congruence `(t == e) (mod n)` from t through the facts the
   blocks left, each `(t' == e') (mod n)` for a field element t', down the
   structure e shares with them. *)
let rec X25519_CHAIN_TAC g =
  FIRST [MATCH_ACCEPT_TAC INT_CONG_REFL;
         MATCH_MP_TAC INT_CONG_ADD THEN CONJ_TAC THEN X25519_CHAIN_TAC;
         MATCH_MP_TAC INT_CONG_SUB THEN CONJ_TAC THEN X25519_CHAIN_TAC;
         MATCH_MP_TAC INT_CONG_MUL THEN CONJ_TAC THEN X25519_CHAIN_TAC;
         MATCH_MP_TAC INT_CONG_POW THEN X25519_CHAIN_TAC;
         (fun (asl,w as g) ->
            let c = x25519_cong_of (map (concl o snd) asl) (lhand(rator w)) in
            let th = snd(find (fun (_,th) -> concl th = c) asl) in
            (MATCH_MP_TAC(MATCH_MP X25519_CONG_TRANS_L th) THEN X25519_CHAIN_TAC) g)] g;;

(* A goal `(t == r) (mod n)` from an assumption `(e == r) (mod n)`, with t
   followed to e by X25519_CHAIN_TAC. *)
let X25519_VIA_TAC =
  W(fun (asl,w) ->
    let r = rand(rator w) in
    let th = snd(find (fun (_,th) ->
      let c = concl th in
      can (term_match [] `(x:int == y) (mod n)`) c && rand(rator c) = r) asl) in
    MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC (lhand(rator(concl th))) THEN
    CONJ_TAC THENL [X25519_CHAIN_TAC; ACCEPT_TAC th]);;

(* The words of the slot at sp + off in state s, as a string. *)
let x25519_slot_words off s =
  String.concat " " (map (fun i -> Printf.sprintf
    "(read (memory :> bytes64 (word_add stackpointer (word %d))) %s)" (off + 8 * i) s) (0--4));;

(* What holds at the loop's head for bit j: x2, z2, x3, z3 congruent to
   flipladder's after the bits above j, the swap flag r4 bit j, and r5 the
   next bit's index; x1 congruent to x; and the scalar, 121666, and the
   constants in place. *)
let x25519_ladder_inv j s =
  let fe off = "x25519_neon_fe " ^ x25519_slot_words off s in
  let bd (b0,b1) off = "x25519_neon_bounded (&" ^ b0 ^ ") (&" ^ b1 ^ ") " ^ x25519_slot_words off s in
  String.concat " /\\\n " ([
   "read SP " ^ s ^ " = stackpointer";
   "read R1 " ^ s ^ " = word_add stackpointer (word 704)";
   "read R3 " ^ s ^ " = word_add stackpointer (word 32)";
   "read R4 " ^ s ^ " = word((nn DIV 2 EXP (" ^ j ^ ")) MOD 2)";
   "read R5 " ^ s ^ " = word_sub (word (" ^ j ^ ")) (word 1)";
   "read (memory :> bytes(word_add stackpointer (word 704),32)) " ^ s ^ " = nn";
   bd x25519_rin 80; "(" ^ fe 80 ^ " == &x) (mod &p_25519)"] @
   map (fun (off,f) -> bd x25519_rout off ^ " /\\\n (" ^ fe off ^ " == " ^ f ^ " x nn (" ^ j ^ ")) (mod &p_25519)")
     [128,"ladder_x2"; 176,"ladder_z2"; 224,"ladder_x3"; 272,"ladder_z3"] @
   map (fun (off,v) -> Printf.sprintf
     "read (memory :> bytes64 (word_add stackpointer (word %d))) %s = word %s" off s v)
     ([32,"121666"; 40,"0"; 48,"0"; 56,"0"; 64,"0"] @ x25519_consts));;

let x25519_hyps =
  "aligned 32 stackpointer /\\
   nonoverlapping (word pc,0x2094) (stackpointer,736) /\\
   aarch32_nowrap (word pc) 0x2094 /\\ aarch32_nowrap stackpointer 736";;

let x25519_ladder_frame =
  "MAYCHANGE [PC; R2; R4; R5; R6; R7] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
   MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
   MAYCHANGE [memory :> bytes(word_add stackpointer (word 128),280);
              memory :> bytes(word_add stackpointer (word 488),8);
              memory :> bytes(word_add stackpointer (word 560),128)] ,,
   MAYCHANGE [events]";;

(* Names the words of the slots at offs in state k as mk_off_i, so that
   facts about them outlive the state. *)
let X25519_NAME_SLOTS_TAC k offs (asl,w) =
  let s = mk_var("s" ^ string_of_int k,`:aarch32state`) in
  let tms = List.concat (map (fun off -> map (fun i ->
      vsubst [s,`s:aarch32state`] (parse_term (Printf.sprintf
        "read (memory :> bytes64 (word_add stackpointer (word %d))) s" (off + 8 * i))),
      Printf.sprintf "m%d_%d_%d" k off i) (0--4)) offs) in
  MAP_EVERY (fun (t,n) ->
    ABBREV_TAC (mk_eq(mk_var(n,`:int64`),t)) THEN
    FIRST_X_ASSUM(fun eq -> RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN ASSUME_TAC eq)) tms (asl,w);;

let x25519_names k off = map (fun i -> mk_var(Printf.sprintf "m%d_%d_%d" k off i,`:int64`)) (0--4);;
let x25519_fe_of k off = list_mk_comb(`x25519_neon_fe`, x25519_names k off);;
let x25519_qs = map (fun i -> parse_term (Printf.sprintf "read Q%d s" i)) (0--15);;

(* Takes state k - 1 to state k through a block's theorem th, instantiated
   by pc, stackpointer, evs, the words of the slots ins, and the Q registers
   (as many as it takes), with s the state k - 1; discharges the bounds its
   inputs need from those the state's facts give, then names the slots outs
   it writes. *)
let X25519_BLOCK_STEP_TAC th evs ins k outs =
  let s = mk_var("s" ^ string_of_int (k - 1),`:aarch32state`) in
  let ilist = map (vsubst [s,`s:aarch32state`])
    ([`pc:num`; `stackpointer:int32`] @ evs @ List.concat ins @ x25519_qs) in
  let ilist = fst(chop_list (length(fst(strip_forall(concl th)))) ilist) in
  MP_TAC(SPECL ilist th) THEN ASM_REWRITE_TAC[X25519_121666_BOUNDED] THEN
  TRY(ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP X25519_BOUNDED_WEAKEN);
    ALL_TAC]) THEN
  AARCH32_BIGSTEP_TAC X25519_NEON_EXEC ("s" ^ string_of_int k) THEN
  X25519_NAME_SLOTS_TAC k outs;;

(* One iteration, for bit i: from the invariant for bit i + 1 at the loop's
   head to that for bit i at its `bge`, with the flags deciding it. *)
let X25519_NEON_ITERATION =
  let bw = `((nn DIV 2 EXP (i + 1)) MOD 2 + nn DIV 2 EXP i) MOD 2`
  and w121666 = [`word 121666:int64`; `word 0:int64`; `word 0:int64`; `word 0:int64`; `word 0:int64`]
  and nm = x25519_names and fe = x25519_fe_of in
  let sel x y = mk_cond(mk_eq(bw,`1`), y, x) in
  prove
   (parse_term ("!pc stackpointer nn x i. " ^ x25519_hyps ^ " /\\ i < 255
      ==> ensures aarch32
           (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
                read PC s = word(pc + 0x320) /\\
                " ^ x25519_ladder_inv "i + 1" "s" ^ ")
           (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
                read PC s = word(pc + 0x17ec) /\\
                " ^ x25519_ladder_inv "i" "s" ^ " /\\
                ((read NF s <=> read VF s) <=> 0 < i))
           (" ^ x25519_ladder_frame ^ ")"),
    REWRITE_TAC[fst X25519_NEON_EXEC] THEN REPEAT STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN X25519_NAME_SLOTS_TAC 0 [80;128;176;224;272] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[X25519_WORD_SUC_SUB]) THEN
    MP_TAC(SPEC `nn DIV 2 EXP (i + 1)` X25519_MOD2_LE) THEN DISCH_TAC THEN
    MP_TAC(SPEC (lhand bw) X25519_MOD2_LE) THEN DISCH_TAC THEN
    X25519_BLOCK_STEP_TAC X25519_NEON_0320 [`i:num`; `(nn DIV 2 EXP (i + 1)) MOD 2`; `nn:num`] [] 1 [] THEN
    X25519_BLOCK_STEP_TAC X25519_NEON_0344 [bw] [nm 0 128; nm 0 176; nm 0 224; nm 0 272] 2 [128;176;224;272] THEN
    X25519_BLOCK_STEP_TAC X25519_NEON_0458 [] [nm 2 128; nm 2 176] 3 [320;368] THEN
    X25519_BLOCK_STEP_TAC X25519_NEON_070C [] [nm 2 272; nm 2 128; nm 2 224; nm 2 176] 4 [176;128] THEN
    X25519_BLOCK_STEP_TAC X25519_NEON_0B7C [] [nm 3 320; nm 3 368; nm 4 176; nm 4 128] 5 [272;176;224] THEN
    X25519_BLOCK_STEP_TAC X25519_NEON_0C10 [] [w121666; nm 5 272; nm 3 320; nm 3 368] 6 [320;128] THEN
    X25519_BLOCK_STEP_TAC X25519_NEON_1080 [] [nm 5 176; nm 5 224] 7 [176;224] THEN
    X25519_BLOCK_STEP_TAC X25519_NEON_1334 [] [nm 3 368; nm 6 320] 8 [320] THEN
    X25519_BLOCK_STEP_TAC X25519_NEON_1370 [] [nm 0 80; nm 7 176; nm 5 272; nm 8 320] 9 [272;176] THEN
    AARCH32_STEPS_TAC X25519_NEON_EXEC (10--12) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[X25519_LOOP_FLAGS] THEN
    MP_TAC(SPECL [`x:num`; `nn:num`; `i:num`; bw;
      fe 0 128; fe 0 176; fe 0 224; fe 0 272; fe 0 80;
      sel (fe 0 128) (fe 0 224); sel (fe 0 176) (fe 0 272);
      sel (fe 0 224) (fe 0 128); sel (fe 0 272) (fe 0 176)] X25519_LADDER_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[X25519_SWAP_FLAG]; ALL_TAC] THEN
    ASSUME_TAC X25519_121666_FE THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN X25519_VIA_TAC);;

(* The ladder, bits 254 down to 0: from flipladder's start, x2 = 1, z2 = 0,
   x3 = x1, z3 = 1, with no swap pending, to its end. *)
let X25519_NEON_LADDER = prove
 (parse_term ("!pc stackpointer nn x. " ^ x25519_hyps ^ "
    ==> ensures aarch32
         (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
              read PC s = word(pc + 0x320) /\\
              " ^ x25519_ladder_inv "255" "s" ^ ")
         (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
              read PC s = word(pc + 0x17f0) /\\
              " ^ x25519_ladder_inv "0" "s" ^ ")
         (" ^ x25519_ladder_frame ^ ")"),
  REPEAT STRIP_TAC THEN
  ENSURES_WHILE_PDOWN_TAC `255` `pc + 0x320` `pc + 0x17ec`
   (parse_term ("\\i s. (" ^ x25519_ladder_inv "i" "s" ^ ") /\\
                        ((read NF s <=> read VF s) <=> 0 < i)")) THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    MATCH_MP_TAC X25519_NEON_ITERATION THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `0 < i`]) THEN
    AARCH32_STEPS_TAC X25519_NEON_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_INIT_TAC "s0" THEN RULE_ASSUM_TAC(REWRITE_RULE[LT_REFL]) THEN
    AARCH32_STEPS_TAC X25519_NEON_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The inversion.                                                            *)
(* ------------------------------------------------------------------------- *)

(* The inversion's multiplication: playground1 + 288 times the slot r2
   points to, into playground1 + 144, with playground2 as scratch; one
   theorem for each slot a round multiplies by. *)
let x25519_inv_mul off =
  prove(x25519_block_goal_ext ("",[],[Printf.sprintf "read R2 s = word_add stackpointer (word %d)" off])
          0x1bbc 0x1eac [off,"a",x25519_rin; 320,"b",x25519_rin]
          [176,x25519_fe "a" ^ " * " ^ x25519_fe "b",x25519_rout]
          x25519_consts ["R2";"R5";"R6"] [416,40],
        X25519_BLOCK_TAC ((0x1eac - 0x1bbc) / 4));;

let X25519_NEON_1BBC_176 = x25519_inv_mul 176;;
let X25519_NEON_1BBC_368 = x25519_inv_mul 368;;
let X25519_NEON_1BBC_80 = x25519_inv_mul 80;;
let X25519_NEON_1BBC_128 = x25519_inv_mul 128;;

let X25519_POW_SQUARE = prove
 (`!x y t:int n. (x == y pow 2) (mod &p_25519) /\ (y == t pow (2 EXP n)) (mod &p_25519)
                 ==> (x == t pow (2 EXP (n + 1))) (mod &p_25519)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `(y:int) pow 2` THEN
  ASM_REWRITE_TAC[EXP_ADD; EXP_1; GSYM INT_POW_POW] THEN
  MATCH_MP_TAC INT_CONG_POW THEN ASM_REWRITE_TAC[]);;

(* The squaring loop's state for i squarings still to go, of j: playground1
   + 288 holds t^(2^(j - i)). *)
let x25519_sq_inv i s =
  let w off = Printf.sprintf "read (memory :> bytes64 (word_add stackpointer (word %d))) %s" off s in
  String.concat " /\\\n " ([
   "read SP " ^ s ^ " = stackpointer";
   "read R3 " ^ s ^ " = word_add stackpointer (word 32)";
   "read R5 " ^ s ^ " = word (" ^ i ^ ")";
   "x25519_neon_bounded (&33554432) (&16777472) " ^ x25519_slot_words 320 s;
   "(x25519_neon_fe " ^ x25519_slot_words 320 s ^ " == t pow (2 EXP (j - (" ^ i ^ ")))) (mod &p_25519)"] @
   map (fun (off,v) -> w off ^ " = word " ^ v) x25519_consts);;

let x25519_sq_frame =
  "MAYCHANGE [PC; R5; R6; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
   MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
   MAYCHANGE [memory :> bytes(word_add stackpointer (word 320),40);
              memory :> bytes(word_add stackpointer (word 416),40)] ,,
   MAYCHANGE [events]";;

(* One squaring, and the decrement that decides the loop's `bhi`. *)
let X25519_NEON_SQUARING = prove
 (parse_term ("!pc stackpointer t j i. " ^ x25519_hyps ^ " /\\ i < j /\\ j < 2 EXP 31
    ==> ensures aarch32
         (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
              read PC s = word(pc + 0x18c4) /\\
              " ^ x25519_sq_inv "i + 1" "s" ^ ")
         (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
              read PC s = word(pc + 0x1bb8) /\\
              " ^ x25519_sq_inv "i" "s" ^ " /\\ (read CF s /\\ ~read ZF s <=> 0 < i))
         (" ^ x25519_sq_frame ^ ")"),
  REWRITE_TAC[fst X25519_NEON_EXEC] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X25519_NAME_SLOTS_TAC 0 [320] THEN
  X25519_BLOCK_STEP_TAC X25519_NEON_18C4 [] [x25519_names 0 320] 1 [320] THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC [2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[X25519_WORD_SUC_SUB] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `j - i = (j - (i + 1)) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC X25519_POW_SQUARE THEN
    EXISTS_TAC (x25519_fe_of 0 320) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `i + 1 < 2 EXP 32 /\ i < 2 EXP 32` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT; GSYM INT_OF_NUM_ADD; INT_ARITH `(x + &1) - &1 = x:int`] THEN
    ARITH_TAC]);;

(* The squaring loop: j squarings of playground1 + 288, for j > 0. *)
let X25519_NEON_SQUARINGS =
  let pre s =
    let w off = Printf.sprintf "read (memory :> bytes64 (word_add stackpointer (word %d))) %s" off s in
    String.concat " /\\\n " ([
     "read SP " ^ s ^ " = stackpointer";
     "read R3 " ^ s ^ " = word_add stackpointer (word 32)";
     "read R5 " ^ s ^ " = word j";
     "x25519_neon_bounded (&33554432) (&16777472) " ^ x25519_slot_words 320 s;
     "(x25519_neon_fe " ^ x25519_slot_words 320 s ^ " == t) (mod &p_25519)"] @
     map (fun (off,v) -> w off ^ " = word " ^ v) x25519_consts)
  and post s =
    "x25519_neon_bounded (&33554432) (&16777472) " ^ x25519_slot_words 320 s ^ " /\\\n " ^
    "(x25519_neon_fe " ^ x25519_slot_words 320 s ^ " == t pow (2 EXP j)) (mod &p_25519)" in
  prove
   (parse_term ("!pc stackpointer t j. " ^ x25519_hyps ^ " /\\ 0 < j /\\ j < 2 EXP 31
      ==> ensures aarch32
           (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
                read PC s = word(pc + 0x18c4) /\\
                " ^ pre "s" ^ ")
           (\\s. read PC s = word(pc + 0x1bbc) /\\ " ^ post "s" ^ ")
           (" ^ x25519_sq_frame ^ ")"),
    REPEAT STRIP_TAC THEN
    ENSURES_WHILE_PDOWN_TAC `j:num` `pc + 0x18c4` `pc + 0x1bb8`
     (parse_term ("\\i s. (" ^ x25519_sq_inv "i" "s" ^ ") /\\
                          (read CF s /\\ ~read ZF s <=> 0 < i)")) THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[SUB_REFL; EXP; INT_POW_1];
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
      MATCH_MP_TAC X25519_NEON_SQUARING THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `0 < i`]) THEN
      AARCH32_STEPS_TAC X25519_NEON_EXEC [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      ENSURES_INIT_TAC "s0" THEN RULE_ASSUM_TAC(REWRITE_RULE[LT_REFL]) THEN
      X25519_NAME_SLOTS_TAC 0 [320] THEN RULE_ASSUM_TAC(REWRITE_RULE[SUB_0]) THEN
      AARCH32_STEPS_TAC X25519_NEON_EXEC [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* The copies: playground1 + 144 to + 288 before a round's squarings, + 144
   to + 336 before the first round, + 144 to the slot r4 points to after a
   round's multiplication, and + 288 back to + 144 in round 1. *)
let X25519_NEON_189C = x25519_neon_block 0x189c 0x18bc
  [176,"a",x25519_rout] [320,x25519_fe "a",x25519_rout] x25519_consts ["R6";"R7"] [];;

let X25519_NEON_17F0 = x25519_neon_block 0x17f0 0x1810
  [176,"a",x25519_rout] [368,x25519_fe "a",x25519_rout] x25519_consts ["R1";"R2"] [];;
let x25519_postcopy off =
  prove(x25519_block_goal_ext ("",[],[Printf.sprintf "read R4 s = word_add stackpointer (word %d)" off])
          0x1eb4 0x1ed4 [176,"a",x25519_rout] [off,x25519_fe "a",x25519_rout]
          x25519_consts ["R2";"R4"] [],
        X25519_BLOCK_TAC ((0x1ed4 - 0x1eb4) / 4));;
let X25519_NEON_1EB4_80 = x25519_postcopy 80;;
let X25519_NEON_1EB4_368 = x25519_postcopy 368;;
let X25519_NEON_1EDC = x25519_neon_block 0x1edc 0x1efc
  [320,"a",x25519_rout] [176,x25519_fe "a",x25519_rout] x25519_consts ["R2";"R4"] [];;

(* A slot's address is not 0, as the stack does not wrap. *)
let X25519_SLOT_NONZERO = prove
 (`!stackpointer:int32 k. aarch32_nowrap stackpointer 736 /\ 0 < k /\ k < 736
                          ==> ~(val(word_add stackpointer (word k)) = 0)`,
  REWRITE_TAC[aarch32_nowrap; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ (val(stackpointer:int32) + k) MOD 2 EXP 32 = val stackpointer + k`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;
let x25519_slot_nonzero off =
  MP_TAC(SPECL [`stackpointer:int32`; mk_small_numeral off] X25519_SLOT_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_TAC];;

(* The rounds: squarings j, the slot multiplied by, the slot +144 is copied
   to after the multiplication (0 for none), and whether +288 is copied back
   to +144 (round 1). *)
let x25519_rounds =
  [| 2,176,0,false; 1,368,80,true; 1,80,0,false; 5,176,368,false;
     10,176,0,false; 20,176,0,false; 10,368,368,false; 50,176,0,false;
     100,176,0,false; 50,368,0,false; 5,80,0,false; 0,128,0,false |];;

(* The exponents of z at +144 and +336 at the start of each round, and at
   the end. *)
let x25519_e144 =
  [| "1"; "5"; "10"; "31"; "2 EXP 10 - 1"; "2 EXP 20 - 1"; "2 EXP 40 - 1";
     "2 EXP 50 - 1"; "2 EXP 100 - 1"; "2 EXP 200 - 1"; "2 EXP 250 - 1";
     "p_25519 - 2" |];;
let x25519_e336 =
  [| "1"; "1"; "1"; "1"; "2 EXP 10 - 1"; "2 EXP 10 - 1"; "2 EXP 10 - 1";
     "2 EXP 50 - 1"; "2 EXP 50 - 1"; "2 EXP 50 - 1"; "2 EXP 50 - 1";
     "2 EXP 50 - 1" |];;

let x25519_inv_val i off =
  match off with
    176 -> if i = 12 then "x * z pow (p_25519 - 2)" else "z pow (" ^ x25519_e144.(i) ^ ")"
  | 368 -> "z pow (" ^ x25519_e336.(min i 11) ^ ")"
  | 80 -> "z pow 11"
  | 128 -> "x"
  | _ -> failwith "x25519_inv_val";;

let x25519_inv_slots i = [176; 368; 128] @ (if i >= 2 then [80] else []);;

(* The state at the round loop's head for round i, or after the last. *)
let x25519_inv_state i s =
  let w off = Printf.sprintf "read (memory :> bytes64 (word_add stackpointer (word %d))) %s" off s in
  String.concat " /\\\n " ([
   "read SP " ^ s ^ " = stackpointer";
   "read R3 " ^ s ^ " = word_add stackpointer (word 32)"] @
   (if i < 12 then ["read R1 " ^ s ^ " = word " ^ string_of_int i] else []) @
   List.concat (map (fun off ->
     ["x25519_neon_bounded (&33554432) (&16777472) " ^ x25519_slot_words off s;
      "(x25519_neon_fe " ^ x25519_slot_words off s ^ " == " ^ x25519_inv_val i off ^ ") (mod &p_25519)"])
     (x25519_inv_slots i)) @
   map (fun (off,v) -> w off ^ " = word " ^ v) x25519_consts);;

let x25519_inv_frame =
  "MAYCHANGE [PC; R1; R2; R4; R5; R6; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
   MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
   MAYCHANGE [memory :> bytes(word_add stackpointer (word 80),40);
              memory :> bytes(word_add stackpointer (word 176),40);
              memory :> bytes(word_add stackpointer (word 320),88);
              memory :> bytes(word_add stackpointer (word 416),40)] ,,
   MAYCHANGE [events]";;

let x25519_round_goal i =
  parse_term ("!pc stackpointer x z. " ^ x25519_hyps ^ "
    ==> ensures aarch32
         (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
              read PC s = word(pc + 0x1814) /\\
              " ^ x25519_inv_state i "s" ^ ")
         (\\s. read PC s = word(pc + " ^ (if i < 11 then "0x1814" else "0x1f08") ^ ") /\\
              " ^ x25519_inv_state (i + 1) "s" ^ ")
         (" ^ x25519_inv_frame ^ ")");;

(* The expression in z and x that a field element's congruences lead to,
   from the facts the steps left. *)
let rec x25519_expand asl t =
  try x25519_expand asl (rand(rator(x25519_cong_of asl t)))
  with Failure _ ->
    match t with
      Comb(Comb(op,a),b) when mem op [`(+):int->int->int`; `(-):int->int->int`; `(*):int->int->int`] ->
        mk_comb(mk_comb(op,x25519_expand asl a),x25519_expand asl b)
    | Comb(Comb(op,a),n) when op = `(pow):int->num->int` ->
        mk_comb(mk_comb(op,x25519_expand asl a),n)
    | _ -> t;;

let X25519_EXPAND_TAC =
  W(fun (asl,w) ->
    let e = x25519_expand (map (concl o snd) asl) (lhand(rator w)) in
    MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC e THEN CONJ_TAC THENL
     [X25519_CHAIN_TAC;
      MATCH_MP_TAC(INTEGER_RULE `x:int = y ==> (x == y) (mod n)`) THEN
      REWRITE_TAC[INT_POW_POW; GSYM INT_POW_ADD] THEN
      TRY(AP_TERM_TAC THEN REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV)]);;

(* A round: the select chain with r1 a numeral, the copy to + 288, the
   squarings, the multiplication, and the copies after it, each a block's
   theorem; then the exponents. *)
let X25519_ROUND_TAC i =
  let j,src,post,final = x25519_rounds.(i) in
  let k = ref 0 in
  (* Each piece reads and advances the state counter k when it runs, so
     that state names follow the order the pieces run in. *)
  let steps n g = let a = !k + 1 in k := !k + n; AARCH32_STEPS_TAC X25519_NEON_EXEC (a--(!k)) g in
  let blk th evs ins outs g = incr k; X25519_BLOCK_STEP_TAC th evs (ins ()) (!k) outs g in
  (* The states that last named +288's words, and +144's after the
     multiplication. *)
  let sq = ref 0 and mulst = ref 0 in
  let squarings g =
    let t = x25519_fe_of (!sq) 320 in
    incr k;
    (ASSUME_TAC(ISPECL [t; `&p_25519:int`] INT_CONG_REFL) THEN
     SUBGOAL_THEN (parse_term (Printf.sprintf "0 < %d /\\ %d < 2 EXP 31" j j)) STRIP_ASSUME_TAC THENL
      [ARITH_TAC; ALL_TAC] THEN
     MP_TAC(SPECL [`pc:num`; `stackpointer:int32`; t; mk_small_numeral j] X25519_NEON_SQUARINGS) THEN
     ASM_REWRITE_TAC[] THEN
     AARCH32_BIGSTEP_TAC X25519_NEON_EXEC ("s" ^ string_of_int (!k)) THEN
     X25519_NAME_SLOTS_TAC (!k) [320]) g in
  let mark r g = r := !k; ALL_TAC g in
  let mul = match src with 176 -> X25519_NEON_1BBC_176 | 368 -> X25519_NEON_1BBC_368
                         | 80 -> X25519_NEON_1BBC_80 | _ -> X25519_NEON_1BBC_128 in
  REWRITE_TAC[fst X25519_NEON_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X25519_NAME_SLOTS_TAC 0 (x25519_inv_slots i) THEN
  (if post = 0 then ALL_TAC else x25519_slot_nonzero post) THEN
  steps 34 THEN
  blk X25519_NEON_189C [] (fun () -> [x25519_names 0 176]) [320] THEN mark sq THEN
  steps 2 THEN
  (if j > 0 then squarings THEN mark sq else ALL_TAC) THEN
  blk mul [] (fun () -> [x25519_names 0 src; x25519_names (!sq) 320]) [176] THEN mark mulst THEN
  steps 2 THEN
  (if post = 0 then ALL_TAC else
   blk (if post = 80 then X25519_NEON_1EB4_80 else X25519_NEON_1EB4_368) []
       (fun () -> [x25519_names (!mulst) 176]) [post]) THEN
  steps 2 THEN
  (if final then blk X25519_NEON_1EDC [] (fun () -> [x25519_names (!sq) 320]) [176] else ALL_TAC) THEN
  steps 3 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN X25519_EXPAND_TAC;;

let x25519_round i = prove(x25519_round_goal i, X25519_ROUND_TAC i);;

let X25519_NEON_ROUND_0 = x25519_round 0;;
let X25519_NEON_ROUND_1 = x25519_round 1;;
let X25519_NEON_ROUND_2 = x25519_round 2;;
let X25519_NEON_ROUND_3 = x25519_round 3;;
let X25519_NEON_ROUND_4 = x25519_round 4;;
let X25519_NEON_ROUND_5 = x25519_round 5;;
let X25519_NEON_ROUND_6 = x25519_round 6;;
let X25519_NEON_ROUND_7 = x25519_round 7;;
let X25519_NEON_ROUND_8 = x25519_round 8;;
let X25519_NEON_ROUND_9 = x25519_round 9;;
let X25519_NEON_ROUND_10 = x25519_round 10;;
let X25519_NEON_ROUND_11 = x25519_round 11;;

let x25519_rounds_th =
  [| X25519_NEON_ROUND_0; X25519_NEON_ROUND_1; X25519_NEON_ROUND_2; X25519_NEON_ROUND_3;
     X25519_NEON_ROUND_4; X25519_NEON_ROUND_5; X25519_NEON_ROUND_6; X25519_NEON_ROUND_7;
     X25519_NEON_ROUND_8; X25519_NEON_ROUND_9; X25519_NEON_ROUND_10; X25519_NEON_ROUND_11 |];;

let x25519_inv_pre s =
  let w off = Printf.sprintf "read (memory :> bytes64 (word_add stackpointer (word %d))) %s" off s in
  String.concat " /\\\n " ([
   "read SP " ^ s ^ " = stackpointer";
   "read R3 " ^ s ^ " = word_add stackpointer (word 32)";
   "x25519_neon_bounded (&33554432) (&16777472) " ^ x25519_slot_words 176 s;
   "(x25519_neon_fe " ^ x25519_slot_words 176 s ^ " == z) (mod &p_25519)";
   "x25519_neon_bounded (&33554432) (&16777472) " ^ x25519_slot_words 128 s;
   "(x25519_neon_fe " ^ x25519_slot_words 128 s ^ " == x) (mod &p_25519)"] @
   map (fun (off,v) -> w off ^ " = word " ^ v) x25519_consts);;

(* x2 / z2 into playground1 + 144: z2 copied to + 336, then the twelve
   rounds. *)
let X25519_NEON_INVERSION = prove
 (parse_term ("!pc stackpointer x z. " ^ x25519_hyps ^ "
    ==> ensures aarch32
         (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
              read PC s = word(pc + 0x17f0) /\\
              " ^ x25519_inv_pre "s" ^ ")
         (\\s. read PC s = word(pc + 0x1f08) /\\
              x25519_neon_bounded (&33554432) (&16777472) " ^ x25519_slot_words 176 "s" ^ " /\\
              (x25519_neon_fe " ^ x25519_slot_words 176 "s" ^ " == x * z pow (p_25519 - 2))
              (mod &p_25519))
         (" ^ x25519_inv_frame ^ ")"),
  REWRITE_TAC[fst X25519_NEON_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X25519_NAME_SLOTS_TAC 0 [176; 128] THEN
  X25519_BLOCK_STEP_TAC X25519_NEON_17F0 [] [x25519_names 0 176] 1 [368] THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC [2] THEN
  SUBGOAL_THEN (vsubst [x25519_fe_of 1 368,`a:int`] `((a:int) == (z:int) pow 1) (mod &p_25519)`)
    ASSUME_TAC THENL [REWRITE_TAC[INT_POW_1] THEN X25519_CHAIN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (vsubst [x25519_fe_of 0 176,`a:int`] `((a:int) == (z:int) pow 1) (mod &p_25519)`)
    ASSUME_TAC THENL [ASM_REWRITE_TAC[INT_POW_1]; ALL_TAC] THEN
  MAP_EVERY (fun i ->
    MP_TAC(SPECL [`pc:num`; `stackpointer:int32`; `x:int`; `z:int`] x25519_rounds_th.(i)) THEN
    ASM_REWRITE_TAC[] THEN
    AARCH32_BIGSTEP_TAC X25519_NEON_EXEC ("s" ^ string_of_int (i + 3)) THEN
    X25519_NAME_SLOTS_TAC (i + 3) (x25519_inv_slots (i + 1)))
   (0--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The freeze.                                                               *)
(* ------------------------------------------------------------------------- *)

(* A 32-byte output as the eight 32-bit words the freeze stores. *)
let X25519_VAL_BYTES32 = prove
 (`!(a:int32) s. val(read (memory :> bytes32 a) s) = read (memory :> bytes(a,4)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X25519_BYTES32_COMBINE = prove
 (`!(a:int32) s.
    read (memory :> bytes(a,32)) s =
    val(read (memory :> bytes32 a) s) +
    2 EXP 32 * val(read (memory :> bytes32 (word_add a (word 4))) s) +
    2 EXP 64 * val(read (memory :> bytes32 (word_add a (word 8))) s) +
    2 EXP 96 * val(read (memory :> bytes32 (word_add a (word 12))) s) +
    2 EXP 128 * val(read (memory :> bytes32 (word_add a (word 16))) s) +
    2 EXP 160 * val(read (memory :> bytes32 (word_add a (word 20))) s) +
    2 EXP 192 * val(read (memory :> bytes32 (word_add a (word 24))) s) +
    2 EXP 224 * val(read (memory :> bytes32 (word_add a (word 28))) s)`,
  REWRITE_TAC[X25519_VAL_BYTES32; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `32 = 4 + 28 /\ 28 = 4 + 24 /\ 24 = 4 + 20 /\ 20 = 4 + 16 /\
                          16 = 4 + 12 /\ 12 = 4 + 8 /\ 8 = 4 + 4`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_ASSOC; GSYM MULT_ASSOC; GSYM EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* Names the value of the general register step n wrote, if it computed
   one, as fn, so that the terms of a chain of scalar arithmetic stay
   small. *)
let X25519_GPR_ABBREV_TAC n (asl,w) =
  let s = mk_var("s" ^ string_of_int n,`:aarch32state`) in
  let ops = ["word_add";"word_sub";"word_shl";"word_ishr";"word_ushr"] in
  let isw t = try mem (fst(dest_const(fst(strip_comb t)))) ops with Failure _ -> false in
  let cands = mapfilter (fun (_,th) ->
    let l,r = dest_eq(concl th) in
    match l with
      Comb(Comb(Const("read",_),Const(rn,_)),s') when s' = s && rn <> "PC" && isw r -> r
    | _ -> failwith "") asl in
  match cands with
    [] -> ALL_TAC (asl,w)
  | t::_ -> ABBREV_TAC (mk_eq(mk_var("f" ^ string_of_int n,`:int32`), t)) (asl,w);;

let x25519_fv n = mk_var("f" ^ string_of_int n,`:int32`);;

let x25519_ival t = mk_comb(`ival:int32->int`,t);;

(* After lifting, the equations of the words lifted, and of each carry, a
   word_ishr, as a division. *)
let x25519_freeze_eqs () =
  let lifted = Hashtbl.fold (fun _ th acc -> th::acc) x25519_lift_eq [] in
  let ishrs = Hashtbl.fold (fun v dth acc ->
    match lhand(concl dth) with
      Comb(Comb(Const("word_ishr",_),a),k) when type_of v = `:int32` ->
        GEN_REWRITE_RULE ONCE_DEPTH_CONV [dth] (ISPECL [a;k] IVAL_WORD_ISHR) :: acc
    | _ -> acc) x25519_lift_defs [] in
  lifted, ishrs;;

(* 0 <= ival l < 2^k for a limb l = a - (a >> k) << k. *)
let X25519_LIMB_BOUND_TAC (asl,w) =
  let l = rand(find_term (fun t -> try fst(dest_const(rator t)) = "ival" with Failure _ -> false) w) in
  let dth = Hashtbl.find x25519_lift_defs l in
  let a,b = dest_binop `word_sub:int32->int32->int32` (lhand(concl dth)) in
  let c = lhand b in
  let lifted,ishrs = x25519_freeze_eqs () in
  let th1 = Hashtbl.find x25519_lift_eq l and th2 = Hashtbl.find x25519_lift_eq b in
  let th3 = find (fun th -> lhand(concl th) = x25519_ival c) ishrs in
  let k = rand(rand(rand(concl th3))) in
  (REWRITE_TAC[th1; th2; th3] THEN
   MP_TAC(SPECL [x25519_ival a; mk_binop `(pow):int->num->int` `&2:int` k] INT_DIVISION) THEN
   CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN REWRITE_TAC[INT_ABS_NUM] THEN
   CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC) (asl,w);;

(* Normalizes each dividend, innermost first, so that two nestings of
   divisions that differ only in how they spell their dividends meet. *)
let X25519_DIVARG_CONV =
  DEPTH_CONV(CHANGED_CONV(fun t ->
    match t with
      Comb(Comb(Const("div",_),_),_) -> LAND_CONV INT_POLY_CONV t
    | _ -> failwith "X25519_DIVARG_CONV"));;

(* One antecedent of X25519_FREEZE_RESULT: a limb's input bound, q as
   x25519_freeze_q, a limb's equation, or a limb's bound. *)
let X25519_FREEZE_ANT_TAC (asl,w) =
  let lifted,ishrs = x25519_freeze_eqs () in
  if is_binop `(<=):int->int->bool` w && is_comb(lhand w) && lhand w <> `&0:int` &&
     (try fst(dest_const(rator(lhand w))) = "int_abs" with Failure _ -> false) then
    (REWRITE_TAC[INT_ABS_BOUNDS] THEN ASM_REWRITE_TAC[]) (asl,w)
  else if is_eq w && lhand w = x25519_ival (x25519_fv 35) then
    (CONV_TAC(LAND_CONV(REWRITE_CONV(lifted @ ishrs))) THEN
     CONV_TAC(BINOP_CONV X25519_DIVARG_CONV) THEN REFL_TAC) (asl,w)
  else if is_eq w then
    (REWRITE_TAC lifted THEN CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN INT_ARITH_TAC) (asl,w)
  else X25519_LIMB_BOUND_TAC (asl,w);;

(* The steps that name the limbs l0..l9 and the carries c0..c9, and q's. *)
let x25519_freeze_limbs = [41;44;47;50;53;56;59;62;65;67];;
let x25519_freeze_carries = [39;42;45;48;51;54;57;60;63;66];;

(* The freeze at 0x1f08: playground1 + 144, within a multiplication's
   bounds, to its value reduced mod p, as 32 little-endian bytes at r0. *)
let X25519_NEON_FREEZE = prove
 (parse_term ("!pc stackpointer res d0 d1 d2 d3 d4. " ^ x25519_hyps ^ " /\\
    aarch32_nowrap res 32 /\\
    nonoverlapping (res,32) (word pc,0x2094) /\\ nonoverlapping (res,32) (stackpointer,736) /\\
    x25519_neon_bounded (&33554432) (&16777472) d0 d1 d2 d3 d4
    ==> ensures aarch32
     (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
          read PC s = word(pc + 0x1f08) /\\ read R0 s = res /\\
          read R3 s = word_add stackpointer (word 32) /\\
          read (memory :> bytes64 (word_add stackpointer (word 176))) s = d0 /\\
          read (memory :> bytes64 (word_add stackpointer (word 184))) s = d1 /\\
          read (memory :> bytes64 (word_add stackpointer (word 192))) s = d2 /\\
          read (memory :> bytes64 (word_add stackpointer (word 200))) s = d3 /\\
          read (memory :> bytes64 (word_add stackpointer (word 208))) s = d4)
     (\\s. read PC s = word(pc + 0x206c) /\\
          read (memory :> bytes(res,32)) s < p_25519 /\\
          (&(read (memory :> bytes(res,32)) s) == x25519_neon_fe d0 d1 d2 d3 d4) (mod &p_25519))
     (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11] ,,
      MAYCHANGE [memory :> bytes(res,32)] ,, MAYCHANGE [events])"),
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst X25519_NEON_EXEC; x25519_neon_bounded; INT_ABS_BOUNDS] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(TRY_CONV(READ_MEMORY_SPLIT_CONV 1))) THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC (1--11) THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC X25519_NEON_EXEC [n] THEN X25519_GPR_ABBREV_TAC n) (12--67) THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC (68--89) THEN
  ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[X25519_BYTES32_COMBINE] THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) -> x25519_lift_reset asl;
    List.iter (fun n -> ignore(x25519_lift (x25519_fv n))) (x25519_freeze_limbs @ [35]);
    ALL_TAC) THEN
  MP_TAC(SPECL (map x25519_fv x25519_freeze_limbs) X25519_PACK) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN X25519_LIMB_BOUND_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM INT_OF_NUM_LT; th]) THEN
  MP_TAC(SPECL (map x25519_ival
     (map (fun (j,p) -> mk_comb(mk_comb(`word_subword:int64->num#num->int32`,
                         mk_var("d" ^ string_of_int j,`:int64`)), p))
        (List.concat (map (fun j -> [j,`0,32`; j,`32,32`]) (0--4))) @
      map x25519_fv (35 :: x25519_freeze_carries @ x25519_freeze_limbs))) X25519_FREEZE_RESULT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN X25519_FREEZE_ANT_TAC; ALL_TAC] THEN
  REWRITE_TAC[x25519_neon_fe] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The setup.                                                                *)
(* ------------------------------------------------------------------------- *)

(* A 32-byte input as its four 64-bit words. *)
let X25519_BYTES64_COMBINE = prove
 (`!(a:int32) s.
    read (memory :> bytes(a,32)) s =
    val(read (memory :> bytes64 a) s) +
    2 EXP 64 * val(read (memory :> bytes64 (word_add a (word 8))) s) +
    2 EXP 128 * val(read (memory :> bytes64 (word_add a (word 16))) s) +
    2 EXP 192 * val(read (memory :> bytes64 (word_add a (word 24))) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `32 = 8 + 24 /\ 24 = 8 + 16 /\ 16 = 8 + 8`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* Splits the memory fact at sp + off into n halvings, as separate facts,
   so that a narrower store into it keeps the rest. *)
let X25519_SPLIT_AT_TAC (off:int) n =
  let addr = mk_comb(mk_comb(`word_add:int32->int32->int32`,`stackpointer:int32`),
                     mk_comb(`word:num->int32`, mk_small_numeral off)) in
  let p th = let c = concl th in
    is_eq c && (try rand(rand(rand(rator(lhand c)))) = addr with Failure _ -> false) in
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE(READ_MEMORY_SPLIT_CONV n) o check p));;

let X25519_MOD_SPLIT_GEN = prove
 (`!a b m k. a < 2 EXP m ==> (a + 2 EXP m * b) MOD 2 EXP (m + k) = a + 2 EXP m * (b MOD 2 EXP k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `b DIV 2 EXP k` THEN
  MP_TAC(SPECL [`b:num`; `2 EXP k`] DIVISION) THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  ABBREV_TAC `q = b DIV 2 EXP k` THEN ABBREV_TAC `r = b MOD 2 EXP k` THEN
  REWRITE_TAC[EXP_ADD] THEN ABBREV_TAC `j = 2 EXP m` THEN ABBREV_TAC `l = 2 EXP k` THEN
  STRIP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING; ALL_TAC] THEN
  TRANS_TAC LTE_TRANS `j * (r + 1)` THEN CONJ_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC;
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

(* The clamped scalar from its four 64-bit words: bits 0-2 cleared, 255
   cleared, and 254 set. *)

(* The clamped scalar from its four 64-bit words: bits 0-2 and 255
   cleared, and 254 set. *)
let X25519_CLAMP = prove
 (`!(e0:int64) (e1:int64) (e2:int64) (e3:int64).
    val(word_and e0 (word 18446744073709551608)) + 2 EXP 64 * val e1 + 2 EXP 128 * val e2 +
    2 EXP 192 * val(word_or (word_and e3 (word 9223372036854775807)) (word 4611686018427387904)) =
    2 EXP 254 +
    (val e0 + 2 EXP 64 * val e1 + 2 EXP 128 * val e2 + 2 EXP 192 * val e3) MOD 2 EXP 254 -
    (val e0 + 2 EXP 64 * val e1 + 2 EXP 128 * val e2 + 2 EXP 192 * val e3) MOD 8`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_BLAST `val(word_and x (word 18446744073709551608:int64)) = 8 * val x DIV 8`;
              WORD_BLAST `val(word_or (word_and x (word 9223372036854775807)) (word 4611686018427387904:int64)) =
                          2 EXP 62 + val x MOD 2 EXP 62`] THEN
  MP_TAC(ISPEC `e0:int64` VAL_BOUND_64) THEN MP_TAC(ISPEC `e1:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `e2:int64` VAL_BOUND_64) THEN
  SUBGOAL_THEN
   `(val(e0:int64) + 2 EXP 64 * val(e1:int64) + 2 EXP 128 * val(e2:int64) + 2 EXP 192 * val(e3:int64)) MOD 2 EXP 254 =
    (val e0 + 2 EXP 64 * val e1 + 2 EXP 128 * val e2) + 2 EXP 192 * val e3 MOD 2 EXP 62`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `254 = 192 + 62`; ADD_ASSOC] THEN MATCH_MP_TAC X25519_MOD_SPLIT_GEN THEN
    MP_TAC(ISPEC `e0:int64` VAL_BOUND_64) THEN MP_TAC(ISPEC `e1:int64` VAL_BOUND_64) THEN
    MP_TAC(ISPEC `e2:int64` VAL_BOUND_64) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(e0:int64) + 2 EXP 64 * val(e1:int64) + 2 EXP 128 * val(e2:int64) + 2 EXP 192 * val(e3:int64)) MOD 8 =
    val e0 MOD 8` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 64 * x + 2 EXP 128 * y + 2 EXP 192 * z = 8 * (2 EXP 61 * x + 2 EXP 125 * y + 2 EXP 189 * z)`] THEN
    REWRITE_TAC[MOD_MULT; ADD_CLAUSES; MOD_MOD_REFL]; ALL_TAC] THEN
  MP_TAC(SPECL [`val(e0:int64)`; `8`] DIVISION) THEN ARITH_TAC);;

(* The clamped scalar's words, from the bytes the prologue stores, then
   X25519_CLAMP. *)
let X25519_CLAMP_TAC (asl,w) =
  let vs = find_terms (fun t -> try fst(dest_const(rator t)) = "val" && not(is_var(rand t)) with Failure _ -> false) (lhand w) in
  let target t =
    let has v = can (find_term ((=) (mk_var(v,`:int64`)))) t in
    if t = `word_subword (word_join (e1:int64) (e0:int64):int128) (64,64):int64` then `e1:int64`
    else if t = `word_subword (word_join (e3:int64) (e2:int64):int128) (0,64):int64` then `e2:int64`
    else if has "e0" then `word_and (e0:int64) (word 18446744073709551608)`
    else `word_or (word_and (e3:int64) (word 9223372036854775807)) (word 4611686018427387904)` in
  let ths = map (fun v -> let t = rand v in WORD_BLAST (mk_eq(t, target t))) vs in
  (REWRITE_TAC ths THEN REWRITE_TAC[X25519_CLAMP]) (asl,w);;

(* Q registers ks holding the values vk. *)
let x25519_qvs ks = String.concat " /\\ " (map (fun i -> Printf.sprintf "read Q%d s = v%d" i i) ks);;

(* The caller's registers the prologue saves, by offset from sp. *)
let x25519_saved = [0,"c4";4,"c5";8,"c6";12,"c7";16,"c8";20,"c9";24,"c10";28,"c11";480,"c12";484,"lr"];;

let x25519_saved_facts s = String.concat " /\\ " (map (fun (off,v) -> Printf.sprintf
  "read (memory :> bytes32 %s) %s = %s"
  (if off = 0 then "stackpointer" else Printf.sprintf "(word_add stackpointer (word %d))" off) s v)
  x25519_saved);;

let x25519_scalar_n = "val(e0:int64) + 2 EXP 64 * val(e1:int64) + 2 EXP 128 * val(e2:int64) + 2 EXP 192 * val(e3:int64)";;

(* The prologue after sp is aligned: the caller's r4-r12 and lr saved, the
   constants, 121666 and the zeros after it, and the scalar, clamped. *)
let X25519_NEON_0010 = prove
 (parse_term ("!pc stackpointer res scalar point e0 e1 e2 e3 c4 c5 c6 c7 c8 c9 c10 c11 c12 lr v0 v1 v2 v3. " ^ x25519_hyps ^ " /\\
    aarch32_nowrap scalar 32 /\\ nonoverlapping (scalar,32) (stackpointer,736)
    ==> ensures aarch32
     (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
          read PC s = word(pc + 0x10) /\\ read SP s = stackpointer /\\
          read R0 s = res /\\ read R1 s = scalar /\\ read R2 s = point /\\
          read R4 s = c4 /\\ read R5 s = c5 /\\ read R6 s = c6 /\\ read R7 s = c7 /\\
          read R8 s = c8 /\\ read R9 s = c9 /\\ read R10 s = c10 /\\ read R11 s = c11 /\\
          read R12 s = c12 /\\ read LR s = lr /\\
          read (memory :> bytes64 scalar) s = e0 /\\
          read (memory :> bytes64 (word_add scalar (word 8))) s = e1 /\\
          read (memory :> bytes64 (word_add scalar (word 16))) s = e2 /\\
          read (memory :> bytes64 (word_add scalar (word 24))) s = e3 /\\ " ^ x25519_qvs (0--3) ^ ")
     (\\s. read PC s = word(pc + 0xcc) /\\ read SP s = stackpointer /\\
          read R0 s = res /\\ read R1 s = word_add stackpointer (word 704) /\\ read R2 s = point /\\
          read R3 s = word_add stackpointer (word 32) /\\ read R4 s = word 0 /\\ read R5 s = word 254 /\\
          read Q0 s = word_join (word 16777216:int64) (word 16777216:int64) /\\
          read Q1 s = word_join (word 33554432:int64) (word 33554432:int64) /\\
          " ^ x25519_saved_facts "s" ^ " /\\
          " ^ String.concat " /\\ " (map (fun (off,v) -> Printf.sprintf
               "read (memory :> bytes64 (word_add stackpointer (word %d))) s = word %s" off v)
               ([32,"121666"; 40,"0"; 48,"0"; 56,"0"; 64,"0"] @ x25519_consts)) ^ " /\\
          read (memory :> bytes(word_add stackpointer (word 704),32)) s =
            2 EXP 254 + (" ^ x25519_scalar_n ^ ") MOD 2 EXP 254 - (" ^ x25519_scalar_n ^ ") MOD 8)
     (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7] ,, MAYCHANGE [Q0; Q1; Q2; Q3] ,,
      MAYCHANGE [memory :> bytes(stackpointer,72);
                 memory :> bytes(word_add stackpointer (word 480),8);
                 memory :> bytes(word_add stackpointer (word 512),48);
                 memory :> bytes(word_add stackpointer (word 704),32)] ,, MAYCHANGE [events])"),
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst X25519_NEON_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC (1--33) THEN
  X25519_SPLIT_AT_TAC 32 1 THEN AARCH32_STEPS_TAC X25519_NEON_EXEC (34--39) THEN
  X25519_SPLIT_AT_TAC 704 3 THEN X25519_SPLIT_AT_TAC 728 3 THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC (40--47) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[X25519_BYTES64_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV(fun t ->
    match t with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),Comb(Const("bytes64",_),a))),_) ->
        if a = `word_add (stackpointer:int32) (word 32)` then READ_MEMORY_MERGE_CONV 1 t
        else if a = `word_add (stackpointer:int32) (word 704)` || a = `word_add (stackpointer:int32) (word 728)`
        then READ_MEMORY_MERGE_CONV 3 t else failwith ""
    | _ -> failwith "")) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC]) THEN X25519_CLAMP_TAC);;

(* The point's loads: the 64 bits of X from bit 8 * offset. *)
let x25519_unpack_loads = [0,"u0"; 48,"u6"; 96,"u12"; 128,"u16"; 176,"u22"; 192,"u24"];;

(* For each masked lane x = (u >> k) AND (2^w - 1) of a load u = the 64 bits
   of X from bit a: ival x = &((X DIV 2^(a + k)) MOD 2^w), and its bounds. *)

let x25519_ival64 t = mk_comb(`ival:int64->int`,t);;

(* A masked lane, (t >> k) AND (2^w - 1), as a field of X. *)
let X25519_IVAL_MASK = prove
 (`!(t:int64) w. w <= 62 ==> ival(word_and t (word(2 EXP w - 1))) = &(val t MOD 2 EXP w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_WORD_AND_MASK_WORD] THEN
  MATCH_MP_TAC IVAL_EQ_VAL THEN REWRITE_TAC[VAL_WORD_AND_MASK_WORD; DIMINDEX_64] THEN
  TRANS_TAC LTE_TRANS `2 EXP w` THEN REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC);;

let X25519_FIELD = prove
 (`!X a k w. k + w <= 64
             ==> (((X DIV 2 EXP a) MOD 2 EXP 64) DIV 2 EXP k) MOD 2 EXP w =
                 (X DIV 2 EXP (a + k)) MOD 2 EXP w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SPEC_TAC(`X DIV 2 EXP a`,`y:num`) THEN GEN_TAC THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let X25519_MOD_SPLIT_DIV = prove
 (`!X e w m. (X DIV 2 EXP e) MOD 2 EXP (w + m) =
             (X DIV 2 EXP e) MOD 2 EXP w + 2 EXP w * (X DIV 2 EXP (e + w)) MOD 2 EXP m`,
  REWRITE_TAC[EXP_ADD; MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

(* The radix-2^25.5 limbs of X mod 2^255. *)

(* The radix-2^25.5 fields of X mod 2^255. *)
let x25519_fields = [0,26; 26,25; 51,26; 77,25; 102,26; 128,25; 153,26; 179,25; 204,26; 230,25];;

let X25519_MOD255_SPLIT =
  let field (e,w) = Printf.sprintf "2 EXP %d * (X DIV 2 EXP %d) MOD 2 EXP %d" e e w in
  let steps = map (fun (e,w) ->
    CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV)
      (SPECL [`X:num`; mk_small_numeral e; mk_small_numeral w; mk_small_numeral (255 - e - w)]
             X25519_MOD_SPLIT_DIV)) (butlast x25519_fields) in
  prove
   (parse_term ("X MOD 2 EXP 255 = " ^ String.concat " + " (map field x25519_fields)),
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM DIV_1] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [ARITH_RULE `1 = 2 EXP 0`] THEN
    REWRITE_TAC steps THEN REWRITE_TAC[EXP; DIV_1; MULT_CLAUSES] THEN
    REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_ASSOC; GSYM EXP_ADD] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN ARITH_TAC);;

(* For each masked lane x of a load u, the 64 bits of X from bit a:
   ival x = &((X DIV 2^(a + k)) MOD 2^w), and its bounds. *)
let X25519_MASK_FACTS_TAC (asl,w) =
  let masks = [`67108863`,26; `33554431`,25] in
  let defs = mapfilter (fun (_,th) ->
    let c = concl th in
    if not(is_eq c && is_var(rand c)) then failwith "" else
    match lhand c with
      Comb(Comb(Const("word_and",_),t),Comb(Const("word",_),m)) when can (assoc m) masks -> th,t,assoc m masks
    | _ -> failwith "") asl in
  let def_of v = snd(find (fun (_,th) -> let c = concl th in is_eq c && rand c = v) asl) in
  let uvars = map (fun (_,u) -> mk_var(u,`:int64`)) x25519_unpack_loads in
  let hyp_of u = snd(find (fun (_,th) -> let c = concl th in
    is_eq c && lhand c = mk_comb(`val:int64->num`,u)) asl) in
  let fact (dth,t,wd) =
    let th0 = MP (SPECL [t; mk_small_numeral wd] X25519_IVAL_MASK) (ARITH_RULE(mk_binop `(<=):num->num->bool` (mk_small_numeral wd) `62`)) in
    let th1 = CONV_RULE(LAND_CONV(DEPTH_CONV NUM_RED_CONV)) th0 in
    let th2 = GEN_REWRITE_RULE (LAND_CONV o RAND_CONV) [dth] th1 in
    let u,th3 =
      if mem t uvars then
        t, CONV_RULE(RAND_CONV(RAND_CONV(REWRITE_CONV[hyp_of t; MOD_MOD_EXP_MIN] THENC
             REWRITE_CONV[ARITH_RULE `MIN 64 26 = 26 /\ MIN 64 25 = 25`]))) th2
      else
        let tdef = def_of t in
        match lhand(concl tdef) with
          Comb(Comb(Const("word_ushr",_),u),k) when mem u uvars ->
            let a = rand(rand(lhand(rand(concl(hyp_of u))))) in
            u, CONV_RULE(RAND_CONV(RAND_CONV(
                 REWRITE_CONV[SYM tdef; VAL_WORD_USHR; hyp_of u] THENC
                 (fun tm -> REWR_CONV (MP (SPECL [`X:num`; a; k; mk_small_numeral wd] X25519_FIELD)
                              (ARITH_RULE(mk_binop `(<=):num->num->bool`
                                 (mk_binop `(+):num->num->num` k (mk_small_numeral wd)) `64`))) tm) THENC
                 ONCE_DEPTH_CONV NUM_ADD_CONV))) th2
        | _ -> failwith "garbage lane" in
    th3 in
  let facts = mapfilter fact defs in
  let bound th =
    let x = rand(lhand(concl th)) in
    let wd = dest_small_numeral(rand(rand(rand(rand(concl th))))) in
    let m = mk_intconst(Num.sub_num (x25519_pow2 wd) (Num.num_of_int 1)) in
    SUBGOAL_THEN (mk_conj(mk_binop `(<=):int->int->bool` `&0:int` (x25519_ival64 x),
                          mk_binop `(<=):int->int->bool` (x25519_ival64 x) m))
      STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[th; INT_POS; INT_OF_NUM_LE] THEN
      MP_TAC(SPECL [lhand(rand(rand(concl th))); rand(rand(rand(concl th)))] MOD_LT_EQ) THEN
      REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      ALL_TAC] in
  (MAP_EVERY (fun th -> ASSUME_TAC th THEN bound th) facts) (asl,w);;

(* The point unpacked into playground1 + 48: X mod 2^255 in ten limbs, carried
   once. *)
let X25519_NEON_00CC = prove
 (parse_term ("!pc stackpointer point X u0 u6 u12 u16 u22 u24 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15. " ^ x25519_hyps ^ " /\\
    aarch32_nowrap point 32 /\\ " ^
    String.concat " /\\ " (map (fun (a,u) -> Printf.sprintf "val(%s:int64) = (X DIV 2 EXP %d) MOD 2 EXP 64" u a) x25519_unpack_loads) ^ "
    ==> ensures aarch32
     (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
          read PC s = word(pc + 0xcc) /\\ read SP s = stackpointer /\\
          read R2 s = point /\\ read R3 s = word_add stackpointer (word 32) /\\
          read Q0 s = word_join (word 16777216:int64) (word 16777216:int64) /\\
          read Q1 s = word_join (word 33554432:int64) (word 33554432:int64) /\\
          read (memory :> bytes64 point) s = u0 /\\
          read (memory :> bytes64 (word_add point (word 6))) s = u6 /\\
          read (memory :> bytes64 (word_add point (word 12))) s = u12 /\\
          read (memory :> bytes64 (word_add point (word 16))) s = u16 /\\
          read (memory :> bytes64 (word_add point (word 22))) s = u22 /\\
          read (memory :> bytes64 (word_add point (word 24))) s = u24 /\\
          " ^ String.concat " /\\ " (map (fun i -> Printf.sprintf "read Q%d s = v%d" i i) (2--15)) ^ ")
     (\\s. read PC s = word(pc + 0x2ac) /\\
          x25519_neon_bounded (&33554432) (&16777472) " ^ x25519_slot_words 80 "s" ^ " /\\
          (x25519_neon_fe " ^ x25519_slot_words 80 "s" ^ " == &(X MOD 2 EXP 255)) (mod &p_25519))
     (MAYCHANGE [PC; R2] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
      MAYCHANGE [memory :> bytes(word_add stackpointer (word 80),40)] ,, MAYCHANGE [events])"),
  REWRITE_TAC[fst X25519_NEON_EXEC; x25519_neon_bounded; INT_ABS_BOUNDS] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X25519_XSTEPS_TAC X25519_NEON_EXEC (1--120) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC X25519_XNORM_CONV THEN REWRITE_TAC[x25519_neon_fe] THEN
  CONV_TAC X25519_XNORM_CONV THEN
  X25519_MASK_FACTS_TAC THEN
  W(fun (asl,w) ->
   let facts = mapfilter (fun (_,th) -> let c = concl th in
     if is_eq c && can (find_term ((=) `X:num`)) (rand c) &&
        (try fst(dest_const(rator(lhand c))) = "ival" with Failure _ -> false) then th else failwith "") asl in
   REWRITE_TAC[X25519_MOD255_SPLIT; GSYM INT_OF_NUM_CLAUSES] THEN
   REWRITE_TAC(map SYM facts)) THEN
  X25519_LIFT_TAC);;

(* x2 = 1, z2 = 0, x3 = x1, z3 = 1. *)
let X25519_NEON_02AC = prove
 (x25519_block_goal 0x2ac 0x320
   [80,"a",x25519_rout]
   [128,"&1",x25519_rout; 176,"&0",x25519_rout; 224,x25519_fe "a",x25519_rout; 272,"&1",x25519_rout]
   [] ["R2";"R6"] [],
  REWRITE_TAC[fst X25519_NEON_EXEC; x25519_neon_bounded; INT_ABS_BOUNDS] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X25519_XSTEPS_TAC X25519_NEON_EXEC (1--29) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC X25519_XNORM_CONV THEN REWRITE_TAC[x25519_neon_fe] THEN
  CONV_TAC X25519_XNORM_CONV THEN
  ASM_REWRITE_TAC[INT_CONG_REFL] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The routine.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The 64 bits of a 32-byte value from byte k. *)
let X25519_BYTES64_AT = prove
 (`!(a:int32) k s. k <= 24
     ==> val(read (memory :> bytes64 (word_add a (word k))) s) =
         (read (memory :> bytes(a,32)) s DIV 2 EXP (8 * k)) MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `32 = k + (8 + (24 - k))` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  MP_TAC(ISPECL [`a:int32`; `k:num`; `read memory s`] READ_BYTES_BOUND) THEN
  MP_TAC(ISPECL [`word_add (a:int32) (word k)`; `8`; `read memory s`] READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`read (bytes (a:int32,k)) (read memory s)`,`b0:num`) THEN
  SPEC_TAC(`read (bytes (word_add (a:int32) (word k),8)) (read memory s)`,`b1:num`) THEN
  SPEC_TAC(`read (bytes (word_add (word_add (a:int32) (word k)) (word 8),24 - k)) (read memory s)`,`b2:num`) THEN
  REPEAT STRIP_TAC THEN
  SIMP_TAC[ONCE_REWRITE_RULE[ADD_SYM] (ONCE_REWRITE_RULE[MULT_SYM] DIV_MULT_ADD); EXP_EQ_0; ARITH_EQ] THEN
  ASM_SIMP_TAC[DIV_LT; ADD_CLAUSES] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT]);;

(* X25519_NEON_LADDER without the code in its postcondition, as a big step
   needs. *)
let X25519_NEON_LADDER_BIG = prove
 (parse_term ("!pc stackpointer nn x. " ^ x25519_hyps ^ "
    ==> ensures aarch32
         (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
              read PC s = word(pc + 0x320) /\\
              " ^ x25519_ladder_inv "255" "s" ^ ")
         (\\s. read PC s = word(pc + 0x17f0) /\\
              " ^ x25519_ladder_inv "0" "s" ^ ")
         (" ^ x25519_ladder_frame ^ ")"),
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC (rand(rator(rand(concl(SPEC_ALL X25519_NEON_LADDER))))) THEN
  CONJ_TAC THENL [SIMP_TAC[]; ASM_SIMP_TAC[X25519_NEON_LADDER]]);;

(* flipladder before any bit. *)
let X25519_LADDER_255 = prove
 (`!x n. ladder_x2 x n 255 = &1 /\ ladder_z2 x n 255 = &0 /\
         ladder_x3 x n 255 = &x rem &p_25519 /\ ladder_z3 x n 255 = &1`,
  REWRITE_TAC[ladder_x2; ladder_z2; ladder_x3; ladder_z3; SUB_REFL; flipladder]);;

(* The clamped scalar, from its words, and its bit 255, 0. *)
let x25519_nn = parse_term("2 EXP 254 + (" ^ x25519_scalar_n ^ ") MOD 2 EXP 254 - (" ^ x25519_scalar_n ^ ") MOD 8");;

let X25519_NN_TOP = prove
 (mk_eq(mk_binop `DIV` x25519_nn `2 EXP 255`, `0`),
  SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  MATCH_MP_TAC(ARITH_RULE `a < 2 EXP 254 ==> 2 EXP 254 + a - b < 2 EXP 255`) THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

let x25519_qs_at k = map (fun i -> parse_term(Printf.sprintf "read Q%d s%d" i k));;

(* The core's frame, with its stack region. *)
let x25519_core_frame_at region =
  "MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
   MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
   MAYCHANGE [memory :> bytes(res:int32,32); memory :> bytes(" ^ region ^ ")] ,, MAYCHANGE [events]";;

let x25519_core_frame = x25519_core_frame_at "stackpointer:int32,736";;

(* The routine from its aligned frame to its epilogue, in blocks: the
   prologue, the unpack, the ladder's initial state and its 255 bits, the
   inversion, and the freeze, whose output X25519_NEON_RESULT shows is
   rfcx25519. *)
let X25519_NEON_CORE =
  let nn = x25519_nn in
  let x2 = vsubst [nn,`nn:num`] `ladder_x2 (X MOD 2 EXP 255) nn 0`
  and z2 = vsubst [nn,`nn:num`] `ladder_z2 (X MOD 2 EXP 255) nn 0` in
  let inv255 = vsubst [nn,`nn:num`; `X MOD 2 EXP 255`,`x:num`]
                 (parse_term (x25519_ladder_inv "255" "s3")) in
  prove
   (parse_term ("!pc stackpointer res scalar point n X c4 c5 c6 c7 c8 c9 c10 c11 c12 lr. " ^ x25519_hyps ^ " /\\
      aarch32_nowrap res 32 /\\ aarch32_nowrap scalar 32 /\\ aarch32_nowrap point 32 /\\
      nonoverlapping (scalar,32) (stackpointer,736) /\\ nonoverlapping (point,32) (stackpointer,736) /\\
      nonoverlapping (res,32) (word pc,0x2094) /\\ nonoverlapping (res,32) (stackpointer,736)
      ==> ensures aarch32
       (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
            read PC s = word(pc + 0x10) /\\ read SP s = stackpointer /\\
            read R0 s = res /\\ read R1 s = scalar /\\ read R2 s = point /\\
            read R4 s = c4 /\\ read R5 s = c5 /\\ read R6 s = c6 /\\ read R7 s = c7 /\\
            read R8 s = c8 /\\ read R9 s = c9 /\\ read R10 s = c10 /\\ read R11 s = c11 /\\
            read R12 s = c12 /\\ read LR s = lr /\\
            read (memory :> bytes(scalar,32)) s = n /\\ read (memory :> bytes(point,32)) s = X)
       (\\s. read PC s = word(pc + 0x206c) /\\ read SP s = stackpointer /\\
            " ^ x25519_saved_facts "s" ^ " /\\
            read (memory :> bytes(res,32)) s = rfcx25519(n,X))
       (" ^ x25519_core_frame ^ ")"),
    REWRITE_TAC[fst X25519_NEON_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    (* The scalar and the point as the 64-bit words the code loads. *)
    MAP_EVERY (fun i -> ABBREV_TAC (mk_eq(mk_var("e" ^ string_of_int i,`:int64`),
      if i = 0 then `read (memory :> bytes64 scalar) s0`
      else vsubst [mk_small_numeral (8 * i),`k:num`]
             `read (memory :> bytes64 (word_add scalar (word k))) s0`))) (0--3) THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[X25519_BYTES64_COMBINE] o
      check (fun th -> can (find_term ((=) `n:num`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    MAP_EVERY (fun (a,u) ->
      let k = a / 8 in
      let t = if k = 0 then `read (memory :> bytes64 point) s0`
              else vsubst [mk_small_numeral k,`k:num`]
                     `read (memory :> bytes64 (word_add point (word k))) s0` in
      MP_TAC(CONV_RULE(LAND_CONV(REWRITE_CONV[WORD_ADD_0]) THENC ONCE_DEPTH_CONV NUM_MULT_CONV)
               (MP (SPECL [`point:int32`; mk_small_numeral k; `s0:aarch32state`] X25519_BYTES64_AT)
                   (ARITH_RULE(mk_binop `(<=):num->num->bool` (mk_small_numeral k) `24`)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ABBREV_TAC (mk_eq(mk_var(u,`:int64`), t))) x25519_unpack_loads THEN
    (* The prologue, the unpack, and the ladder's initial state. *)
    MP_TAC(SPECL ([`pc:num`; `stackpointer:int32`; `res:int32`; `scalar:int32`; `point:int32`] @
                  map (fun i -> mk_var("e" ^ string_of_int i,`:int64`)) (0--3) @
                  map (fun i -> mk_var("c" ^ string_of_int i,`:int32`)) (4--12) @
                  [`lr:int32`] @ x25519_qs_at 0 (0--3)) X25519_NEON_0010) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC X25519_NEON_EXEC "s1" THEN
    MP_TAC(SPECL ([`pc:num`; `stackpointer:int32`; `point:int32`; `X:num`] @
                  map (fun (_,u) -> mk_var(u,`:int64`)) x25519_unpack_loads @ x25519_qs_at 1 (2--15))
                 X25519_NEON_00CC) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC X25519_NEON_EXEC "s2" THEN
    X25519_NAME_SLOTS_TAC 2 [80] THEN
    X25519_BLOCK_STEP_TAC X25519_NEON_02AC [] [x25519_names 2 80] 3 [128;176;224;272] THEN
    (* The ladder. *)
    SUBGOAL_THEN inv255 ASSUME_TAC THENL
     [ASM_REWRITE_TAC[X25519_LADDER_255; X25519_NN_TOP; INT_CONG_RREM; MOD_0] THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(FIRST_ASSUM(ACCEPT_TAC o MATCH_MP X25519_BOUNDED_WEAKEN)) THEN
      MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC (x25519_fe_of 2 80) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`; `stackpointer:int32`; nn; `X MOD 2 EXP 255`] X25519_NEON_LADDER_BIG) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC X25519_NEON_EXEC "s4" THEN
    TRY(REWRITE_TAC[X25519_NN_TOP; MOD_0] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN NO_TAC) THEN
    (* The inversion and the freeze. *)
    MP_TAC(SPECL [`pc:num`; `stackpointer:int32`; x2; z2] X25519_NEON_INVERSION) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC X25519_NEON_EXEC "s5" THEN
    X25519_NAME_SLOTS_TAC 5 [176] THEN
    MP_TAC(SPECL ([`pc:num`; `stackpointer:int32`; `res:int32`] @
                  map (fun i -> mk_var("m5_176_" ^ string_of_int i,`:int64`)) (0--4)) X25519_NEON_FREEZE) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC X25519_NEON_EXEC "s6" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC X25519_NEON_RESULT THEN EXISTS_TAC x2 THEN EXISTS_TAC z2 THEN
    ASM_REWRITE_TAC[INT_CONG_REFL] THEN
    MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC (x25519_fe_of 5 176) THEN ASM_REWRITE_TAC[]);;

(* The aligned frame within the 832 bytes below the caller's sp: the vpush
   takes the top 64, and sp less 800 rounded down to 32 starts at most 32
   bytes above sp - 832, so its 736 bytes end at or below the vpush's. The
   step's address conversions match a region by its base's numeral offset,
   which X25519_SUB832 gives the frame's. *)
let X25519_SUB832 = WORD_BLAST
  `word_sub (x:int32) (word 832) = word_add x (word 4294966464)`;;

let X25519_FP_VAL = prove
 (`!sp:int32. aarch32_nowrap (word_sub sp (word 832)) 832
   ==> val(word_and (word_add sp (word 4294966496)) (word 4294967264)) =
       (val(word_sub sp (word 832)) + 32) -
       (val(word_sub sp (word 832)) + 32) MOD 32`,
  GEN_TAC THEN REWRITE_TAC[aarch32_nowrap] THEN
  ABBREV_TAC `b = word_sub (sp:int32) (word 832)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_add (sp:int32) (word 4294966496) = word_add b (word 32)`
  SUBST1_TAC THENL
   [EXPAND_TAC "b" THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (b:int32) (word 32)) = val b + 32` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD_CASES; DIMINDEX_32; VAL_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `x = word_add (b:int32) (word 32)` THEN
  SUBGOAL_THEN `word_and (x:int32) (word 4294967264) =
                word_sub x (word_and x (word(2 EXP 5 - 1)))` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_AND_MASK_WORD] THEN
  ASM_REWRITE_TAC[MOD_LE] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X25519_FRAME_FACTS = prove
 (`!(sp:int32) a l.
     aarch32_nowrap (word_sub sp (word 832)) 832
     ==> aligned 32 (word_and (word_add sp (word 4294966496)) (word 4294967264)) /\
         aarch32_nowrap (word_and (word_add sp (word 4294966496)) (word 4294967264)) 736 /\
         contained (word_and (word_add sp (word 4294966496)) (word 4294967264),736)
                   (word_add sp (word 4294966464),768) /\
         nonoverlapping (word_add sp (word 4294967232),64)
                        (word_and (word_add sp (word 4294966496)) (word 4294967264),736) /\
         (nonoverlapping (a,l) (word_sub sp (word 832),832)
          ==> nonoverlapping (a,l)
                (word_and (word_add sp (word 4294966496)) (word 4294967264),736) /\
              nonoverlapping (a,l) (word_add sp (word 4294967232),64))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X25519_FP_VAL) THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SUBGOAL_THEN `word_add (sp:int32) (word 4294967232) =
                word_add (word_sub sp (word 832)) (word 768)` SUBST1_TAC THENL
   [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  ABBREV_TAC `fp = word_and (word_add (sp:int32) (word 4294966496)) (word 4294967264)` THEN
  ABBREV_TAC `b = word_sub (sp:int32) (word 832)` THEN
  REWRITE_TAC[aarch32_nowrap] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `val(word_add (b:int32) (word 768)) = val b + 768` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD_CASES; DIMINDEX_32; VAL_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `val(b:int32) + 32` (MATCH_MP DIVISION (ARITH_RULE `~(32 = 0)`))) THEN
  ABBREV_TAC `r = (val(b:int32) + 32) MOD 32` THEN
  ABBREV_TAC `q = (val(b:int32) + 32) DIV 32` THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add (sp:int32) (word 4294966464) = b` SUBST1_TAC THENL
   [EXPAND_TAC "b" THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
  REWRITE_TAC[nonoverlapping; contained; aligned; DIMINDEX_32] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC(NUM_REDUCE_CONV THENC DIVIDES_CONV);
    REWRITE_TAC[divides] THEN EXISTS_TAC `q:num` THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    MATCH_MP_TAC CONTAINED_MODULO_SIMPLE THEN ASM_ARITH_TAC;
    MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN DISJ2_TAC THEN ASM_ARITH_TAC;
    DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC NONOVERLAPPING_MODULO_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`val(a:int32)`; `l:num`; `val(b:int32)`; `832`] THEN
    ASM_REWRITE_TAC[CONTAINED_MODULO_REFL; LE_REFL] THEN
    MATCH_MP_TAC CONTAINED_MODULO_SIMPLE THEN ASM_ARITH_TAC]);;

(* The core's frame, at the aligned frame fp, widened to the 768 bytes below
   the vpush's, so a big step over it keeps the saved d8-d15. *)
let x25519_core_frame_wide = parse_term
 ("(" ^ x25519_core_frame_at "fp:int32,736" ^ ") subsumed (" ^
  x25519_core_frame_at "word_add (stackpointer:int32) (word 4294966464),768" ^ ")");;

(* The routine as rind calls it: X25519_NEON_CORE between the frame's setup
   and its teardown, which restores what the AAPCS keeps, sp, r4-r11 from
   the frame and d8-d15 from the vpush. The frame is the 832 bytes below sp,
   of which the routine uses at most 828. *)
let X25519_NEON_SUBROUTINE_CORRECT = prove
 (`!res scalar n point X pc stackpointer returnaddress.
    aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
    aarch32_nowrap (word pc) 0x2094 /\ aarch32_nowrap res 32 /\
    aarch32_nowrap scalar 32 /\ aarch32_nowrap point 32 /\
    aarch32_nowrap (word_sub stackpointer (word 832)) 832 /\
    nonoverlapping (word pc,0x2094) (word_sub stackpointer (word 832),832) /\
    nonoverlapping (res,32) (word_sub stackpointer (word 832),832) /\
    nonoverlapping (scalar,32) (word_sub stackpointer (word 832),832) /\
    nonoverlapping (point,32) (word_sub stackpointer (word 832),832) /\
    nonoverlapping (res,32) (word pc,0x2094)
    ==> ensures aarch32
         (\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\
              read PC s = word pc /\ read SP s = stackpointer /\
              read LR s = returnaddress /\
              C_ARGUMENTS [res; scalar; point] s /\
              read (memory :> bytes(scalar,32)) s = n /\
              read (memory :> bytes(point,32)) s = X)
         (\s. read PC s = returnaddress /\
              read (memory :> bytes(res,32)) s = rfcx25519(n,X))
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,32);
                     memory :> bytes(word_sub stackpointer (word 832),832)])`,
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; C_ARGUMENTS;
              fst X25519_NEON_EXEC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                       STRIP_ASSUME_TAC(REWRITE_RULE[X25519_SUB832] th)) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
    [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `R11`; `Q4`; `Q5`; `Q6`; `Q7`] THEN
  ENSURES_INIT_TAC "s0" THEN
  (* vpush, the caller's sp into r12, and sp aligned down. *)
  AARCH32_STEPS_TAC X25519_NEON_EXEC (1--4) THEN
  MAP_EVERY (fun (a,l) ->
      MP_TAC(SPECL [`stackpointer:int32`; a; l] X25519_FRAME_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`word pc:int32`,`8340`; `res:int32`,`32`; `scalar:int32`,`32`;
    `point:int32`,`32`] THEN
  ABBREV_TAC `fp = word_and (word_add stackpointer (word 4294966496))
                            (word 4294967264):int32` THEN
  SUBGOAL_THEN x25519_core_frame_wide ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC) THEN
    REWRITE_TAC[SUBSUMED_REFL; MAYCHANGE; SEQ_ID] THEN
    MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN ASM_REWRITE_TAC[GSYM contained];
    ALL_TAC] THEN
  MP_TAC(SPECL ([`pc:num`; `fp:int32`; `res:int32`; `scalar:int32`; `point:int32`;
                 `n:num`; `X:num`] @
                map (fun i -> mk_var("init_R" ^ string_of_int i,`:int32`)) (4--11) @
                [`word_add stackpointer (word 4294967232):int32`;
                 `returnaddress:int32`]) X25519_NEON_CORE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = x25519_core_frame_wide
    then DISCH_THEN(MP_TAC o MATCH_MP ENSURES_FRAME_SUBSUMED o CONJ th)
    else failwith "") THEN
  AARCH32_BIGSTEP_TAC X25519_NEON_EXEC "s5" THEN
  (* The caller's registers reloaded, sp restored, vpop, and bx lr. *)
  AARCH32_STEPS_TAC X25519_NEON_EXEC (6--15) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN
  REWRITE_TAC[X25519_SUB832] THEN MONOTONE_MAYCHANGE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The branch and memory-access trace.                                       *)
(* ------------------------------------------------------------------------- *)

(* Keep the symbolic state small by forgetting the vector and memory
   values that the trace does not need. Preserve a spill only when it
   holds a public counter, stack pointer, or return address. *)
let X25519_TRACE_STEPS_TAC saved ns =
  let memory = `memory` in
  let discard th =
    x25519_isq_th th ||
    try
      let c = lhand(lhand(concl th)) in
      is_binary ":>" c && lhand c = memory &&
      not (mem c saved)
    with Failure _ -> false in
  MAP_EVERY (fun i ->
    AARCH32_STEPS_TAC X25519_NEON_EXEC [i] THEN
    DISCARD_ASSUMPTIONS_TAC discard) ns;;

let X25519_NEON_LADDER_BODY_SAFE = prove
 (parse_term ("exists f_events. !pc stackpointer i e. " ^ x25519_hyps ^ " /\\ i < 255
    ==> ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
           read PC s = word(pc + 0x320) /\\ read SP s = stackpointer /\\
           read R1 s = word_add stackpointer (word 704) /\\
           read R3 s = word_add stackpointer (word 32) /\\ read R5 s = word i /\\
           read events s = e)
      (\\s. read PC s = word(pc + 0x17ec) /\\ read SP s = stackpointer /\\
           read R1 s = word_add stackpointer (word 704) /\\
           read R3 s = word_add stackpointer (word 32) /\\
           read R5 s = word_sub (word i) (word 1) /\\
           ((read NF s <=> read VF s) <=> 0 < i) /\\
           exists e2. read events s = APPEND e2 e /\\ e2 = f_events pc stackpointer i /\\
             memaccess_inbounds e2 [stackpointer,736] [stackpointer,736])
      (" ^ x25519_ladder_frame ^ ")"),
  REWRITE_TAC[fst X25519_NEON_EXEC] THEN META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC (1--2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP X25519_SCALAR_INDEX (ASSUME `i < 255`)]) THEN
  X25519_TRACE_STEPS_TAC [`memory :> bytes32 (word_add stackpointer (word 488))`] (3--((0x17ec - 0x320) / 4)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[X25519_LOOP_FLAGS] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* The model prepends events. Each branch event comes before its body's
   accesses, and ENUMERATEL puts the latest iteration first. *)
let x25519_counted_events = new_definition
 `x25519_counted_events pc head edge count (body:num->aarch32_uarch_event list) i =
   CONS (EventJump (word(pc + edge),
                    word(if i + 1 < count then pc + head else pc + edge + 4)))
        (body (count - (i + 1)))`;;

let X25519_NEON_LADDER_SAFE = prove
 (parse_term ("!pc stackpointer. " ^ x25519_hyps ^ "
    ==> ?delta. !e. ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
           read PC s = word(pc + 0x320) /\\ read SP s = stackpointer /\\
           read R1 s = word_add stackpointer (word 704) /\\
           read R3 s = word_add stackpointer (word 32) /\\ read R5 s = word 254 /\\
           read events s = e)
      (\\s. read PC s = word(pc + 0x17f0) /\\ read events s = APPEND delta e /\\
           memaccess_inbounds delta [stackpointer,736] [stackpointer,736])
      (" ^ x25519_ladder_frame ^ ")"),
  let trace = `x25519_counted_events pc 0x320 0x17ec 255
                 (body pc (stackpointer:int32)):num->aarch32_uarch_event list` in
  REPEAT STRIP_TAC THEN
  MP_TAC X25519_NEON_LADDER_BODY_SAFE THEN
  DISCH_THEN(X_CHOOSE_THEN
    `body:num->int32->num->aarch32_uarch_event list` (LABEL_TAC "body")) THEN
  EXISTS_TAC (mk_icomb(mk_icomb(`ENUMERATEL`,`255`),trace)) THEN
  GEN_TAC THEN REWRITE_TAC[fst X25519_NEON_EXEC] THEN
  ENSURES_WHILE_UP2_TAC `255` `pc + 0x320` `pc + 0x17f0`
    (vsubst [trace,`tr:num->aarch32_uarch_event list`]
     `\i s. read SP s = stackpointer /\
            read R1 s = word_add stackpointer (word 704) /\
            read R3 s = word_add stackpointer (word 32) /\
            read R5 s = word_sub (word (255 - i)) (word 1) /\
            read events s = APPEND (ENUMERATEL i tr) e /\
            memaccess_inbounds (ENUMERATEL i tr) [stackpointer,736] [stackpointer,736]`) THEN
  REWRITE_TAC[SUB_0; CONJUNCT1 ENUMERATEL; APPEND; ARITH; WORD_REDUCE_CONV
    `word_sub (word 255) (word 1):int32`] THEN
  REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `255 - i = (255 - (i + 1)) + 1` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `255 - (i + 1) < 255` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    REMOVE_THEN "body" (MP_TAC o SPECL
      [`pc:num`; `stackpointer:int32`; `255 - (i + 1)`; `read events s0`]) THEN
    ASM_REWRITE_TAC[X25519_WORD_SUC_SUB] THEN AARCH32_BIGSTEP_TAC X25519_NEON_EXEC "s1" THEN
    TRY (REWRITE_TAC[X25519_WORD_SUC_SUB] THEN NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      let l = lhs(concl th) in
      if is_var l && type_of l = `:aarch32_uarch_event list` then SUBST_ALL_TAC th
      else failwith "expected a trace equality") THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `0 < 255 - (i + 1) <=> i + 1 < 255`]) THEN
    DISJ_CASES_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
      (SPEC `i + 1 < 255` EXCLUDED_MIDDLE) THEN
    AARCH32_STEPS_TAC X25519_NEON_EXEC [2] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ENUMERATEL_ADD1; x25519_counted_events; APPEND; GSYM APPEND_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN
    ONCE_REWRITE_TAC[MEMACCESS_INBOUNDS_CONS] THEN
    ASM_REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND; memaccess_inbounds_def; ALL];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* One square and its decrement, up to the public back edge. *)
let X25519_NEON_SQUARE_BODY_SAFE = prove
 (parse_term ("exists f_events. !pc stackpointer i e. " ^ x25519_hyps ^ " /\\ i + 1 < 2 EXP 31
    ==> ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
           read PC s = word(pc + 0x18c4) /\\ read SP s = stackpointer /\\
           read R3 s = word_add stackpointer (word 32) /\\
           read R5 s = word(i + 1) /\\ read events s = e)
      (\\s. read PC s = word(pc + 0x1bb8) /\\ read SP s = stackpointer /\\
           read R3 s = word_add stackpointer (word 32) /\\ read R5 s = word i /\\
           read CF s /\\ (read ZF s <=> i = 0) /\\
           exists e2. read events s = APPEND e2 e /\\ e2 = f_events pc stackpointer /\\
             memaccess_inbounds e2 [stackpointer,736] [stackpointer,736])
      (" ^ x25519_sq_frame ^ ")"),
  REWRITE_TAC[fst X25519_NEON_EXEC] THEN META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X25519_TRACE_STEPS_TAC [] (1--((0x1bb8 - 0x18c4) / 4)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[X25519_WORD_SUC_SUB] THEN
  SUBGOAL_THEN `i + 1 < 2 EXP 32 /\ i < 2 EXP 32` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; GSYM INT_OF_NUM_ADD; INT_ARITH `(x + &1) - &1 = x:int`] THEN
  REWRITE_TAC[ARITH_RULE `1 <= i + 1`] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let X25519_NEON_SQUARES_SAFE = prove
 (parse_term ("!pc stackpointer count. " ^ x25519_hyps ^ " /\\ 0 < count /\\ count < 2 EXP 31
    ==> ?delta. !e. ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
           read PC s = word(pc + 0x18c4) /\\ read SP s = stackpointer /\\
           read R3 s = word_add stackpointer (word 32) /\\
           read R5 s = word count /\\ read events s = e)
      (\\s. read PC s = word(pc + 0x1bbc) /\\ read events s = APPEND delta e /\\
           memaccess_inbounds delta [stackpointer,736] [stackpointer,736])
      (" ^ x25519_sq_frame ^ ")"),
  let trace = `x25519_counted_events pc 0x18c4 0x1bb8 count
                 (\j. body pc (stackpointer:int32)):num->aarch32_uarch_event list` in
  REPEAT STRIP_TAC THEN
  MP_TAC X25519_NEON_SQUARE_BODY_SAFE THEN
  DISCH_THEN(X_CHOOSE_THEN
    `body:num->int32->aarch32_uarch_event list` (LABEL_TAC "body")) THEN
  EXISTS_TAC (mk_icomb(mk_icomb(`ENUMERATEL`,`count:num`),trace)) THEN
  GEN_TAC THEN REWRITE_TAC[fst X25519_NEON_EXEC] THEN
  ENSURES_WHILE_UP2_TAC `count:num` `pc + 0x18c4` `pc + 0x1bbc`
    (vsubst [trace,`tr:num->aarch32_uarch_event list`]
     `\i s. read SP s = stackpointer /\
            read R3 s = word_add stackpointer (word 32) /\
            read R5 s = word (count - i) /\
            read events s = APPEND (ENUMERATEL i tr) e /\
            memaccess_inbounds (ENUMERATEL i tr) [stackpointer,736] [stackpointer,736]`) THEN
  ASM_REWRITE_TAC[SUB_0; CONJUNCT1 ENUMERATEL; APPEND; ARITH_RULE `~(count = 0) <=> 0 < count`] THEN
  REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `count - i = (count - (i + 1)) + 1` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `count - (i + 1) + 1 < 2 EXP 31` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    REMOVE_THEN "body" (MP_TAC o SPECL
      [`pc:num`; `stackpointer:int32`; `count - (i + 1)`; `read events s0`]) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC X25519_NEON_EXEC "s1" THEN
    FIRST_X_ASSUM(fun th ->
      let l = lhs(concl th) in
      if is_var l && type_of l = `:aarch32_uarch_event list` then SUBST_ALL_TAC th
      else failwith "expected a trace equality") THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `count - (i + 1) = 0 <=> ~(i + 1 < count)`]) THEN
    DISJ_CASES_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
      (SPEC `i + 1 < count` EXCLUDED_MIDDLE) THEN
    AARCH32_STEPS_TAC X25519_NEON_EXEC [2] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ENUMERATEL_ADD1; x25519_counted_events; APPEND; GSYM APPEND_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN
    ONCE_REWRITE_TAC[MEMACCESS_INBOUNDS_CONS] THEN
    ASM_REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND; memaccess_inbounds_def; ALL];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* The round selects one of four public input slots for the multiplication. *)
let x25519_multiply_safe input = prove
 (parse_term (Printf.sprintf "!pc stackpointer. %s
    ==> ?delta. !e. ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
           read PC s = word(pc + 0x1bbc) /\\ read SP s = stackpointer /\\
           read R3 s = word_add stackpointer (word 32) /\\
           read R2 s = word_add stackpointer (word %d) /\\ read events s = e)
      (\\s. read PC s = word(pc + 0x1eac) /\\ read events s = APPEND delta e /\\
           memaccess_inbounds delta [stackpointer,736] [stackpointer,736])
      (MAYCHANGE [PC; R2; R5; R6] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 176),40);
                  memory :> bytes(word_add stackpointer (word 416),40)] ,, MAYCHANGE [events])"
    x25519_hyps input),
  REWRITE_TAC[fst X25519_NEON_EXEC] THEN REPEAT STRIP_TAC THEN
  META_EXISTS_TAC THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X25519_TRACE_STEPS_TAC [] (1--((0x1eac - 0x1bbc) / 4)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_E2_TAC(ref [`pc:num`; `stackpointer:int32`]); DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let x25519_multiply_traces =
  map (fun input -> input,x25519_multiply_safe input) [80;128;176;368];;

(* The round number fixes the predicated selects, the squaring count, and
   the two optional copies. The squaring theorem skips its public loop. *)
let x25519_round_safe round =
  let count,input,copy,copyback = x25519_rounds.(round) in
  let first = (0x18c4 - 0x1814) / 4 in
  let copy_count = 2 + (if copy = 0 then 0 else 8) in
  let copyback_count = 2 + (if copyback then 8 else 0) in
  prove
   (parse_term (Printf.sprintf "!pc stackpointer. %s
     ==> ?delta. !e. ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
           read PC s = word(pc + 0x1814) /\\ read SP s = stackpointer /\\
           read R3 s = word_add stackpointer (word 32) /\\ read R1 s = word %d /\\
           read events s = e)
      (\\s. read PC s = word(pc + %d) /\\ read R1 s = word %d /\\
           read events s = APPEND delta e /\\
           memaccess_inbounds delta [stackpointer,736] [stackpointer,736])
      (%s)" x25519_hyps round (if round < 11 then 0x1814 else 0x1f08)
           (round + 1) x25519_inv_frame),
    REWRITE_TAC[fst X25519_NEON_EXEC] THEN REPEAT STRIP_TAC THEN
    (if count = 0 then ALL_TAC else
     MP_TAC(SPECL [`pc:num`; `stackpointer:int32`; mk_small_numeral count]
       X25519_NEON_SQUARES_SAFE) THEN
     ASM_REWRITE_TAC[ARITH] THEN
     DISCH_THEN(X_CHOOSE_THEN `squares:aarch32_uarch_event list` (LABEL_TAC "squares"))) THEN
    MP_TAC(SPECL [`pc:num`; `stackpointer:int32`] (assoc input x25519_multiply_traces)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `multiply:aarch32_uarch_event list` (LABEL_TAC "multiply")) THEN
    META_EXISTS_TAC THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    (if copy = 0 then ALL_TAC else
     MP_TAC(SPECL [`stackpointer:int32`; mk_small_numeral copy] X25519_SLOT_NONZERO) THEN
     ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC) THEN
    X25519_TRACE_STEPS_TAC [] (1--first) THEN
    (if count = 0 then ALL_TAC else
     REMOVE_THEN "squares" (MP_TAC o SPEC (parse_term(Printf.sprintf "read events s%d" first))) THEN
     ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC X25519_NEON_EXEC ("s" ^ string_of_int(first + 1))) THEN
    let k = first + (if count = 0 then 0 else 1) in

    REMOVE_THEN "multiply" (MP_TAC o SPEC (parse_term(Printf.sprintf "read events s%d" k))) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC X25519_NEON_EXEC ("s" ^ string_of_int(k + 1)) THEN
    let k = k + 1 in
    X25519_TRACE_STEPS_TAC [] ((k+1)--(k+copy_count+copyback_count+3)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXISTS_E2_TAC(ref [`pc:num`; `stackpointer:int32`; `squares:aarch32_uarch_event list`;
                        `multiply:aarch32_uarch_event list`]);
      DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let x25519_rounds_safe = Array.init 12 x25519_round_safe;;

let X25519_NEON_INVERSION_SAFE = prove
 (parse_term ("!pc stackpointer. " ^ x25519_hyps ^ "
    ==> ?delta. !e. ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
           read PC s = word(pc + 0x17f0) /\\ read SP s = stackpointer /\\
           read R3 s = word_add stackpointer (word 32) /\\ read events s = e)
      (\\s. read PC s = word(pc + 0x1f08) /\\ read events s = APPEND delta e /\\
           memaccess_inbounds delta [stackpointer,736] [stackpointer,736])
      (" ^ x25519_inv_frame ^ ")"),
  let round_label i = "round" ^ string_of_int i
  and delta i = mk_var("round_events_" ^ string_of_int i,`:aarch32_uarch_event list`) in
  REWRITE_TAC[fst X25519_NEON_EXEC] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun i ->
    MP_TAC(SPECL [`pc:num`; `stackpointer:int32`] x25519_rounds_safe.(i)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN (delta i) (LABEL_TAC (round_label i)))) (0--11) THEN
  META_EXISTS_TAC THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X25519_TRACE_STEPS_TAC [] (1--((0x1814 - 0x17f0) / 4)) THEN
  MAP_EVERY (fun i ->
    REMOVE_THEN (round_label i) (MP_TAC o SPEC (parse_term(Printf.sprintf "read events s%d" (i + 9)))) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC X25519_NEON_EXEC ("s" ^ string_of_int(i + 10))) (0--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_E2_TAC(ref ([`pc:num`; `stackpointer:int32`] @ map delta (0--11)));
    REWRITE_TAC[GSYM APPEND_ASSOC; MEMACCESS_INBOUNDS_APPEND] THEN
    REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE DISCHARGE_MEMACCESS_INBOUNDS_TAC)]);;

let X25519_NEON_SETUP_SAFE = prove
 (parse_term ("!pc stackpointer res scalar point. " ^ x25519_hyps ^ " /\\
    aarch32_nowrap scalar 32 /\\ aarch32_nowrap point 32 /\\
    nonoverlapping (scalar,32) (stackpointer,736) /\\ nonoverlapping (point,32) (stackpointer,736)
    ==> ?delta. !savedsp returnaddress e. ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
           read PC s = word(pc + 0x10) /\\ read SP s = stackpointer /\\
           C_ARGUMENTS [res; scalar; point] s /\\ read R12 s = savedsp /\\
           read LR s = returnaddress /\\ read events s = e)
      (\\s. read PC s = word(pc + 0x320) /\\ read SP s = stackpointer /\\ read R0 s = res /\\
           read R1 s = word_add stackpointer (word 704) /\\
           read R3 s = word_add stackpointer (word 32) /\\ read R5 s = word 254 /\\
           read (memory :> bytes32(word_add stackpointer (word 480))) s = savedsp /\\
           read (memory :> bytes32(word_add stackpointer (word 484))) s = returnaddress /\\
           read events s = APPEND delta e /\\
           memaccess_inbounds delta [scalar,32; point,32; stackpointer,736] [stackpointer,736])
      (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE [memory :> bytes(stackpointer,736)] ,, MAYCHANGE [events])"),
  REWRITE_TAC[C_ARGUMENTS; fst X25519_NEON_EXEC] THEN REPEAT STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X25519_TRACE_STEPS_TAC
   [`memory :> bytes32(word_add stackpointer (word 480))`;
    `memory :> bytes32(word_add stackpointer (word 484))`] (1--((0x320 - 0x10) / 4)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_E2_TAC(ref [`pc:num`; `stackpointer:int32`; `scalar:int32`; `point:int32`]);
    DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let X25519_NEON_FREEZE_SAFE = prove
 (parse_term ("!pc stackpointer res. " ^ x25519_hyps ^ " /\\
    aarch32_nowrap res 32 /\\
    nonoverlapping (res,32) (word pc,0x2094) /\\ nonoverlapping (res,32) (stackpointer,736)
    ==> ?delta. !e. ensures aarch32
      (\\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\\
           read PC s = word(pc + 0x1f08) /\\ read SP s = stackpointer /\\ read R0 s = res /\\
           read R3 s = word_add stackpointer (word 32) /\\ read events s = e)
      (\\s. read PC s = word(pc + 0x206c) /\\ read events s = APPEND delta e /\\
           memaccess_inbounds delta [stackpointer,736] [res,32])
      (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11] ,,
       MAYCHANGE [memory :> bytes(res,32)] ,, MAYCHANGE [events])"),
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst X25519_NEON_EXEC] THEN REPEAT STRIP_TAC THEN
  META_EXISTS_TAC THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC (1--11) THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC X25519_NEON_EXEC [n] THEN X25519_GPR_ABBREV_TAC n) (12--67) THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC (68--89) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_E2_TAC(ref [`pc:num`; `stackpointer:int32`; `res:int32`]);
    DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

(* The caller's registers and all buffer contents are unconstrained. Only
   the three pointers, code location, return address and SP fix the trace. *)
let X25519_NEON_SUBROUTINE_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!res scalar point pc stackpointer returnaddress.
    aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
    aarch32_nowrap (word pc) 0x2094 /\ aarch32_nowrap res 32 /\
    aarch32_nowrap scalar 32 /\ aarch32_nowrap point 32 /\
    aarch32_nowrap (word_sub stackpointer (word 832)) 832 /\
    nonoverlapping (word pc,0x2094) (word_sub stackpointer (word 832),832) /\
    nonoverlapping (res,32) (word_sub stackpointer (word 832),832) /\
    nonoverlapping (scalar,32) (word_sub stackpointer (word 832),832) /\
    nonoverlapping (point,32) (word_sub stackpointer (word 832),832) /\
    nonoverlapping (res,32) (word pc,0x2094)
    ==> ?delta. !e. ensures aarch32
         (\s. aligned_bytes_loaded s (word pc) x25519_neon_mc /\
              read PC s = word pc /\ read SP s = stackpointer /\
              read LR s = returnaddress /\ C_ARGUMENTS [res; scalar; point] s /\ read events s = e)
         (\s. read PC s = returnaddress /\ read events s = APPEND delta e /\
              memaccess_inbounds delta [scalar,32; point,32; word_sub stackpointer (word 832),832]
                 [res,32; word_sub stackpointer (word 832),832])
         (\s s'. T)`,
  let stack = `stackpointer:int32` and pc = `pc:num` and fp = `fp:int32` in
  let setup = `setup:aarch32_uarch_event list`
  and ladder = `ladder:aarch32_uarch_event list`
  and invert = `invert:aarch32_uarch_event list`
  and freeze = `freeze:aarch32_uarch_event list` in
  let take name witness th args =
    MP_TAC(SPECL args th) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN witness (LABEL_TAC name)) in
  let use name n m args =
    REMOVE_THEN name (MP_TAC o SPECL (args @ [parse_term(Printf.sprintf "read events s%d" n)])) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS] THEN AARCH32_BIGSTEP_TAC X25519_NEON_EXEC ("s" ^ string_of_int m) in
  REWRITE_TAC[C_ARGUMENTS; fst X25519_NEON_EXEC] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                       STRIP_ASSUME_TAC(REWRITE_RULE[X25519_SUB832] th)) THEN
  MAP_EVERY (fun (a,l) -> MP_TAC(SPECL [stack;a;l] X25519_FRAME_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`word pc:int32`,`8340`; `res:int32`,`32`; `scalar:int32`,`32`; `point:int32`,`32`] THEN
  ABBREV_TAC `fp = word_and (word_add stackpointer (word 4294966496))
                            (word 4294967264):int32` THEN
  SUBGOAL_THEN `contained (fp:int32,736) (word_add stackpointer (word 4294966464),832)`
    ASSUME_TAC THENL
   [MP_TAC(ASSUME `contained (fp:int32,736) (word_add stackpointer (word 4294966464),768)`) THEN
    REWRITE_TAC[contained] THEN DISCH_TAC THEN MATCH_MP_TAC CONTAINED_MODULO_TRANS THEN
    MAP_EVERY EXISTS_TAC [`val(word_add (stackpointer:int32) (word 4294966464))`; `768`] THEN
    ASM_REWRITE_TAC[CONTAINED_MODULO_REFL; ARITH];
    ALL_TAC] THEN
  take "setup" setup X25519_NEON_SETUP_SAFE [pc;fp;`res:int32`;`scalar:int32`;`point:int32`] THEN
  take "ladder" ladder X25519_NEON_LADDER_SAFE [pc;fp] THEN
  take "invert" invert X25519_NEON_INVERSION_SAFE [pc;fp] THEN
  take "freeze" freeze X25519_NEON_FREEZE_SAFE [pc;fp;`res:int32`] THEN
  META_EXISTS_TAC THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC (1--4) THEN
  use "setup" 4 5 [`word_add stackpointer (word 4294967232):int32`; `returnaddress:int32`] THEN
  use "ladder" 5 6 [] THEN use "invert" 6 7 [] THEN use "freeze" 7 8 [] THEN
  AARCH32_STEPS_TAC X25519_NEON_EXEC (9--18) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[X25519_SUB832] THEN CONJ_TAC THENL
   [EXISTS_E2_TAC(ref ([pc;stack;fp;`returnaddress:int32`] @ [setup;ladder;invert;freeze]));
    (* Prove each block against the aligned frame, then widen that
       region to the caller's reserved 832 bytes. *)
    W (fun (_,w) ->
      let trace,reads,writes = match snd(strip_comb w) with
        | [t;r;w] -> t,r,w
        | _ -> failwith "expected a memory-access bound" in
      let with_frame xs = list_mk_icomb "CONS" [`fp:int32,736`;xs] in
      MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] (ISPECL
        [trace;with_frame reads;reads;with_frame writes;writes] MEMACCESS_INBOUNDS_CONTAINED))) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[ALL; EX; contained; CONTAINED_MODULO_REFL; LE_REFL];
      ALL_TAC] THEN
    CONV_TAC ((RATOR_CONV o RATOR_CONV o RAND_CONV)
       (TRY_CONV (ONCE_DEPTH_CONV CONS_TO_APPEND_CONV))) THEN
    REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
    (DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC ORELSE
     DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC)]));;
