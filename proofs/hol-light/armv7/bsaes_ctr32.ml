(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The bitsliced cipher and CTR32 of aws-lc, as rind's build emits them.     *)
(* ========================================================================= *)

needs "aarch32/proofs/consttime.ml";;
needs "armv7/neon_aes_lemmas.ml";;
needs "armv7/bsaes_schedule.ml";;
needs "armv7/aes_ctr32_spec.ml";;

(* admin/prove writes the code's bytes, from _bsaes_decrypt8 through the end
   of bsaes_ctr32_encrypt_blocks, as rind's release build for
   armv7-unknown-linux-gnueabihf emits them, to armv7/bsaes_ctr32.bin, with
   each bl resolved as the linker does, and the definition fails unless they
   are these. *)
let bsaes_ctr32_mc = define_assert_word_list "bsaes_ctr32_mc"
  (term_of_bytes (load_file "armv7/bsaes_ctr32.bin"))
[
  0xe24f6008; (* sub r6, pc, #8 *)
  0xecf42b04; (* vldmia r4!, {d18, d19} *)
  0xe2866e71; (* add r6, r6, #1808 *)
  0xecf60b04; (* vldmia r6!, {d16, d17} *)
  0xf3404172; (* veor q10, q0, q9 *)
  0xf3426172; (* veor q11, q1, q9 *)
  0xf3b409a0; (* vtbl.8 d0, {d20, d21}, d16 *)
  0xf3b419a1; (* vtbl.8 d1, {d20, d21}, d17 *)
  0xf3448172; (* veor q12, q2, q9 *)
  0xf3b629a0; (* vtbl.8 d2, {d22, d23}, d16 *)
  0xf3b639a1; (* vtbl.8 d3, {d22, d23}, d17 *)
  0xf346a172; (* veor q13, q3, q9 *)
  0xf3b849a0; (* vtbl.8 d4, {d24, d25}, d16 *)
  0xf3b859a1; (* vtbl.8 d5, {d24, d25}, d17 *)
  0xf348c172; (* veor q14, q4, q9 *)
  0xf3ba69a0; (* vtbl.8 d6, {d26, d27}, d16 *)
  0xf3ba79a1; (* vtbl.8 d7, {d26, d27}, d17 *)
  0xf34ae172; (* veor q15, q5, q9 *)
  0xf3bc89a0; (* vtbl.8 d8, {d28, d29}, d16 *)
  0xf3bc99a1; (* vtbl.8 d9, {d28, d29}, d17 *)
  0xf34c4172; (* veor q10, q6, q9 *)
  0xf3bea9a0; (* vtbl.8 d10, {d30, d31}, d16 *)
  0xf3beb9a1; (* vtbl.8 d11, {d30, d31}, d17 *)
  0xf34e6172; (* veor q11, q7, q9 *)
  0xf3b4c9a0; (* vtbl.8 d12, {d20, d21}, d16 *)
  0xf3b4d9a1; (* vtbl.8 d13, {d20, d21}, d17 *)
  0xf3b6e9a0; (* vtbl.8 d14, {d22, d23}, d16 *)
  0xf3b6f9a1; (* vtbl.8 d15, {d22, d23}, d17 *)
  0xf2c50e55; (* vmov.i8 q8, #0x55 *)
  0xf2c32e53; (* vmov.i8 q9, #0x33 *)
  0xf3ff40dc; (* vshr.u64 q10, q6, #0x1 *)
  0xf3ff60d8; (* vshr.u64 q11, q4, #0x1 *)
  0xf34441de; (* veor q10, q10, q7 *)
  0xf34661da; (* veor q11, q11, q5 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30ee174; (* veor q7, q7, q10 *)
  0xf2c145f4; (* vshl.i64 q10, q10, #0x1 *)
  0xf30aa176; (* veor q5, q5, q11 *)
  0xf2c165f6; (* vshl.i64 q11, q11, #0x1 *)
  0xf30cc174; (* veor q6, q6, q10 *)
  0xf3088176; (* veor q4, q4, q11 *)
  0xf3ff40d4; (* vshr.u64 q10, q2, #0x1 *)
  0xf3ff60d0; (* vshr.u64 q11, q0, #0x1 *)
  0xf34441d6; (* veor q10, q10, q3 *)
  0xf34661d2; (* veor q11, q11, q1 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf2c145f4; (* vshl.i64 q10, q10, #0x1 *)
  0xf3022176; (* veor q1, q1, q11 *)
  0xf2c165f6; (* vshl.i64 q11, q11, #0x1 *)
  0xf3044174; (* veor q2, q2, q10 *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xf2c00e5f; (* vmov.i8 q8, #0xf *)
  0xf3fe40da; (* vshr.u64 q10, q5, #0x2 *)
  0xf3fe60d8; (* vshr.u64 q11, q4, #0x2 *)
  0xf34441de; (* veor q10, q10, q7 *)
  0xf34661dc; (* veor q11, q11, q6 *)
  0xf24441f2; (* vand q10, q10, q9 *)
  0xf24661f2; (* vand q11, q11, q9 *)
  0xf30ee174; (* veor q7, q7, q10 *)
  0xf2c245f4; (* vshl.i64 q10, q10, #0x2 *)
  0xf30cc176; (* veor q6, q6, q11 *)
  0xf2c265f6; (* vshl.i64 q11, q11, #0x2 *)
  0xf30aa174; (* veor q5, q5, q10 *)
  0xf3088176; (* veor q4, q4, q11 *)
  0xf3fe40d2; (* vshr.u64 q10, q1, #0x2 *)
  0xf3fe60d0; (* vshr.u64 q11, q0, #0x2 *)
  0xf34441d6; (* veor q10, q10, q3 *)
  0xf34661d4; (* veor q11, q11, q2 *)
  0xf24441f2; (* vand q10, q10, q9 *)
  0xf24661f2; (* vand q11, q11, q9 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf2c245f4; (* vshl.i64 q10, q10, #0x2 *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf2c265f6; (* vshl.i64 q11, q11, #0x2 *)
  0xf3022174; (* veor q1, q1, q10 *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xf3fc40d6; (* vshr.u64 q10, q3, #0x4 *)
  0xf3fc60d4; (* vshr.u64 q11, q2, #0x4 *)
  0xf34441de; (* veor q10, q10, q7 *)
  0xf34661dc; (* veor q11, q11, q6 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30ee174; (* veor q7, q7, q10 *)
  0xf2c445f4; (* vshl.i64 q10, q10, #0x4 *)
  0xf30cc176; (* veor q6, q6, q11 *)
  0xf2c465f6; (* vshl.i64 q11, q11, #0x4 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf3fc40d2; (* vshr.u64 q10, q1, #0x4 *)
  0xf3fc60d0; (* vshr.u64 q11, q0, #0x4 *)
  0xf34441da; (* veor q10, q10, q5 *)
  0xf34661d8; (* veor q11, q11, q4 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30aa174; (* veor q5, q5, q10 *)
  0xf2c445f4; (* vshl.i64 q10, q10, #0x4 *)
  0xf3088176; (* veor q4, q4, q11 *)
  0xf2c465f6; (* vshl.i64 q11, q11, #0x4 *)
  0xf3022174; (* veor q1, q1, q10 *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xe2455001; (* sub r5, r5, #1 *)
  0xea00001f; (* b 0x224 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xecf40b10; (* vldmia r4!, {d16, d17, d18, d19, d20, d21, d22, d23} *)
  0xf34001d0; (* veor q8, q8, q0 *)
  0xf34221d2; (* veor q9, q9, q1 *)
  0xf3b009a8; (* vtbl.8 d0, {d16, d17}, d24 *)
  0xf3b019a9; (* vtbl.8 d1, {d16, d17}, d25 *)
  0xecf40b04; (* vldmia r4!, {d16, d17} *)
  0xf34441d4; (* veor q10, q10, q2 *)
  0xf3b229a8; (* vtbl.8 d2, {d18, d19}, d24 *)
  0xf3b239a9; (* vtbl.8 d3, {d18, d19}, d25 *)
  0xecf42b04; (* vldmia r4!, {d18, d19} *)
  0xf34661d6; (* veor q11, q11, q3 *)
  0xf3b449a8; (* vtbl.8 d4, {d20, d21}, d24 *)
  0xf3b459a9; (* vtbl.8 d5, {d20, d21}, d25 *)
  0xecf44b04; (* vldmia r4!, {d20, d21} *)
  0xf3b669a8; (* vtbl.8 d6, {d22, d23}, d24 *)
  0xf3b679a9; (* vtbl.8 d7, {d22, d23}, d25 *)
  0xecf46b04; (* vldmia r4!, {d22, d23} *)
  0xf34001d8; (* veor q8, q8, q4 *)
  0xf34221da; (* veor q9, q9, q5 *)
  0xf3b089a8; (* vtbl.8 d8, {d16, d17}, d24 *)
  0xf3b099a9; (* vtbl.8 d9, {d16, d17}, d25 *)
  0xf34441dc; (* veor q10, q10, q6 *)
  0xf3b2a9a8; (* vtbl.8 d10, {d18, d19}, d24 *)
  0xf3b2b9a9; (* vtbl.8 d11, {d18, d19}, d25 *)
  0xf34661de; (* veor q11, q11, q7 *)
  0xf3b4c9a8; (* vtbl.8 d12, {d20, d21}, d24 *)
  0xf3b4d9a9; (* vtbl.8 d13, {d20, d21}, d25 *)
  0xf3b6e9a8; (* vtbl.8 d14, {d22, d23}, d24 *)
  0xf3b6f9a9; (* vtbl.8 d15, {d22, d23}, d25 *)
  0xf3022158; (* veor q1, q1, q4 *)
  0xf3066158; (* veor q3, q3, q4 *)
  0xf308815e; (* veor q4, q4, q7 *)
  0xf302215c; (* veor q1, q1, q6 *)
  0xf304415e; (* veor q2, q2, q7 *)
  0xf30cc158; (* veor q6, q6, q4 *)
  0xf3000152; (* veor q0, q0, q1 *)
  0xf304415a; (* veor q2, q2, q5 *)
  0xf30ee15c; (* veor q7, q7, q6 *)
  0xf3066150; (* veor q3, q3, q0 *)
  0xf30aa150; (* veor q5, q5, q0 *)
  0xf3022156; (* veor q1, q1, q3 *)
  0xf3466150; (* veor q11, q3, q0 *)
  0xf34e4158; (* veor q10, q7, q4 *)
  0xf342215c; (* veor q9, q1, q6 *)
  0xf348a150; (* veor q13, q4, q0 *)
  0xf26401f4; (* vorr q8, q10, q10 *)
  0xf34a8154; (* veor q12, q5, q2 *)
  0xf26441f2; (* vorr q10, q10, q9 *)
  0xf346e1f0; (* veor q15, q11, q8 *)
  0xf246c1f8; (* vand q14, q11, q12 *)
  0xf26661f8; (* vorr q11, q11, q12 *)
  0xf34881f2; (* veor q12, q12, q9 *)
  0xf24001f2; (* vand q8, q8, q9 *)
  0xf34c2154; (* veor q9, q6, q2 *)
  0xf24ee1f8; (* vand q15, q15, q12 *)
  0xf24aa1f2; (* vand q13, q13, q9 *)
  0xf346215e; (* veor q9, q3, q7 *)
  0xf342815a; (* veor q12, q1, q5 *)
  0xf34661fa; (* veor q11, q11, q13 *)
  0xf34441fa; (* veor q10, q10, q13 *)
  0xf242a1f8; (* vand q13, q9, q12 *)
  0xf26221f8; (* vorr q9, q9, q12 *)
  0xf34661fe; (* veor q11, q11, q15 *)
  0xf34001fa; (* veor q8, q8, q13 *)
  0xf34441fc; (* veor q10, q10, q14 *)
  0xf34221fe; (* veor q9, q9, q15 *)
  0xf34001fc; (* veor q8, q8, q14 *)
  0xf248815c; (* vand q12, q4, q6 *)
  0xf34221fc; (* veor q9, q9, q14 *)
  0xf240a154; (* vand q13, q0, q2 *)
  0xf24ec152; (* vand q14, q7, q1 *)
  0xf266e15a; (* vorr q15, q3, q5 *)
  0xf34661f8; (* veor q11, q11, q12 *)
  0xf34221fc; (* veor q9, q9, q14 *)
  0xf34001fe; (* veor q8, q8, q15 *)
  0xf34441fa; (* veor q10, q10, q13 *)
  0xf246c1f2; (* vand q14, q11, q9 *)
  0xf26081f0; (* vorr q12, q8, q8 *)
  0xf344a1fc; (* veor q13, q10, q14 *)
  0xf340e1fc; (* veor q15, q8, q14 *)
  0xf340c1fc; (* veor q14, q8, q14 *)
  0xf352a1f0; (* vbsl q13, q9, q8 *)
  0xf356e1f4; (* vbsl q15, q11, q10 *)
  0xf34661f4; (* veor q11, q11, q10 *)
  0xf35a81fc; (* vbsl q12, q13, q14 *)
  0xf35c01fa; (* vbsl q8, q14, q13 *)
  0xf248c1fe; (* vand q14, q12, q15 *)
  0xf34221f0; (* veor q9, q9, q8 *)
  0xf34cc1f6; (* veor q14, q14, q11 *)
  0xf34a8154; (* veor q12, q5, q2 *)
  0xf342015c; (* veor q8, q1, q6 *)
  0xf34e41fc; (* veor q10, q15, q14 *)
  0xf24441da; (* vand q10, q10, q5 *)
  0xf30aa152; (* veor q5, q5, q1 *)
  0xf242617e; (* vand q11, q1, q15 *)
  0xf20aa17c; (* vand q5, q5, q14 *)
  0xf30621f4; (* veor q1, q11, q10 *)
  0xf30aa176; (* veor q5, q5, q11 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf34cc1f2; (* veor q14, q14, q9 *)
  0xf34e61fc; (* veor q11, q15, q14 *)
  0xf34a41f2; (* veor q10, q13, q9 *)
  0xf24661f8; (* vand q11, q11, q12 *)
  0xf24441d4; (* vand q10, q10, q2 *)
  0xf34881f0; (* veor q12, q12, q8 *)
  0xf304415c; (* veor q2, q2, q6 *)
  0xf24001fe; (* vand q8, q8, q15 *)
  0xf20cc17a; (* vand q6, q6, q13 *)
  0xf24881fc; (* vand q12, q12, q14 *)
  0xf2044172; (* vand q2, q2, q9 *)
  0xf34001f8; (* veor q8, q8, q12 *)
  0xf304415c; (* veor q2, q2, q6 *)
  0xf34881f6; (* veor q12, q12, q11 *)
  0xf30cc174; (* veor q6, q6, q10 *)
  0xf30aa178; (* veor q5, q5, q12 *)
  0xf3044178; (* veor q2, q2, q12 *)
  0xf3022170; (* veor q1, q1, q8 *)
  0xf30cc170; (* veor q6, q6, q8 *)
  0xf3468150; (* veor q12, q3, q0 *)
  0xf34e0158; (* veor q8, q7, q4 *)
  0xf34e61fc; (* veor q11, q15, q14 *)
  0xf34a41f2; (* veor q10, q13, q9 *)
  0xf24661f8; (* vand q11, q11, q12 *)
  0xf24441d0; (* vand q10, q10, q0 *)
  0xf34881f0; (* veor q12, q12, q8 *)
  0xf3000158; (* veor q0, q0, q4 *)
  0xf24001fe; (* vand q8, q8, q15 *)
  0xf208817a; (* vand q4, q4, q13 *)
  0xf24881fc; (* vand q12, q12, q14 *)
  0xf2000172; (* vand q0, q0, q9 *)
  0xf34001f8; (* veor q8, q8, q12 *)
  0xf3000158; (* veor q0, q0, q4 *)
  0xf34881f6; (* veor q12, q12, q11 *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf34cc1f2; (* veor q14, q14, q9 *)
  0xf34e41fc; (* veor q10, q15, q14 *)
  0xf24441d6; (* vand q10, q10, q3 *)
  0xf306615e; (* veor q3, q3, q7 *)
  0xf24e617e; (* vand q11, q7, q15 *)
  0xf206617c; (* vand q3, q3, q14 *)
  0xf306e1f4; (* veor q7, q11, q10 *)
  0xf3066176; (* veor q3, q3, q11 *)
  0xf3066178; (* veor q3, q3, q12 *)
  0xf3000178; (* veor q0, q0, q12 *)
  0xf30ee170; (* veor q7, q7, q8 *)
  0xf3088170; (* veor q4, q4, q8 *)
  0xf302215e; (* veor q1, q1, q7 *)
  0xf30cc15a; (* veor q6, q6, q5 *)
  0xf3088152; (* veor q4, q4, q1 *)
  0xf304415e; (* veor q2, q2, q7 *)
  0xf30aa15e; (* veor q5, q5, q7 *)
  0xf3088154; (* veor q4, q4, q2 *)
  0xf30ee150; (* veor q7, q7, q0 *)
  0xf308815a; (* veor q4, q4, q5 *)
  0xf306615c; (* veor q3, q3, q6 *)
  0xf30cc152; (* veor q6, q6, q1 *)
  0xf3066158; (* veor q3, q3, q4 *)
  0xf3088150; (* veor q4, q4, q0 *)
  0xf30ee156; (* veor q7, q7, q3 *)
  0xe2555001; (* subs r5, r5, #1 *)
  0x3a000051; (* blo 0x580 *)
  0xf2f00840; (* vext.64 q8, q0, q0, #0x1 *)
  0xf2f6c846; (* vext.64 q14, q3, q3, #0x1 *)
  0xf2fae84a; (* vext.64 q15, q5, q5, #0x1 *)
  0xf34001d0; (* veor q8, q8, q0 *)
  0xf2f22842; (* vext.64 q9, q1, q1, #0x1 *)
  0xf34cc1d6; (* veor q14, q14, q3 *)
  0xf2fc484c; (* vext.64 q10, q6, q6, #0x1 *)
  0xf34ee1da; (* veor q15, q15, q5 *)
  0xf2f86848; (* vext.64 q11, q4, q4, #0x1 *)
  0xf34221d2; (* veor q9, q9, q1 *)
  0xf2f48844; (* vext.64 q12, q2, q2, #0x1 *)
  0xf34441dc; (* veor q10, q10, q6 *)
  0xf2fea84e; (* vext.64 q13, q7, q7, #0x1 *)
  0xf34661d8; (* veor q11, q11, q4 *)
  0xf34881d4; (* veor q12, q12, q2 *)
  0xf34aa1de; (* veor q13, q13, q7 *)
  0xf300017c; (* veor q0, q0, q14 *)
  0xf302217c; (* veor q1, q1, q14 *)
  0xf30cc170; (* veor q6, q6, q8 *)
  0xf3044174; (* veor q2, q2, q10 *)
  0xf3088172; (* veor q4, q4, q9 *)
  0xf302217e; (* veor q1, q1, q15 *)
  0xf30cc17e; (* veor q6, q6, q15 *)
  0xf304417c; (* veor q2, q2, q14 *)
  0xf30ee176; (* veor q7, q7, q11 *)
  0xf308817c; (* veor q4, q4, q14 *)
  0xf3066178; (* veor q3, q3, q12 *)
  0xf304417e; (* veor q2, q2, q15 *)
  0xf30ee17e; (* veor q7, q7, q15 *)
  0xf30aa17a; (* veor q5, q5, q13 *)
  0xf2f00c40; (* vext.32 q8, q0, q0, #0x3 *)
  0xf2f22c42; (* vext.32 q9, q1, q1, #0x3 *)
  0xf3000170; (* veor q0, q0, q8 *)
  0xf2fc4c4c; (* vext.32 q10, q6, q6, #0x3 *)
  0xf3022172; (* veor q1, q1, q9 *)
  0xf2f86c48; (* vext.32 q11, q4, q4, #0x3 *)
  0xf30cc174; (* veor q6, q6, q10 *)
  0xf2f48c44; (* vext.32 q12, q2, q2, #0x3 *)
  0xf3088176; (* veor q4, q4, q11 *)
  0xf2feac4e; (* vext.32 q13, q7, q7, #0x3 *)
  0xf3044178; (* veor q2, q2, q12 *)
  0xf2f6cc46; (* vext.32 q14, q3, q3, #0x3 *)
  0xf30ee17a; (* veor q7, q7, q13 *)
  0xf2faec4a; (* vext.32 q15, q5, q5, #0x3 *)
  0xf306617c; (* veor q3, q3, q14 *)
  0xf34221d0; (* veor q9, q9, q0 *)
  0xf30aa17e; (* veor q5, q5, q15 *)
  0xf2b00840; (* vext.64 q0, q0, q0, #0x1 *)
  0xf34441d2; (* veor q10, q10, q1 *)
  0xf34001da; (* veor q8, q8, q5 *)
  0xf34221da; (* veor q9, q9, q5 *)
  0xf2b22842; (* vext.64 q1, q1, q1, #0x1 *)
  0xf34aa1d4; (* veor q13, q13, q2 *)
  0xf3000170; (* veor q0, q0, q8 *)
  0xf34cc1de; (* veor q14, q14, q7 *)
  0xf3022172; (* veor q1, q1, q9 *)
  0xf2f40844; (* vext.64 q8, q2, q2, #0x1 *)
  0xf34881d8; (* veor q12, q12, q4 *)
  0xf2fe284e; (* vext.64 q9, q7, q7, #0x1 *)
  0xf34ee1d6; (* veor q15, q15, q3 *)
  0xf2b84848; (* vext.64 q2, q4, q4, #0x1 *)
  0xf34661dc; (* veor q11, q11, q6 *)
  0xf2bae84a; (* vext.64 q7, q5, q5, #0x1 *)
  0xf34881da; (* veor q12, q12, q5 *)
  0xf2b68846; (* vext.64 q4, q3, q3, #0x1 *)
  0xf34661da; (* veor q11, q11, q5 *)
  0xf2bc684c; (* vext.64 q3, q6, q6, #0x1 *)
  0xf302a1fa; (* veor q5, q9, q13 *)
  0xf34661d4; (* veor q11, q11, q2 *)
  0xf30ee17e; (* veor q7, q7, q15 *)
  0xf308c17c; (* veor q6, q4, q14 *)
  0xf30081f8; (* veor q4, q8, q12 *)
  0xf3064174; (* veor q2, q3, q10 *)
  0xf22661f6; (* vorr q3, q11, q11 *)
  0xecd68b04; (* vldmia r6, {d24, d25} *)
  0x02866010; (* addeq r6, r6, #16 *)
  0x1affff10; (* bne 0x1b0 *)
  0xecd68b04; (* vldmia r6, {d24, d25} *)
  0xeaffff0e; (* b 0x1b0 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf2c50e55; (* vmov.i8 q8, #0x55 *)
  0xf2c32e53; (* vmov.i8 q9, #0x33 *)
  0xf3ff40d6; (* vshr.u64 q10, q3, #0x1 *)
  0xf3ff60d4; (* vshr.u64 q11, q2, #0x1 *)
  0xf34441da; (* veor q10, q10, q5 *)
  0xf34661de; (* veor q11, q11, q7 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30aa174; (* veor q5, q5, q10 *)
  0xf2c145f4; (* vshl.i64 q10, q10, #0x1 *)
  0xf30ee176; (* veor q7, q7, q11 *)
  0xf2c165f6; (* vshl.i64 q11, q11, #0x1 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf3ff40dc; (* vshr.u64 q10, q6, #0x1 *)
  0xf3ff60d0; (* vshr.u64 q11, q0, #0x1 *)
  0xf34441d8; (* veor q10, q10, q4 *)
  0xf34661d2; (* veor q11, q11, q1 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf2c145f4; (* vshl.i64 q10, q10, #0x1 *)
  0xf3022176; (* veor q1, q1, q11 *)
  0xf2c165f6; (* vshl.i64 q11, q11, #0x1 *)
  0xf30cc174; (* veor q6, q6, q10 *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xf2c00e5f; (* vmov.i8 q8, #0xf *)
  0xf3fe40de; (* vshr.u64 q10, q7, #0x2 *)
  0xf3fe60d4; (* vshr.u64 q11, q2, #0x2 *)
  0xf34441da; (* veor q10, q10, q5 *)
  0xf34661d6; (* veor q11, q11, q3 *)
  0xf24441f2; (* vand q10, q10, q9 *)
  0xf24661f2; (* vand q11, q11, q9 *)
  0xf30aa174; (* veor q5, q5, q10 *)
  0xf2c245f4; (* vshl.i64 q10, q10, #0x2 *)
  0xf3066176; (* veor q3, q3, q11 *)
  0xf2c265f6; (* vshl.i64 q11, q11, #0x2 *)
  0xf30ee174; (* veor q7, q7, q10 *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf3fe40d2; (* vshr.u64 q10, q1, #0x2 *)
  0xf3fe60d0; (* vshr.u64 q11, q0, #0x2 *)
  0xf34441d8; (* veor q10, q10, q4 *)
  0xf34661dc; (* veor q11, q11, q6 *)
  0xf24441f2; (* vand q10, q10, q9 *)
  0xf24661f2; (* vand q11, q11, q9 *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf2c245f4; (* vshl.i64 q10, q10, #0x2 *)
  0xf30cc176; (* veor q6, q6, q11 *)
  0xf2c265f6; (* vshl.i64 q11, q11, #0x2 *)
  0xf3022174; (* veor q1, q1, q10 *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xf3fc40d8; (* vshr.u64 q10, q4, #0x4 *)
  0xf3fc60dc; (* vshr.u64 q11, q6, #0x4 *)
  0xf34441da; (* veor q10, q10, q5 *)
  0xf34661d6; (* veor q11, q11, q3 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30aa174; (* veor q5, q5, q10 *)
  0xf2c445f4; (* vshl.i64 q10, q10, #0x4 *)
  0xf3066176; (* veor q3, q3, q11 *)
  0xf2c465f6; (* vshl.i64 q11, q11, #0x4 *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf30cc176; (* veor q6, q6, q11 *)
  0xf3fc40d2; (* vshr.u64 q10, q1, #0x4 *)
  0xf3fc60d0; (* vshr.u64 q11, q0, #0x4 *)
  0xf34441de; (* veor q10, q10, q7 *)
  0xf34661d4; (* veor q11, q11, q2 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30ee174; (* veor q7, q7, q10 *)
  0xf2c445f4; (* vshl.i64 q10, q10, #0x4 *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf2c465f6; (* vshl.i64 q11, q11, #0x4 *)
  0xf3022174; (* veor q1, q1, q10 *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xecd40b04; (* vldmia r4, {d16, d17} *)
  0xf30cc170; (* veor q6, q6, q8 *)
  0xf3088170; (* veor q4, q4, q8 *)
  0xf3044170; (* veor q2, q2, q8 *)
  0xf30ee170; (* veor q7, q7, q8 *)
  0xf3066170; (* veor q3, q3, q8 *)
  0xf30aa170; (* veor q5, q5, q8 *)
  0xf3000170; (* veor q0, q0, q8 *)
  0xf3022170; (* veor q1, q1, q8 *)
  0xe12fff1e; (* bx lr *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0x070b0f03; (* .Lbsaes_M0ISR *)
  0x0a0e0206; (* data *)
  0x0d010509; (* data *)
  0x0004080c; (* data *)
  0x02010003; (* .Lbsaes_ISR *)
  0x05040706; (* data *)
  0x080b0a09; (* data *)
  0x0f0e0d0c; (* data *)
  0x0205080f; (* .Lbsaes_ISRM0 *)
  0x01040b0e; (* data *)
  0x00070a0d; (* data *)
  0x0306090c; (* data *)
  0x0f03070b; (* .Lbsaes_M0SR *)
  0x0a0e0206; (* data *)
  0x05090d01; (* data *)
  0x0004080c; (* data *)
  0x00030201; (* .Lbsaes_SR *)
  0x05040706; (* data *)
  0x0a09080b; (* data *)
  0x0f0e0d0c; (* data *)
  0x00050a0f; (* .Lbsaes_SRM0 *)
  0x0304090e; (* data *)
  0x0207080d; (* data *)
  0x01060b0c; (* data *)
  0x03070b0f; (* .Lbsaes_M0 *)
  0x02060a0e; (* data *)
  0x0105090d; (* data *)
  0x0004080c; (* data *)
  0x0c000408; (* .Lbsaes_REVM0SR *)
  0x090d0105; (* data *)
  0x060a0e02; (* data *)
  0x03070b0f; (* data *)
  0x2d746942; (* the credit string *)
  0x63696c73; (* data *)
  0x41206465; (* data *)
  0x66205345; (* data *)
  0x4e20726f; (* data *)
  0x2c4e4f45; (* data *)
  0x59524320; (* data *)
  0x474f5450; (* data *)
  0x20534d41; (* data *)
  0x3c207962; (* data *)
  0x72707061; (* data *)
  0x706f406f; (* data *)
  0x73736e65; (* data *)
  0x726f2e6c; (* data *)
  0x00003e67; (* data *)
  0xe320f000; (* data *)
  0xe24f6008; (* sub r6, pc, #8 *)
  0xecf42b04; (* vldmia r4!, {d18, d19} *)
  0xe2466090; (* sub r6, r6, #144 *)
  0xecf60b04; (* vldmia r6!, {d16, d17} *)
  0xf3404172; (* veor q10, q0, q9 *)
  0xf3426172; (* veor q11, q1, q9 *)
  0xf3b409a0; (* vtbl.8 d0, {d20, d21}, d16 *)
  0xf3b419a1; (* vtbl.8 d1, {d20, d21}, d17 *)
  0xf3448172; (* veor q12, q2, q9 *)
  0xf3b629a0; (* vtbl.8 d2, {d22, d23}, d16 *)
  0xf3b639a1; (* vtbl.8 d3, {d22, d23}, d17 *)
  0xf346a172; (* veor q13, q3, q9 *)
  0xf3b849a0; (* vtbl.8 d4, {d24, d25}, d16 *)
  0xf3b859a1; (* vtbl.8 d5, {d24, d25}, d17 *)
  0xf348c172; (* veor q14, q4, q9 *)
  0xf3ba69a0; (* vtbl.8 d6, {d26, d27}, d16 *)
  0xf3ba79a1; (* vtbl.8 d7, {d26, d27}, d17 *)
  0xf34ae172; (* veor q15, q5, q9 *)
  0xf3bc89a0; (* vtbl.8 d8, {d28, d29}, d16 *)
  0xf3bc99a1; (* vtbl.8 d9, {d28, d29}, d17 *)
  0xf34c4172; (* veor q10, q6, q9 *)
  0xf3bea9a0; (* vtbl.8 d10, {d30, d31}, d16 *)
  0xf3beb9a1; (* vtbl.8 d11, {d30, d31}, d17 *)
  0xf34e6172; (* veor q11, q7, q9 *)
  0xf3b4c9a0; (* vtbl.8 d12, {d20, d21}, d16 *)
  0xf3b4d9a1; (* vtbl.8 d13, {d20, d21}, d17 *)
  0xf3b6e9a0; (* vtbl.8 d14, {d22, d23}, d16 *)
  0xf3b6f9a1; (* vtbl.8 d15, {d22, d23}, d17 *)
  0xf2c50e55; (* vmov.i8 q8, #0x55 *)
  0xf2c32e53; (* vmov.i8 q9, #0x33 *)
  0xf3ff40dc; (* vshr.u64 q10, q6, #0x1 *)
  0xf3ff60d8; (* vshr.u64 q11, q4, #0x1 *)
  0xf34441de; (* veor q10, q10, q7 *)
  0xf34661da; (* veor q11, q11, q5 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30ee174; (* veor q7, q7, q10 *)
  0xf2c145f4; (* vshl.i64 q10, q10, #0x1 *)
  0xf30aa176; (* veor q5, q5, q11 *)
  0xf2c165f6; (* vshl.i64 q11, q11, #0x1 *)
  0xf30cc174; (* veor q6, q6, q10 *)
  0xf3088176; (* veor q4, q4, q11 *)
  0xf3ff40d4; (* vshr.u64 q10, q2, #0x1 *)
  0xf3ff60d0; (* vshr.u64 q11, q0, #0x1 *)
  0xf34441d6; (* veor q10, q10, q3 *)
  0xf34661d2; (* veor q11, q11, q1 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf2c145f4; (* vshl.i64 q10, q10, #0x1 *)
  0xf3022176; (* veor q1, q1, q11 *)
  0xf2c165f6; (* vshl.i64 q11, q11, #0x1 *)
  0xf3044174; (* veor q2, q2, q10 *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xf2c00e5f; (* vmov.i8 q8, #0xf *)
  0xf3fe40da; (* vshr.u64 q10, q5, #0x2 *)
  0xf3fe60d8; (* vshr.u64 q11, q4, #0x2 *)
  0xf34441de; (* veor q10, q10, q7 *)
  0xf34661dc; (* veor q11, q11, q6 *)
  0xf24441f2; (* vand q10, q10, q9 *)
  0xf24661f2; (* vand q11, q11, q9 *)
  0xf30ee174; (* veor q7, q7, q10 *)
  0xf2c245f4; (* vshl.i64 q10, q10, #0x2 *)
  0xf30cc176; (* veor q6, q6, q11 *)
  0xf2c265f6; (* vshl.i64 q11, q11, #0x2 *)
  0xf30aa174; (* veor q5, q5, q10 *)
  0xf3088176; (* veor q4, q4, q11 *)
  0xf3fe40d2; (* vshr.u64 q10, q1, #0x2 *)
  0xf3fe60d0; (* vshr.u64 q11, q0, #0x2 *)
  0xf34441d6; (* veor q10, q10, q3 *)
  0xf34661d4; (* veor q11, q11, q2 *)
  0xf24441f2; (* vand q10, q10, q9 *)
  0xf24661f2; (* vand q11, q11, q9 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf2c245f4; (* vshl.i64 q10, q10, #0x2 *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf2c265f6; (* vshl.i64 q11, q11, #0x2 *)
  0xf3022174; (* veor q1, q1, q10 *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xf3fc40d6; (* vshr.u64 q10, q3, #0x4 *)
  0xf3fc60d4; (* vshr.u64 q11, q2, #0x4 *)
  0xf34441de; (* veor q10, q10, q7 *)
  0xf34661dc; (* veor q11, q11, q6 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30ee174; (* veor q7, q7, q10 *)
  0xf2c445f4; (* vshl.i64 q10, q10, #0x4 *)
  0xf30cc176; (* veor q6, q6, q11 *)
  0xf2c465f6; (* vshl.i64 q11, q11, #0x4 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf3fc40d2; (* vshr.u64 q10, q1, #0x4 *)
  0xf3fc60d0; (* vshr.u64 q11, q0, #0x4 *)
  0xf34441da; (* veor q10, q10, q5 *)
  0xf34661d8; (* veor q11, q11, q4 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30aa174; (* veor q5, q5, q10 *)
  0xf2c445f4; (* vshl.i64 q10, q10, #0x4 *)
  0xf3088176; (* veor q4, q4, q11 *)
  0xf2c465f6; (* vshl.i64 q11, q11, #0x4 *)
  0xf3022174; (* veor q1, q1, q10 *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xe2455001; (* sub r5, r5, #1 *)
  0xea00001f; (* b 0x9f4 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xecf40b10; (* vldmia r4!, {d16, d17, d18, d19, d20, d21, d22, d23} *)
  0xf34001d0; (* veor q8, q8, q0 *)
  0xf34221d2; (* veor q9, q9, q1 *)
  0xf3b009a8; (* vtbl.8 d0, {d16, d17}, d24 *)
  0xf3b019a9; (* vtbl.8 d1, {d16, d17}, d25 *)
  0xecf40b04; (* vldmia r4!, {d16, d17} *)
  0xf34441d4; (* veor q10, q10, q2 *)
  0xf3b229a8; (* vtbl.8 d2, {d18, d19}, d24 *)
  0xf3b239a9; (* vtbl.8 d3, {d18, d19}, d25 *)
  0xecf42b04; (* vldmia r4!, {d18, d19} *)
  0xf34661d6; (* veor q11, q11, q3 *)
  0xf3b449a8; (* vtbl.8 d4, {d20, d21}, d24 *)
  0xf3b459a9; (* vtbl.8 d5, {d20, d21}, d25 *)
  0xecf44b04; (* vldmia r4!, {d20, d21} *)
  0xf3b669a8; (* vtbl.8 d6, {d22, d23}, d24 *)
  0xf3b679a9; (* vtbl.8 d7, {d22, d23}, d25 *)
  0xecf46b04; (* vldmia r4!, {d22, d23} *)
  0xf34001d8; (* veor q8, q8, q4 *)
  0xf34221da; (* veor q9, q9, q5 *)
  0xf3b089a8; (* vtbl.8 d8, {d16, d17}, d24 *)
  0xf3b099a9; (* vtbl.8 d9, {d16, d17}, d25 *)
  0xf34441dc; (* veor q10, q10, q6 *)
  0xf3b2a9a8; (* vtbl.8 d10, {d18, d19}, d24 *)
  0xf3b2b9a9; (* vtbl.8 d11, {d18, d19}, d25 *)
  0xf34661de; (* veor q11, q11, q7 *)
  0xf3b4c9a8; (* vtbl.8 d12, {d20, d21}, d24 *)
  0xf3b4d9a9; (* vtbl.8 d13, {d20, d21}, d25 *)
  0xf3b6e9a8; (* vtbl.8 d14, {d22, d23}, d24 *)
  0xf3b6f9a9; (* vtbl.8 d15, {d22, d23}, d25 *)
  0xf3044152; (* veor q2, q2, q1 *)
  0xf30aa15c; (* veor q5, q5, q6 *)
  0xf3066150; (* veor q3, q3, q0 *)
  0xf30cc154; (* veor q6, q6, q2 *)
  0xf30aa150; (* veor q5, q5, q0 *)
  0xf30cc156; (* veor q6, q6, q3 *)
  0xf306615e; (* veor q3, q3, q7 *)
  0xf30ee15a; (* veor q7, q7, q5 *)
  0xf3066158; (* veor q3, q3, q4 *)
  0xf308815a; (* veor q4, q4, q5 *)
  0xf304415e; (* veor q2, q2, q7 *)
  0xf3066152; (* veor q3, q3, q1 *)
  0xf302215a; (* veor q1, q1, q5 *)
  0xf34e6158; (* veor q11, q7, q4 *)
  0xf3424154; (* veor q10, q1, q2 *)
  0xf34a2156; (* veor q9, q5, q3 *)
  0xf344a158; (* veor q13, q2, q4 *)
  0xf26401f4; (* vorr q8, q10, q10 *)
  0xf34c8150; (* veor q12, q6, q0 *)
  0xf26441f2; (* vorr q10, q10, q9 *)
  0xf346e1f0; (* veor q15, q11, q8 *)
  0xf246c1f8; (* vand q14, q11, q12 *)
  0xf26661f8; (* vorr q11, q11, q12 *)
  0xf34881f2; (* veor q12, q12, q9 *)
  0xf24001f2; (* vand q8, q8, q9 *)
  0xf3462150; (* veor q9, q3, q0 *)
  0xf24ee1f8; (* vand q15, q15, q12 *)
  0xf24aa1f2; (* vand q13, q13, q9 *)
  0xf34e2152; (* veor q9, q7, q1 *)
  0xf34a815c; (* veor q12, q5, q6 *)
  0xf34661fa; (* veor q11, q11, q13 *)
  0xf34441fa; (* veor q10, q10, q13 *)
  0xf242a1f8; (* vand q13, q9, q12 *)
  0xf26221f8; (* vorr q9, q9, q12 *)
  0xf34661fe; (* veor q11, q11, q15 *)
  0xf34001fa; (* veor q8, q8, q13 *)
  0xf34441fc; (* veor q10, q10, q14 *)
  0xf34221fe; (* veor q9, q9, q15 *)
  0xf34001fc; (* veor q8, q8, q14 *)
  0xf2448156; (* vand q12, q2, q3 *)
  0xf34221fc; (* veor q9, q9, q14 *)
  0xf248a150; (* vand q13, q4, q0 *)
  0xf242c15a; (* vand q14, q1, q5 *)
  0xf26ee15c; (* vorr q15, q7, q6 *)
  0xf34661f8; (* veor q11, q11, q12 *)
  0xf34221fc; (* veor q9, q9, q14 *)
  0xf34001fe; (* veor q8, q8, q15 *)
  0xf34441fa; (* veor q10, q10, q13 *)
  0xf246c1f2; (* vand q14, q11, q9 *)
  0xf26081f0; (* vorr q12, q8, q8 *)
  0xf344a1fc; (* veor q13, q10, q14 *)
  0xf340e1fc; (* veor q15, q8, q14 *)
  0xf340c1fc; (* veor q14, q8, q14 *)
  0xf352a1f0; (* vbsl q13, q9, q8 *)
  0xf356e1f4; (* vbsl q15, q11, q10 *)
  0xf34661f4; (* veor q11, q11, q10 *)
  0xf35a81fc; (* vbsl q12, q13, q14 *)
  0xf35c01fa; (* vbsl q8, q14, q13 *)
  0xf248c1fe; (* vand q14, q12, q15 *)
  0xf34221f0; (* veor q9, q9, q8 *)
  0xf34cc1f6; (* veor q14, q14, q11 *)
  0xf34c8150; (* veor q12, q6, q0 *)
  0xf34a0156; (* veor q8, q5, q3 *)
  0xf34e41fc; (* veor q10, q15, q14 *)
  0xf24441dc; (* vand q10, q10, q6 *)
  0xf30cc15a; (* veor q6, q6, q5 *)
  0xf24a617e; (* vand q11, q5, q15 *)
  0xf20cc17c; (* vand q6, q6, q14 *)
  0xf306a1f4; (* veor q5, q11, q10 *)
  0xf30cc176; (* veor q6, q6, q11 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf34cc1f2; (* veor q14, q14, q9 *)
  0xf34e61fc; (* veor q11, q15, q14 *)
  0xf34a41f2; (* veor q10, q13, q9 *)
  0xf24661f8; (* vand q11, q11, q12 *)
  0xf24441d0; (* vand q10, q10, q0 *)
  0xf34881f0; (* veor q12, q12, q8 *)
  0xf3000156; (* veor q0, q0, q3 *)
  0xf24001fe; (* vand q8, q8, q15 *)
  0xf206617a; (* vand q3, q3, q13 *)
  0xf24881fc; (* vand q12, q12, q14 *)
  0xf2000172; (* vand q0, q0, q9 *)
  0xf34001f8; (* veor q8, q8, q12 *)
  0xf3000156; (* veor q0, q0, q3 *)
  0xf34881f6; (* veor q12, q12, q11 *)
  0xf3066174; (* veor q3, q3, q10 *)
  0xf30cc178; (* veor q6, q6, q12 *)
  0xf3000178; (* veor q0, q0, q12 *)
  0xf30aa170; (* veor q5, q5, q8 *)
  0xf3066170; (* veor q3, q3, q8 *)
  0xf34e8158; (* veor q12, q7, q4 *)
  0xf3420154; (* veor q8, q1, q2 *)
  0xf34e61fc; (* veor q11, q15, q14 *)
  0xf34a41f2; (* veor q10, q13, q9 *)
  0xf24661f8; (* vand q11, q11, q12 *)
  0xf24441d8; (* vand q10, q10, q4 *)
  0xf34881f0; (* veor q12, q12, q8 *)
  0xf3088154; (* veor q4, q4, q2 *)
  0xf24001fe; (* vand q8, q8, q15 *)
  0xf204417a; (* vand q2, q2, q13 *)
  0xf24881fc; (* vand q12, q12, q14 *)
  0xf2088172; (* vand q4, q4, q9 *)
  0xf34001f8; (* veor q8, q8, q12 *)
  0xf3088154; (* veor q4, q4, q2 *)
  0xf34881f6; (* veor q12, q12, q11 *)
  0xf3044174; (* veor q2, q2, q10 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf34cc1f2; (* veor q14, q14, q9 *)
  0xf34e41fc; (* veor q10, q15, q14 *)
  0xf24441de; (* vand q10, q10, q7 *)
  0xf30ee152; (* veor q7, q7, q1 *)
  0xf242617e; (* vand q11, q1, q15 *)
  0xf20ee17c; (* vand q7, q7, q14 *)
  0xf30621f4; (* veor q1, q11, q10 *)
  0xf30ee176; (* veor q7, q7, q11 *)
  0xf30ee178; (* veor q7, q7, q12 *)
  0xf3088178; (* veor q4, q4, q12 *)
  0xf3022170; (* veor q1, q1, q8 *)
  0xf3044170; (* veor q2, q2, q8 *)
  0xf30ee150; (* veor q7, q7, q0 *)
  0xf302215c; (* veor q1, q1, q6 *)
  0xf30cc150; (* veor q6, q6, q0 *)
  0xf308815e; (* veor q4, q4, q7 *)
  0xf3000152; (* veor q0, q0, q1 *)
  0xf302215a; (* veor q1, q1, q5 *)
  0xf30aa154; (* veor q5, q5, q2 *)
  0xf3044156; (* veor q2, q2, q3 *)
  0xf306615a; (* veor q3, q3, q5 *)
  0xf308815a; (* veor q4, q4, q5 *)
  0xf30cc156; (* veor q6, q6, q3 *)
  0xe2555001; (* subs r5, r5, #1 *)
  0x3a000032; (* blo 0xcd0 *)
  0xf2f00c40; (* vext.32 q8, q0, q0, #0x3 *)
  0xf2f22c42; (* vext.32 q9, q1, q1, #0x3 *)
  0xf3000170; (* veor q0, q0, q8 *)
  0xf2f84c48; (* vext.32 q10, q4, q4, #0x3 *)
  0xf3022172; (* veor q1, q1, q9 *)
  0xf2fc6c4c; (* vext.32 q11, q6, q6, #0x3 *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf2f68c46; (* vext.32 q12, q3, q3, #0x3 *)
  0xf30cc176; (* veor q6, q6, q11 *)
  0xf2feac4e; (* vext.32 q13, q7, q7, #0x3 *)
  0xf3066178; (* veor q3, q3, q12 *)
  0xf2f4cc44; (* vext.32 q14, q2, q2, #0x3 *)
  0xf30ee17a; (* veor q7, q7, q13 *)
  0xf2faec4a; (* vext.32 q15, q5, q5, #0x3 *)
  0xf304417c; (* veor q2, q2, q14 *)
  0xf34221d0; (* veor q9, q9, q0 *)
  0xf30aa17e; (* veor q5, q5, q15 *)
  0xf2b00840; (* vext.64 q0, q0, q0, #0x1 *)
  0xf34441d2; (* veor q10, q10, q1 *)
  0xf34001da; (* veor q8, q8, q5 *)
  0xf34221da; (* veor q9, q9, q5 *)
  0xf2b22842; (* vext.64 q1, q1, q1, #0x1 *)
  0xf34aa1d6; (* veor q13, q13, q3 *)
  0xf3000170; (* veor q0, q0, q8 *)
  0xf34cc1de; (* veor q14, q14, q7 *)
  0xf3022172; (* veor q1, q1, q9 *)
  0xf2f60846; (* vext.64 q8, q3, q3, #0x1 *)
  0xf34881dc; (* veor q12, q12, q6 *)
  0xf2fe284e; (* vext.64 q9, q7, q7, #0x1 *)
  0xf34ee1d4; (* veor q15, q15, q2 *)
  0xf2bc684c; (* vext.64 q3, q6, q6, #0x1 *)
  0xf34661d8; (* veor q11, q11, q4 *)
  0xf2bae84a; (* vext.64 q7, q5, q5, #0x1 *)
  0xf34881da; (* veor q12, q12, q5 *)
  0xf2b4c844; (* vext.64 q6, q2, q2, #0x1 *)
  0xf34661da; (* veor q11, q11, q5 *)
  0xf2b84848; (* vext.64 q2, q4, q4, #0x1 *)
  0xf302a1fa; (* veor q5, q9, q13 *)
  0xf30081f8; (* veor q4, q8, q12 *)
  0xf3066176; (* veor q3, q3, q11 *)
  0xf30ee17e; (* veor q7, q7, q15 *)
  0xf30cc17c; (* veor q6, q6, q14 *)
  0xf3044174; (* veor q2, q2, q10 *)
  0xecd68b04; (* vldmia r6, {d24, d25} *)
  0x02866010; (* addeq r6, r6, #16 *)
  0x1affff30; (* bne 0x980 *)
  0xecd68b04; (* vldmia r6, {d24, d25} *)
  0xeaffff2e; (* b 0x980 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf2c50e55; (* vmov.i8 q8, #0x55 *)
  0xf2c32e53; (* vmov.i8 q9, #0x33 *)
  0xf3ff40d4; (* vshr.u64 q10, q2, #0x1 *)
  0xf3ff60d6; (* vshr.u64 q11, q3, #0x1 *)
  0xf34441da; (* veor q10, q10, q5 *)
  0xf34661de; (* veor q11, q11, q7 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30aa174; (* veor q5, q5, q10 *)
  0xf2c145f4; (* vshl.i64 q10, q10, #0x1 *)
  0xf30ee176; (* veor q7, q7, q11 *)
  0xf2c165f6; (* vshl.i64 q11, q11, #0x1 *)
  0xf3044174; (* veor q2, q2, q10 *)
  0xf3066176; (* veor q3, q3, q11 *)
  0xf3ff40d8; (* vshr.u64 q10, q4, #0x1 *)
  0xf3ff60d0; (* vshr.u64 q11, q0, #0x1 *)
  0xf34441dc; (* veor q10, q10, q6 *)
  0xf34661d2; (* veor q11, q11, q1 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30cc174; (* veor q6, q6, q10 *)
  0xf2c145f4; (* vshl.i64 q10, q10, #0x1 *)
  0xf3022176; (* veor q1, q1, q11 *)
  0xf2c165f6; (* vshl.i64 q11, q11, #0x1 *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xf2c00e5f; (* vmov.i8 q8, #0xf *)
  0xf3fe40de; (* vshr.u64 q10, q7, #0x2 *)
  0xf3fe60d6; (* vshr.u64 q11, q3, #0x2 *)
  0xf34441da; (* veor q10, q10, q5 *)
  0xf34661d4; (* veor q11, q11, q2 *)
  0xf24441f2; (* vand q10, q10, q9 *)
  0xf24661f2; (* vand q11, q11, q9 *)
  0xf30aa174; (* veor q5, q5, q10 *)
  0xf2c245f4; (* vshl.i64 q10, q10, #0x2 *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf2c265f6; (* vshl.i64 q11, q11, #0x2 *)
  0xf30ee174; (* veor q7, q7, q10 *)
  0xf3066176; (* veor q3, q3, q11 *)
  0xf3fe40d2; (* vshr.u64 q10, q1, #0x2 *)
  0xf3fe60d0; (* vshr.u64 q11, q0, #0x2 *)
  0xf34441dc; (* veor q10, q10, q6 *)
  0xf34661d8; (* veor q11, q11, q4 *)
  0xf24441f2; (* vand q10, q10, q9 *)
  0xf24661f2; (* vand q11, q11, q9 *)
  0xf30cc174; (* veor q6, q6, q10 *)
  0xf2c245f4; (* vshl.i64 q10, q10, #0x2 *)
  0xf3088176; (* veor q4, q4, q11 *)
  0xf2c265f6; (* vshl.i64 q11, q11, #0x2 *)
  0xf3022174; (* veor q1, q1, q10 *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xf3fc40dc; (* vshr.u64 q10, q6, #0x4 *)
  0xf3fc60d8; (* vshr.u64 q11, q4, #0x4 *)
  0xf34441da; (* veor q10, q10, q5 *)
  0xf34661d4; (* veor q11, q11, q2 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30aa174; (* veor q5, q5, q10 *)
  0xf2c445f4; (* vshl.i64 q10, q10, #0x4 *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf2c465f6; (* vshl.i64 q11, q11, #0x4 *)
  0xf30cc174; (* veor q6, q6, q10 *)
  0xf3088176; (* veor q4, q4, q11 *)
  0xf3fc40d2; (* vshr.u64 q10, q1, #0x4 *)
  0xf3fc60d0; (* vshr.u64 q11, q0, #0x4 *)
  0xf34441de; (* veor q10, q10, q7 *)
  0xf34661d6; (* veor q11, q11, q3 *)
  0xf24441f0; (* vand q10, q10, q8 *)
  0xf24661f0; (* vand q11, q11, q8 *)
  0xf30ee174; (* veor q7, q7, q10 *)
  0xf2c445f4; (* vshl.i64 q10, q10, #0x4 *)
  0xf3066176; (* veor q3, q3, q11 *)
  0xf2c465f6; (* vshl.i64 q11, q11, #0x4 *)
  0xf3022174; (* veor q1, q1, q10 *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xecd40b04; (* vldmia r4, {d16, d17} *)
  0xf3088170; (* veor q4, q4, q8 *)
  0xf30cc170; (* veor q6, q6, q8 *)
  0xf3066170; (* veor q3, q3, q8 *)
  0xf30ee170; (* veor q7, q7, q8 *)
  0xf3044170; (* veor q2, q2, q8 *)
  0xf30aa170; (* veor q5, q5, q8 *)
  0xf3000170; (* veor q0, q0, q8 *)
  0xf3022170; (* veor q1, q1, q8 *)
  0xe12fff1e; (* bx lr *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe24f6008; (* sub r6, pc, #8 *)
  0xf424ea0d; (* vld1.8 {d14, d15}, [r4]! *)
  0xe2466d1b; (* sub r6, r6, #1728 *)
  0xf464ea0d; (* vld1.8 {d30, d31}, [r4]! *)
  0xf2c00e51; (* vmov.i8 q8, #0x1 *)
  0xf2c02e52; (* vmov.i8 q9, #0x2 *)
  0xf2c04e54; (* vmov.i8 q10, #0x4 *)
  0xf2c06e58; (* vmov.i8 q11, #0x8 *)
  0xf2c18e50; (* vmov.i8 q12, #0x10 *)
  0xf2c2ae50; (* vmov.i8 q13, #0x20 *)
  0xecd6cb04; (* vldmia r6, {d28, d29} *)
  0xf3b0e0ce; (* vrev32.8 q7, q7 *)
  0xf3f0e0ee; (* vrev32.8 q15, q15 *)
  0xe2455001; (* sub r5, r5, #1 *)
  0xecaceb04; (* vstmia r12!, {d14, d15} *)
  0xeaffffff; (* b 0xe70 *)
  0xf3bee9ac; (* vtbl.8 d14, {d30, d31}, d28 *)
  0xf3bef9ad; (* vtbl.8 d15, {d30, d31}, d29 *)
  0xf284ce50; (* vmov.i8 q6, #0x40 *)
  0xf3c0ee50; (* vmov.i8 q15, #0x80 *)
  0xf20e0870; (* vtst.8 q0, q7, q8 *)
  0xf20e2872; (* vtst.8 q1, q7, q9 *)
  0xf20e4874; (* vtst.8 q2, q7, q10 *)
  0xf20e6876; (* vtst.8 q3, q7, q11 *)
  0xf20e8878; (* vtst.8 q4, q7, q12 *)
  0xf20ea87a; (* vtst.8 q5, q7, q13 *)
  0xf20ec85c; (* vtst.8 q6, q7, q6 *)
  0xf20ee87e; (* vtst.8 q7, q7, q15 *)
  0xf464ea0d; (* vld1.8 {d30, d31}, [r4]! *)
  0xf3b005c0; (* vmvn q0, q0 *)
  0xf3b025c2; (* vmvn q1, q1 *)
  0xf3b0a5ca; (* vmvn q5, q5 *)
  0xf3b0c5cc; (* vmvn q6, q6 *)
  0xf3f0e0ee; (* vrev32.8 q15, q15 *)
  0xe2555001; (* subs r5, r5, #1 *)
  0xecac0b20; (* vstmia r12!, {d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15} *)
  0x1affffea; (* bne 0xe70 *)
  0xf286ee53; (* vmov.i8 q7, #0x63 *)
  0xe12fff1e; (* bx lr *)
  0xe320f000; (* nop *)
  0xe1a0c00d; (* mov r12, sp *)
  0xe92d47f0; (* push {r4, r5, r6, r7, r8, r9, r10, lr} *)
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe59c8000; (* ldr r8, [r12] *)
  0xe1a02222; (* lsr r2, r2, #4 *)
  0xe24dd010; (* sub sp, sp, #16 *)
  0xe1a0900d; (* mov r9, sp *)
  0xe593a0f0; (* ldr r10, [r3, #0xf0] *)
  0xe04dc38a; (* sub r12, sp, r10, lsl #7 *)
  0xe28cc060; (* add r12, r12, #96 *)
  0xe1a04003; (* mov r4, r3 *)
  0xe1a0500a; (* mov r5, r10 *)
  0xe1a0d00c; (* mov sp, r12 *)
  0xebffffc9; (* bl 0xe30 *)
  0xec9dcb04; (* vldmia sp, {d12, d13} *)
  0xeccceb04; (* vstmia r12, {d30, d31} *)
  0xf30ee15c; (* veor q7, q7, q6 *)
  0xec8deb04; (* vstmia sp, {d14, d15} *)
  0xf468ea0f; (* vld1.8 {d30, d31}, [r8] *)
  0xeaffffff; (* b 0xf20 *)
  0xe2522008; (* subs r2, r2, #8 *)
  0x4a00001d; (* bmi 0xfa0 *)
  0xf420020d; (* vld1.8 {d0, d1, d2, d3}, [r0]! *)
  0xf420420d; (* vld1.8 {d4, d5, d6, d7}, [r0]! *)
  0xe1a0400d; (* mov r4, sp *)
  0xf420820d; (* vld1.8 {d8, d9, d10, d11}, [r0]! *)
  0xe1a0500a; (* mov r5, r10 *)
  0xf420c20f; (* vld1.8 {d12, d13, d14, d15}, [r0] *)
  0xe2400060; (* sub r0, r0, #96 *)
  0xecc9eb04; (* vstmia r9, {d30, d31} *)
  0xebfffc2c; (* bl 0x0 *)
  0xecd9cb04; (* vldmia r9, {d28, d29} *)
  0xf460020d; (* vld1.8 {d16, d17, d18, d19}, [r0]! *)
  0xf300017c; (* veor q0, q0, q14 *)
  0xf460420d; (* vld1.8 {d20, d21, d22, d23}, [r0]! *)
  0xf3022170; (* veor q1, q1, q8 *)
  0xf30cc172; (* veor q6, q6, q9 *)
  0xf460820d; (* vld1.8 {d24, d25, d26, d27}, [r0]! *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf460c20d; (* vld1.8 {d28, d29, d30, d31}, [r0]! *)
  0xf30ee178; (* veor q7, q7, q12 *)
  0xf401020d; (* vst1.8 {d0, d1, d2, d3}, [r1]! *)
  0xf306617a; (* veor q3, q3, q13 *)
  0xf401ca0d; (* vst1.8 {d12, d13}, [r1]! *)
  0xf30aa17c; (* veor q5, q5, q14 *)
  0xf4018a0d; (* vst1.8 {d8, d9}, [r1]! *)
  0xf4014a0d; (* vst1.8 {d4, d5}, [r1]! *)
  0xf401ea0d; (* vst1.8 {d14, d15}, [r1]! *)
  0xf4016a0d; (* vst1.8 {d6, d7}, [r1]! *)
  0xf401aa0d; (* vst1.8 {d10, d11}, [r1]! *)
  0xeaffffdf; (* b 0xf20 *)
  0xe2922008; (* adds r2, r2, #8 *)
  0x0a00007b; (* beq 0x1198 *)
  0xe1a0400d; (* mov r4, sp *)
  0xe1a0500a; (* mov r5, r10 *)
  0xecc9eb04; (* vstmia r9, {d30, d31} *)
  0xf4200a0d; (* vld1.8 {d0, d1}, [r0]! *)
  0xe3520002; (* cmp r2, #2 *)
  0x3a00006f; (* blo 0x1180 *)
  0xf4202a0d; (* vld1.8 {d2, d3}, [r0]! *)
  0x0a000061; (* beq 0x1150 *)
  0xf4204a0d; (* vld1.8 {d4, d5}, [r0]! *)
  0xe3520004; (* cmp r2, #4 *)
  0x3a000052; (* blo 0x1120 *)
  0xf4206a0d; (* vld1.8 {d6, d7}, [r0]! *)
  0x0a000040; (* beq 0x10e0 *)
  0xf4208a0d; (* vld1.8 {d8, d9}, [r0]! *)
  0xe3520006; (* cmp r2, #6 *)
  0x3a00002d; (* blo 0x10a0 *)
  0xf420aa0d; (* vld1.8 {d10, d11}, [r0]! *)
  0x0a000017; (* beq 0x1050 *)
  0xf420ca0d; (* vld1.8 {d12, d13}, [r0]! *)
  0xe2400070; (* sub r0, r0, #112 *)
  0xebfffc00; (* bl 0x0 *)
  0xecd9cb04; (* vldmia r9, {d28, d29} *)
  0xf460020d; (* vld1.8 {d16, d17, d18, d19}, [r0]! *)
  0xf300017c; (* veor q0, q0, q14 *)
  0xf460420d; (* vld1.8 {d20, d21, d22, d23}, [r0]! *)
  0xf3022170; (* veor q1, q1, q8 *)
  0xf30cc172; (* veor q6, q6, q9 *)
  0xf460820d; (* vld1.8 {d24, d25, d26, d27}, [r0]! *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf460ea0d; (* vld1.8 {d30, d31}, [r0]! *)
  0xf30ee178; (* veor q7, q7, q12 *)
  0xf401020d; (* vst1.8 {d0, d1, d2, d3}, [r1]! *)
  0xf306617a; (* veor q3, q3, q13 *)
  0xf401ca0d; (* vst1.8 {d12, d13}, [r1]! *)
  0xf4018a0d; (* vst1.8 {d8, d9}, [r1]! *)
  0xf4014a0d; (* vst1.8 {d4, d5}, [r1]! *)
  0xf401ea0d; (* vst1.8 {d14, d15}, [r1]! *)
  0xf4016a0d; (* vst1.8 {d6, d7}, [r1]! *)
  0xea000053; (* b 0x1198 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe2400060; (* sub r0, r0, #96 *)
  0xebfffbe9; (* bl 0x0 *)
  0xecd9cb04; (* vldmia r9, {d28, d29} *)
  0xf460020d; (* vld1.8 {d16, d17, d18, d19}, [r0]! *)
  0xf300017c; (* veor q0, q0, q14 *)
  0xf460420d; (* vld1.8 {d20, d21, d22, d23}, [r0]! *)
  0xf3022170; (* veor q1, q1, q8 *)
  0xf30cc172; (* veor q6, q6, q9 *)
  0xf4608a0d; (* vld1.8 {d24, d25}, [r0]! *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf460ea0d; (* vld1.8 {d30, d31}, [r0]! *)
  0xf30ee178; (* veor q7, q7, q12 *)
  0xf401020d; (* vst1.8 {d0, d1, d2, d3}, [r1]! *)
  0xf401ca0d; (* vst1.8 {d12, d13}, [r1]! *)
  0xf4018a0d; (* vst1.8 {d8, d9}, [r1]! *)
  0xf4014a0d; (* vst1.8 {d4, d5}, [r1]! *)
  0xf401ea0d; (* vst1.8 {d14, d15}, [r1]! *)
  0xea00003e; (* b 0x1198 *)
  0xe320f000; (* nop *)
  0xe2400050; (* sub r0, r0, #80 *)
  0xebfffbd5; (* bl 0x0 *)
  0xecd9cb04; (* vldmia r9, {d28, d29} *)
  0xf460020d; (* vld1.8 {d16, d17, d18, d19}, [r0]! *)
  0xf300017c; (* veor q0, q0, q14 *)
  0xf460420d; (* vld1.8 {d20, d21, d22, d23}, [r0]! *)
  0xf3022170; (* veor q1, q1, q8 *)
  0xf30cc172; (* veor q6, q6, q9 *)
  0xf460ea0d; (* vld1.8 {d30, d31}, [r0]! *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf401020d; (* vst1.8 {d0, d1, d2, d3}, [r1]! *)
  0xf3044176; (* veor q2, q2, q11 *)
  0xf401ca0d; (* vst1.8 {d12, d13}, [r1]! *)
  0xf4018a0d; (* vst1.8 {d8, d9}, [r1]! *)
  0xf4014a0d; (* vst1.8 {d4, d5}, [r1]! *)
  0xea00002d; (* b 0x1198 *)
  0xe2400040; (* sub r0, r0, #64 *)
  0xebfffbc5; (* bl 0x0 *)
  0xecd9cb04; (* vldmia r9, {d28, d29} *)
  0xf460020d; (* vld1.8 {d16, d17, d18, d19}, [r0]! *)
  0xf300017c; (* veor q0, q0, q14 *)
  0xf4604a0d; (* vld1.8 {d20, d21}, [r0]! *)
  0xf3022170; (* veor q1, q1, q8 *)
  0xf30cc172; (* veor q6, q6, q9 *)
  0xf460ea0d; (* vld1.8 {d30, d31}, [r0]! *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf401020d; (* vst1.8 {d0, d1, d2, d3}, [r1]! *)
  0xf401ca0d; (* vst1.8 {d12, d13}, [r1]! *)
  0xf4018a0d; (* vst1.8 {d8, d9}, [r1]! *)
  0xea00001f; (* b 0x1198 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe2400030; (* sub r0, r0, #48 *)
  0xebfffbb5; (* bl 0x0 *)
  0xecd9cb04; (* vldmia r9, {d28, d29} *)
  0xf460020d; (* vld1.8 {d16, d17, d18, d19}, [r0]! *)
  0xf300017c; (* veor q0, q0, q14 *)
  0xf460ea0d; (* vld1.8 {d30, d31}, [r0]! *)
  0xf3022170; (* veor q1, q1, q8 *)
  0xf30cc172; (* veor q6, q6, q9 *)
  0xf401020d; (* vst1.8 {d0, d1, d2, d3}, [r1]! *)
  0xf401ca0d; (* vst1.8 {d12, d13}, [r1]! *)
  0xea000012; (* b 0x1198 *)
  0xe320f000; (* nop *)
  0xe2400020; (* sub r0, r0, #32 *)
  0xebfffba9; (* bl 0x0 *)
  0xecd9cb04; (* vldmia r9, {d28, d29} *)
  0xf4600a0d; (* vld1.8 {d16, d17}, [r0]! *)
  0xf300017c; (* veor q0, q0, q14 *)
  0xf460ea0d; (* vld1.8 {d30, d31}, [r0]! *)
  0xf3022170; (* veor q1, q1, q8 *)
  0xf401020d; (* vst1.8 {d0, d1, d2, d3}, [r1]! *)
  0xea000008; (* b 0x1198 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe2400010; (* sub r0, r0, #16 *)
  0xebfffb9d; (* bl 0x0 *)
  0xecd9cb04; (* vldmia r9, {d28, d29} *)
  0xf460ea0d; (* vld1.8 {d30, d31}, [r0]! *)
  0xf300017c; (* veor q0, q0, q14 *)
  0xf4010a0d; (* vst1.8 {d0, d1}, [r1]! *)
  0xe1a0d009; (* mov sp, r9 *)
  0xe28dd010; (* add sp, sp, #16 *)
  0xf448ea0f; (* vst1.8 {d30, d31}, [r8] *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe8bd87f0; (* pop {r4, r5, r6, r7, r8, r9, r10, pc} *)
  0xe320f000; (* nop *)
  0xe1a0c00d; (* mov r12, sp *)
  0xe92d47f0; (* push {r4, r5, r6, r7, r8, r9, r10, lr} *)
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe59c8000; (* ldr r8, [r12] *)
  0xe24dd010; (* sub sp, sp, #16 *)
  0xe1a0900d; (* mov r9, sp *)
  0xe593a0f0; (* ldr r10, [r3, #0xf0] *)
  0xe04dc38a; (* sub r12, sp, r10, lsl #7 *)
  0xe28cc060; (* add r12, r12, #96 *)
  0xe1a04003; (* mov r4, r3 *)
  0xe1a0500a; (* mov r5, r10 *)
  0xe1a0d00c; (* mov sp, r12 *)
  0xebffff12; (* bl 0xe30 *)
  0xf30ee17e; (* veor q7, q7, q15 *)
  0xec8ceb04; (* vstmia r12, {d14, d15} *)
  0xf4280a0f; (* vld1.8 {d0, d1}, [r8] *)
  0xe2868010; (* add r8, r6, #16 *)
  0xec9d8b04; (* vldmia sp, {d8, d9} *)
  0xf2c00051; (* vmov.i32 q8, #0x1 *)
  0xf34221f2; (* veor q9, q9, q9 *)
  0xf3b000c0; (* vrev32.8 q0, q0 *)
  0xf2f204e0; (* vext.32 q8, q9, q8, #0x1 *)
  0xf3b080c8; (* vrev32.8 q4, q4 *)
  0xf26028e0; (* vadd.i32 q9, q8, q8 *)
  0xec8d8b04; (* vstmia sp, {d8, d9} *)
  0xea000001; (* b 0x1220 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf26048e2; (* vadd.i32 q10, q8, q9 *)
  0xf2202860; (* vadd.i32 q1, q0, q8 *)
  0xf2204862; (* vadd.i32 q2, q0, q9 *)
  0xf2206864; (* vadd.i32 q3, q0, q10 *)
  0xf2228864; (* vadd.i32 q4, q1, q10 *)
  0xf224a864; (* vadd.i32 q5, q2, q10 *)
  0xf226c864; (* vadd.i32 q6, q3, q10 *)
  0xf228e864; (* vadd.i32 q7, q4, q10 *)
  0xf26a4864; (* vadd.i32 q10, q5, q10 *)
  0xecdd2b04; (* vldmia sp, {d18, d19} *)
  0xe28d4010; (* add r4, sp, #16 *)
  0xecd80b04; (* vldmia r8, {d16, d17} *)
  0xe1a0500a; (* mov r5, r10 *)
  0xecc94b04; (* vstmia r9, {d20, d21} *)
  0xe2486030; (* sub r6, r8, #48 *)
  0xebfffd5f; (* bl 0x7e0 *)
  0xe2522008; (* subs r2, r2, #8 *)
  0x3a000019; (* blo 0x12d0 *)
  0xf460020d; (* vld1.8 {d16, d17, d18, d19}, [r0]! *)
  0xf460420d; (* vld1.8 {d20, d21, d22, d23}, [r0]! *)
  0xf3000170; (* veor q0, q0, q8 *)
  0xf3022172; (* veor q1, q1, q9 *)
  0xf460820d; (* vld1.8 {d24, d25, d26, d27}, [r0]! *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf30cc176; (* veor q6, q6, q11 *)
  0xf460c20d; (* vld1.8 {d28, d29, d30, d31}, [r0]! *)
  0xf3066178; (* veor q3, q3, q12 *)
  0xf401020d; (* vst1.8 {d0, d1, d2, d3}, [r1]! *)
  0xf30ee17a; (* veor q7, q7, q13 *)
  0xf304417c; (* veor q2, q2, q14 *)
  0xf4018a0d; (* vst1.8 {d8, d9}, [r1]! *)
  0xf30aa17e; (* veor q5, q5, q15 *)
  0xf401ca0d; (* vst1.8 {d12, d13}, [r1]! *)
  0xf2c00051; (* vmov.i32 q8, #0x1 *)
  0xf4016a0d; (* vst1.8 {d6, d7}, [r1]! *)
  0xf34221f2; (* veor q9, q9, q9 *)
  0xf401ea0d; (* vst1.8 {d14, d15}, [r1]! *)
  0xf2f204e0; (* vext.32 q8, q9, q8, #0x1 *)
  0xf4014a0d; (* vst1.8 {d4, d5}, [r1]! *)
  0xf26028e0; (* vadd.i32 q9, q8, q8 *)
  0xf401aa0d; (* vst1.8 {d10, d11}, [r1]! *)
  0xec990b04; (* vldmia r9, {d0, d1} *)
  0x1affffd4; (* bne 0x1220 *)
  0xea00001e; (* b 0x134c *)
  0xe2822008; (* add r2, r2, #8 *)
  0xf4600a0d; (* vld1.8 {d16, d17}, [r0]! *)
  0xf3000170; (* veor q0, q0, q8 *)
  0xf4010a0d; (* vst1.8 {d0, d1}, [r1]! *)
  0xe3520002; (* cmp r2, #2 *)
  0x3a000018; (* blo 0x134c *)
  0xf4602a0d; (* vld1.8 {d18, d19}, [r0]! *)
  0xf3022172; (* veor q1, q1, q9 *)
  0xf4012a0d; (* vst1.8 {d2, d3}, [r1]! *)
  0x0a000014; (* beq 0x134c *)
  0xf4604a0d; (* vld1.8 {d20, d21}, [r0]! *)
  0xf3088174; (* veor q4, q4, q10 *)
  0xf4018a0d; (* vst1.8 {d8, d9}, [r1]! *)
  0xe3520004; (* cmp r2, #4 *)
  0x3a00000f; (* blo 0x134c *)
  0xf4606a0d; (* vld1.8 {d22, d23}, [r0]! *)
  0xf30cc176; (* veor q6, q6, q11 *)
  0xf401ca0d; (* vst1.8 {d12, d13}, [r1]! *)
  0x0a00000b; (* beq 0x134c *)
  0xf4608a0d; (* vld1.8 {d24, d25}, [r0]! *)
  0xf3066178; (* veor q3, q3, q12 *)
  0xf4016a0d; (* vst1.8 {d6, d7}, [r1]! *)
  0xe3520006; (* cmp r2, #6 *)
  0x3a000006; (* blo 0x134c *)
  0xf460aa0d; (* vld1.8 {d26, d27}, [r0]! *)
  0xf30ee17a; (* veor q7, q7, q13 *)
  0xf401ea0d; (* vst1.8 {d14, d15}, [r1]! *)
  0x0a000002; (* beq 0x134c *)
  0xf460ca0f; (* vld1.8 {d28, d29}, [r0] *)
  0xf304417c; (* veor q2, q2, q14 *)
  0xf4014a0d; (* vst1.8 {d4, d5}, [r1]! *)
  0xe1a0d009; (* mov sp, r9 *)
  0xe28dd010; (* add sp, sp, #16 *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe8bd87f0  (* pop {r4, r5, r6, r7, r8, r9, r10, pc} *)
];;

let BSAES_CTR32_EXEC = AARCH32_MK_EXEC_RULE bsaes_ctr32_mc;;

(* admin/prove writes the offset of each routine in the extraction to
   armv7/bsaes_ctr32.symbols, and this fails unless bsaes_ctr32_encrypt_blocks
   is at 0x11b0, the entry the theorems take, so the symbol rind calls is the
   code they are about. *)
let () =
  let symbols = Bytes.to_string (load_file "armv7/bsaes_ctr32.symbols") in
  if not (List.mem (Printf.sprintf "bsaes_ctr32_encrypt_blocks %d" 0x11b0)
                   (String.split_on_char '\n' symbols)) then
    failwith "bsaes_ctr32: expected bsaes_ctr32_encrypt_blocks at offset 0x11b0";;

(* ------------------------------------------------------------------------- *)
(* The bitsliced state.                                                      *)
(* ------------------------------------------------------------------------- *)

(* bsaes's bitslice of eight blocks xs: word j holds bit j of every byte,
   bit 8 * p + m of it bit j of block m's byte p. The same function takes
   the bitsliced words back to the blocks. *)
let bsaes_transpose = new_definition
 `bsaes_transpose (xs:int128 list) =
    list_of_seq (\j. word_of_bits {b | bit (8 * (b DIV 8) + j) (EL (b MOD 8) xs)}:int128) 8`;;

(* The byte that bit b of each of eight bitsliced words xs forms. *)
let bsaes_byte = new_definition
 `bsaes_byte (xs:int128 list) b : byte = word_of_bits {j | bit b (EL j xs)}`;;

(* The S-box bsaes's circuit computes: FIPS 197's, without its final xor
   with 0x63, which bsaes folds into the round keys. *)
let bsaes_sbox63 = new_definition
 `bsaes_sbox63 (c:byte) = word_xor (aes_sub_byte joined_GF2 c) (word 0x63)`;;

(* bsaes_sbox63 on every byte of the blocks whose bitslice is xs, bitsliced. *)
let bsaes_sub = new_definition
 `bsaes_sub xs = bsaes_transpose (MAP (usimd16 bsaes_sbox63) (bsaes_transpose xs))`;;

(* x's bytes permuted as VTBL with an index table t of bytes below 16 does:
   byte p of the result is byte EL p t of x. *)
let bsaes_perm = new_definition
 `bsaes_perm (t:num list) (x:int128) : int128 =
    word_of_bits {b | bit (8 * EL (b DIV 8) t + b MOD 8) x}`;;

(* The code's VTBL tables, as bsaes-armv7.pl names them. *)
let bsaes_revm0sr = new_definition
 `bsaes_revm0sr = [8;4;0;12;5;1;13;9;2;14;10;6;15;11;7;3]`;;

let bsaes_sr = new_definition
 `bsaes_sr = [1;2;3;0;6;7;4;5;11;8;9;10;12;13;14;15]`;;

let bsaes_srm0 = new_definition
 `bsaes_srm0 = [15;10;5;0;14;9;4;3;13;8;7;2;12;11;6;1]`;;

let bsaes_m0 = new_definition
 `bsaes_m0 = [15;11;7;3;14;10;6;2;13;9;5;1;12;8;4;0]`;;

(* Doubling in GF(2^8). *)
let bsaes_xtime = new_definition
 `bsaes_xtime (b:byte) = word_xor (word_shl b 1) (word_and (word_ishr b 7) (word 0x1b))`;;

(* MixColumns on a block in bsaes's byte order, bsaes_perm bsaes_m0 of the
   block's bytes in memory order: each 32-bit word holds one row, rows in
   reverse, so a column's next row is the next lower word. *)
let bsaes_mc = new_definition
 `bsaes_mc (x:int128) =
    word_xor (usimd16 bsaes_xtime (word_xor x (word_rol x 32)))
             (word_xor (word_rol x 32) (word_xor (word_rol x 64) (word_rol x 96)))`;;

let LENGTH_BSAES_TRANSPOSE = prove
 (`!xs. LENGTH (bsaes_transpose xs) = 8`,
  REWRITE_TAC[bsaes_transpose; LENGTH_LIST_OF_SEQ]);;

let BIT_BSAES_TRANSPOSE = prove
 (`!xs j b. j < 8
            ==> (bit b (EL j (bsaes_transpose xs)) <=>
                 b < 128 /\ bit (8 * (b DIV 8) + j) (EL (b MOD 8) xs))`,
  SIMP_TAC[bsaes_transpose; EL_LIST_OF_SEQ; BIT_WORD_OF_BITS; IN_ELIM_THM; DIMINDEX_128]);;

let BIT_BSAES_BYTE = prove
 (`!xs b j. bit j (bsaes_byte xs b) <=> j < 8 /\ bit b (EL j xs)`,
  REWRITE_TAC[bsaes_byte; BIT_WORD_OF_BITS; IN_ELIM_THM; DIMINDEX_8]);;

let BIT_BSAES_PERM = prove
 (`!t x b. bit b (bsaes_perm t x) <=> b < 128 /\ bit (8 * EL (b DIV 8) t + b MOD 8) x`,
  REWRITE_TAC[bsaes_perm; BIT_WORD_OF_BITS; IN_ELIM_THM; DIMINDEX_128]);;

let EL_MAP_BSAES_TRANSPOSE = prove
 (`!(f:int128->int128) xs m. m < 8 ==> EL m (MAP f (bsaes_transpose xs)) = f (EL m (bsaes_transpose xs))`,
  SIMP_TAC[EL_MAP; LENGTH_BSAES_TRANSPOSE]);;

let BSAES_DIV8_LEMMA = prove
 (`!b j. b < 128 /\ j < 8
         ==> b DIV 8 < 16 /\ (8 * (b DIV 8) + j) DIV 8 = b DIV 8 /\
             (8 * (b DIV 8) + j) MOD 8 = j /\ 8 * (b DIV 8) + j < 128 /\
             8 * (b DIV 8) + b MOD 8 = b /\ b MOD 8 < 8`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `b DIV 8 < 16` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT_ADD; ARITH_EQ; DIV_LT; ADD_CLAUSES; MOD_MULT_ADD; MOD_LT;
               MOD_LT_EQ] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; MP_TAC(SPECL [`b:num`; `8`] DIVISION) THEN ARITH_TAC]);;

let BSAES_TRANSPOSE_TRANSPOSE = prove
 (`!xs. LENGTH xs = 8 ==> bsaes_transpose (bsaes_transpose xs) = xs`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LIST_EQ; LENGTH_BSAES_TRANSPOSE] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; DIMINDEX_128] THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:num`; `j:num`] BSAES_DIV8_LEMMA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BIT_BSAES_TRANSPOSE]);;

let BIT_USIMD16 = prove
 (`!p. p < 16 ==> !k. k < 8 ==> !(g:byte->byte) y.
     (bit (8 * p + k) (usimd16 g y) <=> bit k (g (word_subword y (8 * p,8))))`,
  REWRITE_TAC[AARCH32_SIMD_EXPAND_CONV `usimd16 (g:byte->byte) y`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BIT_WORD_JOIN] THEN CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let BSAES_TRANSPOSE_BYTE = prove
 (`!xs b. b < 128
          ==> word_subword (EL (b MOD 8) (bsaes_transpose xs)) (8 * (b DIV 8),8) =
              bsaes_byte xs b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT; DIMINDEX_8] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:num`; `j:num`] BSAES_DIV8_LEMMA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BIT_WORD_SUBWORD; BIT_BSAES_TRANSPOSE; BIT_BSAES_BYTE; DIMINDEX_128;
               DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let BIT_BSAES_TRANSPOSE_MAP = prove
 (`!(g:byte->byte) xs k b.
     LENGTH xs = 8 /\ k < 8 /\ b < 128
     ==> (bit b (EL k (bsaes_transpose (MAP (usimd16 g) (bsaes_transpose xs)))) <=>
          bit k (g (bsaes_byte xs b)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:num`; `k:num`] BSAES_DIV8_LEMMA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BIT_BSAES_TRANSPOSE; EL_MAP; LENGTH_BSAES_TRANSPOSE; BIT_USIMD16] THEN
  ASM_SIMP_TAC[BSAES_TRANSPOSE_BYTE]);;

(* ------------------------------------------------------------------------- *)
(* Truth tables: each bit of the S-box circuit's output as a function of the *)
(* byte its eight inputs' bit b form, a 256-bit word indexed by the byte.    *)
(* ------------------------------------------------------------------------- *)

let BSAES_FORALL_BYTE = prove
 (`!P. (!c:byte. P c) <=> (!n. n < 256 ==> P (word n))`,
  GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `c:byte` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `val(c:byte)`) THEN
  REWRITE_TAC[WORD_VAL] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC);;

(* The truth table of f over the 256 bytes, as a 256-bit number. *)
let bsaes_truth_table (f:int->bool) =
  let open Num in
  let r = ref (num_of_int 0) in
  for c = 255 downto 0 do
    r := add_num (mult_num !r (num_of_int 2)) (num_of_int (if f c then 1 else 0))
  done; !r;;

let bsaes_sbox_values = lazy (Array.map (fun th ->
    Num.int_of_num (dest_numeral (rand (rand (concl th))))) (Lazy.force aes_sbox_table));;

let BSAES_TT_CONV =
  REWRITE_CONV[bsaes_sbox63] THENC
  GEN_REWRITE_CONV ONCE_DEPTH_CONV (Array.to_list (Lazy.force aes_sbox_table)) THENC
  DEPTH_CONV WORD_RED_CONV THENC
  REWRITE_CONV[BIT_WORD; VAL_WORD; DIMINDEX_8; DIMINDEX_CONV `dimindex(:256)`] THENC
  NUM_REDUCE_CONV;;

(* Bit j of a byte, and of its bsaes_sbox63, as truth tables. *)
let BSAES_BIT_TT = map (fun j ->
  let n = bsaes_truth_table (fun c -> (c lsr j) land 1 = 1) in
  let tm = vsubst [mk_small_numeral j, `j:num`; mk_numeral n, `n:num`]
    `!c:byte. bit j c <=> bit (val c) (word n:256 word)` in
  prove(tm, REWRITE_TAC[BSAES_FORALL_BYTE] THEN CONV_TAC EXPAND_CASES_CONV THEN
            CONV_TAC BSAES_TT_CONV)) (0--7);;

let BSAES_SBOX_TT = map (fun k ->
  let sb = Lazy.force bsaes_sbox_values in
  let n = bsaes_truth_table (fun c -> ((sb.(c) lxor 0x63) lsr k) land 1 = 1) in
  let tm = vsubst [mk_small_numeral k, `k:num`; mk_numeral n, `n:num`]
    `!c:byte. bit k (bsaes_sbox63 c) <=> bit (val c) (word n:256 word)` in
  prove(tm, REWRITE_TAC[BSAES_FORALL_BYTE] THEN CONV_TAC EXPAND_CASES_CONV THEN
            CONV_TAC BSAES_TT_CONV)) (0--7);;

let BSAES_TT_RULES =
  let dim = [DIMINDEX_128; DIMINDEX_CONV `dimindex(:256)`] in
  let mk tm = prove(tm, REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
                        ASM_REWRITE_TAC([BIT_WORD_XOR; BIT_WORD_AND; BIT_WORD_OR; BIT_WORD_NOT] @ dim)) in
  [mk `!(x:int128) y (X:256 word) Y b i. b < 128 ==> i < 256 ==>
         (bit b x <=> bit i X) ==> (bit b y <=> bit i Y) ==>
         (bit b (word_xor x y) <=> bit i (word_xor X Y))`;
   mk `!(x:int128) y (X:256 word) Y b i. b < 128 ==> i < 256 ==>
         (bit b x <=> bit i X) ==> (bit b y <=> bit i Y) ==>
         (bit b (word_and x y) <=> bit i (word_and X Y))`;
   mk `!(x:int128) y (X:256 word) Y b i. b < 128 ==> i < 256 ==>
         (bit b x <=> bit i X) ==> (bit b y <=> bit i Y) ==>
         (bit b (word_or x y) <=> bit i (word_or X Y))`;
   mk `!(x:int128) (X:256 word) b i. b < 128 ==> i < 256 ==>
         (bit b x <=> bit i X) ==> (bit b (word_not x) <=> bit i (word_not X))`];;

(* Given bth |- b < 128 and ith |- i < 256, takes a bitwise term over words
   whose bit b tbl gives as bit i of a truth table to its own truth table,
   memoized in tbl. *)
let bsaes_tt_term bth ith (tbl:(term,thm) Hashtbl.t) =
  let txor,tand,tor,tnot = match BSAES_TT_RULES with
      [a;b;c;d] -> a,b,c,d | _ -> failwith "bsaes_tt_term" in
  let b = lhand(concl bth) and i = lhand(concl ith) in
  let fin th = CONV_RULE (RAND_CONV (RAND_CONV WORD_RED_CONV)) th in
  let tabof th = rand(rand(concl th)) in
  let rec tt t =
    try Hashtbl.find tbl t with Not_found ->
    let th = match t with
      Comb(Comb(Const(op,_),x),y) when op = "word_xor" || op = "word_and" || op = "word_or" ->
        let r = if op = "word_xor" then txor else if op = "word_and" then tand else tor in
        let thx = tt x and thy = tt y in
        fin (MP (MP (MP (MP (SPECL [x; y; tabof thx; tabof thy; b; i] r) bth) ith) thx) thy)
    | Comb(Const("word_not",_),x) ->
        let thx = tt x in
        fin (MP (MP (MP (SPECL [x; tabof thx; b; i] tnot) bth) ith) thx)
    | _ -> failwith ("bsaes_tt_term: " ^ string_of_term t) in
    Hashtbl.add tbl t th; th in
  tt;;

(* ------------------------------------------------------------------------- *)
(* Stepping and bit-level checks.                                            *)
(* ------------------------------------------------------------------------- *)

let bsaes_abbrev_count = ref 0;;

(* Names each Q register value a step computes, so later steps build on the
   name rather than copying the term. *)
let BSAES_ABBREV_TAC : tactic = fun (asl,w) ->
  let cands = mapfilter (fun (_,th) ->
      let l,r = dest_eq (concl th) in
      match l with
        Comb(Comb(Const("read",_),Const(q,_)),Var(_,_))
          when String.length q > 1 && q.[0] = 'Q' && not (is_var r) &&
               type_of r = `:int128` && not (is_comb r && rator r = `word:num->int128`) -> r
      | _ -> failwith "") asl in
  MAP_EVERY (fun t ->
     incr bsaes_abbrev_count;
     ABBREV_TAC (mk_eq(mk_var("t_" ^ string_of_int !bsaes_abbrev_count, `:int128`), t)))
    (setify cands) (asl,w);;

let BSAES_STEPS_TAC l =
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BSAES_CTR32_EXEC [n] THEN BSAES_ABBREV_TAC) l;;

(* The abbreviations BSAES_ABBREV_TAC made, by name. *)
let bsaes_defs_of asl =
  let defs = Hashtbl.create 1000 in
  List.iter (fun (_,th) ->
      try let l,r = dest_eq(concl th) in
          let n = fst(dest_var r) in
          if String.length n > 2 && String.sub n 0 2 = "t_" &&
             not (is_comb l && is_comb (rator l) &&
                  fst(dest_const(rator(rator l))) = "read")
          then Hashtbl.add defs r th
      with Failure _ -> ()) asl;
  defs;;

(* EL m l for a numeral m and l an explicit list or a MAP over a bitslice. *)
let BSAES_EL_CONV tm =
  match tm with
    Comb(Comb(Const("EL",_),m),Comb(Comb(Const("MAP",_),f),xs))
      when (try fst(dest_const(rator xs)) = "bsaes_transpose" with Failure _ -> false) ->
      let th = ISPECL [f; rand xs; m] EL_MAP_BSAES_TRANSPOSE in
      MP th (EQT_ELIM (NUM_REDUCE_CONV (lhand(concl th))))
  | _ -> (REWRITE_CONV[MAP] THENC EL_CONV) tm;;

(* Takes bit c t, where t's head is one of bsaes's definitions, towards bits
   of its arguments. *)
let BSAES_BIT_PRE_CONV : conv =
  let tidy = NUM_REDUCE_CONV THENC REWRITE_CONV[] in
  fun tm ->
    let c = lhand tm and t = rand tm in
    let h,args = strip_comb t in
    match fst(dest_const h), args with
      "EL", [j; xs] when (try fst(dest_const(rator xs)) = "bsaes_transpose" with Failure _ -> false) ->
        let th = ISPECL [rand xs; j; c] BIT_BSAES_TRANSPOSE in
        let th = MP th (EQT_ELIM (NUM_REDUCE_CONV (lhand(concl th)))) in
        CONV_RULE (RAND_CONV (tidy THENC TRY_CONV (RAND_CONV BSAES_EL_CONV))) th
    | "bsaes_perm", [p; x] ->
        (REWR_CONV BIT_BSAES_PERM THENC
         REWRITE_CONV[bsaes_revm0sr; bsaes_sr; bsaes_srm0; bsaes_m0] THENC
         NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV EL_CONV THENC tidy) tm
    | "usimd16", _ -> RAND_CONV AARCH32_SIMD_EXPAND_CONV tm
    | "bsaes_mc", _ -> RAND_CONV (REWR_CONV bsaes_mc) tm
    | "bsaes_xtime", _ -> RAND_CONV (REWR_CONV bsaes_xtime) tm
    | "EL", [j; xs] -> RAND_CONV BSAES_EL_CONV tm
    | _ -> failwith "BSAES_BIT_PRE_CONV";;

(* bit c t for a numeral c, through the abbreviations defs, bsaes's
   definitions, and BIT_WORD_CONV, down to bits of variables, memoized. *)
let bsaes_bit_eval (defs:(term,thm) Hashtbl.t) =
  let memo = Hashtbl.create 20000 in
  let is_bit t = match t with
      Comb(Comb(Const("bit",_),n),_) -> true | _ -> false in
  let rec ev tm =
    try Hashtbl.find memo tm with Not_found ->
    let t = rand tm in
    let th =
      if is_var t then
        (try let d = Hashtbl.find defs t in
             let th1 = AP_TERM (rator tm) (SYM d) in
             TRANS th1 (ev (rand(concl th1)))
         with Not_found -> REFL tm)
      else
        let th1 = try BSAES_BIT_PRE_CONV tm with Failure _ -> BIT_WORD_CONV tm in
        let th1 = CONV_RULE (RAND_CONV (TRY_CONV (LAND_CONV NUM_REDUCE_CONV))) th1 in
        let r = rand(concl th1) in
        if r = tm then th1
        else if is_bit r then TRANS th1 (ev r) else
        let th2 = CONV_RULE (RAND_CONV (ONCE_DEPTH_CONV
                   (fun u -> if is_bit u then (LAND_CONV NUM_REDUCE_CONV THENC ev) u
                             else failwith ""))) th1 in
        CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC REWRITE_CONV[])) th2 in
    Hashtbl.add memo tm th; th in
  ev;;

(* Proves goals x = y on 128-bit words bit by bit, each side taken through
   the abbreviations and bsaes's definitions to bits of variables, then a
   BDD. *)
let BSAES_BITS_TAC : tactic = fun (asl,w) ->
  let ev = bsaes_bit_eval (bsaes_defs_of asl) in
  (REPEAT CONJ_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT; DIMINDEX_128] THEN
   CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
   CONV_TAC(BINOP_CONV ev) THEN CONV_TAC(BDD_DEFTAUT [])) (asl,w);;

(* Proves goals v = EL k (bsaes_sub [x0;...;x7]) from the abbreviations in
   the assumptions, by truth tables over bit b of the eight inputs. *)
let BSAES_SUB_TT_TAC : tactic = fun (asl,w) ->
  let xs = rand(rand(snd(dest_eq(hd(conjuncts w))))) in
  let xl = dest_list xs in
  let abbrevs = mapfilter (fun (_,th) ->
      let l,r = dest_eq(concl th) in
      let n = fst(dest_var r) in
      if String.length n > 2 && String.sub n 0 2 = "t_" &&
         not (is_comb l && is_comb (rator l) &&
              fst(dest_const(rator(rator l))) = "read")
      then (int_of_string (String.sub n 2 (String.length n - 2)), th)
      else failwith "") asl in
  let abbrevs = map snd (sort (fun (a,_) (b,_) -> a < b) abbrevs) in
  (REPEAT CONJ_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT; DIMINDEX_128] THEN
   X_GEN_TAC `b:num` THEN DISCH_TAC THEN
   W(fun (_,w') ->
     let bth = ASSUME `b < 128` in
     let c = mk_icomb(mk_icomb(`bsaes_byte`, xs), `b:num`) in
     let ival = mk_icomb(`val:byte->num`, c) in
     let ith = prove(mk_comb(mk_comb(`(<):num->num->bool`, ival), `256`),
                     MP_TAC(ISPEC c VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC) in
     let tbl = Hashtbl.create 300 in
     List.iteri (fun j x ->
       let th1 = ISPEC c (el j BSAES_BIT_TT) in
       let th2 = CONV_RULE (LAND_CONV (REWRITE_CONV[BIT_BSAES_BYTE] THENC
                   NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV EL_CONV THENC REWRITE_CONV[])) th1 in
       Hashtbl.add tbl x th2) xl;
     let tt = bsaes_tt_term bth ith tbl in
     List.iter (fun ab ->
         let t,v = dest_eq(concl ab) in
         let th' = GEN_REWRITE_RULE (LAND_CONV o RAND_CONV) [ab] (tt t) in
         Hashtbl.add tbl v th') abbrevs;
     REWRITE_TAC[tt (rand(lhand w'))] THEN
     SIMP_TAC[bsaes_sub; BIT_BSAES_TRANSPOSE_MAP; LENGTH; ARITH; ASSUME `b < 128`] THEN
     REWRITE_TAC BSAES_SBOX_TT)) (asl,w);;

(* Adds each bytes128 assumption's doublewords, at addresses a + n. *)
let BSAES_HALVES_TAC =
  RULE_ASSUM_TAC(fun th -> try CONJ th (MATCH_MP READ_BYTES128_HALVES th) with Failure _ -> th) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)));;

(* ------------------------------------------------------------------------- *)
(* _bsaes_encrypt8_alt's blocks.                                             *)
(* ------------------------------------------------------------------------- *)

(* The bitslice, from the eight blocks in q0 to q7. *)
let BSAES_BITSLICE_CORE = prove
 (`!pc x0 x1 x2 x3 x4 x5 x6 x7.
   aarch32_nowrap (word pc) 0x135c
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x840) /\
          read Q0 s = x0 /\ read Q1 s = x1 /\ read Q2 s = x2 /\ read Q3 s = x3 /\
          read Q4 s = x4 /\ read Q5 s = x5 /\ read Q6 s = x6 /\ read Q7 s = x7)
     (\s. read PC s = word (pc + 0x96c) /\
          read Q0 s = EL 0 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q1 s = EL 1 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q2 s = EL 2 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q3 s = EL 3 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q4 s = EL 4 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q5 s = EL 5 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q6 s = EL 6 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q7 s = EL 7 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]))
     (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BSAES_STEPS_TAC (1--75) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN BSAES_BITS_TAC);;

(* The S-box circuit, on the bitsliced words in q0 to q7, leaving its
   output's in q0, q1, q4, q6, q3, q7, q2, q5. *)
let BSAES_SBOX_CORE = prove
 (`!pc x0 x1 x2 x3 x4 x5 x6 x7.
   aarch32_nowrap (word pc) 0x135c
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x9f4) /\
          read Q0 s = x0 /\ read Q1 s = x1 /\ read Q2 s = x2 /\ read Q3 s = x3 /\
          read Q4 s = x4 /\ read Q5 s = x5 /\ read Q6 s = x6 /\ read Q7 s = x7)
     (\s. read PC s = word (pc + 0xbfc) /\
          read Q0 s = EL 0 (bsaes_sub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q1 s = EL 1 (bsaes_sub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q4 s = EL 2 (bsaes_sub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q6 s = EL 3 (bsaes_sub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q3 s = EL 4 (bsaes_sub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q7 s = EL 5 (bsaes_sub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q2 s = EL 6 (bsaes_sub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q5 s = EL 7 (bsaes_sub [x0;x1;x2;x3;x4;x5;x6;x7]))
     (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BSAES_STEPS_TAC (1--130) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN BSAES_SUB_TT_TAC);;

(* The round 0 key's xor and the first round's ShiftRows, with q8 the
   .LREVM0SR table bsaes_ctr32_encrypt_blocks passes. *)
let BSAES_ENTRY_CORE = prove
 (`!pc x0 x1 x2 x3 x4 x5 x6 x7 k.
   aarch32_nowrap (word pc) 0x135c
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x7e0) /\
          read Q0 s = x0 /\ read Q1 s = x1 /\ read Q2 s = x2 /\ read Q3 s = x3 /\
          read Q4 s = x4 /\ read Q5 s = x5 /\ read Q6 s = x6 /\ read Q7 s = x7 /\
          read Q8 s = word 0x03070b0f060a0e02090d01050c000408 /\ read Q9 s = k)
     (\s. read PC s = word (pc + 0x840) /\
          read Q0 s = bsaes_perm bsaes_revm0sr (word_xor x0 k) /\
          read Q1 s = bsaes_perm bsaes_revm0sr (word_xor x1 k) /\
          read Q2 s = bsaes_perm bsaes_revm0sr (word_xor x2 k) /\
          read Q3 s = bsaes_perm bsaes_revm0sr (word_xor x3 k) /\
          read Q4 s = bsaes_perm bsaes_revm0sr (word_xor x4 k) /\
          read Q5 s = bsaes_perm bsaes_revm0sr (word_xor x5 k) /\
          read Q6 s = bsaes_perm bsaes_revm0sr (word_xor x6 k) /\
          read Q7 s = bsaes_perm bsaes_revm0sr (word_xor x7 k))
     (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q10; Q11; Q12; Q13; Q14; Q15])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BSAES_STEPS_TAC (1--24) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  BSAES_BITS_TAC);;

(* MixColumns, from the S-box's output registers, leaving its bitslice in q0
   to q7. *)
let BSAES_MC_CORE = prove
 (`!pc p0 p1 p2 p3 p4 p5 p6 p7.
   aarch32_nowrap (word pc) 0x135c
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0xc04) /\
          read Q0 s = p0 /\ read Q1 s = p1 /\ read Q4 s = p2 /\ read Q6 s = p3 /\
          read Q3 s = p4 /\ read Q7 s = p5 /\ read Q2 s = p6 /\ read Q5 s = p7)
     (\s. read PC s = word (pc + 0xcb0) /\
          read Q0 s = EL 0 (bsaes_transpose (MAP bsaes_mc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q1 s = EL 1 (bsaes_transpose (MAP bsaes_mc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q2 s = EL 2 (bsaes_transpose (MAP bsaes_mc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q3 s = EL 3 (bsaes_transpose (MAP bsaes_mc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q4 s = EL 4 (bsaes_transpose (MAP bsaes_mc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q5 s = EL 5 (bsaes_transpose (MAP bsaes_mc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q6 s = EL 6 (bsaes_transpose (MAP bsaes_mc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q7 s = EL 7 (bsaes_transpose (MAP bsaes_mc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))))
     (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BSAES_STEPS_TAC (1--43) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  BSAES_BITS_TAC);;

(* A round key's xor, from the eight bitsliced words at r4, and ShiftRows
   with the table at q12, .LSR or, before the last round, .LSRM0. *)
let bsaes_key_xor_core tbl n =
  let tm = vsubst [tbl, `tbl:num list`; mk_numeral (Num.num_of_string n), `n:num`]
  `!pc a p0 p1 p2 p3 p4 p5 p6 p7 k0 k1 k2 k3 k4 k5 k6 k7.
   aarch32_nowrap (word pc) 0x135c /\ aligned 4 a /\ aarch32_nowrap a 128
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x980) /\
          read R4 s = a /\
          read (memory :> bytes128 a) s = k0 /\
          read (memory :> bytes128 (word_add a (word 16))) s = k1 /\
          read (memory :> bytes128 (word_add a (word 32))) s = k2 /\
          read (memory :> bytes128 (word_add a (word 48))) s = k3 /\
          read (memory :> bytes128 (word_add a (word 64))) s = k4 /\
          read (memory :> bytes128 (word_add a (word 80))) s = k5 /\
          read (memory :> bytes128 (word_add a (word 96))) s = k6 /\
          read (memory :> bytes128 (word_add a (word 112))) s = k7 /\
          read Q12 s = word n /\
          read Q0 s = p0 /\ read Q1 s = p1 /\ read Q2 s = p2 /\ read Q3 s = p3 /\
          read Q4 s = p4 /\ read Q5 s = p5 /\ read Q6 s = p6 /\ read Q7 s = p7)
     (\s. read PC s = word (pc + 0x9f4) /\ read R4 s = word_add a (word 128) /\
          read Q0 s = bsaes_perm tbl (word_xor p0 k0) /\
          read Q1 s = bsaes_perm tbl (word_xor p1 k1) /\
          read Q2 s = bsaes_perm tbl (word_xor p2 k2) /\
          read Q3 s = bsaes_perm tbl (word_xor p3 k3) /\
          read Q4 s = bsaes_perm tbl (word_xor p4 k4) /\
          read Q5 s = bsaes_perm tbl (word_xor p5 k5) /\
          read Q6 s = bsaes_perm tbl (word_xor p6 k6) /\
          read Q7 s = bsaes_perm tbl (word_xor p7 k7))
     (MAYCHANGE [PC; R4] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11] ,,
      MAYCHANGE [events])` in
  prove(tm,
    REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    BSAES_HALVES_TAC THEN BSAES_STEPS_TAC (1--29) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN BSAES_BITS_TAC);;

let BSAES_KEY_XOR_SR_CORE =
  bsaes_key_xor_core `bsaes_sr` "0x0f0e0d0c0a09080b0504070600030201";;

let BSAES_KEY_XOR_SRM0_CORE =
  bsaes_key_xor_core `bsaes_srm0` "0x01060b0c0207080d0304090e00050a0f";;

(* The bitslice back to blocks, from the S-box's output registers, and the
   last round key's xor. *)
let BSAES_UNBITSLICE_CORE = prove
 (`!pc a p0 p1 p2 p3 p4 p5 p6 p7 k.
   aarch32_nowrap (word pc) 0x135c /\ aligned 4 a /\ aarch32_nowrap a 16
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0xcd0) /\
          read R4 s = a /\ read (memory :> bytes128 a) s = k /\
          read Q0 s = p0 /\ read Q1 s = p1 /\ read Q4 s = p2 /\ read Q6 s = p3 /\
          read Q3 s = p4 /\ read Q7 s = p5 /\ read Q2 s = p6 /\ read Q5 s = p7)
     (\s. read PC s = word (pc + 0xe20) /\
          read Q0 s = word_xor (EL 0 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q1 s = word_xor (EL 1 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q4 s = word_xor (EL 2 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q6 s = word_xor (EL 3 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q3 s = word_xor (EL 4 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q7 s = word_xor (EL 5 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q2 s = word_xor (EL 6 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q5 s = word_xor (EL 7 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k)
     (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11] ,,
      MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BSAES_HALVES_TAC THEN BSAES_STEPS_TAC (1--84) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN BSAES_BITS_TAC);;

(* ------------------------------------------------------------------------- *)
(* A block in bsaes's byte orders, and its rounds.                           *)
(* ------------------------------------------------------------------------- *)

(* The FIPS 197 state s after ShiftRows, its bytes as bsaes keeps them in
   the middle rounds: in memory order, then permuted by .LM0, which puts a
   row in each 32-bit word. *)
let bsaes_dsr = new_definition
 `bsaes_dsr (s:int128) = bsaes_perm bsaes_m0 (word_bytereverse (fips197_shift_rows s))`;;

(* The same before the last round, in memory order. *)
let bsaes_lsr = new_definition
 `bsaes_lsr (s:int128) = word_bytereverse (fips197_shift_rows s)`;;

(* A middle round key k as _bsaes_key_convert bitslices it: in .LM0's byte
   order, and with the S-box's 0x63 folded in. *)
let bsaes_keyd = new_definition
 `bsaes_keyd (k:int128) =
    word_xor (bsaes_perm bsaes_m0 (word_bytereverse k)) (word 0x63636363636363636363636363636363)`;;

(* The last round key as bsaes_ctr32_encrypt_blocks stores it. *)
let bsaes_last_key = new_definition
 `bsaes_last_key (k:int128) =
    word_xor (word_bytereverse k) (word 0x63636363636363636363636363636363)`;;

(* Proves tm at each lane, with p free for its bit offset and q its index,
   by conv. *)
let bsaes_lanes conv tm =
  map (fun p -> let t = vsubst [mk_small_numeral (8 * p), `p:num`; mk_small_numeral p, `q:num`] tm in
                prove(t, REPEAT GEN_TAC THEN CONV_TAC conv)) (0--15);;

let BSAES_BITWISE_CONV =
  REWRITE_CONV[WORD_EQ_BITS_ALT; DIMINDEX_8] THENC EXPAND_CASES_CONV THENC
  REWRITE_CONV[BIT_WORD_SUBWORD; BIT_BSAES_PERM; BIT_WORD_REVERSEFIELDS; DIMINDEX_8; DIMINDEX_128;
               DIMINDEX_32; BIT_WORD_ROL; WORD_BYTEREVERSE_REVERSEFIELDS] THENC
  NUM_REDUCE_CONV THENC REWRITE_CONV[];;

let BSAES_PERM_LANES = bsaes_lanes BSAES_BITWISE_CONV
  `!t x. word_subword (bsaes_perm t x) (p,8):byte = word_subword x (8 * EL q t,8)`;;

let BSAES_ROUND_KEY_LANES =
  map (fun p ->
    let r = 4 * (3 - p / 4) + p mod 4 in
    let t = vsubst [mk_small_numeral (8 * p), `p:num`; mk_small_numeral (8 * r), `r:num`]
              `!x:int128. word_subword (bsaes_round_key x) (p,8):byte = word_subword x (r,8)` in
    prove(t, GEN_TAC THEN REWRITE_TAC[bsaes_round_key] THEN CONV_TAC BSAES_BITWISE_CONV)) (0--15);;

let BSAES_ROL_LANES =
  List.concat (map (fun k ->
    map (fun p ->
      let r = (p + 16 - 4 * k) mod 16 in
      let t = vsubst [mk_small_numeral (8 * p), `p:num`; mk_small_numeral (8 * r), `r:num`;
                      mk_small_numeral (32 * k), `n:num`]
                `!x:int128. word_subword (word_rol x n) (p,8):byte = word_subword x (r,8)` in
      prove(t, GEN_TAC THEN CONV_TAC BSAES_BITWISE_CONV)) (0--15)) [1;2;3]);;

(* MixColumns's multiplications, as doublings. *)
let BSAES_FFMUL02 = prove
 (`!b:byte. FFmul02 b = bsaes_xtime b`,
  REWRITE_TAC[BSAES_FORALL_BYTE] THEN CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC(LAND_CONV FFMUL02_CONV THENC
           RAND_CONV(REWR_CONV bsaes_xtime THENC DEPTH_CONV WORD_RED_CONV)) THEN
  REWRITE_TAC[]);;

let BSAES_FFMUL03 = prove
 (`!b:byte. FFmul03 b = word_xor (bsaes_xtime b) b`,
  REWRITE_TAC[BSAES_FORALL_BYTE] THEN CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC(LAND_CONV FFMUL03_CONV THENC
           RAND_CONV(REWRITE_CONV[bsaes_xtime] THENC DEPTH_CONV WORD_RED_CONV)) THEN
  REWRITE_TAC[]);;

(* Takes a byte of a word built from the terms above to bytes of its
   variables. *)
let BSAES_LANE_CONV =
  let rw = GEN_REWRITE_CONV I
    (BSAES_PERM_LANES @ BYTEREVERSE_LANES @ BSAES_ROUND_KEY_LANES @ BSAES_ROL_LANES @
     USIMD16_LANES @ NEON_AES_FIPS_LANES @
     [bsaes_dsr; bsaes_lsr; bsaes_keyd; bsaes_last_key; fips197_round; fips197_final_round;
      bsaes_mc; bsaes_revm0sr; bsaes_sr; bsaes_srm0; bsaes_m0; bsaes_sbox63;
      BSAES_FFMUL02; BSAES_FFMUL03]) in
  TOP_DEPTH_CONV
   (rw ORELSEC WORD_SIMPLE_SUBWORD_CONV ORELSEC REWR_CONV WORD_SUBWORD_XOR ORELSEC
    WORD_RED_CONV ORELSEC NUM_RED_CONV ORELSEC EL_CONV);;

(* Generalizes the bytes each side is built from, S-box outputs first, then
   bit-blasts. *)
let BSAES_BYTE_BLAST_TAC : tactic =
  let is_sb t = match t with
      Comb(Comb(Const("aes_sub_byte",_),_),_) -> true | _ -> false in
  let is_sw t = match t with
      Comb(Comb(Const("word_subword",_),Var(_,_)),_) -> true | _ -> false in
  let gen p = W(fun (_,w) ->
    MAP_EVERY (fun t -> SPEC_TAC(t, genvar (type_of t))) (setify (find_terms p w))) in
  gen is_sb THEN gen is_sw THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[bsaes_xtime] THEN BITBLAST_TAC;;

(* Proves an equation of 128-bit words byte by byte. *)
let BSAES_LANES_TAC =
  GEN_REWRITE_TAC I [NEON_AES_WORD_EQ_BYTES] THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC(BINOP_CONV BSAES_LANE_CONV) THEN BSAES_BYTE_BLAST_TAC;;

(* A block's whitening and ShiftRows, from round keys as bsaes_round_key
   keeps them. *)
let BSAES_ENTRY_REG = prove
 (`!x k. bsaes_perm bsaes_revm0sr (word_xor (bsaes_round_key x) (bsaes_round_key k)) =
         bsaes_dsr (word_xor x k)`,
  REPEAT GEN_TAC THEN BSAES_LANES_TAC);;

(* A middle round, from SubBytes through the next round's ShiftRows: with
   .LSR, or before the last round .LSRM0. *)
let BSAES_ROUND_REG = prove
 (`!s k. bsaes_perm bsaes_sr (word_xor (bsaes_mc (usimd16 bsaes_sbox63 (bsaes_dsr s))) (bsaes_keyd k)) =
         bsaes_dsr (fips197_round s k)`,
  REPEAT GEN_TAC THEN BSAES_LANES_TAC);;

let BSAES_LAST_ROUND_REG = prove
 (`!s k. bsaes_perm bsaes_srm0 (word_xor (bsaes_mc (usimd16 bsaes_sbox63 (bsaes_dsr s))) (bsaes_keyd k)) =
         bsaes_lsr (fips197_round s k)`,
  REPEAT GEN_TAC THEN BSAES_LANES_TAC);;

(* The last round, from its SubBytes, in memory order. *)
let BSAES_FINAL_REG = prove
 (`!s k. word_xor (usimd16 bsaes_sbox63 (bsaes_lsr s)) (bsaes_last_key k) =
         word_bytereverse (fips197_final_round s k)`,
  REPEAT GEN_TAC THEN BSAES_LANES_TAC);;

(* ------------------------------------------------------------------------- *)
(* The code's VTBL tables.                                                   *)
(* ------------------------------------------------------------------------- *)

let BSAES_LOADED_BYTES64 = prove
 (`!(s:aarch32state) (a:int32) b0 b1 b2 b3 b4 b5 b6 b7.
     bytes_loaded s a [b0;b1;b2;b3;b4;b5;b6;b7]
     ==> read (memory :> bytes64 a) s =
         word(num_of_bytelist [b0;b1;b2;b3;b4;b5;b6;b7])`,
  REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; asword; READ_COMPONENT_COMPOSE; through; read] THEN
  MESON_TAC[NUM_OF_BYTELIST_OF_NUM_EQ; BYTELIST_OF_NUM_OF_BYTELIST;
            READ_BYTES_BOUND_ALT; LENGTH_BYTELIST_OF_NUM;
            LENGTH_CONV `LENGTH [b0;b1;b2;b3;b4;b5;b6;b7:byte]`]);;

(* The doubleword the code holds at pc + off. *)
let bsaes_read_rule off =
  let th = SPECL [`s:aarch32state`; `word pc:int32`; lhs (concl bsaes_ctr32_mc);
                  mk_small_numeral off; `8`]
             aligned_bytes_loaded_sub_list in
  let th = CONV_RULE (LAND_CONV (RAND_CONV DIVIDES_CONV) THENC
             RAND_CONV (RAND_CONV (REWRITE_CONV[bsaes_ctr32_mc] THENC SUB_LIST_CONV) THENC
                        REWR_CONV aligned_bytes_loaded)) th in
  let th = MATCH_MP BSAES_LOADED_BYTES64 (CONJUNCT2 (UNDISCH (REWRITE_RULE[] th))) in
  let th = CONV_RULE (RAND_CONV (RAND_CONV (REWRITE_CONV[num_of_bytelist] THENC
                                            DEPTH_CONV WORD_NUM_RED_CONV THENC
                                            NUM_REDUCE_CONV))) th in
  REWRITE_RULE[GSYM WORD_ADD] th;;

(* .LSR, .LSRM0, .LM0, and .LREVM0SR, each as two doublewords, the second
   also at its first's address plus 8, as VLDM computes it. *)
let BSAES_CONSTS =
  let ths = map bsaes_read_rule [0x750; 0x758; 0x760; 0x768; 0x770; 0x778; 0x780; 0x788] in
  let alt = map (fun off ->
      let th = bsaes_read_rule (off + 8) in
      let a = mk_comb(`word:num->int32`, mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
      let a' = mk_binop `word_add:int32->int32->int32` a `word 8:int32` in
      let eq = (REWRITE_CONV[GSYM WORD_ADD; GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV) a' in
      PURE_ONCE_REWRITE_RULE[SYM eq] th) [0x750; 0x760; 0x770; 0x780] in
  DISCH_ALL (end_itlist CONJ (map UNDISCH_ALL (ths @ alt)));;

(* ------------------------------------------------------------------------- *)
(* Eight blocks' rounds on their bitslice.                                   *)
(* ------------------------------------------------------------------------- *)

let BSAES_TRANSPOSE_ELS = prove
 (`!xs. [EL 0 (bsaes_transpose xs); EL 1 (bsaes_transpose xs); EL 2 (bsaes_transpose xs);
         EL 3 (bsaes_transpose xs); EL 4 (bsaes_transpose xs); EL 5 (bsaes_transpose xs);
         EL 6 (bsaes_transpose xs); EL 7 (bsaes_transpose xs)] = bsaes_transpose xs`,
  GEN_TAC THEN REWRITE_TAC[LIST_EQ; LENGTH; LENGTH_BSAES_TRANSPOSE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

let BSAES_EL_REPLICATE = prove
 (`!n (x:A) m. m < n ==> EL m (REPLICATE n x) = x`,
  INDUCT_TAC THEN REWRITE_TAC[CONJUNCT1 LT; REPLICATE] THEN GEN_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; LT_SUC] THEN ASM_SIMP_TAC[]);;

(* A replicated round key has only one bit per byte in each plane. *)
let BSAES_REPLICATED_PLANE_BYTE = prove
 (`!p j (x:int128). p < 16 /\ j < 8
    ==> word_subword (EL j (bsaes_transpose (REPLICATE 8 x))) (8 * p,8):byte =
        if bit j (word_subword x (8 * p,8):byte) then word_not (word 0) else word 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT; DIMINDEX_8] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(8 * p + k) DIV 8 = p /\ (8 * p + k) MOD 8 = k /\ 8 * p + k < 128`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; ARITH_EQ; DIV_LT; MOD_LT; ADD_CLAUSES] THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[BIT_WORD_SUBWORD; BIT_BSAES_TRANSPOSE; BSAES_EL_REPLICATE; DIMINDEX_8;
                 ARITH_RULE `MIN 8 8 = 8`] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BIT_WORD_0; BIT_WORD_NOT; DIMINDEX_8]]);;

let BSAES_TST_BYTE = prove
 (`!j (x:byte). j < 8
    ==> (aarch32_tst x (word (2 EXP j)):byte) =
        if bit j x then word_not (word 0) else word 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[aarch32_tst] THEN
  SUBGOAL_THEN `word_and (x:byte) (word (2 EXP j)) = word 0 <=> ~bit j x`
    SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_EQ_BITS_ALT; DIMINDEX_8; BIT_WORD_AND; BIT_WORD_POW2; BIT_WORD_0] THEN
    ASM_MESON_TAC[];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let BSAES_TST_LANES = NEON_AES_LANE_RULES
  (LAND_CONV AARCH32_SIMD_EXPAND_CONV THENC
   RAND_CONV(REWRITE_CONV[aarch32_tst]) THENC REWRITE_CONV[])
  `!(x:int128) (y:int128). word_subword (simd16 aarch32_tst x y) (p,8):byte =
    (aarch32_tst:byte->byte->byte) (word_subword x (p,8)) (word_subword y (p,8))`;;

(* VTST spreads the selected bit to every block's position in its byte.
   VMVN on planes 0, 1, 5 and 6 accounts for the S-box's xor with 0x63. *)
let BSAES_KEY_PLANES = map (fun j ->
  let mask = vsubst [mk_small_numeral (1 lsl j),`m:num`]
                    `word_duplicate (word m:byte):int128` in
  let byte_test =
    let t = mk_small_numeral j in
    GEN `x:byte` (CONV_RULE NUM_REDUCE_CONV
      (MP (SPECL [t;`x:byte`] BSAES_TST_BYTE)
          (ARITH_RULE (vsubst [t,`j:num`] `j < 8`)))) in
  let tested = vsubst [rhs(concl(WORD_DUPLICATE_CONV mask)),`m:int128`]
                      `simd16 aarch32_tst (x:int128) m` in
  let plane = if 0x63 land (1 lsl j) = 0 then tested else mk_comb(`word_not:int128->int128`,tested) in
  let result = vsubst [mk_small_numeral j,`j:num`]
    `EL j (bsaes_transpose (REPLICATE 8 (word_xor x (word 0x63636363636363636363636363636363))))` in
  prove(mk_forall(`x:int128`,mk_eq(plane,result)),
    GEN_TAC THEN REWRITE_TAC[NEON_AES_WORD_EQ_BYTES] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    SIMP_TAC[BSAES_REPLICATED_PLANE_BYTE; WORD_SUBWORD_NOT; WORD_SUBWORD_XOR;
             DIMINDEX_8; DIMINDEX_128; ARITH] THEN
    REWRITE_TAC BSAES_TST_LANES THEN
    CONV_TAC(DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
    REWRITE_TAC[byte_test; BIT_WORD_XOR; DIMINDEX_8] THEN
    CONV_TAC(DEPTH_CONV (BIT_WORD_CONV ORELSEC NUM_RED_CONV)) THEN
    REPEAT CONJ_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_NOT_NOT] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[])) (0--7);;

(* A VTBL permutation t of a bitsliced block xor a bitsliced key, k in each
   block, is the bitslice of each block's xor with k, permuted by t. *)
let BSAES_PERM_XOR_TRANSPOSE = prove
 (`!t xs k j. j < 8 /\ (!p. p < 16 ==> EL p t < 16) /\ LENGTH xs = 8
   ==> bsaes_perm t (word_xor (EL j (bsaes_transpose xs)) (EL j (bsaes_transpose (REPLICATE 8 k)))) =
       EL j (bsaes_transpose (MAP (\x. bsaes_perm t (word_xor x k)) xs))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT; DIMINDEX_128] THEN
  X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:num`; `j:num`] BSAES_DIV8_LEMMA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b DIV 8`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `c = EL (b DIV 8) (t:num list)` THEN
  SUBGOAL_THEN `(8 * c + b MOD 8) DIV 8 = c /\ (8 * c + b MOD 8) MOD 8 = b MOD 8 /\
                8 * c + b MOD 8 < 128 /\ (8 * c + j) < 128`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; DIV_LT; MOD_LT; ARITH_EQ; ADD_CLAUSES] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BIT_BSAES_PERM; BIT_WORD_XOR; BIT_BSAES_TRANSPOSE; EL_MAP; LENGTH_REPLICATE;
               BSAES_EL_REPLICATE; DIMINDEX_128]);;

(* The block x after i rounds as the S-box at the start of round i + 1 takes
   it, in bsaes's byte order: .LM0's in the middle rounds, memory order in
   the last. *)
let bsaes_head = new_definition
 `bsaes_head n i (x:int128) (ks:int128 list) =
    (if i < n then bsaes_dsr else bsaes_lsr) (aes_fips_rounds i x ks)`;;

let BSAES_SR_BOUNDS = prove
 (`(!p. p < 16 ==> EL p bsaes_sr < 16) /\ (!p. p < 16 ==> EL p bsaes_srm0 < 16)`,
  REWRITE_TAC[bsaes_sr; bsaes_srm0] THEN CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* A middle round's S-box, MixColumns, round key, and ShiftRows, on the
   bitslice of eight blocks. *)
let BSAES_ROUND_PLANES = prove
 (`!n i ks xs j.
     i < n /\ LENGTH xs = 8 /\ j < 8
     ==> let t = bsaes_transpose (MAP (\x. bsaes_head n i x ks) xs) in
         let u = bsaes_sub [EL 0 t; EL 1 t; EL 2 t; EL 3 t; EL 4 t; EL 5 t; EL 6 t; EL 7 t] in
         bsaes_perm (if i + 1 < n then bsaes_sr else bsaes_srm0)
          (word_xor (EL j (bsaes_transpose (MAP bsaes_mc (bsaes_transpose
                       [EL 0 u; EL 1 u; EL 2 u; EL 3 u; EL 4 u; EL 5 u; EL 6 u; EL 7 u]))))
                    (EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (i + 1) ks)))))) =
         EL j (bsaes_transpose (MAP (\x. bsaes_head n (i + 1) x ks) xs))`,
  REPEAT STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[bsaes_sub; BSAES_TRANSPOSE_ELS] THEN
  ASM_SIMP_TAC[BSAES_TRANSPOSE_TRANSPOSE; LENGTH_MAP] THEN
  MP_TAC(ISPECL [`if i + 1 < n then bsaes_sr else bsaes_srm0`;
                 `MAP bsaes_mc (MAP (usimd16 bsaes_sbox63)
                    (MAP (\x. bsaes_head n i x ks) (xs:int128 list)))`;
                 `bsaes_keyd (EL (i + 1) ks)`; `j:num`] BSAES_PERM_XOR_TRANSPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_MAP] THEN COND_CASES_TAC THEN REWRITE_TAC[BSAES_SR_BOUNDS];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM MAP_o] THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `x:int128` THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[o_THM; bsaes_head] THEN
  ASM_REWRITE_TAC[GSYM ADD1; aes_fips_rounds] THEN REWRITE_TAC[ADD1] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BSAES_ROUND_REG; BSAES_LAST_ROUND_REG]);;

(* The last round's S-box, the bitslice back to blocks, and the last round
   key. *)
let BSAES_FINAL_PLANES = prove
 (`!n ks xs j.
     LENGTH xs = 8 /\ j < 8
     ==> let t = bsaes_transpose (MAP (\x. bsaes_head n n x ks) xs) in
         let u = bsaes_sub [EL 0 t; EL 1 t; EL 2 t; EL 3 t; EL 4 t; EL 5 t; EL 6 t; EL 7 t] in
         word_xor (EL j (bsaes_transpose
                           [EL 0 u; EL 1 u; EL 2 u; EL 3 u; EL 4 u; EL 5 u; EL 6 u; EL 7 u]))
                  (bsaes_last_key (EL (n + 1) ks)) =
         word_bytereverse (fips197_final_round (aes_fips_rounds n (EL j xs) ks) (EL (n + 1) ks))`,
  REPEAT STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[bsaes_sub; BSAES_TRANSPOSE_ELS] THEN
  ASM_SIMP_TAC[BSAES_TRANSPOSE_TRANSPOSE; LENGTH_MAP; EL_MAP] THEN
  REWRITE_TAC[bsaes_head; LT_REFL; BSAES_FINAL_REG]);;

(* ------------------------------------------------------------------------- *)
(* _bsaes_encrypt8_alt.                                                      *)
(* ------------------------------------------------------------------------- *)

let BSAES_NOWRAP_CODE = prove
 (`!pc off len. aarch32_nowrap (word pc) 0x135c /\ off + len <= 0x135c
                ==> aarch32_nowrap (word (pc + off):int32) len`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ADD] THEN MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN
  EXISTS_TAC `0x135c` THEN ASM_REWRITE_TAC[]);;

(* Round key r + 1's planes, or with r = n the last round key, at
   base + 128 r in the key frame. *)
let BSAES_FRAME_ADDR = prove
 (`!(base:int32) n r len.
     aligned 4 base /\ aarch32_nowrap base (128 * n + 16) /\ 128 * r + len <= 128 * n + 16
     ==> aligned 4 (word_add base (word (128 * r)):int32) /\
         aarch32_nowrap (word_add base (word (128 * r))) len`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THENL
     [CONV_TAC DIVIDES_CONV; MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC DIVIDES_CONV];
    MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `128 * n + 16` THEN ASM_REWRITE_TAC[]]);;

let bsaes_els tm =
  map (fun j -> mk_comb(mk_comb(`EL:num->int128 list->int128`, mk_small_numeral j), tm)) (0--7);;

(* The eight blocks after the whitening. *)
let bsaes_enc8_xs =
 `[word_xor c0 (EL 0 ks); word_xor c1 (EL 0 ks); word_xor c2 (EL 0 ks);
   word_xor c3 (EL 0 ks); word_xor c4 (EL 0 ks); word_xor c5 (EL 0 ks);
   word_xor c6 (EL 0 ks); word_xor (c7:int128) (EL 0 (ks:int128 list))]`;;

(* At each round's S-box: the blocks' bitslice, the key frame's cursor, the
   rounds left, and the ShiftRows table the next key xor loads. *)
let bsaes_enc8_inv = vsubst [bsaes_enc8_xs, `xs:int128 list`]
 `\i s. read Q0 s = EL 0 (bsaes_transpose (MAP (\x. bsaes_head n i x ks) xs)) /\
        read Q1 s = EL 1 (bsaes_transpose (MAP (\x. bsaes_head n i x ks) xs)) /\
        read Q2 s = EL 2 (bsaes_transpose (MAP (\x. bsaes_head n i x ks) xs)) /\
        read Q3 s = EL 3 (bsaes_transpose (MAP (\x. bsaes_head n i x ks) xs)) /\
        read Q4 s = EL 4 (bsaes_transpose (MAP (\x. bsaes_head n i x ks) xs)) /\
        read Q5 s = EL 5 (bsaes_transpose (MAP (\x. bsaes_head n i x ks) xs)) /\
        read Q6 s = EL 6 (bsaes_transpose (MAP (\x. bsaes_head n i x ks) xs)) /\
        read Q7 s = EL 7 (bsaes_transpose (MAP (\x. bsaes_head n i x ks) xs)) /\
        read R4 s = word_add base (word (128 * i)) /\ read R5 s = word (n - i) /\
        read R6 s = word (pc + (if i < n then 0x750 else 0x760)) /\ read LR s = ret /\
        (!r j. r < n /\ j < 8
               ==> read (memory :> bytes128 (word_add base (word (128 * r + 16 * j)))) s =
                   EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (r + 1) ks))))) /\
        read (memory :> bytes128 (word_add base (word (128 * n)))) s =
        bsaes_last_key (EL (n + 1) ks)`;;

let BSAES_LENGTH_XS_TAC =
  SUBGOAL_THEN `LENGTH (xs:int128 list) = 8` ASSUME_TAC THENL
   [EXPAND_TAC "xs" THEN REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC];;

(* Round i + 1's key planes in state s, at the addresses the key xor reads. *)
let BSAES_FRAME_KEYS_TAC s =
  let tm = vsubst [s, `s:aarch32state`]
   `!j. j < 8
        ==> read (memory :> bytes128 (word_add (word_add base (word (128 * i))) (word (16 * j)))) s =
            EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (i + 1) ks))))` in
  MP_TAC(SPECL [`base:int32`; `n:num`; `i:num`; `128`] BSAES_FRAME_ADDR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN tm MP_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC];;

(* Rewrites the state assumptions with the newest assumption, a case split's
   case, keeping the rest. *)
let BSAES_USE_CASE_TAC : tactic =
  FIRST_ASSUM(fun c -> RULE_ASSUM_TAC(fun th ->
    if is_eq (concl th) &&
       (try fst(dest_const(fst(strip_comb(lhand(concl th))))) = "read" with Failure _ -> false)
    then REWRITE_RULE[c] th else th));;

(* Folds R6's address after the last round's ADDEQ. *)
let BSAES_R6_TAC : tactic =
  RULE_ASSUM_TAC(fun th ->
    try let l = lhand(concl th) in
        if rand(rator l) = `R6` then
          CONV_RULE (RAND_CONV (REWRITE_CONV[GSYM WORD_ADD; GSYM ADD_ASSOC] THENC
                                NUM_REDUCE_CONV)) th
        else th
    with Failure _ -> th);;

(* Steps from the key load's branch through the key xor with ShiftRows table
   core, to the next S-box, and proves the invariant's planes. *)
let BSAES_ROUND_KEY_TAC core steps =
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC steps THEN
  MP_TAC(SPECL ([`pc:num`; `word_add base (word (128 * i)):int32`] @ bsaes_els `v:int128 list` @
                bsaes_els `bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (i + 1) (ks:int128 list))))`)
         core) THEN
  ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s10" THEN
  SUBGOAL_THEN `word_add (word_add base (word (128 * i))) (word 128):int32 =
                word_add base (word (128 * (i + 1)))` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES; WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[COND_ID] THEN REPEAT CONJ_TAC THEN
  W(fun (_,w) ->
    let j = lhand(rand w) in
    MP_TAC(CONV_RULE (TOP_DEPTH_CONV let_CONV)
      (SPECL [`n:num`; `i:num`; `ks:int128 list`; `xs:int128 list`; j] BSAES_ROUND_PLANES))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];;

(* An output register's block, from BSAES_FINAL_PLANES. *)
let BSAES_FINAL_TAC : tactic =
  W(fun (_,w) ->
    let j = lhand(lhand(lhand w)) in
    MP_TAC(CONV_RULE (TOP_DEPTH_CONV let_CONV)
      (SPECL [`n:num`; `ks:int128 list`; `xs:int128 list`; j] BSAES_FINAL_PLANES))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "xs" THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[aes_fips_cipher];;

(* _bsaes_encrypt8_alt, from entry to return: given eight blocks c0..c7 and
   round key 0, each as bsaes_round_key, the n middle round keys' planes in
   the frame at base, and the last round key after them, it returns each
   block's FIPS 197 cipher in memory order, in the order the code leaves
   them. *)
let BSAES_ENCRYPT8_CORE_CORRECT = prove
 (`!pc n ks base ret c0 c1 c2 c3 c4 c5 c6 c7.
   aarch32_nowrap (word pc) 0x135c /\ 0 < n /\ n <= 13 /\
   aligned 4 base /\ aarch32_nowrap base (128 * n + 16) /\ aarch32_bx_target ret
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x7e0) /\
          read Q0 s = bsaes_round_key c0 /\ read Q1 s = bsaes_round_key c1 /\
          read Q2 s = bsaes_round_key c2 /\ read Q3 s = bsaes_round_key c3 /\
          read Q4 s = bsaes_round_key c4 /\ read Q5 s = bsaes_round_key c5 /\
          read Q6 s = bsaes_round_key c6 /\ read Q7 s = bsaes_round_key c7 /\
          read Q8 s = word 0x03070b0f060a0e02090d01050c000408 /\
          read Q9 s = bsaes_round_key (EL 0 ks) /\
          read R4 s = base /\ read R5 s = word (n + 1) /\ read R6 s = word (pc + 0x750) /\
          read LR s = ret /\
          (!r j. r < n /\ j < 8
                 ==> read (memory :> bytes128 (word_add base (word (128 * r + 16 * j)))) s =
                     EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (r + 1) ks))))) /\
          read (memory :> bytes128 (word_add base (word (128 * n)))) s =
          bsaes_last_key (EL (n + 1) ks))
     (\s. read PC s = ret /\
          read Q0 s = word_bytereverse (aes_fips_cipher n c0 ks) /\
          read Q1 s = word_bytereverse (aes_fips_cipher n c1 ks) /\
          read Q4 s = word_bytereverse (aes_fips_cipher n c2 ks) /\
          read Q6 s = word_bytereverse (aes_fips_cipher n c3 ks) /\
          read Q3 s = word_bytereverse (aes_fips_cipher n c4 ks) /\
          read Q7 s = word_bytereverse (aes_fips_cipher n c5 ks) /\
          read Q2 s = word_bytereverse (aes_fips_cipher n c6 ks) /\
          read Q5 s = word_bytereverse (aes_fips_cipher n c7 ks))
     (MAYCHANGE [PC; R4; R5; R6] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `n:num` `pc + 0x9f4` `pc + 0x9f4` bsaes_enc8_inv THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;

    (* The whitening, the first ShiftRows, and the bitslice. *)
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPECL [`pc:num`; `bsaes_round_key c0`; `bsaes_round_key c1`; `bsaes_round_key c2`;
                  `bsaes_round_key c3`; `bsaes_round_key c4`; `bsaes_round_key c5`;
                  `bsaes_round_key c6`; `bsaes_round_key c7`; `bsaes_round_key (EL 0 ks)`]
                 BSAES_ENTRY_CORE) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[BSAES_ENTRY_REG]) THEN
    MP_TAC(SPECL [`pc:num`; `bsaes_dsr (word_xor c0 (EL 0 ks))`; `bsaes_dsr (word_xor c1 (EL 0 ks))`;
                  `bsaes_dsr (word_xor c2 (EL 0 ks))`; `bsaes_dsr (word_xor c3 (EL 0 ks))`;
                  `bsaes_dsr (word_xor c4 (EL 0 ks))`; `bsaes_dsr (word_xor c5 (EL 0 ks))`;
                  `bsaes_dsr (word_xor c6 (EL 0 ks))`; `bsaes_dsr (word_xor c7 (EL 0 ks))`]
                 BSAES_BITSLICE_CORE) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s2" THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC (3--4) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MAP; bsaes_head; aes_fips_rounds; MULT_CLAUSES; WORD_ADD_0; SUB_0] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;

    (* A middle round: S-box, MixColumns, the next key's load, and its xor
       with ShiftRows, by .LSR before a middle round or .LSRM0 before the
       last. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ABBREV_TAC (mk_eq(`xs:int128 list`, bsaes_enc8_xs)) THEN BSAES_LENGTH_XS_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `t = bsaes_transpose (MAP (\x. bsaes_head n i x ks) xs)` THEN
    MP_TAC(SPECL (`pc:num` :: bsaes_els `t:int128 list`) BSAES_SBOX_CORE) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
    ABBREV_TAC `u = bsaes_sub [EL 0 t; EL 1 t; EL 2 t; EL 3 t; EL 4 t; EL 5 t; EL 6 t; EL 7 t]` THEN
    SUBGOAL_THEN `val(word (n - i):int32) = n - i` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC [2] THEN
    SUBGOAL_THEN `word_sub (word (n - i)) (word 1):int32 = word (n - (i + 1)) /\
                  val(word (n - (i + 1)):int32) = n - (i + 1) /\
                  &(n - i) - &1:int = &(n - (i + 1)) /\
                  (n - (i + 1) = 0 <=> ~(i + 1 < n))`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `n - i = (n - (i + 1)) + 1` SUBST1_TAC THENL
         [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE];
        MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
        REWRITE_TAC[INT_EQ_SUB_RADD; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC [3] THEN
    MP_TAC(SPECL (`pc:num` :: bsaes_els `u:int128 list`) BSAES_MC_CORE) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s4" THEN
    ABBREV_TAC `v = bsaes_transpose (MAP bsaes_mc (bsaes_transpose
                      [EL 0 u; EL 1 u; EL 2 u; EL 3 u; EL 4 u; EL 5 u; EL 6 u; EL 7 u]))` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BSAES_CONSTS o
      check (fun th -> fst(strip_comb(concl th)) =
                       `aligned_bytes_loaded:aarch32state->int32->byte list->bool`)) THEN
    SUBGOAL_THEN `word (pc + (if i < n then 1872 else 1888)):int32 = word (pc + 1872)`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `aligned 4 (word (pc + 1872):int32) /\ aligned 4 (word (pc + 1888):int32)`
      STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
      ASM_MESON_TAC[aligned_bytes_loaded_aligned]; ALL_TAC] THEN
    SUBGOAL_THEN `aarch32_nowrap (word (pc + 1872):int32) 16 /\
                  aarch32_nowrap (word (pc + 1888):int32) 16` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC BSAES_NOWRAP_CODE THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC [5] THEN
    BSAES_FRAME_KEYS_TAC `s5:aarch32state` THEN
    ASM_CASES_TAC `i + 1 < n` THEN BSAES_USE_CASE_TAC THENL
     [BSAES_ROUND_KEY_TAC BSAES_KEY_XOR_SR_CORE (6--7);
      AARCH32_STEPS_TAC BSAES_CTR32_EXEC [6] THEN BSAES_R6_TAC THEN
      BSAES_ROUND_KEY_TAC BSAES_KEY_XOR_SRM0_CORE (7--9)];

    (* The last round: S-box, the counter's borrow out, the bitslice back
       to blocks, the last round key, and the return. *)
    ABBREV_TAC (mk_eq(`xs:int128 list`, bsaes_enc8_xs)) THEN BSAES_LENGTH_XS_TAC THEN
    REWRITE_TAC[SUB_REFL; LT_REFL] THEN ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `t = bsaes_transpose (MAP (\x. bsaes_head n n x ks) xs)` THEN
    MP_TAC(SPECL (`pc:num` :: bsaes_els `t:int128 list`) BSAES_SBOX_CORE) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
    ABBREV_TAC `u = bsaes_sub [EL 0 t; EL 1 t; EL 2 t; EL 3 t; EL 4 t; EL 5 t; EL 6 t; EL 7 t]` THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC (2--3) THEN
    MP_TAC(SPECL [`base:int32`; `n:num`; `n:num`; `16`] BSAES_FRAME_ADDR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL ([`pc:num`; `word_add base (word (128 * n)):int32`] @ bsaes_els `u:int128 list` @
                  [`bsaes_last_key (EL (n + 1) (ks:int128 list))`]) BSAES_UNBITSLICE_CORE) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s4" THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC [5] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN BSAES_FINAL_TAC]);;

(* The trace depends on the round count and addresses. Forget each vector
   result before the next instruction so the AES data path stays symbolic. *)
let BSAES_TRACE_STEP_TAC i =
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC [i] THEN
  DISCARD_ASSUMPTIONS_TAC (fun th ->
    match concl th with
    | Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const(r,_)),_)),_) ->
      String.starts_with ~prefix:"Q" r
    | _ -> false);;

let BSAES_ENCRYPT8_CORE_SAFE = prove
 (`!n. n = 9 \/ n = 11 \/ n = 13
    ==> ?f_events. !e pc base ret.
        aarch32_nowrap (word pc) 0x135c /\
        aligned 4 base /\ aarch32_nowrap base (128 * n + 16) /\ aarch32_bx_target ret
        ==> ensures aarch32
            (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
                 read PC s = word (pc + 0x7e0) /\ read R4 s = base /\
                 read R5 s = word (n + 1) /\ read R6 s = word (pc + 0x750) /\
                 read LR s = ret /\ read events s = e)
            (\s. read PC s = ret /\
                 ?delta. read events s = APPEND delta e /\ delta = f_events pc base ret /\
                         memaccess_inbounds delta [word pc,0x135c;base,128 * n + 16] [])
            (MAYCHANGE [PC; R4; R5; R6] ,,
             MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
             MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
  map (fun rounds ->
    (* Entry, first middle round, remaining middle rounds and their final
       table switch, then the last round and return. *)
    let count lo hi = (hi - lo) / 4 + 1 in
    let steps = count 0x7e0 0x970 + count 0x9f4 0xcb8 +
                (rounds - 1) * count 0x980 0xcb8 + 2 +
                count 0x980 0xc00 + count 0xcd0 0xe20 in
    META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS; fst BSAES_CTR32_EXEC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun off ->
      SUBGOAL_THEN (subst[mk_small_numeral off,`off:num`] `aligned 4 (word (pc + off):int32)`) ASSUME_TAC THENL
       [REWRITE_TAC[WORD_ADD] THEN CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
        ASM_MESON_TAC[aligned_bytes_loaded_aligned]; ALL_TAC]) [0x750;0x760] THEN
    MAP_EVERY BSAES_TRACE_STEP_TAC (1--steps) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISCHARGE_SAFETY_PROPERTY_TAC)
    [9;11;13]);;

(* VREV32.8 exchanges the schedule's word order and the packed byte order
   used by the key conversion and by the CTR input. *)
let BSAES_REVERSE_WORD_BYTES = prove
 (`!x:int128. usimd4 (word_reversefields 8) (bsaes_round_key x) = word_bytereverse x /\
              usimd4 (word_reversefields 8) (word_bytereverse x) = bsaes_round_key x`,
  GEN_TAC THEN CONJ_TAC THEN
  CONV_TAC(LAND_CONV AARCH32_SIMD_EXPAND_CONV) THEN
  REWRITE_TAC[bsaes_round_key; WORD_BYTEREVERSE_REVERSEFIELDS; WORD_EQ_BITS_ALT; DIMINDEX_128] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[BIT_WORD_JOIN; BIT_WORD_SUBWORD; BIT_WORD_REVERSEFIELDS;
              DIMINDEX_32; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* With bytes reversed inside each word, only the top word is the
   counter, in the numeric order VADD.I32 uses. *)
let BSAES_CTR32_COUNTER = prove
 (`!iv i. bsaes_round_key (word_bytereverse (aes_ctr32_block iv i)) =
          word_join
           (word_add (word_bytereverse (word_subword iv (96,32):int32)) (word i):int32)
           (word_subword (usimd4 (word_reversefields 8) iv) (0,96):96 word)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM (CONJUNCT2 (SPEC_ALL BSAES_REVERSE_WORD_BYTES)); aes_ctr32_block] THEN
  ABBREV_TAC `c:int32 = word_add (word_bytereverse (word_subword (iv:int128) (96,32):int32)) (word i)` THEN
  CONV_TAC AARCH32_SIMD_EXPAND_CONV THEN
  REWRITE_TAC[GSYM WORD_BYTEREVERSE_REVERSEFIELDS; WORD_BYTEREVERSE_BYTEREVERSE] THEN
  CONV_TAC WORD_BLAST);;

let BSAES_CTR32_ADD = prove
 (`!c d (nonce:96 word).
     simd4 word_add (word_join (c:int32) nonce:int128) (word_join (d:int32) (word 0:96 word)) =
     word_join (word_add c d:int32) nonce`,
  REPEAT GEN_TAC THEN CONV_TAC(LAND_CONV AARCH32_SIMD_EXPAND_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
  ABBREV_TAC `updated:int32 = word_add c d` THEN
  CONV_TAC WORD_BLAST);;

let BSAES_CTR32_NEXT = prove
 (`!iv i d.
    simd4 word_add (bsaes_round_key (word_bytereverse (aes_ctr32_block iv i)))
                   (word_join (word d:int32) (word 0:96 word)) =
    bsaes_round_key (word_bytereverse (aes_ctr32_block iv (i + d)))`,
  REWRITE_TAC[BSAES_CTR32_COUNTER; BSAES_CTR32_ADD; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

(* The nine VADDs prepare the current batch and the first counter of the
   next batch, which the wrapper saves before entering the cipher. *)
let BSAES_CTR32_COUNTERS_CORRECT = prove
 (`!pc iv i.
    ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0x1220) /\
           read Q0 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv i)) /\
           read Q8 s = word 0x00000001000000000000000000000000 /\
           read Q9 s = word 0x00000002000000000000000000000000)
      (\s. read PC s = word (pc + 0x1244) /\
           read Q1 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv (i + 1))) /\
           read Q2 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv (i + 2))) /\
           read Q3 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv (i + 3))) /\
           read Q4 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv (i + 4))) /\
           read Q5 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv (i + 5))) /\
           read Q6 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv (i + 6))) /\
           read Q7 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv (i + 7))) /\
           read Q10 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv (i + 8))))
      (MAYCHANGE [PC] ,, MAYCHANGE [Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q10])`,
  let vadd n =
    let th = SPECL [`iv:int128`; `i:num`; mk_small_numeral n] BSAES_CTR32_NEXT in
    CONV_RULE (LAND_CONV(WORD_REDUCE_CONV THENC AARCH32_SIMD_EXPAND_CONV THENC
                         WORD_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0])) th in
  let fold = REWRITE_RULE([WORD_ADD_0; GSYM ADD_ASSOC] @ map vadd [1;2;3]) in
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun step -> AARCH32_STEPS_TAC BSAES_CTR32_EXEC [step] THEN
       RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV o fold)) (1--9) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* The compare chain exits after block r. Before that, each conditional
   branch falls through to load the next block. *)
let bsaes_ctr32_tail_events = new_definition
 `bsaes_ctr32_tail_events r pc (buf:int32) =
    ENUMERATEL r (\i.
      let addr = word_add buf (word (16 * i)) in
      let branch = EL i [0x12e4;0x12f4;0x1308;0x1318;0x132c;0x133c] in
      APPEND (if i < 6 then
               [EventJump (word (pc + branch),word (pc + if i + 1 = r then 0x134c else branch + 4))]
              else [])
             [EventStore (addr,16); EventLoad (addr,16)])`;;

let BSAES_CTR32_TAIL_ENUM =
  map (fun n ->
    let th = SPECL [mk_small_numeral n; `f:num->aarch32_uarch_event list`]
                   (INST_TYPE [`:aarch32_uarch_event`, `:A`] ENUMERATEL_ADD1) in
    GEN `f:num->aarch32_uarch_event list` (CONV_RULE (LAND_CONV NUM_REDUCE_CONV) th)) (0--6);;

(* The 1 to 7 block tail uses the same keystream register order as the full
   batch. In each branch r is fixed, so only its first r blocks are read. *)
let BSAES_CTR32_TAIL_CORRECT = prove
 (`!pc r j (buf:int32) (inp:num->int128) (stream:num->int128) e.
    0 < r /\ r < 8 /\ aarch32_nowrap buf (16 * r) /\
    nonoverlapping (word pc,0x135c) (buf,16 * r)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0x12d4) /\
           read R0 s = buf /\ read R1 s = buf /\ read R2 s = word r /\
           read Q0 s = stream j /\ read Q1 s = stream (j + 1) /\
           read Q4 s = stream (j + 2) /\ read Q6 s = stream (j + 3) /\
           read Q3 s = stream (j + 4) /\ read Q7 s = stream (j + 5) /\
           read Q2 s = stream (j + 6) /\
           read (memory :> bytes(buf,16 * r)) s = blocks_num inp j r /\ read events s = e)
      (\s. read PC s = word (pc + 0x134c) /\
           read events s = APPEND (bsaes_ctr32_tail_events r pc buf) e /\
           memaccess_inbounds (bsaes_ctr32_tail_events r pc buf) [buf,16 * r] [buf,16 * r] /\
           read (memory :> bytes(buf,16 * r)) s =
             blocks_num (\i. word_xor (inp i) (stream i)) j r)
      (MAYCHANGE [PC;R0;R1] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * r)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7`
    MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
  map2 (fun count last ->
    let read_blocks = CONV_RULE NUM_REDUCE_CONV (SPEC (mk_small_numeral count) READ_BLOCKS) in
    let expand = FIRST_CONV [BLOCKS_EXPAND_CONV;
      GEN_REWRITE_CONV I [read_blocks] THENC EXPAND_CASES_CONV THENC
      NUM_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0; ADD_CLAUSES]] in
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE expand o
      check (can (term_match [] `read (memory :> bytes(a,n)) s = blocks_num inp j r`) o concl)) THEN
    BSAES_HALVES_TAC THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--last) THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[bsaes_ctr32_tail_events; CONJUNCT1 ENUMERATEL] THEN
    REWRITE_TAC (CONJUNCT1 ENUMERATEL :: BSAES_CTR32_TAIL_ENUM) THEN CONV_TAC(DEPTH_CONV let_CONV) THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[APPEND; WORD_ADD_0; GSYM ADD_ASSOC; GSYM APPEND_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      CONV_TAC expand THEN REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); WORD_ADD_ADD_WORD] THEN
      CONV_TAC WORD_REDUCE_CONV THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES; WORD_XOR_SYM]])
    (1--7) [5;9;14;18;23;27;30]);;

(* Every input of a full batch is loaded before the first in-place store. *)
let BSAES_CTR32_STORE8_CORRECT = prove
 (`!pc j (buf:int32) (inp:num->int128) (stream:num->int128).
    aarch32_nowrap buf 128 /\ nonoverlapping (word pc,0x135c) (buf,128)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0x1268) /\
           read R0 s = buf /\ read R1 s = buf /\
           read Q0 s = stream j /\ read Q1 s = stream (j + 1) /\
           read Q4 s = stream (j + 2) /\ read Q6 s = stream (j + 3) /\
           read Q3 s = stream (j + 4) /\ read Q7 s = stream (j + 5) /\
           read Q2 s = stream (j + 6) /\ read Q5 s = stream (j + 7) /\
           read (memory :> bytes(buf,128)) s = blocks_num inp j 8)
      (\s. read PC s = word (pc + 0x12c4) /\
           read R0 s = word_add buf (word 128) /\ read R1 s = word_add buf (word 128) /\
           read Q8 s = word 0x00000001000000000000000000000000 /\
           read Q9 s = word 0x00000002000000000000000000000000 /\
           read (memory :> bytes(buf,128)) s =
             blocks_num (\i. word_xor (inp i) (stream i)) j 8)
      (MAYCHANGE [PC;R0;R1] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
       MAYCHANGE [memory :> bytes(buf,128)] ,, MAYCHANGE [events])`,
  let expand =
    REWRITE_CONV[ARITH_RULE `128 = 16 * 8`] THENC
    BLOCKS_EXPAND_CONV in
  REWRITE_TAC[fst BSAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE expand o
    check (can (term_match [] `read (memory :> bytes(a,128)) s = blocks_num inp j 8`) o concl)) THEN
  BSAES_HALVES_TAC THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--23) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC expand THEN REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); WORD_ADD_ADD_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES; WORD_XOR_SYM]);;

(* Full-batch stores expose only the in-place buffer address. *)
let BSAES_CTR32_STORE8_SAFE = prove
 (`?f_events. !e pc buf.
    aarch32_nowrap buf 128 /\ nonoverlapping (word pc,0x135c) (buf,128)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0x1268) /\
           read R0 s = buf /\ read R1 s = buf /\ read events s = e)
      (\s. read PC s = word (pc + 0x12c4) /\
           read R0 s = word_add buf (word 128) /\ read R1 s = word_add buf (word 128) /\
           ?delta. read events s = APPEND delta e /\ delta = f_events buf /\
                   memaccess_inbounds delta [buf,128] [buf,128])
      (MAYCHANGE [PC; R0; R1] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE [memory :> bytes(buf,128)] ,, MAYCHANGE [events])`,
  META_EXISTS_TAC THEN REWRITE_TAC[fst BSAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN MAP_EVERY BSAES_TRACE_STEP_TAC (1--23) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISCHARGE_SAFETY_PROPERTY_TAC);;

(* For every tail, its public length selects all loads, stores and branches. *)
let BSAES_CTR32_TAIL_SAFE = prove
 (`!r. 0 < r /\ r < 8
   ==> ?f_events. !e pc buf.
    aarch32_nowrap buf (16 * r) /\ nonoverlapping (word pc,0x135c) (buf,16 * r)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0x12d4) /\
           read R0 s = buf /\ read R1 s = buf /\ read R2 s = word r /\ read events s = e)
      (\s. read PC s = word (pc + 0x134c) /\
           ?delta. read events s = APPEND delta e /\ delta = f_events pc buf /\
                   memaccess_inbounds delta [buf,16 * r] [buf,16 * r])
      (MAYCHANGE [PC; R0; R1] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * r)] ,, MAYCHANGE [events])`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7`
    MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
  map (fun last ->
    META_EXISTS_TAC THEN REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN MAP_EVERY BSAES_TRACE_STEP_TAC (1--last) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISCHARGE_SAFETY_PROPERTY_TAC)
    [5;9;14;18;23;27;30]);;

(* The key converter keeps the first key separate from the planes. Its
   cursor points after the last committed group of eight planes. *)
let bsaes_key_planes = new_definition
 `bsaes_key_planes (ks:int128 list) j =
    EL (j MOD 8) (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (j DIV 8 + 1) ks))))`;;

let BSAES_KEY_PLANE_INDEX = prove
 (`!ks r j. j < 8
    ==> bsaes_key_planes ks (8 * r + j) =
        EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (r + 1) ks))))`,
  SIMP_TAC[bsaes_key_planes; DIV_MULT_ADD; MOD_MULT_ADD; DIV_LT; MOD_LT;
           ADD_CLAUSES; ARITH_EQ]);;

(* VREV32's expanded register result, as the simulator leaves it. *)
let BSAES_REVERSE_REG =
  map (CONV_RULE(LAND_CONV AARCH32_SIMD_EXPAND_CONV))
      (CONJUNCTS (SPEC_ALL BSAES_REVERSE_WORD_BYTES));;

let BSAES_KEY_CONVERT_INIT_CORRECT = prove
 (`!pc n ks (key:int32) (frame:int32).
    0 < n /\ n <= 13 /\ aarch32_nowrap (word pc) 0x135c /\
    aarch32_nowrap key 32 /\ aligned 4 frame /\ aarch32_nowrap frame 16 /\
    nonoverlapping (word pc,0x135c) (frame,16)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0xe30) /\ read R4 s = key /\ read R5 s = word (n + 1) /\
           read R12 s = frame /\
           read (memory :> bytes128 key) s = bsaes_round_key (EL 0 ks) /\
           read (memory :> bytes128 (word_add key (word 16))) s = bsaes_round_key (EL 1 ks))
      (\s. read PC s = word (pc + 0xe70) /\
           read R4 s = word_add key (word 32) /\ read R5 s = word n /\
           read R6 s = word (pc + 0x770) /\ read R12 s = word_add frame (word 16) /\
           read Q8 s = word 0x01010101010101010101010101010101 /\
           read Q9 s = word 0x02020202020202020202020202020202 /\
           read Q10 s = word 0x04040404040404040404040404040404 /\
           read Q11 s = word 0x08080808080808080808080808080808 /\
           read Q12 s = word 0x10101010101010101010101010101010 /\
           read Q13 s = word 0x20202020202020202020202020202020 /\
           read Q14 s = word 0x0004080c0105090d02060a0e03070b0f /\
           read Q15 s = word_bytereverse (EL 1 ks) /\
           read (memory :> bytes128 frame) s = word_bytereverse (EL 0 ks))
      (MAYCHANGE [PC; R4; R5; R6; R12] ,,
       MAYCHANGE [Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE [memory :> bytes(frame,16)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN BSAES_HALVES_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BSAES_CONSTS o
    check (fun th -> fst(strip_comb(concl th)) =
                     `aligned_bytes_loaded:aarch32state->int32->byte list->bool`)) THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--3) THEN
  SUBGOAL_THEN `word_sub (word (pc + 0xe30)) (word 0x6c0):int32 = word (pc + 0x770)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 4 (word (pc + 0x770):int32)` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
    ASM_MESON_TAC[aligned_bytes_loaded_aligned]; ALL_TAC] THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC (4--13) THEN
  RULE_ASSUM_TAC(REWRITE_RULE(AARCH32_JOIN_HALVES :: BSAES_REVERSE_REG)) THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC (14--16) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  ASM_REWRITE_TAC[AARCH32_JOIN_HALVES; GSYM WORD_ADD; GSYM WORD_ADD_ASSOC] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

(* The two VTBLs in the key loop use .LM0, one doubleword at a time. *)
let BSAES_KEY_M0 = prove
 (`!x:int128.
     word_join
       (usimd8 (aarch32_tbl 2 (word_join (word 0:int128) x:256 word))
               (word 0x0004080c0105090d))
       (usimd8 (aarch32_tbl 2 (word_join (word 0:int128) x:256 word))
               (word 0x02060a0e03070b0f)):int128 =
     bsaes_perm bsaes_m0 x`,
  GEN_TAC THEN
  GEN_REWRITE_TAC I [NEON_AES_WORD_EQ_BYTES] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC(BSAES_PERM_LANES @ [bsaes_m0]) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(AARCH32_SIMD_EXPAND_CONV THENC
    TOP_DEPTH_CONV (AARCH32_TBL_CONV ORELSEC WORD_RED_CONV ORELSEC WORD_SIMPLE_SUBWORD_CONV)) THEN
  REWRITE_TAC[]);;

let BSAES_KEY_M0_REG = CONV_RULE (LAND_CONV(AARCH32_SIMD_EXPAND_CONV THENC
  DEPTH_CONV (AARCH32_TBL_CONV ORELSEC WORD_RED_CONV ORELSEC WORD_SIMPLE_SUBWORD_CONV))) (SPEC_ALL BSAES_KEY_M0);;

let BSAES_KEY_PLANE_REG =
  map (CONV_RULE(LAND_CONV(AARCH32_SIMD_EXPAND_CONV THENC DEPTH_CONV WORD_RED_CONV)) o SPEC_ALL)
      BSAES_KEY_PLANES;;

(* The i-th pass converts one round key and loads its successor. *)
let BSAES_KEY_CONVERT_STEP_CORRECT = prove
 (`!pc r (x:int128) (y:int128) (key:int32) (dst:int32).
    0 < r /\ r <= 13 /\ aarch32_nowrap (word pc) 0x135c /\
    aarch32_nowrap key 16 /\ aligned 4 dst /\ aarch32_nowrap dst 128 /\
    nonoverlapping (word pc,0x135c) (dst,128)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0xe70) /\ read R4 s = key /\
           read R5 s = word r /\ read R12 s = dst /\
           read Q8 s = word 0x01010101010101010101010101010101 /\
           read Q9 s = word 0x02020202020202020202020202020202 /\
           read Q10 s = word 0x04040404040404040404040404040404 /\
           read Q11 s = word 0x08080808080808080808080808080808 /\
           read Q12 s = word 0x10101010101010101010101010101010 /\
           read Q13 s = word 0x20202020202020202020202020202020 /\
           read Q14 s = word 0x0004080c0105090d02060a0e03070b0f /\
           read Q15 s = word_bytereverse x /\ read (memory :> bytes128 key) s = bsaes_round_key y)
      (\s. read PC s = word (pc + (if r = 1 then 0xec4 else 0xe70)) /\
           read R4 s = word_add key (word 16) /\ read R5 s = word (r - 1) /\
           read R12 s = word_add dst (word 128) /\ read Q15 s = word_bytereverse y /\
           (!j. j < 8 ==> read (memory :> bytes128 (word_add dst (word (16 * j)))) s =
                 EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd x)))))
      (MAYCHANGE [PC; R4; R5; R12] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(dst,128)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN BSAES_HALVES_TAC THEN
  (* Both halves of Q7 are needed before discarding the earlier states. *)
  AARCH32_VSTEPS_TAC BSAES_CTR32_EXEC (1--2) THEN
  RULE_ASSUM_TAC(CONV_RULE (TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[AARCH32_JOIN_HALVES; BSAES_KEY_M0; BSAES_KEY_M0_REG]) THEN
  DISCARD_OLDSTATE_TAC "s2" THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC (3--18) THEN
  RULE_ASSUM_TAC(REWRITE_RULE(BSAES_REVERSE_REG @ BSAES_KEY_PLANE_REG)) THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC [19] THEN
  RULE_ASSUM_TAC(REWRITE_RULE(AARCH32_JOIN_HALVES :: BSAES_REVERSE_REG)) THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC [20] THEN
  SUBGOAL_THEN `1 <= r` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (word r) (word 1):int32) = 0 <=> r = 1`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[WORD_SUB_WORD_LE; DIMINDEX_32; ARITH_RULE `r <= 13 ==> r - 1 < 2 EXP 32`;
                 VAL_WORD_EQ; ARITH_RULE `1 <= r ==> (r - 1 = 0 <=> r = 1)`]; ALL_TAC] THEN
  DISJ_CASES_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
    (SPEC `r = 1` EXCLUDED_MIDDLE) THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC [21] THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[WORD_SUB_WORD_LE; WORD_SUB_REFL] THEN
  CONV_TAC (DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_ADD_0; el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[WORD_ADD_ADD_WORD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[AARCH32_JOIN_HALVES; bsaes_keyd]);;

let bsaes_key_convert_inv =
 `\i s. read R4 s = word_add key (word (16 * (i + 2))) /\
         read R5 s = word (n - i) /\ read R6 s = word (pc + 0x770) /\
         read R12 s = word_add frame (word (16 + 128 * i)) /\ read LR s = ret /\
         read Q8 s = word 0x01010101010101010101010101010101 /\
         read Q9 s = word 0x02020202020202020202020202020202 /\
         read Q10 s = word 0x04040404040404040404040404040404 /\
         read Q11 s = word 0x08080808080808080808080808080808 /\
         read Q12 s = word 0x10101010101010101010101010101010 /\
         read Q13 s = word 0x20202020202020202020202020202020 /\
         read Q14 s = word 0x0004080c0105090d02060a0e03070b0f /\
         read Q15 s = word_bytereverse (EL (i + 1) ks) /\
         read (memory :> bytes128 frame) s = word_bytereverse (EL 0 ks) /\
         read (memory :> bytes(key,16 * (n + 2))) s =
           blocks_num (\j. EL j (bsaes_schedule n ks)) 0 (n + 2) /\
         read (memory :> bytes(word_add frame (word 16),16 * (8 * i))) s =
           blocks_num (bsaes_key_planes ks) 0 (8 * i)`;;

let BSAES_KEY_SOURCE_TAC j =
  FIRST_ASSUM(fun th ->
    if can (term_match [] `read (memory :> bytes(key,m)) s = blocks_num (\j. EL j (bsaes_schedule n ks)) 0 k`) (concl th)
    then MP_TAC(SPEC j (REWRITE_RULE[READ_BLOCKS] th)) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0; MULT_CLAUSES] THEN
  ASM_SIMP_TAC[BSAES_SCHEDULE_EL] THEN
  TRY (SUBGOAL_THEN (mk_comb(mk_comb(`(<):num->num->bool`,j),`n + 2:num`)) ASSUME_TAC THENL
        [ASM_ARITH_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[BSAES_SCHEDULE_EL; ARITH] THEN DISCH_TAC;;

let BSAES_KEY_CONVERT_CORRECT = prove
 (`!pc n ks (key:int32) (frame:int32) ret.
    0 < n /\ n <= 13 /\ aarch32_nowrap (word pc) 0x135c /\
    aarch32_nowrap key (16 * (n + 2)) /\
    aligned 4 frame /\ aarch32_nowrap frame (16 + 128 * n) /\
    nonoverlapping (word pc,0x135c) (frame,16 + 128 * n) /\
    nonoverlapping (key,16 * (n + 2)) (frame,16 + 128 * n) /\
    aarch32_bx_target ret
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0xe30) /\ read R4 s = key /\ read R5 s = word (n + 1) /\
           read R12 s = frame /\ read LR s = ret /\
           read (memory :> bytes(key,16 * (n + 2))) s =
             blocks_num (\j. EL j (bsaes_schedule n ks)) 0 (n + 2))
      (\s. read PC s = ret /\ read R6 s = word (pc + 0x770) /\
           read R12 s = word_add frame (word (16 + 128 * n)) /\
           read Q7 s = word 0x63636363636363636363636363636363 /\
           read Q15 s = word_bytereverse (EL (n + 1) ks) /\
           read (memory :> bytes128 frame) s = word_bytereverse (EL 0 ks) /\
           read (memory :> bytes(word_add frame (word 16),16 * (8 * n))) s =
             blocks_num (bsaes_key_planes ks) 0 (8 * n))
      (MAYCHANGE [PC; R4; R5; R6; R12] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(frame,16 + 128 * n)] ,,
       MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `n:num` `pc + 0xe70` `pc + 0xec4` bsaes_key_convert_inv THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN
    BSAES_KEY_SOURCE_TAC `0` THEN BSAES_KEY_SOURCE_TAC `1` THEN
    MP_TAC(SPECL [`pc:num`;`n:num`;`ks:int128 list`;`key:int32`;`frame:int32`]
                 BSAES_KEY_CONVERT_INIT_CORRECT) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `aarch32_nowrap key (16 * (n + 2))` THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
        UNDISCH_TAC `aarch32_nowrap frame (16 + 128 * n)` THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
        MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
        MAP_EVERY EXISTS_TAC [`word pc:int32`;`0x135c`;`frame:int32`;`16 + 128 * n`] THEN
        ASM_REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0] THEN ASM_ARITH_TAC]; ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
    ENSURES_FINAL_STATE_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUB_0; blocks_num;
                    READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    BSAES_KEY_SOURCE_TAC `i + 2` THEN
    MP_TAC(SPECL [`pc:num`;`n - i:num`;`EL (i + 1) (ks:int128 list)`;
      `EL (i + 2) (ks:int128 list)`;`word_add key (word (16 * (i + 2))):int32`;
      `word_add frame (word (16 + 128 * i)):int32`] BSAES_KEY_CONVERT_STEP_CORRECT) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THENL
       [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * (n + 2)` THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THENL
         [CONV_TAC DIVIDES_CONV;
          MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC THENL
           [CONV_TAC DIVIDES_CONV; MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC DIVIDES_CONV]];
        MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 + 128 * n` THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
        MAP_EVERY EXISTS_TAC [`word pc:int32`;`0x135c`;`frame:int32`;`16 + 128 * n`] THEN
        ASM_REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0;
           WORD_RULE `word_sub (word_add a b) a:int32 = b`] THEN
        ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_32; ARITH_RULE `i < n /\ n <= 13 ==> 16 + 128 * i < 2 EXP 32`] THEN
        ASM_ARITH_TAC]; ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN `(n - i = 1 <=> ~(i + 1 < n)) /\ (n - i - 1 = n - (i + 1))`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[WORD_ADD_ADD_WORD;
        ARITH_RULE `16 * (i + 2) + 16 = 16 * ((i + 1) + 2) /\
                    16 + 128 * i + 128 = 16 + 128 * (i + 1) /\
                    (i + 1) + 1 = i + 2 /\ 8 * (i + 1) = 8 * i + 8`] THEN
    GEN_REWRITE_TAC ONCE_DEPTH_CONV [BLOCKS_APPEND] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_ADD_WORD; ARITH;
        ARITH_RULE `16 * (8 * i) = 128 * i /\ (16 + 128 * i) + 128 = 16 + 128 * (i + 1)`] THEN
    CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV (SPEC `8` READ_BLOCKS)] THEN
      SIMP_TAC[BSAES_KEY_PLANE_INDEX] THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUB_REFL] THEN ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]
 );;

let BSAES_KEY_CONVERT_SAFE = prove
 (`!n. n = 9 \/ n = 11 \/ n = 13
    ==> ?f_events. !e pc key frame ret.
        aarch32_nowrap (word pc) 0x135c /\
        aarch32_nowrap key (16 * (n + 2)) /\ aligned 4 frame /\
        aarch32_nowrap frame (16 + 128 * n) /\
        nonoverlapping (word pc,0x135c) (frame,16 + 128 * n) /\ aarch32_bx_target ret
        ==> ensures aarch32
            (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
                 read PC s = word (pc + 0xe30) /\ read R4 s = key /\
                 read R5 s = word (n + 1) /\ read R12 s = frame /\
                 read LR s = ret /\ read events s = e)
            (\s. read PC s = ret /\ read R6 s = word (pc + 0x770) /\
                 read R12 s = word_add frame (word (16 + 128 * n)) /\
                 ?delta. read events s = APPEND delta e /\ delta = f_events pc key frame ret /\
                         memaccess_inbounds delta [word pc,0x135c;key,16 * (n + 2)] [frame,16 + 128 * n])
            (MAYCHANGE [PC; R4; R5; R6; R12] ,,
             MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
             MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(frame,16 + 128 * n)] ,,
             MAYCHANGE [events])`,
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
  map (fun rounds ->
    META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS; fst BSAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN MAP_EVERY BSAES_TRACE_STEP_TAC (1--3) THEN
    SUBGOAL_THEN `word_sub (word (pc + 0xe30)) (word 0x6c0):int32 = word (pc + 0x770)`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    SUBGOAL_THEN `aligned 4 (word (pc + 0x770):int32)` ASSUME_TAC THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
      ASM_MESON_TAC[aligned_bytes_loaded_aligned]; ALL_TAC] THEN
    MAP_EVERY BSAES_TRACE_STEP_TAC (4--(16 + 21 * rounds + 2)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISCHARGE_SAFETY_PROPERTY_TAC)
    [9;11;13]);;

(* Allocates the scratch frame and calls the key converter. *)
let BSAES_CTR32_ENTER_CORRECT = prove
 (`!pc n (key:int32) (ivec:int32) (frame:int32).
    aligned 4 frame /\ aarch32_nowrap frame (144 + 128 * n + 4) /\ aarch32_nowrap key 244 /\
    aligned 4 key /\ aarch32_nowrap (word pc) 0x135c
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x11bc) /\
           read R12 s = word_add frame (word (144 + 128 * n)) /\
           read SP s = word_add frame (word (48 + 128 * n)) /\
           read R3 s = key /\
           read (memory :> bytes32 (word_add frame (word (144 + 128 * n)))) s = ivec /\
           read (memory :> bytes32 (word_add key (word 240))) s = word (n + 1))
      (\s. read PC s = word (pc + 0xe30) /\ read LR s = word (pc + 0x11e4) /\
           read R8 s = ivec /\ read R9 s = word_add frame (word (32 + 128 * n)) /\
           read R10 s = word (n + 1) /\ read R4 s = key /\ read R5 s = word (n + 1) /\
           read R12 s = frame /\ read SP s = frame)
      (MAYCHANGE [PC; LR; SP; R4; R5; R8; R9; R10; R12] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `aligned 4 (word_add frame (word (144 + 128 * n)):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THENL
     [CONV_TAC DIVIDES_CONV;
      MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC THENL
       [CONV_TAC DIVIDES_CONV; MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC DIVIDES_CONV]]; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add frame (word (144 + 128 * n))) 4` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `144 + 128 * n + 4` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `aligned 4 (word_add key (word 240):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add key (word 240)) 4` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `244` THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--10) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_SHL_WORD; GSYM WORD_ADD; GSYM ADD_ASSOC; MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN
  CONV_TAC WORD_RULE);;

(* Finishes the frame and converts the incoming counter to VADD.I32 order. *)
let BSAES_CTR32_PREPARE_CORRECT = prove
 (`!pc n ks (frame:int32) (ivec:int32) iv.
    n <= 13 /\ aligned 4 frame /\ aarch32_nowrap frame (32 + 128 * n) /\
    aarch32_nowrap ivec 16 /\
    nonoverlapping (word pc,0x135c) (frame,32 + 128 * n) /\
    nonoverlapping (ivec,16) (frame,32 + 128 * n)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0x11e4) /\
           read SP s = frame /\ read R6 s = word (pc + 0x770) /\
           read R8 s = ivec /\ read R12 s = word_add frame (word (16 + 128 * n)) /\
           read Q7 s = word 0x63636363636363636363636363636363 /\
           read Q15 s = word_bytereverse (EL (n + 1) ks) /\
           read (memory :> bytes128 frame) s = word_bytereverse (EL 0 ks) /\
           read (memory :> bytes128 ivec) s = iv)
      (\s. read PC s = word (pc + 0x1220) /\ read R8 s = word (pc + 0x780) /\
           read (memory :> bytes128 frame) s = bsaes_round_key (EL 0 ks) /\
           read (memory :> bytes128 (word_add frame (word (16 + 128 * n)))) s =
             bsaes_last_key (EL (n + 1) ks) /\
           read Q0 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv 0)) /\
           read Q8 s = word 0x00000001000000000000000000000000 /\
           read Q9 s = word 0x00000002000000000000000000000000)
      (MAYCHANGE [PC; R8] ,, MAYCHANGE [Q0; Q4; Q7; Q8; Q9] ,,
       MAYCHANGE [memory :> bytes(frame,16);
                  memory :> bytes(word_add frame (word (16 + 128 * n)),16)] ,,
       MAYCHANGE [events])`,
  let iv_reverse = REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE]
    (INST [`word_bytereverse (iv:int128)`,`x:int128`] (el 1 BSAES_REVERSE_REG)) in
  REWRITE_TAC[fst BSAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES; AES_CTR32_BLOCK_0] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `aligned 4 (word_add frame (word (16 + 128 * n)):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THENL
     [CONV_TAC DIVIDES_CONV;
      MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC THENL
       [CONV_TAC DIVIDES_CONV; MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC DIVIDES_CONV]]; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add frame (word (16 + 128 * n))) 16` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `32 + 128 * n` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap frame 16` ASSUME_TAC THENL
   [UNDISCH_TAC `aarch32_nowrap frame (32 + 128 * n)` THEN
    REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_add frame (word (16 + 128 * n)):int32,16) (frame,16)`
    ASSUME_TAC THENL
   [REWRITE_TAC[NONOVERLAPPING_QFREE; DIMINDEX_32;
       WORD_RULE `word_sub (word_add a b) a:int32 = b`] THEN
    ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_32; ARITH_RULE `n <= 13 ==> 16 + 128 * n < 2 EXP 32`] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN BSAES_HALVES_TAC THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--10) THEN
  RULE_ASSUM_TAC(REWRITE_RULE(AARCH32_JOIN_HALVES :: BSAES_REVERSE_REG)) THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC (11--13) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); WORD_ADD_ADD_WORD; bsaes_last_key] THEN
  ASM_REWRITE_TAC(AARCH32_JOIN_HALVES :: WORD_XOR_SYM :: BSAES_REVERSE_REG) THEN
  REWRITE_TAC[iv_reverse; GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* The public block count selects between the full-batch and tail stores. *)
let BSAES_CTR32_BATCH_BRANCH_CORRECT = prove
 (`!pc r e. 0 < r /\ r < 2 EXP 32
      ==> ensures aarch32
        (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
             read PC s = word (pc + 0x1260) /\ read R2 s = word r /\ read events s = e)
        (\s. read PC s = word (pc + if r < 8 then 0x12d4 else 0x1268) /\
             read R2 s = word (if r < 8 then r else r - 8) /\
             (8 <= r ==> (read ZF s <=> r = 8)) /\
             read events s =
               CONS (EventJump (word (pc + 0x1264),
                     word (pc + if r < 8 then 0x12d0 else 0x1268))) e)
        (MAYCHANGE [PC; R2] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC BSAES_CTR32_EXEC [1] THEN
  SUBGOAL_THEN `val (word r:int32) = r` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN ASM_REWRITE_TAC[DIMINDEX_32]; ALL_TAC] THEN
  ASM_CASES_TAC `r < 8` THENL
   [AARCH32_CMP_FLAGS_TAC [ASSUME `val (word r:int32) = r`;
      MP (ARITH_RULE `r < 8 ==> ~(8 <= r)`) (ASSUME `r < 8`)] THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC [2;3] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y:int32 = x`];
    SUBGOAL_THEN `8 <= r` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    AARCH32_CMP_FLAGS_TAC [ASSUME `val (word r:int32) = r`; ASSUME `8 <= r`] THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC [2] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[WORD_SUB_WORD_LE]]);;

(* A full batch reloads the next counter. When its count reaches zero it
   skips the next cipher call and jumps directly to the epilogue. *)
let BSAES_CTR32_BATCH_NEXT_CORRECT = prove
 (`!pc (next:int32) (c:int128) (r:num).
     aligned 4 next /\ aarch32_nowrap next 16
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
            read PC s = word (pc + 0x12c4) /\ read R9 s = next /\
            (read ZF s <=> r = 0) /\ read (memory :> bytes128 next) s = c)
       (\s. read PC s = word (pc + if r = 0 then 0x134c else 0x1220) /\ read Q0 s = c)
       (MAYCHANGE [PC] ,, MAYCHANGE [Q0] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN BSAES_HALVES_TAC THEN
  DISJ_CASES_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
    (SPEC `r = 0` EXCLUDED_MIDDLE) THENL
   [AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--3);
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--2)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES]);;

(* Each batch computes eight keystream blocks, even for a partial tail. The
   saved counter is the first counter of the next batch. *)
let BSAES_CTR32_BATCH_CIPHER_CORRECT = prove
 (`!pc n ks (frame:int32) (next:int32) iv i.
    aarch32_nowrap (word pc) 0x135c /\ 0 < n /\ n <= 13 /\
    aligned 4 frame /\ aarch32_nowrap frame (32 + 128 * n) /\
    aligned 4 next /\ aarch32_nowrap next 16 /\
    ALL (nonoverlapping (next,16)) [word pc,0x135c;frame,32 + 128 * n]
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0x1220) /\ read SP s = frame /\
           read R8 s = word (pc + 0x780) /\ read R9 s = next /\ read R10 s = word (n + 1) /\
           read Q0 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv i)) /\
           read Q8 s = word 0x00000001000000000000000000000000 /\
           read Q9 s = word 0x00000002000000000000000000000000 /\
           read (memory :> bytes128 frame) s = bsaes_round_key (EL 0 ks) /\
           (!r j. r < n /\ j < 8
             ==> read (memory :> bytes128 (word_add frame (word (16 + 128 * r + 16 * j)))) s =
               EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (r + 1) ks))))) /\
           read (memory :> bytes128 (word_add frame (word (16 + 128 * n)))) s =
             bsaes_last_key (EL (n + 1) ks))
      (\s. read PC s = word (pc + 0x1260) /\
           read Q0 s = word_bytereverse (aes_fips_cipher n (word_bytereverse (aes_ctr32_block iv i)) ks) /\
           read Q1 s = word_bytereverse (aes_fips_cipher n (word_bytereverse (aes_ctr32_block iv (i + 1))) ks) /\
           read Q4 s = word_bytereverse (aes_fips_cipher n (word_bytereverse (aes_ctr32_block iv (i + 2))) ks) /\
           read Q6 s = word_bytereverse (aes_fips_cipher n (word_bytereverse (aes_ctr32_block iv (i + 3))) ks) /\
           read Q3 s = word_bytereverse (aes_fips_cipher n (word_bytereverse (aes_ctr32_block iv (i + 4))) ks) /\
           read Q7 s = word_bytereverse (aes_fips_cipher n (word_bytereverse (aes_ctr32_block iv (i + 5))) ks) /\
           read Q2 s = word_bytereverse (aes_fips_cipher n (word_bytereverse (aes_ctr32_block iv (i + 6))) ks) /\
           read Q5 s = word_bytereverse (aes_fips_cipher n (word_bytereverse (aes_ctr32_block iv (i + 7))) ks) /\
           read (memory :> bytes128 next) s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv (i + 8))))
      (MAYCHANGE [PC; LR; R4; R5; R6] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(next,16)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN BSAES_HALVES_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BSAES_CONSTS o
    check (fun th -> fst(strip_comb(concl th)) =
                     `aligned_bytes_loaded:aarch32state->int32->byte list->bool`)) THEN
  MP_TAC(SPECL [`pc:num`; `iv:int128`; `i:num`] BSAES_CTR32_COUNTERS_CORRECT) THEN
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
  SUBGOAL_THEN `aligned 4 (word (pc + 0x780):int32) /\
                aligned 4 (word_add frame (word 16):int32)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[WORD_ADD] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
    ASM_MESON_TAC[aligned_bytes_loaded_aligned]; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add frame (word 16)) (128 * n + 16)` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `32 + 128 * n` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC (2--8) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[AARCH32_JOIN_HALVES; WORD_ADD_ADD_WORD]) THEN
  SUBGOAL_THEN `word_sub (word (pc + 0x780)) (word 48):int32 = word (pc + 0x750)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  let counters = map (fun d ->
    let i = if d = 0 then `i:num` else mk_binop `(+):num->num->num` `i:num` (mk_small_numeral d) in
    vsubst[i,`i:num`] `word_bytereverse (aes_ctr32_block iv i):int128`) (0--7) in
  MP_TAC(SPECL ([`pc:num`; `n:num`; `ks:int128 list`; `word_add frame (word 16):int32`;
    `word (pc + 0x1260):int32`] @ counters) BSAES_ENCRYPT8_CORE_CORRECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
    ASM_MESON_TAC[aligned_bytes_loaded_aligned]; ALL_TAC] THEN
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; WORD_ADD_ADD_WORD; ADD_ASSOC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN
  AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s9" THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  ASM_REWRITE_TAC[AARCH32_JOIN_HALVES]);;

(* The key converter and its caller share the frame below the next counter.
   At the first batch, the entire middle-round schedule is bitsliced. *)
let BSAES_CTR32_SETUP_CORRECT = prove
 (`!pc n ks (frame:int32) (key:int32) (ivec:int32) iv.
     0 < n /\ n <= 13 /\ aarch32_nowrap (word pc) 0x135c /\
     aligned 4 frame /\ aligned 4 key /\ aarch32_nowrap key 244 /\ aarch32_nowrap ivec 16 /\
     aarch32_nowrap frame (144 + 128 * n + 4) /\
     ALL (nonoverlapping (frame,32 + 128 * n)) [word pc,0x135c; key,244; ivec,16]
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
            read PC s = word (pc + 0x11bc) /\
            read R12 s = word_add frame (word (144 + 128 * n)) /\
            read SP s = word_add frame (word (48 + 128 * n)) /\
            read R3 s = key /\
            read (memory :> bytes32 (word_add frame (word (144 + 128 * n)))) s = ivec /\
            read (memory :> bytes32 (word_add key (word 240))) s = word (n + 1) /\
            read (memory :> bytes(key,16 * (n + 2))) s =
              blocks_num (\j. EL j (bsaes_schedule n ks)) 0 (n + 2) /\
            read (memory :> bytes128 ivec) s = iv)
       (\s. read PC s = word (pc + 0x1220) /\
            read SP s = frame /\ read R8 s = word (pc + 0x780) /\
            read R9 s = word_add frame (word (32 + 128 * n)) /\
            read R10 s = word (n + 1) /\
            read Q0 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv 0)) /\
            read Q8 s = word 0x00000001000000000000000000000000 /\
            read Q9 s = word 0x00000002000000000000000000000000 /\
            read (memory :> bytes128 frame) s = bsaes_round_key (EL 0 ks) /\
            (!r j. r < n /\ j < 8
              ==> read (memory :> bytes128 (word_add frame (word (16 + 128 * r + 16 * j)))) s =
                    EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (r + 1) ks))))) /\
            read (memory :> bytes128 (word_add frame (word (16 + 128 * n)))) s =
              bsaes_last_key (EL (n + 1) ks))
       (MAYCHANGE [PC; LR; SP; R4; R5; R6; R8; R9; R10; R12] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(frame,32 + 128 * n)] ,,
        MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`; `n:num`; `key:int32`; `ivec:int32`; `frame:int32`] BSAES_CTR32_ENTER_CORRECT) THEN
  ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
  SUBGOAL_THEN `aarch32_nowrap frame (16 + 128 * n) /\ aarch32_nowrap frame (32 + 128 * n)`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `aarch32_nowrap frame (144 + 128 * n + 4)` THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `n:num`; `ks:int128 list`; `key:int32`; `frame:int32`;
                `word(pc + 0x11e4):int32`] BSAES_KEY_CONVERT_CORRECT) THEN
  ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `aarch32_nowrap key 244` THEN REWRITE_TAC[aarch32_nowrap] THEN ASM_ARITH_TAC;
      NONOVERLAPPING_TAC;
      NONOVERLAPPING_TAC;
      REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
      ASM_MESON_TAC[aligned_bytes_loaded_aligned]];
    ALL_TAC] THEN
  AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s2" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `16 * 8 * n = 128 * n`]) THEN
  MP_TAC(SPECL [`pc:num`; `n:num`; `ks:int128 list`; `frame:int32`; `ivec:int32`; `iv:int128`]
               BSAES_CTR32_PREPARE_CORRECT) THEN
  ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s3" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM (ARITH_RULE `16 * 8 * n = 128 * n`); GSYM MULT_ASSOC; READ_BLOCKS] o
    check (can (term_match [] `read (memory :> bytes(a,len)) s = blocks_num (bsaes_key_planes ks) 0 m`) o concl)) THEN
  DISCH_THEN(MP_TAC o SPEC `8 * r + j`) THEN
  ASM_SIMP_TAC[BSAES_KEY_PLANE_INDEX; ADD_CLAUSES; WORD_ADD_ADD_WORD; LEFT_ADD_DISTRIB;
               ARITH_RULE `16 * 8 * r = 128 * r`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let bsaes_ctr32_stream = new_definition
 `bsaes_ctr32_stream n ks iv i =
    word_bytereverse (aes_fips_cipher n (word_bytereverse (aes_ctr32_block iv i)) ks)`;;

let bsaes_ctr32_loop_inv =
 `\i s. read SP s = frame /\ read R8 s = word (pc + 0x780) /\ read R9 s = next /\
         read R10 s = word (n + 1) /\
         read R0 s = word_add buf (word (16 * (8 * i))) /\
         read R1 s = word_add buf (word (16 * (8 * i))) /\ read R2 s = word (nb - 8 * i) /\
         read Q0 s = bsaes_round_key (word_bytereverse (aes_ctr32_block iv (8 * i))) /\
         read Q8 s = word 0x00000001000000000000000000000000 /\
         read Q9 s = word 0x00000002000000000000000000000000 /\
         read (memory :> bytes128 frame) s = bsaes_round_key (EL 0 ks) /\
         (!r j. r < n /\ j < 8
           ==> read (memory :> bytes128 (word_add frame (word (16 + 128 * r + 16 * j)))) s =
                EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (r + 1) ks))))) /\
         read (memory :> bytes128 (word_add frame (word (16 + 128 * n)))) s =
           bsaes_last_key (EL (n + 1) ks) /\
         read (memory :> bytes(buf,16 * (8 * i))) s =
           blocks_num (\j. word_xor (inp j) (bsaes_ctr32_stream n ks iv j)) 0 (8 * i) /\
         read (memory :> bytes(word_add buf (word (16 * (8 * i))),16 * (nb - 8 * i))) s =
           blocks_num inp (8 * i) (nb - 8 * i)`;;

(* Every invocation of the eight-block cipher consumes only stack and code
   data. The batch index determines the first counter and remaining count. *)
let BSAES_CTR32_DO_CIPHER_TAC =
  MP_TAC(SPECL [`pc:num`;`n:num`;`ks:int128 list`;`frame:int32`;`next:int32`;
      `iv:int128`;`8 * i`] BSAES_CTR32_BATCH_CIPHER_CORRECT) THEN
  ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; ALL; NONOVERLAPPING_CLAUSES] THEN
  AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM bsaes_ctr32_stream]) THEN
  MP_TAC(SPECL [`pc:num`;`nb - 8 * i`;`read events s1`] BSAES_CTR32_BATCH_BRANCH_CORRECT) THEN
  ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS] THEN ANTS_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s2";;

let BSAES_CTR32_LOOP_BODY_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `8 <= nb - 8 * i /\ ~(nb - 8 * i < 8)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `nb - 8 * i = 8 + (nb - 8 * (i + 1))`
    (fun th -> RULE_ASSUM_TAC(fun t ->
      if can (term_match [] `read (memory :> bytes(a,len)) s = blocks_num f j k`) (concl t)
      then REWRITE_RULE[th; BLOCKS_APPEND; ADD_CLAUSES] t else t)) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl))) THEN
  BSAES_CTR32_DO_CIPHER_TAC THEN
  MP_TAC(SPECL [`pc:num`;`8 * i`;`word_add buf (word (16 * (8 * i))):int32`;
                `inp:num->int128`;`bsaes_ctr32_stream n ks iv`] BSAES_CTR32_STORE8_CORRECT) THEN
  REWRITE_TAC[fst BSAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      NONOVERLAPPING_TAC]; ALL_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s3" THEN
  SUBGOAL_THEN `(nb - 8 * i = 8 <=> nb - 8 * (i + 1) = 0) /\
                nb - 8 * i - 8 = nb - 8 * (i + 1)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`next:int32`;
      `bsaes_round_key (word_bytereverse (aes_ctr32_block iv (8 * i + 8)))`;
      `nb - 8 * (i + 1)`] BSAES_CTR32_BATCH_NEXT_CORRECT) THEN
  ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s4" THEN
  ENSURES_FINAL_STATE_TAC THEN
  let advance = ARITH_RULE `8 * (i + 1) = 8 * i + 8` in
  RULE_ASSUM_TAC(REWRITE_RULE[advance; WORD_ADD_ADD_WORD]) THEN
  REWRITE_TAC[advance] THEN GEN_REWRITE_TAC ONCE_DEPTH_CONV [BLOCKS_APPEND] THEN
  REWRITE_TAC[WORD_ADD_ADD_WORD; LEFT_ADD_DISTRIB; ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `nb - (8 * i + 8) = 0 <=> ~(i + 1 < k) /\ nb = 8 * k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_CASES_TAC `i + 1 < k` THEN ASM_CASES_TAC `nb = 8 * k` THEN ASM_REWRITE_TAC[]];;

(* The final short batch uses the same cipher and stops once it has consumed
   the remaining input. A run with zero remaining blocks is already done. *)
let BSAES_CTR32_LOOP_EXIT_TAC =
  ASM_CASES_TAC `nb = 8 * k` THENL
   [ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `0 < nb - 8 * k /\ nb - 8 * k < 8` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    (* Instantiate the same helper at the batch cursor k. *)
    ABBREV_TAC `i = k:num` THEN BSAES_CTR32_DO_CIPHER_TAC THEN
    MP_TAC(SPECL [`pc:num`;`nb - 8 * k`;`8 * k`;`word_add buf (word (16 * (8 * k))):int32`;
                 `inp:num->int128`;`bsaes_ctr32_stream n ks iv`;`read events s2`]
          BSAES_CTR32_TAIL_CORRECT) THEN
    REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        NONOVERLAPPING_TAC]; ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s3" THEN
    ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN `nb = 8 * k + (nb - 8 * k)` (fun th -> GEN_REWRITE_TAC ONCE_DEPTH_CONV [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC ONCE_DEPTH_CONV [BLOCKS_APPEND] THEN ASM_REWRITE_TAC[ADD_CLAUSES]];;

let BSAES_CTR32_LOOP_CORRECT = prove
 ((let vars, body = strip_forall `!pc nb n ks (buf:int32) (frame:int32) (next:int32) iv (inp:num->int128).
    8 <= nb /\ 16 * nb < 2 EXP 32 /\ 0 < n /\ n <= 13 /\
    aarch32_nowrap (word pc) 0x135c /\ aarch32_nowrap buf (16 * nb) /\
    aligned 4 frame /\ aarch32_nowrap frame (32 + 128 * n) /\ aligned 4 next /\ aarch32_nowrap next 16 /\
    ALL (nonoverlapping (buf,16 * nb)) [word pc,0x135c; frame,32 + 128 * n; next,16] /\
    ALL (nonoverlapping (next,16)) [word pc,0x135c; frame,32 + 128 * n]
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x1220) /\ ctr_invariant 0 s)
      (\s. read PC s = word (pc + 0x134c) /\
           read (memory :> bytes(buf,16 * nb)) s =
             blocks_num (\i. word_xor (inp i) (bsaes_ctr32_stream n ks iv i)) 0 nb)
      (MAYCHANGE [PC; LR; R0; R1; R2; R4; R5; R6] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb);memory :> bytes(next,16)] ,,
       MAYCHANGE [events])` in
    list_mk_forall (vars, vsubst [bsaes_ctr32_loop_inv,`ctr_invariant:num->aarch32state->bool`] body)),
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; ALL; NONOVERLAPPING_CLAUSES] THEN BETA_TAC THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. 8 * k <= nb /\ nb < 8 * k + 8` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `nb DIV 8` THEN MP_TAC(SPECL [`nb:num`; `8`] DIVISION) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `k:num` `pc + 0x1220` `pc + (if nb = 8 * k then 0x134c else 0x1220)`
    bsaes_ctr32_loop_inv THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    BSAES_CTR32_LOOP_BODY_TAC;
    BSAES_CTR32_LOOP_EXIT_TAC]);;

(* The saved registers are above the scratch counter and converted keys. *)
let BSAES_CTR32_SUBROUTINE_CORRECT = prove
 (`!n pc nb (buf:int32) key ks inp ivec iv (frame:int32) ret.
    (n = 9 \/ n = 11 \/ n = 13) /\ 8 <= nb /\ 16 * nb < 2 EXP 32 /\
    aligned 4 frame /\ aligned 4 key /\ aarch32_bx_target ret /\
    aarch32_nowrap (word pc) 0x135c /\ aarch32_nowrap buf (16 * nb) /\
    aarch32_nowrap frame (144 + 128 * n + 4) /\ aarch32_nowrap key 244 /\ aarch32_nowrap ivec 16 /\
    nonoverlapping (word pc,0x135c) (buf,16 * nb) /\
    ALL (nonoverlapping (frame,144 + 128 * n))
        [word pc,0x135c; buf,16 * nb; key,244; ivec,16;
         word_add frame (word (144 + 128 * n)),4]
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0x11b0) /\
           read SP s = word_add frame (word (144 + 128 * n)) /\ read LR s = ret /\
           C_ARGUMENTS [buf; buf; word nb; key] s /\
           read (memory :> bytes32 (word_add frame (word (144 + 128 * n)))) s = ivec /\
           read (memory :> bytes128 ivec) s = iv /\
           read (memory :> bytes32 (word_add key (word 240))) s = word (n + 1) /\
           (!j. j < n + 2
                 ==> read (memory :> bytes128 (word_add key (word (16 * j)))) s =
                        EL j (bsaes_schedule n ks)) /\
           (!i. i < nb
                 ==> read (memory :> bytes128 (word_add buf (word (16 * i)))) s = inp i))
      (\s. read PC s = ret /\
           (!i. i < nb
                 ==> read (memory :> bytes128 (word_add buf (word (16 * i)))) s =
                      word_xor (inp i) (bsaes_ctr32_stream n ks iv i)))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(buf,16 * nb); memory :> bytes(frame,144 + 128 * n)])`,
  let rounds_case n =
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
      [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `Q4`; `Q5`; `Q6`; `Q7`] THEN
    ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--3) THEN
    let rounds = mk_small_numeral n in
    let next = mk_binop `word_add:int32->int32->int32` `frame:int32`
                 (mk_comb(`word:num->int32`,mk_small_numeral (32+128*n))) in
    MP_TAC(SPECL [`pc:num`;rounds;`ks:int128 list`;`frame:int32`;`key:int32`;`ivec:int32`;`iv:int128`]
                 BSAES_CTR32_SETUP_CORRECT) THEN
    REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; ALL; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s4" THEN
    MAP_EVERY (fun (off,len) ->
      MP_TAC(SPECL [`frame:int32`;mk_small_numeral (148 + 128*n);
                    mk_small_numeral off;mk_small_numeral len] AARCH32_NOWRAP_OFFSET) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC)
      [0,32 + 128*n; 32 + 128*n,16] THEN
    MP_TAC(SPECL [`pc:num`;`nb:num`;rounds;`ks:int128 list`;`buf:int32`;`frame:int32`;next;`iv:int128`;
                  `inp:num->int128`] BSAES_CTR32_LOOP_CORRECT) THEN
    REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; ALL; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s5" THENL
     [REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES; SUB_0; blocks_num;
                  READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
       REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC (6--9) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] in
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              fst BSAES_CTR32_EXEC; ALL; NONOVERLAPPING_CLAUSES; READ_BLOCKS_0] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
  map rounds_case [9;11;13]);;

(* The batch prefix reads round key zero and the ShiftRows table and saves
   the next counter before the cipher. It does not inspect their contents. *)
let BSAES_CTR32_CIPHER_SAFE = prove
 (`!n pc frame next.
        (n = 9 \/ n = 11 \/ n = 13) /\ aarch32_nowrap (word pc) 0x135c /\
        aligned 4 frame /\ aarch32_nowrap frame (32 + 128 * n) /\
        aligned 4 next /\ aarch32_nowrap next 16 /\
        nonoverlapping (word pc,0x135c) (next,16)
        ==> ?delta. !e. ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
               read PC s = word (pc + 0x1220) /\ read SP s = frame /\
               read R8 s = word (pc + 0x780) /\ read R9 s = next /\
               read R10 s = word (n + 1) /\ read events s = e)
          (\s. read PC s = word (pc + 0x1260) /\
               read events s = APPEND delta e /\
               memaccess_inbounds delta [word pc,0x135c;frame,32 + 128 * n] [next,16])
          (MAYCHANGE [PC; LR; R4; R5; R6] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(next,16)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst BSAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC `n:num` BSAES_ENCRYPT8_CORE_SAFE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `core:num->int32->int32->aarch32_uarch_event list` (LABEL_TAC "core")) THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned 4 (word(pc + 0x780):int32) /\
                aligned 4 (word_add frame (word 16):int32) /\
                aarch32_bx_target (word(pc + 0x1260):int32)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
    ASM_MESON_TAC[aligned_bytes_loaded_aligned];
    ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add frame (word 16)) (128 * n + 16)` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `32 + 128 * n` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY BSAES_TRACE_STEP_TAC (1--16) THEN
  SUBGOAL_THEN `word_sub (word (pc + 0x780)) (word 48):int32 = word (pc + 0x750)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REMOVE_THEN "core" (MP_TAC o SPECL [`read events s16`; `pc:num`;
       `word_add frame (word 16):int32`; `word(pc + 0x1260):int32`]) THEN
  ASM_REWRITE_TAC[SOME_FLAGS; fst BSAES_CTR32_EXEC] THEN
  AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s17" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND; GSYM APPEND_ASSOC] THEN
  CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

(* Both paths through the batch use a public remaining count. *)
let BSAES_CTR32_BATCH_SAFE = prove
 (`!n pc r (frame:int32) (next:int32) (buf:int32).
    (n = 9 \/ n = 11 \/ n = 13) /\ 0 < r /\ 16 * r < 2 EXP 32 /\
    aarch32_nowrap (word pc) 0x135c /\
    aligned 4 frame /\ aarch32_nowrap frame (32 + 128 * n) /\
    aligned 4 next /\ aarch32_nowrap next 16 /\
    aarch32_nowrap buf (16 * r) /\
    nonoverlapping (word pc,0x135c) (next,16) /\
    nonoverlapping (word pc,0x135c) (buf,16 * r)
    ==> ?delta. !e. ensures aarch32
        (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
             read PC s = word (pc + 0x1220) /\ read SP s = frame /\
             read R8 s = word (pc + 0x780) /\ read R9 s = next /\
             read R10 s = word (n + 1) /\
             read R0 s = buf /\ read R1 s = buf /\ read R2 s = word r /\ read events s = e)
        (\s. read PC s = word (pc + if r <= 8 then 0x134c else 0x1220) /\
             (8 < r ==> read R0 s = word_add buf (word 128) /\
                        read R1 s = word_add buf (word 128) /\ read R2 s = word (r - 8)) /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [word pc,0x135c;frame,32 + 128 * n;next,16;buf,16 * r]
                                      [next,16;buf,16 * r])
        (MAYCHANGE [PC; LR; R0; R1; R2; R4; R5; R6] ,,
         MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * r);memory :> bytes(next,16)] ,,
         MAYCHANGE [events])`,
  let begin_batch =
    SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    REMOVE_THEN "cipher" (MP_TAC o SPEC `read events s0`) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
    MP_TAC(SPECL [`pc:num`;`r:num`;`read events s1`] BSAES_CTR32_BATCH_BRANCH_CORRECT) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s2" in
  let finish =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
    CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  let finish_full steps =
    begin_batch THEN
    REMOVE_THEN "store" (MP_TAC o SPECL [`read events s2`; `pc:num`; `buf:int32`]) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s3" THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC steps THEN finish in
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`n:num`;`pc:num`;`frame:int32`;`next:int32`] BSAES_CTR32_CIPHER_SAFE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cipher:aarch32_uarch_event list` (LABEL_TAC "cipher")) THEN
  ASM_CASES_TAC `r < 8` THENL
   [SUBGOAL_THEN `r <= 8 /\ ~(8 <= r) /\ ~(8 < r)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `r:num` BSAES_CTR32_TAIL_SAFE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `tail:num->int32->aarch32_uarch_event list` (LABEL_TAC "tail")) THEN
    ASM_REWRITE_TAC[] THEN begin_batch THEN
    REMOVE_THEN "tail" (MP_TAC o SPECL [`read events s2`; `pc:num`; `buf:int32`]) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES;
                   WORD_RULE `word_add (word_sub x y) y:int32 = x`] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s3" THEN finish;
    SUBGOAL_THEN `8 <= r /\ aarch32_nowrap buf 128 /\
                  nonoverlapping (word pc,0x135c) (buf,128)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;
        UNDISCH_TAC `aarch32_nowrap buf (16 * r)` THEN REWRITE_TAC[aarch32_nowrap] THEN ASM_ARITH_TAC;
        NONOVERLAPPING_TAC]; ALL_TAC] THEN
    MP_TAC BSAES_CTR32_STORE8_SAFE THEN
    DISCH_THEN(X_CHOOSE_THEN `store:int32->aarch32_uarch_event list` (LABEL_TAC "store")) THEN
    ASM_CASES_TAC `r = 8` THENL
     [ASM_REWRITE_TAC[ARITH] THEN finish_full (4--6);
      SUBGOAL_THEN `8 < r /\ ~(r <= 8)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN finish_full (4--5)]]);;
(* The trace accumulates one batch per iteration, including the short
   batch when the block count is not a multiple of eight. *)
let BSAES_CTR32_LOOP_SAFE = prove
 (`!n pc nb (buf:int32) (frame:int32) (next:int32).
    (n = 9 \/ n = 11 \/ n = 13) /\ 8 <= nb /\ 16 * nb < 2 EXP 32 /\
    aarch32_nowrap (word pc) 0x135c /\ aarch32_nowrap buf (16 * nb) /\
    aligned 4 frame /\ aarch32_nowrap frame (32 + 128 * n) /\
    aligned 4 next /\ aarch32_nowrap next 16 /\
    nonoverlapping (word pc,0x135c) (next,16) /\
    nonoverlapping (word pc,0x135c) (buf,16 * nb)
    ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0x1220) /\ read SP s = frame /\
           read R8 s = word (pc + 0x780) /\ read R9 s = next /\ read R10 s = word (n + 1) /\
           read R0 s = buf /\ read R1 s = buf /\ read R2 s = word nb /\ read events s = e)
      (\s. read PC s = word (pc + 0x134c) /\ read events s = APPEND delta e /\
           memaccess_inbounds delta [word pc,0x135c;frame,32 + 128 * n;next,16;buf,16 * nb]
                                    [next,16;buf,16 * nb])
      (MAYCHANGE [PC; LR; R0; R1; R2; R4; R5; R6] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb);memory :> bytes(next,16)] ,,
       MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `?k. 0 < k /\ 8 * (k - 1) < nb /\ nb <= 8 * k` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `(nb - 1) DIV 8 + 1` THEN
    MP_TAC(SPECL [`nb - 1:num`; `8`] DIVISION) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] BSAES_CTR32_BATCH_SAFE) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f:num->num->num->int32->int32->int32->aarch32_uarch_event list` (LABEL_TAC "batch")) THEN
  let trace =
    `\i. (f:num->num->num->int32->int32->int32->aarch32_uarch_event list)
           n pc (nb - 8 * i) frame next (word_add buf (word (16 * (8 * i))))` in
  EXISTS_TAC (list_mk_icomb "ENUMERATEL" [`k:num`; trace]) THEN GEN_TAC THEN
  ENSURES_WHILE_UP2_TAC `k:num` `pc + 0x1220` `pc + 0x134c`
   (vsubst [trace,`tr:num->aarch32_uarch_event list`]
    `\i s. read SP s = frame /\ read R8 s = word (pc + 0x780) /\ read R9 s = next /\
           read R10 s = word (n + 1) /\
           (i < k ==> read R0 s = word_add buf (word (16 * (8 * i))) /\
                      read R1 s = word_add buf (word (16 * (8 * i))) /\ read R2 s = word (nb - 8 * i)) /\
           read events s = APPEND (ENUMERATEL i tr) e /\
           memaccess_inbounds (ENUMERATEL i tr)
             [word pc,0x135c;frame,32 + 128 * n;next,16;buf,16 * nb] [next,16;buf,16 * nb]`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; CONJUNCT1 ENUMERATEL; APPEND] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `0 < nb - 8 * i /\ 16 * (nb - 8 * i) < 2 EXP 32 /\
                  16 * (8 * i) + 16 * (nb - 8 * i) = 16 * nb /\
                  (8 < nb - 8 * i <=> i + 1 < k)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `aarch32_nowrap (word_add buf (word (16 * (8 * i)))) (16 * (nb - 8 * i))` ASSUME_TAC THENL
     [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    REMOVE_THEN "batch" (MP_TAC o SPECL [`n:num`;`pc:num`;`nb - 8 * i`;`frame:int32`;`next:int32`;
                                     `word_add buf (word (16 * (8 * i))):int32`]) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
    ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `read events s0`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `i < k`]) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
    ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN `(nb - 8 * i <= 8 <=> ~(i + 1 < k)) /\
                  (nb - 8 * i - 8 = nb - 8 * (i + 1))` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `i + 1 < k` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_ADD_WORD; GSYM APPEND_ASSOC;
                               ASSUME `nb - 8 * i - 8 = nb - 8 * (i + 1)`]) THEN
    ASM_SIMP_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC; MEMACCESS_INBOUNDS_APPEND;
                    ARITH_RULE `16 * (8 * (i + 1)) = 16 * (8 * i) + 128`] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
(* Stack, input, and key addresses and the two counts are public. The key,
   IV bytes, and buffer contents are unconstrained. *)
let BSAES_CTR32_ENCRYPT_BLOCKS_SAFE =
 REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n pc nb (buf:int32) key ivec (frame:int32) ret.
    (n = 9 \/ n = 11 \/ n = 13) /\ 8 <= nb /\ 16 * nb < 2 EXP 32 /\
    aligned 4 frame /\ aligned 4 key /\ aarch32_bx_target ret /\
    aarch32_nowrap (word pc) 0x135c /\ aarch32_nowrap buf (16 * nb) /\
    aarch32_nowrap frame (144 + 128 * n + 4) /\ aarch32_nowrap key 244 /\ aarch32_nowrap ivec 16 /\
    nonoverlapping (word pc,0x135c) (buf,16 * nb) /\
    ALL (nonoverlapping (frame,144 + 128 * n))
        [word pc,0x135c; buf,16 * nb; key,244; ivec,16;
         word_add frame (word (144 + 128 * n)),4]
    ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0x11b0) /\
           read SP s = word_add frame (word (144 + 128 * n)) /\ read LR s = ret /\
           C_ARGUMENTS [buf; buf; word nb; key] s /\
           read (memory :> bytes32 (word_add frame (word (144 + 128 * n)))) s = ivec /\
           read (memory :> bytes32 (word_add key (word 240))) s = word (n + 1) /\ read events s = e)
      (\s. read PC s = ret /\ read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word pc,0x135c; key,244; ivec,16; buf,16 * nb; frame,144 + 128 * n + 4]
             [buf,16 * nb; frame,144 + 128 * n])
      (\s s'. T)`,
  let rounds_case n =
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    let rounds = mk_small_numeral n in
    let next = mk_binop `word_add:int32->int32->int32` `frame:int32`
                 (mk_comb(`word:num->int32`,mk_small_numeral (32+128*n))) in
    MAP_EVERY (fun (off,len) ->
      MP_TAC(SPECL [`frame:int32`;mk_small_numeral (148 + 128*n);
                    mk_small_numeral off;mk_small_numeral len] AARCH32_NOWRAP_OFFSET) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC)
      [0,16 + 128*n; 0,32 + 128*n; 32 + 128*n,16] THEN
    MP_TAC(SPECL [rounds;`pc:num`;`nb:num`;`buf:int32`;`frame:int32`;next] BSAES_CTR32_LOOP_SAFE) THEN
    REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `loop:aarch32_uarch_event list` (LABEL_TAC "loop")) THEN
    MP_TAC(SPEC rounds BSAES_KEY_CONVERT_SAFE) THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(X_CHOOSE_THEN
      `convert:num->int32->int32->int32->aarch32_uarch_event list` (LABEL_TAC "convert")) THEN
    SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY BSAES_TRACE_STEP_TAC (1--13) THEN
    REMOVE_THEN "convert" (MP_TAC o SPECL [`read events s13`; `pc:num`; `key:int32`; `frame:int32`;
                                       `word(pc + 0x11e4):int32`]) THEN
    REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      (NONOVERLAPPING_TAC ORELSE
       (REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
        CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
        ASM_MESON_TAC[aligned_bytes_loaded_aligned]) ORELSE
       (UNDISCH_TAC `aarch32_nowrap key 244` THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC));
      ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s14" THEN
    MAP_EVERY BSAES_TRACE_STEP_TAC (15--27) THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC]) THEN
    REMOVE_THEN "loop" (MP_TAC o SPEC `read events s27`) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s28" THEN
    MAP_EVERY BSAES_TRACE_STEP_TAC (29--32) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND; GSYM APPEND_ASSOC] THEN
    CONJ_TAC THENL
     [CONV_TAC(LAND_CONV(TOP_DEPTH_CONV(fun tm ->
        if can dest_list tm then failwith "literal trace" else CONS_TO_APPEND_CONV tm))) THEN
      REWRITE_TAC[APPEND_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      SAFE_UNIFY_REFL_TAC allowed_vars_e (ref []);
      REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
      (DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC ORELSE DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC)] in
  REWRITE_TAC[C_ARGUMENTS; fst BSAES_CTR32_EXEC; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
  map rounds_case [9;11;13]));;
