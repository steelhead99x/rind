(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* aws-lc's sha512-armv4, as rind's build emits it.                          *)
(* ========================================================================= *)

(* The A32 code rind's low::arm::sha_armv4 assembles from aws-lc's
   sha512-armv4: the table K512 and the routines
   sha512_block_data_order_nohw and sha512_block_data_order_neon, which
   reach K512 through the address an ADR gives it. So the code these
   theorems are about is the whole of it, from K512 at pc. Each theorem
   holds for a caller in A32 or T32, so it covers every armv7 target.

   SHA512_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT: the NEON routine, which
   rind runs where the CPU has NEON, stores to the state s2n-bignum's
   FIPS 180-4 spec, sha512_hash_blocks, of its blocks from the state, for
   one block or more, as rind calls it.

   SHA512_SCALAR_MESSAGE_ROUND_CORRECT and SHA512_SCALAR_SCHEDULE_ROUND_CORRECT
   prove the scalar loop bodies through the stack pointer update, before
   their loop branches. SHA512_SCALAR_ROUNDS composes both loops through
   the branch to feed-forward. SHA512_SCALAR_FEED_FORWARD_CORRECT proves
   the eight state additions after the last round.
   SHA512_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_CORRECT composes these from
   entry to return over any positive number of blocks fitting the slice.

   SHA512_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_SAFE gives the same routine's
   branch and memory-access trace from entry to return as a function of
   only the code's address, the three arguments, SP and the return
   address, and bounds every access it records to K512, the blocks, the
   state and the 752 bytes below SP, writing only the last two. *)

needs "aarch32/proofs/base.ml";;
needs "x86/proofs/utils/sha512_spec.ml";;
needs "aarch32/proofs/consttime.ml";;

(* admin/prove writes the code's bytes, from K512 through the end of
   sha512_block_data_order_neon, as rind's release build for
   armv7-unknown-linux-gnueabihf emits them, to armv7/sha512_armv4.bin, and
   the definition fails unless they are these: K512 at 0,
   sha512_block_data_order_nohw at 0x280, and sha512_block_data_order_neon
   at 0x740, after the padding that aligns it. *)

let sha512_armv4_mc = define_assert_word_list "sha512_armv4_mc"
  (term_of_bytes (load_file "armv7/sha512_armv4.bin"))
[
  0xd728ae22; (* data *)
  0x428a2f98; (* data *)
  0x23ef65cd; (* data *)
  0x71374491; (* data *)
  0xec4d3b2f; (* data *)
  0xb5c0fbcf; (* data *)
  0x8189dbbc; (* data *)
  0xe9b5dba5; (* data *)
  0xf348b538; (* data *)
  0x3956c25b; (* data *)
  0xb605d019; (* data *)
  0x59f111f1; (* data *)
  0xaf194f9b; (* data *)
  0x923f82a4; (* data *)
  0xda6d8118; (* data *)
  0xab1c5ed5; (* data *)
  0xa3030242; (* data *)
  0xd807aa98; (* data *)
  0x45706fbe; (* data *)
  0x12835b01; (* data *)
  0x4ee4b28c; (* data *)
  0x243185be; (* data *)
  0xd5ffb4e2; (* data *)
  0x550c7dc3; (* data *)
  0xf27b896f; (* data *)
  0x72be5d74; (* data *)
  0x3b1696b1; (* data *)
  0x80deb1fe; (* data *)
  0x25c71235; (* data *)
  0x9bdc06a7; (* data *)
  0xcf692694; (* data *)
  0xc19bf174; (* data *)
  0x9ef14ad2; (* data *)
  0xe49b69c1; (* data *)
  0x384f25e3; (* data *)
  0xefbe4786; (* data *)
  0x8b8cd5b5; (* data *)
  0x0fc19dc6; (* data *)
  0x77ac9c65; (* data *)
  0x240ca1cc; (* data *)
  0x592b0275; (* data *)
  0x2de92c6f; (* data *)
  0x6ea6e483; (* data *)
  0x4a7484aa; (* data *)
  0xbd41fbd4; (* data *)
  0x5cb0a9dc; (* data *)
  0x831153b5; (* data *)
  0x76f988da; (* data *)
  0xee66dfab; (* data *)
  0x983e5152; (* data *)
  0x2db43210; (* data *)
  0xa831c66d; (* data *)
  0x98fb213f; (* data *)
  0xb00327c8; (* data *)
  0xbeef0ee4; (* data *)
  0xbf597fc7; (* data *)
  0x3da88fc2; (* data *)
  0xc6e00bf3; (* data *)
  0x930aa725; (* data *)
  0xd5a79147; (* data *)
  0xe003826f; (* data *)
  0x06ca6351; (* data *)
  0x0a0e6e70; (* data *)
  0x14292967; (* data *)
  0x46d22ffc; (* data *)
  0x27b70a85; (* data *)
  0x5c26c926; (* data *)
  0x2e1b2138; (* data *)
  0x5ac42aed; (* data *)
  0x4d2c6dfc; (* data *)
  0x9d95b3df; (* data *)
  0x53380d13; (* data *)
  0x8baf63de; (* data *)
  0x650a7354; (* data *)
  0x3c77b2a8; (* data *)
  0x766a0abb; (* data *)
  0x47edaee6; (* data *)
  0x81c2c92e; (* data *)
  0x1482353b; (* data *)
  0x92722c85; (* data *)
  0x4cf10364; (* data *)
  0xa2bfe8a1; (* data *)
  0xbc423001; (* data *)
  0xa81a664b; (* data *)
  0xd0f89791; (* data *)
  0xc24b8b70; (* data *)
  0x0654be30; (* data *)
  0xc76c51a3; (* data *)
  0xd6ef5218; (* data *)
  0xd192e819; (* data *)
  0x5565a910; (* data *)
  0xd6990624; (* data *)
  0x5771202a; (* data *)
  0xf40e3585; (* data *)
  0x32bbd1b8; (* data *)
  0x106aa070; (* data *)
  0xb8d2d0c8; (* data *)
  0x19a4c116; (* data *)
  0x5141ab53; (* data *)
  0x1e376c08; (* data *)
  0xdf8eeb99; (* data *)
  0x2748774c; (* data *)
  0xe19b48a8; (* data *)
  0x34b0bcb5; (* data *)
  0xc5c95a63; (* data *)
  0x391c0cb3; (* data *)
  0xe3418acb; (* data *)
  0x4ed8aa4a; (* data *)
  0x7763e373; (* data *)
  0x5b9cca4f; (* data *)
  0xd6b2b8a3; (* data *)
  0x682e6ff3; (* data *)
  0x5defb2fc; (* data *)
  0x748f82ee; (* data *)
  0x43172f60; (* data *)
  0x78a5636f; (* data *)
  0xa1f0ab72; (* data *)
  0x84c87814; (* data *)
  0x1a6439ec; (* data *)
  0x8cc70208; (* data *)
  0x23631e28; (* data *)
  0x90befffa; (* data *)
  0xde82bde9; (* data *)
  0xa4506ceb; (* data *)
  0xb2c67915; (* data *)
  0xbef9a3f7; (* data *)
  0xe372532b; (* data *)
  0xc67178f2; (* data *)
  0xea26619c; (* data *)
  0xca273ece; (* data *)
  0x21c0c207; (* data *)
  0xd186b8c7; (* data *)
  0xcde0eb1e; (* data *)
  0xeada7dd6; (* data *)
  0xee6ed178; (* data *)
  0xf57d4f7f; (* data *)
  0x72176fba; (* data *)
  0x06f067aa; (* data *)
  0xa2c898a6; (* data *)
  0x0a637dc5; (* data *)
  0xbef90dae; (* data *)
  0x113f9804; (* data *)
  0x131c471b; (* data *)
  0x1b710b35; (* data *)
  0x23047d84; (* data *)
  0x28db77f5; (* data *)
  0x40c72493; (* data *)
  0x32caab7b; (* data *)
  0x15c9bebc; (* data *)
  0x3c9ebe0a; (* data *)
  0x9c100d4c; (* data *)
  0x431d67c4; (* data *)
  0xcb3e42b6; (* data *)
  0x4cc5d4be; (* data *)
  0xfc657e2a; (* data *)
  0x597f299c; (* data *)
  0x3ad6faec; (* data *)
  0x5fcb6fab; (* data *)
  0x4a475817; (* data *)
  0x6c44198c; (* data *)
  0xe0812382; (* add r2, r1, r2, lsl #7 *)
  0xe92d5ff0; (* push {r4, r5, r6, r7, r8, r9, r10, r11, r12, lr} *)
  0xe24fee29; (* sub lr, pc, #656 *)
  0xe24dd048; (* sub sp, sp, #72 *)
  0xe5907020; (* ldr r7, [r0, #0x20] *)
  0xe5908024; (* ldr r8, [r0, #0x24] *)
  0xe5909030; (* ldr r9, [r0, #0x30] *)
  0xe590a034; (* ldr r10, [r0, #0x34] *)
  0xe590b038; (* ldr r11, [r0, #0x38] *)
  0xe590c03c; (* ldr r12, [r0, #0x3c] *)
  0xe58d9030; (* str r9, [sp, #0x30] *)
  0xe58da034; (* str r10, [sp, #0x34] *)
  0xe58db038; (* str r11, [sp, #0x38] *)
  0xe58dc03c; (* str r12, [sp, #0x3c] *)
  0xe5905000; (* ldr r5, [r0] *)
  0xe5906004; (* ldr r6, [r0, #0x4] *)
  0xe5903008; (* ldr r3, [r0, #0x8] *)
  0xe590400c; (* ldr r4, [r0, #0xc] *)
  0xe5909010; (* ldr r9, [r0, #0x10] *)
  0xe590a014; (* ldr r10, [r0, #0x14] *)
  0xe590b018; (* ldr r11, [r0, #0x18] *)
  0xe590c01c; (* ldr r12, [r0, #0x1c] *)
  0xe58d3008; (* str r3, [sp, #0x8] *)
  0xe58d400c; (* str r4, [sp, #0xc] *)
  0xe58d9010; (* str r9, [sp, #0x10] *)
  0xe58da014; (* str r10, [sp, #0x14] *)
  0xe58db018; (* str r11, [sp, #0x18] *)
  0xe58dc01c; (* str r12, [sp, #0x1c] *)
  0xe5903028; (* ldr r3, [r0, #0x28] *)
  0xe590402c; (* ldr r4, [r0, #0x2c] *)
  0xe58d3028; (* str r3, [sp, #0x28] *)
  0xe58d402c; (* str r4, [sp, #0x2c] *)
  0xe5913004; (* ldr r3, [r1, #0x4] *)
  0xe4914008; (* ldr r4, [r1], #8 *)
  0xe6bf3f33; (* rev r3, r3 *)
  0xe6bf4f34; (* rev r4, r4 *)
  0xe1a09727; (* lsr r9, r7, #14 *)
  0xe58d3040; (* str r3, [sp, #0x40] *)
  0xe1a0a728; (* lsr r10, r8, #14 *)
  0xe58d4044; (* str r4, [sp, #0x44] *)
  0xe0299908; (* eor r9, r9, r8, lsl #18 *)
  0xe59db038; (* ldr r11, [sp, #0x38] *)
  0xe02aa907; (* eor r10, r10, r7, lsl #18 *)
  0xe59dc03c; (* ldr r12, [sp, #0x3c] *)
  0xe0299927; (* eor r9, r9, r7, lsr #18 *)
  0xe02aa928; (* eor r10, r10, r8, lsr #18 *)
  0xe0299708; (* eor r9, r9, r8, lsl #14 *)
  0xe02aa707; (* eor r10, r10, r7, lsl #14 *)
  0xe02994a8; (* eor r9, r9, r8, lsr #9 *)
  0xe02aa4a7; (* eor r10, r10, r7, lsr #9 *)
  0xe0299b87; (* eor r9, r9, r7, lsl #23 *)
  0xe02aab88; (* eor r10, r10, r8, lsl #23 *)
  0xe0933009; (* adds r3, r3, r9 *)
  0xe59d9028; (* ldr r9, [sp, #0x28] *)
  0xe0a4400a; (* adc r4, r4, r10 *)
  0xe59da02c; (* ldr r10, [sp, #0x2c] *)
  0xe093300b; (* adds r3, r3, r11 *)
  0xe59db030; (* ldr r11, [sp, #0x30] *)
  0xe0a4400c; (* adc r4, r4, r12 *)
  0xe59dc034; (* ldr r12, [sp, #0x34] *)
  0xe029900b; (* eor r9, r9, r11 *)
  0xe58d7020; (* str r7, [sp, #0x20] *)
  0xe02aa00c; (* eor r10, r10, r12 *)
  0xe58d8024; (* str r8, [sp, #0x24] *)
  0xe0099007; (* and r9, r9, r7 *)
  0xe58d5000; (* str r5, [sp] *)
  0xe00aa008; (* and r10, r10, r8 *)
  0xe58d6004; (* str r6, [sp, #0x4] *)
  0xe029900b; (* eor r9, r9, r11 *)
  0xe59eb000; (* ldr r11, [lr] *)
  0xe02aa00c; (* eor r10, r10, r12 *)
  0xe59ec004; (* ldr r12, [lr, #0x4] *)
  0xe0933009; (* adds r3, r3, r9 *)
  0xe59d7018; (* ldr r7, [sp, #0x18] *)
  0xe0a4400a; (* adc r4, r4, r10 *)
  0xe59d801c; (* ldr r8, [sp, #0x1c] *)
  0xe093300b; (* adds r3, r3, r11 *)
  0xe20b90ff; (* and r9, r11, #255 *)
  0xe0a4400c; (* adc r4, r4, r12 *)
  0xe0977003; (* adds r7, r7, r3 *)
  0xe59db008; (* ldr r11, [sp, #0x8] *)
  0xe0a88004; (* adc r8, r8, r4 *)
  0xe3390094; (* teq r9, #148 *)
  0xe59dc010; (* ldr r12, [sp, #0x10] *)
  0x038ee001; (* orreq lr, lr, #1 *)
  0xe1a09e25; (* lsr r9, r5, #28 *)
  0xe1a0ae26; (* lsr r10, r6, #28 *)
  0xe0299206; (* eor r9, r9, r6, lsl #4 *)
  0xe02aa205; (* eor r10, r10, r5, lsl #4 *)
  0xe0299126; (* eor r9, r9, r6, lsr #2 *)
  0xe02aa125; (* eor r10, r10, r5, lsr #2 *)
  0xe0299f05; (* eor r9, r9, r5, lsl #30 *)
  0xe02aaf06; (* eor r10, r10, r6, lsl #30 *)
  0xe02993a6; (* eor r9, r9, r6, lsr #7 *)
  0xe02aa3a5; (* eor r10, r10, r5, lsr #7 *)
  0xe0299c85; (* eor r9, r9, r5, lsl #25 *)
  0xe02aac86; (* eor r10, r10, r6, lsl #25 *)
  0xe0933009; (* adds r3, r3, r9 *)
  0xe005900b; (* and r9, r5, r11 *)
  0xe0a4400a; (* adc r4, r4, r10 *)
  0xe59da00c; (* ldr r10, [sp, #0xc] *)
  0xe185500b; (* orr r5, r5, r11 *)
  0xe59db014; (* ldr r11, [sp, #0x14] *)
  0xe005500c; (* and r5, r5, r12 *)
  0xe006c00a; (* and r12, r6, r10 *)
  0xe186600a; (* orr r6, r6, r10 *)
  0xe1855009; (* orr r5, r5, r9 *)
  0xe006600b; (* and r6, r6, r11 *)
  0xe0955003; (* adds r5, r5, r3 *)
  0xe186600c; (* orr r6, r6, r12 *)
  0xe24dd008; (* sub sp, sp, #8 *)
  0xe0a66004; (* adc r6, r6, r4 *)
  0xe31e0001; (* tst lr, #1 *)
  0xe28ee008; (* add lr, lr, #8 *)
  0xe31e0001; (* tst lr, #1 *)
  0x0affffab; (* beq 0x300 *)
  0xe59d90b8; (* ldr r9, [sp, #0xb8] *)
  0xe59da0bc; (* ldr r10, [sp, #0xbc] *)
  0xe3cee001; (* bic lr, lr, #1 *)
  0xe1a030a9; (* lsr r3, r9, #1 *)
  0xe59db050; (* ldr r11, [sp, #0x50] *)
  0xe1a040aa; (* lsr r4, r10, #1 *)
  0xe59dc054; (* ldr r12, [sp, #0x54] *)
  0xe0233f8a; (* eor r3, r3, r10, lsl #31 *)
  0xe0244f89; (* eor r4, r4, r9, lsl #31 *)
  0xe0233429; (* eor r3, r3, r9, lsr #8 *)
  0xe024442a; (* eor r4, r4, r10, lsr #8 *)
  0xe0233c0a; (* eor r3, r3, r10, lsl #24 *)
  0xe0244c09; (* eor r4, r4, r9, lsl #24 *)
  0xe02333a9; (* eor r3, r3, r9, lsr #7 *)
  0xe02443aa; (* eor r4, r4, r10, lsr #7 *)
  0xe0233c8a; (* eor r3, r3, r10, lsl #25 *)
  0xe1a099ab; (* lsr r9, r11, #19 *)
  0xe1a0a9ac; (* lsr r10, r12, #19 *)
  0xe029968c; (* eor r9, r9, r12, lsl #13 *)
  0xe02aa68b; (* eor r10, r10, r11, lsl #13 *)
  0xe0299eac; (* eor r9, r9, r12, lsr #29 *)
  0xe02aaeab; (* eor r10, r10, r11, lsr #29 *)
  0xe029918b; (* eor r9, r9, r11, lsl #3 *)
  0xe02aa18c; (* eor r10, r10, r12, lsl #3 *)
  0xe029932b; (* eor r9, r9, r11, lsr #6 *)
  0xe02aa32c; (* eor r10, r10, r12, lsr #6 *)
  0xe59db078; (* ldr r11, [sp, #0x78] *)
  0xe0299d0c; (* eor r9, r9, r12, lsl #26 *)
  0xe59dc07c; (* ldr r12, [sp, #0x7c] *)
  0xe0933009; (* adds r3, r3, r9 *)
  0xe59d90c0; (* ldr r9, [sp, #0xc0] *)
  0xe0a4400a; (* adc r4, r4, r10 *)
  0xe59da0c4; (* ldr r10, [sp, #0xc4] *)
  0xe093300b; (* adds r3, r3, r11 *)
  0xe0a4400c; (* adc r4, r4, r12 *)
  0xe0933009; (* adds r3, r3, r9 *)
  0xe0a4400a; (* adc r4, r4, r10 *)
  0xe1a09727; (* lsr r9, r7, #14 *)
  0xe58d3040; (* str r3, [sp, #0x40] *)
  0xe1a0a728; (* lsr r10, r8, #14 *)
  0xe58d4044; (* str r4, [sp, #0x44] *)
  0xe0299908; (* eor r9, r9, r8, lsl #18 *)
  0xe59db038; (* ldr r11, [sp, #0x38] *)
  0xe02aa907; (* eor r10, r10, r7, lsl #18 *)
  0xe59dc03c; (* ldr r12, [sp, #0x3c] *)
  0xe0299927; (* eor r9, r9, r7, lsr #18 *)
  0xe02aa928; (* eor r10, r10, r8, lsr #18 *)
  0xe0299708; (* eor r9, r9, r8, lsl #14 *)
  0xe02aa707; (* eor r10, r10, r7, lsl #14 *)
  0xe02994a8; (* eor r9, r9, r8, lsr #9 *)
  0xe02aa4a7; (* eor r10, r10, r7, lsr #9 *)
  0xe0299b87; (* eor r9, r9, r7, lsl #23 *)
  0xe02aab88; (* eor r10, r10, r8, lsl #23 *)
  0xe0933009; (* adds r3, r3, r9 *)
  0xe59d9028; (* ldr r9, [sp, #0x28] *)
  0xe0a4400a; (* adc r4, r4, r10 *)
  0xe59da02c; (* ldr r10, [sp, #0x2c] *)
  0xe093300b; (* adds r3, r3, r11 *)
  0xe59db030; (* ldr r11, [sp, #0x30] *)
  0xe0a4400c; (* adc r4, r4, r12 *)
  0xe59dc034; (* ldr r12, [sp, #0x34] *)
  0xe029900b; (* eor r9, r9, r11 *)
  0xe58d7020; (* str r7, [sp, #0x20] *)
  0xe02aa00c; (* eor r10, r10, r12 *)
  0xe58d8024; (* str r8, [sp, #0x24] *)
  0xe0099007; (* and r9, r9, r7 *)
  0xe58d5000; (* str r5, [sp] *)
  0xe00aa008; (* and r10, r10, r8 *)
  0xe58d6004; (* str r6, [sp, #0x4] *)
  0xe029900b; (* eor r9, r9, r11 *)
  0xe59eb000; (* ldr r11, [lr] *)
  0xe02aa00c; (* eor r10, r10, r12 *)
  0xe59ec004; (* ldr r12, [lr, #0x4] *)
  0xe0933009; (* adds r3, r3, r9 *)
  0xe59d7018; (* ldr r7, [sp, #0x18] *)
  0xe0a4400a; (* adc r4, r4, r10 *)
  0xe59d801c; (* ldr r8, [sp, #0x1c] *)
  0xe093300b; (* adds r3, r3, r11 *)
  0xe20b90ff; (* and r9, r11, #255 *)
  0xe0a4400c; (* adc r4, r4, r12 *)
  0xe0977003; (* adds r7, r7, r3 *)
  0xe59db008; (* ldr r11, [sp, #0x8] *)
  0xe0a88004; (* adc r8, r8, r4 *)
  0xe3390017; (* teq r9, #23 *)
  0xe59dc010; (* ldr r12, [sp, #0x10] *)
  0x038ee001; (* orreq lr, lr, #1 *)
  0xe1a09e25; (* lsr r9, r5, #28 *)
  0xe1a0ae26; (* lsr r10, r6, #28 *)
  0xe0299206; (* eor r9, r9, r6, lsl #4 *)
  0xe02aa205; (* eor r10, r10, r5, lsl #4 *)
  0xe0299126; (* eor r9, r9, r6, lsr #2 *)
  0xe02aa125; (* eor r10, r10, r5, lsr #2 *)
  0xe0299f05; (* eor r9, r9, r5, lsl #30 *)
  0xe02aaf06; (* eor r10, r10, r6, lsl #30 *)
  0xe02993a6; (* eor r9, r9, r6, lsr #7 *)
  0xe02aa3a5; (* eor r10, r10, r5, lsr #7 *)
  0xe0299c85; (* eor r9, r9, r5, lsl #25 *)
  0xe02aac86; (* eor r10, r10, r6, lsl #25 *)
  0xe0933009; (* adds r3, r3, r9 *)
  0xe005900b; (* and r9, r5, r11 *)
  0xe0a4400a; (* adc r4, r4, r10 *)
  0xe59da00c; (* ldr r10, [sp, #0xc] *)
  0xe185500b; (* orr r5, r5, r11 *)
  0xe59db014; (* ldr r11, [sp, #0x14] *)
  0xe005500c; (* and r5, r5, r12 *)
  0xe006c00a; (* and r12, r6, r10 *)
  0xe186600a; (* orr r6, r6, r10 *)
  0xe1855009; (* orr r5, r5, r9 *)
  0xe006600b; (* and r6, r6, r11 *)
  0xe0955003; (* adds r5, r5, r3 *)
  0xe186600c; (* orr r6, r6, r12 *)
  0xe24dd008; (* sub sp, sp, #8 *)
  0xe0a66004; (* adc r6, r6, r4 *)
  0xe31e0001; (* tst lr, #1 *)
  0xe28ee008; (* add lr, lr, #8 *)
  0x059d90b8; (* ldreq r9, [sp, #0xb8] *)
  0x059da0bc; (* ldreq r10, [sp, #0xbc] *)
  0x0affff8c; (* beq 0x45c *)
  0xe3cee001; (* bic lr, lr, #1 *)
  0xe59d3008; (* ldr r3, [sp, #0x8] *)
  0xe59d400c; (* ldr r4, [sp, #0xc] *)
  0xe5909000; (* ldr r9, [r0] *)
  0xe590a004; (* ldr r10, [r0, #0x4] *)
  0xe590b008; (* ldr r11, [r0, #0x8] *)
  0xe590c00c; (* ldr r12, [r0, #0xc] *)
  0xe0959009; (* adds r9, r5, r9 *)
  0xe5809000; (* str r9, [r0] *)
  0xe0a6a00a; (* adc r10, r6, r10 *)
  0xe580a004; (* str r10, [r0, #0x4] *)
  0xe093b00b; (* adds r11, r3, r11 *)
  0xe580b008; (* str r11, [r0, #0x8] *)
  0xe0a4c00c; (* adc r12, r4, r12 *)
  0xe580c00c; (* str r12, [r0, #0xc] *)
  0xe59d5010; (* ldr r5, [sp, #0x10] *)
  0xe59d6014; (* ldr r6, [sp, #0x14] *)
  0xe59d3018; (* ldr r3, [sp, #0x18] *)
  0xe59d401c; (* ldr r4, [sp, #0x1c] *)
  0xe5909010; (* ldr r9, [r0, #0x10] *)
  0xe590a014; (* ldr r10, [r0, #0x14] *)
  0xe590b018; (* ldr r11, [r0, #0x18] *)
  0xe590c01c; (* ldr r12, [r0, #0x1c] *)
  0xe0959009; (* adds r9, r5, r9 *)
  0xe5809010; (* str r9, [r0, #0x10] *)
  0xe0a6a00a; (* adc r10, r6, r10 *)
  0xe580a014; (* str r10, [r0, #0x14] *)
  0xe093b00b; (* adds r11, r3, r11 *)
  0xe580b018; (* str r11, [r0, #0x18] *)
  0xe0a4c00c; (* adc r12, r4, r12 *)
  0xe580c01c; (* str r12, [r0, #0x1c] *)
  0xe59d3028; (* ldr r3, [sp, #0x28] *)
  0xe59d402c; (* ldr r4, [sp, #0x2c] *)
  0xe5909020; (* ldr r9, [r0, #0x20] *)
  0xe590a024; (* ldr r10, [r0, #0x24] *)
  0xe590b028; (* ldr r11, [r0, #0x28] *)
  0xe590c02c; (* ldr r12, [r0, #0x2c] *)
  0xe0977009; (* adds r7, r7, r9 *)
  0xe5807020; (* str r7, [r0, #0x20] *)
  0xe0a8800a; (* adc r8, r8, r10 *)
  0xe5808024; (* str r8, [r0, #0x24] *)
  0xe093b00b; (* adds r11, r3, r11 *)
  0xe580b028; (* str r11, [r0, #0x28] *)
  0xe0a4c00c; (* adc r12, r4, r12 *)
  0xe580c02c; (* str r12, [r0, #0x2c] *)
  0xe59d5030; (* ldr r5, [sp, #0x30] *)
  0xe59d6034; (* ldr r6, [sp, #0x34] *)
  0xe59d3038; (* ldr r3, [sp, #0x38] *)
  0xe59d403c; (* ldr r4, [sp, #0x3c] *)
  0xe5909030; (* ldr r9, [r0, #0x30] *)
  0xe590a034; (* ldr r10, [r0, #0x34] *)
  0xe590b038; (* ldr r11, [r0, #0x38] *)
  0xe590c03c; (* ldr r12, [r0, #0x3c] *)
  0xe0959009; (* adds r9, r5, r9 *)
  0xe5809030; (* str r9, [r0, #0x30] *)
  0xe0a6a00a; (* adc r10, r6, r10 *)
  0xe580a034; (* str r10, [r0, #0x34] *)
  0xe093b00b; (* adds r11, r3, r11 *)
  0xe580b038; (* str r11, [r0, #0x38] *)
  0xe0a4c00c; (* adc r12, r4, r12 *)
  0xe580c03c; (* str r12, [r0, #0x3c] *)
  0xe28ddd0a; (* add sp, sp, #640 *)
  0xe24eed0a; (* sub lr, lr, #640 *)
  0xe1310002; (* teq r1, r2 *)
  0x1afffede; (* bne 0x2a8 *)
  0xe28dd048; (* add sp, sp, #72 *)
  0xe8bd9ff0; (* pop {r4, r5, r6, r7, r8, r9, r10, r11, r12, pc} *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf57ff05f; (* dmb sy *)
  0xe0812382; (* add r2, r1, r2, lsl #7 *)
  0xe24f3e75; (* sub r3, pc, #1872 *)
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xecd00b10; (* vldmia r0, {d16, d17, d18, d19, d20, d21, d22, d23} *)
  0xf3f280b4; (* vshr.u64 d24, d20, #0xe *)
  0xf42107cd; (* vld1.64 {d0}, [r1]! *)
  0xf3ee90b4; (* vshr.u64 d25, d20, #0x12 *)
  0xf3d7a0b4; (* vshr.u64 d26, d20, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b4; (* vsli.64 d24, d20, #0x32 *)
  0xf3ee95b4; (* vsli.64 d25, d20, #0x2e *)
  0xf264d1b4; (* vorr d29, d20, d20 *)
  0xf3d7a5b4; (* vsli.64 d26, d20, #0x17 *)
  0xf3b00000; (* vrev64.8 d0, d0 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf355d1b6; (* vbsl d29, d21, d22 *)
  0xf3e480b0; (* vshr.u64 d24, d16, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a7; (* vadd.i64 d27, d29, d23 *)
  0xf3de90b0; (* vshr.u64 d25, d16, #0x22 *)
  0xf3e485b0; (* vsli.64 d24, d16, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b0; (* vshr.u64 d26, d16, #0x27 *)
  0xf27cc880; (* vadd.i64 d28, d28, d0 *)
  0xf3de95b0; (* vsli.64 d25, d16, #0x1e *)
  0xf340e1b1; (* veor d30, d16, d17 *)
  0xf3d9a5b0; (* vsli.64 d26, d16, #0x19 *)
  0xf34871b9; (* veor d23, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf352e1b1; (* vbsl d30, d18, d17 *)
  0xf34771ba; (* veor d23, d23, d26 *)
  0xf27338ab; (* vadd.i64 d19, d19, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b3; (* vshr.u64 d24, d19, #0xe *)
  0xf42117cd; (* vld1.64 {d1}, [r1]! *)
  0xf3ee90b3; (* vshr.u64 d25, d19, #0x12 *)
  0xf27778ae; (* vadd.i64 d23, d23, d30 *)
  0xf3d7a0b3; (* vshr.u64 d26, d19, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b3; (* vsli.64 d24, d19, #0x32 *)
  0xf3ee95b3; (* vsli.64 d25, d19, #0x2e *)
  0xf263d1b3; (* vorr d29, d19, d19 *)
  0xf3d7a5b3; (* vsli.64 d26, d19, #0x17 *)
  0xf3b01001; (* vrev64.8 d1, d1 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf354d1b5; (* vbsl d29, d20, d21 *)
  0xf3e480b7; (* vshr.u64 d24, d23, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a6; (* vadd.i64 d27, d29, d22 *)
  0xf3de90b7; (* vshr.u64 d25, d23, #0x22 *)
  0xf3e485b7; (* vsli.64 d24, d23, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b7; (* vshr.u64 d26, d23, #0x27 *)
  0xf27cc881; (* vadd.i64 d28, d28, d1 *)
  0xf3de95b7; (* vsli.64 d25, d23, #0x1e *)
  0xf347e1b0; (* veor d30, d23, d16 *)
  0xf3d9a5b7; (* vsli.64 d26, d23, #0x19 *)
  0xf34861b9; (* veor d22, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf351e1b0; (* vbsl d30, d17, d16 *)
  0xf34661ba; (* veor d22, d22, d26 *)
  0xf27228ab; (* vadd.i64 d18, d18, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b2; (* vshr.u64 d24, d18, #0xe *)
  0xf42127cd; (* vld1.64 {d2}, [r1]! *)
  0xf3ee90b2; (* vshr.u64 d25, d18, #0x12 *)
  0xf27668ae; (* vadd.i64 d22, d22, d30 *)
  0xf3d7a0b2; (* vshr.u64 d26, d18, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b2; (* vsli.64 d24, d18, #0x32 *)
  0xf3ee95b2; (* vsli.64 d25, d18, #0x2e *)
  0xf262d1b2; (* vorr d29, d18, d18 *)
  0xf3d7a5b2; (* vsli.64 d26, d18, #0x17 *)
  0xf3b02002; (* vrev64.8 d2, d2 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf353d1b4; (* vbsl d29, d19, d20 *)
  0xf3e480b6; (* vshr.u64 d24, d22, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a5; (* vadd.i64 d27, d29, d21 *)
  0xf3de90b6; (* vshr.u64 d25, d22, #0x22 *)
  0xf3e485b6; (* vsli.64 d24, d22, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b6; (* vshr.u64 d26, d22, #0x27 *)
  0xf27cc882; (* vadd.i64 d28, d28, d2 *)
  0xf3de95b6; (* vsli.64 d25, d22, #0x1e *)
  0xf346e1b7; (* veor d30, d22, d23 *)
  0xf3d9a5b6; (* vsli.64 d26, d22, #0x19 *)
  0xf34851b9; (* veor d21, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf350e1b7; (* vbsl d30, d16, d23 *)
  0xf34551ba; (* veor d21, d21, d26 *)
  0xf27118ab; (* vadd.i64 d17, d17, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b1; (* vshr.u64 d24, d17, #0xe *)
  0xf42137cd; (* vld1.64 {d3}, [r1]! *)
  0xf3ee90b1; (* vshr.u64 d25, d17, #0x12 *)
  0xf27558ae; (* vadd.i64 d21, d21, d30 *)
  0xf3d7a0b1; (* vshr.u64 d26, d17, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b1; (* vsli.64 d24, d17, #0x32 *)
  0xf3ee95b1; (* vsli.64 d25, d17, #0x2e *)
  0xf261d1b1; (* vorr d29, d17, d17 *)
  0xf3d7a5b1; (* vsli.64 d26, d17, #0x17 *)
  0xf3b03003; (* vrev64.8 d3, d3 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf352d1b3; (* vbsl d29, d18, d19 *)
  0xf3e480b5; (* vshr.u64 d24, d21, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a4; (* vadd.i64 d27, d29, d20 *)
  0xf3de90b5; (* vshr.u64 d25, d21, #0x22 *)
  0xf3e485b5; (* vsli.64 d24, d21, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b5; (* vshr.u64 d26, d21, #0x27 *)
  0xf27cc883; (* vadd.i64 d28, d28, d3 *)
  0xf3de95b5; (* vsli.64 d25, d21, #0x1e *)
  0xf345e1b6; (* veor d30, d21, d22 *)
  0xf3d9a5b5; (* vsli.64 d26, d21, #0x19 *)
  0xf34841b9; (* veor d20, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf357e1b6; (* vbsl d30, d23, d22 *)
  0xf34441ba; (* veor d20, d20, d26 *)
  0xf27008ab; (* vadd.i64 d16, d16, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b0; (* vshr.u64 d24, d16, #0xe *)
  0xf42147cd; (* vld1.64 {d4}, [r1]! *)
  0xf3ee90b0; (* vshr.u64 d25, d16, #0x12 *)
  0xf27448ae; (* vadd.i64 d20, d20, d30 *)
  0xf3d7a0b0; (* vshr.u64 d26, d16, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b0; (* vsli.64 d24, d16, #0x32 *)
  0xf3ee95b0; (* vsli.64 d25, d16, #0x2e *)
  0xf260d1b0; (* vorr d29, d16, d16 *)
  0xf3d7a5b0; (* vsli.64 d26, d16, #0x17 *)
  0xf3b04004; (* vrev64.8 d4, d4 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf351d1b2; (* vbsl d29, d17, d18 *)
  0xf3e480b4; (* vshr.u64 d24, d20, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a3; (* vadd.i64 d27, d29, d19 *)
  0xf3de90b4; (* vshr.u64 d25, d20, #0x22 *)
  0xf3e485b4; (* vsli.64 d24, d20, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b4; (* vshr.u64 d26, d20, #0x27 *)
  0xf27cc884; (* vadd.i64 d28, d28, d4 *)
  0xf3de95b4; (* vsli.64 d25, d20, #0x1e *)
  0xf344e1b5; (* veor d30, d20, d21 *)
  0xf3d9a5b4; (* vsli.64 d26, d20, #0x19 *)
  0xf34831b9; (* veor d19, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf356e1b5; (* vbsl d30, d22, d21 *)
  0xf34331ba; (* veor d19, d19, d26 *)
  0xf27778ab; (* vadd.i64 d23, d23, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b7; (* vshr.u64 d24, d23, #0xe *)
  0xf42157cd; (* vld1.64 {d5}, [r1]! *)
  0xf3ee90b7; (* vshr.u64 d25, d23, #0x12 *)
  0xf27338ae; (* vadd.i64 d19, d19, d30 *)
  0xf3d7a0b7; (* vshr.u64 d26, d23, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b7; (* vsli.64 d24, d23, #0x32 *)
  0xf3ee95b7; (* vsli.64 d25, d23, #0x2e *)
  0xf267d1b7; (* vorr d29, d23, d23 *)
  0xf3d7a5b7; (* vsli.64 d26, d23, #0x17 *)
  0xf3b05005; (* vrev64.8 d5, d5 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf350d1b1; (* vbsl d29, d16, d17 *)
  0xf3e480b3; (* vshr.u64 d24, d19, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a2; (* vadd.i64 d27, d29, d18 *)
  0xf3de90b3; (* vshr.u64 d25, d19, #0x22 *)
  0xf3e485b3; (* vsli.64 d24, d19, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b3; (* vshr.u64 d26, d19, #0x27 *)
  0xf27cc885; (* vadd.i64 d28, d28, d5 *)
  0xf3de95b3; (* vsli.64 d25, d19, #0x1e *)
  0xf343e1b4; (* veor d30, d19, d20 *)
  0xf3d9a5b3; (* vsli.64 d26, d19, #0x19 *)
  0xf34821b9; (* veor d18, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf355e1b4; (* vbsl d30, d21, d20 *)
  0xf34221ba; (* veor d18, d18, d26 *)
  0xf27668ab; (* vadd.i64 d22, d22, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b6; (* vshr.u64 d24, d22, #0xe *)
  0xf42167cd; (* vld1.64 {d6}, [r1]! *)
  0xf3ee90b6; (* vshr.u64 d25, d22, #0x12 *)
  0xf27228ae; (* vadd.i64 d18, d18, d30 *)
  0xf3d7a0b6; (* vshr.u64 d26, d22, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b6; (* vsli.64 d24, d22, #0x32 *)
  0xf3ee95b6; (* vsli.64 d25, d22, #0x2e *)
  0xf266d1b6; (* vorr d29, d22, d22 *)
  0xf3d7a5b6; (* vsli.64 d26, d22, #0x17 *)
  0xf3b06006; (* vrev64.8 d6, d6 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf357d1b0; (* vbsl d29, d23, d16 *)
  0xf3e480b2; (* vshr.u64 d24, d18, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a1; (* vadd.i64 d27, d29, d17 *)
  0xf3de90b2; (* vshr.u64 d25, d18, #0x22 *)
  0xf3e485b2; (* vsli.64 d24, d18, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b2; (* vshr.u64 d26, d18, #0x27 *)
  0xf27cc886; (* vadd.i64 d28, d28, d6 *)
  0xf3de95b2; (* vsli.64 d25, d18, #0x1e *)
  0xf342e1b3; (* veor d30, d18, d19 *)
  0xf3d9a5b2; (* vsli.64 d26, d18, #0x19 *)
  0xf34811b9; (* veor d17, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf354e1b3; (* vbsl d30, d20, d19 *)
  0xf34111ba; (* veor d17, d17, d26 *)
  0xf27558ab; (* vadd.i64 d21, d21, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b5; (* vshr.u64 d24, d21, #0xe *)
  0xf42177cd; (* vld1.64 {d7}, [r1]! *)
  0xf3ee90b5; (* vshr.u64 d25, d21, #0x12 *)
  0xf27118ae; (* vadd.i64 d17, d17, d30 *)
  0xf3d7a0b5; (* vshr.u64 d26, d21, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b5; (* vsli.64 d24, d21, #0x32 *)
  0xf3ee95b5; (* vsli.64 d25, d21, #0x2e *)
  0xf265d1b5; (* vorr d29, d21, d21 *)
  0xf3d7a5b5; (* vsli.64 d26, d21, #0x17 *)
  0xf3b07007; (* vrev64.8 d7, d7 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf356d1b7; (* vbsl d29, d22, d23 *)
  0xf3e480b1; (* vshr.u64 d24, d17, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a0; (* vadd.i64 d27, d29, d16 *)
  0xf3de90b1; (* vshr.u64 d25, d17, #0x22 *)
  0xf3e485b1; (* vsli.64 d24, d17, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b1; (* vshr.u64 d26, d17, #0x27 *)
  0xf27cc887; (* vadd.i64 d28, d28, d7 *)
  0xf3de95b1; (* vsli.64 d25, d17, #0x1e *)
  0xf341e1b2; (* veor d30, d17, d18 *)
  0xf3d9a5b1; (* vsli.64 d26, d17, #0x19 *)
  0xf34801b9; (* veor d16, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf353e1b2; (* vbsl d30, d19, d18 *)
  0xf34001ba; (* veor d16, d16, d26 *)
  0xf27448ab; (* vadd.i64 d20, d20, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b4; (* vshr.u64 d24, d20, #0xe *)
  0xf42187cd; (* vld1.64 {d8}, [r1]! *)
  0xf3ee90b4; (* vshr.u64 d25, d20, #0x12 *)
  0xf27008ae; (* vadd.i64 d16, d16, d30 *)
  0xf3d7a0b4; (* vshr.u64 d26, d20, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b4; (* vsli.64 d24, d20, #0x32 *)
  0xf3ee95b4; (* vsli.64 d25, d20, #0x2e *)
  0xf264d1b4; (* vorr d29, d20, d20 *)
  0xf3d7a5b4; (* vsli.64 d26, d20, #0x17 *)
  0xf3b08008; (* vrev64.8 d8, d8 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf355d1b6; (* vbsl d29, d21, d22 *)
  0xf3e480b0; (* vshr.u64 d24, d16, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a7; (* vadd.i64 d27, d29, d23 *)
  0xf3de90b0; (* vshr.u64 d25, d16, #0x22 *)
  0xf3e485b0; (* vsli.64 d24, d16, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b0; (* vshr.u64 d26, d16, #0x27 *)
  0xf27cc888; (* vadd.i64 d28, d28, d8 *)
  0xf3de95b0; (* vsli.64 d25, d16, #0x1e *)
  0xf340e1b1; (* veor d30, d16, d17 *)
  0xf3d9a5b0; (* vsli.64 d26, d16, #0x19 *)
  0xf34871b9; (* veor d23, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf352e1b1; (* vbsl d30, d18, d17 *)
  0xf34771ba; (* veor d23, d23, d26 *)
  0xf27338ab; (* vadd.i64 d19, d19, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b3; (* vshr.u64 d24, d19, #0xe *)
  0xf42197cd; (* vld1.64 {d9}, [r1]! *)
  0xf3ee90b3; (* vshr.u64 d25, d19, #0x12 *)
  0xf27778ae; (* vadd.i64 d23, d23, d30 *)
  0xf3d7a0b3; (* vshr.u64 d26, d19, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b3; (* vsli.64 d24, d19, #0x32 *)
  0xf3ee95b3; (* vsli.64 d25, d19, #0x2e *)
  0xf263d1b3; (* vorr d29, d19, d19 *)
  0xf3d7a5b3; (* vsli.64 d26, d19, #0x17 *)
  0xf3b09009; (* vrev64.8 d9, d9 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf354d1b5; (* vbsl d29, d20, d21 *)
  0xf3e480b7; (* vshr.u64 d24, d23, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a6; (* vadd.i64 d27, d29, d22 *)
  0xf3de90b7; (* vshr.u64 d25, d23, #0x22 *)
  0xf3e485b7; (* vsli.64 d24, d23, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b7; (* vshr.u64 d26, d23, #0x27 *)
  0xf27cc889; (* vadd.i64 d28, d28, d9 *)
  0xf3de95b7; (* vsli.64 d25, d23, #0x1e *)
  0xf347e1b0; (* veor d30, d23, d16 *)
  0xf3d9a5b7; (* vsli.64 d26, d23, #0x19 *)
  0xf34861b9; (* veor d22, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf351e1b0; (* vbsl d30, d17, d16 *)
  0xf34661ba; (* veor d22, d22, d26 *)
  0xf27228ab; (* vadd.i64 d18, d18, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b2; (* vshr.u64 d24, d18, #0xe *)
  0xf421a7cd; (* vld1.64 {d10}, [r1]! *)
  0xf3ee90b2; (* vshr.u64 d25, d18, #0x12 *)
  0xf27668ae; (* vadd.i64 d22, d22, d30 *)
  0xf3d7a0b2; (* vshr.u64 d26, d18, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b2; (* vsli.64 d24, d18, #0x32 *)
  0xf3ee95b2; (* vsli.64 d25, d18, #0x2e *)
  0xf262d1b2; (* vorr d29, d18, d18 *)
  0xf3d7a5b2; (* vsli.64 d26, d18, #0x17 *)
  0xf3b0a00a; (* vrev64.8 d10, d10 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf353d1b4; (* vbsl d29, d19, d20 *)
  0xf3e480b6; (* vshr.u64 d24, d22, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a5; (* vadd.i64 d27, d29, d21 *)
  0xf3de90b6; (* vshr.u64 d25, d22, #0x22 *)
  0xf3e485b6; (* vsli.64 d24, d22, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b6; (* vshr.u64 d26, d22, #0x27 *)
  0xf27cc88a; (* vadd.i64 d28, d28, d10 *)
  0xf3de95b6; (* vsli.64 d25, d22, #0x1e *)
  0xf346e1b7; (* veor d30, d22, d23 *)
  0xf3d9a5b6; (* vsli.64 d26, d22, #0x19 *)
  0xf34851b9; (* veor d21, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf350e1b7; (* vbsl d30, d16, d23 *)
  0xf34551ba; (* veor d21, d21, d26 *)
  0xf27118ab; (* vadd.i64 d17, d17, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b1; (* vshr.u64 d24, d17, #0xe *)
  0xf421b7cd; (* vld1.64 {d11}, [r1]! *)
  0xf3ee90b1; (* vshr.u64 d25, d17, #0x12 *)
  0xf27558ae; (* vadd.i64 d21, d21, d30 *)
  0xf3d7a0b1; (* vshr.u64 d26, d17, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b1; (* vsli.64 d24, d17, #0x32 *)
  0xf3ee95b1; (* vsli.64 d25, d17, #0x2e *)
  0xf261d1b1; (* vorr d29, d17, d17 *)
  0xf3d7a5b1; (* vsli.64 d26, d17, #0x17 *)
  0xf3b0b00b; (* vrev64.8 d11, d11 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf352d1b3; (* vbsl d29, d18, d19 *)
  0xf3e480b5; (* vshr.u64 d24, d21, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a4; (* vadd.i64 d27, d29, d20 *)
  0xf3de90b5; (* vshr.u64 d25, d21, #0x22 *)
  0xf3e485b5; (* vsli.64 d24, d21, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b5; (* vshr.u64 d26, d21, #0x27 *)
  0xf27cc88b; (* vadd.i64 d28, d28, d11 *)
  0xf3de95b5; (* vsli.64 d25, d21, #0x1e *)
  0xf345e1b6; (* veor d30, d21, d22 *)
  0xf3d9a5b5; (* vsli.64 d26, d21, #0x19 *)
  0xf34841b9; (* veor d20, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf357e1b6; (* vbsl d30, d23, d22 *)
  0xf34441ba; (* veor d20, d20, d26 *)
  0xf27008ab; (* vadd.i64 d16, d16, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b0; (* vshr.u64 d24, d16, #0xe *)
  0xf421c7cd; (* vld1.64 {d12}, [r1]! *)
  0xf3ee90b0; (* vshr.u64 d25, d16, #0x12 *)
  0xf27448ae; (* vadd.i64 d20, d20, d30 *)
  0xf3d7a0b0; (* vshr.u64 d26, d16, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b0; (* vsli.64 d24, d16, #0x32 *)
  0xf3ee95b0; (* vsli.64 d25, d16, #0x2e *)
  0xf260d1b0; (* vorr d29, d16, d16 *)
  0xf3d7a5b0; (* vsli.64 d26, d16, #0x17 *)
  0xf3b0c00c; (* vrev64.8 d12, d12 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf351d1b2; (* vbsl d29, d17, d18 *)
  0xf3e480b4; (* vshr.u64 d24, d20, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a3; (* vadd.i64 d27, d29, d19 *)
  0xf3de90b4; (* vshr.u64 d25, d20, #0x22 *)
  0xf3e485b4; (* vsli.64 d24, d20, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b4; (* vshr.u64 d26, d20, #0x27 *)
  0xf27cc88c; (* vadd.i64 d28, d28, d12 *)
  0xf3de95b4; (* vsli.64 d25, d20, #0x1e *)
  0xf344e1b5; (* veor d30, d20, d21 *)
  0xf3d9a5b4; (* vsli.64 d26, d20, #0x19 *)
  0xf34831b9; (* veor d19, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf356e1b5; (* vbsl d30, d22, d21 *)
  0xf34331ba; (* veor d19, d19, d26 *)
  0xf27778ab; (* vadd.i64 d23, d23, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b7; (* vshr.u64 d24, d23, #0xe *)
  0xf421d7cd; (* vld1.64 {d13}, [r1]! *)
  0xf3ee90b7; (* vshr.u64 d25, d23, #0x12 *)
  0xf27338ae; (* vadd.i64 d19, d19, d30 *)
  0xf3d7a0b7; (* vshr.u64 d26, d23, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b7; (* vsli.64 d24, d23, #0x32 *)
  0xf3ee95b7; (* vsli.64 d25, d23, #0x2e *)
  0xf267d1b7; (* vorr d29, d23, d23 *)
  0xf3d7a5b7; (* vsli.64 d26, d23, #0x17 *)
  0xf3b0d00d; (* vrev64.8 d13, d13 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf350d1b1; (* vbsl d29, d16, d17 *)
  0xf3e480b3; (* vshr.u64 d24, d19, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a2; (* vadd.i64 d27, d29, d18 *)
  0xf3de90b3; (* vshr.u64 d25, d19, #0x22 *)
  0xf3e485b3; (* vsli.64 d24, d19, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b3; (* vshr.u64 d26, d19, #0x27 *)
  0xf27cc88d; (* vadd.i64 d28, d28, d13 *)
  0xf3de95b3; (* vsli.64 d25, d19, #0x1e *)
  0xf343e1b4; (* veor d30, d19, d20 *)
  0xf3d9a5b3; (* vsli.64 d26, d19, #0x19 *)
  0xf34821b9; (* veor d18, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf355e1b4; (* vbsl d30, d21, d20 *)
  0xf34221ba; (* veor d18, d18, d26 *)
  0xf27668ab; (* vadd.i64 d22, d22, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b6; (* vshr.u64 d24, d22, #0xe *)
  0xf421e7cd; (* vld1.64 {d14}, [r1]! *)
  0xf3ee90b6; (* vshr.u64 d25, d22, #0x12 *)
  0xf27228ae; (* vadd.i64 d18, d18, d30 *)
  0xf3d7a0b6; (* vshr.u64 d26, d22, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b6; (* vsli.64 d24, d22, #0x32 *)
  0xf3ee95b6; (* vsli.64 d25, d22, #0x2e *)
  0xf266d1b6; (* vorr d29, d22, d22 *)
  0xf3d7a5b6; (* vsli.64 d26, d22, #0x17 *)
  0xf3b0e00e; (* vrev64.8 d14, d14 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf357d1b0; (* vbsl d29, d23, d16 *)
  0xf3e480b2; (* vshr.u64 d24, d18, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a1; (* vadd.i64 d27, d29, d17 *)
  0xf3de90b2; (* vshr.u64 d25, d18, #0x22 *)
  0xf3e485b2; (* vsli.64 d24, d18, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b2; (* vshr.u64 d26, d18, #0x27 *)
  0xf27cc88e; (* vadd.i64 d28, d28, d14 *)
  0xf3de95b2; (* vsli.64 d25, d18, #0x1e *)
  0xf342e1b3; (* veor d30, d18, d19 *)
  0xf3d9a5b2; (* vsli.64 d26, d18, #0x19 *)
  0xf34811b9; (* veor d17, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf354e1b3; (* vbsl d30, d20, d19 *)
  0xf34111ba; (* veor d17, d17, d26 *)
  0xf27558ab; (* vadd.i64 d21, d21, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b5; (* vshr.u64 d24, d21, #0xe *)
  0xf421f7cd; (* vld1.64 {d15}, [r1]! *)
  0xf3ee90b5; (* vshr.u64 d25, d21, #0x12 *)
  0xf27118ae; (* vadd.i64 d17, d17, d30 *)
  0xf3d7a0b5; (* vshr.u64 d26, d21, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b5; (* vsli.64 d24, d21, #0x32 *)
  0xf3ee95b5; (* vsli.64 d25, d21, #0x2e *)
  0xf265d1b5; (* vorr d29, d21, d21 *)
  0xf3d7a5b5; (* vsli.64 d26, d21, #0x17 *)
  0xf3b0f00f; (* vrev64.8 d15, d15 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf356d1b7; (* vbsl d29, d22, d23 *)
  0xf3e480b1; (* vshr.u64 d24, d17, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a0; (* vadd.i64 d27, d29, d16 *)
  0xf3de90b1; (* vshr.u64 d25, d17, #0x22 *)
  0xf3e485b1; (* vsli.64 d24, d17, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b1; (* vshr.u64 d26, d17, #0x27 *)
  0xf27cc88f; (* vadd.i64 d28, d28, d15 *)
  0xf3de95b1; (* vsli.64 d25, d17, #0x1e *)
  0xf341e1b2; (* veor d30, d17, d18 *)
  0xf3d9a5b1; (* vsli.64 d26, d17, #0x19 *)
  0xf34801b9; (* veor d16, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf353e1b2; (* vbsl d30, d19, d18 *)
  0xf34001ba; (* veor d16, d16, d26 *)
  0xf27448ab; (* vadd.i64 d20, d20, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xe3a0c004; (* mov r12, #4 *)
  0xe25cc001; (* subs r12, r12, #1 *)
  0xf3ed80de; (* vshr.u64 q12, q7, #0x13 *)
  0xf3c3a0de; (* vshr.u64 q13, q7, #0x3d *)
  0xf27008ae; (* vadd.i64 d16, d16, d30 *)
  0xf3fae0de; (* vshr.u64 q15, q7, #0x6 *)
  0xf3ed85de; (* vsli.64 q12, q7, #0x2d *)
  0xf2f0c842; (* vext.64 q14, q0, q1, #0x1 *)
  0xf3c3a5de; (* vsli.64 q13, q7, #0x3 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3ff80fc; (* vshr.u64 q12, q14, #0x1 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3f8a0fc; (* vshr.u64 q13, q14, #0x8 *)
  0xf230086e; (* vadd.i64 q0, q0, q15 *)
  0xf3f9e0fc; (* vshr.u64 q15, q14, #0x7 *)
  0xf3ff85fc; (* vsli.64 q12, q14, #0x3f *)
  0xf3f8a5fc; (* vsli.64 q13, q14, #0x38 *)
  0xf2f8c84a; (* vext.64 q14, q4, q5, #0x1 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3f280b4; (* vshr.u64 d24, d20, #0xe *)
  0xf230086c; (* vadd.i64 q0, q0, q14 *)
  0xf3ee90b4; (* vshr.u64 d25, d20, #0x12 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3d7a0b4; (* vshr.u64 d26, d20, #0x29 *)
  0xf230086e; (* vadd.i64 q0, q0, q15 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b4; (* vsli.64 d24, d20, #0x32 *)
  0xf3ee95b4; (* vsli.64 d25, d20, #0x2e *)
  0xf264d1b4; (* vorr d29, d20, d20 *)
  0xf3d7a5b4; (* vsli.64 d26, d20, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf355d1b6; (* vbsl d29, d21, d22 *)
  0xf3e480b0; (* vshr.u64 d24, d16, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a7; (* vadd.i64 d27, d29, d23 *)
  0xf3de90b0; (* vshr.u64 d25, d16, #0x22 *)
  0xf3e485b0; (* vsli.64 d24, d16, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b0; (* vshr.u64 d26, d16, #0x27 *)
  0xf27cc880; (* vadd.i64 d28, d28, d0 *)
  0xf3de95b0; (* vsli.64 d25, d16, #0x1e *)
  0xf340e1b1; (* veor d30, d16, d17 *)
  0xf3d9a5b0; (* vsli.64 d26, d16, #0x19 *)
  0xf34871b9; (* veor d23, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf352e1b1; (* vbsl d30, d18, d17 *)
  0xf34771ba; (* veor d23, d23, d26 *)
  0xf27338ab; (* vadd.i64 d19, d19, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b3; (* vshr.u64 d24, d19, #0xe *)
  0xf3ee90b3; (* vshr.u64 d25, d19, #0x12 *)
  0xf27778ae; (* vadd.i64 d23, d23, d30 *)
  0xf3d7a0b3; (* vshr.u64 d26, d19, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b3; (* vsli.64 d24, d19, #0x32 *)
  0xf3ee95b3; (* vsli.64 d25, d19, #0x2e *)
  0xf263d1b3; (* vorr d29, d19, d19 *)
  0xf3d7a5b3; (* vsli.64 d26, d19, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf354d1b5; (* vbsl d29, d20, d21 *)
  0xf3e480b7; (* vshr.u64 d24, d23, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a6; (* vadd.i64 d27, d29, d22 *)
  0xf3de90b7; (* vshr.u64 d25, d23, #0x22 *)
  0xf3e485b7; (* vsli.64 d24, d23, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b7; (* vshr.u64 d26, d23, #0x27 *)
  0xf27cc881; (* vadd.i64 d28, d28, d1 *)
  0xf3de95b7; (* vsli.64 d25, d23, #0x1e *)
  0xf347e1b0; (* veor d30, d23, d16 *)
  0xf3d9a5b7; (* vsli.64 d26, d23, #0x19 *)
  0xf34861b9; (* veor d22, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf351e1b0; (* vbsl d30, d17, d16 *)
  0xf34661ba; (* veor d22, d22, d26 *)
  0xf27228ab; (* vadd.i64 d18, d18, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3ed80d0; (* vshr.u64 q12, q0, #0x13 *)
  0xf3c3a0d0; (* vshr.u64 q13, q0, #0x3d *)
  0xf27668ae; (* vadd.i64 d22, d22, d30 *)
  0xf3fae0d0; (* vshr.u64 q15, q0, #0x6 *)
  0xf3ed85d0; (* vsli.64 q12, q0, #0x2d *)
  0xf2f2c844; (* vext.64 q14, q1, q2, #0x1 *)
  0xf3c3a5d0; (* vsli.64 q13, q0, #0x3 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3ff80fc; (* vshr.u64 q12, q14, #0x1 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3f8a0fc; (* vshr.u64 q13, q14, #0x8 *)
  0xf232286e; (* vadd.i64 q1, q1, q15 *)
  0xf3f9e0fc; (* vshr.u64 q15, q14, #0x7 *)
  0xf3ff85fc; (* vsli.64 q12, q14, #0x3f *)
  0xf3f8a5fc; (* vsli.64 q13, q14, #0x38 *)
  0xf2fac84c; (* vext.64 q14, q5, q6, #0x1 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3f280b2; (* vshr.u64 d24, d18, #0xe *)
  0xf232286c; (* vadd.i64 q1, q1, q14 *)
  0xf3ee90b2; (* vshr.u64 d25, d18, #0x12 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3d7a0b2; (* vshr.u64 d26, d18, #0x29 *)
  0xf232286e; (* vadd.i64 q1, q1, q15 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b2; (* vsli.64 d24, d18, #0x32 *)
  0xf3ee95b2; (* vsli.64 d25, d18, #0x2e *)
  0xf262d1b2; (* vorr d29, d18, d18 *)
  0xf3d7a5b2; (* vsli.64 d26, d18, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf353d1b4; (* vbsl d29, d19, d20 *)
  0xf3e480b6; (* vshr.u64 d24, d22, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a5; (* vadd.i64 d27, d29, d21 *)
  0xf3de90b6; (* vshr.u64 d25, d22, #0x22 *)
  0xf3e485b6; (* vsli.64 d24, d22, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b6; (* vshr.u64 d26, d22, #0x27 *)
  0xf27cc882; (* vadd.i64 d28, d28, d2 *)
  0xf3de95b6; (* vsli.64 d25, d22, #0x1e *)
  0xf346e1b7; (* veor d30, d22, d23 *)
  0xf3d9a5b6; (* vsli.64 d26, d22, #0x19 *)
  0xf34851b9; (* veor d21, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf350e1b7; (* vbsl d30, d16, d23 *)
  0xf34551ba; (* veor d21, d21, d26 *)
  0xf27118ab; (* vadd.i64 d17, d17, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b1; (* vshr.u64 d24, d17, #0xe *)
  0xf3ee90b1; (* vshr.u64 d25, d17, #0x12 *)
  0xf27558ae; (* vadd.i64 d21, d21, d30 *)
  0xf3d7a0b1; (* vshr.u64 d26, d17, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b1; (* vsli.64 d24, d17, #0x32 *)
  0xf3ee95b1; (* vsli.64 d25, d17, #0x2e *)
  0xf261d1b1; (* vorr d29, d17, d17 *)
  0xf3d7a5b1; (* vsli.64 d26, d17, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf352d1b3; (* vbsl d29, d18, d19 *)
  0xf3e480b5; (* vshr.u64 d24, d21, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a4; (* vadd.i64 d27, d29, d20 *)
  0xf3de90b5; (* vshr.u64 d25, d21, #0x22 *)
  0xf3e485b5; (* vsli.64 d24, d21, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b5; (* vshr.u64 d26, d21, #0x27 *)
  0xf27cc883; (* vadd.i64 d28, d28, d3 *)
  0xf3de95b5; (* vsli.64 d25, d21, #0x1e *)
  0xf345e1b6; (* veor d30, d21, d22 *)
  0xf3d9a5b5; (* vsli.64 d26, d21, #0x19 *)
  0xf34841b9; (* veor d20, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf357e1b6; (* vbsl d30, d23, d22 *)
  0xf34441ba; (* veor d20, d20, d26 *)
  0xf27008ab; (* vadd.i64 d16, d16, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3ed80d2; (* vshr.u64 q12, q1, #0x13 *)
  0xf3c3a0d2; (* vshr.u64 q13, q1, #0x3d *)
  0xf27448ae; (* vadd.i64 d20, d20, d30 *)
  0xf3fae0d2; (* vshr.u64 q15, q1, #0x6 *)
  0xf3ed85d2; (* vsli.64 q12, q1, #0x2d *)
  0xf2f4c846; (* vext.64 q14, q2, q3, #0x1 *)
  0xf3c3a5d2; (* vsli.64 q13, q1, #0x3 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3ff80fc; (* vshr.u64 q12, q14, #0x1 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3f8a0fc; (* vshr.u64 q13, q14, #0x8 *)
  0xf234486e; (* vadd.i64 q2, q2, q15 *)
  0xf3f9e0fc; (* vshr.u64 q15, q14, #0x7 *)
  0xf3ff85fc; (* vsli.64 q12, q14, #0x3f *)
  0xf3f8a5fc; (* vsli.64 q13, q14, #0x38 *)
  0xf2fcc84e; (* vext.64 q14, q6, q7, #0x1 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3f280b0; (* vshr.u64 d24, d16, #0xe *)
  0xf234486c; (* vadd.i64 q2, q2, q14 *)
  0xf3ee90b0; (* vshr.u64 d25, d16, #0x12 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3d7a0b0; (* vshr.u64 d26, d16, #0x29 *)
  0xf234486e; (* vadd.i64 q2, q2, q15 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b0; (* vsli.64 d24, d16, #0x32 *)
  0xf3ee95b0; (* vsli.64 d25, d16, #0x2e *)
  0xf260d1b0; (* vorr d29, d16, d16 *)
  0xf3d7a5b0; (* vsli.64 d26, d16, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf351d1b2; (* vbsl d29, d17, d18 *)
  0xf3e480b4; (* vshr.u64 d24, d20, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a3; (* vadd.i64 d27, d29, d19 *)
  0xf3de90b4; (* vshr.u64 d25, d20, #0x22 *)
  0xf3e485b4; (* vsli.64 d24, d20, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b4; (* vshr.u64 d26, d20, #0x27 *)
  0xf27cc884; (* vadd.i64 d28, d28, d4 *)
  0xf3de95b4; (* vsli.64 d25, d20, #0x1e *)
  0xf344e1b5; (* veor d30, d20, d21 *)
  0xf3d9a5b4; (* vsli.64 d26, d20, #0x19 *)
  0xf34831b9; (* veor d19, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf356e1b5; (* vbsl d30, d22, d21 *)
  0xf34331ba; (* veor d19, d19, d26 *)
  0xf27778ab; (* vadd.i64 d23, d23, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b7; (* vshr.u64 d24, d23, #0xe *)
  0xf3ee90b7; (* vshr.u64 d25, d23, #0x12 *)
  0xf27338ae; (* vadd.i64 d19, d19, d30 *)
  0xf3d7a0b7; (* vshr.u64 d26, d23, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b7; (* vsli.64 d24, d23, #0x32 *)
  0xf3ee95b7; (* vsli.64 d25, d23, #0x2e *)
  0xf267d1b7; (* vorr d29, d23, d23 *)
  0xf3d7a5b7; (* vsli.64 d26, d23, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf350d1b1; (* vbsl d29, d16, d17 *)
  0xf3e480b3; (* vshr.u64 d24, d19, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a2; (* vadd.i64 d27, d29, d18 *)
  0xf3de90b3; (* vshr.u64 d25, d19, #0x22 *)
  0xf3e485b3; (* vsli.64 d24, d19, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b3; (* vshr.u64 d26, d19, #0x27 *)
  0xf27cc885; (* vadd.i64 d28, d28, d5 *)
  0xf3de95b3; (* vsli.64 d25, d19, #0x1e *)
  0xf343e1b4; (* veor d30, d19, d20 *)
  0xf3d9a5b3; (* vsli.64 d26, d19, #0x19 *)
  0xf34821b9; (* veor d18, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf355e1b4; (* vbsl d30, d21, d20 *)
  0xf34221ba; (* veor d18, d18, d26 *)
  0xf27668ab; (* vadd.i64 d22, d22, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3ed80d4; (* vshr.u64 q12, q2, #0x13 *)
  0xf3c3a0d4; (* vshr.u64 q13, q2, #0x3d *)
  0xf27228ae; (* vadd.i64 d18, d18, d30 *)
  0xf3fae0d4; (* vshr.u64 q15, q2, #0x6 *)
  0xf3ed85d4; (* vsli.64 q12, q2, #0x2d *)
  0xf2f6c848; (* vext.64 q14, q3, q4, #0x1 *)
  0xf3c3a5d4; (* vsli.64 q13, q2, #0x3 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3ff80fc; (* vshr.u64 q12, q14, #0x1 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3f8a0fc; (* vshr.u64 q13, q14, #0x8 *)
  0xf236686e; (* vadd.i64 q3, q3, q15 *)
  0xf3f9e0fc; (* vshr.u64 q15, q14, #0x7 *)
  0xf3ff85fc; (* vsli.64 q12, q14, #0x3f *)
  0xf3f8a5fc; (* vsli.64 q13, q14, #0x38 *)
  0xf2fec840; (* vext.64 q14, q7, q0, #0x1 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3f280b6; (* vshr.u64 d24, d22, #0xe *)
  0xf236686c; (* vadd.i64 q3, q3, q14 *)
  0xf3ee90b6; (* vshr.u64 d25, d22, #0x12 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3d7a0b6; (* vshr.u64 d26, d22, #0x29 *)
  0xf236686e; (* vadd.i64 q3, q3, q15 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b6; (* vsli.64 d24, d22, #0x32 *)
  0xf3ee95b6; (* vsli.64 d25, d22, #0x2e *)
  0xf266d1b6; (* vorr d29, d22, d22 *)
  0xf3d7a5b6; (* vsli.64 d26, d22, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf357d1b0; (* vbsl d29, d23, d16 *)
  0xf3e480b2; (* vshr.u64 d24, d18, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a1; (* vadd.i64 d27, d29, d17 *)
  0xf3de90b2; (* vshr.u64 d25, d18, #0x22 *)
  0xf3e485b2; (* vsli.64 d24, d18, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b2; (* vshr.u64 d26, d18, #0x27 *)
  0xf27cc886; (* vadd.i64 d28, d28, d6 *)
  0xf3de95b2; (* vsli.64 d25, d18, #0x1e *)
  0xf342e1b3; (* veor d30, d18, d19 *)
  0xf3d9a5b2; (* vsli.64 d26, d18, #0x19 *)
  0xf34811b9; (* veor d17, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf354e1b3; (* vbsl d30, d20, d19 *)
  0xf34111ba; (* veor d17, d17, d26 *)
  0xf27558ab; (* vadd.i64 d21, d21, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b5; (* vshr.u64 d24, d21, #0xe *)
  0xf3ee90b5; (* vshr.u64 d25, d21, #0x12 *)
  0xf27118ae; (* vadd.i64 d17, d17, d30 *)
  0xf3d7a0b5; (* vshr.u64 d26, d21, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b5; (* vsli.64 d24, d21, #0x32 *)
  0xf3ee95b5; (* vsli.64 d25, d21, #0x2e *)
  0xf265d1b5; (* vorr d29, d21, d21 *)
  0xf3d7a5b5; (* vsli.64 d26, d21, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf356d1b7; (* vbsl d29, d22, d23 *)
  0xf3e480b1; (* vshr.u64 d24, d17, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a0; (* vadd.i64 d27, d29, d16 *)
  0xf3de90b1; (* vshr.u64 d25, d17, #0x22 *)
  0xf3e485b1; (* vsli.64 d24, d17, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b1; (* vshr.u64 d26, d17, #0x27 *)
  0xf27cc887; (* vadd.i64 d28, d28, d7 *)
  0xf3de95b1; (* vsli.64 d25, d17, #0x1e *)
  0xf341e1b2; (* veor d30, d17, d18 *)
  0xf3d9a5b1; (* vsli.64 d26, d17, #0x19 *)
  0xf34801b9; (* veor d16, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf353e1b2; (* vbsl d30, d19, d18 *)
  0xf34001ba; (* veor d16, d16, d26 *)
  0xf27448ab; (* vadd.i64 d20, d20, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3ed80d6; (* vshr.u64 q12, q3, #0x13 *)
  0xf3c3a0d6; (* vshr.u64 q13, q3, #0x3d *)
  0xf27008ae; (* vadd.i64 d16, d16, d30 *)
  0xf3fae0d6; (* vshr.u64 q15, q3, #0x6 *)
  0xf3ed85d6; (* vsli.64 q12, q3, #0x2d *)
  0xf2f8c84a; (* vext.64 q14, q4, q5, #0x1 *)
  0xf3c3a5d6; (* vsli.64 q13, q3, #0x3 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3ff80fc; (* vshr.u64 q12, q14, #0x1 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3f8a0fc; (* vshr.u64 q13, q14, #0x8 *)
  0xf238886e; (* vadd.i64 q4, q4, q15 *)
  0xf3f9e0fc; (* vshr.u64 q15, q14, #0x7 *)
  0xf3ff85fc; (* vsli.64 q12, q14, #0x3f *)
  0xf3f8a5fc; (* vsli.64 q13, q14, #0x38 *)
  0xf2f0c842; (* vext.64 q14, q0, q1, #0x1 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3f280b4; (* vshr.u64 d24, d20, #0xe *)
  0xf238886c; (* vadd.i64 q4, q4, q14 *)
  0xf3ee90b4; (* vshr.u64 d25, d20, #0x12 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3d7a0b4; (* vshr.u64 d26, d20, #0x29 *)
  0xf238886e; (* vadd.i64 q4, q4, q15 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b4; (* vsli.64 d24, d20, #0x32 *)
  0xf3ee95b4; (* vsli.64 d25, d20, #0x2e *)
  0xf264d1b4; (* vorr d29, d20, d20 *)
  0xf3d7a5b4; (* vsli.64 d26, d20, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf355d1b6; (* vbsl d29, d21, d22 *)
  0xf3e480b0; (* vshr.u64 d24, d16, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a7; (* vadd.i64 d27, d29, d23 *)
  0xf3de90b0; (* vshr.u64 d25, d16, #0x22 *)
  0xf3e485b0; (* vsli.64 d24, d16, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b0; (* vshr.u64 d26, d16, #0x27 *)
  0xf27cc888; (* vadd.i64 d28, d28, d8 *)
  0xf3de95b0; (* vsli.64 d25, d16, #0x1e *)
  0xf340e1b1; (* veor d30, d16, d17 *)
  0xf3d9a5b0; (* vsli.64 d26, d16, #0x19 *)
  0xf34871b9; (* veor d23, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf352e1b1; (* vbsl d30, d18, d17 *)
  0xf34771ba; (* veor d23, d23, d26 *)
  0xf27338ab; (* vadd.i64 d19, d19, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b3; (* vshr.u64 d24, d19, #0xe *)
  0xf3ee90b3; (* vshr.u64 d25, d19, #0x12 *)
  0xf27778ae; (* vadd.i64 d23, d23, d30 *)
  0xf3d7a0b3; (* vshr.u64 d26, d19, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b3; (* vsli.64 d24, d19, #0x32 *)
  0xf3ee95b3; (* vsli.64 d25, d19, #0x2e *)
  0xf263d1b3; (* vorr d29, d19, d19 *)
  0xf3d7a5b3; (* vsli.64 d26, d19, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf354d1b5; (* vbsl d29, d20, d21 *)
  0xf3e480b7; (* vshr.u64 d24, d23, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a6; (* vadd.i64 d27, d29, d22 *)
  0xf3de90b7; (* vshr.u64 d25, d23, #0x22 *)
  0xf3e485b7; (* vsli.64 d24, d23, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b7; (* vshr.u64 d26, d23, #0x27 *)
  0xf27cc889; (* vadd.i64 d28, d28, d9 *)
  0xf3de95b7; (* vsli.64 d25, d23, #0x1e *)
  0xf347e1b0; (* veor d30, d23, d16 *)
  0xf3d9a5b7; (* vsli.64 d26, d23, #0x19 *)
  0xf34861b9; (* veor d22, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf351e1b0; (* vbsl d30, d17, d16 *)
  0xf34661ba; (* veor d22, d22, d26 *)
  0xf27228ab; (* vadd.i64 d18, d18, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3ed80d8; (* vshr.u64 q12, q4, #0x13 *)
  0xf3c3a0d8; (* vshr.u64 q13, q4, #0x3d *)
  0xf27668ae; (* vadd.i64 d22, d22, d30 *)
  0xf3fae0d8; (* vshr.u64 q15, q4, #0x6 *)
  0xf3ed85d8; (* vsli.64 q12, q4, #0x2d *)
  0xf2fac84c; (* vext.64 q14, q5, q6, #0x1 *)
  0xf3c3a5d8; (* vsli.64 q13, q4, #0x3 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3ff80fc; (* vshr.u64 q12, q14, #0x1 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3f8a0fc; (* vshr.u64 q13, q14, #0x8 *)
  0xf23aa86e; (* vadd.i64 q5, q5, q15 *)
  0xf3f9e0fc; (* vshr.u64 q15, q14, #0x7 *)
  0xf3ff85fc; (* vsli.64 q12, q14, #0x3f *)
  0xf3f8a5fc; (* vsli.64 q13, q14, #0x38 *)
  0xf2f2c844; (* vext.64 q14, q1, q2, #0x1 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3f280b2; (* vshr.u64 d24, d18, #0xe *)
  0xf23aa86c; (* vadd.i64 q5, q5, q14 *)
  0xf3ee90b2; (* vshr.u64 d25, d18, #0x12 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3d7a0b2; (* vshr.u64 d26, d18, #0x29 *)
  0xf23aa86e; (* vadd.i64 q5, q5, q15 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b2; (* vsli.64 d24, d18, #0x32 *)
  0xf3ee95b2; (* vsli.64 d25, d18, #0x2e *)
  0xf262d1b2; (* vorr d29, d18, d18 *)
  0xf3d7a5b2; (* vsli.64 d26, d18, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf353d1b4; (* vbsl d29, d19, d20 *)
  0xf3e480b6; (* vshr.u64 d24, d22, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a5; (* vadd.i64 d27, d29, d21 *)
  0xf3de90b6; (* vshr.u64 d25, d22, #0x22 *)
  0xf3e485b6; (* vsli.64 d24, d22, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b6; (* vshr.u64 d26, d22, #0x27 *)
  0xf27cc88a; (* vadd.i64 d28, d28, d10 *)
  0xf3de95b6; (* vsli.64 d25, d22, #0x1e *)
  0xf346e1b7; (* veor d30, d22, d23 *)
  0xf3d9a5b6; (* vsli.64 d26, d22, #0x19 *)
  0xf34851b9; (* veor d21, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf350e1b7; (* vbsl d30, d16, d23 *)
  0xf34551ba; (* veor d21, d21, d26 *)
  0xf27118ab; (* vadd.i64 d17, d17, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b1; (* vshr.u64 d24, d17, #0xe *)
  0xf3ee90b1; (* vshr.u64 d25, d17, #0x12 *)
  0xf27558ae; (* vadd.i64 d21, d21, d30 *)
  0xf3d7a0b1; (* vshr.u64 d26, d17, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b1; (* vsli.64 d24, d17, #0x32 *)
  0xf3ee95b1; (* vsli.64 d25, d17, #0x2e *)
  0xf261d1b1; (* vorr d29, d17, d17 *)
  0xf3d7a5b1; (* vsli.64 d26, d17, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf352d1b3; (* vbsl d29, d18, d19 *)
  0xf3e480b5; (* vshr.u64 d24, d21, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a4; (* vadd.i64 d27, d29, d20 *)
  0xf3de90b5; (* vshr.u64 d25, d21, #0x22 *)
  0xf3e485b5; (* vsli.64 d24, d21, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b5; (* vshr.u64 d26, d21, #0x27 *)
  0xf27cc88b; (* vadd.i64 d28, d28, d11 *)
  0xf3de95b5; (* vsli.64 d25, d21, #0x1e *)
  0xf345e1b6; (* veor d30, d21, d22 *)
  0xf3d9a5b5; (* vsli.64 d26, d21, #0x19 *)
  0xf34841b9; (* veor d20, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf357e1b6; (* vbsl d30, d23, d22 *)
  0xf34441ba; (* veor d20, d20, d26 *)
  0xf27008ab; (* vadd.i64 d16, d16, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3ed80da; (* vshr.u64 q12, q5, #0x13 *)
  0xf3c3a0da; (* vshr.u64 q13, q5, #0x3d *)
  0xf27448ae; (* vadd.i64 d20, d20, d30 *)
  0xf3fae0da; (* vshr.u64 q15, q5, #0x6 *)
  0xf3ed85da; (* vsli.64 q12, q5, #0x2d *)
  0xf2fcc84e; (* vext.64 q14, q6, q7, #0x1 *)
  0xf3c3a5da; (* vsli.64 q13, q5, #0x3 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3ff80fc; (* vshr.u64 q12, q14, #0x1 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3f8a0fc; (* vshr.u64 q13, q14, #0x8 *)
  0xf23cc86e; (* vadd.i64 q6, q6, q15 *)
  0xf3f9e0fc; (* vshr.u64 q15, q14, #0x7 *)
  0xf3ff85fc; (* vsli.64 q12, q14, #0x3f *)
  0xf3f8a5fc; (* vsli.64 q13, q14, #0x38 *)
  0xf2f4c846; (* vext.64 q14, q2, q3, #0x1 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3f280b0; (* vshr.u64 d24, d16, #0xe *)
  0xf23cc86c; (* vadd.i64 q6, q6, q14 *)
  0xf3ee90b0; (* vshr.u64 d25, d16, #0x12 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3d7a0b0; (* vshr.u64 d26, d16, #0x29 *)
  0xf23cc86e; (* vadd.i64 q6, q6, q15 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b0; (* vsli.64 d24, d16, #0x32 *)
  0xf3ee95b0; (* vsli.64 d25, d16, #0x2e *)
  0xf260d1b0; (* vorr d29, d16, d16 *)
  0xf3d7a5b0; (* vsli.64 d26, d16, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf351d1b2; (* vbsl d29, d17, d18 *)
  0xf3e480b4; (* vshr.u64 d24, d20, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a3; (* vadd.i64 d27, d29, d19 *)
  0xf3de90b4; (* vshr.u64 d25, d20, #0x22 *)
  0xf3e485b4; (* vsli.64 d24, d20, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b4; (* vshr.u64 d26, d20, #0x27 *)
  0xf27cc88c; (* vadd.i64 d28, d28, d12 *)
  0xf3de95b4; (* vsli.64 d25, d20, #0x1e *)
  0xf344e1b5; (* veor d30, d20, d21 *)
  0xf3d9a5b4; (* vsli.64 d26, d20, #0x19 *)
  0xf34831b9; (* veor d19, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf356e1b5; (* vbsl d30, d22, d21 *)
  0xf34331ba; (* veor d19, d19, d26 *)
  0xf27778ab; (* vadd.i64 d23, d23, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b7; (* vshr.u64 d24, d23, #0xe *)
  0xf3ee90b7; (* vshr.u64 d25, d23, #0x12 *)
  0xf27338ae; (* vadd.i64 d19, d19, d30 *)
  0xf3d7a0b7; (* vshr.u64 d26, d23, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b7; (* vsli.64 d24, d23, #0x32 *)
  0xf3ee95b7; (* vsli.64 d25, d23, #0x2e *)
  0xf267d1b7; (* vorr d29, d23, d23 *)
  0xf3d7a5b7; (* vsli.64 d26, d23, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf350d1b1; (* vbsl d29, d16, d17 *)
  0xf3e480b3; (* vshr.u64 d24, d19, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a2; (* vadd.i64 d27, d29, d18 *)
  0xf3de90b3; (* vshr.u64 d25, d19, #0x22 *)
  0xf3e485b3; (* vsli.64 d24, d19, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b3; (* vshr.u64 d26, d19, #0x27 *)
  0xf27cc88d; (* vadd.i64 d28, d28, d13 *)
  0xf3de95b3; (* vsli.64 d25, d19, #0x1e *)
  0xf343e1b4; (* veor d30, d19, d20 *)
  0xf3d9a5b3; (* vsli.64 d26, d19, #0x19 *)
  0xf34821b9; (* veor d18, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf355e1b4; (* vbsl d30, d21, d20 *)
  0xf34221ba; (* veor d18, d18, d26 *)
  0xf27668ab; (* vadd.i64 d22, d22, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3ed80dc; (* vshr.u64 q12, q6, #0x13 *)
  0xf3c3a0dc; (* vshr.u64 q13, q6, #0x3d *)
  0xf27228ae; (* vadd.i64 d18, d18, d30 *)
  0xf3fae0dc; (* vshr.u64 q15, q6, #0x6 *)
  0xf3ed85dc; (* vsli.64 q12, q6, #0x2d *)
  0xf2fec840; (* vext.64 q14, q7, q0, #0x1 *)
  0xf3c3a5dc; (* vsli.64 q13, q6, #0x3 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3ff80fc; (* vshr.u64 q12, q14, #0x1 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3f8a0fc; (* vshr.u64 q13, q14, #0x8 *)
  0xf23ee86e; (* vadd.i64 q7, q7, q15 *)
  0xf3f9e0fc; (* vshr.u64 q15, q14, #0x7 *)
  0xf3ff85fc; (* vsli.64 q12, q14, #0x3f *)
  0xf3f8a5fc; (* vsli.64 q13, q14, #0x38 *)
  0xf2f6c848; (* vext.64 q14, q3, q4, #0x1 *)
  0xf34ee1f8; (* veor q15, q15, q12 *)
  0xf3f280b6; (* vshr.u64 d24, d22, #0xe *)
  0xf23ee86c; (* vadd.i64 q7, q7, q14 *)
  0xf3ee90b6; (* vshr.u64 d25, d22, #0x12 *)
  0xf34ee1fa; (* veor q15, q15, q13 *)
  0xf3d7a0b6; (* vshr.u64 d26, d22, #0x29 *)
  0xf23ee86e; (* vadd.i64 q7, q7, q15 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b6; (* vsli.64 d24, d22, #0x32 *)
  0xf3ee95b6; (* vsli.64 d25, d22, #0x2e *)
  0xf266d1b6; (* vorr d29, d22, d22 *)
  0xf3d7a5b6; (* vsli.64 d26, d22, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf357d1b0; (* vbsl d29, d23, d16 *)
  0xf3e480b2; (* vshr.u64 d24, d18, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a1; (* vadd.i64 d27, d29, d17 *)
  0xf3de90b2; (* vshr.u64 d25, d18, #0x22 *)
  0xf3e485b2; (* vsli.64 d24, d18, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b2; (* vshr.u64 d26, d18, #0x27 *)
  0xf27cc88e; (* vadd.i64 d28, d28, d14 *)
  0xf3de95b2; (* vsli.64 d25, d18, #0x1e *)
  0xf342e1b3; (* veor d30, d18, d19 *)
  0xf3d9a5b2; (* vsli.64 d26, d18, #0x19 *)
  0xf34811b9; (* veor d17, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf354e1b3; (* vbsl d30, d20, d19 *)
  0xf34111ba; (* veor d17, d17, d26 *)
  0xf27558ab; (* vadd.i64 d21, d21, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0xf3f280b5; (* vshr.u64 d24, d21, #0xe *)
  0xf3ee90b5; (* vshr.u64 d25, d21, #0x12 *)
  0xf27118ae; (* vadd.i64 d17, d17, d30 *)
  0xf3d7a0b5; (* vshr.u64 d26, d21, #0x29 *)
  0xf463c7dd; (* vld1.64 {d28}, [r3:64]! *)
  0xf3f285b5; (* vsli.64 d24, d21, #0x32 *)
  0xf3ee95b5; (* vsli.64 d25, d21, #0x2e *)
  0xf265d1b5; (* vorr d29, d21, d21 *)
  0xf3d7a5b5; (* vsli.64 d26, d21, #0x17 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf356d1b7; (* vbsl d29, d22, d23 *)
  0xf3e480b1; (* vshr.u64 d24, d17, #0x1c *)
  0xf34aa1b9; (* veor d26, d26, d25 *)
  0xf27db8a0; (* vadd.i64 d27, d29, d16 *)
  0xf3de90b1; (* vshr.u64 d25, d17, #0x22 *)
  0xf3e485b1; (* vsli.64 d24, d17, #0x24 *)
  0xf27bb8aa; (* vadd.i64 d27, d27, d26 *)
  0xf3d9a0b1; (* vshr.u64 d26, d17, #0x27 *)
  0xf27cc88f; (* vadd.i64 d28, d28, d15 *)
  0xf3de95b1; (* vsli.64 d25, d17, #0x1e *)
  0xf341e1b2; (* veor d30, d17, d18 *)
  0xf3d9a5b1; (* vsli.64 d26, d17, #0x19 *)
  0xf34801b9; (* veor d16, d24, d25 *)
  0xf27bb8ac; (* vadd.i64 d27, d27, d28 *)
  0xf353e1b2; (* vbsl d30, d19, d18 *)
  0xf34001ba; (* veor d16, d16, d26 *)
  0xf27448ab; (* vadd.i64 d20, d20, d27 *)
  0xf27ee8ab; (* vadd.i64 d30, d30, d27 *)
  0x1afffda5; (* bne 0xed4 *)
  0xf27008ae; (* vadd.i64 d16, d16, d30 *)
  0xecd08b10; (* vldmia r0, {d24, d25, d26, d27, d28, d29, d30, d31} *)
  0xf27008e8; (* vadd.i64 q8, q8, q12 *)
  0xf27228ea; (* vadd.i64 q9, q9, q13 *)
  0xf27448ec; (* vadd.i64 q10, q10, q14 *)
  0xf27668ee; (* vadd.i64 q11, q11, q15 *)
  0xecc00b10; (* vstmia r0, {d16, d17, d18, d19, d20, d21, d22, d23} *)
  0xe1310002; (* teq r1, r2 *)
  0xe2433d0a; (* sub r3, r3, #640 *)
  0x1afffbbb; (* bne 0x754 *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe12fff1e  (* bx lr *)
];;

let SHA512_ARMV4_EXEC = AARCH32_MK_EXEC_RULE sha512_armv4_mc;;

(* Both entry points are relative to K512 in the extracted object. *)
let () =
  let symbols =
    String.trim (Bytes.to_string (load_file "armv7/sha512_armv4.symbols")) in
  let expected = "sha512_block_data_order_neon 1856\n\
                  sha512_block_data_order_nohw 640" in
  if symbols <> expected then
    failwith ("sha512_armv4: unexpected entry points\n" ^ symbols);;

(* ------------------------------------------------------------------------- *)
(* Reading K512 from the code.                                               *)
(* ------------------------------------------------------------------------- *)

let SHA512_READ_BYTELIST_EQ_BYTES = prove
 (`!(x:int32) l k (s:aarch32state).
        read (memory :> bytelist(x,k)) s = l <=>
        LENGTH l = k /\
        read (memory :> bytes(x,k)) s = num_of_bytelist l`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
  MESON_TAC[NUM_OF_BYTELIST_OF_NUM_EQ; BYTELIST_OF_NUM_OF_BYTELIST;
            READ_BYTES_BOUND_ALT; LENGTH_BYTELIST_OF_NUM]);;

let SHA512_LOADED_BYTES64 = prove
 (`!(s:aarch32state) (a:int32) b0 b1 b2 b3 b4 b5 b6 b7.
     bytes_loaded s a [b0;b1;b2;b3;b4;b5;b6;b7]
     ==> read (memory :> bytes64 a) s =
         word(num_of_bytelist [b0;b1;b2;b3;b4;b5;b6;b7])`,
  REWRITE_TAC[bytes_loaded; SHA512_READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[bytes64; asword; READ_COMPONENT_COMPOSE; through; read] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN SIMP_TAC[]);;

(* SHA512_ARMV4_READ64 off: the doubleword the code holds at pc + off,
   `aligned_bytes_loaded s (word pc) sha512_armv4_mc ==>
    read (memory :> bytes64 (word (pc + off))) s = word v`. *)
let SHA512_ARMV4_READ64 =
  let mc_th = sha512_armv4_mc in
  fun off ->
    let th = SPECL [`s:aarch32state`; `word pc:int32`; `sha512_armv4_mc`;
                    mk_small_numeral off; `8`]
               aligned_bytes_loaded_sub_list in
    let th = CONV_RULE (LAND_CONV (RAND_CONV DIVIDES_CONV) THENC
               RAND_CONV (RAND_CONV (REWRITE_CONV[mc_th] THENC SUB_LIST_CONV) THENC
                          REWR_CONV aligned_bytes_loaded)) th in
    let th = MATCH_MP SHA512_LOADED_BYTES64 (CONJUNCT2 (UNDISCH (REWRITE_RULE[] th))) in
    let th = CONV_RULE (RAND_CONV (RAND_CONV (REWRITE_CONV[num_of_bytelist] THENC
                                              DEPTH_CONV WORD_NUM_RED_CONV THENC
                                              NUM_REDUCE_CONV))) th in
    let th = REWRITE_RULE[GSYM WORD_ADD; ADD_CLAUSES] th in
    GEN_ALL (DISCH_ALL th);;

(* K512's 80 constants, as VLD1.64 reads them. *)
let SHA512_K_LOADS =
  let kel t = mk_comb(mk_comb(`EL:num->int64 list->int64`, mk_small_numeral t),
                      `sha512_constants`) in
  let addr t = if t = 0 then `word pc:int32` else
    mk_comb(mk_comb(`word_add:int32->int32->int32`, `word pc:int32`),
            mk_comb(`word:num->int32`, mk_small_numeral (8 * t))) in
  let fact t =
    mk_eq(vsubst [addr t,`a:int32`] `read (memory :> bytes64 a) (s:aarch32state)`, kel t) in
  prove
   (mk_imp(`aligned_bytes_loaded s (word pc) sha512_armv4_mc`,
           list_mk_conj(map fact (0--79))),
    DISCH_TAC THEN
    MAP_EVERY (fun t -> MP_TAC(SPECL [`pc:num`; `s:aarch32state`]
                                 (SHA512_ARMV4_READ64 (8 * t)))) (0--79) THEN
    ASM_REWRITE_TAC[WORD_ADD] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[sha512_constants] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
    CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The code's forms of FIPS 180-4's functions, rounds, and schedule.         *)
(* ------------------------------------------------------------------------- *)

(* VSHR then VSLI of the same lane is a rotation. *)
let SHA512_ROR_SLI =
  map (fun n ->
    let m = 64 - n in
    let tm = subst [mk_small_numeral m,`m:num`; mk_small_numeral n,`n:num`;
                    mk_numeral(power_num (num 2) (num m) -/ num 1),`k:num`]
      `!x:int64. word_or (word_shl x m) (word_and (word_ushr x n) (word k)) =
                 word_ror x n` in
    prove(tm, CONV_TAC WORD_BLAST))
  [14; 18; 41; 28; 34; 39; 19; 61; 1; 8];;

(* The code's forms of FIPS 180-4's functions. *)
let SHA512_NEON_FUNCTIONS = prove
 (`(!e:int64. word_xor (word_ror e 41) (word_xor (word_ror e 18) (word_ror e 14)) =
              sha512_hash_sigma_1 e) /\
   (!a:int64. word_xor (word_xor (word_ror a 28) (word_ror a 34)) (word_ror a 39) =
              sha512_hash_sigma_0 a) /\
   (!e f g:int64. word_or (word_and f e) (word_and g (word_not e)) =
                  sha512_choose e f g) /\
   (!a b c:int64. word_or (word_and c (word_xor a b)) (word_and b (word_not (word_xor a b))) =
                  sha512_maj a b c) /\
   (!x:int64. word_xor (word_xor (word_ushr x 6) (word_ror x 19)) (word_ror x 61) =
              sha512_msg_sigma_1 x) /\
   (!x:int64. word_xor (word_xor (word_ushr x 7) (word_ror x 1)) (word_ror x 8) =
              sha512_msg_sigma_0 x) /\
   (!x y:int64. word_add y (word_sub x y) = x)`,
  REWRITE_TAC[sha512_hash_sigma_0; sha512_hash_sigma_1; sha512_choose; sha512_maj;
              sha512_msg_sigma_0; sha512_msg_sigma_1] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_BLAST) THEN CONV_TAC WORD_RULE);;

let SHA512_REV_BYTEREVERSE = prove
 (`!x:int64. word_reversefields 8 (word_bytereverse x) = x`,
  GEN_TAC THEN REWRITE_TAC[WORD_BYTEREVERSE_REVERSEFIELDS] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_REVERSEFIELDS; DIMINDEX_64] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

(* VBSL of a ^ b is Maj, which the choose form reaches first. *)
let SHA512_CHOOSE_MAJ = prove
 (`!a b c:int64. sha512_choose (word_xor a b) c b = sha512_maj a b c`,
  REWRITE_TAC[sha512_choose; sha512_maj] THEN CONV_TAC WORD_BLAST);;

(* Each state word but a and e is an earlier round's a or e. *)
let SHA512_ROUND_SHIFT = prove
 (`!w hh t.
     EL 1 (sha512_compress_rounds w hh (t + 1)) = EL 0 (sha512_compress_rounds w hh t) /\
     EL 2 (sha512_compress_rounds w hh (t + 1)) = EL 1 (sha512_compress_rounds w hh t) /\
     EL 3 (sha512_compress_rounds w hh (t + 1)) = EL 2 (sha512_compress_rounds w hh t) /\
     EL 5 (sha512_compress_rounds w hh (t + 1)) = EL 4 (sha512_compress_rounds w hh t) /\
     EL 6 (sha512_compress_rounds w hh (t + 1)) = EL 5 (sha512_compress_rounds w hh t) /\
     EL 7 (sha512_compress_rounds w hh (t + 1)) = EL 6 (sha512_compress_rounds w hh t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT2 sha512_compress_rounds; sha512_round] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

(* One round in the code's form: e's new value, and the sum the code adds
   to Sigma0 of a for a's in the next round. *)
let SHA512_NEON_ROUND = prove
 (`!w hh t.
     let S = sha512_compress_rounds w hh t
     and S' = sha512_compress_rounds w hh (t + 1) in
     let T1 = word_add (word_add (word_add (sha512_choose (EL 4 S) (EL 5 S) (EL 6 S))
                                           (EL 7 S))
                                 (sha512_hash_sigma_1 (EL 4 S)))
                       (word_add (EL t sha512_constants) (sha512_msg_schedule w t)) in
     word_add (EL 3 S) T1 = EL 4 S' /\
     word_add (sha512_maj (EL 0 S) (EL 1 S) (EL 2 S)) T1 =
     word_sub (EL 0 S') (sha512_hash_sigma_0 (EL 0 S))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[CONJUNCT2 sha512_compress_rounds; sha512_round] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC WORD_RULE);;

(* The schedule's words from 16 on, as the code sums them. *)
let SHA512_NEON_SCHEDULE = prove
 (`!w t. word_add (word_add (word_add (sha512_msg_schedule w t)
                                      (sha512_msg_sigma_1 (sha512_msg_schedule w (t + 14))))
                            (sha512_msg_schedule w (t + 9)))
                  (sha512_msg_sigma_0 (sha512_msg_schedule w (t + 1))) =
         sha512_msg_schedule w (t + 16)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [sha512_msg_schedule] THEN
  REWRITE_TAC[ARITH_RULE `~(t + 16 < 16) /\ (t + 16) - 2 = t + 14 /\ (t + 16) - 7 = t + 9 /\
                          (t + 16) - 15 = t + 1 /\ (t + 16) - 16 = t`] THEN
  CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* A round of the scalar routine, in its message and schedule loops.        *)
(* ------------------------------------------------------------------------- *)

(* Join the low result and carry of ADDS with the high result of ADC,
   reducing once modulo 2^64. The low half is below 2^32. *)
let SHA512_SCALAR_ADD_VAL = prove
 (`!xh yh xl yl carry lo.
    xl + yl = 4294967296 * carry + lo /\ lo < 4294967296
    ==> 4294967296 * (((xh+yh) MOD 4294967296 + carry) MOD 4294967296) + lo =
        ((4294967296*xh+xl) + (4294967296*yh+yl)) MOD 18446744073709551616`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ADD_MOD_MOD_REFL] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `((xh+yh)+carry) DIV 4294967296` THEN
  MP_TAC(SPECL [`(xh+yh)+carry:num`; `4294967296`] DIVISION) THEN
  REWRITE_TAC[ARITH_RULE `~(4294967296 = 0)`] THEN ASM_ARITH_TAC);;

let SHA512_SCALAR_ADD = prove
 (`!(xh:int32) (xl:int32) (yh:int32) (yl:int32).
     word_join
       (word_add (word_add xh yh)
          (word (bitval (~(val xl + val yl = val (word_add xl yl))))))
       (word_add xl yl):int64 =
     word_add (word_join xh xl) (word_join yh yl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; VAL_WORD_ADD; VAL_WORD_BITVAL;
           DIMINDEX_32; DIMINDEX_64; ARITH_RULE `32 + 32 = 64`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC SHA512_SCALAR_ADD_VAL THEN
  REWRITE_TAC[MOD_LT_EQ; ARITH_RULE `~(4294967296 = 0)`] THEN
  REWRITE_TAC[GSYM (CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[DIMINDEX_32]
    (INST_TYPE [`:32`,`:N`] VAL_WORD_ADD)))] THEN
  REWRITE_TAC[CARRY_WORD_ADD; VAL_WORD_ADD_CASES; DIMINDEX_32] THEN
  ASM_CASES_TAC `val (xl:int32) + val (yl:int32) < 2 EXP 32` THEN
  ASM_REWRITE_TAC[GSYM NOT_LT; BITVAL_CLAUSES] THEN ASM_ARITH_TAC);;

let SHA512_SCALAR_SPLIT = prove
 (`(!(h:int32) (l:int32). word_subword (word_join h l:int64) (0,32):int32 = l) /\
   (!(h:int32) (l:int32). word_subword (word_join h l:int64) (32,32):int32 = h) /\
   (!x:int64. word_join (word_subword x (32,32):int32) (word_subword x (0,32):int32) = x)`,
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let SHA512_SCALAR_ADD_LANES =
  let project pos th =
    let f = parse_term(Printf.sprintf "\\x:int64. word_subword x (%d,32):int32" pos) in
    REWRITE_RULE[SHA512_SCALAR_SPLIT] (CONV_RULE (DEPTH_CONV BETA_CONV) (AP_TERM f th)) in
  let halves x =
    let half pos = parse_term(Printf.sprintf "word_subword (%s:int64) (%d,32):int32" x pos) in
    [half 32; half 0] in
  let add = REWRITE_RULE[SHA512_SCALAR_SPLIT]
    (SPECL (halves "x" @ halves "y") SHA512_SCALAR_ADD) in
  [project 0 add; project 32 add];;

let sha512_scalar_half pos x =
  Printf.sprintf "(word_subword (%s:int64) (%d,32):int32)" x pos;;

let sha512_scalar_xors x shifts =
  let shift (op,pos,count) =
    Printf.sprintf "%s %s %d" op (sha512_scalar_half pos x) count in
  List.fold_left (fun acc s -> Printf.sprintf "word_xor (%s) (%s)" acc (shift s))
    (shift (hd shifts)) (tl shifts);;

let SHA512_SCALAR_SIGMAS =
  let right pos count = ("word_ushr",pos,count) in
  let left pos count = ("word_shl",pos,count) in
  let rotates pos counts =
    List.concat (map (fun r ->
      if r < 32 then [right pos r; left (32-pos) (32-r)]
      else [right (32-pos) (r-32); left pos (64-r)]) counts) in
  let sigma name counts trailing def pos =
    let formula = sha512_scalar_xors "x" (rotates pos counts @ trailing pos) in
    let goal = parse_term(Printf.sprintf "!x:int64. %s = %s"
                          formula (sha512_scalar_half pos (name ^ " x"))) in
    prove (goal, REWRITE_TAC[def] THEN CONV_TAC WORD_BLAST) in
  let none _ = [] in
  let shifts count pos =
    right pos count :: (if pos = 0 then [left 32 (32-count)] else []) in
  List.concat (map (fun pos ->
    [sigma "sha512_hash_sigma_0" [28;34;39] none sha512_hash_sigma_0 pos;
     sigma "sha512_hash_sigma_1" [14;18;41] none sha512_hash_sigma_1 pos;
     sigma "sha512_msg_sigma_0" [1;8] (shifts 7) sha512_msg_sigma_0 pos;
     sigma "sha512_msg_sigma_1" [19;61] (shifts 6) sha512_msg_sigma_1 pos]) [0;32]);;

(* Fold the scalar implementations of choose and majority on each half. *)

let SHA512_SCALAR_BOOL =
  let rule pos name body def =
    let sub = sha512_scalar_half pos in
    prove (parse_term(Printf.sprintf "!x y z:int64. %s = %s"
                          (body (sub "x") (sub "y") (sub "z")) (sub (name ^ " x y z"))),
           REWRITE_TAC[def; WORD_SUBWORD_XOR; WORD_SUBWORD_AND; WORD_SUBWORD_OR] THEN
           CONV_TAC WORD_BLAST) in
  List.concat (map (fun pos ->
   [rule pos "sha512_choose"
      (fun x y z -> Printf.sprintf "word_xor (word_and (word_xor %s %s) %s) %s" y z x z) sha512_choose;
    rule pos "sha512_maj"
      (fun x y z -> Printf.sprintf "word_or (word_and (word_or %s %s) %s) (word_and %s %s)" x y z x y) sha512_maj])
    [0;32]);;

let SHA512_SCALAR_REVERSE =
  map (fun (i,j) -> prove
    (parse_term(Printf.sprintf "!x:int64. word_bytereverse %s = %s"
                 (sha512_scalar_half i "word_bytereverse x") (sha512_scalar_half j "x")),
     CONV_TAC WORD_BLAST))
    [0,32;32,0];;

(* Keep each register a half of a spec word as it is computed. Leave the
   carry flag's uncombined low sum available for the following ADC. *)
let SHA512_SCALAR_STEP_TAC r0 r1 =
  let is_value th =
    try (match lhs(concl th) with
         | Comb(Comb(Const("read",_),Const(r,_)),_) ->
             List.mem r ["R3";"R4";"R5";"R6";"R7";"R8";"R9";"R10";"R11";"R12"]
         | _ -> false)
    with Failure _ -> false in
  let words = SHA512_SCALAR_SIGMAS @ SHA512_SCALAR_BOOL @
              SHA512_SCALAR_REVERSE @ SHA512_SCALAR_ADD_LANES in
  let normalize = RULE_ASSUM_TAC(fun th ->
    if is_value th then CONV_RULE(RAND_CONV(TOP_DEPTH_CONV
       (GEN_REWRITE_CONV I words))) th else th) in
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC SHA512_ARMV4_EXEC [n] THEN normalize) (r0--r1);;

(* Both loop bodies take a and e in r5-r8 and b, c, d, f, g, h from the
   stack. They put the old a and e and the new schedule word on the stack
   before moving SP down by eight bytes. The schedule loop enters with
   W[t-15] in r9:r10 and reads W[t-2], W[t-7], and W[t-16] from the stack. *)

let sha512_scalar_el i h = Printf.sprintf "EL %d (%s:int64 list)" i h;;

let sha512_scalar_regs regs state s =
  String.concat " /\\ " (map (fun (r,i,pos) -> Printf.sprintf
    "read R%d %s = %s" r s
    (sha512_scalar_half pos (sha512_scalar_el i state))) regs);;

let sha512_scalar_memory sp slots s =
  String.concat " /\\ " (map (fun (off,w) -> Printf.sprintf
    "read (memory :> bytes32 (word_add (%s) (word %d))) %s = %s /\\
     read (memory :> bytes32 (word_add (%s) (word %d))) %s = %s"
    sp off s (sha512_scalar_half 0 w)
    sp (off+4) s (sha512_scalar_half 32 w)) slots);;

let sha512_scalar_state_regs = [5,0,0; 6,0,32; 7,4,0; 8,4,32];;
let sha512_scalar_state_slots state =
  map (fun i -> 8*i, sha512_scalar_el i state) [1;2;3;5;6;7];;

let sha512_scalar_schedule_word =
  "word_add (word_add (word_add (sha512_msg_sigma_0 w15) (sha512_msg_sigma_1 w2)) w7) w16";;

let sha512_scalar_stage_goal scheduled =
  let (entry,after,kstop,n,load,dataarg,pre,post) =
    if scheduled then
      (0x45c,0x614,0x17,200,"read R9 s = " ^ sha512_scalar_half 0 "w15" ^
       " /\\ read R10 s = " ^ sha512_scalar_half 32 "w15",
       "w15 w2 w7 w16", [(80,"w2"); (120,"w7"); (192,"w16")],
       sha512_scalar_schedule_word)
    else
      (0x300,0x440,0x94,72,
       ("read (memory :> bytes32 data) s = " ^ sha512_scalar_half 0 "word_bytereverse w" ^
        " /\\ read (memory :> bytes32 (word_add data (word 4))) s = " ^
        sha512_scalar_half 32 "word_bytereverse w"),
       "w", [], "w") in
  let flags = Printf.sprintf "word_and %s (word 255) = word %d"
    (sha512_scalar_half 0 "k") kstop in
  let input_region =
    if scheduled then ""
    else "aarch32_nowrap data 8 /\\ nonoverlapping (data,8) (sp,72) /\\ " in
  let state = "sha512_round H k (" ^ post ^ ")" in
  parse_term (Printf.sprintf
   "!pc sp data kptr H k %s.
    aarch32_nowrap (word pc:int32) 0x186c /\\
    aarch32_nowrap sp %d /\\ %saarch32_nowrap kptr 8 /\\
    nonoverlapping (word pc,0x186c) (sp,%d) /\\
    nonoverlapping (kptr,8) (sp,%d)
    ==> ensures aarch32
     (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
          read PC s = word (pc + %d) /\\
          read SP s = sp /\\ read R1 s = data /\\ read LR s = kptr /\\
          read (memory :> bytes32 kptr) s = %s /\\
          read (memory :> bytes32 (word_add kptr (word 4))) s = %s /\\
          %s /\\ %s /\\ %s)
     (\\s. read PC s = word (pc + %d) /\\
          read SP s = word_sub sp (word 8) /\\
          read R1 s = %s /\\
          read LR s = (if %s then word_or kptr (word 1) else kptr) /\\
          %s /\\ %s)
     (MAYCHANGE [PC; SP; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
      MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,8); memory :> bytes(word_add sp (word 32),8);
                 memory :> bytes(word_add sp (word 64),8)] ,, MAYCHANGE [events])"
   dataarg n input_region n n entry
   (sha512_scalar_half 0 "k") (sha512_scalar_half 32 "k") load
   (sha512_scalar_regs sha512_scalar_state_regs "H" "s")
   (sha512_scalar_memory "sp" (sha512_scalar_state_slots "H" @ pre) "s")
   after (if scheduled then "data" else "word_add data (word 8)") flags
   (sha512_scalar_regs sha512_scalar_state_regs state "s")
   (sha512_scalar_memory "sp" [0,"EL 0 H";32,"EL 4 H";64,post] "s"));;

let SHA512_SCALAR_STAGE_TAC flag_step last kstop =
  REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC; WORD_ADD_0] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC (parse_term (Printf.sprintf
    "word_and %s (word 255) = word %d" (sha512_scalar_half 0 "k") kstop)) THEN
  POP_ASSUM(LABEL_TAC "marker") THEN
  ENSURES_INIT_TAC "s0" THEN
  SHA512_SCALAR_STEP_TAC 1 flag_step THEN
  USE_THEN "marker" (fun marked -> RULE_ASSUM_TAC (fun th ->
    let c = concl th in
    if is_eq c && can (term_match [] `read ZF (s:aarch32state)`) (lhs c)
    then REWRITE_RULE[VAL_EQ_0; WORD_XOR_EQ_0; marked] th else th)) THEN
  SHA512_SCALAR_STEP_TAC (flag_step+1) last THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[sha512_round] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[WORD_ADD_AC] THEN ASM_REWRITE_TAC[WORD_ADD_AC];;

let SHA512_SCALAR_MESSAGE_ROUND_CORRECT =
  prove (sha512_scalar_stage_goal false, SHA512_SCALAR_STAGE_TAC 51 80 0x94);;

let SHA512_SCALAR_SCHEDULE_ROUND_CORRECT =
  prove (sha512_scalar_stage_goal true, SHA512_SCALAR_STAGE_TAC 81 110 0x17);;

(* Bit zero of the constant pointer carries the end marker across the
   increment. The message loop clears it on entry to the schedule loop;
   the schedule loop leaves it for the first feed-forward instruction. *)
let SHA512_SCALAR_TAG =
  let low = prove
   (`!p:int32. word_and (word_add p (word 8)) (word 1) = word_and p (word 1)`,
    CONV_TAC WORD_BLAST) in
  let clear = prove
   (`!q:int32. word_and q (word 1) = word 0
        ==> word_and (word_or q (word 1)) (word_not (word 1)) = q`,
    CONV_TAC WORD_BLAST) in
  let setbit = prove
   (`!p:int32. ~(word_and (word_or p (word 1)) (word 1) = word 0)`,
    CONV_TAC WORD_BLAST) in
  prove
 (`!p:int32. word_and p (word 1) = word 0
     ==> word_and (word_add p (word 8)) (word 1) = word 0 /\
         ~(word_and (word_or p (word 1)) (word 1) = word 0) /\
         ~(word_and (word_add (word_or p (word 1)) (word 8)) (word 1) = word 0) /\
         word_and (word_add (word_or p (word 1)) (word 8)) (word_not (word 1)) =
           word_add p (word 8)`,
  GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[low; setbit] THEN
  SUBGOAL_THEN
   `word_add (word_or p (word 1)) (word 8):int32 = word_or (word_add p (word 8)) (word 1)`
   SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM WORD_ADD_OR; low; WORD_ADD_AC];
    MATCH_MP_TAC clear THEN ASM_REWRITE_TAC[low]]);;

let sha512_scalar_branch scheduled last =
  let loads = scheduled <> last in
  (* A predicated LDR in the AArch32 model records its address even when
     the predicate is false. Its nowrap premise also applies on that path. *)
  let addresses_stack = scheduled || last in
  let target = if scheduled && last then 0x628 else if loads then 0x45c else 0x300 in
  let pointer = if last then "word_or kptr (word 1)" else "kptr" in
  let input = if loads then " /\\ " ^ sha512_scalar_memory "sp" [184,"w"] "s" else "" in
  let output = if loads then
    " /\\ read R9 s = " ^ sha512_scalar_half 0 "w" ^
    " /\\ read R10 s = " ^ sha512_scalar_half 32 "w" else "" in
  let goal = parse_term(Printf.sprintf
   "!pc kptr%s. word_and (kptr:int32) (word 1) = word 0%s
    ==> ensures aarch32
     (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
          read PC s = word (pc + %d) /\\ read LR s = %s%s%s)
     (\\s. read PC s = word (pc + %d) /\\ read LR s = word_add (%s) (word 8)%s)
     (MAYCHANGE [PC; LR%s] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
    (if loads then " sp w" else if addresses_stack then " sp" else "")
    (if addresses_stack then " /\\ aarch32_nowrap sp 192" else "")
    (if scheduled then 0x614 else 0x440) pointer
    (if addresses_stack then " /\\ read SP s = sp" else "") input target
    (if scheduled && last then pointer else "kptr") output
    (if loads then "; R9; R10" else "")) in
  let steps = if scheduled then 5 else if last then 7 else 4 in
  prove(goal,
    REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    let clear = ASSUME `word_and (kptr:int32) (word 1) = word 0` in
    let tag = CONV_RULE WORD_REDUCE_CONV (MATCH_MP SHA512_SCALAR_TAG clear) in
    let rules = VAL_EQ_0 :: clear :: CONJUNCTS tag in
    MAP_EVERY (fun i -> AARCH32_STEPS_TAC SHA512_ARMV4_EXEC [i] THEN
                        RULE_ASSUM_TAC (REWRITE_RULE rules)) (1--steps) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let SHA512_SCALAR_MESSAGE_BACK = sha512_scalar_branch false false;;
let SHA512_SCALAR_MESSAGE_TO_SCHEDULE = sha512_scalar_branch false true;;
let SHA512_SCALAR_SCHEDULE_BACK = sha512_scalar_branch true false;;
let SHA512_SCALAR_SCHEDULE_TO_FEED_FORWARD = sha512_scalar_branch true true;;

(* The final round's eight words add to the input chaining state. The next
   block's back edge keeps words 4, 6 and 7 in registers. *)
let sha512_scalar_feed_forward_goal =
  let slots h = map (fun i -> 8 * i, sha512_scalar_el i h) (0--7) in
  let sum i =
    "word_add (" ^ sha512_scalar_el i "H" ^ ") (" ^
    sha512_scalar_el i "initial" ^ ")" in
  let sums = map (fun i -> 8 * i, sum i) (0--7) in
  let live = [7,4,0; 8,4,32; 9,6,0; 10,6,32; 11,7,0; 12,7,32] in
  let live_sums = String.concat " /\\ " (map (fun (r,i,pos) ->
    Printf.sprintf "read R%d s = %s" r (sha512_scalar_half pos (sum i))) live) in
  parse_term(Printf.sprintf
   "!pc sp state kptr H initial.
      aarch32_nowrap (word pc:int32) 0x186c /\\
      aarch32_nowrap sp 64 /\\ aarch32_nowrap state 64 /\\
      nonoverlapping (word pc,0x186c) (state,64) /\\
      nonoverlapping (sp,64) (state,64)
      ==> ensures aarch32
       (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
            read PC s = word (pc + 0x628) /\\
            read SP s = sp /\\ read R0 s = state /\\ read LR s = kptr /\\
            %s /\\ %s /\\ %s)
       (\\s. read PC s = word (pc + 0x71c) /\\
            read LR s = word_and kptr (word_not (word 1)) /\\ %s /\\ %s)
       (MAYCHANGE [PC; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(state,64)] ,,
        MAYCHANGE [events])"
    (sha512_scalar_regs sha512_scalar_state_regs "H" "s")
    (sha512_scalar_memory "sp" (sha512_scalar_state_slots "H") "s")
    (sha512_scalar_memory "state" (slots "initial") "s")
    (sha512_scalar_memory "state" sums "s") live_sums);;

let SHA512_SCALAR_FEED_FORWARD_CORRECT = prove
 (sha512_scalar_feed_forward_goal,
  REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC; WORD_ADD_0] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SHA512_SCALAR_STEP_TAC 1 61 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* The feed-forward of one word. *)
let SHA512_BLOCK_EL = prove
 (`!w hh j. j < 8
            ==> EL j (sha512_block w hh) =
                word_add (EL j (sha512_compress_rounds w hh 80)) (EL j hh)`,
  REWRITE_TAC[sha512_block] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  GEN_TAC THEN GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

(* The rewrites, for the block w from the state hh: each state word to the
   earliest round's a or e it is, which keeps every term in that form; each
   round's e and its sum toward a, and each schedule word, to the spec's;
   and the feed-forward to the next state's words. *)
let sha512_shift_rules =
  let gen = SPECL [`w:int64 list`; `hh:int64 list`] SHA512_ROUND_SHIFT in
  flat (map (fun t -> CONJUNCTS(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                                  (SPEC (mk_small_numeral t) gen))) (0--79));;

let sha512_round_folds =
  let gen = SPECL [`w:int64 list`; `hh:int64 list`] SHA512_NEON_ROUND in
  flat (map (fun t ->
    CONJUNCTS(REWRITE_RULE sha512_shift_rules
      (CONV_RULE(TOP_DEPTH_CONV let_CONV THENC DEPTH_CONV NUM_ADD_CONV)
         (SPEC (mk_small_numeral t) gen)))) (0--79));;

let sha512_schedule_folds =
  map (fun t -> CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                  (SPECL [`w:int64 list`; mk_small_numeral t] SHA512_NEON_SCHEDULE)) (0--63);;

let sha512_schedule_first =
  map (fun t ->
    CONV_RULE(RAND_CONV(RATOR_CONV(LAND_CONV NUM_LT_CONV) THENC REWRITE_CONV[]))
      (REWR_CONV sha512_msg_schedule
        (mk_comb(`sha512_msg_schedule w`, mk_small_numeral t))))
  (0--15);;

(* Put each integer round body in FIPS order. Its first load or its four
   stack operands supply W[t], and the low byte of K[t] tags LR exactly at
   the last message round and the last schedule round. *)
let SHA512_SCALAR_SCHEDULE_FORM = prove
 (`!w t. word_add
           (word_add (word_add (sha512_msg_sigma_0 (sha512_msg_schedule w (t + 1)))
                               (sha512_msg_sigma_1 (sha512_msg_schedule w (t + 14))))
                     (sha512_msg_schedule w (t + 9))) (sha512_msg_schedule w t) =
         sha512_msg_schedule w (t + 16)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM SHA512_NEON_SCHEDULE] THEN
  CONV_TAC WORD_RULE);;

let sha512_scalar_fips_round t =
  let numeral = mk_small_numeral in
  let schedule t = mk_comb(`sha512_msg_schedule w`, numeral t)
  and rounds t = mk_comb(`sha512_compress_rounds w hh`, numeral t) in
  let k = mk_comb(mk_comb(`EL:num->int64 list->int64`, numeral t), `sha512_constants`) in
  let body, args, folds =
    if t < 16 then SHA512_SCALAR_MESSAGE_ROUND_CORRECT, [schedule t], []
    else SHA512_SCALAR_SCHEDULE_ROUND_CORRECT,
         map (fun lag -> schedule (t - lag)) [15;2;7;16],
         [CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
            (SPECL [`w:int64 list`; numeral (t-16)] SHA512_SCALAR_SCHEDULE_FORM)] in
  let marker = vsubst [k,`k:int64`; numeral (if t < 16 then 0x94 else 0x17),`b:num`]
    `word_and (word_subword (k:int64) (0,32):int32) (word 255) = word b` in
  let test = (REWRITE_CONV[sha512_constants] THENC DEPTH_CONV EL_CONV THENC
              WORD_REDUCE_CONV) marker in
  let next = GSYM(CONV_RULE (LAND_CONV(RAND_CONV NUM_ADD_CONV))
                   (INST [`w:int64 list`,`m:int64 list`; `hh:int64 list`,`hsh:int64 list`;
                          numeral t,`n:num`] (CONJUNCT2 sha512_compress_rounds))) in
  REWRITE_RULE (test :: next :: folds)
    (SPECL ([`pc:num`; `sp:int32`; `data:int32`; `kptr:int32`; rounds t; k] @ args) body);;

let sha512_feed_forward =
  map (fun j -> GSYM(REWRITE_RULE sha512_shift_rules
                  (CONV_RULE(LAND_CONV NUM_LT_CONV THENC REWRITE_CONV[])
                    (SPECL [`w:int64 list`; `hh:int64 list`; mk_small_numeral j] SHA512_BLOCK_EL))))
      (0--7);;

(* ------------------------------------------------------------------------- *)
(* Stepping, with each Q register kept as a join of the spec's words.        *)
(* ------------------------------------------------------------------------- *)

(* Bitwise operations on a Q register act on its two lanes. *)
let SHA512_JOIN_BITWISE = prove
 (`(!(a:int64) (b:int64) (c:int64) (d:int64).
      word_xor (word_join a b:int128) (word_join c d) =
      word_join (word_xor a c) (word_xor b d)) /\
   (!(a:int64) (b:int64) (c:int64) (d:int64).
      word_and (word_join a b:int128) (word_join c d) =
      word_join (word_and a c) (word_and b d)) /\
   (!(a:int64) (b:int64) (c:int64) (d:int64).
      word_or (word_join a b:int128) (word_join c d) =
      word_join (word_or a c) (word_or b d)) /\
   (!(a:int64) (b:int64). word_not (word_join a b:int128) = word_join (word_not a) (word_not b))`,
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* The rewrites that keep each Q register a join of the spec's words. *)
let SHA512_NEON_RULES =
  SHA512_ROR_SLI @ CONJUNCTS SHA512_NEON_FUNCTIONS @ sha512_shift_rules @
  sha512_round_folds @ sha512_schedule_folds @ sha512_feed_forward @
  CONJUNCTS SHA512_JOIN_BITWISE @
  [WORD_OR_REFL; SHA512_REV_BYTEREVERSE; SHA512_CHOOSE_MAJ];;

let SHA512_NEON_VALUE_CONV =
  TOP_DEPTH_CONV (WORD_SIMPLE_SUBWORD_CONV ORELSEC GEN_REWRITE_CONV I SHA512_NEON_RULES);;

(* Stepping normalizes only the Q registers' values: memory and the core
   registers hold addresses and the words as loaded. *)
let sha512_is_q_fact th =
  try (match lhs(concl th) with
         Comb(Comb(Const("read",_),Const(n,_)),_) ->
           String.length n >= 2 && String.sub n 0 1 = "Q"
       | _ -> false)
  with Failure _ -> false;;

let SHA512_NEON_NORM_TAC =
  RULE_ASSUM_TAC(fun th -> if sha512_is_q_fact th then
    CONV_RULE(RAND_CONV SHA512_NEON_VALUE_CONV) th else th);;

let SHA512_NEON_STEPS_TAC execth ns =
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC execth [n] THEN SHA512_NEON_NORM_TAC) ns;;

(* ------------------------------------------------------------------------- *)
(* The message in memory.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The message as one region of memory, which stepping keeps. *)
let sha512_armv4_input = new_definition
 `sha512_armv4_input (D:num) (n:num) (m:num->int64 list) <=>
    !i j. i < n /\ j < 16
          ==> word(D DIV 2 EXP (64 * (16 * i + j))):int64 =
              word_bytereverse (EL j (m i))`;;

(* A doubleword inside the region is its digits from there on. *)
let SHA512_ARMV4_DATA_WORD = prove
 (`!(s:aarch32state) (data:int32) K D k.
     read (memory :> bytes(data,K)) s = D /\ k + 8 <= K
     ==> read (memory :> bytes64 (word_add data (word k))) s =
         word(D DIV 2 EXP (8 * k))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes64; asword; through; read] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 = 8 * 8`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

(* base + k, as stepping writes addresses: base itself for 0. *)
let sha512_at base k =
  if k = 0 then base else
  mk_comb(mk_comb(`word_add:int32->int32->int32`, base),
          mk_comb(`word:num->int32`, mk_small_numeral k));;

(* Block i's sixteen message words in memory order. *)
let SHA512_ARMV4_BLOCK_DATA =
  let base = `word_add data (word (128 * i)):int32` in
  let fact j =
    mk_eq(vsubst [sha512_at base (8 * j),`a:int32`]
                 `read (memory :> bytes64 a) (s:aarch32state)`,
          vsubst [mk_small_numeral j,`j:num`]
                 `word_bytereverse (EL j ((m:num->int64 list) i))`) in
  prove
   (mk_imp(`read (memory :> bytes(data,128 * n)) (s:aarch32state) = D /\
            sha512_armv4_input D n m /\ i < n`,
           list_mk_conj(map fact (0--15))),
    REWRITE_TAC[sha512_armv4_input] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!j. j < 16 ==> read (memory :> bytes64 (word_add data (word (128 * i + 8 * j)))) s =
                     word_bytereverse (EL j ((m:num->int64 list) i))`
     (fun th -> MP_TAC(end_itlist CONJ
        (map (fun j -> REWRITE_RULE[ADD_CLAUSES] (CONV_RULE NUM_REDUCE_CONV
                         (SPEC (mk_small_numeral j) th))) (0--15)))) THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(SPECL [`s:aarch32state`; `data:int32`; `128 * n`; `D:num`;
                    `128 * i + 8 * j`] SHA512_ARMV4_DATA_WORD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ARITH_RULE `8 * (128 * i + 8 * j) = 64 * (16 * i + j)`];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* One block.                                                                *)
(* ------------------------------------------------------------------------- *)

(* The state's words in memory, and in Q8-Q11 two at a time, as text for
   the goals below. *)
let sha512_state_facts_s st h =
  String.concat " /\\ " (map (fun k ->
    let a = if k = 0 then st else
      Printf.sprintf "word_add %s (word %d)" st (8 * k) in
    Printf.sprintf "read (memory :> bytes64 (%s)) s = EL %d (%s)" a k h) (0--7));;

let sha512_q_facts_s h =
  String.concat " /\\ " (map (fun k ->
    Printf.sprintf "read Q%d s = word_join (EL %d (%s)) (EL %d (%s))"
      (8 + k) (2 * k + 1) h (2 * k) h) (0--3));;

(* TEQ's flag at the block's end: whether block i was the last. *)
let SHA512_NEON_ZF = prove
 (`!data i n.
     i < n /\ 128 * n < 2 EXP 32
     ==> (val (word_xor (word_add (word_add data (word (128 * i))) (word 128))
                        (word_add data (word (128 * n))):int32) = 0 <=>
          i + 1 = n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_XOR_EQ_0] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN
  REWRITE_TAC[MESON[WORD_RULE `word_sub (word_add (d:int32) a) d = a`]
               `word_add (d:int32) a = word_add d b <=> a = b`] THEN
  REWRITE_TAC[GSYM WORD_ADD; WORD_EQ; DIMINDEX_32; CONG] THEN
  SUBGOAL_THEN `128 * i + 128 < 2 EXP 32` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC);;

(* The state is the rounds' start. *)
let SHA512_HH_ROUNDS0 = prove
 (`!w hh k. EL k hh = EL k (sha512_compress_rounds w hh 0)`,
  REWRITE_TAC[sha512_compress_rounds]);;

(* One block, from the loop's head to its branch: the state, in memory and in
   Q8-Q11, compresses block i. *)
let SHA512_NEON_BLOCK_GOAL =
  let h0 = "sha512_hash_blocks m hh i" and h1 = "sha512_hash_blocks m hh (i + 1)" in
  parse_term (Printf.sprintf
 "!pc state data n D m hh i.
   i < n /\\ 128 * n < 2 EXP 32 /\\ aligned 8 (word pc:int32) /\\
   aarch32_nowrap (word pc:int32) 0x186c /\\ aarch32_nowrap data (128 * n) /\\
   aarch32_nowrap state 64 /\\ aligned 4 state /\\
   nonoverlapping (word pc,0x186c) (state,64) /\\
   nonoverlapping (data,128 * n) (state,64) /\\
   sha512_armv4_input D n m
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
         read PC s = word (pc + 0x754) /\\
         read R0 s = state /\\ read R1 s = word_add data (word (128 * i)) /\\
         read R2 s = word_add data (word (128 * n)) /\\ read R3 s = word pc /\\
         read (memory :> bytes(data,128 * n)) s = D /\\ %s /\\ %s)
    (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
         read PC s = word (pc + 0x1860) /\\
         (read R0 s = state /\\ read R1 s = word_add data (word (128 * (i + 1))) /\\
          read R2 s = word_add data (word (128 * n)) /\\ read R3 s = word pc /\\
          read (memory :> bytes(data,128 * n)) s = D /\\ %s /\\ %s) /\\
         (read ZF s <=> i + 1 = n))
    (MAYCHANGE [PC; R1; R3; R12] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(state,64)] ,,
     MAYCHANGE [events])"
  (sha512_state_facts_s "state" h0) (sha512_q_facts_s h0)
  (sha512_state_facts_s "state" h1) (sha512_q_facts_s h1));;

(* Names the other Q registers' values, since a write to half of a register
   with none drops it; reads block i's words, as the schedule's first, and
   K512; and states Q8-Q11 as the rounds' start. *)
let SHA512_NEON_BLOCK_SETUP_TAC =
  REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2 sha512_hash_blocks] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add data (word (128 * i)):int32) 128`
  ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `128 * n` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add data (word (128 * (i + 1))):int32 =
                word_add (word_add data (word (128 * i))) (word 128)`
  SUBST1_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; WORD_ADD; GSYM WORD_ADD_ASSOC] THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q0:int128`,`read Q0`; `q1:int128`,`read Q1`; `q2:int128`,`read Q2`;
    `q3:int128`,`read Q3`; `q4:int128`,`read Q4`; `q5:int128`,`read Q5`;
    `q6:int128`,`read Q6`; `q7:int128`,`read Q7`; `q12:int128`,`read Q12`;
    `q13:int128`,`read Q13`; `q14:int128`,`read Q14`; `q15:int128`,`read Q15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(INST [`s0:aarch32state`,`s:aarch32state`] SHA512_ARMV4_BLOCK_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `blk = word_add data (word (128 * i)):int32` THEN
  ABBREV_TAC `h = sha512_hash_blocks m hh i` THEN
  ABBREV_TAC `w = (m:num->int64 list) i` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE(map GSYM sha512_schedule_first)) THEN
  MP_TAC(INST [`s0:aarch32state`,`s:aarch32state`] SHA512_K_LOADS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th -> if sha512_is_q_fact th then
    ONCE_REWRITE_RULE[SPEC `w:int64 list` SHA512_HH_ROUNDS0] th else th);;


(* The block's 2,897 instructions, the last 64 rounds' four passes of their
   loop unrolled. *)
let SHA512_NEON_BLOCK = prove
 (SHA512_NEON_BLOCK_GOAL,
  SHA512_NEON_BLOCK_SETUP_TAC THEN
  SHA512_NEON_STEPS_TAC SHA512_ARMV4_EXEC (1--2897) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[] THEN
  EXPAND_TAC "blk" THEN ASM_SIMP_TAC[SHA512_NEON_ZF]);;

(* ------------------------------------------------------------------------- *)
(* The blocks, and the routine.                                              *)
(* ------------------------------------------------------------------------- *)

(* From the state's load to the loop's exit, over the message as one region,
   which stepping keeps. *)
let sha512_init_list = "[h0; h1; h2; h3; h4; h5; h6; h7]";;

let sha512_plain_state_facts =
  "read (memory :> bytes64 state) s = h0 /\\ " ^
  String.concat " /\\ " (map (fun k ->
    Printf.sprintf "read (memory :> bytes64 (word_add state (word %d))) s = h%d" (8 * k) k) (1--7));;

let SHA512_NEON_CORE_GOAL =
  let hn = "sha512_hash_blocks m " ^ sha512_init_list ^ " n" in
  parse_term (Printf.sprintf
 "!state data n D m h0 h1 h2 h3 h4 h5 h6 h7 pc.
   0 < n /\\ 128 * n < 2 EXP 32 /\\ aligned 8 (word pc:int32) /\\
   aarch32_nowrap (word pc:int32) 0x186c /\\ aarch32_nowrap data (128 * n) /\\
   aarch32_nowrap state 64 /\\ aligned 4 state /\\
   nonoverlapping (word pc,0x186c) (state,64) /\\
   nonoverlapping (data,128 * n) (state,64) /\\
   sha512_armv4_input D n m
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
         read PC s = word (pc + 0x750) /\\
         read R0 s = state /\\ read R1 s = data /\\
         read R2 s = word_add data (word (128 * n)) /\\ read R3 s = word pc /\\
         read (memory :> bytes(data,128 * n)) s = D /\\ %s)
    (\\s. read PC s = word (pc + 0x1864) /\\ %s)
    (MAYCHANGE [PC; R1; R3; R12] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(state,64)] ,,
     MAYCHANGE [events])"
  sha512_plain_state_facts (sha512_state_facts_s "state" hn));;

(* At the loop's head after i blocks, and at its branch with the flag. *)
let SHA512_NEON_INV =
  let hi = "sha512_hash_blocks m " ^ sha512_init_list ^ " i" in
  parse_term (Printf.sprintf
 "\\i s. (read R0 s = state /\\ read R1 s = word_add data (word (128 * i)) /\\
         read R2 s = word_add data (word (128 * n)) /\\ read R3 s = word pc /\\
         read (memory :> bytes(data,128 * n)) s = D /\\ %s /\\ %s) /\\
        (read ZF s <=> i = n)"
  (sha512_state_facts_s "state" hi) (sha512_q_facts_s hi));;

let SHA512_NEON_CORE_TAC block_th =
  REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `n:num` `pc + 0x754` `pc + 0x1860` SHA512_NEON_INV THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* There is a block. *)
    ASM_ARITH_TAC;

    (* Into the loop: the state into Q8-Q11. *)
    ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC SHA512_ARMV4_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; CONJUNCT1 sha512_hash_blocks] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN ASM_REWRITE_TAC[];

    (* A block. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SOME_FLAGS] block_th) THEN
    ASM_REWRITE_TAC[];

    (* Back to the head while blocks remain. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    UNDISCH_TAC `read ZF (s0:aarch32state) <=> (i:num) = n` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    AARCH32_STEPS_TAC SHA512_ARMV4_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (* Out of the loop. *)
    ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC SHA512_ARMV4_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];;

let SHA512_NEON_CORE = prove
 (SHA512_NEON_CORE_GOAL, SHA512_NEON_CORE_TAC SHA512_NEON_BLOCK);;

(* The prologue's end of the message, data + (n << 7). *)
let SHA512_ARMV4_SHL7 = prove
 (`!n. word_shl (word n:int32) 7 = word (128 * n)`,
  GEN_TAC THEN REWRITE_TAC[word_shl; VAL_WORD; DIMINDEX_32; WORD_EQ; CONG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[MULT_SYM]);;

(* From the routine's entry to its return, over the message as one region:
   the prologue saves d8-d15, which the AAPCS keeps, below the stack
   pointer, and the epilogue restores them. *)
let SHA512_NEON_SUBROUTINE_D_GOAL =
  let hn = "sha512_hash_blocks m " ^ sha512_init_list ^ " n" in
  parse_term (Printf.sprintf
 "!state data n D m h0 h1 h2 h3 h4 h5 h6 h7 pc stackpointer returnaddress.
   0 < n /\\ 128 * n < 2 EXP 32 /\\ aligned 8 (word pc:int32) /\\
   aarch32_nowrap (word pc:int32) 0x186c /\\ aarch32_nowrap data (128 * n) /\\
   aarch32_nowrap state 64 /\\ aligned 4 state /\\
   nonoverlapping (word pc,0x186c) (state,64) /\\
   nonoverlapping (data,128 * n) (state,64) /\\
   sha512_armv4_input D n m /\\
   aarch32_bx_target returnaddress /\\ aligned 4 stackpointer /\\
   aarch32_nowrap (word_sub stackpointer (word 64)) 64 /\\
   nonoverlapping (word_sub stackpointer (word 64),64) (word pc,0x186c) /\\
   nonoverlapping (word_sub stackpointer (word 64),64) (state,64) /\\
   nonoverlapping (word_sub stackpointer (word 64),64) (data,128 * n)
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
         read PC s = word (pc + 0x740) /\\
         read SP s = stackpointer /\\ read LR s = returnaddress /\\
         C_ARGUMENTS [state; data; word n] s /\\
         read (memory :> bytes(data,128 * n)) s = D /\\ %s)
    (\\s. read PC s = returnaddress /\\ %s)
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(state,64);
                memory :> bytes(word_sub stackpointer (word 64),64)])"
  sha512_plain_state_facts (sha512_state_facts_s "state" hn));;

let SHA512_NEON_SUBROUTINE_D = prove
 (SHA512_NEON_SUBROUTINE_D_GOAL,
  REWRITE_TAC[fst SHA512_ARMV4_EXEC] THEN
  AARCH32_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(4,2)
    ~qreglist:`[Q4; Q5; Q6; Q7]`
    ~core_precondition_tac:(REWRITE_TAC[SHA512_ARMV4_SHL7])
    SHA512_ARMV4_EXEC
    (REWRITE_RULE[fst SHA512_ARMV4_EXEC] SHA512_NEON_CORE)
    `[]:((aarch32state,int32)component)list` 64);;

(* The routine, over its blocks' words as memory holds them. *)
let SHA512_BLOCK_DATA_ORDER_NEON_GOAL =
  let hn = "sha512_hash_blocks m " ^ sha512_init_list ^ " n" in
  parse_term (Printf.sprintf
 "!state data n h0 h1 h2 h3 h4 h5 h6 h7 m pc stackpointer returnaddress.
   0 < n /\\ 128 * n < 2 EXP 32 /\\ aligned 8 (word pc:int32) /\\
   aarch32_nowrap (word pc:int32) 0x186c /\\ aarch32_nowrap data (128 * n) /\\
   aarch32_nowrap state 64 /\\ aligned 4 state /\\
   nonoverlapping (word pc,0x186c) (state,64) /\\
   nonoverlapping (data,128 * n) (state,64) /\\
   aarch32_bx_target returnaddress /\\ aligned 4 stackpointer /\\
   aarch32_nowrap (word_sub stackpointer (word 64)) 64 /\\
   nonoverlapping (word_sub stackpointer (word 64),64) (word pc,0x186c) /\\
   nonoverlapping (word_sub stackpointer (word 64),64) (state,64) /\\
   nonoverlapping (word_sub stackpointer (word 64),64) (data,128 * n)
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
         read PC s = word (pc + 0x740) /\\
         read SP s = stackpointer /\\ read LR s = returnaddress /\\
         C_ARGUMENTS [state; data; word n] s /\\ %s /\\
         (!i j. i < n /\\ j < 16
                ==> read (memory :> bytes64
                           (word_add data (word (128 * i + 8 * j)))) s =
                    word_bytereverse (EL j (m i))))
    (\\s. read PC s = returnaddress /\\
         let h' = %s in %s)
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(state,64);
                memory :> bytes(word_sub stackpointer (word 64),64)])"
  sha512_plain_state_facts hn (sha512_state_facts_s "state" "h'"));;

(* The region's words are the blocks' byte-swapped message words. *)
let SHA512_ARMV4_INPUT = prove
 (`!(s:aarch32state) data n m.
     (!i j. i < n /\ j < 16
            ==> read (memory :> bytes64 (word_add data (word (128 * i + 8 * j)))) s =
                word_bytereverse (EL j (m i)))
     ==> sha512_armv4_input (read (memory :> bytes(data,128 * n)) s) n m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sha512_armv4_input] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`s:aarch32state`; `data:int32`; `128 * n`;
                `read (memory :> bytes(data,128 * n)) s`; `128 * i + 8 * j`]
               SHA512_ARMV4_DATA_WORD) THEN
  ANTS_TAC THENL [REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * (128 * i + 8 * j) = 64 * (16 * i + j)`]);;

(* The routine's theorem from the region's, with the region's value at entry. *)
let SHA512_ARMV4_FROM_REGION_TAC dth =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:aarch32state` THEN STRIP_TAC THEN
  MP_TAC(SPEC `read (memory :> bytes(data,128 * n)) (s:aarch32state)`
           (ISPECL [`state:int32`; `data:int32`; `n:num`] dth)) THEN
  DISCH_THEN(MP_TAC o SPECL [`m:num->int64 list`; `h0:int64`; `h1:int64`; `h2:int64`;
                             `h3:int64`; `h4:int64`; `h5:int64`; `h6:int64`; `h7:int64`;
                             `pc:num`; `stackpointer:int32`; `returnaddress:int32`]) THEN
  ASM_SIMP_TAC[SHA512_ARMV4_INPUT] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:aarch32state`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[];;

let SHA512_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT = prove
 (SHA512_BLOCK_DATA_ORDER_NEON_GOAL,
  SHA512_ARMV4_FROM_REGION_TAC SHA512_NEON_SUBROUTINE_D);;

(* The 80 integer rounds move SP from sp + 640 down to sp. The first
   schedule store at sp + 704 ends at the top of the 712-byte work area. *)
let SHA512_SCALAR_ADDR_CONV =
  DEPTH_CONV (CHANGED_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THENC
  REWRITE_CONV[WORD_ADD_0];;

let sha512_scalar_normalize th =
  CONV_RULE SHA512_SCALAR_ADDR_CONV
    (REWRITE_RULE (sha512_shift_rules @ [CONJUNCT1 sha512_compress_rounds; SOME_FLAGS]) th);;

let sha512_scalar_constants =
  let split = el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT) in
  map (DISCH_ALL o sha512_scalar_normalize o REWRITE_RULE[split]) (CONJUNCTS(UNDISCH SHA512_K_LOADS));;

let SHA512_SCALAR_APPLY_TAC th name =
  let th = sha512_scalar_normalize th in
  MP_TAC th THEN (if is_imp(concl th) then ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [W(fun (asl,_) -> CONV_TAC (AARCH32_NOWRAP_CONV [] (map snd asl) ALL_CONV));
           NONOVERLAPPING_TAC] THEN NO_TAC;
    ALL_TAC] else ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC SHA512_ARMV4_EXEC name;;

let sha512_scalar_even_constants =
  let first = ASSUME `word_and (word pc:int32) (word 1) = word 0` in
  let rec advance n th = if n = 80 then [] else
    th :: advance (n+1) (CONV_RULE SHA512_SCALAR_ADDR_CONV (CONJUNCT1(MATCH_MP SHA512_SCALAR_TAG th))) in
  advance 0 first;;

let SHA512_SCALAR_ROUND_TAC t =
  let state n = "s" ^ string_of_int n in
  let cursor t = sha512_at `sp:int32` (8 * (80 - t)) in
  let kptr = sha512_at `word pc:int32` (8 * t) in
  let data = sha512_at `data:int32` (8 * min t 16) in
  let schedule t = mk_comb(`sha512_msg_schedule w`,mk_small_numeral t) in
  let marker = el t sha512_scalar_even_constants in
  let branch, args = match t with
    | 15 -> SHA512_SCALAR_MESSAGE_TO_SCHEDULE, [cursor (t+1); schedule (t-14)]
    | 79 -> SHA512_SCALAR_SCHEDULE_TO_FEED_FORWARD, [cursor 80]
    | t when t < 15 -> SHA512_SCALAR_MESSAGE_BACK, []
    | _ -> SHA512_SCALAR_SCHEDULE_BACK, [cursor (t+1); schedule (t-14)] in
  let round = INST [cursor t,`sp:int32`; data,`data:int32`; kptr,`kptr:int32`]
                   (sha512_scalar_fips_round t) in
  let si = mk_var(state(2*t),`:aarch32state`) in
  MP_TAC(INST [si,`s:aarch32state`] (el t sha512_scalar_constants)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SHA512_SCALAR_APPLY_TAC round (state(2*t+1)) THEN
  SHA512_SCALAR_APPLY_TAC (REWRITE_RULE[marker] (SPECL ([`pc:num`;kptr] @ args) branch))
    (state(2*t+2));;


(* At a cut between rounds only the last sixteen schedule words remain live.
   W[t-j] is j cursor movements above the slot where the next round stores
   W[t]. The branch into a schedule round also loads W[t-15] into R9:R10. *)
let sha512_scalar_loop_state t =
  let schedule j = Printf.sprintf "sha512_msg_schedule w %d" j in
  let state = Printf.sprintf "sha512_compress_rounds w hh %d" t in
  let cursor = Printf.sprintf "word_add sp (word %d)" (8*(80-t)) in
  let saved = if t = 80 then [] else map (fun j -> 64 + 8*j, schedule (t-j)) (1--(min t 16)) in
  let input = map (fun j -> 8*j, "word_bytereverse (" ^ schedule j ^ ")") (t--15) in
  let facts =
    [(if t = 80 then
        "read LR s = word_add (word_or (word_add (word pc) (word 632)) (word 1)) (word 8)"
      else Printf.sprintf "read LR s = word_add (word pc) (word %d)" (8*t));
     "read SP s = " ^ cursor;
     Printf.sprintf "read R1 s = word_add data (word %d)" (8*(min t 16));
     sha512_scalar_regs sha512_scalar_state_regs state "s";
     sha512_scalar_memory cursor (sha512_scalar_state_slots state @ saved) "s"] @
    (if input = [] then [] else [sha512_scalar_memory "data" input "s"]) @
    (if t < 16 || t = 80 then [] else ["read R9 s = " ^ sha512_scalar_half 0 (schedule (t-15));
                             "read R10 s = " ^ sha512_scalar_half 32 (schedule (t-15))]) in
  String.concat " /\\ " facts;;


let SHA512_SCALAR_ROUNDS_GOAL = parse_term(Printf.sprintf
  "!pc sp data w hh. aarch32_nowrap (word pc:int32) 0x186c /\\
   word_and (word pc:int32) (word 1) = word 0 /\\
   aarch32_nowrap sp 712 /\\ aarch32_nowrap data 128 /\\
   nonoverlapping (word pc,0x186c) (sp,712) /\\ nonoverlapping (data,128) (sp,712)
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\ read PC s = word (pc + 0x300) /\\ %s)
    (\\s. read PC s = word (pc + 0x628) /\\ %s)
    (MAYCHANGE [PC; SP; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,712)] ,, MAYCHANGE [events])"
  (sha512_scalar_loop_state 0) (sha512_scalar_loop_state 80));;

(* Prove the invariant anew at every branch so that the symbolic state
   retains only the live schedule window and a single block frame. *)
let SHA512_SCALAR_ROUNDS = prove
 (SHA512_SCALAR_ROUNDS_GOAL,
  REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let rec rounds t =
    let body =
      CONV_TAC SHA512_SCALAR_ADDR_CONV THEN
      REWRITE_TAC (sha512_shift_rules @ [CONJUNCT1 sha512_compress_rounds]) THEN
      ENSURES_INIT_TAC ("s" ^ string_of_int (2*t)) THEN SHA512_SCALAR_ROUND_TAC t THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
    if t = 79 then body else
    ENSURES_SEQUENCE_TAC (if t+1 < 16 then `pc + 0x300` else `pc + 0x45c`)
      (parse_term("\\s. " ^ sha512_scalar_loop_state (t+1))) THEN
    CONJ_TAC THENL [body; rounds (t+1)] in
  rounds 0);;

(* The first six loads read the e, g and h carried across a block boundary;
   the block loop starts at the four stores that spill g and h. *)
let sha512_scalar_live = [7,4,0; 8,4,32; 9,6,0; 10,6,32; 11,7,0; 12,7,32];;

let sha512_scalar_block_head i h =
  Printf.sprintf
   "read SP s = word_add sp (word 640) /\\ read R0 s = state /\\
    read R1 s = word_add data (word (128 * (%s))) /\\
    read R2 s = word_add data (word (128 * n)) /\\ read LR s = word pc /\\
    read (memory :> bytes(data,128 * n)) s = D /\\ %s /\\ %s"
    i (sha512_state_facts_s "state" h) (sha512_scalar_regs sha512_scalar_live h "s");;

let sha512_scalar_regions =
  "128 * n < 2 EXP 32 /\\ word_and (word pc:int32) (word 1) = word 0 /\\
   aarch32_nowrap (word pc:int32) 0x186c /\\ aarch32_nowrap data (128 * n) /\\
   aarch32_nowrap state 64 /\\ aarch32_nowrap sp 712 /\\
   nonoverlapping (word pc,0x186c) (state,64) /\\
   nonoverlapping (data,128 * n) (state,64) /\\
   nonoverlapping (word pc,0x186c) (sp,712) /\\
   nonoverlapping (data,128 * n) (sp,712) /\\
   nonoverlapping (state,64) (sp,712) /\\ sha512_armv4_input D n m";;

let sha512_scalar_block_frame =
  "MAYCHANGE [PC; SP; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
   MAYCHANGE SOME_FLAGS ,,
   MAYCHANGE [memory :> bytes(sp,712); memory :> bytes(state,64)] ,, MAYCHANGE [events]";;

let SHA512_SCALAR_BLOCK_GOAL = parse_term(Printf.sprintf
  "!pc sp state data n D m hh i. i < n /\\ %s
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
         read PC s = word (pc + 0x2a8) /\\ %s)
    (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
         read PC s = word (pc + 0x728) /\\ (%s) /\\ (read ZF s <=> i + 1 = n))
    (%s)"
   sha512_scalar_regions (sha512_scalar_block_head "i" "sha512_hash_blocks m hh i")
   (sha512_scalar_block_head "i+1" "sha512_hash_blocks m hh (i+1)") sha512_scalar_block_frame);;

let SHA512_SCALAR_BLOCK = prove
 (SHA512_SCALAR_BLOCK_GOAL,
  REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC; CONJUNCT2 sha512_hash_blocks;
              el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] THEN
  CONV_TAC SHA512_SCALAR_ADDR_CONV THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add data (word (128*i)):int32) 128` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `128*n` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_add data (word (128*i)):int32,128) (sp,712)`
    ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add data (word (128 * (i + 1))):int32 =
                word_add (word_add data (word (128 * i))) (word 128)`
    SUBST1_TAC THENL [REWRITE_TAC[LEFT_ADD_DISTRIB; WORD_ADD; GSYM WORD_ADD_ASSOC] THEN
                      CONV_TAC WORD_RULE; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(INST [`s0:aarch32state`,`s:aarch32state`] SHA512_ARMV4_BLOCK_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `blk = word_add data (word (128 * i)):int32` THEN
  ABBREV_TAC `h = sha512_hash_blocks m hh i` THEN
  ABBREV_TAC `w = (m:num->int64 list) i` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONV_RULE SHA512_SCALAR_ADDR_CONV o
    REWRITE_RULE[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] o
    REWRITE_RULE(map GSYM sha512_schedule_first)) THEN
  AARCH32_STEPS_TAC SHA512_ARMV4_EXEC (1--22) THEN
  SHA512_SCALAR_APPLY_TAC
    (SPECL [`pc:num`; `sp:int32`; `blk:int32`; `w:int64 list`; `h:int64 list`]
      SHA512_SCALAR_ROUNDS) "s23" THEN
  let kptr = `word_add (word_or (word_add (word pc) (word 632)) (word 1)) (word 8):int32` in
  let untag = last(CONJUNCTS(MATCH_MP SHA512_SCALAR_TAG (el 79 sha512_scalar_even_constants))) in
  SHA512_SCALAR_APPLY_TAC
    (REWRITE_RULE[untag] (SPECL [`pc:num`; `sp:int32`; `state:int32`; kptr; `sha512_compress_rounds w h 80`;
            `h:int64 list`] SHA512_SCALAR_FEED_FORWARD_CORRECT)) "s24" THEN
  AARCH32_STEPS_TAC SHA512_ARMV4_EXEC (25--27) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "blk" THEN ASM_SIMP_TAC[SHA512_NEON_ZF] THEN
  REWRITE_TAC (sha512_shift_rules @ (map GSYM sha512_feed_forward)) THEN ASM_REWRITE_TAC[]);;

let SHA512_SCALAR_EVEN = prove
 (`!p:int32. aligned 8 p ==> word_and p (word 1) = word 0`,
  GEN_TAC THEN REWRITE_TAC[aligned] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; CONV_RULE NUM_REDUCE_CONV
                (ISPECL [`p:int32`; `1`] VAL_WORD_AND_MASK_WORD)] THEN REWRITE_TAC[GSYM DIVIDES_MOD] THEN
  ASM_MESON_TAC[DIVIDES_TRANS; DIVIDES_CONV `2 divides 8`]);;

(* From the saved-register frame to the end of the last block. *)
let SHA512_SCALAR_CORE_GOAL =
  let hn = "sha512_hash_blocks m " ^ sha512_init_list ^ " n" in
  parse_term(Printf.sprintf
  "!state data n D m h0 h1 h2 h3 h4 h5 h6 h7 pc sp.
   0 < n /\\ %s
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
         read PC s = word (pc + 0x290) /\\ read SP s = word_add sp (word 640) /\\
         read R0 s = state /\\ read R1 s = data /\\
         read R2 s = word_add data (word (128 * n)) /\\ read LR s = word pc /\\
         read (memory :> bytes(data,128*n)) s = D /\\ %s)
    (\\s. read PC s = word (pc + 0x72c) /\\ read SP s = word_add sp (word 640) /\\ %s)
    (%s)"
    (String.concat " /\\ " [
       "128 * n < 2 EXP 32"; "aligned 8 (word pc:int32)";
       "aarch32_nowrap (word pc:int32) 0x186c"; "aarch32_nowrap data (128*n)";
       "aarch32_nowrap state 64"; "aarch32_nowrap sp 752";
       "nonoverlapping (word pc,0x186c) (state,64)";
       "nonoverlapping (data,128*n) (state,64)";
       "nonoverlapping (word pc,0x186c) (sp,752)";
       "nonoverlapping (data,128*n) (sp,752)";
       "nonoverlapping (state,64) (sp,752)"; "sha512_armv4_input D n m"])
    sha512_plain_state_facts (sha512_state_facts_s "state" hn)
    sha512_scalar_block_frame);;

let SHA512_SCALAR_CORE = prove
 (SHA512_SCALAR_CORE_GOAL,
  REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let h = "sha512_hash_blocks m " ^ sha512_init_list ^ " i" in
  let inv = parse_term("\\i s. (" ^ sha512_scalar_block_head "i" h ^ ") /\\ (read ZF s <=> i = n)") in
  ENSURES_WHILE_PUP_TAC `n:num` `pc + 0x2a8` `pc + 0x728` inv THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] THEN
    CONV_TAC SHA512_SCALAR_ADDR_CONV THEN ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC SHA512_ARMV4_EXEC (1--6) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; CONJUNCT1 sha512_hash_blocks] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC SHA512_SCALAR_ADDR_CONV THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SOME_FLAGS] SHA512_SCALAR_BLOCK) THEN
    ASM_SIMP_TAC[SHA512_SCALAR_EVEN] THEN REPEAT CONJ_TAC THEN
    FIRST [W(fun (asl,_) -> CONV_TAC(AARCH32_NOWRAP_CONV [] (map snd asl) ALL_CONV));
           NONOVERLAPPING_TAC] THEN NO_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    UNDISCH_TAC `read ZF (s0:aarch32state) <=> (i:num) = n` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    AARCH32_STEPS_TAC SHA512_ARMV4_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC SHA512_ARMV4_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
let SHA512_SCALAR_SUBROUTINE_D_GOAL =
  let hn = "sha512_hash_blocks m " ^ sha512_init_list ^ " n" in
  parse_term (Printf.sprintf
 "!state data n D m h0 h1 h2 h3 h4 h5 h6 h7 pc stackpointer returnaddress.
   0 < n /\\ 128 * n < 2 EXP 32 /\\ aligned 8 (word pc:int32) /\\
   aarch32_nowrap (word pc:int32) 0x186c /\\ aarch32_nowrap data (128 * n) /\\
   aarch32_nowrap state 64 /\\ aligned 4 state /\\
   nonoverlapping (word pc,0x186c) (state,64) /\\
   nonoverlapping (data,128 * n) (state,64) /\\
   sha512_armv4_input D n m /\\
   aarch32_bx_target returnaddress /\\ aligned 4 stackpointer /\\
   aarch32_nowrap (word_sub stackpointer (word 752)) 752 /\\
   nonoverlapping (word_sub stackpointer (word 752),752) (word pc,0x186c) /\\
   nonoverlapping (word_sub stackpointer (word 752),752) (state,64) /\\
   nonoverlapping (word_sub stackpointer (word 752),752) (data,128 * n)
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
         read PC s = word (pc + 0x280) /\\
         read SP s = stackpointer /\\ read LR s = returnaddress /\\
         C_ARGUMENTS [state; data; word n] s /\\
         read (memory :> bytes(data,128 * n)) s = D /\\ %s)
    (\\s. read PC s = returnaddress /\\ %s)
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(state,64);
                memory :> bytes(word_sub stackpointer (word 752),752)])"
  sha512_plain_state_facts (sha512_state_facts_s "state" hn));;

let SHA512_BLOCK_DATA_ORDER_NOHW_GOAL =
  let hn = "sha512_hash_blocks m " ^ sha512_init_list ^ " n" in
  parse_term (Printf.sprintf
 "!state data n h0 h1 h2 h3 h4 h5 h6 h7 m pc stackpointer returnaddress.
   0 < n /\\ 128 * n < 2 EXP 32 /\\ aligned 8 (word pc:int32) /\\
   aarch32_nowrap (word pc:int32) 0x186c /\\ aarch32_nowrap data (128 * n) /\\
   aarch32_nowrap state 64 /\\ aligned 4 state /\\
   nonoverlapping (word pc,0x186c) (state,64) /\\
   nonoverlapping (data,128 * n) (state,64) /\\
   aarch32_bx_target returnaddress /\\ aligned 4 stackpointer /\\
   aarch32_nowrap (word_sub stackpointer (word 752)) 752 /\\
   nonoverlapping (word_sub stackpointer (word 752),752) (word pc,0x186c) /\\
   nonoverlapping (word_sub stackpointer (word 752),752) (state,64) /\\
   nonoverlapping (word_sub stackpointer (word 752),752) (data,128 * n)
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
         read PC s = word (pc + 0x280) /\\
         read SP s = stackpointer /\\ read LR s = returnaddress /\\
         C_ARGUMENTS [state; data; word n] s /\\ %s /\\
         (!i j. i < n /\\ j < 16
                ==> read (memory :> bytes64
                           (word_add data (word (128 * i + 8 * j)))) s =
                    word_bytereverse (EL j (m i))))
    (\\s. read PC s = returnaddress /\\
         let h' = %s in %s)
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(state,64);
                memory :> bytes(word_sub stackpointer (word 752),752)])"
  sha512_plain_state_facts hn (sha512_state_facts_s "state" "h'"));;

let SHA512_SCALAR_SUBROUTINE_D = prove
 (SHA512_SCALAR_SUBROUTINE_D_GOAL,
  REWRITE_TAC[fst SHA512_ARMV4_EXEC] THEN
  AARCH32_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(4,2)
    ~core_precondition_tac:(REWRITE_TAC[SHA512_ARMV4_SHL7] THEN CONV_TAC SHA512_SCALAR_ADDR_CONV)
    SHA512_ARMV4_EXEC (REWRITE_RULE[fst SHA512_ARMV4_EXEC] SHA512_SCALAR_CORE)
    `[R4;R5;R6;R7;R8;R9;R10;R11]` 752);;

let SHA512_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_CORRECT = prove
 (SHA512_BLOCK_DATA_ORDER_NOHW_GOAL,
  SHA512_ARMV4_FROM_REGION_TAC SHA512_SCALAR_SUBROUTINE_D);;

(* ------------------------------------------------------------------------- *)
(* The integer routine's branch and memory-access trace.                     *)
(* ------------------------------------------------------------------------- *)

(* These theorems state no value the routine computes. Each precondition
   gives only public values: the code's address and bytes, the pointers,
   the block count and the return address. The trace delta is chosen after
   them and before any memory contents, so it cannot depend on the message
   or the state words. Each piece states its trace and its bounds as

     ?delta. (!e. ensures aarch32 (\s. P s /\ read events s = e)
                                  (\s. Q s /\ read events s = APPEND delta e) C) /\
             memaccess_inbounds delta reads writes

   and SHA512_TRACE_TRANS chains two that share the regions and frame. *)

let SHA512_TRACE_TRANS = prove
 (`!(P:aarch32state->bool) Q R C rr ww.
     (?d1. (!e. ensures aarch32 (\s. P s /\ read events s = e)
                                (\s. Q s /\ read events s = APPEND d1 e) C) /\
           memaccess_inbounds d1 rr ww) /\
     (?d2. (!e. ensures aarch32 (\s. Q s /\ read events s = e)
                                (\s. R s /\ read events s = APPEND d2 e) C) /\
           memaccess_inbounds d2 rr ww) /\
     C ,, C = C
     ==> ?d. (!e. ensures aarch32 (\s. P s /\ read events s = e)
                                  (\s. R s /\ read events s = APPEND d e) C) /\
             memaccess_inbounds (d:aarch32_uarch_event list) (rr:(int32#num)list) ww`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `d1:aarch32_uarch_event list` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `d2:aarch32_uarch_event list` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  EXISTS_TAC `APPEND d2 d1:aarch32_uarch_event list` THEN
  ASM_REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN GEN_TAC THEN
  MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
  EXISTS_TAC `\s. (Q:aarch32state->bool) s /\ read events s = APPEND d1 e` THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC]);;

(* Every region access in a trace stays inside wider regions. *)
let SHA512_TRACE_WIDEN_TAC =
  W(fun (asl,w) ->
    let d,big_r,big_w = match snd(strip_comb w) with
      | [a;b;c] -> a,b,c | _ -> failwith "SHA512_TRACE_WIDEN_TAC: goal" in
    let is_bound th =
      let c = concl th in
      is_comb c && fst(strip_comb c) = fst(strip_comb w) &&
      hd(snd(strip_comb c)) = d in
    let th = snd(find (fun (_,th) -> is_bound th) asl) in
    let rr,ww = match snd(strip_comb(concl th)) with
      | [_;b;c] -> b,c | _ -> failwith "SHA512_TRACE_WIDEN_TAC: bound" in
    MATCH_MP_TAC (REWRITE_RULE[IMP_IMP]
      (ISPECL [d;rr;big_r;ww;big_w] MEMACCESS_INBOUNDS_CONTAINED)) THEN
    CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC th]) THEN
  REWRITE_TAC[ALL; EX; contained] THEN REPEAT CONJ_TAC THEN
  REPEAT (DISJ1_TAC THEN CONTAINED_ASM_TAC ORELSE DISJ2_TAC ORELSE
          CONTAINED_ASM_TAC) THEN NO_TAC;;

(* Take a piece's trace as the variable d, keeping its ensures as `name`
   and its bound as an assumption. *)
let SHA512_TRACE_TAKE_TAC th name d =
  MP_TAC th THEN
  (if is_imp(concl th) then ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
     FIRST [W(fun (asl,_) -> CONV_TAC (AARCH32_NOWRAP_CONV [] (map snd asl) ALL_CONV));
            NONOVERLAPPING_TAC] THEN NO_TAC;
     ALL_TAC] else ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN d (CONJUNCTS_THEN2 (LABEL_TAC name) ASSUME_TAC));;

(* A piece states that the code stays loaded, so pieces chain. Stepping
   through one takes that from the state it starts in instead, so this
   drops it from the postcondition, and flattens both conditions. *)
let sha512_trace_drop_code =
  let code = `aligned_bytes_loaded (s:aarch32state) pc l` in
  fun th ->
    let th = REWRITE_RULE[GSYM CONJ_ASSOC; SOME_FLAGS] th in
    let q = match snd(strip_comb(concl th)) with
      | [_;_;q;_] -> q | _ -> failwith "sha512_trace_drop_code" in
    let s,body = dest_abs q in
    let keep = filter (fun t -> not (can (term_match [] code) t)) (conjuncts body) in
    let imp = prove(mk_forall(s,mk_imp(body,list_mk_conj keep)), SIMP_TAC[]) in
    MATCH_MP ENSURES_POSTCONDITION_THM (CONJ imp th);;

(* Step through a piece taken by SHA512_TRACE_TAKE_TAC from state `s`. *)
let SHA512_TRACE_USE_TAC name s s' =
  REMOVE_THEN name (MP_TAC o sha512_trace_drop_code o
    SPEC (mk_comb(`read events:aarch32state->aarch32_uarch_event list`,
                  mk_var(s,`:aarch32state`)))) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC SHA512_ARMV4_EXEC s';;

let SHA512_TRACE_ADD_SUB = WORD_RULE `word_sub (word_add (x:int32) y) y = x`;;

let sha512_trace_normalize = CONV_RULE SHA512_SCALAR_ADDR_CONV o REWRITE_RULE[SOME_FLAGS];;

(* A round body, as SHA512_SCALAR_STAGE_TAC steps it, up to its branch. The
   low byte of K[t].lo decides only the predicated ORR into LR. *)
let sha512_trace_stage scheduled =
  let entry,after,kstop,n,flag_step,last =
    if scheduled then 0x45c,0x614,0x17,200,81,110
    else 0x300,0x440,0x94,72,51,80 in
  let input_region =
    if scheduled then ""
    else "aarch32_nowrap data 8 /\\ nonoverlapping (data,8) (sp,72) /\\ " in
  let reads = if scheduled then "[sp,200; kptr,8]" else "[sp,72; data,8; kptr,8]" in
  let goal = parse_term(Printf.sprintf
   "!pc sp data kptr klo.
      aarch32_nowrap (word pc:int32) 0x186c /\\
      aarch32_nowrap sp %d /\\ %saarch32_nowrap kptr 8 /\\
      nonoverlapping (word pc,0x186c) (sp,%d) /\\
      nonoverlapping (kptr,8) (sp,%d)
      ==> ?delta.
       (!e. ensures aarch32
         (\\s. (aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
                read PC s = word (pc + %d) /\\
                read SP s = sp /\\ read R1 s = data /\\ read LR s = kptr /\\
                read (memory :> bytes32 kptr) s = klo) /\\
               read events s = e)
         (\\s. (aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
                read PC s = word (pc + %d) /\\
                read SP s = word_sub sp (word 8) /\\ read R1 s = %s /\\
                read LR s = (if word_and klo (word 255) = word %d
                             then word_or kptr (word 1) else kptr)) /\\
               read events s = APPEND delta e)
         (MAYCHANGE [PC; SP; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes(sp,8); memory :> bytes(word_add sp (word 32),8);
                     memory :> bytes(word_add sp (word 64),8)] ,, MAYCHANGE [events])) /\\
       memaccess_inbounds delta %s [sp,72]"
   n input_region n n entry after
   (if scheduled then "data" else "word_add data (word 8)") kstop reads) in
  prove(goal,
    REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC; WORD_ADD_0] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC (parse_term (Printf.sprintf
      "word_and (klo:int32) (word 255) = word %d" kstop)) THEN
    POP_ASSUM(fun marked ->
      ASM_REWRITE_TAC[marked] THEN META_EXISTS_TAC THEN CONJ_TAC THENL
       [GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
        AARCH32_STEPS_TAC SHA512_ARMV4_EXEC (1--flag_step) THEN
        RULE_ASSUM_TAC (fun th ->
          let c = concl th in
          if is_eq c && can (term_match [] `read ZF (s:aarch32state)`) (lhs c)
          then REWRITE_RULE[VAL_EQ_0; WORD_XOR_EQ_0; marked] th else th) THEN
        AARCH32_STEPS_TAC SHA512_ARMV4_EXEC ((flag_step+1)--last) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        EXISTS_E2_TAC (ref [`pc:num`; `sp:int32`; `data:int32`; `kptr:int32`]);
        DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

let SHA512_SCALAR_MESSAGE_SAFE = sha512_trace_stage false;;
let SHA512_SCALAR_SCHEDULE_SAFE = sha512_trace_stage true;;

(* The four loop branches, as sha512_scalar_branch steps them. A predicated
   load records its address whether or not it runs, so every branch but
   the message loop's back edge reads W[t-15]'s slot. *)
let sha512_trace_branch scheduled last =
  let loads = scheduled <> last in
  let addresses_stack = scheduled || last in
  let target = if scheduled && last then 0x628 else if loads then 0x45c else 0x300 in
  let pointer = if last then "word_or kptr (word 1)" else "kptr" in
  let goal = parse_term(Printf.sprintf
   "!pc kptr sp. word_and (kptr:int32) (word 1) = word 0%s
    ==> ?delta.
     (!e. ensures aarch32
       (\\s. (aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
              read PC s = word (pc + %d) /\\ read SP s = sp /\\ read LR s = %s) /\\
             read events s = e)
       (\\s. (aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
              read PC s = word (pc + %d) /\\ read SP s = sp /\\
              read LR s = word_add (%s) (word 8)) /\\
             read events s = APPEND delta e)
       (MAYCHANGE [PC; LR; R9; R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])) /\\
     memaccess_inbounds delta %s []"
    (if addresses_stack then " /\\ aarch32_nowrap sp 192" else "")
    (if scheduled then 0x614 else 0x440) pointer target
    (if scheduled && last then pointer else "kptr")
    (if addresses_stack then "[word_add sp (word 184),8]" else "[]")) in
  let steps = if scheduled then 5 else if last then 7 else 4 in
  prove(goal,
    REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN META_EXISTS_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
      (let clear = ASSUME `word_and (kptr:int32) (word 1) = word 0` in
       let tag = CONV_RULE WORD_REDUCE_CONV (MATCH_MP SHA512_SCALAR_TAG clear) in
       let rules = VAL_EQ_0 :: clear :: CONJUNCTS tag in
       MAP_EVERY (fun i -> AARCH32_STEPS_TAC SHA512_ARMV4_EXEC [i] THEN
                           RULE_ASSUM_TAC (REWRITE_RULE rules)) (1--steps)) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      EXISTS_E2_TAC (ref [`pc:num`; `sp:int32`; `kptr:int32`]);
      DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let SHA512_SCALAR_MESSAGE_BACK_SAFE = sha512_trace_branch false false;;
let SHA512_SCALAR_MESSAGE_TO_SCHEDULE_SAFE = sha512_trace_branch false true;;
let SHA512_SCALAR_SCHEDULE_BACK_SAFE = sha512_trace_branch true false;;
let SHA512_SCALAR_SCHEDULE_TO_FEED_FORWARD_SAFE = sha512_trace_branch true true;;

(* The feed-forward reads the working words from the frame and adds them to
   the state, which it reads and writes. *)
let SHA512_SCALAR_FEED_FORWARD_SAFE = prove
 (`!pc sp state kptr.
    aarch32_nowrap (word pc:int32) 0x186c /\
    aarch32_nowrap sp 64 /\ aarch32_nowrap state 64 /\
    nonoverlapping (word pc,0x186c) (state,64) /\
    nonoverlapping (sp,64) (state,64)
    ==> ?delta.
     (!e. ensures aarch32
       (\s. (aligned_bytes_loaded s (word pc) sha512_armv4_mc /\
             read PC s = word (pc + 0x628) /\
             read SP s = sp /\ read R0 s = state /\ read LR s = kptr) /\
            read events s = e)
       (\s. (aligned_bytes_loaded s (word pc) sha512_armv4_mc /\
             read PC s = word (pc + 0x71c) /\
             read LR s = word_and kptr (word_not (word 1))) /\
            read events s = APPEND delta e)
       (MAYCHANGE [PC; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(state,64)] ,,
        MAYCHANGE [events])) /\
     memaccess_inbounds delta [sp,64; state,64] [state,64]`,
  REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC; WORD_ADD_0] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN META_EXISTS_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC SHA512_ARMV4_EXEC (1--61) THEN
    ENSURES_FINAL_STATE_TAC THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    EXISTS_E2_TAC (ref [`pc:num`; `sp:int32`; `state:int32`]);
    DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

(* The public state at the head of round t, as sha512_scalar_loop_state
   has it, and after the last branch for t = 80. *)
let sha512_trace_round_state t =
  let at base k = if k = 0 then base else Printf.sprintf "word_add %s (word %d)" base k in
  let lr = if t = 80
    then "word_add (word_or (word_add (word pc) (word 632)) (word 1)) (word 8)"
    else at "(word pc)" (8 * t) in
  Printf.sprintf
   "aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\ read PC s = word (pc + %d) /\\
    read SP s = %s /\\ read R1 s = %s /\\ read LR s = %s"
   (if t < 16 then 0x300 else if t < 80 then 0x45c else 0x628)
   (at "sp" (8 * (80 - t))) (at "data" (8 * min t 16)) lr;;

let sha512_trace_rounds_hyps =
  "aarch32_nowrap (word pc:int32) 0x186c /\\
   word_and (word pc:int32) (word 1) = word 0 /\\
   aarch32_nowrap sp 712 /\\ aarch32_nowrap data 128 /\\
   nonoverlapping (word pc,0x186c) (sp,712) /\\ nonoverlapping (data,128) (sp,712)";;

let sha512_trace_rounds_frame =
  "MAYCHANGE [PC; SP; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
   MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,712)] ,, MAYCHANGE [events]";;

let sha512_trace_rounds_goal t0 t1 = parse_term(Printf.sprintf
  "!pc sp data. %s
   ==> ?delta.
    (!e. ensures aarch32
      (\\s. (%s) /\\ read events s = e)
      (\\s. (%s) /\\ read events s = APPEND delta e)
      (%s)) /\\
    memaccess_inbounds delta [sp,712; data,128; word pc,640] [sp,712]"
  sha512_trace_rounds_hyps (sha512_trace_round_state t0) (sha512_trace_round_state t1)
  sha512_trace_rounds_frame);;

(* K[t].lo, as SHA512_K_LOADS splits it, and whether its low byte is the
   marker that ends a loop. *)
let sha512_trace_klo t =
  subst [mk_small_numeral t,`t:num`] `word_subword (EL t sha512_constants) (0,32):int32`;;

let sha512_trace_k_split =
  let split = el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT) in
  map (REWRITE_RULE[split]) (CONJUNCTS(UNDISCH SHA512_K_LOADS));;

let sha512_trace_flag t kstop =
  (REWRITE_CONV[sha512_constants] THENC DEPTH_CONV EL_CONV THENC WORD_REDUCE_CONV)
  (mk_eq(list_mk_icomb "word_and" [sha512_trace_klo t; `word 255:int32`],
         mk_comb(`word:num->int32`, mk_small_numeral kstop)));;

(* Round t: its body, then its branch. *)
let sha512_trace_round t =
  let cursor = sha512_at `sp:int32` (8 * (80 - t))
  and data = sha512_at `data:int32` (8 * min t 16)
  and kptr = sha512_at `word pc:int32` (8 * t) in
  let stage, kstop = if t < 16 then SHA512_SCALAR_MESSAGE_SAFE, 0x94
                     else SHA512_SCALAR_SCHEDULE_SAFE, 0x17 in
  let stage_th = sha512_trace_normalize (REWRITE_RULE[sha512_trace_flag t kstop; COND_CLAUSES]
    (SPECL [`pc:num`; cursor; data; kptr; sha512_trace_klo t] stage)) in
  let branch = match t with
    | 15 -> SHA512_SCALAR_MESSAGE_TO_SCHEDULE_SAFE
    | 79 -> SHA512_SCALAR_SCHEDULE_TO_FEED_FORWARD_SAFE
    | t when t < 15 -> SHA512_SCALAR_MESSAGE_BACK_SAFE
    | _ -> SHA512_SCALAR_SCHEDULE_BACK_SAFE in
  let branch_th = sha512_trace_normalize
    (REWRITE_RULE[el t sha512_scalar_even_constants]
      (SPECL [`pc:num`; kptr; sha512_at `sp:int32` (8 * (79 - t))] branch)) in
  let k_fact = INST [`s0:aarch32state`,`s:aarch32state`] (el t sha512_trace_k_split) in
  prove(sha512_trace_rounds_goal t (t + 1),
    REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC] THEN CONV_TAC SHA512_SCALAR_ADDR_CONV THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SHA512_TRACE_TAKE_TAC stage_th "stage" `d_stage:aarch32_uarch_event list` THEN
    SHA512_TRACE_TAKE_TAC branch_th "branch" `d_branch:aarch32_uarch_event list` THEN
    EXISTS_TAC `APPEND d_branch d_stage:aarch32_uarch_event list` THEN CONJ_TAC THENL
     [GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
      MP_TAC (DISCH_ALL k_fact) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SHA512_TRACE_USE_TAC "stage" "s0" "s1" THEN
      SHA512_TRACE_USE_TAC "branch" "s1" "s2" THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND_ASSOC];
      REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THEN SHA512_TRACE_WIDEN_TAC]);;

let sha512_trace_rounds = Array.init 80 sha512_trace_round;;

(* Chain the rounds. Every round shares the rounds' frame and regions. *)
let SHA512_SCALAR_ROUNDS_SAFE =
  let frame = parse_term sha512_trace_rounds_frame in
  let idem = prove(mk_eq(list_mk_icomb ",," [frame;frame],frame),
                   REWRITE_TAC[SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC) in
  let round t = UNDISCH (SPECL [`pc:num`; `sp:int32`; `data:int32`] sha512_trace_rounds.(t)) in
  let chain acc th = MATCH_MP SHA512_TRACE_TRANS (CONJ acc (CONJ th idem)) in
  let th = itlist (fun t acc -> chain acc (round t)) (rev (1--79)) (round 0) in
  GENL [`pc:num`; `sp:int32`; `data:int32`] (DISCH (parse_term sha512_trace_rounds_hyps) th);;

(* One block, from the loop's head to its branch, as SHA512_SCALAR_BLOCK
   steps it. *)
let sha512_trace_block_head i =
  Printf.sprintf
   "read SP s = word_add sp (word 640) /\\ read R0 s = state /\\
    read R1 s = word_add data (word (128 * (%s))) /\\
    read R2 s = word_add data (word (128 * n)) /\\ read LR s = word pc" i;;

let sha512_trace_regions =
  "128 * n < 2 EXP 32 /\\ word_and (word pc:int32) (word 1) = word 0 /\\
   aarch32_nowrap (word pc:int32) 0x186c /\\ aarch32_nowrap data (128 * n) /\\
   aarch32_nowrap state 64 /\\ aarch32_nowrap sp 712 /\\
   nonoverlapping (word pc,0x186c) (state,64) /\\
   nonoverlapping (data,128 * n) (state,64) /\\
   nonoverlapping (word pc,0x186c) (sp,712) /\\
   nonoverlapping (data,128 * n) (sp,712) /\\
   nonoverlapping (state,64) (sp,712)";;

let sha512_trace_block_frame =
  "MAYCHANGE [PC; SP; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
   MAYCHANGE SOME_FLAGS ,,
   MAYCHANGE [memory :> bytes(sp,712); memory :> bytes(state,64)] ,, MAYCHANGE [events]";;

let sha512_trace_block_bounds =
  "[word pc,640; data,128 * n; state,64; sp,712] [state,64; sp,712]";;

let SHA512_SCALAR_BLOCK_SAFE = prove
 (parse_term(Printf.sprintf
  "!pc sp state data n i. i < n /\\ %s
   ==> ?delta.
    (!e. ensures aarch32
      (\\s. (aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
             read PC s = word (pc + 0x2a8) /\\ %s) /\\ read events s = e)
      (\\s. (aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
             read PC s = word (pc + 0x728) /\\ %s /\\ (read ZF s <=> i + 1 = n)) /\\
            read events s = APPEND delta e)
      (%s)) /\\
    memaccess_inbounds delta %s"
   sha512_trace_regions (sha512_trace_block_head "i") (sha512_trace_block_head "i + 1")
   sha512_trace_block_frame sha512_trace_block_bounds),
  REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add data (word (128 * i)):int32) 128` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `128 * n` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_add data (word (128 * i)):int32,128) (sp,712)`
    ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add data (word (128 * (i + 1))):int32 =
                word_add (word_add data (word (128 * i))) (word 128)`
    SUBST1_TAC THENL [REWRITE_TAC[LEFT_ADD_DISTRIB; WORD_ADD; GSYM WORD_ADD_ASSOC] THEN
                      CONV_TAC WORD_RULE; ALL_TAC] THEN
  SHA512_TRACE_TAKE_TAC
    (SPECL [`pc:num`; `sp:int32`; `word_add data (word (128 * i)):int32`]
           SHA512_SCALAR_ROUNDS_SAFE) "rounds" `d_rounds:aarch32_uarch_event list` THEN
  (let kptr = `word_add (word_or (word_add (word pc) (word 632)) (word 1)) (word 8):int32` in
   let untag = last(CONJUNCTS(MATCH_MP SHA512_SCALAR_TAG (el 79 sha512_scalar_even_constants))) in
   SHA512_TRACE_TAKE_TAC
     (sha512_trace_normalize (REWRITE_RULE[untag]
        (SPECL [`pc:num`; `sp:int32`; `state:int32`; kptr] SHA512_SCALAR_FEED_FORWARD_SAFE)))
     "ff" `d_ff:aarch32_uarch_event list`) THEN
  META_EXISTS_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC SHA512_ARMV4_EXEC (1--22) THEN
    SHA512_TRACE_USE_TAC "rounds" "s22" "s23" THEN
    SHA512_TRACE_USE_TAC "ff" "s23" "s24" THEN
    AARCH32_STEPS_TAC SHA512_ARMV4_EXEC (25--27) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[SHA512_NEON_ZF; SHA512_TRACE_ADD_SUB] THEN
    EXISTS_E2_TAC (ref [`pc:num`; `sp:int32`; `state:int32`; `data:int32`; `n:num`; `i:num`;
                        `d_rounds:aarch32_uarch_event list`; `d_ff:aarch32_uarch_event list`]);
    MAP_EVERY (fun d ->
      SUBGOAL_THEN (parse_term ("memaccess_inbounds (" ^ d ^ ":aarch32_uarch_event list) " ^
                                sha512_trace_block_bounds)) ASSUME_TAC THENL
       [SHA512_TRACE_WIDEN_TAC; ALL_TAC]) ["d_rounds"; "d_ff"] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

(* The back edge records its target, the loop's head or its exit. *)
let sha512_scalar_block_events = new_definition
 `sha512_scalar_block_events pc n (body:num->aarch32_uarch_event list) i =
    CONS (EventJump (word (pc + 0x728):int32,
                     word (if i + 1 < n then pc + 0x2a8 else pc + 0x72c)))
         (body i)`;;

let SHA512_TRACE_ENUMERATEL = prove
 (`!n (tr:num->aarch32_uarch_event list) (rr:(int32#num)list) ww.
     (!i. i < n ==> memaccess_inbounds (tr i) rr ww)
     ==> memaccess_inbounds (ENUMERATEL n tr) rr ww`,
  INDUCT_TAC THEN REWRITE_TAC[ENUMERATEL; MEMACCESS_INBOUNDS_APPEND] THENL
   [REWRITE_TAC[memaccess_inbounds_def; ALL];
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[LT]]);;

(* The loop over the blocks, from its head to its exit. *)
let SHA512_SCALAR_LOOP_SAFE = prove
 (parse_term(Printf.sprintf
  "!pc sp state data n. 0 < n /\\ %s
   ==> ?delta.
    (!e. ensures aarch32
      (\\s. (aligned_bytes_loaded s (word pc) sha512_armv4_mc /\\
             read PC s = word (pc + 0x2a8) /\\ read SP s = word_add sp (word 640) /\\
             read R0 s = state /\\ read R1 s = data /\\
             read R2 s = word_add data (word (128 * n)) /\\ read LR s = word pc) /\\
            read events s = e)
      (\\s. (read PC s = word (pc + 0x72c) /\\ read SP s = word_add sp (word 640)) /\\
            read events s = APPEND delta e)
      (%s)) /\\
    memaccess_inbounds delta %s"
   sha512_trace_regions sha512_trace_block_frame sha512_trace_block_bounds),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] SHA512_SCALAR_BLOCK_SAFE) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->int32->int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "block")) THEN
  let trace = `sha512_scalar_block_events pc n
                 ((f:num->int32->int32->int32->num->num->aarch32_uarch_event list)
                  pc sp state data n)` in
  let block i =
    USE_THEN "block" (MP_TAC o SPECL [`pc:num`; `sp:int32`; `state:int32`; `data:int32`;
                                      `n:num`; i]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  EXISTS_TAC (list_mk_icomb "ENUMERATEL" [`n:num`;trace]) THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; fst SHA512_ARMV4_EXEC; GSYM CONJ_ASSOC] THEN
    ENSURES_WHILE_UP2_TAC `n:num` `pc + 0x2a8` `pc + 0x72c`
     (vsubst [trace,`tr:num->aarch32_uarch_event list`]
      `\i s. read SP s = word_add sp (word 640) /\ read R0 s = state /\
             read R1 s = word_add data (word (128 * i)) /\
             read R2 s = word_add data (word (128 * n)) /\ read LR s = word pc /\
             read events s = APPEND (ENUMERATEL i tr) e`) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; CONJUNCT1 ENUMERATEL; APPEND] THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      block `i:num` THEN
      DISCH_THEN(MP_TAC o sha512_trace_drop_code o SPEC `read events s0` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC SHA512_ARMV4_EXEC "s1" THEN
      SUBGOAL_THEN `i + 1 = n <=> ~(i + 1 < n)` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      DISJ_CASES_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
        (SPEC `i + 1 < n` EXCLUDED_MIDDLE) THEN
      AARCH32_STEPS_TAC SHA512_ARMV4_EXEC [2] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[ENUMERATEL_ADD1; sha512_scalar_block_events; APPEND; GSYM APPEND_ASSOC];
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SHA512_TRACE_ENUMERATEL THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[sha512_scalar_block_events] THEN
    ONCE_REWRITE_TAC[MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
     [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      block `i:num` THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]);;

(* From the routine's entry to its return. The prologue saves R4-R12 and LR
   in the 40 bytes below SP and reserves 72 more; the epilogue returns
   through the saved LR. Only the code's address, the three arguments, SP
   and the return address determine the trace. *)
let SHA512_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_SAFE =
  REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!state data n pc stackpointer returnaddress.
   0 < n /\ 128 * n < 2 EXP 32 /\ aligned 8 (word pc:int32) /\
   aarch32_nowrap (word pc:int32) 0x186c /\ aarch32_nowrap data (128 * n) /\
   aarch32_nowrap state 64 /\ aligned 4 state /\
   nonoverlapping (word pc,0x186c) (state,64) /\
   nonoverlapping (data,128 * n) (state,64) /\
   aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
   aarch32_nowrap (word_sub stackpointer (word 752)) 752 /\
   nonoverlapping (word_sub stackpointer (word 752),752) (word pc,0x186c) /\
   nonoverlapping (word_sub stackpointer (word 752),752) (state,64) /\
   nonoverlapping (word_sub stackpointer (word 752),752) (data,128 * n)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) sha512_armv4_mc /\
         read PC s = word (pc + 0x280) /\
         read SP s = stackpointer /\ read LR s = returnaddress /\
         C_ARGUMENTS [state; data; word n] s /\ read events s = e)
    (\s. read PC s = returnaddress /\ read events s = APPEND delta e /\
         memaccess_inbounds delta
           [word pc,640; data,128 * n; state,64; word_sub stackpointer (word 752),752]
           [state,64; word_sub stackpointer (word 752),752])
    (\s s'. T)`,
  REWRITE_TAC[C_ARGUMENTS; fst SHA512_ARMV4_EXEC] THEN
  MAP_EVERY X_GEN_TAC [`state:int32`; `data:int32`; `n:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 752 THEN X_GEN_TAC `stk:int32` THEN
  X_GEN_TAC `returnaddress:int32` THEN REWRITE_TAC[SHA512_TRACE_ADD_SUB] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC `word pc:int32` SHA512_SCALAR_EVEN) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SHA512_TRACE_TAKE_TAC
    (SPECL [`pc:num`; `stk:int32`; `state:int32`; `data:int32`; `n:num`] SHA512_SCALAR_LOOP_SAFE)
    "loop" `d_loop:aarch32_uarch_event list` THEN
  META_EXISTS_TAC THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC SHA512_ARMV4_EXEC [1] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SHA512_ARMV4_SHL7]) THEN
  AARCH32_STEPS_TAC SHA512_ARMV4_EXEC (2--10) THEN
  RULE_ASSUM_TAC(CONV_RULE SHA512_SCALAR_ADDR_CONV) THEN
  SHA512_TRACE_USE_TAC "loop" "s10" "s11" THEN
  AARCH32_STEPS_TAC SHA512_ARMV4_EXEC (12--13) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_E2_TAC (ref [`pc:num`; `stk:int32`; `state:int32`; `data:int32`; `n:num`;
                        `returnaddress:int32`; `d_loop:aarch32_uarch_event list`]);
    SUBGOAL_THEN
     `memaccess_inbounds (d_loop:aarch32_uarch_event list)
        [word pc,640; data,128 * n; state,64; stk,752] [state,64; stk,752]`
     ASSUME_TAC THENL [SHA512_TRACE_WIDEN_TAC; ALL_TAC] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
