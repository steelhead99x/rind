(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* aws-lc's vpaes_ctr32_encrypt_blocks, as rind's build emits it.            *)
(* ========================================================================= *)

(* The A32 routine `vpaes_ctr32_encrypt_blocks` in rind's
   low::arm::vpaes_armv7, which armv7 runs for AES-CTR without the crypto
   extension on the blocks bsaes leaves: each counter block through
   _vpaes_encrypt_core, whose theorem vpaes_encrypt.ml proves, xored into the
   block in place. *)

needs "armv7/vpaes_encrypt.ml";;
needs "armv7/aes_ctr32_spec.ml";;

(* admin/prove writes the code's bytes, from _vpaes_consts through the end
   of vpaes_ctr32_encrypt_blocks, as rind's release build for
   armv7-unknown-linux-gnueabihf emits them, to armv7/vpaes_ctr32.bin, with
   each bl resolved as the linker does, and the definition fails unless they
   are these. Their first 0x320 bytes are vpaes_encrypt.ml's, whose
   _vpaes_preheat and _vpaes_encrypt_core this routine calls. *)
let vpaes_ctr32_mc = define_assert_word_list "vpaes_ctr32_mc"
  (term_of_bytes (load_file "armv7/vpaes_ctr32.bin"))
[
  0x00030201; (* mc_forward *)
  0x04070605; (* data *)
  0x080b0a09; (* data *)
  0x0c0f0e0d; (* data *)
  0x04070605; (* data *)
  0x080b0a09; (* data *)
  0x0c0f0e0d; (* data *)
  0x00030201; (* data *)
  0x080b0a09; (* data *)
  0x0c0f0e0d; (* data *)
  0x00030201; (* data *)
  0x04070605; (* data *)
  0x0c0f0e0d; (* data *)
  0x00030201; (* data *)
  0x04070605; (* data *)
  0x080b0a09; (* data *)
  0x02010003; (* mc_backward *)
  0x06050407; (* data *)
  0x0a09080b; (* data *)
  0x0e0d0c0f; (* data *)
  0x0e0d0c0f; (* data *)
  0x02010003; (* data *)
  0x06050407; (* data *)
  0x0a09080b; (* data *)
  0x0a09080b; (* data *)
  0x0e0d0c0f; (* data *)
  0x02010003; (* data *)
  0x06050407; (* data *)
  0x06050407; (* data *)
  0x0a09080b; (* data *)
  0x0e0d0c0f; (* data *)
  0x02010003; (* data *)
  0x03020100; (* sr *)
  0x07060504; (* data *)
  0x0b0a0908; (* data *)
  0x0f0e0d0c; (* data *)
  0x0f0a0500; (* data *)
  0x030e0904; (* data *)
  0x07020d08; (* data *)
  0x0b06010c; (* data *)
  0x0b020900; (* data *)
  0x0f060d04; (* data *)
  0x030a0108; (* data *)
  0x070e050c; (* data *)
  0x070a0d00; (* data *)
  0x0b0e0104; (* data *)
  0x0f020508; (* data *)
  0x0306090c; (* data *)
  0x0d080180; (* inv, inva *)
  0x0e05060f; (* data *)
  0x0a0b0c02; (* data *)
  0x04070309; (* data *)
  0x0f0b0780; (* data *)
  0x01040a06; (* data *)
  0x02050809; (* data *)
  0x030d0e0c; (* data *)
  0x5a2a7000; (* ipt *)
  0xc2b2e898; (* data *)
  0x52227808; (* data *)
  0xcabae090; (* data *)
  0x317c4d00; (* data *)
  0x4c01307d; (* data *)
  0xb0fdcc81; (* data *)
  0xcd80b1fc; (* data *)
  0x6fbdc700; (* sbo *)
  0xd0d26d17; (* data *)
  0xc502a878; (* data *)
  0x15aabf7a; (* data *)
  0x5fbb6a00; (* data *)
  0xcfe474a5; (* data *)
  0x412b35fa; (* data *)
  0x8e1e90d1; (* data *)
  0xfae22300; (* sb1 *)
  0x3618d415; (* data *)
  0x0d2ed9ef; (* data *)
  0x3bf7ccc1; (* data *)
  0xcb503e00; (* data *)
  0xb19be18f; (* data *)
  0x142af544; (* data *)
  0xa5df7a6e; (* data *)
  0x0ae12900; (* sb2 *)
  0x69eb8840; (* data *)
  0xab82234a; (* data *)
  0xc2a163c8; (* data *)
  0x0b712400; (* data *)
  0xe27a93c6; (* data *)
  0xbc982fcd; (* data *)
  0x5eb7e955; (* data *)
  0x74636556; (* the credit string *)
  0x5020726f; (* data *)
  0x756d7265; (* data *)
  0x69746174; (* data *)
  0x41206e6f; (* data *)
  0x66205345; (* data *)
  0x4120726f; (* data *)
  0x37764d52; (* data *)
  0x4f454e20; (* data *)
  0x4d202c4e; (* data *)
  0x20656b69; (* data *)
  0x626d6148; (* data *)
  0x20677275; (* data *)
  0x61745328; (* data *)
  0x726f666e; (* data *)
  0x6e552064; (* data *)
  0x72657669; (* data *)
  0x79746973; (* data *)
  0x00000029; (* data *)
  0xe320f000; (* nop *)
  0xe24fa0f8; (* sub r10, pc, #248 *)
  0xf2c02e5f; (* vmov.i8 q9, #0xf *)
  0xf46a42cd; (* vld1.64 {d20, d21, d22, d23}, [r10]! *)
  0xe28aa040; (* add r10, r10, #64 *)
  0xf46a82cd; (* vld1.64 {d24, d25, d26, d27}, [r10]! *)
  0xf46ac2cf; (* vld1.64 {d28, d29, d30, d31}, [r10] *)
  0xe12fff1e; (* bx lr *)
  0xe320f000; (* nop *)
  0xe1a09002; (* mov r9, r2 *)
  0xe59280f0; (* ldr r8, [r2, #0xf0] *)
  0xe24fbc01; (* sub r11, pc, #256 *)
  0xf42b42cf; (* vld1.64 {d4, d5, d6, d7}, [r11] *)
  0xe24fbf76; (* sub r11, pc, #472 *)
  0xf429aacd; (* vld1.64 {d10, d11}, [r9]! *)
  0xf2002172; (* vand q1, q0, q9 *)
  0xf38c0050; (* vshr.u8 q0, q0, #0x4 *)
  0xf3b42902; (* vtbl.8 d2, {d4, d5}, d2 *)
  0xf3b43903; (* vtbl.8 d3, {d4, d5}, d3 *)
  0xf3b64900; (* vtbl.8 d4, {d6, d7}, d0 *)
  0xf3b65901; (* vtbl.8 d5, {d6, d7}, d1 *)
  0xf302015a; (* veor q0, q1, q5 *)
  0xf3000154; (* veor q0, q0, q2 *)
  0xe1180008; (* tst r8, r8 *)
  0xea000018; (* b 0x274 *)
  0xe28ba040; (* add r10, r11, #64 *)
  0xf3ba8984; (* vtbl.8 d8, {d26, d27}, d4 *)
  0xf3ba9985; (* vtbl.8 d9, {d26, d27}, d5 *)
  0xf42b2acd; (* vld1.64 {d2, d3}, [r11]! *)
  0xf3b80986; (* vtbl.8 d0, {d24, d25}, d6 *)
  0xf3b81987; (* vtbl.8 d1, {d24, d25}, d7 *)
  0xf308815a; (* veor q4, q4, q5 *)
  0xf3bea984; (* vtbl.8 d10, {d30, d31}, d4 *)
  0xf3beb985; (* vtbl.8 d11, {d30, d31}, d5 *)
  0xf3000158; (* veor q0, q0, q4 *)
  0xf3bc4986; (* vtbl.8 d4, {d28, d29}, d6 *)
  0xf3bc5987; (* vtbl.8 d5, {d28, d29}, d7 *)
  0xf42a8acf; (* vld1.64 {d8, d9}, [r10] *)
  0xf3b06902; (* vtbl.8 d6, {d0, d1}, d2 *)
  0xf3b07903; (* vtbl.8 d7, {d0, d1}, d3 *)
  0xf304415a; (* veor q2, q2, q5 *)
  0xf3b0a908; (* vtbl.8 d10, {d0, d1}, d8 *)
  0xf3b0b909; (* vtbl.8 d11, {d0, d1}, d9 *)
  0xf3066154; (* veor q3, q3, q2 *)
  0xf3b68902; (* vtbl.8 d8, {d6, d7}, d2 *)
  0xf3b69903; (* vtbl.8 d9, {d6, d7}, d3 *)
  0xf30a0156; (* veor q0, q5, q3 *)
  0xe3cbb040; (* bic r11, r11, #64 *)
  0xf3000158; (* veor q0, q0, q4 *)
  0xe2588001; (* subs r8, r8, #1 *)
  0xf2002172; (* vand q1, q0, q9 *)
  0xf38c0050; (* vshr.u8 q0, q0, #0x4 *)
  0xf3b6a982; (* vtbl.8 d10, {d22, d23}, d2 *)
  0xf3b6b983; (* vtbl.8 d11, {d22, d23}, d3 *)
  0xf3022150; (* veor q1, q1, q0 *)
  0xf3b46980; (* vtbl.8 d6, {d20, d21}, d0 *)
  0xf3b47981; (* vtbl.8 d7, {d20, d21}, d1 *)
  0xf3b48982; (* vtbl.8 d8, {d20, d21}, d2 *)
  0xf3b49983; (* vtbl.8 d9, {d20, d21}, d3 *)
  0xf306615a; (* veor q3, q3, q5 *)
  0xf308815a; (* veor q4, q4, q5 *)
  0xf3b44986; (* vtbl.8 d4, {d20, d21}, d6 *)
  0xf3b45987; (* vtbl.8 d5, {d20, d21}, d7 *)
  0xf3b46988; (* vtbl.8 d6, {d20, d21}, d8 *)
  0xf3b47989; (* vtbl.8 d7, {d20, d21}, d9 *)
  0xf3044152; (* veor q2, q2, q1 *)
  0xf3066150; (* veor q3, q3, q0 *)
  0xf429aacd; (* vld1.64 {d10, d11}, [r9]! *)
  0x1affffd3; (* bne 0x210 *)
  0xe28ba080; (* add r10, r11, #128 *)
  0xe24fbf73; (* sub r11, pc, #460 *)
  0xf42b2acd; (* vld1.64 {d2, d3}, [r11]! *)
  0xf42b0acf; (* vld1.64 {d0, d1}, [r11] *)
  0xf3b28904; (* vtbl.8 d8, {d2, d3}, d4 *)
  0xf3b29905; (* vtbl.8 d9, {d2, d3}, d5 *)
  0xf42a2acf; (* vld1.64 {d2, d3}, [r10] *)
  0xf3b04906; (* vtbl.8 d4, {d0, d1}, d6 *)
  0xf3b05907; (* vtbl.8 d5, {d0, d1}, d7 *)
  0xf308815a; (* veor q4, q4, q5 *)
  0xf3044158; (* veor q2, q2, q4 *)
  0xf3b40902; (* vtbl.8 d0, {d4, d5}, d2 *)
  0xf3b41903; (* vtbl.8 d1, {d4, d5}, d3 *)
  0xe12fff1e; (* bx lr *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe92d4f80; (* push {r7, r8, r9, r10, r11, lr} *)
  0xed2d8b08; (* vpush {d8, d9, d10, d11} *)
  0xf4200acf; (* vld1.64 {d0, d1}, [r0] *)
  0xebffffa7; (* bl 0x1b0 *)
  0xebffffae; (* bl 0x1d0 *)
  0xf4010acf; (* vst1.64 {d0, d1}, [r1] *)
  0xecbd8b08; (* vpop {d8, d9, d10, d11} *)
  0xe8bd8f80; (* pop {r7, r8, r9, r10, r11, pc} *)
  0x0b545f00; (* data *)
  0x0f505b04; (* data *)
  0x114e451a; (* data *)
  0x154a411e; (* data *)
  0x60056500; (* data *)
  0x86e383e6; (* data *)
  0xf491f194; (* data *)
  0x12771772; (* data *)
  0x7ef94000; (* data *)
  0x1387ea53; (* data *)
  0xd4943e2d; (* data *)
  0xc7aa6db9; (* data *)
  0x93441d00; (* data *)
  0x12d7560f; (* data *)
  0xd8c58e9c; (* data *)
  0xca4b8159; (* data *)
  0x9a86d600; (* data *)
  0x851c0353; (* data *)
  0x4f994cc9; (* data *)
  0xcad51f50; (* data *)
  0xecd74900; (* data *)
  0xc03b1789; (* data *)
  0xb2fba565; (* data *)
  0x725e2c9e; (* data *)
  0xe6b1a200; (* data *)
  0x7d57ccdf; (* data *)
  0x882a4439; (* data *)
  0xf56e9b13; (* data *)
  0x24c6cb00; (* data *)
  0x3ce2faf7; (* data *)
  0x15deefd3; (* data *)
  0x2931180d; (* data *)
  0x96b44200; (* data *)
  0xd0226492; (* data *)
  0xb0f2d404; (* data *)
  0x602646f6; (* data *)
  0xcd596700; (* data *)
  0xc19498a6; (* data *)
  0x3255aa6b; (* data *)
  0xf3ff0c3e; (* data *)
  0x26d4d000; (* data *)
  0x46f29296; (* data *)
  0x64b4f6b0; (* data *)
  0x22426004; (* data *)
  0xffaac100; (* data *)
  0x0c55a6cd; (* data *)
  0x98593e32; (* data *)
  0x9467f36b; (* data *)
  0xe1a09002; (* mov r9, r2 *)
  0xe59280f0; (* ldr r8, [r2, #0xf0] *)
  0xe24f70d0; (* sub r7, pc, #208 *)
  0xf46782cf; (* vld1.64 {d24, d25, d26, d27}, [r7] *)
  0xe1a0b208; (* lsl r11, r8, #4 *)
  0xe22bb030; (* eor r11, r11, #48 *)
  0xe24fad0e; (* sub r10, pc, #896 *)
  0xe20bb030; (* and r11, r11, #48 *)
  0xe08bb00a; (* add r11, r11, r10 *)
  0xe24faff7; (* sub r10, pc, #988 *)
  0xf4298acd; (* vld1.64 {d8, d9}, [r9]! *)
  0xf2002172; (* vand q1, q0, q9 *)
  0xf38c0050; (* vshr.u8 q0, q0, #0x4 *)
  0xf3b84982; (* vtbl.8 d4, {d24, d25}, d2 *)
  0xf3b85983; (* vtbl.8 d5, {d24, d25}, d3 *)
  0xf42aaacf; (* vld1.64 {d10, d11}, [r10] *)
  0xf3ba0980; (* vtbl.8 d0, {d26, d27}, d0 *)
  0xf3ba1981; (* vtbl.8 d1, {d26, d27}, d1 *)
  0xf3044158; (* veor q2, q2, q4 *)
  0xf3000154; (* veor q0, q0, q2 *)
  0xe1180008; (* tst r8, r8 *)
  0xea000026; (* b 0x4d4 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe24fa0e8; (* sub r10, pc, #232 *)
  0xf46a82cd; (* vld1.64 {d24, d25, d26, d27}, [r10]! *)
  0xf46ac2cd; (* vld1.64 {d28, d29, d30, d31}, [r10]! *)
  0xf3b88984; (* vtbl.8 d8, {d24, d25}, d4 *)
  0xf3b89985; (* vtbl.8 d9, {d24, d25}, d5 *)
  0xf3ba2986; (* vtbl.8 d2, {d26, d27}, d6 *)
  0xf3ba3987; (* vtbl.8 d3, {d26, d27}, d7 *)
  0xf3080150; (* veor q0, q4, q0 *)
  0xf3000152; (* veor q0, q0, q1 *)
  0xf46a82cd; (* vld1.64 {d24, d25, d26, d27}, [r10]! *)
  0xf3bc8984; (* vtbl.8 d8, {d28, d29}, d4 *)
  0xf3bc9985; (* vtbl.8 d9, {d28, d29}, d5 *)
  0xf3b0290a; (* vtbl.8 d2, {d0, d1}, d10 *)
  0xf3b0390b; (* vtbl.8 d3, {d0, d1}, d11 *)
  0xf3020158; (* veor q0, q1, q4 *)
  0xf3be2986; (* vtbl.8 d2, {d30, d31}, d6 *)
  0xf3be3987; (* vtbl.8 d3, {d30, d31}, d7 *)
  0xf3000152; (* veor q0, q0, q1 *)
  0xf46ac2cd; (* vld1.64 {d28, d29, d30, d31}, [r10]! *)
  0xf3b88984; (* vtbl.8 d8, {d24, d25}, d4 *)
  0xf3b89985; (* vtbl.8 d9, {d24, d25}, d5 *)
  0xf3b0290a; (* vtbl.8 d2, {d0, d1}, d10 *)
  0xf3b0390b; (* vtbl.8 d3, {d0, d1}, d11 *)
  0xf3020158; (* veor q0, q1, q4 *)
  0xf3ba2986; (* vtbl.8 d2, {d26, d27}, d6 *)
  0xf3ba3987; (* vtbl.8 d3, {d26, d27}, d7 *)
  0xf3000152; (* veor q0, q0, q1 *)
  0xf3bc8984; (* vtbl.8 d8, {d28, d29}, d4 *)
  0xf3bc9985; (* vtbl.8 d9, {d28, d29}, d5 *)
  0xf3b0290a; (* vtbl.8 d2, {d0, d1}, d10 *)
  0xf3b0390b; (* vtbl.8 d3, {d0, d1}, d11 *)
  0xf3020158; (* veor q0, q1, q4 *)
  0xf3be2986; (* vtbl.8 d2, {d30, d31}, d6 *)
  0xf3be3987; (* vtbl.8 d3, {d30, d31}, d7 *)
  0xf2baac4a; (* vext.32 q5, q5, q5, #0x3 *)
  0xf3000152; (* veor q0, q0, q1 *)
  0xe2588001; (* subs r8, r8, #1 *)
  0xf2002172; (* vand q1, q0, q9 *)
  0xf38c0050; (* vshr.u8 q0, q0, #0x4 *)
  0xf3b64982; (* vtbl.8 d4, {d22, d23}, d2 *)
  0xf3b65983; (* vtbl.8 d5, {d22, d23}, d3 *)
  0xf3022150; (* veor q1, q1, q0 *)
  0xf3b46980; (* vtbl.8 d6, {d20, d21}, d0 *)
  0xf3b47981; (* vtbl.8 d7, {d20, d21}, d1 *)
  0xf3b48982; (* vtbl.8 d8, {d20, d21}, d2 *)
  0xf3b49983; (* vtbl.8 d9, {d20, d21}, d3 *)
  0xf3066154; (* veor q3, q3, q2 *)
  0xf3088154; (* veor q4, q4, q2 *)
  0xf3b44986; (* vtbl.8 d4, {d20, d21}, d6 *)
  0xf3b45987; (* vtbl.8 d5, {d20, d21}, d7 *)
  0xf3b46988; (* vtbl.8 d6, {d20, d21}, d8 *)
  0xf3b47989; (* vtbl.8 d7, {d20, d21}, d9 *)
  0xf3044152; (* veor q2, q2, q1 *)
  0xf3066150; (* veor q3, q3, q0 *)
  0xf4290acd; (* vld1.64 {d0, d1}, [r9]! *)
  0x1affffc7; (* bne 0x440 *)
  0xe24faf7a; (* sub r10, pc, #488 *)
  0xf42a2acd; (* vld1.64 {d2, d3}, [r10]! *)
  0xf3b28904; (* vtbl.8 d8, {d2, d3}, d4 *)
  0xf3b29905; (* vtbl.8 d9, {d2, d3}, d5 *)
  0xf42a4acf; (* vld1.64 {d4, d5}, [r10] *)
  0xf3b42906; (* vtbl.8 d2, {d4, d5}, d6 *)
  0xf3b43907; (* vtbl.8 d3, {d4, d5}, d7 *)
  0xf42b4acf; (* vld1.64 {d4, d5}, [r11] *)
  0xf3088150; (* veor q4, q4, q0 *)
  0xf3022158; (* veor q1, q1, q4 *)
  0xf3b20904; (* vtbl.8 d0, {d2, d3}, d4 *)
  0xf3b21905; (* vtbl.8 d1, {d2, d3}, d5 *)
  0xe12fff1e; (* bx lr *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe92d4f80; (* push {r7, r8, r9, r10, r11, lr} *)
  0xed2d8b08; (* vpush {d8, d9, d10, d11} *)
  0xf4200acf; (* vld1.64 {d0, d1}, [r0] *)
  0xebffff0f; (* bl 0x1b0 *)
  0xebffff9a; (* bl 0x3e0 *)
  0xf4010acf; (* vst1.64 {d0, d1}, [r1] *)
  0xecbd8b08; (* vpop {d8, d9, d10, d11} *)
  0xe8bd8f80; (* pop {r7, r8, r9, r10, r11, pc} *)
  0xa3e44700; (* data *)
  0xfeb91a5d; (* data *)
  0x5a1dbef9; (* data *)
  0x0740e3a4; (* data *)
  0xb5368300; (* data *)
  0x41c277f4; (* data *)
  0xab289d1e; (* data *)
  0x5fdc69ea; (* data *)
  0x8550d500; (* data *)
  0x9a4fca1f; (* data *)
  0x1cc94c99; (* data *)
  0x03d65386; (* data *)
  0xb6fc4a00; (* data *)
  0x115beda7; (* data *)
  0x7e3482c8; (* data *)
  0xd993256f; (* data *)
  0x1fc9d600; (* data *)
  0xd5031cca; (* data *)
  0x994f5086; (* data *)
  0x53859a4c; (* data *)
  0x4fdc7be8; (* data *)
  0xa2319605; (* data *)
  0x20b31487; (* data *)
  0xcd5ef96a; (* data *)
  0x7ed9a700; (* data *)
  0xb6116fc8; (* data *)
  0x82255bfc; (* data *)
  0x4aed9334; (* data *)
  0x27143300; (* data *)
  0x45765162; (* data *)
  0xe9dafdce; (* data *)
  0x8bb89fac; (* data *)
  0xaf9deeb6; (* data *)
  0x1f8391b9; (* data *)
  0x4d7c7d81; (* data *)
  0x702a9808; (* data *)
  0xd6b66000; (* data *)
  0xff9f4929; (* data *)
  0xdebe6808; (* data *)
  0xf7974121; (* data *)
  0x50bcec00; (* data *)
  0x01edbd51; (* data *)
  0xb05c0ce0; (* data *)
  0xe10d5db1; (* data *)
  0x47a4e300; (* data *)
  0x07e4a340; (* data *)
  0x5dbef91a; (* data *)
  0x1dfeb95a; (* data *)
  0x83ea6900; (* data *)
  0x5f36b5dc; (* data *)
  0xf49d1e77; (* data *)
  0x2841c2ab; (* data *)
  0xe24fb058; (* sub r11, pc, #88 *)
  0xf2c58e5b; (* vmov.i8 q12, #0x5b *)
  0xe24fae5a; (* sub r10, pc, #1440 *)
  0xf2c02e5f; (* vmov.i8 q9, #0xf *)
  0xf46a42cf; (* vld1.64 {d20, d21, d22, d23}, [r10] *)
  0xf46b0acf; (* vld1.64 {d16, d17}, [r11] *)
  0xe12fff1e; (* bx lr *)
  0xe320f000; (* nop *)
  0xe92d4008; (* push {r3, lr} *)
  0xebfffff5; (* bl 0x650 *)
  0xe24fbe5a; (* sub r11, pc, #1440 *)
  0xf4200acd; (* vld1.64 {d0, d1}, [r0]! *)
  0xf2208150; (* vorr q4, q0, q0 *)
  0xeb00007d; (* bl 0x880 *)
  0xe24fae61; (* sub r10, pc, #1552 *)
  0xf220e150; (* vorr q7, q0, q0 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xe1130003; (* tst r3, r3 *)
  0x1a000001; (* bne 0x6a4 *)
  0xf4020acf; (* vst1.64 {d0, d1}, [r2] *)
  0xea000004; (* b 0x6b8 *)
  0xf4282acf; (* vld1.64 {d2, d3}, [r8] *)
  0xf3b86902; (* vtbl.8 d6, {d8, d9}, d2 *)
  0xf3b87903; (* vtbl.8 d7, {d8, d9}, d3 *)
  0xf4026acf; (* vst1.64 {d6, d7}, [r2] *)
  0xe2288030; (* eor r8, r8, #48 *)
  0xe35100c0; (* cmp r1, #192 *)
  0x8a00001b; (* bhi 0x730 *)
  0x0a000006; (* beq 0x6e0 *)
  0xe3a0000a; (* mov r0, #10 *)
  0xeb000044; (* bl 0x7e0 *)
  0xe2500001; (* subs r0, r0, #1 *)
  0x0a000026; (* beq 0x770 *)
  0xeb000075; (* bl 0x8b0 *)
  0xeafffffa; (* b 0x6c8 *)
  0xe320f000; (* nop *)
  0xe2400008; (* sub r0, r0, #8 *)
  0xf4200acf; (* vld1.64 {d0, d1}, [r0] *)
  0xeb000064; (* bl 0x880 *)
  0xf220c150; (* vorr q6, q0, q0 *)
  0xf280ce10; (* vmov.i8 d12, #0x0 *)
  0xe3a00004; (* mov r0, #4 *)
  0xeb000038; (* bl 0x7e0 *)
  0xf2bc0840; (* vext.64 q0, q6, q0, #0x1 *)
  0xeb00006a; (* bl 0x8b0 *)
  0xeb000029; (* bl 0x7b0 *)
  0xeb000068; (* bl 0x8b0 *)
  0xeb000033; (* bl 0x7e0 *)
  0xe2500001; (* subs r0, r0, #1 *)
  0x0a000015; (* beq 0x770 *)
  0xeb000064; (* bl 0x8b0 *)
  0xeb000023; (* bl 0x7b0 *)
  0xeafffff4; (* b 0x6f8 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf4200acf; (* vld1.64 {d0, d1}, [r0] *)
  0xeb000051; (* bl 0x880 *)
  0xe3a00007; (* mov r0, #7 *)
  0xeb00005b; (* bl 0x8b0 *)
  0xf220c150; (* vorr q6, q0, q0 *)
  0xeb000025; (* bl 0x7e0 *)
  0xe2500001; (* subs r0, r0, #1 *)
  0x0a000007; (* beq 0x770 *)
  0xeb000056; (* bl 0x8b0 *)
  0xf3bc0c41; (* vdup.32 q0, d1[1] *)
  0xf2808e50; (* vmov.i8 q4, #0x0 *)
  0xf22ea15e; (* vorr q5, q7, q7 *)
  0xf22ce15c; (* vorr q7, q6, q6 *)
  0xeb000023; (* bl 0x7f8 *)
  0xf22ae15a; (* vorr q7, q5, q5 *)
  0xeafffff2; (* b 0x73c *)
  0xe24fbf52; (* sub r11, pc, #328 *)
  0xe1130003; (* tst r3, r3 *)
  0x1a000005; (* bne 0x794 *)
  0xf4282acf; (* vld1.64 {d2, d3}, [r8] *)
  0xe24fbf5e; (* sub r11, pc, #376 *)
  0xe2822020; (* add r2, r2, #32 *)
  0xf2204150; (* vorr q2, q0, q0 *)
  0xf3b40902; (* vtbl.8 d0, {d4, d5}, d2 *)
  0xf3b41903; (* vtbl.8 d1, {d4, d5}, d3 *)
  0xe2422010; (* sub r2, r2, #16 *)
  0xf3000178; (* veor q0, q0, q12 *)
  0xeb000037; (* bl 0x880 *)
  0xf4020acf; (* vst1.64 {d0, d1}, [r2] *)
  0xe8bd8008; (* pop {r3, pc} *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf2802e50; (* vmov.i8 q1, #0x0 *)
  0xf3bc0c4f; (* vdup.32 q0, d15[1] *)
  0xf2a025dc; (* vshl.i64 q1, q6, #0x20 *)
  0xf22f011f; (* vorr d0, d15, d15 *)
  0xf30cc152; (* veor q6, q6, q1 *)
  0xf3022152; (* veor q1, q1, q1 *)
  0xf30cc150; (* veor q6, q6, q0 *)
  0xf22c015c; (* vorr q0, q6, q6 *)
  0xf222c112; (* vorr d12, d2, d2 *)
  0xe12fff1e; (* bx lr *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf2808e50; (* vmov.i8 q4, #0x0 *)
  0xf2b02fc8; (* vext.8 q1, q8, q4, #0xf *)
  0xf2f00fe0; (* vext.8 q8, q8, q8, #0xf *)
  0xf30ee152; (* veor q7, q7, q1 *)
  0xf3bc0c41; (* vdup.32 q0, d1[1] *)
  0xf2b00140; (* vext.8 q0, q0, q0, #0x1 *)
  0xe24fbe6e; (* sub r11, pc, #1760 *)
  0xf46bc2cf; (* vld1.64 {d28, d29, d30, d31}, [r11] *)
  0xf2b82c4e; (* vext.32 q1, q4, q7, #0x3 *)
  0xf30ee152; (* veor q7, q7, q1 *)
  0xf2b8884e; (* vext.64 q4, q4, q7, #0x1 *)
  0xf2002172; (* vand q1, q0, q9 *)
  0xf38c0050; (* vshr.u8 q0, q0, #0x4 *)
  0xf30ee158; (* veor q7, q7, q4 *)
  0xf3b64982; (* vtbl.8 d4, {d22, d23}, d2 *)
  0xf3b65983; (* vtbl.8 d5, {d22, d23}, d3 *)
  0xf3022150; (* veor q1, q1, q0 *)
  0xf3b46980; (* vtbl.8 d6, {d20, d21}, d0 *)
  0xf3b47981; (* vtbl.8 d7, {d20, d21}, d1 *)
  0xf3066154; (* veor q3, q3, q2 *)
  0xf3b48982; (* vtbl.8 d8, {d20, d21}, d2 *)
  0xf3b49983; (* vtbl.8 d9, {d20, d21}, d3 *)
  0xf30ee178; (* veor q7, q7, q12 *)
  0xf3b46986; (* vtbl.8 d6, {d20, d21}, d6 *)
  0xf3b47987; (* vtbl.8 d7, {d20, d21}, d7 *)
  0xf3088154; (* veor q4, q4, q2 *)
  0xf3b44988; (* vtbl.8 d4, {d20, d21}, d8 *)
  0xf3b45989; (* vtbl.8 d5, {d20, d21}, d9 *)
  0xf3066152; (* veor q3, q3, q1 *)
  0xf3044150; (* veor q2, q2, q0 *)
  0xf3be8986; (* vtbl.8 d8, {d30, d31}, d6 *)
  0xf3be9987; (* vtbl.8 d9, {d30, d31}, d7 *)
  0xf3bc2984; (* vtbl.8 d2, {d28, d29}, d4 *)
  0xf3bc3985; (* vtbl.8 d3, {d28, d29}, d5 *)
  0xf3022158; (* veor q1, q1, q4 *)
  0xf302015e; (* veor q0, q1, q7 *)
  0xf302e15e; (* veor q7, q1, q7 *)
  0xe12fff1e; (* bx lr *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xf46bc2cf; (* vld1.64 {d28, d29, d30, d31}, [r11] *)
  0xf2002172; (* vand q1, q0, q9 *)
  0xf38c0050; (* vshr.u8 q0, q0, #0x4 *)
  0xf3bc4982; (* vtbl.8 d4, {d28, d29}, d2 *)
  0xf3bc5983; (* vtbl.8 d5, {d28, d29}, d3 *)
  0xf3be0980; (* vtbl.8 d0, {d30, d31}, d0 *)
  0xf3be1981; (* vtbl.8 d1, {d30, d31}, d1 *)
  0xf3000154; (* veor q0, q0, q2 *)
  0xe12fff1e; (* bx lr *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe1130003; (* tst r3, r3 *)
  0xf2208150; (* vorr q4, q0, q0 *)
  0xe24fbd23; (* sub r11, pc, #2240 *)
  0xf42baacf; (* vld1.64 {d10, d11}, [r11] *)
  0x1a00000e; (* bne 0x900 *)
  0xf3004178; (* veor q2, q0, q12 *)
  0xe2822010; (* add r2, r2, #16 *)
  0xf3b4890a; (* vtbl.8 d8, {d4, d5}, d10 *)
  0xf3b4990b; (* vtbl.8 d9, {d4, d5}, d11 *)
  0xf3b8290a; (* vtbl.8 d2, {d8, d9}, d10 *)
  0xf3b8390b; (* vtbl.8 d3, {d8, d9}, d11 *)
  0xf3b2690a; (* vtbl.8 d6, {d2, d3}, d10 *)
  0xf3b2790b; (* vtbl.8 d7, {d2, d3}, d11 *)
  0xf3088152; (* veor q4, q4, q1 *)
  0xf4282acf; (* vld1.64 {d2, d3}, [r8] *)
  0xf3066158; (* veor q3, q3, q4 *)
  0xea000028; (* b 0x998 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe24fbfe2; (* sub r11, pc, #904 *)
  0xf38c2058; (* vshr.u8 q1, q4, #0x4 *)
  0xf2088172; (* vand q4, q4, q9 *)
  0xf46bc2cd; (* vld1.64 {d28, d29, d30, d31}, [r11]! *)
  0xf3bc4988; (* vtbl.8 d4, {d28, d29}, d8 *)
  0xf3bc5989; (* vtbl.8 d5, {d28, d29}, d9 *)
  0xf3be6982; (* vtbl.8 d6, {d30, d31}, d2 *)
  0xf3be7983; (* vtbl.8 d7, {d30, d31}, d3 *)
  0xf46bc2cd; (* vld1.64 {d28, d29, d30, d31}, [r11]! *)
  0xf346a154; (* veor q13, q3, q2 *)
  0xf3ba698a; (* vtbl.8 d6, {d26, d27}, d10 *)
  0xf3ba798b; (* vtbl.8 d7, {d26, d27}, d11 *)
  0xf3bc4988; (* vtbl.8 d4, {d28, d29}, d8 *)
  0xf3bc5989; (* vtbl.8 d5, {d28, d29}, d9 *)
  0xf3044156; (* veor q2, q2, q3 *)
  0xf3be6982; (* vtbl.8 d6, {d30, d31}, d2 *)
  0xf3be7983; (* vtbl.8 d7, {d30, d31}, d3 *)
  0xf46bc2cd; (* vld1.64 {d28, d29, d30, d31}, [r11]! *)
  0xf346a154; (* veor q13, q3, q2 *)
  0xf3ba698a; (* vtbl.8 d6, {d26, d27}, d10 *)
  0xf3ba798b; (* vtbl.8 d7, {d26, d27}, d11 *)
  0xf3bc4988; (* vtbl.8 d4, {d28, d29}, d8 *)
  0xf3bc5989; (* vtbl.8 d5, {d28, d29}, d9 *)
  0xf3044156; (* veor q2, q2, q3 *)
  0xf3be6982; (* vtbl.8 d6, {d30, d31}, d2 *)
  0xf3be7983; (* vtbl.8 d7, {d30, d31}, d3 *)
  0xf46bc2cd; (* vld1.64 {d28, d29, d30, d31}, [r11]! *)
  0xf346a154; (* veor q13, q3, q2 *)
  0xf3bc4988; (* vtbl.8 d4, {d28, d29}, d8 *)
  0xf3bc5989; (* vtbl.8 d5, {d28, d29}, d9 *)
  0xf3ba698a; (* vtbl.8 d6, {d26, d27}, d10 *)
  0xf3ba798b; (* vtbl.8 d7, {d26, d27}, d11 *)
  0xf3be8982; (* vtbl.8 d8, {d30, d31}, d2 *)
  0xf3be9983; (* vtbl.8 d9, {d30, d31}, d3 *)
  0xf4282acf; (* vld1.64 {d2, d3}, [r8] *)
  0xf3044156; (* veor q2, q2, q3 *)
  0xf3086154; (* veor q3, q4, q2 *)
  0xe2422010; (* sub r2, r2, #16 *)
  0xf3b64902; (* vtbl.8 d4, {d6, d7}, d2 *)
  0xf3b65903; (* vtbl.8 d5, {d6, d7}, d3 *)
  0xe2888030; (* add r8, r8, #48 *)
  0xe3c88040; (* bic r8, r8, #64 *)
  0xf4024acf; (* vst1.64 {d4, d5}, [r2] *)
  0xe12fff1e; (* bx lr *)
  0xe92d4f80; (* push {r7, r8, r9, r10, r11, lr} *)
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe1a092a1; (* lsr r9, r1, #5 *)
  0xe2899005; (* add r9, r9, #5 *)
  0xe58290f0; (* str r9, [r2, #0xf0] *)
  0xe3a03000; (* mov r3, #0 *)
  0xe3a08030; (* mov r8, #48 *)
  0xebffff27; (* bl 0x670 *)
  0xe0200000; (* eor r0, r0, r0 *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe8bd8f80; (* pop {r7, r8, r9, r10, r11, pc} *)
  0xe320f000; (* nop *)
  0xe92d4f80; (* push {r7, r8, r9, r10, r11, lr} *)
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe1a092a1; (* lsr r9, r1, #5 *)
  0xe2899005; (* add r9, r9, #5 *)
  0xe58290f0; (* str r9, [r2, #0xf0] *)
  0xe1a09209; (* lsl r9, r9, #4 *)
  0xe2822010; (* add r2, r2, #16 *)
  0xe0822009; (* add r2, r2, r9 *)
  0xe3a03001; (* mov r3, #1 *)
  0xe1a080a1; (* lsr r8, r1, #1 *)
  0xe2088020; (* and r8, r8, #32 *)
  0xe2288020; (* eor r8, r8, #32 *)
  0xebffff16; (* bl 0x670 *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe8bd8f80; (* pop {r7, r8, r9, r10, r11, pc} *)
  0xe320f000; (* nop *)
  0x98bc4763; (* data *)
  0x9cb84367; (* data *)
  0x6044bf9b; (* data *)
  0x6440bb9f; (* data *)
  0x36192f00; (* data *)
  0x1f300629; (* data *)
  0x9db284ab; (* data *)
  0xb49bad82; (* data *)
  0x03000102; (* data *)
  0x07040506; (* data *)
  0x0b08090a; (* data *)
  0x0f0c0d0e; (* data *)
  0xe92d4800; (* push {r11, lr} *)
  0xf2c02e5f; (* vmov.i8 q9, #0xf *)
  0xe24f2ea6; (* sub r2, pc, #2656 *)
  0xe2823090; (* add r3, r2, #144 *)
  0xf4628acf; (* vld1.64 {d24, d25}, [r2] *)
  0xf2c54e5b; (* vmov.i8 q10, #0x5b *)
  0xe24fbe46; (* sub r11, pc, #1120 *)
  0xf2c66e53; (* vmov.i8 q11, #0x63 *)
  0xe59120f0; (* ldr r2, [r1, #0xf0] *)
  0xe2822001; (* add r2, r2, #1 *)
  0xe58020f0; (* str r2, [r0, #0xf0] *)
  0xf4210acd; (* vld1.64 {d0, d1}, [r1]! *)
  0xebffff7e; (* bl 0x880 *)
  0xf3b000c0; (* vrev32.8 q0, q0 *)
  0xf4000acd; (* vst1.64 {d0, d1}, [r0]! *)
  0xf4210acd; (* vld1.64 {d0, d1}, [r1]! *)
  0xf4232acf; (* vld1.64 {d2, d3}, [r3] *)
  0xf3b04902; (* vtbl.8 d4, {d0, d1}, d2 *)
  0xf3b05903; (* vtbl.8 d5, {d0, d1}, d3 *)
  0xe2833010; (* add r3, r3, #16 *)
  0xe3c33040; (* bic r3, r3, #64 *)
  0xf2240154; (* vorr q0, q2, q2 *)
  0xe2522001; (* subs r2, r2, #1 *)
  0x0a00000d; (* beq 0xae8 *)
  0xf3b02928; (* vtbl.8 d2, {d0, d1}, d24 *)
  0xf3b03929; (* vtbl.8 d3, {d0, d1}, d25 *)
  0xf2220152; (* vorr q0, q1, q1 *)
  0xf3b24928; (* vtbl.8 d4, {d2, d3}, d24 *)
  0xf3b25929; (* vtbl.8 d5, {d2, d3}, d25 *)
  0xf3000154; (* veor q0, q0, q2 *)
  0xf3b42928; (* vtbl.8 d2, {d4, d5}, d24 *)
  0xf3b43929; (* vtbl.8 d3, {d4, d5}, d25 *)
  0xf3000152; (* veor q0, q0, q1 *)
  0xf3000174; (* veor q0, q0, q10 *)
  0xebffff68; (* bl 0x880 *)
  0xf3b000c0; (* vrev32.8 q0, q0 *)
  0xf4000acd; (* vst1.64 {d0, d1}, [r0]! *)
  0xeaffffe8; (* b 0xa8c *)
  0xf3000176; (* veor q0, q0, q11 *)
  0xf3b000c0; (* vrev32.8 q0, q0 *)
  0xf4000acf; (* vst1.64 {d0, d1}, [r0] *)
  0xe8bd8800; (* pop {r11, pc} *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe92d4800; (* push {r11, lr} *)
  0xe24f20cc; (* sub r2, pc, #204 *)
  0xe24f3ea6; (* sub r3, pc, #2656 *)
  0xe24fb0f4; (* sub r11, pc, #244 *)
  0xf4628acf; (* vld1.64 {d24, d25}, [r2] *)
  0xf2c02e5f; (* vmov.i8 q9, #0xf *)
  0xe59120f0; (* ldr r2, [r1, #0xf0] *)
  0xe2822001; (* add r2, r2, #1 *)
  0xe58020f0; (* str r2, [r0, #0xf0] *)
  0xf4210acd; (* vld1.64 {d0, d1}, [r1]! *)
  0xebffff54; (* bl 0x880 *)
  0xf3b000c0; (* vrev32.8 q0, q0 *)
  0xf4000acd; (* vst1.64 {d0, d1}, [r0]! *)
  0xf4210acd; (* vld1.64 {d0, d1}, [r1]! *)
  0xf4232acf; (* vld1.64 {d2, d3}, [r3] *)
  0xf3b04902; (* vtbl.8 d4, {d0, d1}, d2 *)
  0xf3b05903; (* vtbl.8 d5, {d0, d1}, d3 *)
  0xe2833030; (* add r3, r3, #48 *)
  0xe3c33040; (* bic r3, r3, #64 *)
  0xf2240154; (* vorr q0, q2, q2 *)
  0xe2522001; (* subs r2, r2, #1 *)
  0x0a000004; (* beq 0xb6c *)
  0xebffff48; (* bl 0x880 *)
  0xf3b02928; (* vtbl.8 d2, {d0, d1}, d24 *)
  0xf3b03929; (* vtbl.8 d3, {d0, d1}, d25 *)
  0xf4002acd; (* vst1.64 {d2, d3}, [r0]! *)
  0xeafffff1; (* b 0xb34 *)
  0xf3b000c0; (* vrev32.8 q0, q0 *)
  0xf4000acd; (* vst1.64 {d0, d1}, [r0]! *)
  0xe8bd8800; (* pop {r11, pc} *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe1a0c00d; (* mov r12, sp *)
  0xe92d4f80; (* push {r7, r8, r9, r10, r11, lr} *)
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe3520000; (* cmp r2, #0 *)
  0xe59c8000; (* ldr r8, [r12] *)
  0x0a000010; (* beq 0xbdc *)
  0xe1a09003; (* mov r9, r3 *)
  0xe1a03002; (* mov r3, r2 *)
  0xe1a02009; (* mov r2, r9 *)
  0xe598700c; (* ldr r7, [r8, #0xc] *)
  0xf428ea0f; (* vld1.8 {d14, d15}, [r8] *)
  0xebfffd7f; (* bl 0x1b0 *)
  0xe6bf7f37; (* rev r7, r7 *)
  0xf22e015e; (* vorr q0, q7, q7 *)
  0xf420ca0d; (* vld1.8 {d12, d13}, [r0]! *)
  0xebfffd83; (* bl 0x1d0 *)
  0xf300015c; (* veor q0, q0, q6 *)
  0xf4010a0d; (* vst1.8 {d0, d1}, [r1]! *)
  0xe2533001; (* subs r3, r3, #1 *)
  0xe2877001; (* add r7, r7, #1 *)
  0xe6bf9f37; (* rev r9, r7 *)
  0xee2f9b10; (* vmov.32 d15[1], r9 *)
  0x1afffff5; (* bne 0xbb4 *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe8bd8f80  (* pop {r7, r8, r9, r10, r11, pc} *)
];;

let VPAES_CTR32_EXEC = AARCH32_MK_EXEC_RULE vpaes_ctr32_mc;;

(* admin/prove writes vpaes_ctr32_encrypt_blocks's offset from _vpaes_consts
   to armv7/vpaes_ctr32.offset, and this fails unless it is 0xb80, the entry
   the theorems take. *)
let () =
  let offset =
    int_of_string (String.trim (Bytes.to_string
                                 (load_file "armv7/vpaes_ctr32.offset"))) in
  if offset <> 0xb80 then
    failwith ("vpaes_ctr32: vpaes_ctr32_encrypt_blocks is at " ^
              string_of_int offset ^ ", not 0xb80");;

(* The code holds vpaes_encrypt.ml's as its prefix. *)
let VPAES_CTR32_LOADS_ENCRYPT = prove
 (`!(s:aarch32state) pc.
     aligned_bytes_loaded s (word pc) vpaes_ctr32_mc
     ==> aligned_bytes_loaded s (word pc) vpaes_encrypt_mc`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(prove
   (`(?r. l = APPEND t r)
     ==> aligned_bytes_loaded (s:aarch32state) wpc l ==> aligned_bytes_loaded s wpc t`,
    SIMP_TAC[LEFT_IMP_EXISTS_THM; aligned_bytes_loaded; bytes_loaded_append])) THEN
  REWRITE_TAC[vpaes_ctr32_mc; vpaes_encrypt_mc] THEN
  CONV_TAC BYTELIST_SUBLIST_CONV);;

(* ------------------------------------------------------------------------- *)
(* Memory.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The counter word LDR reads from the IV block's last four bytes. *)
let VPAES_BYTES128_TOP32 = prove
 (`!(a:int32) s x. read (memory :> bytes128 a) s = x
     ==> read (memory :> bytes32 (word_add a (word 12))) s = word_subword x (96,32)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN CONV_TAC(ONCE_DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[]);;

(* A buffer's blocks, as one read of its bytes, which steps keep. *)
let VPAES_BUF_BLOCKS = prove
 (`!(a:int32) m (f:num->int128) s.
     (!i. i < m ==> read (memory :> bytes128 (word_add a (word(16 * i)))) s = f i) <=>
     read (memory :> bytes(a,16 * m)) s = vpaes_blocks_num f 0 m`,
  REWRITE_TAC[VPAES_READ_BLOCKS; ADD_CLAUSES]);;


(* The first block of a run of m + 1, and the rest. *)
let VPAES_BLOCKS_SPLIT1 = prove
 (`!(a:int32) m (f:num->int128) j s.
     read (memory :> bytes(a,16 * (m + 1))) s = vpaes_blocks_num f j (m + 1) <=>
     read (memory :> bytes128 a) s = f j /\
     read (memory :> bytes(word_add a (word 16),16 * m)) s = vpaes_blocks_num f (j + 1) m`,
  REWRITE_TAC[VPAES_READ_BLOCKS; GSYM ADD1; VPAES_FORALL_LT_SUC] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD_SYM]);;

(* A run of i blocks and the block after it. *)
let VPAES_BLOCKS_SNOC = prove
 (`!(a:int32) i (f:num->int128) s.
     read (memory :> bytes(a,16 * i)) s = vpaes_blocks_num f 0 i /\
     read (memory :> bytes128 (word_add a (word(16 * i)))) s = f i
     ==> read (memory :> bytes(a,16 * (i + 1))) s = vpaes_blocks_num f 0 (i + 1)`,
  REWRITE_TAC[VPAES_READ_BLOCKS; ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `i' = i:num` THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let VPAES_NOWRAP_MONO = prove
 (`!(a:int32) m n. aarch32_nowrap a m /\ n <= m ==> aarch32_nowrap a n`,
  REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC);;

(* VMOV's write of a counter to lane 1 of D15, the top word of Q7. *)
let VPAES_INSERT_TOP32 = prove
 (`!(a:int32) (b:int32) (r:96 word).
     word_join (word_insert (word_subword (word_join a r:int128) (64,64):int64) (32,32) b:int64)
               (word_subword (word_join a r:int128) (0,64):int64) : int128 =
     word_join b r`,
  CONV_TAC WORD_BLAST);;

(* So the loop's counter update steps aes_ctr32_block by one. *)
let VPAES_CTR32_NEXT = prove
 (`!iv i. word_join
            (word_insert (word_subword (aes_ctr32_block iv i) (64,64):int64) (32,32)
               (word_bytereverse
                  (word_add (word_add (word_bytereverse (word_subword iv (96,32):int32))
                                      (word i)) (word 1)):int32):int64)
            (word_subword (aes_ctr32_block iv i) (0,64):int64) : int128 =
          aes_ctr32_block iv (i + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aes_ctr32_block; VPAES_INSERT_TOP32] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;


(* A block from the two doublewords VST1 stores. *)
let VPAES_BYTES128_JOIN = prove
 (`!(a:int32) s x.
     read (memory :> bytes64 a) s = word_subword x (0,64) /\
     read (memory :> bytes64 (word_add a (word 8))) s = word_subword x (64,64)
     ==> read (memory :> bytes128 a) s = x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[AARCH32_JOIN_HALVES]);;

(* SUBS's zero flag on the blocks left. *)
let VPAES_CTR_ZF = prove
 (`!nb i. i < nb /\ 16 * nb < 2 EXP 32
          ==> (val (word_sub (word (nb - (i + 1) + 1)) (word 1):int32) = 0 <=> i + 1 = nb)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ADD; WORD_RULE `word_sub (word_add x (word 1)) (word 1):int32 = x`] THEN
  SUBGOAL_THEN `val (word (nb - (i + 1)):int32) = nb - (i + 1)` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Steps.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* The code's doublewords _vpaes_preheat loads, from the prefix. *)
let CTR_CONSTS_TAC =
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP VPAES_CTR32_LOADS_ENCRYPT th in
    STRIP_ASSUME_TAC(MATCH_MP VPAES_CONSTS th') THEN
    STRIP_ASSUME_TAC(MATCH_MP VPAES_CONSTS_X th'));;

(* Steps the instructions l, and with the code's doublewords at hand. *)
let CTR_STEPS_TAC l = MAP_EVERY (fun n -> AARCH32_STEPS_TAC VPAES_CTR32_EXEC [n] THEN VP_NORM_TAC) l;;
let CTR_CSTEPS_TAC l = MAP_EVERY (fun n -> CTR_CONSTS_TAC THEN AARCH32_STEPS_TAC VPAES_CTR32_EXEC [n] THEN VP_NORM_TAC) l;;


(* ------------------------------------------------------------------------- *)
(* The loop.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* From after the prologue to the epilogue, in place, with the IV pointer at
   R12, the caller's stack pointer: block i of the nb at buf becomes itself
   xored with vpaes's cipher of counter block i. *)
let CTR_CORE_GOAL = `!buf nb key n kv inp ivec iv pc stackpointer.
     0 < n /\ n <= 13 /\ 16 * nb < 2 EXP 32 /\ 128 divides pc /\ aligned 4 stackpointer /\
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap key 244 /\
     aarch32_nowrap buf (16 * nb) /\ aarch32_nowrap ivec 16 /\
     nonoverlapping (word pc,0xbe4) (buf,16 * nb) /\
     nonoverlapping (key,244) (buf,16 * nb)
     ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
           read PC s = word (pc + 0xb8c) /\
           read SP s = stackpointer /\
           C_ARGUMENTS [buf; buf; word nb; key] s /\
           read R12 s = word_add stackpointer (word 88) /\
           read (memory :> bytes32 (word_add stackpointer (word 88))) s = ivec /\
           read (memory :> bytes128 ivec) s = iv /\
           read (memory :> bytes32 (word_add key (word 240))) s = word n /\
           (!j. j < n + 2
                ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s = EL j kv) /\
           (!i. i < nb
                ==> read (memory :> bytes128 (word_add buf (word(16 * i)))) s = inp i))
      (\s. read PC s = word (pc + 0xbdc) /\
           (!i. i < nb
                ==> read (memory :> bytes128 (word_add buf (word(16 * i)))) s =
                    word_xor (inp i) (vpaes_cipher n kv (aes_ctr32_block iv i))))
      (MAYCHANGE [PC; LR; R0; R1; R2; R3; R7; R8; R9; R10; R11] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [events])`;;

(* At the loop's head, after i blocks: those xored, the rest as they were,
   the counter word and block at i, and the preheated tables. *)
let CTR_INV = `\i s.
  (read R0 s = word_add buf (word (16 * i)) /\
   read R1 s = word_add buf (word (16 * i)) /\
   read R2 s = key /\
   read R3 s = word (nb - i) /\
   read R7 s = word_add (word_bytereverse (word_subword iv (96,32):int32)) (word i) /\
   read Q7 s = aes_ctr32_block iv i /\
   read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
   read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
   read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
   read Q12 s = word 0x3bf7ccc10d2ed9ef3618d415fae22300 /\
   read Q13 s = word 0xa5df7a6e142af544b19be18fcb503e00 /\
   read Q14 s = word 0xc2a163c8ab82234a69eb88400ae12900 /\
   read Q15 s = word 0x5eb7e955bc982fcde27a93c60b712400 /\
   read (memory :> bytes32 (word_add key (word 240))) s = word n /\
   read (memory :> bytes(key,16 * (n + 2))) s = vpaes_blocks_num (\j. EL j kv) 0 (n + 2) /\
   read (memory :> bytes(buf,16 * i)) s =
     vpaes_blocks_num (\j. word_xor (inp j) (vpaes_cipher n kv (aes_ctr32_block iv j))) 0 i /\
   read (memory :> bytes(word_add buf (word (16 * i)),16 * (nb - i))) s =
     vpaes_blocks_num inp i (nb - i)) /\
  (read ZF s <=> i = nb)`;;
(* The block count's test, the IV's loads, and the preheat. *)
let CTR_IN_TAC =
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q7:int128`,`read Q7`; `q9:int128`,`read Q9`; `q10:int128`,`read Q10`; `q11:int128`,`read Q11`;
    `q12:int128`,`read Q12`; `q13:int128`,`read Q13`; `q14:int128`,`read Q14`; `q15:int128`,`read Q15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `read (memory :> bytes128 ivec) s = iv`) (concl th)
    then STRIP_ASSUME_TAC(MATCH_MP VPAES_BYTES128_HALVES th) THEN
         ASSUME_TAC(MATCH_MP VPAES_BYTES128_TOP32 th)
    else NO_TAC) THEN
  CTR_STEPS_TAC (1--2) THEN
  SUBGOAL_THEN `val (word nb:int32) = nb` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0; ASSUME `val (word nb:int32) = nb`; ASSUME `~(nb = 0)`]) THEN
  CTR_STEPS_TAC (3--9) THEN CTR_CSTEPS_TAC (10--16) THEN CTR_STEPS_TAC [17] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MULT_CLAUSES; SUB_0; WORD_ADD_0; AES_CTR32_BLOCK_0] THEN
  ASM_REWRITE_TAC[vpaes_blocks_num] THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL];;


(* Block i: load it, encrypt the counter block through the core, xor and
   store, and step the counter. *)
let CTR_BODY_TAC =
  (X_GEN_TAC `i:num` THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `aarch32_nowrap (word_add buf (word (16 * i))) 16` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `i < nb` THEN ARITH_TAC; ALL_TAC]) THEN
  (MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q0:int128`,`read Q0`; `q6:int128`,`read Q6`] THEN
  ENSURES_INIT_TAC "s0") THEN
  (SUBGOAL_THEN `nb - i = (nb - (i + 1)) + 1` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_ARITH_TAC; ALL_TAC]) THEN
  (RULE_ASSUM_TAC(REWRITE_RULE[VPAES_BLOCKS_SPLIT1; VP_ADD_ADD; ARITH_RULE `16 * i + 16 = 16 * (i + 1)`]) THEN
  FIRST_X_ASSUM(fun th -> if is_conj (concl th) then STRIP_ASSUME_TAC th else NO_TAC)) THEN
  (FIRST_ASSUM(fun th ->
    if can (term_match [] `read (memory :> bytes128 (word_add buf (word (16 * i)))) s = inp i`) (concl th)
    then STRIP_ASSUME_TAC(MATCH_MP VPAES_BYTES128_HALVES th) else NO_TAC)) THEN
  (FIRST_ASSUM(fun th ->
    if can (term_match [] `read (memory :> bytes64 (word_add (word_add buf (word (16 * i))) (word 8))) s = x`) (concl th)
    then ASSUME_TAC(REWRITE_RULE[VP_ADD_ADD] th) else NO_TAC)) THEN
  (CTR_STEPS_TAC (1--3)) THEN
  (FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP VPAES_CTR32_LOADS_ENCRYPT th))) THEN
  (MP_TAC(SPECL [`key:int32`; `n:num`; `kv:int128 list`; `aes_ctr32_block iv i`; `pc:num`;
                `word (pc + 0xbc0):int32`]
           (REWRITE_RULE[fst VPAES_ENCRYPT_EXEC; VPAES_KEY_BLOCKS] VPAES_ENCRYPT_CORE_CORRECT)) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC VPAES_NOWRAP_MONO THEN EXISTS_TAC `3044` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
      ASM_MESON_TAC[aligned_bytes_loaded_aligned]];
    ALL_TAC]) THEN
  (AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC "s4") THEN
  (CTR_STEPS_TAC (5--10)) THEN
  (SUBGOAL_THEN `read (memory :> bytes128 (word_add buf (word (16 * i)))) s10 =
                word_xor (inp i) (vpaes_cipher n kv (aes_ctr32_block iv i))` ASSUME_TAC THENL
   [MATCH_MP_TAC VPAES_BYTES128_JOIN THEN ONCE_REWRITE_TAC[WORD_XOR_SYM] THEN
    ASM_REWRITE_TAC[VP_ADD_ADD]; ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[VPAES_CTR_ZF; VP_ADD_ADD; ADD_CLAUSES; VPAES_CTR32_NEXT;
               ARITH_RULE `16 * i + 16 = 16 * (i + 1)`] THEN
  MATCH_MP_TAC VPAES_BLOCKS_SNOC THEN ASM_REWRITE_TAC[]);;

let VPAES_CTR32_CORE_CORRECT = prove
 (CTR_CORE_GOAL,
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst VPAES_CTR32_EXEC; VPAES_KEY_BLOCKS; VPAES_BUF_BLOCKS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `nb = 0` THENL
   [ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[vpaes_blocks_num; MULT_CLAUSES] THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL];
    ALL_TAC] THEN
  ENSURES_WHILE_PUP_TAC `nb:num` `pc + 0xbb4` `pc + 0xbd8` CTR_INV THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [CTR_IN_TAC;
    CTR_BODY_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    UNDISCH_TAC `read ZF (s0:aarch32state) <=> (i:num) = nb` THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN DISCH_TAC THEN
    CTR_STEPS_TAC [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The routine.                                                              *)
(* ------------------------------------------------------------------------- *)

(* From entry to return: the prologue's mov of SP to R12, which addresses the
   fifth argument, ivec, and its push of R7-R11 and LR and vpush of D8-D15
   into the 88 bytes below SP, and the epilogue's pops. In place, as rind
   calls it: block i of the nb at buf becomes itself xored with vpaes's
   cipher of counter block i after the 16 bytes at ivec. *)
let VPAES_CTR32_SUBROUTINE_CORRECT = prove
 (`!buf nb key n kv inp ivec iv pc stackpointer returnaddress.
     0 < n /\ n <= 13 /\ 16 * nb < 2 EXP 32 /\ 128 divides pc /\
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap key 244 /\
     aarch32_nowrap buf (16 * nb) /\ aarch32_nowrap ivec 16 /\
     nonoverlapping (word pc,0xbe4) (buf,16 * nb) /\
     nonoverlapping (key,244) (buf,16 * nb) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     aarch32_nowrap (word_sub stackpointer (word 88)) 88 /\
     ALL (nonoverlapping (word_sub stackpointer (word 88),88))
         [word pc,0xbe4; key,244; buf,16 * nb; ivec,16; stackpointer,4]
     ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
           read PC s = word (pc + 0xb80) /\
           read SP s = stackpointer /\
           read LR s = returnaddress /\
           C_ARGUMENTS [buf; buf; word nb; key] s /\
           read (memory :> bytes32 stackpointer) s = ivec /\
           read (memory :> bytes128 ivec) s = iv /\
           read (memory :> bytes32 (word_add key (word 240))) s = word n /\
           (!j. j < n + 2
                ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s = EL j kv) /\
           (!i. i < nb
                ==> read (memory :> bytes128 (word_add buf (word(16 * i)))) s = inp i))
      (\s. read PC s = returnaddress /\
           (!i. i < nb
                ==> read (memory :> bytes128 (word_add buf (word(16 * i)))) s =
                    word_xor (inp i) (vpaes_cipher n kv (aes_ctr32_block iv i))))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [memory :> bytes(word_sub stackpointer (word 88),88)])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC; VPAES_KEY_BLOCKS; VPAES_BUF_BLOCKS] THEN
  AARCH32_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(3,2) ~qreglist:`[Q4; Q5; Q6; Q7]`
    VPAES_CTR32_EXEC
    (REWRITE_RULE[fst VPAES_CTR32_EXEC; VPAES_KEY_BLOCKS; VPAES_BUF_BLOCKS]
       VPAES_CTR32_CORE_CORRECT)
    `[R7; R8; R9; R10; R11]` 88);;

(* AES-128, AES-192, or AES-256, with n 9, 11, or 13: given the round keys
   ks in the form vpaes_schedule puts them, each block is xored with FIPS
   197's cipher of its counter block, each in a block's byte order. *)
let VPAES_CTR32_FIPS197_SUBROUTINE_CORRECT = prove
 (`!buf nb key n ks inp ivec iv pc stackpointer returnaddress.
     (n = 9 \/ n = 11 \/ n = 13) /\ 16 * nb < 2 EXP 32 /\ 128 divides pc /\
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap key 244 /\
     aarch32_nowrap buf (16 * nb) /\ aarch32_nowrap ivec 16 /\
     nonoverlapping (word pc,0xbe4) (buf,16 * nb) /\
     nonoverlapping (key,244) (buf,16 * nb) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     aarch32_nowrap (word_sub stackpointer (word 88)) 88 /\
     ALL (nonoverlapping (word_sub stackpointer (word 88),88))
         [word pc,0xbe4; key,244; buf,16 * nb; ivec,16; stackpointer,4]
     ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
           read PC s = word (pc + 0xb80) /\
           read SP s = stackpointer /\
           read LR s = returnaddress /\
           C_ARGUMENTS [buf; buf; word nb; key] s /\
           read (memory :> bytes32 stackpointer) s = ivec /\
           read (memory :> bytes128 ivec) s = iv /\
           read (memory :> bytes32 (word_add key (word 240))) s = word n /\
           (!j. j < n + 2
                ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                    EL j (vpaes_schedule n ks)) /\
           (!i. i < nb
                ==> read (memory :> bytes128 (word_add buf (word(16 * i)))) s = inp i))
      (\s. read PC s = returnaddress /\
           (!i. i < nb
                ==> read (memory :> bytes128 (word_add buf (word(16 * i)))) s =
                    word_xor (inp i)
                      (word_bytereverse
                         (aes_fips_cipher n (word_bytereverse (aes_ctr32_block iv i)) ks))))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(buf,16 * nb)] ,,
       MAYCHANGE [memory :> bytes(word_sub stackpointer (word 88),88)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ODD n /\ 0 < n /\ n <= 13` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1) THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VPAES_CIPHER] THEN
  MATCH_MP_TAC VPAES_CTR32_SUBROUTINE_CORRECT THEN ASM_REWRITE_TAC[]);;

(* A block reads and overwrites buf[i]. Between those accesses the cipher
   core reads the key and code tables. The back edge tests the public count. *)
let vpaes_ctr32_block_events = new_definition
 `vpaes_ctr32_block_events nb (buf:int32) pc core i =
    CONS (EventJump (word (pc+0xbd8),word (pc + if i+1 < nb then 0xbb4 else 0xbdc)))
     (CONS (EventStore (word_add buf (word (16*i)),16))
       (APPEND core [EventJump (word (pc+0xbbc),word (pc+0x1d0)); EventLoad (word_add buf (word (16*i)),16)]))`;;

let VPAES_CTR_LOOP_SAFE = prove
 (`!nb n pc buf key.
    (n = 9 \/ n = 11 \/ n = 13) /\ 0 < nb /\ 16*nb < 2 EXP 32 /\ 128 divides pc /\
    aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap key 244 /\ aarch32_nowrap buf (16*nb) /\
    nonoverlapping (word pc,0xbe4) (buf,16*nb) /\ nonoverlapping (key,244) (buf,16*nb)
    ==> ?delta. !e. ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = word (pc+0xbb4) /\
            read R0 s = buf /\ read R1 s = buf /\ read R2 s = key /\ read R3 s = word nb /\
            read (memory :> bytes32 (word_add key (word 240))) s = word n /\ read events s = e)
       (\s. read PC s = word (pc+0xbdc) /\ read events s = APPEND delta e /\
            memaccess_inbounds delta [word pc,0xbe4;key,244;buf,16*nb] [buf,16*nb])
       (MAYCHANGE [PC; LR; R0; R1; R3; R7; R8; R9; R10; R11] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16*nb)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `aarch32_nowrap (word pc) 0x320` ASSUME_TAC THENL
   [MATCH_MP_TAC VPAES_NOWRAP_MONO THEN EXISTS_TAC `0xbe4` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` VPAES_ENCRYPT_CORE_SAFE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int32->num->int32->aarch32_uarch_event list` (LABEL_TAC "core")) THEN
  let trace = `vpaes_ctr32_block_events nb buf pc (f (key:int32) pc (word (pc+0xbc0):int32)):num->aarch32_uarch_event list` in
  EXISTS_TAC (list_mk_icomb "ENUMERATEL" [`nb:num`;trace]) THEN GEN_TAC THEN
  REWRITE_TAC[SOME_FLAGS; fst VPAES_CTR32_EXEC] THEN
  ENSURES_WHILE_UP2_TAC `nb:num` `pc+0xbb4` `pc+0xbdc`
   (vsubst [trace,`tr:num->aarch32_uarch_event list`]
    `\i s. read R0 s = word_add buf (word (16*i)) /\ read R1 s = word_add buf (word (16*i)) /\
           read R2 s = key /\ read R3 s = word (nb-i) /\
           read (memory :> bytes32 (word_add key (word 240))) s = word n /\
           read events s = APPEND (ENUMERATEL i tr) e /\
           memaccess_inbounds (ENUMERATEL i tr) [word pc,0xbe4;key,244;buf,16*nb] [buf,16*nb]`) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; CONJUNCT1 ENUMERATEL; APPEND] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `aarch32_nowrap (word_add buf (word (16*i))) 16` ASSUME_TAC THENL
     [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16*nb` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--3) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP VPAES_CTR32_LOADS_ENCRYPT) THEN
    REMOVE_THEN "core" (MP_TAC o SPECL [`read events s3`; `key:int32`; `pc:num`; `word (pc+0xbc0):int32`]) THEN
    ASM_REWRITE_TAC[SOME_FLAGS; fst VPAES_ENCRYPT_EXEC] THEN ANTS_TAC THENL
     [REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
      ASM_MESON_TAC[aligned_bytes_loaded_aligned]; ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC "s4" THEN CTR_STEPS_TAC (5--10) THEN
    SUBGOAL_THEN `val(word_sub (word(nb-i)) (word 1):int32) = 0 <=> ~(i+1 < nb)`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [ASM_SIMP_TAC[VP_SUB1] THEN SUBGOAL_THEN `val (word(nb-(i+1)):int32) = nb-(i+1)` SUBST1_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
    DISJ_CASES_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
      (SPEC `i+1 < nb` EXCLUDED_MIDDLE) THEN CTR_STEPS_TAC [11] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[VP_SUB1; VP_ADD_ADD; LEFT_ADD_DISTRIB; MULT_CLAUSES;
        ENUMERATEL_ADD1; vpaes_ctr32_block_events; APPEND; GSYM APPEND_ASSOC] THEN
    REPEAT ((GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC) ORELSE
      (GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
       [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN
        REPEAT (DISJ1_TAC THEN CONTAINED_ASM_TAC ORELSE DISJ2_TAC ORELSE CONTAINED_ASM_TAC) THEN NO_TAC;
        ALL_TAC])) THEN
    DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let VPAES_CTR32_ENCRYPT_BLOCKS_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!nb n buf key ivec pc ret sp.
     (n = 9 \/ n = 11 \/ n = 13) /\ 16*nb < 2 EXP 32 /\ 128 divides pc /\
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap key 244 /\
     aarch32_nowrap buf (16*nb) /\ aarch32_nowrap ivec 16 /\
     nonoverlapping (word pc,0xbe4) (buf,16*nb) /\ nonoverlapping (key,244) (buf,16*nb) /\
     aarch32_bx_target ret /\ aligned 4 sp /\ aarch32_nowrap (word_sub sp (word 88)) 88 /\
     ALL (nonoverlapping (word_sub sp (word 88),88)) [word pc,0xbe4;key,244;buf,16*nb;ivec,16;sp,4]
     ==> ?delta. !e. ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = word (pc+0xb80) /\
            read SP s = sp /\ read LR s = ret /\ C_ARGUMENTS [buf;buf;word nb;key] s /\
            read (memory :> bytes32 sp) s = ivec /\
            read (memory :> bytes32 (word_add key (word 240))) s = word n /\ read events s = e)
       (\s. read PC s = ret /\ read events s = APPEND delta e /\
            memaccess_inbounds delta [word pc,0xbe4;key,244;buf,16*nb;ivec,16;sp,4;word_sub sp (word 88),88]
                                     [buf,16*nb;word_sub sp (word 88),88])
       (\s s'. T)`,
  let finish =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  REWRITE_TAC[C_ARGUMENTS; ALL; fst VPAES_CTR32_EXEC] THEN
  MAP_EVERY X_GEN_TAC [`nb:num`; `n:num`; `buf:int32`; `key:int32`; `ivec:int32`; `pc:num`; `ret:int32`] THEN
  WORD_FORALL_OFFSET_TAC 88 THEN X_GEN_TAC `stk:int32` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_CASES_TAC `nb = 0` THENL
   [ASM_REWRITE_TAC[] THEN SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--8) THEN finish;
    MP_TAC(SPECL [`nb:num`; `n:num`; `pc:num`; `buf:int32`; `key:int32`] VPAES_CTR_LOOP_SAFE) THEN
    ASM_REWRITE_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`] THEN
    DISCH_THEN(X_CHOOSE_THEN `f_events_callee:aarch32_uarch_event list` (LABEL_TAC "loop")) THEN
    SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--5) THEN
    SUBGOAL_THEN `val (word nb:int32) = nb` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0; ASSUME `val (word nb:int32) = nb`; ASSUME `~(nb = 0)`]) THEN
    CTR_STEPS_TAC (6--20) THEN REMOVE_THEN "loop" (MP_TAC o SPEC `read events s20`) THEN
    ASM_REWRITE_TAC[SOME_FLAGS; fst VPAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC "s21" THEN
    CTR_STEPS_TAC [22;23] THEN finish]));;
