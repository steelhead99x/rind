(*
 * Copyright 2009-2016 The OpenSSL Project Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *)

(* ========================================================================= *)
(* AES-CTR with a 32-bit counter on AES-NI, as rind's build emits it.        *)
(* ========================================================================= *)

(* rind's naked function low::x86_64::aes_ctr::aes_hw_ctr32_encrypt_blocks is
   aws-lc's aes_hw_ctr32_encrypt_blocks (crypto/fipsmodule/aes/asm/
   aesni-x86_64.pl), which rind runs for AES-CTR and AES-GCM's counter blocks
   on CPUs with AES-NI. AES_HW_CTR32_ENCRYPT_BLOCKS_SUBROUTINE_CORRECT is
   that, called with the System V ABI in place (out = in = buf) on n blocks,
   with the AES_KEY at key holding r = 9, 11 or 13 and its r + 2 round keys
   ks, it xors block i of buf with aes_hw_encrypt ks (aes_ctr32_block iv i),
   the cipher of the ith counter block after the one at ivec.

   The proof follows the code's shape:
   - CTR_ONE runs the path of a single block, from the entry to the return;
   - CTR_PRE, 0x60 to 0x144, sets up a 16-aligned frame at fp, 136 to 151 bytes
     below the entry rsp, writes the counter blocks 0 to 7 xor k0 to it, and
     keeps the first six in xmm2 to xmm7;
   - CTR_ITER, 0x160 to 0x574, is one iteration of the eight-block loop, and
     LOOP all n div 8 of them, to 0x57a;
   - TAIL, 0x588 to 0x736, encrypts the last one to seven blocks, through a
     call to _aesni_encrypt8 for five or more;
   - EPI, 0x736 to the return, zeroes the vector registers and the frame and
     restores rbp and rsp;
   - MAIN composes them, with zero blocks returning at once, and CORE and
     CORE3 restate its frame as the 160 bytes below the stack pointer, the
     second without rbp, which the code restores.
   The code's SSE instructions keep the upper half of each YMM register, so
   the states carry those halves as ghost values. Each piece is a symbolic
   simulation, case by case on the key size; their blocks of memory are
   numbers, blocks_num, so that the loop's invariant and the pieces' frames
   say which blocks are written. admin/prove loads every proof into one
   session, so the pieces whose plain names HOL Light already binds (ONE,
   PRE, ITER) carry a CTR_ prefix, lest the later proofs rewrite with them. *)
needs "x86_64/aes_hw_lib.ml";;

(* admin/prove writes the function's object, as rind's release build emits
   it, to x86_64/aes_hw_ctr32_encrypt_blocks.o: its whole section as .text,
   which has no relocations. The definition fails unless its instructions are
   these. *)
let aes_hw_ctr32_encrypt_blocks_mc = define_assert_from_elf
  "aes_hw_ctr32_encrypt_blocks_mc" "x86_64/aes_hw_ctr32_encrypt_blocks.o"
[
  0x48; 0x83; 0xfa; 0x01;  (* CMP (% rdx) (Imm8 (word 1)) *)
  0x0f; 0x82; 0xa3; 0x07; 0x00; 0x00;
                           (* JB (Imm32 (word 1955)) *)
  0x75; 0x54;              (* JNE (Imm8 (word 84)) *)
  0x41; 0x0f; 0x10; 0x10;  (* MOVUPS (%_% xmm2) (Memop Word128 (%% (r8,0))) *)
  0x0f; 0x10; 0x1f;        (* MOVUPS (%_% xmm3) (Memop Word128 (%% (rdi,0))) *)
  0x8b; 0x91; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Memop Doubleword (%% (rcx,240))) *)
  0x0f; 0x10; 0x01;        (* MOVUPS (%_% xmm0) (Memop Word128 (%% (rcx,0))) *)
  0x0f; 0x10; 0x49; 0x10;  (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,16))) *)
  0x48; 0x8d; 0x49; 0x20;  (* LEA (% rcx) (%% (rcx,32)) *)
  0x0f; 0x57; 0xd0;        (* PXOR (%_% xmm2) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0xff; 0xca;              (* DEC (% edx) *)
  0x0f; 0x10; 0x09;        (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,0))) *)
  0x48; 0x8d; 0x49; 0x10;  (* LEA (% rcx) (%% (rcx,16)) *)
  0x75; 0xf0;              (* JNE (Imm8 (word 240)) *)
  0x66; 0x0f; 0x38; 0xdd; 0xd1;
                           (* AESENCLAST (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0xef; 0xc0;  (* PXOR (%_% xmm0) (%_% xmm0) *)
  0x66; 0x0f; 0xef; 0xc9;  (* PXOR (%_% xmm1) (%_% xmm1) *)
  0x0f; 0x57; 0xd3;        (* PXOR (%_% xmm2) (%_% xmm3) *)
  0x66; 0x0f; 0xef; 0xdb;  (* PXOR (%_% xmm3) (%_% xmm3) *)
  0x0f; 0x11; 0x16;        (* MOVUPS (Memop Word128 (%% (rsi,0))) (%_% xmm2) *)
  0x0f; 0x57; 0xd2;        (* PXOR (%_% xmm2) (%_% xmm2) *)
  0xe9; 0x57; 0x07; 0x00; 0x00;
                           (* JMP (Imm32 (word 1879)) *)
  0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x4c; 0x8d; 0x1c; 0x24;  (* LEA (% r11) (%% (rsp,0)) *)
  0x55;                    (* PUSH (% rbp) *)
  0x48; 0x81; 0xec; 0x80; 0x00; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 128)) *)
  0x48; 0x83; 0xe4; 0xf0;  (* AND (% rsp) (Imm8 (word 240)) *)
  0xf3; 0x41; 0x0f; 0x6f; 0x10;
                           (* MOVDQU (%_% xmm2) (Memop Word128 (%% (r8,0))) *)
  0xf3; 0x0f; 0x6f; 0x01;  (* MOVDQU (%_% xmm0) (Memop Word128 (%% (rcx,0))) *)
  0x45; 0x8b; 0x40; 0x0c;  (* MOV (% r8d) (Memop Doubleword (%% (r8,12))) *)
  0x66; 0x0f; 0xef; 0xd0;  (* PXOR (%_% xmm2) (%_% xmm0) *)
  0x8b; 0x69; 0x0c;        (* MOV (% ebp) (Memop Doubleword (%% (rcx,12))) *)
  0x66; 0x0f; 0x7f; 0x14; 0x24;
                           (* MOVDQA (Memop Word128 (%% (rsp,0))) (%_% xmm2) *)
  0x41; 0x0f; 0xc8;        (* BSWAP (% r8d) *)
  0x66; 0x0f; 0x6f; 0xda;  (* MOVDQA (%_% xmm3) (%_% xmm2) *)
  0x66; 0x0f; 0x6f; 0xe2;  (* MOVDQA (%_% xmm4) (%_% xmm2) *)
  0x66; 0x0f; 0x6f; 0xea;  (* MOVDQA (%_% xmm5) (%_% xmm2) *)
  0x66; 0x0f; 0x7f; 0x54; 0x24; 0x40;
                           (* MOVDQA (Memop Word128 (%% (rsp,64))) (%_% xmm2) *)
  0x66; 0x0f; 0x7f; 0x54; 0x24; 0x50;
                           (* MOVDQA (Memop Word128 (%% (rsp,80))) (%_% xmm2) *)
  0x66; 0x0f; 0x7f; 0x54; 0x24; 0x60;
                           (* MOVDQA (Memop Word128 (%% (rsp,96))) (%_% xmm2) *)
  0x49; 0x89; 0xd2;        (* MOV (% r10) (% rdx) *)
  0x66; 0x0f; 0x7f; 0x54; 0x24; 0x70;
                           (* MOVDQA (Memop Word128 (%% (rsp,112))) (%_% xmm2) *)
  0x49; 0x8d; 0x40; 0x01;  (* LEA (% rax) (%% (r8,1)) *)
  0x49; 0x8d; 0x50; 0x02;  (* LEA (% rdx) (%% (r8,2)) *)
  0x0f; 0xc8;              (* BSWAP (% eax) *)
  0x0f; 0xca;              (* BSWAP (% edx) *)
  0x31; 0xe8;              (* XOR (% eax) (% ebp) *)
  0x31; 0xea;              (* XOR (% edx) (% ebp) *)
  0x66; 0x0f; 0x3a; 0x22; 0xd8; 0x03;
                           (* PINSRD (%_% xmm3) (% eax) (Imm8 (word 3)) *)
  0x49; 0x8d; 0x40; 0x03;  (* LEA (% rax) (%% (r8,3)) *)
  0x66; 0x0f; 0x7f; 0x5c; 0x24; 0x10;
                           (* MOVDQA (Memop Word128 (%% (rsp,16))) (%_% xmm3) *)
  0x66; 0x0f; 0x3a; 0x22; 0xe2; 0x03;
                           (* PINSRD (%_% xmm4) (% edx) (Imm8 (word 3)) *)
  0x0f; 0xc8;              (* BSWAP (% eax) *)
  0x4c; 0x89; 0xd2;        (* MOV (% rdx) (% r10) *)
  0x4d; 0x8d; 0x50; 0x04;  (* LEA (% r10) (%% (r8,4)) *)
  0x66; 0x0f; 0x7f; 0x64; 0x24; 0x20;
                           (* MOVDQA (Memop Word128 (%% (rsp,32))) (%_% xmm4) *)
  0x31; 0xe8;              (* XOR (% eax) (% ebp) *)
  0x41; 0x0f; 0xca;        (* BSWAP (% r10d) *)
  0x66; 0x0f; 0x3a; 0x22; 0xe8; 0x03;
                           (* PINSRD (%_% xmm5) (% eax) (Imm8 (word 3)) *)
  0x41; 0x31; 0xea;        (* XOR (% r10d) (% ebp) *)
  0x66; 0x0f; 0x7f; 0x6c; 0x24; 0x30;
                           (* MOVDQA (Memop Word128 (%% (rsp,48))) (%_% xmm5) *)
  0x4d; 0x8d; 0x48; 0x05;  (* LEA (% r9) (%% (r8,5)) *)
  0x44; 0x89; 0x54; 0x24; 0x4c;
                           (* MOV (Memop Doubleword (%% (rsp,76))) (% r10d) *)
  0x41; 0x0f; 0xc9;        (* BSWAP (% r9d) *)
  0x4d; 0x8d; 0x50; 0x06;  (* LEA (% r10) (%% (r8,6)) *)
  0x8b; 0x81; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Memop Doubleword (%% (rcx,240))) *)
  0x41; 0x31; 0xe9;        (* XOR (% r9d) (% ebp) *)
  0x41; 0x0f; 0xca;        (* BSWAP (% r10d) *)
  0x44; 0x89; 0x4c; 0x24; 0x5c;
                           (* MOV (Memop Doubleword (%% (rsp,92))) (% r9d) *)
  0x41; 0x31; 0xea;        (* XOR (% r10d) (% ebp) *)
  0x4d; 0x8d; 0x48; 0x07;  (* LEA (% r9) (%% (r8,7)) *)
  0x44; 0x89; 0x54; 0x24; 0x6c;
                           (* MOV (Memop Doubleword (%% (rsp,108))) (% r10d) *)
  0x41; 0x0f; 0xc9;        (* BSWAP (% r9d) *)
  0x41; 0x31; 0xe9;        (* XOR (% r9d) (% ebp) *)
  0x44; 0x89; 0x4c; 0x24; 0x7c;
                           (* MOV (Memop Doubleword (%% (rsp,124))) (% r9d) *)
  0x0f; 0x10; 0x49; 0x10;  (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,16))) *)
  0x66; 0x0f; 0x6f; 0x74; 0x24; 0x40;
                           (* MOVDQA (%_% xmm6) (Memop Word128 (%% (rsp,64))) *)
  0x66; 0x0f; 0x6f; 0x7c; 0x24; 0x50;
                           (* MOVDQA (%_% xmm7) (Memop Word128 (%% (rsp,80))) *)
  0x48; 0x83; 0xfa; 0x08;  (* CMP (% rdx) (Imm8 (word 8)) *)
  0x0f; 0x82; 0x3a; 0x04; 0x00; 0x00;
                           (* JB (Imm32 (word 1082)) *)
  0x48; 0x8d; 0x89; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rcx) (%% (rcx,128)) *)
  0x48; 0x83; 0xea; 0x08;  (* SUB (% rdx) (Imm8 (word 8)) *)
  0xeb; 0x05;              (* JMP (Imm8 (word 5)) *)
  0x0f; 0x1f; 0x44; 0x00; 0x00;
                           (* NOP_N (Memop Doubleword (%%% (rax,0,rax))) *)
  0x41; 0x83; 0xc0; 0x08;  (* ADD (% r8d) (Imm8 (word 8)) *)
  0x66; 0x44; 0x0f; 0x6f; 0x44; 0x24; 0x60;
                           (* MOVDQA (%_% xmm8) (Memop Word128 (%% (rsp,96))) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x45; 0x89; 0xc1;        (* MOV (% r9d) (% r8d) *)
  0x66; 0x44; 0x0f; 0x6f; 0x4c; 0x24; 0x70;
                           (* MOVDQA (%_% xmm9) (Memop Word128 (%% (rsp,112))) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x41; 0x0f; 0xc9;        (* BSWAP (% r9d) *)
  0x0f; 0x10; 0x41; 0xa0;  (* MOVUPS (%_% xmm0) (Memop Word128 (%% (rcx,18446744073709551520))) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe1;
                           (* AESENC (%_% xmm4) (%_% xmm1) *)
  0x41; 0x31; 0xe9;        (* XOR (% r9d) (% ebp) *)
  0x90;                    (* NOP *)
  0x66; 0x0f; 0x38; 0xdc; 0xe9;
                           (* AESENC (%_% xmm5) (%_% xmm1) *)
  0x44; 0x89; 0x4c; 0x24; 0x0c;
                           (* MOV (Memop Doubleword (%% (rsp,12))) (% r9d) *)
  0x4d; 0x8d; 0x48; 0x01;  (* LEA (% r9) (%% (r8,1)) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf1;
                           (* AESENC (%_% xmm6) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf9;
                           (* AESENC (%_% xmm7) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc1;
                           (* AESENC (%_% xmm8) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc9;
                           (* AESENC (%_% xmm9) (%_% xmm1) *)
  0x0f; 0x10; 0x49; 0xb0;  (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,18446744073709551536))) *)
  0x41; 0x0f; 0xc9;        (* BSWAP (% r9d) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd0;
                           (* AESENC (%_% xmm2) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd8;
                           (* AESENC (%_% xmm3) (%_% xmm0) *)
  0x41; 0x31; 0xe9;        (* XOR (% r9d) (% ebp) *)
  0x66; 0x90;              (* NOP *)
  0x66; 0x0f; 0x38; 0xdc; 0xe0;
                           (* AESENC (%_% xmm4) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe8;
                           (* AESENC (%_% xmm5) (%_% xmm0) *)
  0x44; 0x89; 0x4c; 0x24; 0x1c;
                           (* MOV (Memop Doubleword (%% (rsp,28))) (% r9d) *)
  0x4d; 0x8d; 0x48; 0x02;  (* LEA (% r9) (%% (r8,2)) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf0;
                           (* AESENC (%_% xmm6) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf8;
                           (* AESENC (%_% xmm7) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc0;
                           (* AESENC (%_% xmm8) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc8;
                           (* AESENC (%_% xmm9) (%_% xmm0) *)
  0x0f; 0x10; 0x41; 0xc0;  (* MOVUPS (%_% xmm0) (Memop Word128 (%% (rcx,18446744073709551552))) *)
  0x41; 0x0f; 0xc9;        (* BSWAP (% r9d) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x41; 0x31; 0xe9;        (* XOR (% r9d) (% ebp) *)
  0x66; 0x90;              (* NOP *)
  0x66; 0x0f; 0x38; 0xdc; 0xe1;
                           (* AESENC (%_% xmm4) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe9;
                           (* AESENC (%_% xmm5) (%_% xmm1) *)
  0x44; 0x89; 0x4c; 0x24; 0x2c;
                           (* MOV (Memop Doubleword (%% (rsp,44))) (% r9d) *)
  0x4d; 0x8d; 0x48; 0x03;  (* LEA (% r9) (%% (r8,3)) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf1;
                           (* AESENC (%_% xmm6) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf9;
                           (* AESENC (%_% xmm7) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc1;
                           (* AESENC (%_% xmm8) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc9;
                           (* AESENC (%_% xmm9) (%_% xmm1) *)
  0x0f; 0x10; 0x49; 0xd0;  (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,18446744073709551568))) *)
  0x41; 0x0f; 0xc9;        (* BSWAP (% r9d) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd0;
                           (* AESENC (%_% xmm2) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd8;
                           (* AESENC (%_% xmm3) (%_% xmm0) *)
  0x41; 0x31; 0xe9;        (* XOR (% r9d) (% ebp) *)
  0x66; 0x90;              (* NOP *)
  0x66; 0x0f; 0x38; 0xdc; 0xe0;
                           (* AESENC (%_% xmm4) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe8;
                           (* AESENC (%_% xmm5) (%_% xmm0) *)
  0x44; 0x89; 0x4c; 0x24; 0x3c;
                           (* MOV (Memop Doubleword (%% (rsp,60))) (% r9d) *)
  0x4d; 0x8d; 0x48; 0x04;  (* LEA (% r9) (%% (r8,4)) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf0;
                           (* AESENC (%_% xmm6) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf8;
                           (* AESENC (%_% xmm7) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc0;
                           (* AESENC (%_% xmm8) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc8;
                           (* AESENC (%_% xmm9) (%_% xmm0) *)
  0x0f; 0x10; 0x41; 0xe0;  (* MOVUPS (%_% xmm0) (Memop Word128 (%% (rcx,18446744073709551584))) *)
  0x41; 0x0f; 0xc9;        (* BSWAP (% r9d) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x41; 0x31; 0xe9;        (* XOR (% r9d) (% ebp) *)
  0x66; 0x90;              (* NOP *)
  0x66; 0x0f; 0x38; 0xdc; 0xe1;
                           (* AESENC (%_% xmm4) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe9;
                           (* AESENC (%_% xmm5) (%_% xmm1) *)
  0x44; 0x89; 0x4c; 0x24; 0x4c;
                           (* MOV (Memop Doubleword (%% (rsp,76))) (% r9d) *)
  0x4d; 0x8d; 0x48; 0x05;  (* LEA (% r9) (%% (r8,5)) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf1;
                           (* AESENC (%_% xmm6) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf9;
                           (* AESENC (%_% xmm7) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc1;
                           (* AESENC (%_% xmm8) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc9;
                           (* AESENC (%_% xmm9) (%_% xmm1) *)
  0x0f; 0x10; 0x49; 0xf0;  (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,18446744073709551600))) *)
  0x41; 0x0f; 0xc9;        (* BSWAP (% r9d) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd0;
                           (* AESENC (%_% xmm2) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd8;
                           (* AESENC (%_% xmm3) (%_% xmm0) *)
  0x41; 0x31; 0xe9;        (* XOR (% r9d) (% ebp) *)
  0x66; 0x90;              (* NOP *)
  0x66; 0x0f; 0x38; 0xdc; 0xe0;
                           (* AESENC (%_% xmm4) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe8;
                           (* AESENC (%_% xmm5) (%_% xmm0) *)
  0x44; 0x89; 0x4c; 0x24; 0x5c;
                           (* MOV (Memop Doubleword (%% (rsp,92))) (% r9d) *)
  0x4d; 0x8d; 0x48; 0x06;  (* LEA (% r9) (%% (r8,6)) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf0;
                           (* AESENC (%_% xmm6) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf8;
                           (* AESENC (%_% xmm7) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc0;
                           (* AESENC (%_% xmm8) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc8;
                           (* AESENC (%_% xmm9) (%_% xmm0) *)
  0x0f; 0x10; 0x01;        (* MOVUPS (%_% xmm0) (Memop Word128 (%% (rcx,0))) *)
  0x41; 0x0f; 0xc9;        (* BSWAP (% r9d) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x41; 0x31; 0xe9;        (* XOR (% r9d) (% ebp) *)
  0x66; 0x90;              (* NOP *)
  0x66; 0x0f; 0x38; 0xdc; 0xe1;
                           (* AESENC (%_% xmm4) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe9;
                           (* AESENC (%_% xmm5) (%_% xmm1) *)
  0x44; 0x89; 0x4c; 0x24; 0x6c;
                           (* MOV (Memop Doubleword (%% (rsp,108))) (% r9d) *)
  0x4d; 0x8d; 0x48; 0x07;  (* LEA (% r9) (%% (r8,7)) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf1;
                           (* AESENC (%_% xmm6) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf9;
                           (* AESENC (%_% xmm7) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc1;
                           (* AESENC (%_% xmm8) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc9;
                           (* AESENC (%_% xmm9) (%_% xmm1) *)
  0x0f; 0x10; 0x49; 0x10;  (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,16))) *)
  0x41; 0x0f; 0xc9;        (* BSWAP (% r9d) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd0;
                           (* AESENC (%_% xmm2) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd8;
                           (* AESENC (%_% xmm3) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe0;
                           (* AESENC (%_% xmm4) (%_% xmm0) *)
  0x41; 0x31; 0xe9;        (* XOR (% r9d) (% ebp) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x17;
                           (* MOVDQU (%_% xmm10) (Memop Word128 (%% (rdi,0))) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe8;
                           (* AESENC (%_% xmm5) (%_% xmm0) *)
  0x44; 0x89; 0x4c; 0x24; 0x7c;
                           (* MOV (Memop Doubleword (%% (rsp,124))) (% r9d) *)
  0x83; 0xf8; 0x0b;        (* CMP (% eax) (Imm8 (word 11)) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf0;
                           (* AESENC (%_% xmm6) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf8;
                           (* AESENC (%_% xmm7) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc0;
                           (* AESENC (%_% xmm8) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc8;
                           (* AESENC (%_% xmm9) (%_% xmm0) *)
  0x0f; 0x10; 0x41; 0x20;  (* MOVUPS (%_% xmm0) (Memop Word128 (%% (rcx,32))) *)
  0x0f; 0x82; 0xc9; 0x00; 0x00; 0x00;
                           (* JB (Imm32 (word 201)) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe1;
                           (* AESENC (%_% xmm4) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe9;
                           (* AESENC (%_% xmm5) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf1;
                           (* AESENC (%_% xmm6) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf9;
                           (* AESENC (%_% xmm7) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc1;
                           (* AESENC (%_% xmm8) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc9;
                           (* AESENC (%_% xmm9) (%_% xmm1) *)
  0x0f; 0x10; 0x49; 0x30;  (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,48))) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd0;
                           (* AESENC (%_% xmm2) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd8;
                           (* AESENC (%_% xmm3) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe0;
                           (* AESENC (%_% xmm4) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe8;
                           (* AESENC (%_% xmm5) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf0;
                           (* AESENC (%_% xmm6) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf8;
                           (* AESENC (%_% xmm7) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc0;
                           (* AESENC (%_% xmm8) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc8;
                           (* AESENC (%_% xmm9) (%_% xmm0) *)
  0x0f; 0x10; 0x41; 0x40;  (* MOVUPS (%_% xmm0) (Memop Word128 (%% (rcx,64))) *)
  0x74; 0x6b;              (* JE (Imm8 (word 107)) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe1;
                           (* AESENC (%_% xmm4) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe9;
                           (* AESENC (%_% xmm5) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf1;
                           (* AESENC (%_% xmm6) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf9;
                           (* AESENC (%_% xmm7) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc1;
                           (* AESENC (%_% xmm8) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc9;
                           (* AESENC (%_% xmm9) (%_% xmm1) *)
  0x0f; 0x10; 0x49; 0x50;  (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,80))) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd0;
                           (* AESENC (%_% xmm2) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd8;
                           (* AESENC (%_% xmm3) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe0;
                           (* AESENC (%_% xmm4) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe8;
                           (* AESENC (%_% xmm5) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf0;
                           (* AESENC (%_% xmm6) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf8;
                           (* AESENC (%_% xmm7) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc0;
                           (* AESENC (%_% xmm8) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc8;
                           (* AESENC (%_% xmm9) (%_% xmm0) *)
  0x0f; 0x10; 0x41; 0x60;  (* MOVUPS (%_% xmm0) (Memop Word128 (%% (rcx,96))) *)
  0xeb; 0x0d;              (* JMP (Imm8 (word 13)) *)
  0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x0f; 0x1f; 0x00;        (* NOP_N (Memop Doubleword (%% (rax,0))) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x5f; 0x10;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rdi,16))) *)
  0x66; 0x44; 0x0f; 0xef; 0xd0;
                           (* PXOR (%_% xmm10) (%_% xmm0) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x67; 0x20;
                           (* MOVDQU (%_% xmm12) (Memop Word128 (%% (rdi,32))) *)
  0x66; 0x44; 0x0f; 0xef; 0xd8;
                           (* PXOR (%_% xmm11) (%_% xmm0) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x6f; 0x30;
                           (* MOVDQU (%_% xmm13) (Memop Word128 (%% (rdi,48))) *)
  0x66; 0x44; 0x0f; 0xef; 0xe0;
                           (* PXOR (%_% xmm12) (%_% xmm0) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x77; 0x40;
                           (* MOVDQU (%_% xmm14) (Memop Word128 (%% (rdi,64))) *)
  0x66; 0x44; 0x0f; 0xef; 0xe8;
                           (* PXOR (%_% xmm13) (%_% xmm0) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x7f; 0x50;
                           (* MOVDQU (%_% xmm15) (Memop Word128 (%% (rdi,80))) *)
  0x66; 0x44; 0x0f; 0xef; 0xf0;
                           (* PXOR (%_% xmm14) (%_% xmm0) *)
  0x0f; 0x18; 0x8f; 0xc0; 0x01; 0x00; 0x00;
                           (* NOP_N (Memop Doubleword (%% (rdi,448))) *)
  0x0f; 0x18; 0x8f; 0x00; 0x02; 0x00; 0x00;
                           (* NOP_N (Memop Doubleword (%% (rdi,512))) *)
  0x66; 0x44; 0x0f; 0xef; 0xf8;
                           (* PXOR (%_% xmm15) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe1;
                           (* AESENC (%_% xmm4) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe9;
                           (* AESENC (%_% xmm5) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf1;
                           (* AESENC (%_% xmm6) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf9;
                           (* AESENC (%_% xmm7) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc1;
                           (* AESENC (%_% xmm8) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc9;
                           (* AESENC (%_% xmm9) (%_% xmm1) *)
  0xf3; 0x0f; 0x6f; 0x4f; 0x60;
                           (* MOVDQU (%_% xmm1) (Memop Word128 (%% (rdi,96))) *)
  0x48; 0x8d; 0xbf; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rdi,128)) *)
  0x66; 0x41; 0x0f; 0x38; 0xdd; 0xd2;
                           (* AESENCLAST (%_% xmm2) (%_% xmm10) *)
  0x66; 0x0f; 0xef; 0xc8;  (* PXOR (%_% xmm1) (%_% xmm0) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x57; 0xf0;
                           (* MOVDQU (%_% xmm10) (Memop Word128 (%% (rdi,18446744073709551600))) *)
  0x66; 0x41; 0x0f; 0x38; 0xdd; 0xdb;
                           (* AESENCLAST (%_% xmm3) (%_% xmm11) *)
  0x66; 0x44; 0x0f; 0xef; 0xd0;
                           (* PXOR (%_% xmm10) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x6f; 0x1c; 0x24;
                           (* MOVDQA (%_% xmm11) (Memop Word128 (%% (rsp,0))) *)
  0x66; 0x41; 0x0f; 0x38; 0xdd; 0xe4;
                           (* AESENCLAST (%_% xmm4) (%_% xmm12) *)
  0x66; 0x41; 0x0f; 0x38; 0xdd; 0xed;
                           (* AESENCLAST (%_% xmm5) (%_% xmm13) *)
  0x66; 0x44; 0x0f; 0x6f; 0x64; 0x24; 0x10;
                           (* MOVDQA (%_% xmm12) (Memop Word128 (%% (rsp,16))) *)
  0x66; 0x44; 0x0f; 0x6f; 0x6c; 0x24; 0x20;
                           (* MOVDQA (%_% xmm13) (Memop Word128 (%% (rsp,32))) *)
  0x66; 0x41; 0x0f; 0x38; 0xdd; 0xf6;
                           (* AESENCLAST (%_% xmm6) (%_% xmm14) *)
  0x66; 0x41; 0x0f; 0x38; 0xdd; 0xff;
                           (* AESENCLAST (%_% xmm7) (%_% xmm15) *)
  0x66; 0x44; 0x0f; 0x6f; 0x74; 0x24; 0x30;
                           (* MOVDQA (%_% xmm14) (Memop Word128 (%% (rsp,48))) *)
  0x66; 0x44; 0x0f; 0x6f; 0x7c; 0x24; 0x40;
                           (* MOVDQA (%_% xmm15) (Memop Word128 (%% (rsp,64))) *)
  0x66; 0x44; 0x0f; 0x38; 0xdd; 0xc1;
                           (* AESENCLAST (%_% xmm8) (%_% xmm1) *)
  0x66; 0x0f; 0x6f; 0x44; 0x24; 0x50;
                           (* MOVDQA (%_% xmm0) (Memop Word128 (%% (rsp,80))) *)
  0x0f; 0x10; 0x49; 0x90;  (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,18446744073709551504))) *)
  0x66; 0x45; 0x0f; 0x38; 0xdd; 0xca;
                           (* AESENCLAST (%_% xmm9) (%_% xmm10) *)
  0x0f; 0x11; 0x16;        (* MOVUPS (Memop Word128 (%% (rsi,0))) (%_% xmm2) *)
  0x66; 0x41; 0x0f; 0x6f; 0xd3;
                           (* MOVDQA (%_% xmm2) (%_% xmm11) *)
  0x0f; 0x11; 0x5e; 0x10;  (* MOVUPS (Memop Word128 (%% (rsi,16))) (%_% xmm3) *)
  0x66; 0x41; 0x0f; 0x6f; 0xdc;
                           (* MOVDQA (%_% xmm3) (%_% xmm12) *)
  0x0f; 0x11; 0x66; 0x20;  (* MOVUPS (Memop Word128 (%% (rsi,32))) (%_% xmm4) *)
  0x66; 0x41; 0x0f; 0x6f; 0xe5;
                           (* MOVDQA (%_% xmm4) (%_% xmm13) *)
  0x0f; 0x11; 0x6e; 0x30;  (* MOVUPS (Memop Word128 (%% (rsi,48))) (%_% xmm5) *)
  0x66; 0x41; 0x0f; 0x6f; 0xee;
                           (* MOVDQA (%_% xmm5) (%_% xmm14) *)
  0x0f; 0x11; 0x76; 0x40;  (* MOVUPS (Memop Word128 (%% (rsi,64))) (%_% xmm6) *)
  0x66; 0x41; 0x0f; 0x6f; 0xf7;
                           (* MOVDQA (%_% xmm6) (%_% xmm15) *)
  0x0f; 0x11; 0x7e; 0x50;  (* MOVUPS (Memop Word128 (%% (rsi,80))) (%_% xmm7) *)
  0x66; 0x0f; 0x6f; 0xf8;  (* MOVDQA (%_% xmm7) (%_% xmm0) *)
  0x44; 0x0f; 0x11; 0x46; 0x60;
                           (* MOVUPS (Memop Word128 (%% (rsi,96))) (%_% xmm8) *)
  0x44; 0x0f; 0x11; 0x4e; 0x70;
                           (* MOVUPS (Memop Word128 (%% (rsi,112))) (%_% xmm9) *)
  0x48; 0x8d; 0xb6; 0x80; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsi,128)) *)
  0x48; 0x83; 0xea; 0x08;  (* SUB (% rdx) (Imm8 (word 8)) *)
  0x0f; 0x83; 0xe6; 0xfb; 0xff; 0xff;
                           (* JAE (Imm32 (word 4294966246)) *)
  0x48; 0x83; 0xc2; 0x08;  (* ADD (% rdx) (Imm8 (word 8)) *)
  0x0f; 0x84; 0xb2; 0x01; 0x00; 0x00;
                           (* JE (Imm32 (word 434)) *)
  0x48; 0x8d; 0x49; 0x80;  (* LEA (% rcx) (%% (rcx,18446744073709551488)) *)
  0x48; 0x8d; 0x49; 0x10;  (* LEA (% rcx) (%% (rcx,16)) *)
  0x48; 0x83; 0xfa; 0x04;  (* CMP (% rdx) (Imm8 (word 4)) *)
  0x0f; 0x82; 0x4a; 0x01; 0x00; 0x00;
                           (* JB (Imm32 (word 330)) *)
  0x0f; 0x84; 0xc4; 0x00; 0x00; 0x00;
                           (* JE (Imm32 (word 196)) *)
  0xc1; 0xe0; 0x04;        (* SHL (% eax) (Imm8 (word 4)) *)
  0x66; 0x44; 0x0f; 0x6f; 0x44; 0x24; 0x60;
                           (* MOVDQA (%_% xmm8) (Memop Word128 (%% (rsp,96))) *)
  0x66; 0x45; 0x0f; 0xef; 0xc9;
                           (* PXOR (%_% xmm9) (%_% xmm9) *)
  0x0f; 0x10; 0x41; 0x10;  (* MOVUPS (%_% xmm0) (Memop Word128 (%% (rcx,16))) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x48; 0x8d; 0x4c; 0x01; 0x10;
                           (* LEA (% rcx) (%%%% (rcx,0,rax,&16)) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe1;
                           (* AESENC (%_% xmm4) (%_% xmm1) *)
  0x48; 0x83; 0xc0; 0x10;  (* ADD (% rax) (Imm8 (word 16)) *)
  0x44; 0x0f; 0x10; 0x17;  (* MOVUPS (%_% xmm10) (Memop Word128 (%% (rdi,0))) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe9;
                           (* AESENC (%_% xmm5) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf1;
                           (* AESENC (%_% xmm6) (%_% xmm1) *)
  0x44; 0x0f; 0x10; 0x5f; 0x10;
                           (* MOVUPS (%_% xmm11) (Memop Word128 (%% (rdi,16))) *)
  0x44; 0x0f; 0x10; 0x67; 0x20;
                           (* MOVUPS (%_% xmm12) (Memop Word128 (%% (rdi,32))) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf9;
                           (* AESENC (%_% xmm7) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc1;
                           (* AESENC (%_% xmm8) (%_% xmm1) *)
  0xe8; 0x38; 0x02; 0x00; 0x00;
                           (* CALL (Imm32 (word 568)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x6f; 0x30;
                           (* MOVDQU (%_% xmm13) (Memop Word128 (%% (rdi,48))) *)
  0x66; 0x41; 0x0f; 0xef; 0xd2;
                           (* PXOR (%_% xmm2) (%_% xmm10) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x57; 0x40;
                           (* MOVDQU (%_% xmm10) (Memop Word128 (%% (rdi,64))) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x0f; 0x7f; 0x16;  (* MOVDQU (Memop Word128 (%% (rsi,0))) (%_% xmm2) *)
  0x66; 0x41; 0x0f; 0xef; 0xe4;
                           (* PXOR (%_% xmm4) (%_% xmm12) *)
  0xf3; 0x0f; 0x7f; 0x5e; 0x10;
                           (* MOVDQU (Memop Word128 (%% (rsi,16))) (%_% xmm3) *)
  0x66; 0x41; 0x0f; 0xef; 0xed;
                           (* PXOR (%_% xmm5) (%_% xmm13) *)
  0xf3; 0x0f; 0x7f; 0x66; 0x20;
                           (* MOVDQU (Memop Word128 (%% (rsi,32))) (%_% xmm4) *)
  0x66; 0x41; 0x0f; 0xef; 0xf2;
                           (* PXOR (%_% xmm6) (%_% xmm10) *)
  0xf3; 0x0f; 0x7f; 0x6e; 0x30;
                           (* MOVDQU (Memop Word128 (%% (rsi,48))) (%_% xmm5) *)
  0xf3; 0x0f; 0x7f; 0x76; 0x40;
                           (* MOVDQU (Memop Word128 (%% (rsi,64))) (%_% xmm6) *)
  0x48; 0x83; 0xfa; 0x06;  (* CMP (% rdx) (Imm8 (word 6)) *)
  0x0f; 0x82; 0xfd; 0x00; 0x00; 0x00;
                           (* JB (Imm32 (word 253)) *)
  0x44; 0x0f; 0x10; 0x5f; 0x50;
                           (* MOVUPS (%_% xmm11) (Memop Word128 (%% (rdi,80))) *)
  0x41; 0x0f; 0x57; 0xfb;  (* PXOR (%_% xmm7) (%_% xmm11) *)
  0x0f; 0x11; 0x7e; 0x50;  (* MOVUPS (Memop Word128 (%% (rsi,80))) (%_% xmm7) *)
  0x0f; 0x84; 0xea; 0x00; 0x00; 0x00;
                           (* JE (Imm32 (word 234)) *)
  0x44; 0x0f; 0x10; 0x67; 0x60;
                           (* MOVUPS (%_% xmm12) (Memop Word128 (%% (rdi,96))) *)
  0x45; 0x0f; 0x57; 0xc4;  (* PXOR (%_% xmm8) (%_% xmm12) *)
  0x44; 0x0f; 0x11; 0x46; 0x60;
                           (* MOVUPS (Memop Word128 (%% (rsi,96))) (%_% xmm8) *)
  0xe9; 0xd7; 0x00; 0x00; 0x00;
                           (* JMP (Imm32 (word 215)) *)
  0x90;                    (* NOP *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x48; 0x8d; 0x49; 0x10;  (* LEA (% rcx) (%% (rcx,16)) *)
  0xff; 0xc8;              (* DEC (% eax) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe1;
                           (* AESENC (%_% xmm4) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe9;
                           (* AESENC (%_% xmm5) (%_% xmm1) *)
  0x0f; 0x10; 0x09;        (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,0))) *)
  0x75; 0xe1;              (* JNE (Imm8 (word 225)) *)
  0x66; 0x0f; 0x38; 0xdd; 0xd1;
                           (* AESENCLAST (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdd; 0xd9;
                           (* AESENCLAST (%_% xmm3) (%_% xmm1) *)
  0x44; 0x0f; 0x10; 0x17;  (* MOVUPS (%_% xmm10) (Memop Word128 (%% (rdi,0))) *)
  0x44; 0x0f; 0x10; 0x5f; 0x10;
                           (* MOVUPS (%_% xmm11) (Memop Word128 (%% (rdi,16))) *)
  0x66; 0x0f; 0x38; 0xdd; 0xe1;
                           (* AESENCLAST (%_% xmm4) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdd; 0xe9;
                           (* AESENCLAST (%_% xmm5) (%_% xmm1) *)
  0x44; 0x0f; 0x10; 0x67; 0x20;
                           (* MOVUPS (%_% xmm12) (Memop Word128 (%% (rdi,32))) *)
  0x44; 0x0f; 0x10; 0x6f; 0x30;
                           (* MOVUPS (%_% xmm13) (Memop Word128 (%% (rdi,48))) *)
  0x41; 0x0f; 0x57; 0xd2;  (* PXOR (%_% xmm2) (%_% xmm10) *)
  0x0f; 0x11; 0x16;        (* MOVUPS (Memop Word128 (%% (rsi,0))) (%_% xmm2) *)
  0x41; 0x0f; 0x57; 0xdb;  (* PXOR (%_% xmm3) (%_% xmm11) *)
  0x0f; 0x11; 0x5e; 0x10;  (* MOVUPS (Memop Word128 (%% (rsi,16))) (%_% xmm3) *)
  0x66; 0x41; 0x0f; 0xef; 0xe4;
                           (* PXOR (%_% xmm4) (%_% xmm12) *)
  0xf3; 0x0f; 0x7f; 0x66; 0x20;
                           (* MOVDQU (Memop Word128 (%% (rsi,32))) (%_% xmm4) *)
  0x66; 0x41; 0x0f; 0xef; 0xed;
                           (* PXOR (%_% xmm5) (%_% xmm13) *)
  0xf3; 0x0f; 0x7f; 0x6e; 0x30;
                           (* MOVDQU (Memop Word128 (%% (rsi,48))) (%_% xmm5) *)
  0xeb; 0x6b;              (* JMP (Imm8 (word 107)) *)
  0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x90;                    (* NOP *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x48; 0x8d; 0x49; 0x10;  (* LEA (% rcx) (%% (rcx,16)) *)
  0xff; 0xc8;              (* DEC (% eax) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe1;
                           (* AESENC (%_% xmm4) (%_% xmm1) *)
  0x0f; 0x10; 0x09;        (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,0))) *)
  0x75; 0xe6;              (* JNE (Imm8 (word 230)) *)
  0x66; 0x0f; 0x38; 0xdd; 0xd1;
                           (* AESENCLAST (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdd; 0xd9;
                           (* AESENCLAST (%_% xmm3) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdd; 0xe1;
                           (* AESENCLAST (%_% xmm4) (%_% xmm1) *)
  0x44; 0x0f; 0x10; 0x17;  (* MOVUPS (%_% xmm10) (Memop Word128 (%% (rdi,0))) *)
  0x41; 0x0f; 0x57; 0xd2;  (* PXOR (%_% xmm2) (%_% xmm10) *)
  0x0f; 0x11; 0x16;        (* MOVUPS (Memop Word128 (%% (rsi,0))) (%_% xmm2) *)
  0x48; 0x83; 0xfa; 0x02;  (* CMP (% rdx) (Imm8 (word 2)) *)
  0x72; 0x1c;              (* JB (Imm8 (word 28)) *)
  0x44; 0x0f; 0x10; 0x5f; 0x10;
                           (* MOVUPS (%_% xmm11) (Memop Word128 (%% (rdi,16))) *)
  0x41; 0x0f; 0x57; 0xdb;  (* PXOR (%_% xmm3) (%_% xmm11) *)
  0x0f; 0x11; 0x5e; 0x10;  (* MOVUPS (Memop Word128 (%% (rsi,16))) (%_% xmm3) *)
  0x74; 0x0d;              (* JE (Imm8 (word 13)) *)
  0x44; 0x0f; 0x10; 0x67; 0x20;
                           (* MOVUPS (%_% xmm12) (Memop Word128 (%% (rdi,32))) *)
  0x41; 0x0f; 0x57; 0xe4;  (* PXOR (%_% xmm4) (%_% xmm12) *)
  0x0f; 0x11; 0x66; 0x20;  (* MOVUPS (Memop Word128 (%% (rsi,32))) (%_% xmm4) *)
  0x0f; 0x57; 0xc0;        (* PXOR (%_% xmm0) (%_% xmm0) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x66; 0x0f; 0xef; 0xc9;  (* PXOR (%_% xmm1) (%_% xmm1) *)
  0x66; 0x0f; 0xef; 0xd2;  (* PXOR (%_% xmm2) (%_% xmm2) *)
  0x66; 0x0f; 0xef; 0xdb;  (* PXOR (%_% xmm3) (%_% xmm3) *)
  0x66; 0x0f; 0xef; 0xe4;  (* PXOR (%_% xmm4) (%_% xmm4) *)
  0x66; 0x0f; 0xef; 0xed;  (* PXOR (%_% xmm5) (%_% xmm5) *)
  0x66; 0x0f; 0xef; 0xf6;  (* PXOR (%_% xmm6) (%_% xmm6) *)
  0x66; 0x0f; 0xef; 0xff;  (* PXOR (%_% xmm7) (%_% xmm7) *)
  0x0f; 0x29; 0x04; 0x24;  (* MOVAPS (Memop Word128 (%% (rsp,0))) (%_% xmm0) *)
  0x66; 0x45; 0x0f; 0xef; 0xc0;
                           (* PXOR (%_% xmm8) (%_% xmm8) *)
  0x0f; 0x29; 0x44; 0x24; 0x10;
                           (* MOVAPS (Memop Word128 (%% (rsp,16))) (%_% xmm0) *)
  0x66; 0x45; 0x0f; 0xef; 0xc9;
                           (* PXOR (%_% xmm9) (%_% xmm9) *)
  0x0f; 0x29; 0x44; 0x24; 0x20;
                           (* MOVAPS (Memop Word128 (%% (rsp,32))) (%_% xmm0) *)
  0x66; 0x45; 0x0f; 0xef; 0xd2;
                           (* PXOR (%_% xmm10) (%_% xmm10) *)
  0x0f; 0x29; 0x44; 0x24; 0x30;
                           (* MOVAPS (Memop Word128 (%% (rsp,48))) (%_% xmm0) *)
  0x66; 0x45; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm11) (%_% xmm11) *)
  0x0f; 0x29; 0x44; 0x24; 0x40;
                           (* MOVAPS (Memop Word128 (%% (rsp,64))) (%_% xmm0) *)
  0x66; 0x45; 0x0f; 0xef; 0xe4;
                           (* PXOR (%_% xmm12) (%_% xmm12) *)
  0x0f; 0x29; 0x44; 0x24; 0x50;
                           (* MOVAPS (Memop Word128 (%% (rsp,80))) (%_% xmm0) *)
  0x66; 0x45; 0x0f; 0xef; 0xed;
                           (* PXOR (%_% xmm13) (%_% xmm13) *)
  0x0f; 0x29; 0x44; 0x24; 0x60;
                           (* MOVAPS (Memop Word128 (%% (rsp,96))) (%_% xmm0) *)
  0x66; 0x45; 0x0f; 0xef; 0xf6;
                           (* PXOR (%_% xmm14) (%_% xmm14) *)
  0x0f; 0x29; 0x44; 0x24; 0x70;
                           (* MOVAPS (Memop Word128 (%% (rsp,112))) (%_% xmm0) *)
  0x66; 0x45; 0x0f; 0xef; 0xff;
                           (* PXOR (%_% xmm15) (%_% xmm15) *)
  0x49; 0x8b; 0x6b; 0xf8;  (* MOV (% rbp) (Memop Quadword (%% (r11,18446744073709551608))) *)
  0x49; 0x8d; 0x23;        (* LEA (% rsp) (%% (r11,0)) *)
  0xf3; 0xc3;              (* RET *)
  0x90;                    (* NOP *)
  0x0f; 0x10; 0x01;        (* MOVUPS (%_% xmm0) (Memop Word128 (%% (rcx,0))) *)
  0xc1; 0xe0; 0x04;        (* SHL (% eax) (Imm8 (word 4)) *)
  0x0f; 0x10; 0x49; 0x10;  (* MOVUPS (%_% xmm1) (Memop Word128 (%% (rcx,16))) *)
  0x0f; 0x57; 0xd0;        (* PXOR (%_% xmm2) (%_% xmm0) *)
  0x0f; 0x57; 0xd8;        (* PXOR (%_% xmm3) (%_% xmm0) *)
  0x66; 0x0f; 0xef; 0xe0;  (* PXOR (%_% xmm4) (%_% xmm0) *)
  0x66; 0x0f; 0xef; 0xe8;  (* PXOR (%_% xmm5) (%_% xmm0) *)
  0x66; 0x0f; 0xef; 0xf0;  (* PXOR (%_% xmm6) (%_% xmm0) *)
  0x48; 0x8d; 0x4c; 0x01; 0x20;
                           (* LEA (% rcx) (%%%% (rcx,0,rax,&32)) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0xef; 0xf8;  (* PXOR (%_% xmm7) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0xef; 0xc0;
                           (* PXOR (%_% xmm8) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0xef; 0xc8;
                           (* PXOR (%_% xmm9) (%_% xmm0) *)
  0x0f; 0x10; 0x04; 0x01;  (* MOVUPS (%_% xmm0) (Memop Word128 (%%% (rcx,0,rax))) *)
  0x48; 0x83; 0xc0; 0x10;  (* ADD (% rax) (Imm8 (word 16)) *)
  0xeb; 0x14;              (* JMP (Imm8 (word 20)) *)
  0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00;
                           (* NOP_N (Memop Word (%%% (rax,0,rax))) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe1;
                           (* AESENC (%_% xmm4) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe9;
                           (* AESENC (%_% xmm5) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf1;
                           (* AESENC (%_% xmm6) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf9;
                           (* AESENC (%_% xmm7) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc1;
                           (* AESENC (%_% xmm8) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc9;
                           (* AESENC (%_% xmm9) (%_% xmm1) *)
  0x0f; 0x10; 0x0c; 0x01;  (* MOVUPS (%_% xmm1) (Memop Word128 (%%% (rcx,0,rax))) *)
  0x48; 0x83; 0xc0; 0x20;  (* ADD (% rax) (Imm8 (word 32)) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd0;
                           (* AESENC (%_% xmm2) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd8;
                           (* AESENC (%_% xmm3) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe0;
                           (* AESENC (%_% xmm4) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe8;
                           (* AESENC (%_% xmm5) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf0;
                           (* AESENC (%_% xmm6) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf8;
                           (* AESENC (%_% xmm7) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc0;
                           (* AESENC (%_% xmm8) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc8;
                           (* AESENC (%_% xmm9) (%_% xmm0) *)
  0x0f; 0x10; 0x44; 0x01; 0xf0;
                           (* MOVUPS (%_% xmm0) (Memop Word128 (%%%% (rcx,0,rax,-- &16))) *)
  0x75; 0x9d;              (* JNE (Imm8 (word 157)) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd1;
                           (* AESENC (%_% xmm2) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xd9;
                           (* AESENC (%_% xmm3) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe1;
                           (* AESENC (%_% xmm4) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xe9;
                           (* AESENC (%_% xmm5) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf1;
                           (* AESENC (%_% xmm6) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdc; 0xf9;
                           (* AESENC (%_% xmm7) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc1;
                           (* AESENC (%_% xmm8) (%_% xmm1) *)
  0x66; 0x44; 0x0f; 0x38; 0xdc; 0xc9;
                           (* AESENC (%_% xmm9) (%_% xmm1) *)
  0x66; 0x0f; 0x38; 0xdd; 0xd0;
                           (* AESENCLAST (%_% xmm2) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdd; 0xd8;
                           (* AESENCLAST (%_% xmm3) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdd; 0xe0;
                           (* AESENCLAST (%_% xmm4) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdd; 0xe8;
                           (* AESENCLAST (%_% xmm5) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdd; 0xf0;
                           (* AESENCLAST (%_% xmm6) (%_% xmm0) *)
  0x66; 0x0f; 0x38; 0xdd; 0xf8;
                           (* AESENCLAST (%_% xmm7) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdd; 0xc0;
                           (* AESENCLAST (%_% xmm8) (%_% xmm0) *)
  0x66; 0x44; 0x0f; 0x38; 0xdd; 0xc8;
                           (* AESENCLAST (%_% xmm9) (%_% xmm0) *)
  0xf3; 0xc3               (* RET *)
];;

let AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC =
  X86_MK_EXEC_RULE aes_hw_ctr32_encrypt_blocks_mc;;

(* ------------------------------------------------------------------------- *)
(* Counter blocks and the output.                                            *)
(* ------------------------------------------------------------------------- *)

let CODE_LEN = 0x8b9;;

(* The 32-bit counter of the counter block i after iv, before its bytes are
   reversed into the block. *)
let ctr_count = new_definition
 `ctr_count (iv:int128) (i:num) : int32 =
    word_add (word_bytereverse (word_subword iv (96,32):int32)) (word i)`;;

(* The counter block i xored with the first round key, as the code keeps the
   counter blocks, in its frame and in the registers. *)
let ctr_slot = new_definition
 `ctr_slot (ks:int128 list) (iv:int128) (i:num) =
    word_xor (aes_ctr32_block iv i) (EL 0 ks)`;;

(* The output block i: the cipher of counter block i xored with input block i. *)
let ctr_out = new_definition
 `ctr_out ks iv (inp:num->int128) i =
    word_xor (aes_hw_encrypt ks (aes_ctr32_block iv i)) (inp i)`;;

let AES_CTR32_BLOCK_0 = prove
 (`!iv. aes_ctr32_block iv 0 = iv`,
  REWRITE_TAC[aes_ctr32_block; WORD_ADD_0] THEN CONV_TAC WORD_BLAST);;

(* The loop's last round xors the input block into AESENCLAST's round key. *)
let AESENCLAST_XOR = prove
 (`!s k x:int128. aesenclast s (word_xor x k) = word_xor (aesenclast s k) x`,
  REWRITE_TAC[aesenclast] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT GEN_TAC THEN CONV_TAC WORD_BITWISE_RULE);;

(* The one-block path, from the entry to the return at 0x7ad. *)
let ONE_GOAL = `!key ks r buf iv x ivec pc.
  r IN {9,11,13} /\ LENGTH (ks:int128 list) = r + 2 /\
  nonoverlapping (buf:int64,16) (key:int64,16 * (r + 2)) /\
  nonoverlapping (buf,16) (word pc,0x8b9)
  ==> ensures x86
   (\s. bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
        read RIP s = word pc /\
        read RDI s = buf /\ read RSI s = buf /\ read RDX s = word 1 /\
        read RCX s = key /\ read R8 s = ivec /\
        read (memory :> bytes32(word_add key (word 240))) s = word r /\
        read (memory :> bytes(key,16 * (r + 2))) s = aes_key_num ks /\
        read (memory :> bytes128 ivec) s = iv /\
        read (memory :> bytes128 buf) s = x)
   (\s. read RIP s = word(pc + 0x7ad) /\
        read (memory :> bytes128 buf) s = word_xor (aes_hw_encrypt ks iv) x)
   (MAYCHANGE [RIP; RCX; RDX] ,,
    MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
    MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes(buf,16)] ,,
    MAYCHANGE [events])`;;

let CTR_ONE = time prove(ONE_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  KEY_CASES_TAC THEN ENSURES_INIT_TAC "s0" THEN GHOST_YMMS_TAC THEN
  X86_XSTEPS_UNTIL_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC 0x7ad 1 THEN
  XMMS_OF_YMMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The frame's counter slots, which the code rewrites a 32-bit word at a time. *)
(* ------------------------------------------------------------------------- *)

let SUBWORDS_JOIN3 = prove
 (`!(x:int64) (y:int32) (z:int32).
     word_subword (word_join (word_join z y:int64) x:int128) (0,64):int64 = x /\
     word_subword (word_join (word_join z y:int64) x:int128) (64,32):int32 = y /\
     word_subword (word_join (word_join z y:int64) x:int128) (96,32):int32 = z`,
  CONV_TAC WORD_BLAST);;

let READ_SLOT_MERGE = prove
 (`!(a:int64) (s:x86state) x y z.
     read (memory :> bytes64 a) s = x /\
     read (memory :> bytes32 (word_add a (word 8))) s = y /\
     read (memory :> bytes32 (word_add a (word 12))) s = z
     ==> read (memory :> bytes128 a) s = word_join (word_join z y:int64) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[]);;

let READ_SLOT_SPLIT = prove
 (`!(a:int64) (s:x86state) (v:int128).
     read (memory :> bytes128 a) s = v
     ==> read (memory :> bytes64 a) s = word_subword v (0,64) /\
         read (memory :> bytes32 (word_add a (word 8))) s = word_subword v (64,32) /\
         read (memory :> bytes32 (word_add a (word 12))) s = word_subword v (96,32)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`a:int64`; `s:x86state`;
                `read (memory :> bytes64 a) s`;
                `read (memory :> bytes32 (word_add a (word 8))) s`;
                `read (memory :> bytes32 (word_add a (word 12))) s`] READ_SLOT_MERGE) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SUBWORDS_JOIN3]);;

(* The frame's eight counter slots, holding ctr_slot of j to j + 7. *)
let slots_tm j =
  list_mk_conj(map (fun k ->
    let a = if k = 0 then "fp" else Printf.sprintf "word_add fp (word %d)" (16 * k)
    and i = if k = 0 then j else Printf.sprintf "%s + %d" j k in
    parse_term(Printf.sprintf
      "read (memory :> bytes128 (%s)) (s:x86state) = ctr_slot ks iv (%s)" a i))
   (0--7));;

let PRE_GOAL = list_mk_forall
 ([`key:int64`; `ks:int128 list`; `r:num`; `n:num`; `iv:int128`; `ivec:int64`;
   `pc:num`; `stackpointer:int64`; `rbp0:int64`; `fp:int64`],
  mk_imp
  (`r IN {9,11,13} /\ LENGTH (ks:int128 list) = r + 2 /\
    word_and (word_sub (word_sub stackpointer (word 8)) (word 128))
             (word 18446744073709551600) = fp /\
    ALL (nonoverlapping (fp:int64,128))
        [(key:int64,256); (ivec:int64,16); (word pc,0x8b9);
         (word_sub stackpointer (word 8),8)] /\
    ALL (nonoverlapping (word_sub stackpointer (word 8),8))
        [(key,256); (ivec,16); (word pc,0x8b9)]`,
   list_mk_icomb "ensures"
   [`x86`;
    `\s. bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
         read RIP s = word(pc + 0x60) /\ read RSP s = stackpointer /\
         read RBP s = rbp0 /\ read RDX s = word n /\
         read RCX s = key /\ read R8 s = ivec /\
         read (memory :> bytes32(word_add key (word 240))) s = word r /\
         read (memory :> bytes(key,16 * (r + 2))) s = aes_key_num ks /\
         read (memory :> bytes128 ivec) s = iv`;
    mk_abs(`s:x86state`, mk_conj(
    `read RIP s = word(pc + 0x144) /\
         read RSP s = fp /\ read R11 s = stackpointer /\
         read (memory :> bytes64(word_sub stackpointer (word 8))) s = rbp0 /\
         read RDX s = word n /\ read RCX s = key /\ read RAX s = word r /\
         read RBP s = word_zx(word_subword (EL 0 ks) (96,32):int32) /\
         read R8 s = word_zx(ctr_count iv 0) /\
         read XMM1 s = EL 1 ks /\
         read XMM2 s = ctr_slot ks iv 0 /\ read XMM3 s = ctr_slot ks iv 1 /\
         read XMM4 s = ctr_slot ks iv 2 /\ read XMM5 s = ctr_slot ks iv 3 /\
         read XMM6 s = ctr_slot ks iv 4 /\ read XMM7 s = ctr_slot ks iv 5`,
    slots_tm "0"));
    `MAYCHANGE [RIP; RSP; RAX; RDX; R8; R9; R10; R11; RBP] ,,
     MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(fp,128);
                memory :> bytes(word_sub stackpointer (word 8),8)] ,,
     MAYCHANGE [events]`]));;

let slot_addr off =
  if off = 0 then `fp:int64`
  else mk_comb(mk_comb(`word_add:int64->int64->int64`, `fp:int64`),
               mk_comb(`word:num->int64`, mk_small_numeral off));;

let ADDR_NORM_CONV t =
  if can (term_match [] `word_add (word_add (a:int64) (word m)) (word n)`) t
  then (REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC NUM_REDUCE_CONV) t
  else failwith "ADDR_NORM_CONV";;

let ADDR_NORM_RULE = CONV_RULE(ONCE_DEPTH_CONV ADDR_NORM_CONV);;

(* The assumption about the current state that reads c at the address a. *)
let find_read pat a (asl,w) =
  let s = rand w in
  snd(find (fun (_,th) ->
    try let i = term_match [] pat (concl th) in
        instantiate i `a:int64` = a && instantiate i `s:x86state` = s
    with Failure _ -> false) asl);;

(* Splits the slot at fp + off in the current state into its low 64 bits and
   its two high 32-bit words, keeping it whole too. *)
let SLOT_SPLIT_TAC off (asl,w as g) =
  let th = find_read `read (memory :> bytes128 a) s = v` (slot_addr off) g in
  STRIP_ASSUME_TAC(ADDR_NORM_RULE(MATCH_MP READ_SLOT_SPLIT th)) g;;

(* The slot at fp + off whole again, from its three parts. *)
let SLOT_MERGE_TAC off (asl,w as g) =
  let a = slot_addr off in
  let t0 = find_read `read (memory :> bytes64 a) s = v` a g
  and t8 = find_read `read (memory :> bytes32 a) s = v` (slot_addr (off + 8)) g
  and t12 = find_read `read (memory :> bytes32 a) s = v` (slot_addr (off + 12)) g in
  let unnorm k = SYM(ADDR_NORM_CONV(mk_comb(mk_comb(`word_add:int64->int64->int64`, a),
                                            mk_comb(`word:num->int64`, mk_small_numeral k)))) in
  let fix k th = if off = 0 then th else CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV(fun t ->
                   if t = lhs(concl(unnorm k)) then unnorm k else failwith ""))) th in
  ASSUME_TAC(MATCH_MP READ_SLOT_MERGE (CONJ t0 (CONJ (fix 8 t8) (fix 12 t12)))) g;;

let ALIGNED_AND_16 = prove
 (`!x:int64. aligned 16 (word_and x (word 18446744073709551600))`,
  GEN_TAC THEN REWRITE_TAC[aligned; VAL_ALIGN_16; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIVIDES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `val(x:int64) - val x MOD 16 = 16 * val x DIV 16` SUBST1_TAC THENL
   [MP_TAC(SPECL [`val(x:int64)`; `16`] DIVISION) THEN ARITH_TAC;
    REWRITE_TAC[MOD_MULT]]);;

(* aligned 16 fp, from the frame's definition among the assumptions. *)
let FP_ALIGNED_TAC =
  FIRST_ASSUM(fun th ->
    if can (term_match [] `word_and (x:int64) (word 18446744073709551600) = fp`) (concl th)
    then ASSUME_TAC(REWRITE_RULE[th] (SPEC (lhand(lhand(concl th))) ALIGNED_AND_16))
    else failwith "FP_ALIGNED_TAC");;

let WORD_ZX_ZX_32 = prove
 (`!x:int32. word_zx (word_zx x:int64):int32 = x`,
  CONV_TAC WORD_BLAST);;

let WORD_ZX_ADD_32 = prove
 (`!(x:int32) k. word_zx (word_add (word_zx x:int64) (word k)):int32 = word_add x (word k)`,
  SIMP_TAC[WORD_ZX_ADD; WORD_ZX_WORD_SIMPLE; WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]);;

let CTR_COUNT_0 = prove
 (`!iv. word_bytereverse (word_subword iv (96,32):int32) = ctr_count iv 0`,
  REWRITE_TAC[ctr_count; WORD_ADD_0]);;

let CTR_COUNT_ADD = prove
 (`!iv i k. word_add (ctr_count iv i) (word k) = ctr_count iv (i + k)`,
  REWRITE_TAC[ctr_count; WORD_ADD; WORD_ADD_ASSOC]);;

let AES_CTR32_BLOCK_COUNT = prove
 (`!iv i. aes_ctr32_block iv i =
          word_join (word_bytereverse (ctr_count iv i)) (word_subword iv (0,96):96 word)`,
  REWRITE_TAC[aes_ctr32_block; ctr_count]);;

(* The counter block i xored with k0, as the code forms it from the first
   counter block's: the top word replaced, by PINSRD or a 32-bit store. *)
let SLOT_INSERT = prove
 (`!ks iv i. word_insert (word_xor iv (EL 0 ks)) (96,32)
               (word_xor (word_bytereverse (ctr_count iv i))
                         (word_subword (EL 0 ks) (96,32)):int32) =
             ctr_slot ks iv i`,
  REWRITE_TAC[ctr_slot; AES_CTR32_BLOCK_COUNT] THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`word_bytereverse (ctr_count iv i):int32`, `c:int32`) THEN
  CONV_TAC WORD_BLAST);;

let SLOT_JOIN = prove
 (`!ks iv i m.
     word_join (word_join (word_xor (word_bytereverse (ctr_count iv i))
                                    (word_subword (EL 0 ks) (96,32)):int32)
                          (word_subword (word_xor iv (EL 0 ks)) (64,32):int32):int64)
               (word_subword (word_xor iv (EL 0 ks)) (0,64):int64) =
     ctr_slot ks iv i /\
     word_join (word_join (word_xor (word_bytereverse (ctr_count iv i))
                                    (word_subword (EL 0 ks) (96,32)):int32)
                          (word_subword (ctr_slot ks iv m) (64,32):int32):int64)
               (word_subword (ctr_slot ks iv m) (0,64):int64) =
     ctr_slot ks iv i`,
  REWRITE_TAC[ctr_slot; AES_CTR32_BLOCK_COUNT] THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`word_bytereverse (ctr_count iv i):int32`, `c:int32`) THEN
  SPEC_TAC(`word_bytereverse (ctr_count iv m):int32`, `d:int32`) THEN
  CONV_TAC WORD_BLAST);;

let CTR_SLOT_0 = prove
 (`!ks iv. word_xor iv (EL 0 ks) = ctr_slot ks iv 0`,
  REWRITE_TAC[ctr_slot; AES_CTR32_BLOCK_0]);;

let CTR_NORM_RULE =
  CONV_RULE(REWRITE_CONV[WORD_ZX_ZX_32; WORD_ZX_ADD_32; CTR_COUNT_0] THENC
            REWRITE_CONV[CTR_COUNT_ADD; GSYM ADD_ASSOC] THENC
            ONCE_DEPTH_CONV NUM_ADD_CONV THENC
            REWRITE_CONV[SLOT_INSERT; SLOT_JOIN; ADD_CLAUSES]);;

let CTR_NORM_TAC = RULE_ASSUM_TAC CTR_NORM_RULE;;

let SPLIT_READ_TAC pat =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP READ_SLOT_SPLIT o
              check (fun th -> can (term_match [] pat) (concl th)));;

let CTR_PRE = time prove(PRE_GOAL,
  REWRITE_TAC[ALL; SOME_FLAGS; IMP_CONJ] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FP_ALIGNED_TAC THEN KEY_CASES_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SPLIT_READ_TAC `read (memory :> bytes128 ivec) s0 = iv` THEN
  SPLIT_READ_TAC `read (memory :> bytes128 key) s0 = EL 0 ks` THEN
  GHOST_YMMS_TAC THEN
  X86_XSTEPS_UNTIL_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC 0x100 1 THEN
  MAP_EVERY SLOT_SPLIT_TAC [64;80;96;112] THEN
  (fun g -> X86_XSTEPS_UNTIL_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC 0x138 (next_index g) g) THEN
  MAP_EVERY SLOT_MERGE_TAC [64;80] THEN CTR_NORM_TAC THEN
  (fun g -> X86_XSTEPS_UNTIL_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC 0x144 (next_index g) g) THEN
  MAP_EVERY SLOT_MERGE_TAC [96;112] THEN CTR_NORM_TAC THEN
  XMMS_OF_YMMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CTR_SLOT_0]);;

(* ------------------------------------------------------------------------- *)
(* The eight-block loop.                                                     *)
(* ------------------------------------------------------------------------- *)

let LOOP_HYPS = `r IN {9,11,13} /\ LENGTH (ks:int128 list) = r + 2 /\ 16 * n < 2 EXP 64 /\
  aligned 16 (fp:int64) /\
  nonoverlapping (buf:int64,16 * n) (key:int64,16 * (r + 2)) /\
  nonoverlapping (buf,16 * n) (word pc,0x8b9) /\
  nonoverlapping (fp,128) (buf,16 * n) /\
  nonoverlapping (fp,128) (key,16 * (r + 2)) /\
  nonoverlapping (fp,128) (word pc,0x8b9)`;;

(* The loop's state at rip with j blocks done, the term j substituted into
   its form for the variable j, so that every instance has one form. *)
let loop_state rip rdx j =
  subst [j,`j:num`] (mk_conj(parse_term(Printf.sprintf
   "read RIP s = word(pc + %d) /\\
    read RSP s = fp /\\ read RCX s = word_add key (word 128) /\\
    read RAX s = word r /\\
    read RBP s = word_zx(word_subword (EL 0 ks) (96,32):int32) /\\
    read R8 s = word_zx(ctr_count iv j) /\\
    read RDI s = word_add buf (word(16 * j)) /\\
    read RSI s = word_add buf (word(16 * j)) /\\
    %s /\\
    read (memory :> bytes(key,16 * (r + 2))) s = aes_key_num ks /\\
    read XMM1 s = EL 1 ks /\\
    read XMM2 s = ctr_slot ks iv j /\\ read XMM3 s = ctr_slot ks iv (j + 1) /\\
    read XMM4 s = ctr_slot ks iv (j + 2) /\\ read XMM5 s = ctr_slot ks iv (j + 3) /\\
    read XMM6 s = ctr_slot ks iv (j + 4) /\\ read XMM7 s = ctr_slot ks iv (j + 5) /\\
    read (memory :> bytes(buf,16 * j)) s = blocks_num (ctr_out ks iv inp) 0 j"
   rip rdx), slots_tm "j"));;

let LOOP_FRAME = `MAYCHANGE [RIP; RDX; RSI; RDI; R8; R9] ,,
    MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
               ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
    MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes(buf,16 * n); memory :> bytes(fp,128)] ,,
    MAYCHANGE [events]`;;

(* One iteration, with j blocks done and m >= 8 left: it encrypts eight and
   advances the counter slots by eight. *)
let ITER_GOAL = list_mk_forall
 ([`key:int64`; `ks:int128 list`; `r:num`; `buf:int64`; `n:num`; `j:num`; `m:num`;
   `iv:int128`; `inp:num->int128`; `fp:int64`; `pc:num`],
  mk_imp(mk_conj(LOOP_HYPS, `j + m = n /\ 8 <= m`),
   list_mk_icomb "ensures" [`x86`;
    mk_abs(`s:x86state`, list_mk_conj
     [`bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc`;
      loop_state 0x160 "read RDX s = word(m - 8)" `j:num`;
      `read (memory :> bytes(word_add buf (word(16 * j)),16 * m)) s = blocks_num inp j m`]);
    mk_abs(`s:x86state`, mk_conj(loop_state 0x574
      "read RDX s = word_sub (word(m - 8)) (word 8) /\\ (read CF s <=> m - 8 < 8)" `j + 8`,
      `read (memory :> bytes(word_add buf (word(16 * (j + 8))),16 * (m - 8))) s =
       blocks_num inp (j + 8) (m - 8)`));
    LOOP_FRAME]));;

(* The m blocks from j: the first eight as single blocks, and the rest. *)
let ITER_MEM_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
    `read (memory :> bytes(word_add buf (word(16 * j)),16 * m)) s =
     blocks_num inp j m`) (concl th))) THEN
  SUBGOAL_THEN `m = 8 + (m - 8)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
   [UNDISCH_TAC `8 <= m` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_BLOCKS_SPLIT_GEN] THEN
  CONV_TAC(LAND_CONV(LAND_CONV BLOCKS_EXPAND_CONV)) THEN
  CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  STRIP_TAC;;

(* The last block's input, at the address the code forms for it after it has
   moved rdi past the eight. *)
let INPUT7_TAC =
  FIRST_ASSUM(fun th ->
    if can (term_match [] `read (memory :> bytes128 (word_add buf (word (16 * j + 112)))) s = x`)
           (concl th)
    then ASSUME_TAC(REWRITE_RULE[GSYM(WORD_RULE
      `word_add (word_add (buf:int64) (word (16 * j))) (word 112) =
       word_add buf (word (16 * j + 112))`)] th)
    else failwith "INPUT7_TAC");;

let BLOCKS8_CONV t =
  if can (term_match [] `read (memory :> bytes(word_add buf (word(16 * j)),16 * 8)) s =
                         blocks_num f i 8`) t
  then BLOCKS_EXPAND_CONV t else failwith "BLOCKS8_CONV";;

let CTR_ITER = time prove(ITER_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word(m - 8):int64) = m - 8` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN NUM_ASM_ARITH_TAC;
    ALL_TAC] THEN
  KEY_CASES_TAC THEN
  ENSURES_INIT_TAC "s0" THEN ITER_MEM_TAC THEN INPUT7_TAC THEN
  MAP_EVERY SLOT_SPLIT_TAC [0;16;32;48;64;80;96;112] THEN GHOST_YMMS_TAC THEN
  X86_XSTEPS_UNTIL_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC 0x354 1 THEN
  MAP_EVERY SLOT_MERGE_TAC [0;16;32;48;64;80;96;112] THEN CTR_NORM_TAC THEN
  (fun g -> X86_XSTEPS_UNTIL_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC 0x574 (next_index g) g) THEN
  XMMS_OF_YMMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; AESENCLAST_XOR]) THEN
  CONV_TAC(ONCE_DEPTH_CONV BLOCKS8_CONV) THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; ADD_CLAUSES] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[ctr_out] THEN AES_EXPAND_TAC THEN REWRITE_TAC[GSYM ctr_slot] THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[]);;

(* The loop from its head at 0x160 to its exit at 0x57a, having left e < 8
   blocks after block p. *)
let LOOP_POST = mk_abs(`s:x86state`,
  mk_conj(loop_state 0x57a "read RDX s = word_sub (word e) (word 8)" `p:num`,
   `read (memory :> bytes(word_add buf (word(16 * p)),16 * e)) s = blocks_num inp p e`));;

let LOOP_GOAL = list_mk_forall
 ([`key:int64`; `ks:int128 list`; `r:num`; `buf:int64`; `n:num`;
   `iv:int128`; `inp:num->int128`; `fp:int64`; `pc:num`; `p:num`; `e:num`],
  mk_imp(mk_conj(LOOP_HYPS, `p + e = n /\ e < 8`),
   list_mk_forall([`m:num`; `j:num`],
    mk_imp(`j + m = n /\ 8 <= m /\ m MOD 8 = e`,
     list_mk_icomb "ensures" [`x86`;
      mk_abs(`s:x86state`, list_mk_conj
       [`bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc`;
        loop_state 0x160 "read RDX s = word(m - 8)" `j:num`;
        `read (memory :> bytes(word_add buf (word(16 * j)),16 * m)) s = blocks_num inp j m`]);
      LOOP_POST; LOOP_FRAME]))));;

let RDX_NEXT8 = prove
 (`!m. 16 <= m ==> word_sub (word(m - 8)) (word 8):int64 = word((m - 8) - 8)`,
  SIMP_TAC[WORD_SUB; ARITH_RULE `16 <= m ==> 8 <= m - 8`]);;

let ITER_STEP_TAC =
  MP_TAC(SPECL [`key:int64`; `ks:int128 list`; `r:num`; `buf:int64`; `n:num`; `j:num`;
                `m:num`; `iv:int128`; `inp:num->int128`; `fp:int64`; `pc:num`] CTR_ITER) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN
  X86_BIGSTEP_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC "s1";;


let LOOP = time prove
 (LOOP_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_CASES_TAC `m < 16` THENL
  [SUBGOAL_THEN `e = m - 8 /\ p = j + 8` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
    [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> concl th = `m MOD 8 = e`)) THEN
     ASM_SIMP_TAC[MOD8_LAST] THEN UNDISCH_TAC `p + m MOD 8 = n` THEN
     ASM_SIMP_TAC[MOD8_LAST] THEN NUM_ASM_ARITH_TAC;
     ALL_TAC] THEN
   ENSURES_INIT_TAC "s0" THEN ITER_STEP_TAC THEN
   SUBGOAL_THEN `m - 8 < 8` ASSUME_TAC THENL [NUM_ASM_ARITH_TAC; ALL_TAC] THEN
   X86_STEPS_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC [2] THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
   SUBGOAL_THEN `16 <= m /\ ~(m - 8 < 8)` STRIP_ASSUME_TAC THENL
    [NUM_ASM_ARITH_TAC; ALL_TAC] THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `m - 8`) THEN
   ANTS_TAC THENL [NUM_ASM_ARITH_TAC; ALL_TAC] THEN
   DISCH_THEN(MP_TAC o SPEC `j + 8`) THEN
   ASM_SIMP_TAC[MOD8_NEXT; ARITH_RULE `16 <= m ==> 8 <= m - 8`] THEN
   ANTS_TAC THENL [NUM_ASM_ARITH_TAC; DISCH_TAC] THEN
   ENSURES_INIT_TAC "s0" THEN ITER_STEP_TAC THEN
   X86_STEPS_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC [2] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP RDX_NEXT8 (ASSUME `16 <= m`)]) THEN
   FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures")) (concl th))) THEN
   ASM_REWRITE_TAC[] THEN
   X86_BIGSTEP_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC "s3" THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The last one to seven blocks, from 0x588 to 0x736.                         *)
(* ------------------------------------------------------------------------- *)

let TAIL_HYPS = mk_conj(LOOP_HYPS,
  `nonoverlapping (word_sub fp (word 8):int64,8) (buf:int64,16 * n) /\
   nonoverlapping (word_sub fp (word 8):int64,8) (key:int64,16 * (r + 2)) /\
   nonoverlapping (word_sub fp (word 8):int64,8) (word pc,0x8b9) /\
   nonoverlapping (word_sub fp (word 8):int64,8) (fp,128)`);;

let TAIL_FRAME = `MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI] ,,
    MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
               ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
    MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes(buf,16 * n); memory :> bytes(word_sub fp (word 8),8)] ,,
    MAYCHANGE [events]`;;

(* With blocks 0 to p - 1 done and t = 1 to 7 left, the counter blocks p to
   p + 5 in xmm2 to xmm7 and p + 6 in the frame's slot at fp + 96. *)
let TAIL_GOAL = list_mk_forall
 ([`key:int64`; `ks:int128 list`; `r:num`; `buf:int64`; `n:num`; `p:num`; `t:num`;
   `iv:int128`; `inp:num->int128`; `fp:int64`; `pc:num`],
  mk_imp(mk_conj(TAIL_HYPS, `p + t = n /\ 1 <= t /\ t <= 7`),
   list_mk_icomb "ensures" [`x86`;
    `\s. bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
         read RIP s = word(pc + 0x588) /\
         read RSP s = fp /\ read RCX s = key /\ read RAX s = word r /\
         read RDX s = word t /\
         read RDI s = word_add buf (word(16 * p)) /\
         read RSI s = word_add buf (word(16 * p)) /\
         read (memory :> bytes(key,16 * (r + 2))) s = aes_key_num ks /\
         read XMM1 s = EL 1 ks /\
         read XMM2 s = ctr_slot ks iv p /\ read XMM3 s = ctr_slot ks iv (p + 1) /\
         read XMM4 s = ctr_slot ks iv (p + 2) /\ read XMM5 s = ctr_slot ks iv (p + 3) /\
         read XMM6 s = ctr_slot ks iv (p + 4) /\ read XMM7 s = ctr_slot ks iv (p + 5) /\
         read (memory :> bytes128 (word_add fp (word 96))) s = ctr_slot ks iv (p + 6) /\
         read (memory :> bytes(buf,16 * p)) s = blocks_num (ctr_out ks iv inp) 0 p /\
         read (memory :> bytes(word_add buf (word(16 * p)),16 * t)) s = blocks_num inp p t`;
    `\s. read RIP s = word(pc + 0x736) /\ read RSP s = fp /\
         read (memory :> bytes(buf,16 * n)) s = blocks_num (ctr_out ks iv inp) 0 n`;
    TAIL_FRAME]));;

let BLOCKSN_CONV t =
  let _,i,_ = term_match [] `read (memory :> bytes(word_add buf (word(16 * p)),16 * k)) s =
                             blocks_num f p k` t in
  if is_numeral(rev_assoc `k:num` i) then BLOCKS_EXPAND_CONV t
  else failwith "BLOCKSN_CONV";;

let TAIL = time prove
 (TAIL_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7` MP_TAC THENL
   [NUM_ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC(ONCE_DEPTH_CONV BLOCKSN_CONV) THEN
  KEY_CASES_TAC THEN ENSURES_INIT_TAC "s0" THEN GHOST_YMMS_TAC THEN
  X86_XSTEPS_UNTIL_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC 0x736 1 THEN
  XMMS_OF_YMMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN
  FIRST_ASSUM(fun th -> if can (term_match [] `p + k = n`) (concl th)
                        then SUBST1_TAC(SYM th) else failwith "") THEN
  REWRITE_TAC[READ_BLOCKS_SPLIT] THEN CONV_TAC(ONCE_DEPTH_CONV BLOCKSN_CONV) THEN
  REWRITE_TAC[ctr_out] THEN AES_EXPAND_TAC THEN REWRITE_TAC[GSYM ctr_slot] THEN
  ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub x (word 8)) (word 8):int64 = x`]);;

(* ------------------------------------------------------------------------- *)
(* The stack: the frame's 128 bytes at fp, the slot _aesni_encrypt8's call    *)
(* writes at fp - 8, and the saved rbp, all in the 160 bytes under the stack  *)
(* pointer.                                                                   *)
(* ------------------------------------------------------------------------- *)

let CTR_ALIGN = prove
 (`!stackpointer:int64. ?t. t < 16 /\
     word_and (word_sub (word_sub stackpointer (word 8)) (word 128))
              (word 18446744073709551600) =
     word_add (word_sub stackpointer (word 160)) (word(24 - t))`,
  GEN_TAC THEN REWRITE_TAC[WORD_ALIGN_16] THEN
  ABBREV_TAC `t = val(word_sub (word_sub stackpointer (word 8)) (word 128):int64) MOD 16` THEN
  EXISTS_TAC `t:num` THEN
  SUBGOAL_THEN `t < 16` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB; ARITH_RULE `t < 16 ==> t <= 24`] THEN CONV_TAC WORD_RULE);;

let OFF_CONTAINED = prove
 (`!(b:int64) k l1 l2.
     k + l1 <= l2 /\ l2 < 2 EXP 64 ==> contained (word_add b (word k),l1) (b,l2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUB_CONTAINED THEN EXISTS_TAC `k:num` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let OFF_DISJOINT = prove
 (`!(b:int64) k1 l1 k2 l2.
     k1 + l1 <= k2 /\ k2 + l2 <= 2 EXP 64
     ==> nonoverlapping (word_add b (word k1),l1) (word_add b (word k2),l2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nonoverlapping] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_OFFSET_BOTH THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

let CTR_STACK = prove
 (`!stackpointer:int64 fp.
     word_and (word_sub (word_sub stackpointer (word 8)) (word 128))
              (word 18446744073709551600) = fp
     ==> contained (fp,128) (word_sub stackpointer (word 160),160) /\
         contained (word_sub fp (word 8),8) (word_sub stackpointer (word 160),160) /\
         contained (word_sub stackpointer (word 8),8)
                   (word_sub stackpointer (word 160),160) /\
         nonoverlapping (fp,128) (word_sub stackpointer (word 8),8) /\
         nonoverlapping (word_sub fp (word 8),8) (fp,128) /\
         nonoverlapping (word_sub fp (word 8),8) (word_sub stackpointer (word 8),8)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC (SPEC `stackpointer:int64` CTR_ALIGN) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `word_sub stackpointer (word 8):int64 =
    word_add (word_sub stackpointer (word 160)) (word 152) /\
    word_sub (word_add (word_sub stackpointer (word 160)) (word(24 - t))) (word 8):int64 =
    word_add (word_sub stackpointer (word 160)) (word(16 - t))`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [CONV_TAC WORD_RULE;
      ASM_SIMP_TAC[WORD_SUB; ARITH_RULE `t < 16 ==> t <= 24 /\ t <= 16`] THEN
      CONV_TAC WORD_RULE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC OFF_CONTAINED THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC) THEN
  MATCH_MP_TAC OFF_DISJOINT THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The epilogue, from 0x736 to the return at 0x7ad: it zeroes the frame and  *)
(* the vector registers, and restores rbp and rsp.                            *)
(* ------------------------------------------------------------------------- *)

let EPI_GOAL = `!fp stackpointer rbp0 pc.
  aligned 16 fp /\
  nonoverlapping (fp:int64,128) (word pc,0x8b9) /\
  nonoverlapping (fp,128) (word_sub stackpointer (word 8),8) /\
  nonoverlapping (word_sub stackpointer (word 8),8) (word pc,0x8b9)
  ==> ensures x86
   (\s. bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
        read RIP s = word(pc + 0x736) /\ read RSP s = fp /\
        read R11 s = stackpointer /\
        read (memory :> bytes64(word_sub stackpointer (word 8))) s = rbp0)
   (\s. read RIP s = word(pc + 0x7ad) /\ read RSP s = stackpointer /\
        read RBP s = rbp0)
   (MAYCHANGE [RIP; RSP; RBP] ,,
    MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
               ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
    MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes(fp,128)] ,,
    MAYCHANGE [events])`;;

let EPI = time prove
 (EPI_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN RULE_ASSUM_TAC(REWRITE_RULE[SUB8]) THEN
  X86_STEPS_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC (1--27) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The whole routine from its entry to the return at 0x7ad, with fp the      *)
(* aligned stack pointer its frame sets up.                                   *)
(* ------------------------------------------------------------------------- *)

let MAIN_GOAL = `!key ks r buf n iv inp ivec pc stackpointer rbp0 fp.
  r IN {9,11,13} /\ LENGTH (ks:int128 list) = r + 2 /\ 16 * n < 2 EXP 64 /\
  word_and (word_sub (word_sub stackpointer (word 8)) (word 128))
           (word 18446744073709551600) = fp /\
  ALL (nonoverlapping (buf:int64,16 * n))
      [(key:int64,256); (word pc,0x8b9); (ivec:int64,16);
       (word_sub stackpointer (word 160),160)] /\
  ALL (nonoverlapping (ivec,16))
      [(key,256); (word pc,0x8b9); (word_sub stackpointer (word 160),160)] /\
  ALL (nonoverlapping (word_sub stackpointer (word 160),160))
      [(key,256); (word pc,0x8b9)]
  ==> ensures x86
   (\s. bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
        read RIP s = word pc /\ read RSP s = stackpointer /\ read RBP s = rbp0 /\
        read RDI s = buf /\ read RSI s = buf /\ read RDX s = word n /\
        read RCX s = key /\ read R8 s = ivec /\
        read (memory :> bytes32(word_add key (word 240))) s = word r /\
        read (memory :> bytes(key,16 * (r + 2))) s = aes_key_num ks /\
        read (memory :> bytes128 ivec) s = iv /\
        read (memory :> bytes(buf,16 * n)) s = blocks_num inp 0 n)
   (\s. read RIP s = word(pc + 0x7ad) /\
        read RSP s = stackpointer /\ read RBP s = rbp0 /\
        read (memory :> bytes(buf,16 * n)) s = blocks_num (ctr_out ks iv inp) 0 n)
   (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; RBP; R8; R9; R10; R11] ,,
    MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
               ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
    MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes(buf,16 * n);
               memory :> bytes(word_sub stackpointer (word 8),8);
               memory :> bytes(fp,128); memory :> bytes(word_sub fp (word 8),8)] ,,
    MAYCHANGE [events])`;;

(* The disjointness the pieces assume, from the 160 bytes under the stack
   pointer holding the frame. *)
let MAIN_HYPS = `nonoverlapping (buf:int64,16 * n) (key:int64,16 * (r + 2)) /\
  nonoverlapping (fp:int64,128) (key,256) /\
  nonoverlapping (fp,128) (key,16 * (r + 2)) /\
  nonoverlapping (fp,128) (ivec:int64,16) /\
  nonoverlapping (fp,128) (word pc,0x8b9) /\
  nonoverlapping (fp,128) (buf,16 * n) /\
  nonoverlapping (buf,16 * n) (fp,128) /\
  nonoverlapping (word_sub stackpointer (word 8),8) (key,256) /\
  nonoverlapping (word_sub stackpointer (word 8),8) (key,16 * (r + 2)) /\
  nonoverlapping (word_sub stackpointer (word 8),8) (ivec,16) /\
  nonoverlapping (word_sub stackpointer (word 8),8) (word pc,0x8b9) /\
  nonoverlapping (word_sub stackpointer (word 8),8) (buf,16 * n) /\
  nonoverlapping (buf,16 * n) (word_sub stackpointer (word 8),8) /\
  nonoverlapping (word_sub fp (word 8),8) (buf,16 * n) /\
  nonoverlapping (word_sub fp (word 8),8) (key,16 * (r + 2)) /\
  nonoverlapping (word_sub fp (word 8),8) (word pc,0x8b9) /\
  nonoverlapping (word_sub stackpointer (word 8),8) (fp,128) /\
  nonoverlapping (word_sub stackpointer (word 8),8) (word_sub fp (word 8),8)`;;

let MAIN_SETUP_TAC =
  REWRITE_TAC[ALL; SOME_FLAGS; IMP_CONJ] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FP_ALIGNED_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CTR_STACK) THEN
  SUBGOAL_THEN MAIN_HYPS STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC NONOVERLAPPING_KEY THEN ASM_REWRITE_TAC[]) THEN
    ASM_MESON_TAC[NO_SLOT; NONOVERLAPPING_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN NUM_ASM_ARITH_TAC;
    ALL_TAC];;

let MAIN_SMALL_TAC =
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `n = 0`)) THEN
    REWRITE_TAC[MULT_CLAUSES; blocks_num; READ_BYTES_0] THEN
    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 1` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `n = 1`)) THEN
    REWRITE_TAC[READ_ONE; READ_ONE16] THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_ONE; READ_ONE16; MULT_CLAUSES]) THEN
    MP_TAC(SPECL [`key:int64`; `ks:int128 list`; `r:num`; `buf:int64`; `iv:int128`;
                  `(inp:num->int128) 0`; `ivec:int64`; `pc:num`] CTR_ONE) THEN
    ASM_REWRITE_TAC[SOME_FLAGS] THEN
    X86_BIGSTEP_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC "s1" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ctr_out; AES_CTR32_BLOCK_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n < 1) /\ ~(val(word_sub (word n) (word 1):int64) = 0)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `word_sub (word n) (word 1):int64 = word(n - 1)` SUBST1_TAC THENL
     [SUBGOAL_THEN `1 <= n` (fun th -> REWRITE_TAC[WORD_SUB; th]) THEN NUM_ASM_ARITH_TAC;
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      SUBGOAL_THEN `(n - 1) MOD 2 EXP 64 = n - 1` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN NUM_ASM_ARITH_TAC; NUM_ASM_ARITH_TAC]];
    ALL_TAC];;

let MAIN_PRE_TAC =
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC (1--3) THEN
  MP_TAC(SPECL [`key:int64`; `ks:int128 list`; `r:num`; `n:num`; `iv:int128`; `ivec:int64`;
                `pc:num`; `stackpointer:int64`; `rbp0:int64`; `fp:int64`] CTR_PRE) THEN
  ASM_REWRITE_TAC[ALL; SOME_FLAGS] THEN
  X86_BIGSTEP_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC "s4" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]);;

let EPI_TAC s =
  MP_TAC(SPECL [`fp:int64`; `stackpointer:int64`; `rbp0:int64`; `pc:num`] EPI) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN
  X86_BIGSTEP_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC s THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* lea -0x80(%rcx) undoes the loop's offset into the key schedule. *)
let KEY_BACK = prove
 (`!x:int64. word_add (word_add x (word 128)) (word 18446744073709551488) = x`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN REWRITE_TAC[WORD_ADD_0]);;

let MAIN = time prove
 (MAIN_GOAL,
  MAIN_SETUP_TAC THEN MAIN_SMALL_TAC THEN MAIN_PRE_TAC THEN
  ASM_CASES_TAC `n < 8` THENL
   [(* Two to seven blocks: straight to the tail. *)
    SUBGOAL_THEN `1 <= n /\ n <= 7` STRIP_ASSUME_TAC THENL [NUM_ASM_ARITH_TAC; ALL_TAC] THEN
    X86_STEPS_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC (5--6) THEN
    MP_TAC(SPECL [`key:int64`; `ks:int128 list`; `r:num`; `buf:int64`; `n:num`; `0`; `n:num`;
                  `iv:int128`; `inp:num->int128`; `fp:int64`; `pc:num`] TAIL) THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; blocks_num; READ_BYTES_0] THEN
    ASM_REWRITE_TAC[SOME_FLAGS] THEN
    X86_BIGSTEP_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC "s7" THEN EPI_TAC "s8";
    ALL_TAC] THEN
  (* Eight or more: the loop takes p = n - e blocks, then e = n MOD 8 remain. *)
  SUBGOAL_THEN `8 <= n` ASSUME_TAC THENL [NUM_ASM_ARITH_TAC; ALL_TAC] THEN
  X86_STEPS_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC (5--9) THEN
  SUBGOAL_THEN `word_sub (word n) (word 8):int64 = word(n - 8)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[WORD_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `?p e. p + e = n /\ e < 8 /\ n MOD 8 = e` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`n - n MOD 8`; `n MOD 8`] THEN
    MP_TAC(SPECL [`n:num`; `8`] MOD_LT_EQ) THEN MP_TAC(SPECL [`n:num`; `8`] MOD_LE) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`key:int64`; `ks:int128 list`; `r:num`; `buf:int64`; `n:num`; `iv:int128`;
                `inp:num->int128`; `fp:int64`; `pc:num`; `p:num`; `e:num`] LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `0`]) THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; blocks_num; READ_BYTES_0] THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN
  X86_BIGSTEP_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC "s10" THEN
  X86_STEPS_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC [11] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_add (word_sub x (word 8)) (word 8):int64 = x`]) THEN
  SUBGOAL_THEN `val(word e:int64) = e` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN NUM_ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `e = 0` THENL
   [X86_STEPS_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC [12] THEN
    SUBGOAL_THEN `p:num = n` SUBST_ALL_TAC THENL [NUM_ASM_ARITH_TAC; ALL_TAC] THEN
    EPI_TAC "s13";
    SUBGOAL_THEN `1 <= e /\ e <= 7` STRIP_ASSUME_TAC THENL [NUM_ASM_ARITH_TAC; ALL_TAC] THEN
    X86_STEPS_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC (12--13) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[KEY_BACK]) THEN
    MP_TAC(SPECL [`key:int64`; `ks:int128 list`; `r:num`; `buf:int64`; `n:num`; `p:num`; `e:num`;
                  `iv:int128`; `inp:num->int128`; `fp:int64`; `pc:num`] TAIL) THEN
    ASM_REWRITE_TAC[SOME_FLAGS] THEN
    X86_BIGSTEP_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC "s14" THEN EPI_TAC "s15"]);;

(* The frame's stack addresses as offsets into the 160 bytes under the stack
   pointer. *)
let CTR_OFFSETS = prove
 (`!stackpointer:int64. ?t. t < 16 /\
     word_and (word_sub (word_sub stackpointer (word 8)) (word 128))
              (word 18446744073709551600) =
     word_add (word_sub stackpointer (word 160)) (word(24 - t)) /\
     word_sub (word_and (word_sub (word_sub stackpointer (word 8)) (word 128))
                        (word 18446744073709551600)) (word 8) =
     word_add (word_sub stackpointer (word 160)) (word(16 - t)) /\
     word_sub stackpointer (word 8) =
     word_add (word_sub stackpointer (word 160)) (word 152)`,
  GEN_TAC THEN
  X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC (SPEC `stackpointer:int64` CTR_ALIGN) THEN
  EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB; ARITH_RULE `t < 16 ==> t <= 24 /\ t <= 16`] THEN
    CONV_TAC WORD_RULE;
    CONV_TAC WORD_RULE]);;

(* The same, with the frame's stack writes as the 160 bytes under the stack
   pointer. *)
let CORE_GOAL = `!key ks r buf n iv inp ivec pc stackpointer rbp0.
  r IN {9,11,13} /\ LENGTH (ks:int128 list) = r + 2 /\ 16 * n < 2 EXP 64 /\
  ALL (nonoverlapping (buf:int64,16 * n))
      [(key:int64,256); (word pc,0x8b9); (ivec:int64,16);
       (word_sub stackpointer (word 160),160)] /\
  ALL (nonoverlapping (ivec,16))
      [(key,256); (word pc,0x8b9); (word_sub stackpointer (word 160),160)] /\
  ALL (nonoverlapping (word_sub stackpointer (word 160),160))
      [(key,256); (word pc,0x8b9)]
  ==> ensures x86
   (\s. bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
        read RIP s = word pc /\ read RSP s = stackpointer /\ read RBP s = rbp0 /\
        read RDI s = buf /\ read RSI s = buf /\ read RDX s = word n /\
        read RCX s = key /\ read R8 s = ivec /\
        read (memory :> bytes32(word_add key (word 240))) s = word r /\
        read (memory :> bytes(key,16 * (r + 2))) s = aes_key_num ks /\
        read (memory :> bytes128 ivec) s = iv /\
        read (memory :> bytes(buf,16 * n)) s = blocks_num inp 0 n)
   (\s. read RIP s = word(pc + 0x7ad) /\
        read RSP s = stackpointer /\ read RBP s = rbp0 /\
        read (memory :> bytes(buf,16 * n)) s = blocks_num (ctr_out ks iv inp) 0 n)
   (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; RBP; R8; R9; R10; R11] ,,
    MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
               ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
    MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes(buf,16 * n);
               memory :> bytes(word_sub stackpointer (word 160),160)] ,,
    MAYCHANGE [events])`;;

let CORE = time prove
 (CORE_GOAL,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`key:int64`; `ks:int128 list`; `r:num`; `buf:int64`; `n:num`;
                `iv:int128`; `inp:num->int128`; `ivec:int64`; `pc:num`;
                `stackpointer:int64`; `rbp0:int64`;
                `word_and (word_sub (word_sub stackpointer (word 8)) (word 128))
                          (word 18446744073709551600):int64`] MAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    fun (asl,w as g) ->
      let sub = prove(list_mk_icomb "subsumed" [rand(concl th); rand w],
        X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC (SPEC `stackpointer:int64` CTR_OFFSETS) THEN
        REWRITE_TAC[SOME_FLAGS] THEN ASM_REWRITE_TAC[] THEN SUBSUMED_MAYCHANGE_TAC) in
      ACCEPT_TAC (MATCH_MP ENSURES_FRAME_SUBSUMED (CONJ sub th)) g));;

(* The same without rbp in the frame, as the code saves it and restores it. *)
let CORE3_GOAL =
  subst [`MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11]`,
         `MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; RBP; R8; R9; R10; R11]`]
        CORE_GOAL;;

let CORE3 = time prove
 (CORE3_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN PRESERVE_RBP_TAC THEN
  MP_TAC(SPECL [`key:int64`; `ks:int128 list`; `r:num`; `buf:int64`; `n:num`;
                `iv:int128`; `inp:num->int128`; `ivec:int64`; `pc:num`;
                `stackpointer:int64`; `rbp0:int64`] CORE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    fun (asl,w as g) ->
      let th = REWRITE_RULE[SOME_FLAGS] th in
      let c1 = rand(concl th) and q1 = rand(rator(concl th)) in
      let c2 = rand w and q2 = rand(rator w) in
      let s = `s:x86state` in
      let qimp = prove(mk_forall(s, mk_imp(mk_comb(q1,s), mk_comb(q2,s))),
        GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
      let sub = prove(list_mk_icomb "subsumed" [c1; c2], SUBSUMED_MAYCHANGE_TAC) in
      ACCEPT_TAC (MATCH_MP ENSURES_WEAKEN (CONJ qimp (CONJ sub th))) g));;

(* ------------------------------------------------------------------------- *)
(* The subroutine. C_ARGUMENTS [buf; buf; ...] specializes in == out, since   *)
(* rind's sole caller (low::x86_64::aes_ctr::hw_ctr32) encrypts in place.     *)
(* ------------------------------------------------------------------------- *)

let CTR_SUB_GOAL = `!buf n key ks r ivec iv inp pc stackpointer returnaddress.
  r IN {9,11,13} /\ LENGTH (ks:int128 list) = r + 2 /\ 16 * n < 2 EXP 64 /\
  ALL (nonoverlapping (buf:int64,16 * n))
      [(key:int64,256); (ivec:int64,16); (word pc,0x8b9);
       (word_sub stackpointer (word 160),160); (stackpointer,8)] /\
  ALL (nonoverlapping (ivec,16))
      [(key,256); (word pc,0x8b9); (word_sub stackpointer (word 160),160)] /\
  ALL (nonoverlapping (word_sub stackpointer (word 160),160))
      [(key,256); (word pc,0x8b9)]
  ==> ensures x86
   (\s. bytes_loaded s (word pc) aes_hw_ctr32_encrypt_blocks_mc /\
        read RIP s = word pc /\
        read RSP s = stackpointer /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        C_ARGUMENTS [buf; buf; word n; key; ivec] s /\
        read (memory :> bytes32(word_add key (word 240))) s = word r /\
        (!i. i < r + 2
             ==> read (memory :> bytes128(word_add key (word(16 * i)))) s = EL i ks) /\
        read (memory :> bytes128 ivec) s = iv /\
        (!i. i < n
             ==> read (memory :> bytes128(word_add buf (word(16 * i)))) s = inp i))
   (\s. read RIP s = returnaddress /\
        read RSP s = word_add stackpointer (word 8) /\
        (!i. i < n
             ==> read (memory :> bytes128(word_add buf (word(16 * i)))) s =
                 word_xor (inp i) (aes_hw_encrypt ks (aes_ctr32_block iv i))))
   (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [memory :> bytes(buf,16 * n);
               memory :> bytes(word_sub stackpointer (word 160),160)] ,,
    MAYCHANGE [events])`;;

let AES_HW_CTR32_ENCRYPT_BLOCKS_SUBROUTINE_CORRECT = time prove
 (CTR_SUB_GOAL,
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `read (memory :> bytes(buf,16 * n)) s0 = blocks_num inp 0 n /\
                read (memory :> bytes(key,16 * (r + 2))) s0 = aes_key_num ks`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[READ_BLOCKS_0] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM(ASSUME `LENGTH(ks:int128 list) = r + 2`); READ_KEY] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`key:int64`; `ks:int128 list`; `r:num`; `buf:int64`; `n:num`;
                `iv:int128`; `inp:num->int128`; `ivec:int64`; `pc:num`;
                `stackpointer:int64`; `read RBP s0`] CORE3) THEN
  ASM_REWRITE_TAC[ALL; SOME_FLAGS] THEN
  X86_BIGSTEP_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC "s1" THEN
  X86_STEPS_TAC AES_HW_CTR32_ENCRYPT_BLOCKS_EXEC [2] THEN
  ENSURES_FINAL_STATE_TAC THEN
  ONCE_REWRITE_TAC[WORD_XOR_SYM] THEN REWRITE_TAC[GSYM ctr_out] THEN
  ASM_REWRITE_TAC[GSYM READ_BLOCKS_0; ETA_AX]);;
