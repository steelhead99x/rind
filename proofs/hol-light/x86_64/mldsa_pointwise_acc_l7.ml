(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC
 *)

(* ========================================================================= *)
(* Pointwise multiplication and accumulation of polynomials in ML-DSA NTT    *)
(* ========================================================================= *)

(* s2n-bignum's x86/proofs/mldsa_pointwise_acc_l7.ml, up to its correctness
   proof, about the asm! block in rind's
   low::x86_64::mldsa_pointwise_acc_l7::mldsa_pointwise_acc_l7, without
   upstream's hypothesis that the two inputs do not overlap, which the Rust
   wrapper's two shared borrows do not promise. The routine only reads them.
   Where upstream's tactic steps through all 16 iterations of the loop at
   once, MLDSA_POINTWISE_ACC_L7_BODY steps through one, and
   x86_64/mldsa_pointwise_acc_lib.ml carries it around the loop, which
   needs no disjointness either. See UPSTREAM.md, "s2n-bignum's ML-DSA
   pointwise multiplication theorems assume disjoint inputs".

   The block is upstream's routine with VZEROUPPER in place of its final RET,
   since the Rust function around it returns and rustc cannot see the block's
   vector width. So the theorem runs the whole block, from its ENDBR64, where
   upstream's starts after it, through the VZEROUPPER, where upstream's stops
   at the RET.

   The table at consts is the start of rind's QDATA, whose bytes
   x86_64/mldsa_pointwise_acc_qdata.ml checks, and MLDSA_POINTWISE_ACC_QDATA
   there proves the theorem's hypothesis on it. *)

needs "x86/proofs/base.ml";;
needs "common/mlkem_mldsa.ml";;
needs "x86_64/mldsa_pointwise_acc_lib.ml";;
needs "x86_64/mldsa_pointwise_acc_qdata.ml";;

(* admin/prove writes the block's bytes, as rind's release build emits them,
   to x86_64/mldsa_pointwise_acc_l7.bin, and the definition fails unless
   they are these. *)
let mldsa_pointwise_acc_l7_mc = define_assert_word_list "mldsa_pointwise_acc_l7_mc"
  (term_of_bytes (load_file "x86_64/mldsa_pointwise_acc_l7.bin"))
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0xc5; 0xfd; 0x6f; 0x41; 0x20;
                           (* VMOVDQA (%_% ymm0) (Memop Word256 (%% (rcx,32))) *)
  0xc5; 0xfd; 0x6f; 0x09;  (* VMOVDQA (%_% ymm1) (Memop Word256 (%% (rcx,0))) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0xc5; 0xfd; 0x6f; 0x36;  (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rsi,0))) *)
  0xc5; 0x7d; 0x6f; 0x46; 0x20;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rsi,32))) *)
  0xc5; 0x7d; 0x6f; 0x12;  (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdx,0))) *)
  0xc5; 0x7d; 0x6f; 0x62; 0x20;
                           (* VMOVDQA (%_% ymm12) (Memop Word256 (%% (rdx,32))) *)
  0xc5; 0xc5; 0x73; 0xd6; 0x20;
                           (* VPSRLQ (%_% ymm7) (%_% ymm6) (Imm8 (word 32)) *)
  0xc4; 0xc1; 0x35; 0x73; 0xd0; 0x20;
                           (* VPSRLQ (%_% ymm9) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x41; 0x7e; 0x16; 0xda;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm10) *)
  0xc4; 0x41; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm12) *)
  0xc4; 0xc2; 0x4d; 0x28; 0xf2;
                           (* VPMULDQ (%_% ymm6) (%_% ymm6) (%_% ymm10) *)
  0xc4; 0xc2; 0x45; 0x28; 0xfb;
                           (* VPMULDQ (%_% ymm7) (%_% ymm7) (%_% ymm11) *)
  0xc4; 0x42; 0x3d; 0x28; 0xc4;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x42; 0x35; 0x28; 0xcd;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm13) *)
  0xc5; 0xfd; 0x6f; 0xd6;  (* VMOVDQA (%_% ymm2) (%_% ymm6) *)
  0xc5; 0xfd; 0x6f; 0xdf;  (* VMOVDQA (%_% ymm3) (%_% ymm7) *)
  0xc5; 0x7d; 0x7f; 0xc4;  (* VMOVDQA (%_% ymm4) (%_% ymm8) *)
  0xc5; 0x7d; 0x7f; 0xcd;  (* VMOVDQA (%_% ymm5) (%_% ymm9) *)
  0xc5; 0xfd; 0x6f; 0xb6; 0x00; 0x04; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rsi,1024))) *)
  0xc5; 0x7d; 0x6f; 0x86; 0x20; 0x04; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rsi,1056))) *)
  0xc5; 0x7d; 0x6f; 0x92; 0x00; 0x04; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdx,1024))) *)
  0xc5; 0x7d; 0x6f; 0xa2; 0x20; 0x04; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm12) (Memop Word256 (%% (rdx,1056))) *)
  0xc5; 0xc5; 0x73; 0xd6; 0x20;
                           (* VPSRLQ (%_% ymm7) (%_% ymm6) (Imm8 (word 32)) *)
  0xc4; 0xc1; 0x35; 0x73; 0xd0; 0x20;
                           (* VPSRLQ (%_% ymm9) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x41; 0x7e; 0x16; 0xda;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm10) *)
  0xc4; 0x41; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm12) *)
  0xc4; 0xc2; 0x4d; 0x28; 0xf2;
                           (* VPMULDQ (%_% ymm6) (%_% ymm6) (%_% ymm10) *)
  0xc4; 0xc2; 0x45; 0x28; 0xfb;
                           (* VPMULDQ (%_% ymm7) (%_% ymm7) (%_% ymm11) *)
  0xc4; 0x42; 0x3d; 0x28; 0xc4;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x42; 0x35; 0x28; 0xcd;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm13) *)
  0xc5; 0xcd; 0xd4; 0xd2;  (* VPADDQ (%_% ymm2) (%_% ymm6) (%_% ymm2) *)
  0xc5; 0xc5; 0xd4; 0xdb;  (* VPADDQ (%_% ymm3) (%_% ymm7) (%_% ymm3) *)
  0xc5; 0xbd; 0xd4; 0xe4;  (* VPADDQ (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xb5; 0xd4; 0xed;  (* VPADDQ (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xfd; 0x6f; 0xb6; 0x00; 0x08; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rsi,2048))) *)
  0xc5; 0x7d; 0x6f; 0x86; 0x20; 0x08; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rsi,2080))) *)
  0xc5; 0x7d; 0x6f; 0x92; 0x00; 0x08; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdx,2048))) *)
  0xc5; 0x7d; 0x6f; 0xa2; 0x20; 0x08; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm12) (Memop Word256 (%% (rdx,2080))) *)
  0xc5; 0xc5; 0x73; 0xd6; 0x20;
                           (* VPSRLQ (%_% ymm7) (%_% ymm6) (Imm8 (word 32)) *)
  0xc4; 0xc1; 0x35; 0x73; 0xd0; 0x20;
                           (* VPSRLQ (%_% ymm9) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x41; 0x7e; 0x16; 0xda;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm10) *)
  0xc4; 0x41; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm12) *)
  0xc4; 0xc2; 0x4d; 0x28; 0xf2;
                           (* VPMULDQ (%_% ymm6) (%_% ymm6) (%_% ymm10) *)
  0xc4; 0xc2; 0x45; 0x28; 0xfb;
                           (* VPMULDQ (%_% ymm7) (%_% ymm7) (%_% ymm11) *)
  0xc4; 0x42; 0x3d; 0x28; 0xc4;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x42; 0x35; 0x28; 0xcd;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm13) *)
  0xc5; 0xcd; 0xd4; 0xd2;  (* VPADDQ (%_% ymm2) (%_% ymm6) (%_% ymm2) *)
  0xc5; 0xc5; 0xd4; 0xdb;  (* VPADDQ (%_% ymm3) (%_% ymm7) (%_% ymm3) *)
  0xc5; 0xbd; 0xd4; 0xe4;  (* VPADDQ (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xb5; 0xd4; 0xed;  (* VPADDQ (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xfd; 0x6f; 0xb6; 0x00; 0x0c; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rsi,3072))) *)
  0xc5; 0x7d; 0x6f; 0x86; 0x20; 0x0c; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rsi,3104))) *)
  0xc5; 0x7d; 0x6f; 0x92; 0x00; 0x0c; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdx,3072))) *)
  0xc5; 0x7d; 0x6f; 0xa2; 0x20; 0x0c; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm12) (Memop Word256 (%% (rdx,3104))) *)
  0xc5; 0xc5; 0x73; 0xd6; 0x20;
                           (* VPSRLQ (%_% ymm7) (%_% ymm6) (Imm8 (word 32)) *)
  0xc4; 0xc1; 0x35; 0x73; 0xd0; 0x20;
                           (* VPSRLQ (%_% ymm9) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x41; 0x7e; 0x16; 0xda;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm10) *)
  0xc4; 0x41; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm12) *)
  0xc4; 0xc2; 0x4d; 0x28; 0xf2;
                           (* VPMULDQ (%_% ymm6) (%_% ymm6) (%_% ymm10) *)
  0xc4; 0xc2; 0x45; 0x28; 0xfb;
                           (* VPMULDQ (%_% ymm7) (%_% ymm7) (%_% ymm11) *)
  0xc4; 0x42; 0x3d; 0x28; 0xc4;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x42; 0x35; 0x28; 0xcd;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm13) *)
  0xc5; 0xcd; 0xd4; 0xd2;  (* VPADDQ (%_% ymm2) (%_% ymm6) (%_% ymm2) *)
  0xc5; 0xc5; 0xd4; 0xdb;  (* VPADDQ (%_% ymm3) (%_% ymm7) (%_% ymm3) *)
  0xc5; 0xbd; 0xd4; 0xe4;  (* VPADDQ (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xb5; 0xd4; 0xed;  (* VPADDQ (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xfd; 0x6f; 0xb6; 0x00; 0x10; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rsi,4096))) *)
  0xc5; 0x7d; 0x6f; 0x86; 0x20; 0x10; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rsi,4128))) *)
  0xc5; 0x7d; 0x6f; 0x92; 0x00; 0x10; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdx,4096))) *)
  0xc5; 0x7d; 0x6f; 0xa2; 0x20; 0x10; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm12) (Memop Word256 (%% (rdx,4128))) *)
  0xc5; 0xc5; 0x73; 0xd6; 0x20;
                           (* VPSRLQ (%_% ymm7) (%_% ymm6) (Imm8 (word 32)) *)
  0xc4; 0xc1; 0x35; 0x73; 0xd0; 0x20;
                           (* VPSRLQ (%_% ymm9) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x41; 0x7e; 0x16; 0xda;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm10) *)
  0xc4; 0x41; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm12) *)
  0xc4; 0xc2; 0x4d; 0x28; 0xf2;
                           (* VPMULDQ (%_% ymm6) (%_% ymm6) (%_% ymm10) *)
  0xc4; 0xc2; 0x45; 0x28; 0xfb;
                           (* VPMULDQ (%_% ymm7) (%_% ymm7) (%_% ymm11) *)
  0xc4; 0x42; 0x3d; 0x28; 0xc4;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x42; 0x35; 0x28; 0xcd;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm13) *)
  0xc5; 0xcd; 0xd4; 0xd2;  (* VPADDQ (%_% ymm2) (%_% ymm6) (%_% ymm2) *)
  0xc5; 0xc5; 0xd4; 0xdb;  (* VPADDQ (%_% ymm3) (%_% ymm7) (%_% ymm3) *)
  0xc5; 0xbd; 0xd4; 0xe4;  (* VPADDQ (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xb5; 0xd4; 0xed;  (* VPADDQ (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xfd; 0x6f; 0xb6; 0x00; 0x14; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rsi,5120))) *)
  0xc5; 0x7d; 0x6f; 0x86; 0x20; 0x14; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rsi,5152))) *)
  0xc5; 0x7d; 0x6f; 0x92; 0x00; 0x14; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdx,5120))) *)
  0xc5; 0x7d; 0x6f; 0xa2; 0x20; 0x14; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm12) (Memop Word256 (%% (rdx,5152))) *)
  0xc5; 0xc5; 0x73; 0xd6; 0x20;
                           (* VPSRLQ (%_% ymm7) (%_% ymm6) (Imm8 (word 32)) *)
  0xc4; 0xc1; 0x35; 0x73; 0xd0; 0x20;
                           (* VPSRLQ (%_% ymm9) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x41; 0x7e; 0x16; 0xda;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm10) *)
  0xc4; 0x41; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm12) *)
  0xc4; 0xc2; 0x4d; 0x28; 0xf2;
                           (* VPMULDQ (%_% ymm6) (%_% ymm6) (%_% ymm10) *)
  0xc4; 0xc2; 0x45; 0x28; 0xfb;
                           (* VPMULDQ (%_% ymm7) (%_% ymm7) (%_% ymm11) *)
  0xc4; 0x42; 0x3d; 0x28; 0xc4;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x42; 0x35; 0x28; 0xcd;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm13) *)
  0xc5; 0xcd; 0xd4; 0xd2;  (* VPADDQ (%_% ymm2) (%_% ymm6) (%_% ymm2) *)
  0xc5; 0xc5; 0xd4; 0xdb;  (* VPADDQ (%_% ymm3) (%_% ymm7) (%_% ymm3) *)
  0xc5; 0xbd; 0xd4; 0xe4;  (* VPADDQ (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xb5; 0xd4; 0xed;  (* VPADDQ (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xfd; 0x6f; 0xb6; 0x00; 0x18; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rsi,6144))) *)
  0xc5; 0x7d; 0x6f; 0x86; 0x20; 0x18; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rsi,6176))) *)
  0xc5; 0x7d; 0x6f; 0x92; 0x00; 0x18; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdx,6144))) *)
  0xc5; 0x7d; 0x6f; 0xa2; 0x20; 0x18; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm12) (Memop Word256 (%% (rdx,6176))) *)
  0xc5; 0xc5; 0x73; 0xd6; 0x20;
                           (* VPSRLQ (%_% ymm7) (%_% ymm6) (Imm8 (word 32)) *)
  0xc4; 0xc1; 0x35; 0x73; 0xd0; 0x20;
                           (* VPSRLQ (%_% ymm9) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x41; 0x7e; 0x16; 0xda;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm10) *)
  0xc4; 0x41; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm12) *)
  0xc4; 0xc2; 0x4d; 0x28; 0xf2;
                           (* VPMULDQ (%_% ymm6) (%_% ymm6) (%_% ymm10) *)
  0xc4; 0xc2; 0x45; 0x28; 0xfb;
                           (* VPMULDQ (%_% ymm7) (%_% ymm7) (%_% ymm11) *)
  0xc4; 0x42; 0x3d; 0x28; 0xc4;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x42; 0x35; 0x28; 0xcd;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm13) *)
  0xc5; 0xcd; 0xd4; 0xd2;  (* VPADDQ (%_% ymm2) (%_% ymm6) (%_% ymm2) *)
  0xc5; 0xc5; 0xd4; 0xdb;  (* VPADDQ (%_% ymm3) (%_% ymm7) (%_% ymm3) *)
  0xc5; 0xbd; 0xd4; 0xe4;  (* VPADDQ (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xb5; 0xd4; 0xed;  (* VPADDQ (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc4; 0xe2; 0x7d; 0x28; 0xf2;
                           (* VPMULDQ (%_% ymm6) (%_% ymm0) (%_% ymm2) *)
  0xc4; 0xe2; 0x7d; 0x28; 0xfb;
                           (* VPMULDQ (%_% ymm7) (%_% ymm0) (%_% ymm3) *)
  0xc4; 0x62; 0x7d; 0x28; 0xc4;
                           (* VPMULDQ (%_% ymm8) (%_% ymm0) (%_% ymm4) *)
  0xc4; 0x62; 0x7d; 0x28; 0xcd;
                           (* VPMULDQ (%_% ymm9) (%_% ymm0) (%_% ymm5) *)
  0xc4; 0xe2; 0x75; 0x28; 0xf6;
                           (* VPMULDQ (%_% ymm6) (%_% ymm1) (%_% ymm6) *)
  0xc4; 0xe2; 0x75; 0x28; 0xff;
                           (* VPMULDQ (%_% ymm7) (%_% ymm1) (%_% ymm7) *)
  0xc4; 0x42; 0x75; 0x28; 0xc0;
                           (* VPMULDQ (%_% ymm8) (%_% ymm1) (%_% ymm8) *)
  0xc4; 0x42; 0x75; 0x28; 0xc9;
                           (* VPMULDQ (%_% ymm9) (%_% ymm1) (%_% ymm9) *)
  0xc5; 0xed; 0xfb; 0xd6;  (* VPSUBQ (%_% ymm2) (%_% ymm2) (%_% ymm6) *)
  0xc5; 0xe5; 0xfb; 0xdf;  (* VPSUBQ (%_% ymm3) (%_% ymm3) (%_% ymm7) *)
  0xc4; 0xc1; 0x5d; 0xfb; 0xe0;
                           (* VPSUBQ (%_% ymm4) (%_% ymm4) (%_% ymm8) *)
  0xc4; 0xc1; 0x55; 0xfb; 0xe9;
                           (* VPSUBQ (%_% ymm5) (%_% ymm5) (%_% ymm9) *)
  0xc5; 0xed; 0x73; 0xd2; 0x20;
                           (* VPSRLQ (%_% ymm2) (%_% ymm2) (Imm8 (word 32)) *)
  0xc5; 0xfe; 0x16; 0xe4;  (* VMOVSHDUP (%_% ymm4) (%_% ymm4) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xd3; 0xaa;
                           (* VPBLENDD (%_% ymm2) (%_% ymm2) (%_% ymm3) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0x5d; 0x02; 0xe5; 0xaa;
                           (* VPBLENDD (%_% ymm4) (%_% ymm4) (%_% ymm5) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x7f; 0x17;  (* VMOVDQA (Memop Word256 (%% (rdi,0))) (%_% ymm2) *)
  0xc5; 0xfd; 0x7f; 0x67; 0x20;
                           (* VMOVDQA (Memop Word256 (%% (rdi,32))) (%_% ymm4) *)
  0x48; 0x83; 0xc6; 0x40;  (* ADD (% rsi) (Imm8 (word 64)) *)
  0x48; 0x83; 0xc2; 0x40;  (* ADD (% rdx) (Imm8 (word 64)) *)
  0x48; 0x83; 0xc7; 0x40;  (* ADD (% rdi) (Imm8 (word 64)) *)
  0x83; 0xc0; 0x01;        (* ADD (% eax) (Imm8 (word 1)) *)
  0x83; 0xf8; 0x10;        (* CMP (% eax) (Imm8 (word 16)) *)
  0x0f; 0x82; 0x2f; 0xfd; 0xff; 0xff;
                           (* JB (Imm32 (word 4294966575)) *)
  0xc5; 0xf8; 0x77         (* VZEROUPPER *)
];;

let MLDSA_POINTWISE_ACC_L7_EXEC = X86_MK_EXEC_RULE mldsa_pointwise_acc_l7_mc;;

(* ========================================================================= *)
(* Correctness proof                                                         *)
(* ========================================================================= *)

(* One iteration of the loop, from its pointers ai, bi, and ci, which the
   iterations advance by 64 from a, b, and c: the 16 coefficients it stores at
   ci, from the words at offsets 1024 * k + 4 * j of ai and bi, x k j and
   y k j. *)
let MLDSA_POINTWISE_ACC_L7_BODY = prove
 (`forall ai bi ci (x:num->num->int32) (y:num->num->int32) i pc.
    i < 16 /\
    aligned 32 ai /\ aligned 32 bi /\ aligned 32 ci /\
    nonoverlapping (word pc, 0x2E3) (ci, 64) /\
    (forall k. k < 7 ==> forall j. j < 16 ==> abs(ival(x k j)) <= &8380416) /\
    (forall k. k < 7 ==> forall j. j < 16 ==> abs(ival(y k j)) <= &75423752)
    ==> ensures x86
          (\s. bytes_loaded s (word pc) mldsa_pointwise_acc_l7_mc /\
               read RIP s = word(pc + 0xf) /\
               read RSI s = ai /\ read RDX s = bi /\ read RDI s = ci /\
               read RAX s = word i /\
               read YMM0 s = word_duplicate (word 58728449:int32) /\
               read YMM1 s = word_duplicate (word 8380417:int32) /\
               (forall k. k < 7 ==> forall j. j < 16 ==>
                 read(memory :> bytes32(word_add ai (word(1024 * k + 4 * j)))) s =
                 x k j) /\
               (forall k. k < 7 ==> forall j. j < 16 ==>
                 read(memory :> bytes32(word_add bi (word(1024 * k + 4 * j)))) s =
                 y k j))
          (\s. read RIP s = word(pc + 0x2da) /\
               read RSI s = word_add ai (word 64) /\
               read RDX s = word_add bi (word 64) /\
               read RDI s = word_add ci (word 64) /\
               read RAX s = word(i + 1) /\
               (read CF s <=> i + 1 < 16) /\
               (forall j. j < 16 ==>
                 let z = read(memory :> bytes32(word_add ci (word(4 * j)))) s in
                 (ival z == (ival(x 0 j) * ival(y 0 j) + ival(x 1 j) * ival(y 1 j) +
                         ival(x 2 j) * ival(y 2 j) + ival(x 3 j) * ival(y 3 j) +
                         ival(x 4 j) * ival(y 4 j) + ival(x 5 j) * ival(y 5 j) +
                         ival(x 6 j) * ival(y 6 j)) *
                            &(inverse_mod 8380417 4294967296)) (mod &8380417) /\
                 abs(ival z) <= &8380416))
          (MAYCHANGE [RIP; RSI; RDX; RDI; RAX] ,,
           MAYCHANGE [ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9;
                      ZMM10; ZMM11; ZMM12; ZMM13] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(ci, 64)])`,
  MLDSA_ACC_X86_BODY_TAC MLDSA_POINTWISE_ACC_L7_EXEC 7 135);;

let MLDSA_POINTWISE_ACC_L7_CORRECT = prove
 (`forall c a b consts x y pc.
    aligned 32 c /\
    aligned 32 a /\
    aligned 32 b /\
    aligned 32 consts /\
    nonoverlapping (word pc, 0x2E3) (c, 1024) /\
    nonoverlapping (word pc, 0x2E3) (a, 7168) /\
    nonoverlapping (word pc, 0x2E3) (b, 7168) /\
    nonoverlapping (word pc, 0x2E3) (consts, 64) /\
    nonoverlapping (c, 1024) (a, 7168) /\
    nonoverlapping (c, 1024) (b, 7168) /\
    nonoverlapping (c, 1024) (consts, 64) /\
    nonoverlapping (a, 7168) (consts, 64) /\
    nonoverlapping (b, 7168) (consts, 64)
    ==> ensures x86
          (\s. bytes_loaded s (word pc) mldsa_pointwise_acc_l7_mc /\
              read RIP s = word pc /\
              C_ARGUMENTS [c; a; b; consts] s /\
              wordlist_from_memory(consts,16) s =
                MAP (iword: int -> 32 word) mldsa_pointwise_acc_consts /\
              (forall i. i < 1792 ==> abs(ival(x i)) <= &8380416) /\
              (forall i. i < 1792 ==> abs(ival(y i)) <= &75423752) /\
              (forall i. i < 1792 ==>
                read(memory :> bytes32(word_add a (word(4 * i)))) s = x i) /\
              (forall i. i < 1792 ==>
                read(memory :> bytes32(word_add b (word(4 * i)))) s = y i))
          (\s. read RIP s = word(pc + 0x2E3) /\
              (forall i. i < 256 ==>
                let zi = read(memory :> bytes32(word_add c (word(4 * i)))) s in
                (ival zi == mldsa_pointwise_acc_l7 (ival o x) (ival o y) i)
                  (mod &8380417) /\
                abs(ival zi) <= &8380416))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE [RAX] ,, MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes(c, 1024)])`,
  MLDSA_ACC_X86_CORRECT_TAC MLDSA_POINTWISE_ACC_L7_EXEC 7 mldsa_pointwise_acc_l7
    MLDSA_POINTWISE_ACC_L7_BODY 0x2da);;
