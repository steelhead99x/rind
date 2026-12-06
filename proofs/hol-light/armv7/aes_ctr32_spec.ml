(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* AES-CTR's 32-bit counter blocks, which rind's proofs of armv7's CTR32     *)
(* routines state their results in.                                          *)
(* ========================================================================= *)

needs "aarch32/proofs/base.ml";;

(* The counter block i after iv, as aws-lc's CTR32 routines count: bytes 12 to
   15 of the block, its top 32 bits read little-endian, are a big-endian
   counter that adds i modulo 2^32; the other 12 bytes stay. The same
   definition as x86_64/aes_hw_spec.ml's, which loads only on the x86
   model. *)
let aes_ctr32_block = new_definition
 `aes_ctr32_block (iv:int128) (i:num) : int128 =
    word_join
      (word_bytereverse
         (word_add (word_bytereverse (word_subword iv (96,32):int32))
                   (word i)):int32)
      (word_subword iv (0,96):96 word)`;;

let AES_CTR32_BLOCK_0 = prove
 (`!iv. aes_ctr32_block iv 0 = iv`,
  REWRITE_TAC[aes_ctr32_block; WORD_ADD_0] THEN CONV_TAC WORD_BLAST);;
