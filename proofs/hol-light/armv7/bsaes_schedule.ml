(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The round keys aws-lc's armv7 bsaes reads, which rind's proofs of the     *)
(* routines that write and read them state their results in.                 *)
(* ========================================================================= *)

needs "aarch32/proofs/base.ml";;

(* A FIPS 197 round key k, its byte 0 most significant, as bsaes keeps it:
   aes-armv4.pl's layout, which stores each of the key's four 32-bit words
   as a little-endian word, so the 16 bytes read little-endian hold the
   words in reverse order. *)
let bsaes_round_key = new_definition
 `bsaes_round_key (k:int128) : int128 = word_reversefields 32 k`;;

(* The round keys of the AES_KEY bsaes reads, for FIPS 197 round keys ks
   with n middle rounds: round key j at byte 16 * j, for j < n + 2. The
   AES_KEY also holds the round count n + 1 at byte 240, which theorems
   state separately. vpaes_encrypt_key_to_bsaes writes both, and
   _bsaes_key_convert reads them for bsaes_ctr32_encrypt_blocks. *)
let bsaes_schedule = new_definition
 `bsaes_schedule n (ks:int128 list) =
    list_of_seq (\j. bsaes_round_key (EL j ks)) (n + 2)`;;

let BSAES_SCHEDULE_EL = prove
 (`!n ks j. j < n + 2 ==> EL j (bsaes_schedule n ks) = bsaes_round_key (EL j ks)`,
  SIMP_TAC[bsaes_schedule; EL_LIST_OF_SEQ]);;

(* Each of a round key's little-endian words in memory is its FIPS 197 word,
   as aes-armv4.pl's loads expect. *)
let BSAES_ROUND_KEY_WORDS = prove
 (`!k. word_subword (bsaes_round_key k) (0,32):int32 = word_subword k (96,32) /\
       word_subword (bsaes_round_key k) (32,32):int32 = word_subword k (64,32) /\
       word_subword (bsaes_round_key k) (64,32):int32 = word_subword k (32,32) /\
       word_subword (bsaes_round_key k) (96,32):int32 = word_subword k (0,32)`,
  REWRITE_TAC[bsaes_round_key; WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD;
              BIT_WORD_REVERSEFIELDS; DIMINDEX_32; DIMINDEX_128] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;
