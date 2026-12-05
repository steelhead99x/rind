(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The table rind's AVX2 ML-DSA multiply-accumulate wrappers pass.           *)
(* ========================================================================= *)

(* MLDSA_POINTWISE_ACC_L{4,5,7}_CORRECT take the 16 words at consts to be
   s2n-bignum's mldsa_pointwise_acc_consts, q and then q^-1 mod 2^32 in eight
   lanes each. rind's wrappers in low::x86_64::mldsa pass a pointer to the
   static QDATA, whose first 64 bytes, the ones the blocks read, admin/prove
   writes, as rind's release build emits them, to
   x86_64/mldsa_pointwise_acc_qdata.bin. The definition fails unless they are
   those words, each little-endian, and MLDSA_POINTWISE_ACC_QDATA proves the
   theorems' hypothesis on consts wherever they are loaded. *)

needs "x86/proofs/base.ml";;
needs "common/mlkem_mldsa.ml";;

let mldsa_pointwise_acc_qdata =
  let words =
    map (dest_small_numeral o rand)
      (dest_list(rhs(concl mldsa_pointwise_acc_consts))) in
  define_assert_word_list "mldsa_pointwise_acc_qdata"
    (term_of_bytes (load_file "x86_64/mldsa_pointwise_acc_qdata.bin"))
    (List.concat_map
      (fun w -> [w land 255; (w lsr 8) land 255; (w lsr 16) land 255; w lsr 24])
      words);;

let MLDSA_POINTWISE_ACC_QDATA = prove
 (`forall (s:x86state) (consts:int64).
     bytes_loaded s consts mldsa_pointwise_acc_qdata
     ==> wordlist_from_memory(consts,16) s =
           MAP (iword:int->int32) mldsa_pointwise_acc_consts`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`consts:int64`; `16`; `64`;
                 `MAP (iword:int->int32) mldsa_pointwise_acc_consts`;
                 `s:x86state`] WORDLIST_FROM_MEMORY_EQ_ALT) THEN
  ANTS_TAC THENL [REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[mldsa_pointwise_acc_qdata; mldsa_pointwise_acc_consts; MAP] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
  REWRITE_TAC[num_of_bytelist; num_of_wordlist; DIMINDEX_32] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV);;
