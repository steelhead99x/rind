(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* FIPS 197 Algorithm 2, Nk = 6. Words and round keys use the standard's
   byte order, as in common/fips197.ml's AES-128 and AES-256 schedules. *)

needs "common/fips197.ml";;

let aes192_key_word = define
 `aes192_key_word (key:192 word) i : 32 word =
    if i < 6 then word_subword key (32 * (5 - i),32)
    else if i MOD 6 = 0 then
      aes_kexp_core (EL (i DIV 6 - 1) aes_rcon)
                    (aes192_key_word key (i - 1)) (aes192_key_word key (i - 6))
    else word_xor (aes192_key_word key (i - 6)) (aes192_key_word key (i - 1))`;;

let aes192_key_expansion = new_definition
 `aes192_key_expansion key =
    list_of_seq (\r. word_join4_32_128
      (aes192_key_word key (4 * r), aes192_key_word key (4 * r + 1),
       aes192_key_word key (4 * r + 2), aes192_key_word key (4 * r + 3))) 13`;;

(* Appendix A.2 checks all 52 words, including the round keys that span two
   six-word groups. Evaluate each word once using its two predecessors. *)
let AES192_APPENDIX_A2 = prove
 (`aes192_key_expansion
     (word 0x8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b) =
   [word 0x8e73b0f7da0e6452c810f32b809079e5;
    word 0x62f8ead2522c6b7bfe0c91f72402f5a5;
    word 0xec12068e6c827f6b0e7a95b95c56fec2;
    word 0x4db7b4bd69b5411885a74796e92538fd;
    word 0xe75fad44bb095386485af05721efb14f;
    word 0xa448f6d94d6dce24aa326360113b30e6;
    word 0xa25e7ed583b1cf9a27f939436a94f767;
    word 0xc0a69407d19da4e1ec1786eb6fa64971;
    word 0x485f703222cb8755e26d135233f0b7b3;
    word 0x40beeb282f18a2596747d26b458c553e;
    word 0xa7e1466c9411f1df821f750aad07d753;
    word 0xca4005388fcc5006282d166abc3ce7b5;
    word 0xe98ba06f448c773c8ecc720401002202]`,
  let word_at =
    `aes192_key_word (word 0x8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b)` in
  let eval_word known i =
    let tm = mk_comb(word_at,mk_small_numeral i) in
    let th = (REWR_CONV (SPEC_ALL aes192_key_word) THENC
              NUM_REDUCE_CONV THENC REWRITE_CONV[COND_CLAUSES] THENC
              REWRITE_CONV known THENC REWRITE_CONV[aes_rcon] THENC
              ONCE_DEPTH_CONV EL_CONV THENC AES_KEXP_CONV THENC
              WORD_REDUCE_CONV) tm in
    th::known in
  let words = itlist (fun i known -> eval_word known i) (rev (0--51)) [] in
  REWRITE_TAC[aes192_key_expansion] THEN
  CONV_TAC(ONCE_DEPTH_CONV LIST_OF_SEQ_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC words THEN
  CONV_TAC(LAND_CONV WORD_JOIN4_32_128_CONV) THEN REFL_TAC);;
