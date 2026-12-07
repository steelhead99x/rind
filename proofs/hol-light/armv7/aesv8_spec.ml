(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* AES on the AArch32 crypto extension, which rind's proofs of aws-lc's      *)
(* aesv8-armx routines state their results in.                               *)
(* ========================================================================= *)

(* Every value here is little-endian, as the routines load a block or round
   key from memory: byte i of a 128-bit word is its bits 8i to 8i + 7, which
   is how Vale's AES spec lays out a state (its quad32), so Lean restates
   these definitions over Vale's own (Rind/Armv7/AesHw.lean). *)

needs "armv7/lib.ml";;

(* ------------------------------------------------------------------------- *)
(* The ciphers, as the instructions run them.                                *)
(* ------------------------------------------------------------------------- *)

(* aesv8_encrypt ks b is the cipher of the block b under the round keys
   ks = [k0; ...; kn]: AESE and AESMC with k0 to k(n-2), AESE with k(n-1),
   then XOR kn, which is how aes_hw_encrypt and aes_hw_ctr32_encrypt_blocks
   run it. AESE XORs its key in before SubBytes and ShiftRows, so these are
   FIPS 197's rounds grouped differently. *)
let aesv8_rounds = define
 `(!s:int128. aesv8_rounds [] s = s) /\
  (!k ks s:int128. aesv8_rounds (CONS k ks) s = aesv8_rounds ks (aesmc (aese s k)))`;;

let aesv8_encrypt = new_definition
 `aesv8_encrypt (ks:int128 list) (b:int128) =
    word_xor (aese (aesv8_rounds (BUTLAST (BUTLAST ks)) b) (LAST (BUTLAST ks)))
             (LAST ks)`;;

(* aesv8_decrypt is the same with AESD and AESIMC: FIPS 197's equivalent
   inverse cipher, under the schedule aes_hw_set_decrypt_key writes. *)
let aesv8_dec_rounds = define
 `(!s:int128. aesv8_dec_rounds [] s = s) /\
  (!k ks s:int128. aesv8_dec_rounds (CONS k ks) s =
                   aesv8_dec_rounds ks (aesimc (aesd s k)))`;;

let aesv8_decrypt = new_definition
 `aesv8_decrypt (ks:int128 list) (b:int128) =
    word_xor (aesd (aesv8_dec_rounds (BUTLAST (BUTLAST ks)) b) (LAST (BUTLAST ks)))
             (LAST ks)`;;

(* ------------------------------------------------------------------------- *)
(* Round keys in memory.                                                     *)
(* ------------------------------------------------------------------------- *)

let rec AESV8_SUCS_CONV tm = TRY_CONV (num_CONV THENC RAND_CONV AESV8_SUCS_CONV) tm;;

(* AESV8_EXPAND n: a list of n elements is the list of them. *)
let AESV8_EXPAND n =
  let ks = `ks:int128 list` in
  let lst = mk_list(map (fun i -> mk_comb(mk_comb(`EL:num->int128 list->int128`,
                       mk_small_numeral i), ks)) (0--(n-1)), `:int128`) in
  let len = mk_eq(`LENGTH(ks:int128 list)`, mk_small_numeral n) in
  prove(mk_imp(len, mk_eq(ks, lst)),
    SPEC_TAC(ks,ks) THEN
    GEN_TAC THEN CONV_TAC(LAND_CONV(RAND_CONV AESV8_SUCS_CONV)) THEN
    REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; IMP_CONJ] THEN
    REPEAT(REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REFL_TAC);;

let AESV8_EXPAND_11 = AESV8_EXPAND 11;;
let AESV8_EXPAND_13 = AESV8_EXPAND 13;;
let AESV8_EXPAND_15 = AESV8_EXPAND 15;;

(* The ciphers of a schedule of n round keys, as their rounds. *)
let AESV8_CIPHER_CONV =
  REWRITE_CONV[aesv8_encrypt; aesv8_decrypt; BUTLAST; LAST; NOT_CONS_NIL;
               aesv8_rounds; aesv8_dec_rounds];;

(* With round key j of ks at key + 16 j among the assumptions, for each
   j < n, adds each key's two 64-bit halves, as the loads read them. *)
let AESV8_KEY_HALVES_TAC n =
  FIRST_X_ASSUM(fun th ->
    if is_forall (concl th) &&
       can (find_term (fun t -> try fst(dest_const(rator(rator t))) = "EL"
                                with Failure _ -> false)) (concl th)
    then MAP_EVERY (fun j ->
           let th' = CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)
                       (MP (SPEC (mk_small_numeral j) th)
                           (EQT_ELIM(NUM_REDUCE_CONV
                              (mk_binop `(<):num->num->bool` (mk_small_numeral j)
                                 (mk_small_numeral n))))) in
           let th'' = REWRITE_RULE[WORD_ADD_0] th' in
           let halves = MATCH_MP READ_BYTES128_HALVES th'' in
           STRIP_ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)
                              (REWRITE_RULE[WORD_ADD_ADD_WORD] halves)))
         (0--(n-1))
    else NO_TAC);;

(* Splits a goal whose first hypothesis is that the rounds n are 10, 12, or
   14, as the routines read them from the schedule, and applies tac n to
   each. *)
let AESV8_ROUNDS_TAC (tac:int->tactic) =
  REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THENL map tac [10; 12; 14];;

(* ------------------------------------------------------------------------- *)
(* The key schedules.                                                        *)
(* ------------------------------------------------------------------------- *)

(* FIPS 197's key schedules, a round key at a time as the routines expand
   them, each word little-endian as Vale's are. Lean proves these are Vale's
   key_to_round_keys_LE (Rind/Armv7/AesHw.lean), through the lemmas
   Rind/Aes.lean proves of Vale's schedule for the vector expansions. *)

(* FIPS 197's round constants: Vale's aes_rcon, each the constant in the
   low byte of a 32-bit word. *)
let aesv8_rcon = new_definition
 `aesv8_rcon (i:num) : int32 =
    EL i [word 0x01; word 0x02; word 0x04; word 0x08; word 0x10;
          word 0x20; word 0x40; word 0x80; word 0x1b; word 0x36]`;;

(* The four words after those of t when the first adds c: each the word four
   back XOR the one before it. *)
let aesv8_next_key = new_definition
 `aesv8_next_key (t:int128) (c:int32) : int128 =
    let w0 = word_xor (word_subword t (0,32)) c in
    let w1 = word_xor (word_subword t (32,32)) w0 in
    let w2 = word_xor (word_subword t (64,32)) w1 in
    let w3 = word_xor (word_subword t (96,32)) w2 in
    word_join (word_join w3 w2:int64) (word_join w1 w0:int64)`;;

(* RotWord, SubWord, and round constant i of the word w. *)
let aesv8_rot_sub = new_definition
 `aesv8_rot_sub (w:int32) (i:num) =
    word_xor (aes_subword (word_ror w 8)) (aesv8_rcon i)`;;

(* AES-128's round key r of the key k. *)
let aesv8_key128 = define
 `(!k:int128. aesv8_key128 k 0 = k) /\
  (!k r. aesv8_key128 k (SUC r) =
         aesv8_next_key (aesv8_key128 k r)
           (aesv8_rot_sub (word_subword (aesv8_key128 k r) (96,32)) r))`;;

(* AES-192's words 6j to 6j + 3 and 6j + 4 to 6j + 5 of the key q, d. *)
let aesv8_key192 = define
 `(!(q:int128) (d:int64). aesv8_key192 q d 0 = (q,d)) /\
  (!q d j. aesv8_key192 q d (SUC j) =
     let x' = aesv8_next_key (FST (aesv8_key192 q d j))
                (aesv8_rot_sub (word_subword (SND (aesv8_key192 q d j)) (32,32)) j) in
     let w0 = word_xor (word_subword (SND (aesv8_key192 q d j)) (0,32))
                       (word_subword x' (96,32)):int32 in
     (x', word_join (word_xor (word_subword (SND (aesv8_key192 q d j)) (32,32)) w0)
                    w0:int64))`;;

(* AES-256's round keys 2s and 2s + 1 of the key a, b. *)
let aesv8_key256 = define
 `(!a b:int128. aesv8_key256 a b 0 = (a,b)) /\
  (!a b s. aesv8_key256 a b (SUC s) =
     let x' = aesv8_next_key (FST (aesv8_key256 a b s))
                (aesv8_rot_sub (word_subword (SND (aesv8_key256 a b s)) (96,32)) s) in
     (x', aesv8_next_key (SND (aesv8_key256 a b s))
                         (aes_subword (word_subword x' (96,32)))))`;;

(* The nk + 7 round keys of the key of nk = 4, 6, or 8 words that memory
   holds as the number k: AES-192's words, six a step, run on from one
   round key into the next. *)
let aesv8_key_schedule = new_definition
 `aesv8_key_schedule nk k : int128 list =
    if nk = 4 then list_of_seq (aesv8_key128 (word k)) 11
    else if nk = 6 then
      list_of_seq
       (\i. let p = aesv8_key192 (word k) (word (k DIV 2 EXP 128)) in
            if i MOD 3 = 0 then FST (p (2 * (i DIV 3)))
            else if i MOD 3 = 1
            then word_join (word_subword (FST (p (2 * (i DIV 3) + 1))) (0,64):int64)
                           (SND (p (2 * (i DIV 3))))
            else word_join (SND (p (2 * (i DIV 3) + 1)))
                           (word_subword (FST (p (2 * (i DIV 3) + 1))) (64,64):int64)) 13
    else
      list_of_seq
       (\i. let p = aesv8_key256 (word k) (word (k DIV 2 EXP 128)) in
            if EVEN i then FST (p (i DIV 2)) else SND (p (i DIV 2))) 15`;;

(* The schedule aes_hw_set_decrypt_key writes for FIPS 197's equivalent
   inverse cipher: the encryption schedule's round keys in reverse, with
   AESIMC (InvMixColumns) applied to all but the first and last. *)
let aesv8_dec_key_schedule = new_definition
 `aesv8_dec_key_schedule nk k : int128 list =
    list_of_seq (\i. let rk = EL ((nk + 6) - i) (aesv8_key_schedule nk k) in
                     if i = 0 \/ i = nk + 6 then rk else aesimc rk) (nk + 7)`;;
