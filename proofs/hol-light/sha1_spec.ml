(* SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0 *)

(* FIPS 180-4 section 6.1.2. The message block consists of sixteen words
   assembled big-endian. The chaining state is [a;b;c;d;e], in memory
   order. Neither representation depends on the machine's vector layout. *)

needs "arm/proofs/sha256.ml";;

let sha1_f = new_definition
 `sha1_f t (x:int32) y z =
    if t < 20 then sha_choose x y z
    else if 40 <= t /\ t < 60 then sha_maj x y z
    else word_xor x (word_xor y z)`;;

let sha1_k = new_definition
 `sha1_k t : int32 = word
    (if t < 20 then 0x5a827999 else if t < 40 then 0x6ed9eba1
     else if t < 60 then 0x8f1bbcdc else 0xca62c1d6)`;;

let sha1_msg_schedule = define
 `sha1_msg_schedule (m:int32 list) t =
    if t < 16 then EL t m else
    word_rol (word_xor (sha1_msg_schedule m (t - 3))
              (word_xor (sha1_msg_schedule m (t - 8))
               (word_xor (sha1_msg_schedule m (t - 14))
                         (sha1_msg_schedule m (t - 16))))) 1`;;

let sha1_working_step = new_definition
 `sha1_working_step f (kw:int32) (h:int32 list) =
    [word_add (EL 4 h) (word_add (word_rol (EL 0 h) 5)
      (word_add (f (EL 1 h) (EL 2 h) (EL 3 h)) kw));
     EL 0 h; word_rol (EL 1 h) 30; EL 2 h; EL 3 h]`;;

let sha1_compress_rounds = define
 `sha1_compress_rounds m (h:int32 list) 0 = h /\
  sha1_compress_rounds m h (t + 1) =
    sha1_working_step (sha1_f t) (word_add (sha1_k t) (sha1_msg_schedule m t))
                      (sha1_compress_rounds m h t)`;;

let sha1_block = new_definition
 `sha1_block m h =
    let r = sha1_compress_rounds m h 80 in
    [word_add (EL 0 r) (EL 0 h); word_add (EL 1 r) (EL 1 h);
     word_add (EL 2 r) (EL 2 h); word_add (EL 3 r) (EL 3 h);
     word_add (EL 4 r) (EL 4 h)]`;;

let sha1_hash_blocks = define
 `sha1_hash_blocks (m:num->int32 list) h 0 = h /\
  sha1_hash_blocks m h (n + 1) = sha1_block (m n) (sha1_hash_blocks m h n)`;;

(* Check the schedule, all four phases and feed-forward against SHA-1("abc").
   Evaluate each word and working state once; expanding the recurrence
   literally would duplicate the preceding sixteen words at every step. *)
let SHA1_ABC_KAT = prove
 (`sha1_block
    [word 0x61626380; word 0; word 0; word 0; word 0; word 0; word 0; word 0;
     word 0; word 0; word 0; word 0; word 0; word 0; word 0; word 24]
    [word 0x67452301; word 0xefcdab89; word 0x98badcfe; word 0x10325476;
     word 0xc3d2e1f0] =
    [word 0xa9993e36; word 0x4706816a; word 0xba3e2571; word 0x7850c26c;
     word 0x9cd0d89d]`,
  W(fun (_,goal) ->
    let _,args = strip_comb (lhs goal) in
    let at t = vsubst [hd args,`m:int32 list`; hd(tl args),`h:int32 list`;
                       mk_small_numeral t,`t:num`] in
    let words = Array.make 80 TRUTH in
    let state = ref (REWRITE_CONV[sha1_compress_rounds]
                       (at 0 `sha1_compress_rounds m h 0`)) in
    for t = 0 to 79 do
      words.(t) <- CONV_RULE (RAND_CONV (DEPTH_CONV NUM_RED_CONV THENC
        (if t < 16 then REWRITE_CONV[] THENC EL_CONV
         else REWRITE_CONV[words.(t-3); words.(t-8); words.(t-14); words.(t-16)]
              THENC WORD_REDUCE_CONV)))
        (REWR_CONV sha1_msg_schedule (at t `sha1_msg_schedule m t`));
      state := CONV_RULE (LAND_CONV (RAND_CONV NUM_RED_CONV))
        ((REWR_CONV (CONJUNCT2 sha1_compress_rounds) THENC
          REWRITE_CONV[!state; words.(t); sha1_working_step; sha1_f; sha1_k;
                       sha_choose; sha_maj] THENC DEPTH_CONV EL_CONV THENC
          DEPTH_CONV NUM_RED_CONV THENC REWRITE_CONV[] THENC WORD_REDUCE_CONV)
         (at t `sha1_compress_rounds m h (t + 1)`))
    done;
    REWRITE_TAC[sha1_block; !state] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC WORD_REDUCE_CONV));;
