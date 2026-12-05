(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* One lane of the NEON kernels. The two carry chains start at limbs 0
   and 3. Limbs 1 and 4 keep their last incoming carry. *)

let poly1305_radix26 = new_definition
 `poly1305_radix26 (a0,a1,a2,a3,a4) =
    a0 + 2 EXP 26 * a1 + 2 EXP 52 * a2 + 2 EXP 78 * a3 + 2 EXP 104 * a4`;;

let poly1305_bounded = new_definition
 `poly1305_bounded k (a0,a1,a2,a3,a4) <=>
    a0 < 2 EXP k /\ a1 < 2 EXP k /\ a2 < 2 EXP k /\
    a3 < 2 EXP k /\ a4 < 2 EXP k`;;

let poly1305_convolution = new_definition
 `poly1305_convolution (a0,a1,a2,a3,a4) (b0,b1,b2,b3,b4) =
   (a0*b0 + 5*(a1*b4 + a2*b3 + a3*b2 + a4*b1),
    a0*b1 + a1*b0 + 5*(a2*b4 + a3*b3 + a4*b2),
    a0*b2 + a1*b1 + a2*b0 + 5*(a3*b4 + a4*b3),
    a0*b3 + a1*b2 + a2*b1 + a3*b0 + 5*a4*b4,
    a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0)`;;

let POLY1305_CONVOLUTION_CORRECT = prove
 (`!a b. (poly1305_radix26 (poly1305_convolution a b) ==
           poly1305_radix26 a * poly1305_radix26 b) (mod (2 EXP 130 - 5))`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_convolution; poly1305_radix26] THEN
  MAP_EVERY X_GEN_TAC
    [`a0:num`;`a1:num`;`a2:num`;`a3:num`;`a4:num`;
     `b0:num`;`b1:num`;`b2:num`;`b3:num`;`b4:num`] THEN
  MATCH_MP_TAC(NUMBER_RULE `!q:num. x + q*p = y ==> (x == y) (mod p)`) THEN
  EXISTS_TAC `a1*b4 + a2*b3 + a3*b2 + a4*b1 +
              2 EXP 26 * (a2*b4 + a3*b3 + a4*b2) +
              2 EXP 52 * (a3*b4 + a4*b3) + 2 EXP 78 * a4*b4` THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUM_RING);;

(* The caller can add a message limb to a loose limb before multiplying.
   Even that unreduced sum fits 28 bits, and its multiplier fits 27. *)
let POLY1305_CONVOLUTION_BOUND = prove
 (`!a b. poly1305_bounded 28 a /\ poly1305_bounded 27 b
         ==> poly1305_bounded 60 (poly1305_convolution a b)`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_convolution; poly1305_bounded] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM BOUNDER_TAC[]);;

let poly1305_carry26 = new_definition
 `poly1305_carry26 (a0,a1,a2,a3,a4) =
    let b = 2 EXP 26 in
    let t1 = a1 + a0 DIV b and t4 = a4 + a3 DIV b in
    let t2 = a2 + t1 DIV b and t0 = a0 MOD b + 5 * (t4 DIV b) in
    let t3 = a3 MOD b + t2 DIV b in
    (t0 MOD b, t1 MOD b + t0 DIV b, t2 MOD b,
     t3 MOD b, t4 MOD b + t3 DIV b)`;;

let POLY1305_CARRY26_CORRECT = prove
 (`!a. (poly1305_radix26 (poly1305_carry26 a) == poly1305_radix26 a)
       (mod (2 EXP 130 - 5))`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_carry26; LET_DEF; LET_END_DEF;
              poly1305_radix26] THEN
  MAP_EVERY X_GEN_TAC [`a0:num`; `a1:num`; `a2:num`; `a3:num`; `a4:num`] THEN
  MATCH_MP_TAC(NUMBER_RULE `!q:num. x + q*p = y ==> (x == y) (mod p)`) THEN
  EXISTS_TAC `(a4 + a3 DIV 2 EXP 26) DIV 2 EXP 26` THEN ARITH_TAC);;

let POLY1305_CARRY26_BOUND = prove
 (`!a. poly1305_bounded 62 a ==> poly1305_bounded 27 (poly1305_carry26 a)`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_bounded; poly1305_carry26;
              LET_DEF; LET_END_DEF] THEN ARITH_TAC);;

let poly1305_add26 = new_definition
 `poly1305_add26 (a0,a1,a2,a3,a4) (b0,b1,b2,b3,b4) =
    (a0+b0,a1+b1,a2+b2,a3+b3,a4+b4)`;;

let POLY1305_ADD26 = prove
 (`!a b. poly1305_radix26 (poly1305_add26 a b) =
         poly1305_radix26 a + poly1305_radix26 b`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_add26; poly1305_radix26] THEN
  REPEAT GEN_TAC THEN CONV_TAC NUM_RING);;

let poly1305_addmul26 = new_definition
 `poly1305_addmul26 x y c =
    poly1305_carry26 (poly1305_convolution (poly1305_add26 x c) y)`;;

let POLY1305_ADDMUL26 = prove
 (`!x y c. poly1305_bounded 28 (poly1305_add26 x c) /\ poly1305_bounded 27 y
     ==> poly1305_bounded 27 (poly1305_addmul26 x y c) /\
         (poly1305_radix26 (poly1305_addmul26 x y c) ==
          (poly1305_radix26 x + poly1305_radix26 c) * poly1305_radix26 y)
          (mod (2 EXP 130 - 5))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly1305_addmul26] THENL
   [MATCH_MP_TAC POLY1305_CARRY26_BOUND THEN
    MP_TAC (SPECL [`poly1305_add26 x c`; `y:num#num#num#num#num`]
      POLY1305_CONVOLUTION_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC (`poly1305_convolution (poly1305_add26 x c) y`,`d:num#num#num#num#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; poly1305_bounded] THEN ARITH_TAC;
    MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `poly1305_radix26 (poly1305_convolution (poly1305_add26 x c) y)` THEN
    REWRITE_TAC[POLY1305_CARRY26_CORRECT; GSYM POLY1305_ADD26; POLY1305_CONVOLUTION_CORRECT]]);;

(* In the blocks routine the last complete block in each lane enters the
   multiply-accumulate registers directly: the four little-endian words
   are shifted to their bit positions, and the high one is in limb 4. *)
let poly1305_block_words = new_definition
 `poly1305_block_words (w0:int32) (w1:int32) (w2:int32) (w3:int32) =
    (val w0, 2 EXP 6 * val w1, 2 EXP 12 * val w2, 2 EXP 18 * val w3, 2 EXP 24)`;;

let POLY1305_BLOCK_WORDS = prove
 (`!w0 w1 w2 w3.
     poly1305_radix26 (poly1305_block_words w0 w1 w2 w3) =
     val w0 + 2 EXP 32 * val w1 + 2 EXP 64 * val w2 + 2 EXP 96 * val w3 + 2 EXP 128 /\
     poly1305_bounded 50 (poly1305_block_words w0 w1 w2 w3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[poly1305_radix26; poly1305_block_words; poly1305_bounded] THEN
  MAP_EVERY (MP_TAC o C SPEC (INST_TYPE [`:32`,`:N`] VAL_BOUND))
    [`w0:int32`;`w1:int32`;`w2:int32`;`w3:int32`] THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

let poly1305_split26 = new_definition
 `poly1305_split26 m =
    (m MOD 2 EXP 26, (m DIV 2 EXP 26) MOD 2 EXP 26,
     (m DIV 2 EXP 52) MOD 2 EXP 26, (m DIV 2 EXP 78) MOD 2 EXP 26,
     m DIV 2 EXP 104)`;;

let POLY1305_SPLIT26 = prove
 (`!m. m < 2 EXP 130 ==> poly1305_bounded 26 (poly1305_split26 m) /\
                           poly1305_radix26 (poly1305_split26 m) = m`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[poly1305_split26; poly1305_bounded; poly1305_radix26] THEN
  SIMP_TAC[MOD_LT_EQ; RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
  MAP_EVERY (fun t -> MP_TAC (SPECL [t;`2 EXP 26`] (CONJUNCT1 DIVISION_SIMP)))
    [`m:num`;`m DIV 2 EXP 26`;`m DIV 2 EXP 52`;`m DIV 2 EXP 78`] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_ARITH_TAC);;

(* Both loops accumulate in 64-bit lanes before applying the same reduction.
   The 64-byte body includes one more product, by the precomputed r². *)
let POLY1305_BLOCK_SUM_BOUND = prove
 (`!a b m. poly1305_bounded 60 a /\ poly1305_bounded 60 b /\ poly1305_bounded 50 m
           ==> poly1305_bounded 62 (poly1305_add26 (poly1305_add26 a b) m)`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_add26; poly1305_bounded] THEN ARITH_TAC);;

let POLY1305_ONE_BLOCK_SUM_BOUND = prove
 (`!a m. poly1305_bounded 60 a /\ poly1305_bounded 50 m ==>
         poly1305_bounded 62 (poly1305_add26 a m)`,
  REWRITE_TAC[FORALL_PAIR_THM; poly1305_add26; poly1305_bounded] THEN ARITH_TAC);;

let POLY1305_BLOCK_PAIR26 = prove
 (`!h r2 m. poly1305_bounded 28 h /\ poly1305_bounded 27 r2 /\ poly1305_bounded 50 m
    ==> let out = poly1305_carry26 (poly1305_add26 (poly1305_convolution h r2) m) in
        poly1305_bounded 27 out /\
        (poly1305_radix26 out == poly1305_radix26 h * poly1305_radix26 r2 +
                                 poly1305_radix26 m) (mod (2 EXP 130 - 5))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[POLY1305_CARRY26_BOUND; POLY1305_CONVOLUTION_BOUND; POLY1305_ONE_BLOCK_SUM_BOUND];
    MATCH_MP_TAC CONG_TRANS THEN
    EXISTS_TAC `poly1305_radix26 (poly1305_add26 (poly1305_convolution h r2) m)` THEN
    REWRITE_TAC[POLY1305_CARRY26_CORRECT; POLY1305_ADD26] THEN
    MATCH_MP_TAC CONG_ADD THEN REWRITE_TAC[CONG_REFL; POLY1305_CONVOLUTION_CORRECT]]);;

let POLY1305_TWO_BLOCK_PAIRS26 = prove
 (`!h r4 m1 r2 m2. poly1305_bounded 28 h /\ poly1305_bounded 27 r4 /\
                   poly1305_bounded 28 m1 /\ poly1305_bounded 27 r2 /\
                   poly1305_bounded 50 m2
    ==> let out = poly1305_carry26 (poly1305_add26
                    (poly1305_add26 (poly1305_convolution h r4) (poly1305_convolution m1 r2)) m2) in
        poly1305_bounded 27 out /\
        (poly1305_radix26 out == poly1305_radix26 h * poly1305_radix26 r4 +
                                 poly1305_radix26 m1 * poly1305_radix26 r2 +
                                 poly1305_radix26 m2) (mod (2 EXP 130 - 5))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[POLY1305_CARRY26_BOUND; POLY1305_CONVOLUTION_BOUND; POLY1305_BLOCK_SUM_BOUND];
    MATCH_MP_TAC CONG_TRANS THEN
    EXISTS_TAC `poly1305_radix26 (poly1305_add26 (poly1305_add26
                          (poly1305_convolution h r4) (poly1305_convolution m1 r2)) m2)` THEN
    REWRITE_TAC[POLY1305_CARRY26_CORRECT; POLY1305_ADD26; ADD_ASSOC] THEN
    MESON_TAC[CONG_ADD; CONG_REFL; POLY1305_CONVOLUTION_CORRECT]]);;
