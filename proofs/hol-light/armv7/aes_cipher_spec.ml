(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* FIPS 197's cipher with any number of middle rounds, which rind's proofs   *)
(* of armv7's vpaes and bsaes routines state their results in.               *)
(* ========================================================================= *)

needs "common/fips197.ml";;

(* FIPS 197's cipher with n middle rounds, on round keys ks. *)
let aes_fips_rounds = define
 `aes_fips_rounds 0 (s:int128) (ks:int128 list) = s /\
  aes_fips_rounds (SUC i) s ks = fips197_round (aes_fips_rounds i s ks) (EL (SUC i) ks)`;;

let aes_fips_cipher = new_definition
 `aes_fips_cipher n (x:int128) (ks:int128 list) =
    fips197_final_round (aes_fips_rounds n (word_xor x (EL 0 ks)) ks) (EL (n + 1) ks)`;;
