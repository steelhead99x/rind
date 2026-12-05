(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* Encryption key expansion in aws-lc's vpaes. The ctr32 extraction
   includes the key setup and resolves the BLs to its helpers. *)

needs "armv7/vpaes_ctr32.ml";;
needs "aarch32/proofs/consttime.ml";;

(* The setup shares the CTR extraction. Check that the ABI entry point
   proved below is the symbol that rind calls in the release object. *)
let () =
  let symbols = Bytes.to_string (load_file "armv7/vpaes_ctr32.symbols") in
  if not (List.mem (Printf.sprintf "vpaes_set_encrypt_key %d" 0x9b0)
                   (String.split_on_char '\n' symbols)) then
    failwith "vpaes_set_encrypt_key: expected the entry at offset 0x9b0";;

(* The 16 low-nibble and 16 high-nibble entries fill Q14 and Q15. All
   lookups use VTBL on those registers after the one 32-byte load. *)
let vpaes_transform = new_definition
 `vpaes_transform lo hi x =
    word_xor (vpaes_tbl hi (vpaes_hi x)) (vpaes_tbl lo (vpaes_lo x))`;;

let VPAES_TABLE_ZX = prove
 (`!h:int128. word_join (word 0:int128) h :256 word = word_zx h`, CONV_TAC WORD_BLAST);;

(* The input tables take a key into the cipher's basis. The output tables
   invert that change, byte by byte, before the last round key is stored. *)
let VPAES_TRANSFORM_IPT = prove
 (`!x. vpaes_transform (word 0xcabae09052227808c2b2e8985a2a7000)
                      (word 0xcd80b1fcb0fdcc814c01307d317c4d00) x = vpaes_tmap x`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_transform; vpaes_tb] THEN
  REWRITE_TAC[WORD_XOR_SYM]);;

let VPAES_OPT_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0xe10d5db1b05c0ce001edbd5150bcec00)
                              (word_ushr (vpaes_tb b) 4))
               (aarch32_tbl 2 (word 0xf7974121debe6808ff9f4929d6b66000)
                              (word_and (vpaes_tb b) (word 15))) = b`,
  BYTE_CASES_TAC VPAES_BYTE_CONV);;

let VPAES_TRANSFORM_OPT = prove
 (`!x. vpaes_transform (word 0xf7974121debe6808ff9f4929d6b66000)
                      (word 0xe10d5db1b05c0ce001edbd5150bcec00) (vpaes_tmap x) = x`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_transform] THEN
  REWRITE_TAC[VPAES_OPT_BYTE]);;

(* _vpaes_key_preheat reads Rcon past the encrypt prefix, at 0x600, and
   the inverse tables from that prefix at 0xc0. *)
let VPAES_RCON_LOAD = CONJ
  (UNDISCH (SPEC_ALL (VPAES_READ_RULE vpaes_ctr32_mc 0x600)))
  (REWRITE_RULE[WORD_RULE
    `word (pc + 0x608):int32 = word_add (word (pc + 0x600)) (word 8)`]
    (UNDISCH (SPEC_ALL (VPAES_READ_RULE vpaes_ctr32_mc 0x608))))
  |> DISCH_ALL;;

let VPAES_KEY_PREHEAT_CORRECT = prove
 (`!pc ret e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_bx_target ret
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x650) /\ read LR s = ret /\ read events s = e)
       (\s. read PC s = ret /\ read R10 s = word (pc + 0xc0) /\ read R11 s = word (pc + 0x600) /\
            read Q8 s = word 0x702a98084d7c7d811f8391b9af9deeb6 /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
            read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
            read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
            read events s = APPEND [EventJump (word (pc + 0x668),ret);
              EventLoad (word (pc + 0x600),16); EventLoad (word (pc + 0xc0),32)] e)
       (MAYCHANGE [PC; R10; R11] ,, MAYCHANGE [Q8; Q9; Q10; Q11; Q12] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC; APPEND] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--4) THEN CTR_CSTEPS_TAC [5] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_RCON_LOAD) THEN CTR_STEPS_TAC (6--7) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let VPAES_SCHEDULE_TRANSFORM_CORRECT = prove
 (`!pc table lo hi x ret e.
     aarch32_nowrap table 32 /\ aarch32_bx_target ret
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x880) /\ read LR s = ret /\
            read R11 s = table /\ read Q0 s = x /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read (memory :> bytes128 table) s = lo /\
            read (memory :> bytes128 (word_add table (word 16))) s = hi /\
            read events s = e)
       (\s. read PC s = ret /\ read Q0 s = vpaes_transform lo hi x /\
            read events s =
              CONS (EventJump (word (pc + 0x8a0),ret)) (CONS (EventLoad (table,32)) e))
       (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q2; Q14; Q15] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
    [`q2:int128`,`read Q2`; `q14:int128`,`read Q14`; `q15:int128`,`read Q15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun tm -> UNDISCH_THEN tm
    (STRIP_ASSUME_TAC o CONV_RULE (ONCE_DEPTH_CONV NUM_REDUCE_CONV) o
     REWRITE_RULE[VP_ADD_ADD] o MATCH_MP VPAES_BYTES128_HALVES))
    [`read (memory :> bytes128 table) s0 = lo`;
     `read (memory :> bytes128 (word_add table (word 16))) s0 = hi`] THEN
  CTR_STEPS_TAC (1--9) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  VPAES_LANES_TAC [vpaes_transform] THEN
  REWRITE_TAC[VPAES_TABLE_ZX]);;

(* _vpaes_schedule_192_smear finishes a six-word expansion. Q7's last
   two words are already expanded. XOR its last word into both remaining
   words, carrying the first into the second as Algorithm 2 prescribes.
   Q0 collects four consecutive words, Q6 saves the new pair for the loop. *)
let VPAES_SCHEDULE_192_SMEAR_CORRECT = prove
 (`!pc a b c d low ret e.
     aarch32_bx_target ret
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x7b0) /\ read LR s = ret /\
            read Q7 s = word_join (word_join b a:int64) (low:int64) /\
            read Q6 s = word_join (word_join d c:int64) (word 0:int64) /\
            read events s = e)
       (\s. let w = word_xor (c:int32) b in
            let pair = word_join (word_xor (d:int32) w) w:int64 in
            read PC s = ret /\
            read Q0 s = word_join pair (word_join b (a:int32):int64) /\
            read Q6 s = word_join pair (word 0:int64) /\
            read events s = CONS (EventJump (word (pc + 0x7d4),ret)) e)
       (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q6] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--10) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC AARCH32_SIMD_EXPAND_CONV THEN REPEAT CONJ_TAC THEN BITBLAST_TAC);;

(* Each of four little-endian words accumulates the preceding words. *)
let vpaes_prefix_xor = new_definition
 `vpaes_prefix_xor (k:int128) =
    let p = word_xor k (word_shl k 32) in word_xor p (word_shl p 64)`;;

(* The S-box tables are shared with the cipher. The schedule cancels the
   affine offset with Q12, leaving SubWord in the transformed basis. *)
let VPAES_SCHEDULE_SUB = prove
 (`!x. vpaes_a (vpaes_io (vpaes_tmap x)) (vpaes_jo (vpaes_tmap x))
             (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b) =
       vpaes_tmap (usimd16 (aes_sub_byte joined_GF2) x)`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_a; VPAES_IO_SIMD; VPAES_JO_SIMD] THEN
  REWRITE_TAC[VPAES_SB1_KEY] THEN REPEAT CONJ_TAC THEN
  CONV_TAC WORD_RULE);;

(* The common tail of _vpaes_schedule_round and _vpaes_schedule_low_round.
   The former has already rotated its word and added Rcon. The latter enters
   here with a broadcast word for AES-256's extra SubWord. *)
let VPAES_SCHEDULE_LOW_ROUND_CORRECT = prove
 (`!pc k x ret e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_bx_target ret
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x7f8) /\ read LR s = ret /\
            read Q0 s = vpaes_tmap x /\ read Q7 s = k /\ read Q4 s = word 0 /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
            read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
            read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\ read events s = e)
       (\s. let y = word_xor (vpaes_prefix_xor k)
                            (vpaes_tmap (usimd16 (aes_sub_byte joined_GF2) x)) in
            read PC s = ret /\ read Q0 s = y /\ read Q7 s = y /\
            read events s = CONS (EventJump (word (pc + 0x874),ret))
                                 (CONS (EventLoad (word (pc + 0x120),32)) e))
       (MAYCHANGE [PC; R11] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q7; Q14; Q15] ,,
        MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC; GSYM VPAES_SCHEDULE_SUB] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `z = vpaes_tmap x` THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
    [`q2:int128`,`read Q2`; `q3:int128`,`read Q3`;
     `q14:int128`,`read Q14`; `q15:int128`,`read Q15`] THEN
  ENSURES_INIT_TAC "s0" THEN CTR_CSTEPS_TAC (1--2) THEN CTR_STEPS_TAC (3--23) THEN
  VP_FOLD_TAC `Q3` `vpaes_io z` [vpaes_io] THEN CTR_STEPS_TAC [24] THEN
  VP_FOLD_TAC `Q2` `vpaes_jo z` [vpaes_jo] THEN CTR_STEPS_TAC (25--32) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[vpaes_a; vpaes_prefix_xor] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT CONJ_TAC THEN VPAES_LANES_TAC [] THEN
  REPEAT CONJ_TAC THEN VPAES_GEN_ATOMS_TAC ["aarch32_tbl"] THEN BITBLAST_TAC);;

(* The broadcast and VEXT #1 select bytes 13,14,15,12 of Q0 four times:
   FIPS 197's RotWord on the last little-endian word. *)
let vpaes_rotword = new_definition
 `vpaes_rotword x =
    vpaes_tbl x (word 0x0c0f0e0d0c0f0e0d0c0f0e0d0c0f0e0d)`;;

let VPAES_ROTWORD_TMAP = prove
 (`!x. vpaes_rotword (vpaes_tmap x) = vpaes_tmap (vpaes_rotword x)`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_rotword] THEN REWRITE_TAC[]);;

let VPAES_SCHEDULE_ROUND_CORRECT = prove
 (`!pc k x rc ret e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_bx_target ret
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x7e0) /\ read LR s = ret /\
            read Q0 s = vpaes_tmap x /\ read Q7 s = k /\ read Q8 s = rc /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
            read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
            read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\ read events s = e)
       (\s. let y = word_xor (vpaes_prefix_xor (word_xor k (word_ushr rc 120)))
                     (vpaes_tmap (usimd16 (aes_sub_byte joined_GF2) (vpaes_rotword x))) in
            read PC s = ret /\ read Q0 s = y /\ read Q7 s = y /\ read Q8 s = word_rol rc 8 /\
            read events s = CONS (EventJump (word (pc + 0x874),ret))
                                 (CONS (EventLoad (word (pc + 0x120),32)) e))
       (MAYCHANGE [PC; R11] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q7; Q8; Q14; Q15] ,,
        MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `z = vpaes_tmap x` THEN ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--6) THEN
  SUBGOAL_THEN `read Q0 s6 = vpaes_tmap (vpaes_rotword x)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM VPAES_ROTWORD_TMAP] THEN
    VPAES_SPLIT_LANES_TAC [vpaes_rotword] THEN REPEAT CONJ_TAC THEN BITBLAST_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read Q7 s6 = word_xor k (word_ushr rc 120) /\ read Q8 s6 = word_rol rc 8`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN BITBLAST_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `word_xor k (word_ushr rc 120):int128`; `vpaes_rotword x`;
                `ret:int32`; `e:(aarch32_uarch_event)list`] VPAES_SCHEDULE_LOW_ROUND_CORRECT) THEN
  ASM_REWRITE_TAC[fst VPAES_CTR32_EXEC] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC "s7" THENL
   [ASM_MESON_TAC[]; ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* The circulant in _vpaes_schedule_mangle commutes with the linear input
   transform. Each output byte combines three copies of its affine offset. *)
let VPAES_MANGLE_MIX = prove
 (`!x. vpaes_mix3 (word_xor (vpaes_tmap x) (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b)) =
       word_xor (vpaes_tmap (vpaes_mix3 x)) (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b)`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [] THEN REWRITE_TAC[VPAES_TB_XOR] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;

let VPAES_SCHEDULE_MANGLE_ENCRYPT_CORRECT = prove
 (`!pc dst shift j x ret e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap shift 16 /\
     aarch32_nowrap (word_add dst (word 16)) 16 /\ aarch32_bx_target ret /\
     nonoverlapping (word pc,0xbe4) (word_add dst (word 16),16)
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x8b0) /\ read LR s = ret /\
            read R2 s = dst /\ read R3 s = word 0 /\ read R8 s = shift /\
            read Q0 s = vpaes_tmap x /\ read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
            read (memory :> bytes128 shift) s = vpaes_sr (4 - j MOD 4) /\ read events s = e)
       (\s. read PC s = ret /\ read R2 s = word_add dst (word 16) /\
            read R8 s = word_and (word_add shift (word 48)) (word 0xffffffbf) /\
            read (memory :> bytes128 (word_add dst (word 16))) s = vpaes_key j x /\
            read events s = APPEND
              [EventJump (word (pc + 0x9ac),ret); EventStore (word_add dst (word 16),16);
               EventJump (word (pc + 0x8f0),word (pc + 0x998)); EventLoad (shift,16);
               EventJump (word (pc + 0x8c0),word (pc + 0x8c4)); EventLoad (word pc,16)] e)
       (MAYCHANGE [PC; R2; R8; R11] ,, MAYCHANGE [Q1; Q2; Q3; Q4; Q5] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes128 (word_add dst (word 16))] ,,
        MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC; SOME_FLAGS; APPEND] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `k = vpaes_tmap x` THEN ABBREV_TAC `sr = vpaes_sr (4 - j MOD 4)` THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
    [`q1:int128`,`read Q1`; `q2:int128`,`read Q2`; `q3:int128`,`read Q3`;
     `q5:int128`,`read Q5`] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_BYTES128_HALVES) THEN
  CTR_CSTEPS_TAC (1--4) THEN CTR_STEPS_TAC (5--16) THEN
  SUBGOAL_THEN `read Q3 s16 =
    vpaes_mix3 (word_xor k (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b))`
    (fun th -> FIRST_X_ASSUM (K ALL_TAC o check (fun a -> is_eq (concl a) &&
      lhs (concl a) = lhs (concl th))) THEN ASSUME_TAC th) THENL
   [ASM_REWRITE_TAC[] THEN VPAES_LANES_TAC [vpaes_mix3] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  CTR_STEPS_TAC (17--23) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VPAES_BYTES128_JOIN THEN REWRITE_TAC[VP_ADD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[vpaes_key; GSYM VPAES_MANGLE_MIX] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[vpaes_tbl] THEN CONV_TAC AARCH32_SIMD_EXPAND_CONV THEN
  REWRITE_TAC[VPAES_TABLE_ZX]);;

(* The last store permutes the transformed key, removes the affine offset
   and returns it to the FIPS byte basis through the output tables. *)
let VPAES_LAST_KEY_INPUT = prove
 (`!j x. word_xor (vpaes_tbl (vpaes_tmap x) (vpaes_sr j))
                  (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b) =
         vpaes_tmap (vpaes_key_last j x)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[el 2 VPAES_MOD4_LEMMAS; VPAES_KEY_LAST_MOD] THEN
  SUBGOAL_THEN `j MOD 4 < 4` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`j MOD 4`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
  VPAES_SPLIT_LANES_TAC [vpaes_key_last] THEN REWRITE_TAC[VPAES_TB_XOR] THEN
  REWRITE_TAC[prove(`vpaes_tb (word 0x63) = word 0x5b`, CONV_TAC VPAES_BYTE_CONV)]);;

(* Two adjacent doublewords of the extracted code as a VLD1 table. *)
let VPAES_TABLE_READ_RULE off =
  let half i = UNDISCH(SPEC_ALL(VPAES_READ_RULE vpaes_ctr32_mc i)) in
  let lo = half off and hi = half (off + 8) in
  let addr = rand(rand(rand(rator(lhs(concl lo))))) in
  let tm = vsubst [addr,`a:int32`] `read (memory :> bytes128 a) (s:aarch32state)` in
  DISCH_ALL((REWRITE_CONV[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THENC
             TOP_DEPTH_CONV VP_ADDR_CONV THENC REWRITE_CONV[lo;hi] THENC
             WORD_REDUCE_CONV) tm);;

let VPAES_OPT_LOAD = CONJ (UNDISCH (VPAES_TABLE_READ_RULE 0x610))
                          (UNDISCH (VPAES_TABLE_READ_RULE 0x620)) |> DISCH_ALL;;

let VPAES_SCHEDULE_LAST_ENCRYPT_CORRECT = prove
 (`!pc dst shift j x e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap shift 16 /\
     aarch32_nowrap (word_add dst (word 16)) 16 /\
     nonoverlapping (word pc,0xbe4) (word_add dst (word 16),16)
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x770) /\ read R2 s = dst /\ read R3 s = word 0 /\
            read R8 s = shift /\ read Q0 s = vpaes_tmap x /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
            read (memory :> bytes128 shift) s = vpaes_sr j /\ read events s = e)
       (\s. read PC s = word (pc + 0x7a4) /\ read R2 s = word_add dst (word 16) /\
            read (memory :> bytes128 (word_add dst (word 16))) s = vpaes_key_last j x /\
            read events s = APPEND
              [EventStore (word_add dst (word 16),16);
               EventJump (word (pc + 0x8a0),word (pc + 0x7a0)); EventLoad (word (pc + 0x610),32);
               EventJump (word (pc + 0x79c),word (pc + 0x880)); EventLoad (shift,16);
               EventJump (word (pc + 0x778),word (pc + 0x77c))] e)
       (MAYCHANGE [PC; LR; R2; R11] ,, MAYCHANGE [Q0; Q1; Q2; Q14; Q15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes128 (word_add dst (word 16))] ,,
        MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC; SOME_FLAGS; APPEND] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `k = vpaes_tmap x` THEN ABBREV_TAC `sr = vpaes_sr j` THEN
  GHOST_INTRO_TAC `q1:int128` `read Q1` THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_BYTES128_HALVES) THEN CTR_STEPS_TAC (1--12) THEN
  SUBGOAL_THEN `read Q0 s12 = vpaes_tmap (vpaes_key_last j x)`
    (fun th -> FIRST_X_ASSUM (K ALL_TAC o check (fun a -> is_eq (concl a) &&
      lhs (concl a) = lhs (concl th))) THEN ASSUME_TAC th) THENL
   [REWRITE_TAC[GSYM VPAES_LAST_KEY_INPUT] THEN ASM_REWRITE_TAC[vpaes_tbl] THEN
    CONV_TAC AARCH32_SIMD_EXPAND_CONV THEN REWRITE_TAC[VPAES_TABLE_ZX]; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `word (pc + 0x610):int32`;
                `word 0xf7974121debe6808ff9f4929d6b66000:int128`;
                `word 0xe10d5db1b05c0ce001edbd5150bcec00:int128`;
                `vpaes_tmap (vpaes_key_last j x)`; `word (pc + 0x7a0):int32`;
                `read events s12`] VPAES_SCHEDULE_TRANSFORM_CORRECT) THEN
  ASM_REWRITE_TAC[fst VPAES_CTR32_EXEC; VPAES_TRANSFORM_OPT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ONCE_REWRITE_TAC[WORD_ADD] THEN MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN
      EXISTS_TAC `0xbe4` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
      ASM_MESON_TAC[aligned_bytes_loaded_aligned]]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_OPT_LOAD) THEN
  AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC "s13" THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV VP_ADDR_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_sub (word_add dst (word 32)) (word 16):int32 = word_add dst (word 16)`]) THEN
  CTR_STEPS_TAC [14] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VPAES_BYTES128_JOIN THEN ASM_REWRITE_TAC[VP_ADD_ADD; ARITH]);;

(* The key schedule keeps each four FIPS words byte-reversed and transformed
   in one register. The prefix XOR adds each preceding word to its successor. *)
let vpaes_pack = new_definition
 `vpaes_pack ws = vpaes_tmap (word_bytereverse (word_join4_32_128 ws))`;;

let VPAES_PREFIX_LANES =
  map (fun i ->
    let byte j = vsubst [mk_small_numeral (8 * j), `p:num`] `word_subword (x:int128) (p,8):byte` in
    let lane = byte i in
    let terms = map (fun w -> byte (4 * w + i mod 4)) (0--(i / 4)) in
    let rhs = end_itlist (mk_binop `word_xor:byte->byte->byte`) terms in
    let lhs = vsubst [`vpaes_prefix_xor x`, `x:int128`] lane in
    GEN_ALL(prove(mk_eq(lhs,rhs),
      REWRITE_TAC[vpaes_prefix_xor] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BITBLAST_TAC)))
    (0--15);;

let VPAES_SUB_ROT_LANES =
  map (fun i ->
    let s = mk_small_numeral (8 * i) and r = mk_small_numeral (8 * ((i + 3) mod 4)) in
    GEN_ALL (prove(vsubst [s,`p:num`; r,`q:num`]
      `word_subword (word_rol (w:int32) 8) (p,8):byte = word_subword w (q,8)`,
      BITBLAST_TAC))) (0--3);;

(* Expanding four words from a rotated SubWord, including the Rcon, covers
   each AES-128 round and the high four words of every AES-192/256 round. *)
let VPAES_EXPAND_FOUR = prove
 (`!a b c d f g h k rc.
     word_xor
       (vpaes_prefix_xor (word_xor (vpaes_pack (a,b,c,d)) (vpaes_pack (rc,word 0,word 0,word 0))))
       (vpaes_tmap (usimd16 (aes_sub_byte joined_GF2)
                    (vpaes_rotword (word_bytereverse (word_join4_32_128 (f,g,h,k)))))) =
     (let u = aes_kexp_core rc k a in
      let v = word_xor b u in let w = word_xor c v in vpaes_pack (u,v,w,word_xor d w))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  VPAES_SPLIT_LANES_TAC
    ([vpaes_pack; word_join4_32_128; aes_kexp_core; aes_subword; vpaes_rotword] @
     VPAES_PREFIX_LANES @ VPAES_SUB_ROT_LANES) THEN
  REWRITE_TAC[VPAES_TB_XOR; prove(`vpaes_tb (word 0) = word 0`, CONV_TAC VPAES_BYTE_CONV)] THEN
  REPEAT CONJ_TAC THEN VPAES_GEN_ATOMS_TAC ["vpaes_tb"] THEN BITBLAST_TAC);;

(* AES-256's second four words use an unrotated SubWord without a round constant. *)
let VPAES_EXPAND_FOUR_LOW = prove
 (`!a b c d k.
     word_xor (vpaes_prefix_xor (vpaes_pack (a,b,c,d)))
       (vpaes_tmap (usimd16 (aes_sub_byte joined_GF2)
                    (word_bytereverse (word_join4_32_128 (k,k,k,k))))) =
     (let u = aes_kexp_sub k a in
      let v = word_xor b u in let w = word_xor c v in vpaes_pack (u,v,w,word_xor d w))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  VPAES_SPLIT_LANES_TAC ([vpaes_pack; word_join4_32_128; aes_kexp_sub; aes_subword] @
                         VPAES_PREFIX_LANES) THEN
  REWRITE_TAC[VPAES_TB_XOR] THEN REPEAT CONJ_TAC THEN
  VPAES_GEN_ATOMS_TAC ["vpaes_tb"] THEN BITBLAST_TAC);;

(* Q8 is rotated one byte after each full round. Its high byte holds the
   transformed FIPS round constant for that round. *)
let VPAES_RCON_WORDS = map (fun i ->
  prove(vsubst [mk_small_numeral i,`i:num`]
    `word_ushr (word_rol (word 0x702a98084d7c7d811f8391b9af9deeb6:int128) (8 * i)) 120 =
       vpaes_pack (EL i aes_rcon,word 0,word 0,word 0)`,
    REWRITE_TAC[vpaes_pack; aes_rcon] THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    REWRITE_TAC[word_join4_32_128] THEN CONV_TAC WORD_REDUCE_CONV THEN
    VPAES_SPLIT_LANES_TAC [] THEN CONV_TAC VPAES_BYTE_CONV)) (0--9);;

(* One full schedule round, with b and x in FIPS byte order and rc the
   constant register before rotation. AES-128 takes both operands from the
   same round key. AES-256 takes b from its high and x from its low half. *)
let vpaes_next = new_definition
 `vpaes_next rc b x =
    word_xor (vpaes_prefix_xor (word_xor (vpaes_tmap (word_bytereverse b)) (word_ushr rc 120)))
      (vpaes_tmap (usimd16 (aes_sub_byte joined_GF2) (vpaes_rotword (word_bytereverse x))))`;;

let VPAES_NEXT_128 = prove
 (`!ws i rc. word_ushr rc 120 = vpaes_pack (EL i aes_rcon,word 0,word 0,word 0)
    ==> vpaes_next rc (word_join4_32_128 ws) (word_join4_32_128 ws) =
        vpaes_pack (aes128_kexp_round i ws)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[vpaes_next; GSYM vpaes_pack; VPAES_EXPAND_FOUR; aes128_kexp_round] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let VPAES_RC i = rhs(concl((NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) (vsubst [mk_small_numeral i,`i:num`]
  `word_rol (word 0x702a98084d7c7d811f8391b9af9deeb6:int128) (8 * i)`)));;

let VPAES_128_STEPS = map (fun i ->
  let tm = vsubst [VPAES_RC i,`rc:int128`; mk_small_numeral i,`i:num`;
                   mk_small_numeral (i+1),`j:num`]
    `!key. let ks = aes128_key_expansion key in
           vpaes_next rc (EL i ks) (EL i ks) = vpaes_tmap (word_bytereverse (EL j ks))` in
  prove(tm, GEN_TAC THEN REWRITE_TAC[aes128_key_expansion] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[MAP] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[GSYM vpaes_pack] THEN
    MATCH_MP_TAC VPAES_NEXT_128 THEN
    REWRITE_TAC[GSYM (el i VPAES_RCON_WORDS)] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REFL_TAC) |> CONV_RULE (TOP_DEPTH_CONV let_CONV))
  (0--9);;

let VPAES_128_FIRST = prove
 (`!key. EL 0 (aes128_key_expansion key) = key`,
  GEN_TAC THEN REWRITE_TAC[aes128_key_expansion] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[MAP; EL; HD] THEN
  REWRITE_TAC[word_join4_32_128; word_split128_4x32] THEN BITBLAST_TAC);;

(* Four consecutive words of the six-word AES-192 recurrence. A round key
   starts every four words, whereas the schedule_round input advances by six. *)
let vpaes_192_quad = new_definition
 `vpaes_192_quad key i = word_join4_32_128
   (aes192_key_word key i, aes192_key_word key (i+1),
    aes192_key_word key (i+2), aes192_key_word key (i+3))`;;

let VPAES_192_KEY = prove
 (`!key j. j < 13 ==> EL j (aes192_key_expansion key) = vpaes_192_quad key (4*j)`,
  SIMP_TAC[aes192_key_expansion; EL_LIST_OF_SEQ; vpaes_192_quad]);;

let VPAES_192_STEPS = map (fun i ->
  let n = mk_small_numeral in
  let word_at = `aes192_key_word key` in
  let step j =
    (REWR_CONV (SPEC_ALL aes192_key_word) THENC
     RATOR_CONV (RATOR_CONV (RAND_CONV NUM_REDUCE_CONV)) THENC
     REWRITE_CONV[COND_CLAUSES] THENC NUM_REDUCE_CONV)
     (mk_comb(word_at,n j)) in
  let k = 6*i in
  let words = map step ((k+6)--(k+9)) in
  let rc = CONV_RULE (LAND_CONV (RATOR_CONV (RAND_CONV (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))))
     (el i VPAES_RCON_WORDS) in
  let tm = vsubst [VPAES_RC i,`rc:int128`; n k,`k:num`; n (k+2),`l:num`; n (k+6),`m:num`]
    `!key. vpaes_next rc (vpaes_192_quad key k) (vpaes_192_quad key l) =
           vpaes_tmap (word_bytereverse (vpaes_192_quad key m))` in
  prove(tm, GEN_TAC THEN REWRITE_TAC[vpaes_next; vpaes_192_quad; GSYM vpaes_pack; rc] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VPAES_EXPAND_FOUR] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC words)) (0--7);;

let vpaes_word = new_definition
 `vpaes_word w = word_subword (vpaes_pack (w,word 0,word 0,word 0)) (0,32):int32`;;

let VPAES_PACK_WORDS = prove
 (`!a b c d. vpaes_pack (a,b,c,d) =
    word_join (word_join (vpaes_word d) (vpaes_word c):int64)
              (word_join (vpaes_word b) (vpaes_word a):int64)`,
  REPEAT GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_word; vpaes_pack; word_join4_32_128] THEN REWRITE_TAC[]);;

let VPAES_WORD_XOR = prove
 (`!a b. word_xor (vpaes_word a) (vpaes_word b) = vpaes_word (word_xor a b)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `vpaes_pack (word_xor a b,word 0,word 0,word 0) =
                word_xor (vpaes_pack (a,word 0,word 0,word 0)) (vpaes_pack (b,word 0,word 0,word 0))`
    (fun th -> REWRITE_TAC[vpaes_word; th; WORD_SUBWORD_XOR]) THEN
  VPAES_SPLIT_LANES_TAC [vpaes_pack; word_join4_32_128] THEN
  REWRITE_TAC[VPAES_TB_XOR; prove(`vpaes_tb (word 0) = word 0`,CONV_TAC VPAES_BYTE_CONV); WORD_XOR_0]);;

(* Packed register view of each overlapping input and result. *)
let vpaes_192_key i =
  mk_comb(`word_bytereverse:int128->int128`,mk_comb(`vpaes_192_quad key`,mk_small_numeral i));;

let vpaes_192_word i = mk_comb(`vpaes_word`,mk_comb(`aes192_key_word key`,mk_small_numeral i));;
let vpaes_192_pair i = list_mk_comb(`word_join:int32->int32->int64`,[vpaes_192_word (i+1); vpaes_192_word i]);;

let VPAES_192_PACK i =
  REWRITE_CONV [vpaes_192_quad; GSYM vpaes_pack; VPAES_PACK_WORDS] (mk_comb(`vpaes_tmap`,vpaes_192_key i))
  |> CONV_RULE (RAND_CONV NUM_REDUCE_CONV);;

let VPAES_192_XORS i =
  let spec j = (REWR_CONV (SPEC_ALL aes192_key_word) THENC NUM_REDUCE_CONV THENC
                REWRITE_CONV[COND_CLAUSES]) (mk_comb(`aes192_key_word key`,mk_small_numeral j)) in
  map (fun j -> GSYM(spec j)) [6*i+10;6*i+11];;

let VPAES_192_INPUT = prove
 (`!key. vpaes_192_quad key 0 = word_subword key (64,128) /\
         vpaes_192_quad key 2 = word_subword key (0,128)`,
  GEN_TAC THEN REWRITE_TAC[vpaes_192_quad; word_join4_32_128] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[aes192_key_word] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[COND_CLAUSES] THEN CONJ_TAC THEN BITBLAST_TAC);;

let VPAES_192_LOAD_TAIL = prove
 (`!s src key.
      read (memory :> bytes128 src) s = word_bytereverse (vpaes_192_quad key 0) /\
      read (memory :> bytes64 (word_add src (word 16))) s =
          word_bytereverse (word_subword key (0,64):int64)
      ==> read (memory :> bytes128 (word_add src (word 8))) s =
          word_bytereverse (vpaes_192_quad key 2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP VPAES_BYTES128_HALVES) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); VP_ADD_ADD; ARITH; VPAES_192_INPUT] THEN
  BITBLAST_TAC);;

let VPAES_JOIN_SPLIT = prove
 (`!k. word_join4_32_128 (word_split128_4x32 k) = k`,
  GEN_TAC THEN REWRITE_TAC[word_join4_32_128; word_split128_4x32] THEN BITBLAST_TAC);;

let VPAES_SPLIT_JOIN = prove
 (`!ws. word_split128_4x32 (word_join4_32_128 ws) = ws`,
  REWRITE_TAC[FORALL_PAIR_THM; word_join4_32_128; word_split128_4x32; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[]);;

let vpaes_dup_last = new_definition
 `vpaes_dup_last x = vpaes_tbl x (word 0x0f0e0d0c0f0e0d0c0f0e0d0c0f0e0d0c)`;;

let VPAES_DUP_TMAP = prove
 (`!x. vpaes_dup_last (vpaes_tmap x) = vpaes_tmap (vpaes_dup_last x)`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_dup_last] THEN REWRITE_TAC[]);;

let VPAES_DUP_FIPS = prove
 (`!f g h k. vpaes_dup_last (word_bytereverse (word_join4_32_128 (f,g,h,k))) =
             word_bytereverse (word_join4_32_128 (k,k,k,k))`,
  REPEAT GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_dup_last; word_join4_32_128] THEN REWRITE_TAC[]);;

let vpaes_low_next = new_definition
 `vpaes_low_next b x =
     word_xor (vpaes_prefix_xor (vpaes_tmap (word_bytereverse b)))
       (vpaes_tmap (usimd16 (aes_sub_byte joined_GF2) (vpaes_dup_last (word_bytereverse x))))`;;

(* AES-256 alternates a full expansion with a low expansion. The last
   iteration only emits the four high words. *)
let VPAES_HIGH_256, VPAES_LAST_256 =
  let lemma rhs = prove(list_mk_forall([`h:int32#int32#int32#int32`; `l:int32#int32#int32#int32`;
      `i:num`; `rc:int128`],
    mk_imp(`word_ushr rc 120 = vpaes_pack (EL i aes_rcon,word 0,word 0,word 0)`,
           mk_eq(`vpaes_next rc (word_join4_32_128 h) (word_join4_32_128 l)`,rhs))),
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[vpaes_next; GSYM vpaes_pack; VPAES_EXPAND_FOUR;
                    aes256_kexp_round; aes256_kexp_last] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]) in
  lemma `vpaes_pack (FST (aes256_kexp_round i (h,l)))`,
  lemma `vpaes_pack (aes256_kexp_last i (h,l))`;;

let VPAES_LOW_256 = prove
 (`!h l i. vpaes_low_next (word_join4_32_128 l) (word_join4_32_128 (FST (aes256_kexp_round i (h,l)))) =
           vpaes_pack (SND (aes256_kexp_round i (h,l)))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[vpaes_low_next; aes256_kexp_round] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[FST; SND; VPAES_DUP_FIPS; GSYM vpaes_pack; VPAES_EXPAND_FOUR_LOW] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let VPAES_256_STEPS = map (fun j ->
  let i = (j-2)/2 and even = j mod 2 = 0 in
  let pair th =
    if i=0 then th else REWRITE_RULE[PAIR] (ISPECL
      [`FST (p:(int32#int32#int32#int32)#(int32#int32#int32#int32))`;
       `SND (p:(int32#int32#int32#int32)#(int32#int32#int32#int32))`] th) |> GEN_ALL in
  let r = mk_small_numeral in
  let lhs = if even then `vpaes_next rc (EL a ks) (EL b ks)`
                    else `vpaes_low_next (EL a ks) (EL b ks)` in
  let tm = vsubst [VPAES_RC i,`rc:int128`; r (j-2),`a:num`; r (j-1),`b:num`; r j,`j:num`]
    (list_mk_forall([`hi:int128`; `lo:int128`],
     vsubst [`aes256_key_expansion hi lo`,`ks:int128 list`]
       (mk_eq(lhs,`vpaes_tmap (word_bytereverse (EL j ks))`)))) in
  prove(tm, REPEAT GEN_TAC THEN
    MAP_EVERY (fun k -> SUBGOAL_THEN (mk_exists(`ws:int32#int32#int32#int32`,
      mk_eq(k,`word_join4_32_128 ws`))) (CHOOSE_THEN SUBST1_TAC) THENL
      [EXISTS_TAC (mk_comb(`word_split128_4x32`,k)) THEN REWRITE_TAC[VPAES_JOIN_SPLIT]; ALL_TAC])
      [`hi:int128`; `lo:int128`] THEN
    REWRITE_TAC[aes256_key_expansion; VPAES_SPLIT_JOIN] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[GSYM vpaes_pack] THEN
    (if even then MATCH_MP_TAC (pair (if j=14 then VPAES_LAST_256 else VPAES_HIGH_256)) THEN
       REWRITE_TAC[GSYM (el i VPAES_RCON_WORDS)] THEN
       CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REFL_TAC
     else MATCH_ACCEPT_TAC (pair VPAES_LOW_256)))) (2--14);;

let VPAES_256_FIRST = prove
 (`!hi lo. EL 0 (aes256_key_expansion hi lo) = hi /\ EL 1 (aes256_key_expansion hi lo) = lo`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aes256_key_expansion] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

(* Both the input and output transforms read consecutive 128-bit tables. *)
let VPAES_IPT_LOAD = CONJ (UNDISCH (VPAES_TABLE_READ_RULE 0xe0))
                          (UNDISCH (VPAES_TABLE_READ_RULE 0xf0)) |> DISCH_ALL;;

let VPAES_CODE_RET_TAC =
  REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
  ASM_MESON_TAC[aligned_bytes_loaded_aligned];;

let VPAES_CODE_RANGE_TAC =
  ONCE_REWRITE_TAC[WORD_ADD] THEN MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN
  EXISTS_TAC `0xbe4` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;;

let VPAES_SCHEDULE_FIRST_ENCRYPT_CORRECT = prove
 (`!pc src dst x e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap src 16 /\ aarch32_nowrap dst 16 /\
     nonoverlapping (word pc,0xbe4) (dst,16)
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x674) /\ read R0 s = src /\ read R2 s = dst /\
            read R3 s = word 0 /\ read R8 s = word 48 /\
            read (memory :> bytes128 src) s = x /\ read events s = e)
       (\s. read PC s = word (pc + 0x6b8) /\ read R0 s = word_add src (word 16) /\
            read R8 s = word (pc + 0xb0) /\ read R11 s = word (pc + 0xe0) /\
            read Q0 s = vpaes_tmap x /\ read Q7 s = vpaes_tmap x /\
            read Q8 s = word 0x702a98084d7c7d811f8391b9af9deeb6 /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
            read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
            read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
            read (memory :> bytes128 dst) s = vpaes_tmap x /\
            read events s = APPEND
              [EventJump (word (pc + 0x6a0),word (pc + 0x6b8)); EventStore (dst,16);
               EventJump (word (pc + 0x698),word (pc + 0x69c));
               EventJump (word (pc + 0x8a0),word (pc + 0x688)); EventLoad (word (pc + 0xe0),32);
               EventJump (word (pc + 0x684),word (pc + 0x880)); EventLoad (src,16);
               EventJump (word (pc + 0x668),word (pc + 0x678)); EventLoad (word (pc + 0x600),16);
               EventLoad (word (pc + 0xc0),32); EventJump (word (pc + 0x674),word (pc + 0x650))] e)
       (MAYCHANGE [PC; LR; R0; R8; R10; R11] ,,
        MAYCHANGE [Q0; Q1; Q2; Q4; Q7; Q8; Q9; Q10; Q11; Q12; Q14; Q15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes128 dst] ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst VPAES_CTR32_EXEC; APPEND] THEN REPEAT STRIP_TAC THEN
  GHOST_INTRO_TAC `q0:int128` `read Q0` THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_BYTES128_HALVES) THEN CTR_STEPS_TAC [1] THEN
  MP_TAC(SPECL [`pc:num`; `word (pc + 0x678):int32`; `read events s1`] VPAES_KEY_PREHEAT_CORRECT) THEN
  ASM_REWRITE_TAC[fst VPAES_CTR32_EXEC; APPEND] THEN ANTS_TAC THENL [VPAES_CODE_RET_TAC; ALL_TAC] THEN
  AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC "s2" THEN CTR_STEPS_TAC (3--6) THEN
  MP_TAC(SPECL [`pc:num`; `word (pc + 0xe0):int32`;
                `word 0xcabae09052227808c2b2e8985a2a7000:int128`;
                `word 0xcd80b1fcb0fdcc814c01307d317c4d00:int128`;
                `x:int128`; `word (pc + 0x688):int32`; `read events s6`]
    VPAES_SCHEDULE_TRANSFORM_CORRECT) THEN
  ASM_REWRITE_TAC[fst VPAES_CTR32_EXEC; VPAES_TRANSFORM_IPT] THEN
  ANTS_TAC THENL [CONJ_TAC THENL [VPAES_CODE_RANGE_TAC; VPAES_CODE_RET_TAC]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_IPT_LOAD) THEN
  AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC "s7" THENL
   [ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN CONV_TAC(TOP_DEPTH_CONV VP_ADDR_CONV) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CTR_STEPS_TAC (8--14) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_RULE `word_add (word 48) (word (pc + 128)):int32 = word (pc + 176)`] THEN
  MATCH_MP_TAC VPAES_BYTES128_JOIN THEN ASM_REWRITE_TAC[]);;

(* Concrete addresses for the four ShiftRows tables. The image is 128-byte
   aligned and the schedule clears bit 6 to wrap just this four-table cycle. *)
let VPAES_SHIFT_NEXT = map (fun i ->
  let a = 16 * i + 48 in
  let tm = vsubst [mk_small_numeral a,`a:num`] `word_and (word (base + a)) (word 0xffffffbf):int32` in
  let th = INST [`pc + 128`,`base:num`] (DISCH_ALL(VP_ADDR_CONV tm)) in
  let th = CONV_RULE (REWRITE_CONV[GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV) th in
  let bound = UNDISCH(prove(`128 divides pc ==> 128 divides pc + 128`,
     SIMP_TAC[DIVIDES_ADD; DIVIDES_REFL])) in
  let th = MP th bound in
  let lhs' = vsubst [mk_small_numeral (128 + 16*i),`off:num`]
     `word_and (word_add (word (pc + off)) (word 48)) (word 0xffffffbf):int32` in
  DISCH_ALL(TRANS ((RATOR_CONV(RAND_CONV VP_ADDR_CONV)) lhs') th)) (0--3);;

let VPAES_SR_LOADS = map (fun i -> VPAES_TABLE_READ_RULE (128+16*i)) (0--3);;

let vpaes_at n = vsubst [mk_small_numeral n,`n:num`] `word (pc + n):int32`;;
let vpaes_dst i =
  if i = 0 then `dst:int32` else
  vsubst [mk_small_numeral (16*i),`k:num`] `word_add dst (word k):int32`;;

let vpaes_saved_read c state asl =
  let tm = mk_comb(c,state) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = tm) asl)));;

(* A subcall in one of the three unrolled size-specific schedules. All
   offsets are public numerals, including the destination round-key slot. *)
let VPAES_SCHEDULE_CALL_TAC sn args routine post =
  W (fun (asl,w) ->
    let e = vpaes_saved_read `read events:aarch32state->aarch32_uarch_event list` (rand w) asl in
    let th = SPECL (args @ [e]) routine in
    let norm = REWRITE_RULE [fst VPAES_CTR32_EXEC; SOME_FLAGS; APPEND; VP_ADD_ADD;
                             WORD_ADD_0; ADD_CLAUSES] in
    let th = CONV_RULE (TOP_DEPTH_CONV let_CONV) (norm th) in
    let th = CONV_RULE NUM_REDUCE_CONV th in
    let th = rev_itlist (fun rule -> REWRITE_RULE[rule]) post th in
    MP_TAC th THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST
        [FIRST_ASSUM ACCEPT_TAC; VPAES_CODE_RET_TAC THEN NO_TAC;
         VPAES_CODE_RANGE_TAC THEN NO_TAC;
         MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `244` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
         NONOVERLAPPING_TAC];
      ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC ("s" ^ string_of_int sn));;

let vpaes_roundkey ks j =
  mk_comb(`word_bytereverse:int128->int128`, mk_comb(mk_comb(`EL:num->int128 list->int128`,
    mk_small_numeral j),ks));;

(* Given the first key in memory and Q0/Q7, the AES-128 loop writes the
   remaining ten FIPS round keys in vpaes format. Its trace depends only on the
   destination and code addresses, including every helper it calls. *)
let VPAES_SCHEDULE_128_LOOP_GOAL =
 `exists f_events. !e pc dst key.
    128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap dst 244 /\
    nonoverlapping (word pc,0xbe4) (dst,244)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = word (pc + 0x6c4) /\
           read R2 s = dst /\ read R3 s = word 0 /\ read R8 s = word (pc + 0xb0) /\
           read Q0 s = vpaes_tmap (word_bytereverse key) /\
           read Q7 s = vpaes_tmap (word_bytereverse key) /\
           read Q8 s = word 0x702a98084d7c7d811f8391b9af9deeb6 /\
           read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
           read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
           read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
           read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
           read (memory :> bytes128 dst) s = vpaes_tmap (word_bytereverse key) /\ read events s = e)
      (\s. read PC s = word (pc + 0x7a4) /\
           (!j. j < 11 ==> read (memory :> bytes128 (word_add dst (word (16*j)))) s =
                    EL j (vpaes_schedule 9 (aes128_key_expansion key))) /\
           (?e2. read events s = APPEND e2 e /\ e2 = f_events dst pc /\
                 memaccess_inbounds e2 [word pc,0xbe4] [dst,244]))
      (MAYCHANGE [PC; LR; R0; R2; R8; R11] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q7; Q8; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(dst,176)] ,, MAYCHANGE [events])`;;

(* The rotated ShiftRows table for each store depends only on the public
   round index. The final key uses the output transform and falls through. *)
let vpaes_store_key_tac sn j k ret post =
  let last = ret = None in
  let sr = (4 - j mod 4) mod 4 in
  let table = vpaes_at (128+16*sr) in
  let index = if last then j else 4 - j mod 4 in
  let srth = (REWRITE_CONV[vpaes_sr] THENC NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV EL_CONV)
    (mk_comb(`vpaes_sr`,mk_small_numeral index)) in
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP (el sr VPAES_SR_LOADS)) THEN
  let args = [`pc:num`; vpaes_dst (j-1); table; mk_small_numeral j; k] in
  match ret with
  | None ->
    VPAES_SCHEDULE_CALL_TAC sn args VPAES_SCHEDULE_LAST_ENCRYPT_CORRECT (srth::post)
  | Some addr ->
    VPAES_SCHEDULE_CALL_TAC sn (args @ [vpaes_at addr]) VPAES_SCHEDULE_MANGLE_ENCRYPT_CORRECT (srth::post) THEN
    FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP (el sr VPAES_SHIFT_NEXT) th]));;

let VPAES_LOOP_128_TAC i =
  let sn = 1 + 7*i and j = i+1 in
  let ks = `aes128_key_expansion key` in
  let k = vpaes_roundkey ks i and k' = vpaes_roundkey ks j in
  let roundpost = [GSYM vpaes_next; el i VPAES_128_STEPS; VPAES_128_FIRST] in
  CTR_STEPS_TAC [sn+1] THEN
  VPAES_SCHEDULE_CALL_TAC (sn+2)
    [`pc:num`; mk_comb(`vpaes_tmap`,k); k; VPAES_RC i; vpaes_at 0x6cc]
    VPAES_SCHEDULE_ROUND_CORRECT roundpost THEN
  RULE_ASSUM_TAC (CONV_RULE (TRY_CONV (RAND_CONV WORD_REDUCE_CONV))) THEN
  CTR_STEPS_TAC [sn+3;sn+4] THEN
  (if i < 9 then CTR_STEPS_TAC [sn+5] else ALL_TAC) THEN
  if i = 9 then vpaes_store_key_tac (sn+5) j k' None []
  else
    vpaes_store_key_tac (sn+6) j k' (Some 0x6d8) [] THEN
    CTR_STEPS_TAC [sn+7];;

let VPAES_SCHEDULE_128_LOOP_CORRECT = prove
 (VPAES_SCHEDULE_128_LOOP_GOAL,
  META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS; fst VPAES_CTR32_EXEC] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC [1] THEN
  MAP_EVERY VPAES_LOOP_128_TAC (0--9) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[VPAES_SCHEDULE_EL; ARITH; WORD_ADD_0; VPAES_128_FIRST];
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

(* Each AES-192 iteration consumes twelve words and stores three round keys. *)
let VPAES_SCHEDULE_192_LOOP_GOAL =
 `exists f_events. !e pc dst key.
    128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap dst 244 /\
    nonoverlapping (word pc,0xbe4) (dst,244)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = word (pc + 0x6ec) /\
           read R2 s = dst /\ read R3 s = word 0 /\ read R8 s = word (pc + 0xb0) /\
           read Q0 s = vpaes_tmap (word_bytereverse (vpaes_192_quad key 2)) /\
           read Q7 s = vpaes_tmap (word_bytereverse (vpaes_192_quad key 0)) /\
           read Q8 s = word 0x702a98084d7c7d811f8391b9af9deeb6 /\
           read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
           read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
           read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
           read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
           read (memory :> bytes128 dst) s = vpaes_tmap (word_bytereverse (vpaes_192_quad key 0)) /\ read events s = e)
      (\s. read PC s = word (pc + 0x7a4) /\
           (!j. j < 13 ==> read (memory :> bytes128 (word_add dst (word (16*j)))) s =
                    EL j (vpaes_schedule 11 (aes192_key_expansion key))) /\
           (?e2. read events s = APPEND e2 e /\ e2 = f_events dst pc /\
                 memaccess_inbounds e2 [word pc,0xbe4] [dst,244]))
      (MAYCHANGE [PC; LR; R0; R2; R8; R11] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(dst,208)] ,, MAYCHANGE [events])`;;

let VPAES_192_USE_PAIR_TAC q state i =
  let read = list_mk_icomb "read" [q; state] in
  let pair = vpaes_192_pair i in
  let target = mk_comb(mk_comb(`word_join:int64->int64->int128`,pair),`word 0:int64`) in
  SUBGOAL_THEN (mk_eq(read,target)) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VPAES_192_PACK (i-2)] THEN CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
    REWRITE_TAC[]; ALL_TAC];;

let VPAES_192_SMEAR_TAC sn i ret =
  let k = 6*i in
  let w = vpaes_192_word in
  let packed = VPAES_192_PACK (k+6) in
  VPAES_SCHEDULE_CALL_TAC sn
    [`pc:num`;w (k+8);w (k+9);w (k+4);w (k+5);vpaes_192_pair (k+6);vpaes_at ret]
    VPAES_SCHEDULE_192_SMEAR_CORRECT
    ([VPAES_WORD_XOR] @ VPAES_192_XORS i @ [GSYM (VPAES_192_PACK (k+8))]) THEN
  TRY (REWRITE_TAC[packed; VPAES_192_PACK (k+2)] THEN
       CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[] THEN NO_TAC);;

let VPAES_LOOP_192_TAC i =
  let sn = 3 + 18*i and k = 12*i and j = 3*i+1 in
  let state n = mk_var("s" ^ string_of_int (sn+n),`:aarch32state`) in
  let round n k index ret =
    VPAES_SCHEDULE_CALL_TAC (sn+n)
      [`pc:num`; mk_comb(`vpaes_tmap`,vpaes_192_key k); vpaes_192_key (k+2);
       VPAES_RC index; vpaes_at ret] VPAES_SCHEDULE_ROUND_CORRECT
      [GSYM vpaes_next; el index VPAES_192_STEPS] THEN
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV (RAND_CONV WORD_REDUCE_CONV))) in
  CTR_STEPS_TAC [sn+1] THEN round 2 k (2*i) 0x6fc THEN
  CTR_STEPS_TAC [sn+3] THEN
  SUBGOAL_THEN (mk_eq(list_mk_icomb "read" [`Q0`;state 3],mk_comb(`vpaes_tmap`,vpaes_192_key (k+4)))) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VPAES_192_PACK (k+2); VPAES_192_PACK (k+4); VPAES_192_PACK (k+6)] THEN
    CONV_TAC AARCH32_SIMD_EXPAND_CONV THEN BITBLAST_TAC; ALL_TAC] THEN
  CTR_STEPS_TAC [sn+4] THEN vpaes_store_key_tac (sn+5) j (vpaes_192_key (k+4)) (Some 0x704) [] THEN
  CTR_STEPS_TAC [sn+6] THEN VPAES_192_SMEAR_TAC (sn+7) (2*i) 0x708 THEN
  CTR_STEPS_TAC [sn+8] THEN vpaes_store_key_tac (sn+9) (j+1) (vpaes_192_key (k+8)) (Some 0x70c) [] THEN
  CTR_STEPS_TAC [sn+10] THEN round 11 (k+6) (2*i+1) 0x710 THEN CTR_STEPS_TAC [sn+12;sn+13] THEN
  if i = 3 then vpaes_store_key_tac (sn+14) (j+2) (vpaes_192_key (k+12)) None []
  else
    CTR_STEPS_TAC [sn+14] THEN vpaes_store_key_tac (sn+15) (j+2) (vpaes_192_key (k+12)) (Some 0x71c) [] THEN
    CTR_STEPS_TAC [sn+16] THEN VPAES_192_SMEAR_TAC (sn+17) (2*i+1) 0x720 THEN
    CTR_STEPS_TAC [sn+18];;

let VPAES_SCHEDULE_192_LOOP_CORRECT = prove
 (VPAES_SCHEDULE_192_LOOP_GOAL,
  META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS; fst VPAES_CTR32_EXEC] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--3) THEN
  VPAES_192_USE_PAIR_TAC `Q6` `s3:aarch32state` 4 THEN
  MAP_EVERY VPAES_LOOP_192_TAC (0--3) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[VPAES_SCHEDULE_EL; VPAES_192_KEY; ARITH; WORD_ADD_0];
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

(* After transforming the second half of the input, the AES-256 loop
   alternates full and low expansions and emits fifteen round keys. *)
let VPAES_SCHEDULE_256_LOOP_GOAL =
 `exists f_events. !e pc dst hi lo.
    128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap dst 244 /\
    nonoverlapping (word pc,0xbe4) (dst,244)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = word (pc + 0x738) /\
           read R2 s = dst /\ read R3 s = word 0 /\ read R8 s = word (pc + 0xb0) /\
           read Q0 s = vpaes_tmap (word_bytereverse lo) /\
           read Q7 s = vpaes_tmap (word_bytereverse hi) /\
           read Q8 s = word 0x702a98084d7c7d811f8391b9af9deeb6 /\
           read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
           read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
           read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
           read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
           read (memory :> bytes128 dst) s = vpaes_tmap (word_bytereverse hi) /\ read events s = e)
      (\s. read PC s = word (pc + 0x7a4) /\
           (!j. j < 15 ==> read (memory :> bytes128 (word_add dst (word (16*j)))) s =
                    EL j (vpaes_schedule 13 (aes256_key_expansion hi lo))) /\
           (?e2. read events s = APPEND e2 e /\ e2 = f_events dst pc /\
                 memaccess_inbounds e2 [word pc,0xbe4] [dst,244]))
      (MAYCHANGE [PC; LR; R0; R2; R8; R11] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(dst,240)] ,, MAYCHANGE [events])`;;

let VPAES_DUP_INSN = prove
 (`!x:int128. word_duplicate (word_subword x (96,32):int32):int128 =
              vpaes_dup_last x`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_dup_last] THEN REPEAT CONJ_TAC THEN BITBLAST_TAC);;

let VPAES_LOOP_256_TAC i =
  let sn = 1 + 17*i and j = 2*i+1 in
  let ks = `aes256_key_expansion hi lo` in
  let key j = vpaes_roundkey ks j in
  let highpost = [GSYM vpaes_next; el (j-1) VPAES_256_STEPS] in
  let initial = CONJUNCTS (SPECL [`hi:int128`; `lo:int128`] VPAES_256_FIRST) in
  CTR_STEPS_TAC [sn+1] THEN
  vpaes_store_key_tac (sn+2) j (key j) (Some 0x740) initial THEN
  CTR_STEPS_TAC [sn+3;sn+4] THEN
  VPAES_SCHEDULE_CALL_TAC (sn+5)
   [`pc:num`; mk_comb(`vpaes_tmap`,key (j-1)); key j; VPAES_RC i; vpaes_at 0x748]
   VPAES_SCHEDULE_ROUND_CORRECT (highpost @ initial) THEN
  RULE_ASSUM_TAC(CONV_RULE(TRY_CONV (RAND_CONV WORD_REDUCE_CONV))) THEN
  CTR_STEPS_TAC [sn+6;sn+7] THEN
  if i = 6 then vpaes_store_key_tac (sn+8) (j+1) (key (j+1)) None initial
  else
    CTR_STEPS_TAC [sn+8] THEN
    vpaes_store_key_tac (sn+9) (j+1) (key (j+1)) (Some 0x754) initial THEN
    CTR_STEPS_TAC ((sn+10)--(sn+14)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VPAES_DUP_INSN; VPAES_DUP_TMAP]) THEN
    VPAES_SCHEDULE_CALL_TAC (sn+15)
      [`pc:num`; mk_comb(`vpaes_tmap`,key j); mk_comb(`vpaes_dup_last`,key (j+1)); vpaes_at 0x768]
      VPAES_SCHEDULE_LOW_ROUND_CORRECT
      ([GSYM vpaes_low_next; el j VPAES_256_STEPS] @ initial) THEN
    CTR_STEPS_TAC [sn+16;sn+17];;

let VPAES_SCHEDULE_256_LOOP_CORRECT = prove
 (VPAES_SCHEDULE_256_LOOP_GOAL,
  META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS; fst VPAES_CTR32_EXEC] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC [1] THEN
  MAP_EVERY VPAES_LOOP_256_TAC (0--6) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[VPAES_SCHEDULE_EL; ARITH; WORD_ADD_0; VPAES_256_FIRST];
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

(* From the public entry to its caller. The outer push saves 24 bytes of
   integer registers and 64 bytes of vector registers. The schedule core
   saves another 8 bytes before calling the first-key helper. *)
let vpaes_setup_goal bits secret raw tail keys =
  let size = bits / 8 and rounds = bits / 32 + 5 in
  let body = vsubst [mk_small_numeral bits,`bits:num`; mk_small_numeral size,`size:num`;
     mk_small_numeral rounds,`rounds:num`; mk_small_numeral (rounds+2),`count:num`;
     raw,`raw:int128`;tail,`tail:int32->aarch32state->bool`;keys,`keys:int128 list`]
   `128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap src size /\
    aarch32_nowrap dst 244 /\ aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
    aarch32_nowrap (word_sub stackpointer (word 96)) 96 /\
    ALL (nonoverlapping (word_sub stackpointer (word 96),96)) [word pc,0xbe4; src,size; dst,244] /\
    nonoverlapping (word pc,0xbe4) (dst,244) /\ nonoverlapping (src,size) (dst,244)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = word (pc + 0x9b0) /\
           read SP s = stackpointer /\ read LR s = returnaddress /\
           C_ARGUMENTS [src; word bits; dst] s /\
           read (memory :> bytes128 src) s = raw /\ tail src s /\ read events s = e)
      (\s. read PC s = returnaddress /\ C_RETURN s = word 0 /\
           read (memory :> bytes32 (word_add dst (word 240))) s = word rounds /\
           (!j. j < count ==> read (memory :> bytes128 (word_add dst (word (16*j)))) s =
                           EL j (vpaes_schedule rounds keys)) /\
           (?e2. read events s = APPEND e2 e /\ e2 = f_events src dst pc stackpointer returnaddress /\
                 memaccess_inbounds e2 [word pc,0xbe4; src,size; word_sub stackpointer (word 96),96]
                                       [dst,244; word_sub stackpointer (word 96),96]))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(dst,244); memory :> bytes(word_sub stackpointer (word 96),96)])` in
  let args = [`e:aarch32_uarch_event list`; `src:int32`; `dst:int32`] @ secret @
             [`pc:num`; `stackpointer:int32`; `returnaddress:int32`] in
  let f = find (fun v -> name_of v = "f_events") (frees body) in
  rhs(concl(REWRITE_CONV[] (mk_exists(f,list_mk_forall(args,body)))));;

let VPAES_SUB96 = WORD_BLAST `word_sub (sp:int32) (word 96) = word_add sp (word 4294967200)`;;

let VPAES_WRAPPER_IN_TAC loop size raw =
  X_CHOOSE_THEN `f_events_callee:int32->num->aarch32_uarch_event list` (LABEL_TAC "loop")
    loop THEN META_EXISTS_TAC THEN
  REWRITE_TAC[fst VPAES_CTR32_EXEC; C_ARGUMENTS; C_RETURN;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[VPAES_SUB96] th)) THEN
  SUBGOAL_THEN `aarch32_nowrap dst 16` ASSUME_TAC THENL
   [MATCH_MP_TAC VPAES_NOWRAP_MONO THEN EXISTS_TAC `244` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap src 16` ASSUME_TAC THENL
   [MATCH_MP_TAC VPAES_NOWRAP_MONO THEN EXISTS_TAC (mk_small_numeral size) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
    [`R7`; `R8`; `R9`; `R10`; `R11`; `Q4`; `Q5`; `Q6`; `Q7`] THEN
  ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--9) THEN
  VPAES_SCHEDULE_CALL_TAC 10 [`pc:num`; `src:int32`; `dst:int32`; raw]
    VPAES_SCHEDULE_FIRST_ENCRYPT_CORRECT [];;

(* For AES-192 the second load overlaps the first by eight bytes. AES-256
   reads the second half from the following sixteen bytes. *)
let VPAES_LOAD_TAIL_TAC sn raw ret =
  W(fun (asl,_) ->
    let th = snd(find (fun (_,th) -> is_eq(concl th) && rhs(concl th) = raw &&
      can (term_match [] `read (memory :> bytes128 a) s`) (lhs(concl th))) asl) in
    STRIP_ASSUME_TAC (CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[VP_ADD_ADD] (MATCH_MP VPAES_BYTES128_HALVES th)))) THEN
  CTR_STEPS_TAC [sn;sn+1] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP VPAES_IPT_LOAD) THEN
  VPAES_SCHEDULE_CALL_TAC (sn+2) [`pc:num`; vpaes_at 0xe0;
     `word 0xcabae09052227808c2b2e8985a2a7000:int128`; `word 0xcd80b1fcb0fdcc814c01307d317c4d00:int128`;
     raw; vpaes_at ret] VPAES_SCHEDULE_TRANSFORM_CORRECT [VPAES_TRANSFORM_IPT] THEN
  TRY (ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN CONV_TAC(TOP_DEPTH_CONV VP_ADDR_CONV) THEN
       ASM_REWRITE_TAC[] THEN NO_TAC);;

let VPAES_WRAPPER_OUT_TAC sn keys =
  let step = "s" ^ string_of_int sn in
  REMOVE_THEN "loop" (MP_TAC o SPECL ([mk_comb(`read events:aarch32state->aarch32_uarch_event list`,
    mk_var(step,`:aarch32state`)); `pc:num`; `dst:int32`] @ keys)) THEN
  ASM_REWRITE_TAC[SOME_FLAGS; fst VPAES_CTR32_EXEC] THEN
  AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC ("s" ^ string_of_int (sn+1)) THEN
  CTR_STEPS_TAC ((sn+2)--(sn+5)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN
  CONJ_TAC THENL
   [SAFE_META_EXISTS_TAC allowed_vars_e THEN CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; ALL_TAC] THEN
    CONJ_TAC THENL [FULL_UNIFY_F_EVENTS_TAC; ALL_TAC] THEN
    REWRITE_TAC[APPEND_NIL; CONJUNCT1 APPEND; MEMACCESS_INBOUNDS_APPEND] THEN
    REPEAT CONJ_TAC THEN TRY (DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC THEN NO_TAC) THEN
    REWRITE_TAC[WORD_BLAST `word_add sp (word 4294967200):int32 = word_sub sp (word 96)`;
                WORD_BLAST `word_add sp (word 4294967208):int32 = word_add (word_sub sp (word 96)) (word 8)`;
                WORD_BLAST `word_add sp (word 4294967272):int32 = word_add (word_sub sp (word 96)) (word 72)`] THEN
    DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    REWRITE_TAC[VPAES_SUB96] THEN MONOTONE_MAYCHANGE_TAC];;

let VPAES_SET_ENCRYPT_KEY_128_SUBROUTINE_CORRECT = prove
 (vpaes_setup_goal 128 [`key:int128`] `word_bytereverse key:int128` `\a:int32 s:aarch32state. T`
    `aes128_key_expansion key`,
  VPAES_WRAPPER_IN_TAC VPAES_SCHEDULE_128_LOOP_CORRECT 16 `word_bytereverse key:int128` THEN
  CTR_STEPS_TAC (11--13) THEN VPAES_WRAPPER_OUT_TAC 13 [`key:int128`]);;

let VPAES_SET_ENCRYPT_KEY_192_SUBROUTINE_CORRECT = prove
 (vpaes_setup_goal 192 [`key:192 word`] `word_bytereverse (vpaes_192_quad key 0)`
    `\a s. read (memory :> bytes64 (word_add a (word 16))) s = word_bytereverse (word_subword (key:192 word) (0,64):int64)`
    `aes192_key_expansion key`,
  VPAES_WRAPPER_IN_TAC VPAES_SCHEDULE_192_LOOP_CORRECT 24 `word_bytereverse (vpaes_192_quad key 0)` THEN
  CTR_STEPS_TAC (11--14) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub (word_add a (word 16)) (word 8):int32 = word_add a (word 8)`]) THEN
  SUBGOAL_THEN `read (memory :> bytes128 (word_add src (word 8))) s14 = word_bytereverse (vpaes_192_quad key 2)`
    ASSUME_TAC THENL [MATCH_MP_TAC VPAES_192_LOAD_TAIL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  VPAES_LOAD_TAIL_TAC 15 `word_bytereverse (vpaes_192_quad key 2)` 0x6ec THEN
  TRY (CONJ_TAC THENL
   [REWRITE_TAC[VPAES_192_INPUT] THEN BITBLAST_TAC;
    CONV_TAC(TOP_DEPTH_CONV VP_ADDR_CONV) THEN ASM_REWRITE_TAC[]] THEN NO_TAC) THEN
  VPAES_WRAPPER_OUT_TAC 17 [`key:192 word`]);;

let VPAES_SET_ENCRYPT_KEY_256_SUBROUTINE_CORRECT = prove
 (vpaes_setup_goal 256 [`hi:int128`; `lo:int128`] `word_bytereverse hi:int128`
    `\a s. read (memory :> bytes128 (word_add a (word 16))) s = word_bytereverse lo`
    `aes256_key_expansion hi lo`,
  VPAES_WRAPPER_IN_TAC VPAES_SCHEDULE_256_LOOP_CORRECT 32 `word_bytereverse hi:int128` THEN
  CTR_STEPS_TAC [11;12] THEN VPAES_LOAD_TAIL_TAC 13 `word_bytereverse lo:int128` 0x738 THEN
  VPAES_WRAPPER_OUT_TAC 15 [`hi:int128`; `lo:int128`]);;

(* Instantiate the functional proof with the bytes of the initial state.
   Only the public key length selects an event function. *)
let VPAES_SET_ENCRYPT_KEY_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!bits. bits = 128 \/ bits = 192 \/ bits = 256
    ==> ?f_events. !e src dst pc stackpointer returnaddress.
     128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap src (bits DIV 8) /\
     aarch32_nowrap dst 244 /\ aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     aarch32_nowrap (word_sub stackpointer (word 96)) 96 /\
     ALL (nonoverlapping (word_sub stackpointer (word 96),96)) [word pc,0xbe4; src,bits DIV 8; dst,244] /\
     nonoverlapping (word pc,0xbe4) (dst,244) /\ nonoverlapping (src,bits DIV 8) (dst,244)
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = word (pc+0x9b0) /\
            read SP s = stackpointer /\ read LR s = returnaddress /\
            C_ARGUMENTS [src;word bits;dst] s /\ read events s = e)
       (\s. read PC s = returnaddress /\
            ?e2. read events s = APPEND e2 e /\ e2 = f_events src dst pc stackpointer returnaddress /\
                 memaccess_inbounds e2 [word pc,0xbe4;src,bits DIV 8;word_sub stackpointer (word 96),96]
                                       [dst,244;word_sub stackpointer (word 96),96])
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(dst,244);memory :> bytes(word_sub stackpointer (word 96),96)])`,
  let first = `word_bytereverse (read (memory :> bytes128 src) s0)`
  and last = `word_bytereverse (read (memory :> bytes128 (word_add src (word 16))) s0)` in
  let key192 = mk_comb(mk_comb(`word_join:int128->int64->192 word`,first),
     `word_bytereverse (read (memory :> bytes64 (word_add src (word 16))) s0)`) in
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
  map (fun (correct,secret) ->
    CONV_TAC NUM_REDUCE_CONV THEN
    X_CHOOSE_THEN `f:int32->int32->num->int32->int32->aarch32_uarch_event list` (LABEL_TAC "correct") correct THEN
    EXISTS_TAC `f:int32->int32->num->int32->int32->aarch32_uarch_event list` THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    REMOVE_THEN "correct" (MP_TAC o SPECL ([`e:aarch32_uarch_event list`; `src:int32`; `dst:int32`] @
      secret @ [`pc:num`; `stackpointer:int32`; `returnaddress:int32`])) THEN
    ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:aarch32state`) THEN
    ASM_REWRITE_TAC[VPAES_192_INPUT; WORD_BYTEREVERSE_BYTEREVERSE] THEN
    CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
    REWRITE_TAC[WORD_BYTEREVERSE_BYTEREVERSE] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
    GEN_TAC THEN REWRITE_TAC[] THEN MESON_TAC[])
  [VPAES_SET_ENCRYPT_KEY_128_SUBROUTINE_CORRECT,[first];
   VPAES_SET_ENCRYPT_KEY_192_SUBROUTINE_CORRECT,[key192];
   VPAES_SET_ENCRYPT_KEY_256_SUBROUTINE_CORRECT,[first;last]]));;

(* The key conversion walks the ShiftRows tables in the opposite order from
   key setup. Applying the three-term circulant again cancels its first
   application; three copies preserve the affine offset until the final XOR. *)
let VPAES_UNMANGLE_KEY = prove
 (`!j x. word_xor (vpaes_mix3 (vpaes_tbl (vpaes_key j x) (vpaes_sr j)))
                  (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b) = vpaes_tmap x`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[VPAES_KEY_MOD; el 2 VPAES_MOD4_LEMMAS] THEN
  SUBGOAL_THEN `j MOD 4 < 4` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`j MOD 4`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
  VPAES_SPLIT_LANES_TAC [vpaes_key] THEN REWRITE_TAC[VPAES_TB_XOR] THEN
  REPEAT CONJ_TAC THEN VPAES_GEN_ATOMS_TAC ["vpaes_tb"] THEN BITBLAST_TAC);;

let VPAES_UNMANGLE_LAST_KEY = prove
 (`!j x. EVEN j
         ==> word_xor (vpaes_tbl (vpaes_key_last j x) (vpaes_sr j))
                      (word 0x63636363636363636363636363636363) = x`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[VPAES_KEY_LAST_MOD; el 2 VPAES_MOD4_LEMMAS] THEN
  SUBGOAL_THEN `EVEN j <=> EVEN (j MOD 4)` SUBST1_TAC THENL
   [REWRITE_TAC[EVEN_MOD; ARITH_RULE `4 = 2 * 2`; MOD_MOD]; ALL_TAC] THEN
  SUBGOAL_THEN `j MOD 4 < 4` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`j MOD 4`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[EVEN; ARITH] THEN REPEAT CONJ_TAC THEN
  VPAES_SPLIT_LANES_TAC [vpaes_key_last] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;
