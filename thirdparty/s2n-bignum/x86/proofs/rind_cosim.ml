(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Random-instruction cosimulation of the instructions rind's fork adds to   *)
(* s2n-bignum's x86 model, and of upstream's that rind's proofs run, against *)
(* this CPU.                                                                 *)
(* ========================================================================= *)

(* s2n-bignum's simulator checks each case: it runs the instruction on a
   random state on the CPU and proves, in the model, that the model reaches
   the state the CPU did, all of every YMM register included, or of every
   ZMM and opmask register where the CPU has AVX-512F and AVX-512BW. Loading
   it runs s2n-bignum's own campaign, which admin/prove limits to one case,
   so the cases here also cover VPSHUFD, PSLLDQ, and PSRLDQ, which
   upstream's #439 models and rind's proofs run. The cases are 20 rounds of
   a random encoding of each form of each such
   instruction: random registers, extended ones included, immediates, VEX
   widths and ignored W bits, and the memory forms on [rsp + disp8], 16-byte
   aligned for the legacy SSE forms that require it, the SHA extensions'
   included where the CPU has them. RSP itself is never an operand, since
   the model's is symbolic, except as PUSH m64's base, which runs between
   two LEAs that keep it within the harness's buffer. The F3 prefix the fork
   lets RET take is not cosimulated, since RET leaves the simulator's
   harness, nor is STOSB, whose model allows every next state. *)

loadt "x86/proofs/simulator.ml";;

let rnd n = Random.int n;;

let rex w r b = 0x40 lor (w lsl 3) lor ((r lsr 3) lsl 2) lor (b lsr 3);;

let modrm md reg rm = (md lsl 6) lor ((reg land 7) lsl 3) lor (rm land 7);;

(* 66 [REX] <opcode> with ModRM fields reg and rm, the REX byte also present
   at random where nothing needs it. *)
let sse ?(w=0) opcode md reg rm tail =
  let pre = if w = 1 || reg > 7 || rm > 7 || rnd 4 = 0
            then [rex w reg rm] else [] in
  [0x66] @ pre @ opcode @ [modrm md reg rm] @ tail;;

(* [REX] <opcode> with ModRM fields reg and rm and no 66 prefix, the REX
   byte also present at random where nothing needs it. *)
let ps opcode md reg rm tail =
  let pre = if reg > 7 || rm > 7 || rnd 4 = 0 then [rex 0 reg rm] else [] in
  pre @ opcode @ [modrm md reg rm] @ tail;;

(* [REX] 0F 38 <opcode> with ModRM fields reg and rm, as the SHA extensions
   encode them, without the 66 prefix. *)
let sha opcode md reg rm tail =
  let pre = if reg > 7 || rm > 7 || rnd 4 = 0 then [rex 0 reg rm] else [] in
  pre @ [0x0f; 0x38; opcode; modrm md reg rm] @ tail;;

(* A three-byte VEX prefix for the 0F (1), 0F38 (2) or 0F3A (3) map with
   the implied prefix pp: none (0), 66 (1), F3 (2) or F2 (3). *)
let vexp pp map w v l opcode md reg rm tail =
  [0xc4; ((1 - reg / 8) lsl 7) lor (1 lsl 6) lor ((1 - rm / 8) lsl 5) lor map;
   (w lsl 7) lor (((lnot v) land 15) lsl 3) lor (l lsl 2) lor pp;
   opcode; modrm md reg rm] @ tail;;

(* The same with the 66 prefix. *)
let vex = vexp 1;;

(* A BMI2 shift by a register: the 0F38 map with prefix bits pp, 1 for
   SHLX's 66 and 3 for SHRX's F2, W for its width, and opcode F7, with ModRM
   fields reg and rm and count register v. *)
let shiftx pp w md reg rm v tail = vexp pp 2 w v 0 0xf7 md reg rm tail;;

(* A random register other than RSP. *)
let gpr () = let r = rnd 15 in if r >= 4 then r + 1 else r;;

(* An immediate, half the time below 40 to cover each shift and selector. *)
let imm () = if rnd 2 = 0 then rnd 40 else rnd 256;;

(* Register forms, run as cosimulate_instructions None 0. *)
let register_forms = [
  (fun () -> sse [0x0f; 0x3a; 0x0f] 3 (rnd 16) (rnd 16) [imm ()]); (* PALIGNR *)
  (fun () -> vex 3 (rnd 2) (rnd 16) (rnd 2) 0x0f 3 (rnd 16) (rnd 16)
               [imm ()]);                                      (* VPALIGNR *)
  (fun () -> vex 1 (rnd 2) 0 (rnd 2) 0x70 3 (rnd 16) (rnd 16)
               [rnd 256]);                                     (* VPSHUFD *)
  (fun () -> sse [0x0f; 0x72] 3 6 (rnd 16) [imm ()]);          (* PSLLD *)
  (fun () -> sse [0x0f; 0x72] 3 2 (rnd 16) [imm ()]);          (* PSRLD *)
  (fun () -> sse [0x0f; 0x73] 3 7 (rnd 16) [imm ()]);          (* PSLLDQ *)
  (fun () -> sse [0x0f; 0x73] 3 3 (rnd 16) [imm ()]);          (* PSRLDQ *)
  (fun () -> sse [0x0f; 0x3a; 0x20] 3 (rnd 16) (gpr ()) [imm ()]); (* PINSRB *)
  (fun () -> sse [0x0f; 0x3a; 0x14] 3 (rnd 16) (gpr ()) [imm ()]); (* PEXTRB *)
  (fun () -> sse ~w:1 [0x0f; 0x3a; 0x16] 3 (rnd 16) (gpr ())
               [imm ()]);                                      (* PEXTRQ *)
  (fun () -> sse [0x0f; 0xeb] 3 (rnd 16) (rnd 16) []);         (* POR *)
  (fun () -> sse [0x0f; 0x62] 3 (rnd 16) (rnd 16) []);         (* PUNPCKLDQ *)
  (fun () -> sse [0x0f; 0x6a] 3 (rnd 16) (rnd 16) []);         (* PUNPCKHDQ *)
  (fun () -> sse [0x0f; 0x6c] 3 (rnd 16) (rnd 16) []);         (* PUNPCKLQDQ *)
  (fun () -> sse [0x0f; 0x6d] 3 (rnd 16) (rnd 16) []);         (* PUNPCKHQDQ *)
  (fun () -> vexp 3 3 (rnd 2) 0 0 0xf0 3 (gpr ()) (gpr ())
               [imm ()]);                                      (* RORX *)
  (fun () -> vexp 0 2 (rnd 2) (gpr ()) 0 0xf2 3 (gpr ()) (gpr ())
               []);                                            (* ANDN *)
  (fun () -> ps [0x0f; 0x57] 3 (rnd 16) (rnd 16) []);          (* XORPS *)
  (fun () -> sse [0x0f; 0xdf] 3 (rnd 16) (rnd 16) []);         (* PANDN *)
  (fun () -> sse [0x0f; 0x76] 3 (rnd 16) (rnd 16) []);         (* PCMPEQD *)
  (* Equal lanes, which random ones almost never are. *)
  (fun () -> let r = rnd 16 in sse [0x0f; 0x76] 3 r r []);     (* PCMPEQD *)
  (fun () -> shiftx 1 (rnd 2) 3 (gpr ()) (gpr ()) (gpr ()) []); (* SHLX *)
  (fun () -> shiftx 3 (rnd 2) 3 (gpr ()) (gpr ()) (gpr ()) []); (* SHRX *)
];;

(* Memory forms on [rsp + d], run as cosimulate_instructions (Some 0) 32:
   ModRM rm 100 with mod 01 takes a SIB byte, 0x24 for base RSP and no
   index, then disp8. *)
let mem d = [0x24; d];;

let aligned () = 16 * rnd 8;;

let memory_forms = [
  (fun () -> sse [0x0f; 0x3a; 0x20] 1 (rnd 16) 4
               (mem (rnd 128) @ [imm ()]));                    (* PINSRB m8 *)
  (fun () -> sse [0x0f; 0x3a; 0x14] 1 (rnd 16) 4
               (mem (rnd 128) @ [imm ()]));                    (* PEXTRB m8 *)
  (fun () -> sse ~w:1 [0x0f; 0x3a; 0x16] 1 (rnd 16) 4
               (mem (rnd 128) @ [imm ()]));                    (* PEXTRQ m64 *)
  (fun () -> vex 2 0 0 1 0x5a 1 (rnd 16) 4
               (mem (rnd 128)));                         (* VBROADCASTI128 m128 *)
  (fun () -> vex 3 (rnd 2) (rnd 16) (rnd 2) 0x0f 1 (rnd 16) 4
               (mem (rnd 128) @ [imm ()]));                    (* VPALIGNR m *)
  (fun () -> vex 1 (rnd 2) 0 (rnd 2) 0x70 1 (rnd 16) 4
               (mem (rnd 128) @ [rnd 256]));                   (* VPSHUFD m *)
  (fun () -> sse [0x0f; 0x3a; 0x0f] 1 (rnd 16) 4
               (mem (aligned ()) @ [imm ()]));                 (* PALIGNR m128 *)
  (fun () -> sse [0x0f; 0xeb] 1 (rnd 16) 4 (mem (aligned ())));   (* POR *)
  (fun () -> sse [0x0f; 0x62] 1 (rnd 16) 4 (mem (aligned ())));   (* PUNPCKLDQ *)
  (fun () -> sse [0x0f; 0x6a] 1 (rnd 16) 4 (mem (aligned ())));   (* PUNPCKHDQ *)
  (fun () -> sse [0x0f; 0x6c] 1 (rnd 16) 4 (mem (aligned ())));   (* PUNPCKLQDQ *)
  (fun () -> sse [0x0f; 0x6d] 1 (rnd 16) 4 (mem (aligned ())));   (* PUNPCKHQDQ *)
  (fun () -> vexp 3 3 (rnd 2) 0 0 0xf0 1 (gpr ()) 4
               (mem (rnd 128) @ [imm ()]));                    (* RORX m *)
  (fun () -> vexp 0 2 (rnd 2) (gpr ()) 0 0xf2 1 (gpr ()) 4
               (mem (rnd 128)));                               (* ANDN m *)
  (fun () -> ps [0x0f; 0x57] 1 (rnd 16) 4 (mem (aligned ())));    (* XORPS *)
  (fun () -> ps [0x0f; 0x18] 1 1 4 (mem (rnd 128)));              (* PREFETCHT0 *)
  (fun () -> sse [0x0f; 0xdf] 1 (rnd 16) 4 (mem (aligned ())));   (* PANDN *)
  (fun () -> sse [0x0f; 0x76] 1 (rnd 16) 4 (mem (aligned ())));   (* PCMPEQD *)
  (fun () -> shiftx 1 (rnd 2) 1 (gpr ()) 4 (gpr ())
               (mem (8 * rnd 16)));                            (* SHLX m *)
  (fun () -> shiftx 3 (rnd 2) 1 (gpr ()) 4 (gpr ())
               (mem (8 * rnd 16)));                            (* SHRX m *)
];;

(* PUSH m64, FF /6, of [rsp + d] between LEA rsp, [rsp + 16] and LEA rsp,
   [rsp - 8], so it reads and writes within the harness's buffer and leaves
   RSP as it was; run as cosimulate_instructions (Some 1) 0. *)
let push_form () =
  [[0x48; 0x8d; 0x64; 0x24; 0x10]; [0xff; 0x74; 0x24; 8 * rnd 16];
   [0x48; 0x8d; 0x64; 0x24; 0xf8]];;

(* The SHA extensions' forms, where the CPU has them, which admin/prove says
   in RIND_COSIM_SHA. *)
let cosim_sha = Sys.getenv_opt "RIND_COSIM_SHA" = Some "1";;

let register_forms = register_forms @ (if not cosim_sha then [] else [
  (fun () -> sha 0xcb 3 (rnd 16) (rnd 16) []);                 (* SHA256RNDS2 *)
  (fun () -> sha 0xcc 3 (rnd 16) (rnd 16) []);                 (* SHA256MSG1 *)
  (fun () -> sha 0xcd 3 (rnd 16) (rnd 16) []);                 (* SHA256MSG2 *)
]);;

let memory_forms = memory_forms @ (if not cosim_sha then [] else [
  (fun () -> sha 0xcb 1 (rnd 16) 4 (mem (aligned ())));        (* SHA256RNDS2 *)
  (fun () -> sha 0xcc 1 (rnd 16) 4 (mem (aligned ())));        (* SHA256MSG1 *)
  (fun () -> sha 0xcd 1 (rnd 16) 4 (mem (aligned ())));        (* SHA256MSG2 *)
]);;

if not cosim_sha then
  print_string "this CPU lacks the SHA extensions: not cosimulating them\n";;

(* The simulator's simplification evaluates word operations on constants,
   the AES ones through s2n-bignum's extra_word_CONV, but leaves #450's
   SHA-256 operations folded. This evaluates one applied to constant words:
   unfold, then reduce bottom-up, substituting a let's values only once
   they are closed, so each is reduced once. It joins extra_word_CONV, for
   the stepping, and the basic conversions, for the simulator's closing
   rewrites, which reach a memory operand's constant only there. *)
let SHA256_NI_REDUCE_CONV =
  let defs = [sha256_rnds2; sha256_rnds2_round; sha256_msg1; sha256_msg2]
  and arity = ["sha256_rnds2",3; "sha256_msg1",2; "sha256_msg2",2] in
  let is_word_numeral t =
    is_comb t && is_const (rator t) && fst (dest_const (rator t)) = "word" &&
    is_numeral (rand t) in
  let closed_let_conv tm =
    let f,args = strip_comb tm in
    if is_const f && fst (dest_const f) = "LET" &&
       forall (fun a -> frees a = []) (tl args)
    then let_CONV tm else failwith "closed_let_conv" in
  fun tm ->
    let f,args = strip_comb tm in
    if is_const f &&
       (try assoc (fst (dest_const f)) arity = length args
        with Failure _ -> false) &&
       forall is_word_numeral args
    then (PURE_REWRITE_CONV defs THENC
          REDEPTH_CONV (closed_let_conv ORELSEC BETA_CONV ORELSEC
                        WORD_RED_CONV ORELSEC NUM_RED_CONV)) tm
    else failwith "SHA256_NI_REDUCE_CONV";;

extra_word_CONV := SHA256_NI_REDUCE_CONV :: !extra_word_CONV;;

(* Each under its own name, since a name's entry replaces the last. *)
do_list (fun (name,pat) ->
           extend_basic_convs (name,(pat,SHA256_NI_REDUCE_CONV)))
  ["sha256_rnds2",`sha256_rnds2 (word a) (word b) (word c)`;
   "sha256_msg1",`sha256_msg1 (word a) (word b)`;
   "sha256_msg2",`sha256_msg2 (word a) (word b)`];;

(* Cases the executor lacks a feature for, which cosimulate_instructions
   skips and reports as agreeing; counted apart so a run says what it did
   not check. *)
let rind_cosim_skipped = ref 0;;

let rind_cosim_check (decoded,result) =
  match cosim_take_skipped () with
  | [] ->
      if result then
        (Format.print_string ("OK: " ^ string_of_term decoded);
         Format.print_newline ())
      else failwith ("cosimulation disagrees: " ^ string_of_term decoded)
  | missing ->
      incr rind_cosim_skipped;
      Format.print_string ("SKIPPED, the executor lacks " ^
        String.concat ", " missing ^ ": " ^ string_of_term decoded);
      Format.print_newline ();;

let rind_cosim memop add_assum form =
  rind_cosim_check (cosimulate_instructions memop add_assum [form ()]);;

(* RIND_COSIM_ROUNDS sets the number of rounds, so processes that each draw
   their own cases can split them. *)
let rind_cosim_rounds =
  match Sys.getenv_opt "RIND_COSIM_ROUNDS" with
  | None -> 20
  | Some s ->
      let n = int_of_string s in
      if n < 1 then failwith "RIND_COSIM_ROUNDS must be positive";
      n;;

let rind_cosim_push () =
  rind_cosim_check (cosimulate_instructions (Some 1) 0 (push_form ()));;

for round = 1 to rind_cosim_rounds do
  do_list (rind_cosim None 0) register_forms;
  do_list (rind_cosim (Some 0) 32) memory_forms;
  rind_cosim_push ()
done;;

let rind_cosim_total =
  rind_cosim_rounds * (length register_forms + length memory_forms + 1);;

Printf.printf "cosimulated %d cases, skipped %d the executor lacks a feature for\n"
  (rind_cosim_total - !rind_cosim_skipped) !rind_cosim_skipped;;
