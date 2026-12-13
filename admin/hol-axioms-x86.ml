(* The offsets `n` of the conjunct `read RIP s = word (pc + n)`, 0 for
   `word pc`, or of each disjunct of a conjunct that is a disjunction of them,
   of the precondition or postcondition `cond`, about the trimmed routine of
   `len` bytes: `n` is a numeral, `LENGTH tmc`, or `LENGTH (BUTLAST tmc)`. *)
let rind_axiom_rips len cond =
  let _, body = dest_abs cond in
  let offset t =
    if is_numeral t then Num.int_of_num (dest_numeral t) else
    match t with
    | Comb(Const("LENGTH", _), Comb(Const("BUTLAST", _), _)) -> len - 1
    | Comb(Const("LENGTH", _), _) -> len
    | _ -> failwith ("rind_axiom_rips: " ^ string_of_term t) in
  let rip c =
    try (match lhs c with
         | Comb(Comb(Const("read", _), Const("RIP", _)), _) ->
             let a = rand (rhs c) in Some (if is_var a then 0 else offset (rand a))
         | _ -> None)
    with Failure _ -> None in
  let rips c =
    let ds = map rip (disjuncts c) in
    if exists (fun d -> d = None) ds then None else Some (map (function Some n -> n | None -> 0) ds) in
  match mapfilter (fun c -> match rips c with Some ns -> ns | None -> failwith "") (conjuncts body) with
  | [ns] -> ns
  | _ -> failwith "rind_axiom_rips";;

(* The byte list `tm` split after its first `n` bytes, the first part as a
   list of concrete bytes, which fails on a relocated field among them. *)
let rec rind_axiom_split n tm =
  if n = 0 then [], tm else
  match tm with
  | Comb(Comb(Const("CONS", _), b), l) ->
      let bs, rest = rind_axiom_split (n - 1) l in b :: bs, rest
  | _ -> failwith "rind_axiom_split: a relocated field or the end";;

(* The instructions of the concrete byte list `bytes`, each with its offset
   from `off` and its length. *)
let rind_axiom_decode off bytes =
  let rec go off = function
    | [] -> []
    | (len, inst) :: rest -> (off, len, inst) :: go (off + len) rest in
  go off (decode_all (mk_list (bytes, `:byte`)));;

(* The instructions of the trimmed routine `tmc` (the theorem defining it)
   before the range of its core theorem `core`, and after each of its exits:
   `admin/hol-axioms` reads each exit's up to its first `ret`. *)
let rind_axiom_outside name tmc core =
  let body = snd (strip_forall (snd (strip_exists (concl core)))) in
  let body = if is_imp body then snd (dest_imp body) else body in
  let ens = snd (strip_comb body) in
  let pre = el 1 ens and post = el 2 ens in
  let bytes = rhs (snd (strip_forall (concl tmc))) in
  let len = length (dest_list bytes) in
  let start = match rind_axiom_rips len pre with [n] -> n | _ -> failwith "rind_axiom_outside: two entries" in
  let stops = rind_axiom_rips len post in
  let prologue, _ = rind_axiom_split start bytes in
  let insn (off, len, inst) =
    "[" ^ string_of_int off ^ "," ^ string_of_int len ^ "," ^ rind_axiom_term inst ^ "]" in
  let epilogue stop =
    let _, tail = rind_axiom_split stop bytes in
    "[" ^ String.concat "," (map insn (rind_axiom_decode stop (dest_list tail))) ^ "]" in
  rind_axiom_emit "outside" name
    ("\"start\":" ^ string_of_int start ^
     ",\"stops\":[" ^ String.concat "," (map string_of_int stops) ^ "]" ^
     ",\"prologue\":[" ^ String.concat "," (map insn (rind_axiom_decode 0 prologue)) ^
     "],\"epilogues\":[" ^ String.concat "," (map epilogue stops) ^ "]");;

(* Where only a bounded core theorem exists, decode every instruction,
   including local functions after the first return, with the HOL decoder.
   The frame checker rejects unknown instruction effects. *)
let rind_axiom_block name tmc =
  let bytes = rhs (snd (strip_forall (concl tmc))) in
  let insn (len, inst) =
    "[" ^ string_of_int len ^ "," ^ rind_axiom_term inst ^ "]" in
  rind_axiom_emit "block" name
    ("\"instructions\":[" ^ String.concat "," (map insn (decode_all bytes)) ^ "]");;
