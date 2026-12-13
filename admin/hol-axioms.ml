(* Loaded after the target's `proofs/base.ml`. The upstream statement reader
   admits its goals, relying on upstream's published proofs. `admin/prove
   hol-light` uses the same printer after proving rind's own theorems.

   `rind_axiom_theorem` prints a theorem's conclusion as JSON, fully
   parenthesized and with every type, its frame's ABI abbreviations expanded
   by rewriting with their definitions. `rind_axiom_definition` prints a
   constant's definition alike. *)

let rind_axiom_out = open_out "statements.json";;
let rind_axiom_arch = ref "x86_64";;

let rind_axiom_string s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (fun c ->
    match c with
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | c when Char.code c < 32 || Char.code c > 126 ->
        Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"';
  Buffer.contents b;;

let rec rind_axiom_type ty =
  if is_vartype ty then "[\"U\"," ^ rind_axiom_string (dest_vartype ty) ^ "]" else
  let name, args = dest_type ty in
  "[\"T\"," ^ rind_axiom_string name ^ ",[" ^
  String.concat "," (map rind_axiom_type args) ^ "]]";;

(* Numerals print as their value; everything else as its constructor. *)
let rec rind_axiom_term tm =
  if is_numeral tm then
    "[\"N\"," ^ rind_axiom_string (string_of_num (dest_numeral tm)) ^ "]"
  else match tm with
  | Var(n, ty) -> "[\"V\"," ^ rind_axiom_string n ^ "," ^ rind_axiom_type ty ^ "]"
  | Const(n, ty) -> "[\"C\"," ^ rind_axiom_string n ^ "," ^ rind_axiom_type ty ^ "]"
  | Comb(f, x) -> "[\"A\"," ^ rind_axiom_term f ^ "," ^ rind_axiom_term x ^ "]"
  | Abs(v, b) -> "[\"L\"," ^ rind_axiom_term v ^ "," ^ rind_axiom_term b ^ "]";;

let rind_axiom_emit kind name body =
  output_string rind_axiom_out
    ("{\"arch\":" ^ rind_axiom_string !rind_axiom_arch ^
     ",\"kind\":" ^ rind_axiom_string kind ^ ",\"name\":" ^ rind_axiom_string name ^
     "," ^ body ^ "}\n");
  flush rind_axiom_out;;

(* The frame abbreviations a subroutine theorem uses, rewritten to the lists
   their definitions give, so the frame check sees each register by name. *)
let rind_axiom_expand =
  PURE_REWRITE_RULE [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS];;

let rind_axiom_theorem name th =
  if hyp th <> [] then failwith (name ^ " has hypotheses") else
  rind_axiom_emit "theorem" name
    ("\"concl\":" ^ rind_axiom_term (concl (rind_axiom_expand th)));;

(* `the_definitions` holds the equations `new_definition` and `define` return,
   a definition by several clauses as their conjunction. For `define` it also
   holds the choice of the constant by which `define` proves its clauses,
   which this skips for the clauses, as an equal `new_definition` gives them.
   Several may define one constant, which HOL Light accepts only where they
   agree, so a numeral any of them gives is the constant's value. A program
   whose files define none prints nothing. `admin/hol-axioms check` fails when
   no program printed a numeral constant some axiom uses, or two programs
   printed definitions one session would refuse as a redefinition. *)
let rind_axiom_definition name =
  let defines c =
    try fst (dest_const (repeat rator (lhs (snd (strip_forall c))))) = name
    with Failure _ -> false in
  let is_def th = exists defines (conjuncts (snd (strip_forall (concl th)))) in
  let cs = itlist (fun c cs -> if exists (aconv c) cs then cs else c :: cs)
    (map concl (filter is_def (!the_definitions))) [] in
  let chosen c = try fst (dest_const (fst (strip_comb (rhs c)))) = "@" with Failure _ -> false in
  let cs = match partition chosen cs with
    | _, (_ :: _ as given) -> given
    | choices, [] -> choices in
  let numerals = filter (fun c -> can rhs c && is_numeral (rhs c)) cs in
  let values = setify (map (fun c -> string_of_num (dest_numeral (rhs c))) numerals) in
  match cs, values with
  | [c], _ | c :: _, [_] ->
      let c = if values = [] then c else hd numerals in
      rind_axiom_emit "definition" name ("\"concl\":" ^ rind_axiom_term c)
  | [], _ -> ()
  | _ -> failwith ("no single definition of " ^ name ^ ": " ^ String.concat "; " (map string_of_term cs));;
