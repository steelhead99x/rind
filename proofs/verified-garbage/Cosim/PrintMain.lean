import Cosim.Progs
import Cosim.ProgsX86_64
import Cosim.ProgsX86_64P256
import AvxIfma.Progs
import Lean
import VerifiedGarbage.Impl.Ecdh.P256.X86_64.Ifma
import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.TCB.X86_64.Print

/-!
# `vg-print`

`vg-print aarch64` and `vg-print x86_64` print, for each routine of `Cosim.Progs` and each
function it calls (`Code.call`, `Code.icall`, whose callee's code is part of
the `Prog` the proofs are about, though its caller's printed text only names
it), VG's printer's text of that function, as VG's assembly file
(`TCB/Rust.lean`'s `assembly`) has it: a line `function <name>`, then each
line of its text after a tab. It fails if two calls name one function with
different text. `admin/vg-bytes` checks that this is VG's assembly text of
each function, and so that VG's assembly files are the printed text of the
`Prog`s that rind's axioms are about; rind's machine code is checked against
that text.

`vg-print x86_64-vex` prints the same of the routines of `AvxIfma.Progs`, the
code rind runs with AVX-IFMA, each `vpmadd52luq` and `vpmadd52huq` marked
`{vex}`, the encoding rind's code has, which the model's instruction means as
well as its EVEX one (`TCB/X86_64/Avx.lean`). `admin/vg-bytes` checks each
function of `rind/src/low/x86_64/avx_ifma/` is the text printed of it, and
that each other is VG's.

`vg-print bindings <module> ...` reads the compiled registrations and leakage
axioms without unfolding their `Prog` constants. `admin/vg-binding` compares
the constants by routine name.
-/

open VG

/-- The assembly file's lines of a function's printed lines
(`Rust.assembly`): an instruction the printer emits as its machine code is
its text, either a `Line.code` or a comment line standing for the directive
after it. -/
def asmLines (call : String) : List Line → Bool → List String
  | [], _ => []
  | l :: ls, after =>
    let dir := match l with | .text s => s.startsWith "." | _ => false
    if after && dir then asmLines call ls false
    else match l with
      | .text s =>
        if s.startsWith "// " && !s.contains '\n' && !s.contains '\r' then
          (s.drop 3).toString :: asmLines call ls true
        else s :: asmLines call ls false
      | .call n => (call ++ " {" ++ n ++ "}") :: asmLines call ls false
      | .sym s _ n => (s ++ "{" ++ n ++ "}") :: asmLines call ls false
      | .code asm _ => asm :: asmLines call ls false

/-- Prints each routine of `routines` and each function it calls, as the
module doc describes: `false` if two calls name one function with different
text. -/
def printRoutines {M : ISA} (E : Emitter M) (routines : List (String × Prog M))
    (mark : String → String := id) : IO Bool := do
  let P := E.printer
  let mut seen : List (String × List String) := []
  let mut ok := true
  for (name, code) in routines ++ routines.flatMap fun (_, c) => c.calls do
    let text := (asmLines P.call (P.function code) false).map mark
    match seen.lookup name with
    | some t =>
      if t != text then
        IO.eprintln s!"vg-print: {name} is two functions with different text"
        ok := false
    | none =>
      seen := seen ++ [(name, text)]
      IO.println s!"function {name}"
      for l in text do
        IO.println s!"\t{l}"
  return ok

def aarch64Routines : List (String × Prog AArch64.isa) :=
  [("vg_aes_gcm_seal_with_powers_aes", Cosim.Progs.aesGcmSealWithPowers),
   ("vg_aes_gcm_open_with_powers_aes", Cosim.Progs.aesGcmOpenWithPowers),
   ("vg_aes_gcm_store_powers_aes", Cosim.Progs.aesGcmStorePowers),
   ("vg_chacha20_poly1305_seal_sve2", Cosim.Progs.chacha20Poly1305SealSve2),
   ("vg_chacha20_poly1305_open_sve2", Cosim.Progs.chacha20Poly1305OpenSve2)]

def x86_64Routines : List (String × Prog X86_64.isa) :=
  [("vg_aes_ctr_vaes", Cosim.ProgsX86_64.aesCtrVaes),
   ("vg_mlkem768_keygen_avx512", Cosim.ProgsX86_64.keygenAvx512),
   ("vg_mlkem768_encaps_h_avx512", Cosim.ProgsX86_64.encapsHAvx512),
   ("vg_mlkem768_encaps_avx512", Cosim.ProgsX86_64.encapsAvx512),
   ("vg_mlkem768_decaps_avx512", Cosim.ProgsX86_64.decapsAvx512),
   ("vg_mlkem768_encaps_avx2", Cosim.ProgsX86_64.encapsAvx2),
   ("vg_mlkem768_encaps_h_avx2", Cosim.ProgsX86_64.encapsHAvx2),
   ("vg_mlkem768_encaps_avx", Cosim.ProgsX86_64.encapsAvx),
   ("vg_mlkem768_encaps_h_avx", Cosim.ProgsX86_64.encapsHAvx),
   ("vg_mlkem768_encaps", Cosim.ProgsX86_64.encapsBase),
   ("vg_mlkem768_encaps_h", Cosim.ProgsX86_64.encapsHBase),
   ("vg_ecdh_p256_ifma", Cosim.ProgsX86_64.ecdhP256Ifma)]

/-- VG's code that `AvxIfma` re-encodes, printed so `admin/vg-bytes` checks it
is VG's text. rind states no leakage axiom of it (`AvxIfma` proves the
re-encoding from VG's theorem), so `vg-print bindings` does not read it. -/
def avxIfmaSources : List (String × Prog X86_64.isa) :=
  [("vg_x25519_exchange_ifma", Cosim.ProgsX86_64.exchangeIfma),
   ("vg_ed25519_verify_avx2_ifma", Cosim.ProgsX86_64.verifyAvx2Ifma)]

def vexRoutines : List (String × Prog X86_64.isa) :=
  [("vg_x25519_exchange_ifma", AvxIfma.exchange),
   ("vg_ed25519_verify_avx2_ifma", AvxIfma.verify)]

/-- `{vex}` before `vpmadd52luq` and `vpmadd52huq`. -/
def markVex (l : String) : String :=
  if l.startsWith "vpmadd52luq " || l.startsWith "vpmadd52huq " then "{vex} " ++ l else l

open Lean in
/-- Read the literal `(symbol, Prog constant)` pairs from the same compiled
definition that `printRoutines` uses. Reject computed or anonymous entries. -/
private partial def routineConstants (list : Expr) : Option (List (String × Name)) := do
  let head := list.getAppFn
  if head.isConstOf ``List.nil then return []
  guard (head.isConstOf ``List.cons)
  let #[_, pair, tail] := list.getAppArgs | none
  guard (pair.getAppFn.isConstOf ``Prod.mk)
  let #[_, _, .lit (.strVal symbol), .const prog _] := pair.getAppArgs | none
  return (symbol, prog) :: (← routineConstants tail)

open Lean in
private def printBindings (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let files := modules.map String.toName
  let imports := (`Cosim.PrintMain :: files).map fun m =>
    { module := m, importAll := true : Import }
  let env ← importModules imports.toArray {} (loadExts := false)
  for (arch, name) in [("aarch64", ``aarch64Routines), ("x86_64", ``x86_64Routines)] do
    let some (.defnInfo decl) := env.find? name
      | throw <| IO.userError s!"vg-print: no compiled definition of {name}"
    let some bindings := routineConstants decl.value
      | throw <| IO.userError s!"vg-print: {name} must register literal symbol and Prog pairs"
    for (symbol, prog) in bindings do
      IO.println s!"registration\t{arch}\t{symbol}\t{prog}"
  for (name, info) in env.constants.toList do
    let .axiomInfo decl := info | continue
    let some idx := env.getModuleIdxFor? name | continue
    let file := env.header.moduleNames[idx.toNat]!
    unless files.contains file do continue
    let ty := decl.type
    let error := IO.userError s!"vg-print: {file}'s {name} must assert ConstantTime of a Prog constant"
    unless ty.getAppFn.isConstOf ``VG.ConstantTime do throw error
    let #[_, _, _, .const prog _] := ty.getAppArgs | throw error
    IO.println s!"axiom\t{file}\t{(privateToUserName name).getString!}\t{prog}"

def main (args : List String) : IO UInt32 := do
  if let "bindings" :: modules := args then
    printBindings modules
    return 0
  let ok ← if args == ["aarch64"] then printRoutines AArch64.emitter aarch64Routines
    else if args == ["x86_64"] then printRoutines X86_64.emitter (x86_64Routines ++ avxIfmaSources)
    else if args == ["x86_64-vex"] then printRoutines X86_64.emitter vexRoutines markVex
    else do
      IO.eprintln "usage: vg-print aarch64 | x86_64 | x86_64-vex | bindings <module> ..."
      return 2
  return if ok then 0 else 1
