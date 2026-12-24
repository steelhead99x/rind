module
public import RindIsa.Proven
public import RindIsa.Rust
public import RindIsa.Hex
@[expose] public section

/-!
# `rind-asm`

Prints the machine code of each function rind proves in its model of the
target its argument names, `aarch64` or `x86_64`, and the statics it reads,
for `admin/prove lean` to compare with rind's build: for each, a line
`function <Rust path>`, then on aarch64 one line `insn <word>` for each
instruction word, in hex, one `reloc <byte offset> <type> <symbol><addend>` for each
relocation, and one `static <symbol> <Rust path> <bytes>` for each static,
the bytes it must begin with, in hex;
on x86_64 one line
`text <offset> <bytes>` for each 16 bytes of its section, in hex, one `reloc <byte offset>
<type> <symbol><addend>` for each relocation, its addend as `llvm-objdump`
prints it (`-0x4`), and the statics as on aarch64, a call's relocation
naming the callee by its Rust path. An `align <Rust path> <bytes>` line
requires that alignment for the static. An `inline <Rust path> <bytes>` line
checks a table prefix supplied through an inline operand. Both targets also print each inline
assembly block as `block <Rust path>` followed by its `text` lines. It fails if an instruction reads a
static the function does not list with its words, or if a call is of other
than a function it proves, by the same program.
-/

/-- Print a function or inline block in 16-byte rows. -/
def printText (bytes : List Nat) : IO Unit := do
  let bs := bytes.toArray
  for i in [0:bs.size:16] do
    let row := bs.extract i (i + 16)
    IO.println s!"text {hex 4 i} {String.join (row.toList.map (hex 2))}"

/-- A relocation's addend as `llvm-objdump -r` prints it after its target:
`+0x6c`, `-0x4`, or nothing for 0. -/
def addend (a : Int) : String :=
  let h := String.ofList (Nat.toDigits 16 a.natAbs)
  if a < 0 then s!"-0x{h}" else if a = 0 then "" else s!"+0x{h}"

/-- The calls in `c`: each callee's name and program. -/
def calls {I C : Type} : VG.Code I C → List (String × VG.Code I C)
  | .seq a b | .ite _ a b => calls a ++ calls b
  | .loop b _ => calls b
  | .call n b => (n, b) :: calls b
  | _ => []

def aarch64 : IO UInt32 := do
  let some words := Rind.AArch64.BnMulMont.code
    | IO.eprintln s!"rind-asm: {Rind.AArch64.BnMulMont.path} does not encode"; return 1
  IO.println s!"function {Rind.AArch64.BnMulMont.path}"
  for w in words do IO.println s!"insn {hex 8 w}"
  for p in Rind.AArch64.proven do
    let some (ws, rs) := Rind.AArch64.function p.prog
      | IO.eprintln s!"rind-asm: {p.path} does not encode"; return 1
    for (n, b) in calls p.prog do
      let some q := Rind.AArch64.proven.find? (·.path == n)
        | IO.eprintln s!"rind-asm: {p.path} calls {n}, which rind does not prove"; return 1
      unless Rind.AArch64.function b == Rind.AArch64.function q.prog do
        IO.eprintln s!"rind-asm: {p.path} calls {n} as a program other than its own"; return 1
    IO.println s!"function {p.path}"
    for w in ws do
      IO.println s!"insn {hex 8 w}"
    for r in rs do
      IO.println s!"reloc {r.off} {r.type} {r.sym}{addend r.addend}"
    for (sym, path, words) in p.statics do
      IO.println s!"static {sym} {path} {leHex 4 words}"
  for (path, prog) in Rind.AArch64.provenBlocks do
    let some (ws, []) := Rind.AArch64.layout prog 0
      | IO.eprintln s!"rind-asm: the block in {path} does not encode without relocations"; return 1
    IO.println s!"block {path}"
    printText (ws.flatMap (VG.X86_64.Enc.le 4))
  return 0

def printFunction (path : String) (bs : List Nat) (rs : List Rind.X86_64.Reloc)
    (tables : List (String × String × List (BitVec 64))) : IO Unit := do
  IO.println s!"function {path}"
  printText bs
  for r in rs do
    IO.println s!"reloc {r.off} {r.type} {r.sym}{addend r.addend}"
  for (sym, table, words) in tables do
    IO.println s!"static {sym} {table} {leHex 8 words}"

open Rind.X86_64.ChaCha20Ssse3 in
def x86_64 : IO UInt32 := do
  let some (text, relocs) := code
    | IO.eprintln s!"rind-asm: {path} does not encode"; return 1
  printFunction path text relocs tables
  for (_, table, _) in tables do
    IO.println s!"align {table} 16"
  for p in Rind.X86_64.proven do
    let some (bs, rs) := Rind.X86_64.function p.prog p.ret p.locals
      | IO.eprintln s!"rind-asm: {p.path} does not encode"; return 1
    for (name, ws) in Rind.X86_64.statics p.prog do
      unless p.statics.any fun (n, _, ws') => n == name && ws' == ws do
        IO.eprintln s!"rind-asm: {p.path} reads {name}, which it does not list with those words"; return 1
    for (n, b) in Rind.X86_64.calls p.prog do
      if p.locals.any (·.name == n) then continue
      let some q := Rind.X86_64.proven.find? (·.path == n)
        | IO.eprintln s!"rind-asm: {p.path} calls {n}, which rind does not prove"; return 1
      if Rind.X86_64.function b q.ret q.locals != Rind.X86_64.function q.prog q.ret q.locals then
        IO.eprintln s!"rind-asm: {p.path} calls {n} as a program other than its own"; return 1
    printFunction p.path bs rs p.statics
    for (name, n) in Rind.X86_64.alignedStatics p.prog do
      for (sym, table, _) in p.statics do
        if sym == name then IO.println s!"align {table} {n}"
  for table in Rind.X86_64.inlineStatics do
    IO.println s!"inline {table.staticPath} {leHex 4 table.words}"
  for (path, prog) in Rind.X86_64.provenBlocks do
    let some (bs, []) := Rind.X86_64.layout prog 0
      | IO.eprintln s!"rind-asm: the block in {path} does not encode without relocations"; return 1
    IO.println s!"block {path}"
    printText bs
  for (path, offset, prog) in Rind.X86_64.provenParts do
    let some (bs, []) := Rind.X86_64.layout prog offset
      | IO.eprintln s!"rind-asm: the part at {path}+{offset} does not encode without relocations"; return 1
    IO.println s!"part {path} {offset} {bs.length}"
    printText bs
  return 0

/-- Original functions for the marked inline blocks, including the RET
that s2n-bignum's HOL Light theorem covers. -/
def originals : IO UInt32 := do
  for p in Rind.X86_64.rewrites do
    let some (bs, []) := Rind.X86_64.function p.original Rind.X86_64.plainRet
      | IO.eprintln s!"rind-asm: {p.blockPath} original does not encode without relocations"; return 1
    IO.println s!"{p.blockPath} {String.join (bs.map (hex 2))}"
  return 0

open Rind.Rust in
/-- Compare the complete sections including RET, the linker inputs and
the exact static read by the RIP-relative instruction. -/
def rust : IO UInt32 := do
  for (name, prog) in [("ct_copy::<32>", armCopy), ("Coeffs::from_message_bits", armMessage)] do
    let some (ws, []) := Rind.AArch64.function prog
      | IO.eprintln s!"rind-asm: aarch64 {name} does not encode without relocations"; return 1
    IO.println (String.join ((ws.flatMap (VG.X86_64.Enc.le 4)).map (hex 2)))
  for (name, prog) in [("ct_copy::<32>", x86Copy), ("Coeffs::from_message_bits", x86Message)] do
    let some (bs, rs) := Rind.X86_64.function prog Rind.X86_64.plainRet
      | IO.eprintln s!"rind-asm: x86_64 {name} does not encode"; return 1
    IO.println (String.join (bs.map (hex 2)))
    for r in rs do
      IO.println s!"reloc {r.off} {r.type} {r.sym} {r.addend}"
    for (name, ws) in Rind.X86_64.statics prog do
      IO.println s!"static {name} {leHex 8 ws}"
  return 0

def main : List String → IO UInt32
  | ["aarch64"] => aarch64
  | ["x86_64"] => x86_64
  | ["rust"] => rust
  | ["drops", arch] => do
    let some (cases, enums) := (if arch == "x86_64" then some (Rind.Drop.x86_64, Rind.Drop.x86_64Enums)
        else if arch == "aarch64" then some (Rind.Drop.aarch64, Rind.Drop.aarch64Enums) else none)
      | IO.eprintln s!"rind-asm: no drop certificate for {arch}"; return 2
    for g in cases do
      IO.println s!"{g.name} {g.size} {g.wipes.str}"
      for es in g.paths do
        IO.println (" " ++ " ".intercalate (es.map Rind.Drop.Effect.str))
    for e in enums do
      IO.println s!"{e.name} {e.size} enum {e.tagOff}/{e.tagWidth}"
      for v in e.variants do
        IO.println s!" variant {v.name} {v.lo}-{v.hi} {v.off}+{v.size} {v.wipes.str}"
      for (lo, hi, es) in e.paths do
        IO.println (s!" {lo}-{hi} " ++ " ".intercalate (es.map Rind.Drop.Effect.str))
    return 0
  | ["originals"] => originals
  | _ => do IO.eprintln "usage: rind-asm aarch64 | x86_64 | rust | drops <arch> | originals"; return 2
