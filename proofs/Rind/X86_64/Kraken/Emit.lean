module
public import Rind.X86_64.Kraken.Link

/-!
# The text of a routine's machine code

`emit` writes the pieces of the text `RindIsa.layout` encodes, for the shapes
of code bound so far. Nothing rests on it: `walk` checks that the text runs
the routine, and `Text.encode` that it has the layout's bytes.
-/

@[expose] public section
namespace Rind.X86_64.Ground

def Text.size (T : Text) : Nat := T.offset T.length

/-- LLVM's NOPs for `n` bytes of padding, as `padding` encodes them. -/
def nops (n : Nat) : Text :=
  List.replicate (n / 10) (.nop 10) ++ if n % 10 = 0 then [] else [.nop (n % 10)]

/-- One of the source's instructions, whose own jump goes to the label `to`. -/
def emitInstr (to : String) (o : Nat) : Instr → Option Text
  | .align n => some (nops (padLen n o))
  | .jmpAlign n => some (.jmp to 2 :: nops (padLen n (o + 2)) ++ [.label to])
  | i => (i.encode o).map fun bs => [.instr i bs.length]

def emitBlock (at_ : String) : List Instr → Nat → Option Text
  | [], _ => some []
  | i :: is, o => (emitInstr (at_ ++ "j") o i).bind fun t =>
    (emitBlock (at_ ++ "i") is (o + t.size)).map (t ++ ·)

/-- The text of `code` from the offset `o`, with the label `entry` where a
branch enters it: past the padding it starts with. `at_` keeps labels apart. -/
def emit (at_ : String) (entry : List String) : VG.Prog isa → Nat → Option Text
  | .block (.align n :: is), o =>
    let pad := nops (padLen n o)
    (emitBlock at_ is (o + pad.size)).map fun t => pad ++ entry.map .label ++ t
  | .block is, o => (emitBlock at_ is o).map fun t => entry.map .label ++ t
  -- A loop entered past its head, whose tail and test it shares.
  | .seq (.block enter) (.ite c (.loop (.seq (.block body) (.block enter')) c') (.block [])), o =>
    if enter = enter' ∧ c = c' then
      let head := at_ ++ "h"
      let tail := at_ ++ "t"
      [2, 5].findSome? fun jm =>
        (emit (at_ ++ "b") [head] (.block body) (o + jm)).bind fun b =>
        let q := o + jm + b.size
        (emit (at_ ++ "e") [tail] (.block enter) q).bind fun e =>
        (jcc c (q + e.size) (o + jm + Rind.X86_64.entry (.block body) (o + jm))).bind fun back =>
          if (Rind.X86_64.jmp o (q + Rind.X86_64.entry (.block enter) q)).length = jm then
            some (entry.map .label ++ .jmp tail jm :: b ++ e ++ [.jcc c head back.length])
          else none
    else none
  -- A loop that tests a register against zero at entry and at its tail
  -- shares one test, before the loop.
  | .seq (.block [.vg (.alu .cmp r (.imm ⟨⟨0, _⟩⟩))]) (.ite (.vg .e) (.block [])
      (.loop (.seq body (.block [.vg (.alu .cmp r' (.imm ⟨⟨0, _⟩⟩))])) (.vg .ne))), o =>
    if r = r' then
      let head := at_ ++ "h"
      let exit := at_ ++ "x"
      (emitBlock at_ [.vg (.alu .cmp r (.imm 0))] o).bind fun test =>
      let p := o + test.size
      [2, 6].findSome? fun jc => (emit (at_ ++ "b") [] body (p + jc)).bind fun b =>
        let q := p + jc + b.size
        let back := (Rind.X86_64.jmp q o).length
        if (jcc (.vg .e) p (q + back)).map List.length = some jc then
          some (entry.map .label ++ .label head :: test ++ .jcc (.vg .e) exit jc :: b ++
            [.jmp head back, .label exit])
        else none
    else none
  | .seq a b, o => (emit (at_ ++ "0") entry a o).bind fun ta =>
    (emit (at_ ++ "1") [] b (o + ta.size)).map (ta ++ ·)
  | .loop body c, o =>
    let head := at_ ++ "h"
    (emit (at_ ++ "b") (entry ++ [head]) body o).bind fun b =>
      (jcc c (o + b.size) (o + Rind.X86_64.entry body o)).map fun j => b ++ [.jcc c head j.length]
  | .ite c (.block []) e, o =>
    let exit := at_ ++ "x"
    [2, 6].findSome? fun jc => (emit (at_ ++ "e") [] e (o + jc)).bind fun t =>
      if (jcc c o (o + jc + t.size)).map List.length = some jc then
        some (entry.map .label ++ .jcc c exit jc :: t ++ [.label exit])
      else none
  -- Either straight into `t`, or through `a`, which may skip it.
  | .ite c t (.seq a (.ite d (.block []) t')), o =>
    if t = t' then
      let yes := at_ ++ "y"
      let exit := at_ ++ "x"
      [(2, 2), (2, 6), (6, 2), (6, 6)].findSome? fun (jc, jd) =>
        (emit (at_ ++ "e") [] a (o + jc)).bind fun first =>
        let p := o + jc + first.size
        (emit (at_ ++ "t") [yes] t (p + jd)).bind fun shared =>
          if (jcc c o (p + jd + Rind.X86_64.entry t (p + jd))).map List.length = some jc ∧
              (jcc d p (p + jd + shared.size)).map List.length = some jd then
            some (entry.map .label ++ .jcc c yes jc :: first ++ .jcc d exit jd :: shared ++ [.label exit])
          else none
    else none
  | .ite c t e, o =>
    let yes := at_ ++ "y"
    let exit := at_ ++ "x"
    [(2, 2), (2, 5), (6, 2), (6, 5)].findSome? fun (jc, jm) =>
      (emit (at_ ++ "e") [] e (o + jc)).bind fun other =>
      let p := o + jc + other.size
      (emit (at_ ++ "t") [yes] t (p + jm)).bind fun taken =>
        if (jcc c o (p + jm + Rind.X86_64.entry t (p + jm))).map List.length = some jc ∧
            (Rind.X86_64.jmp p (p + jm + taken.size)).length = jm then
          some (entry.map .label ++ .jcc c yes jc :: other ++ .jmp exit jm :: taken ++ [.label exit])
        else none
  | .call name _, _ => some (entry.map .label ++ [.call name 5])
  | _, _ => none

/-- The text of a whole routine, up to its return. A shape `emit` lacks has
none, and an empty text does not pass `Text.runs`. -/
def text (code : VG.Prog isa) : Text := (emit "" [] code 0).getD []

/-- The text of each function `code` calls, or its callees do. The labels of
each start with its name, which keeps them apart in one program. -/
def library (code : VG.Prog isa) : Library :=
  code.calls.foldl (init := []) fun lib (name, body) =>
    if (lib.lookup name).isSome then lib else lib ++ [(name, (emit (name ++ "/") [] body 0).getD [])]

/-- The bytes RindIsa gives a piece at the offset `o`. -/
def Piece.encode (T : Text) (o : Nat) : Piece → Option (List Nat)
  | .instr i _ => i.encode o
  | .jcc c to _ => (T.find to).bind fun q => Rind.X86_64.jcc c o (T.offset q.1)
  | .jmp to _ => (T.find to).map fun q => Rind.X86_64.jmp o (T.offset q.1)
  | .nop n => some (Rind.X86_64.nop n)
  | .label _ => some []
  -- `E8 cd`, whose displacement the linker fills.
  | .call .. => some [0xE8, 0, 0, 0, 0]

/-- The text's bytes before the linker fills its displacements, if each piece
has the size it claims. -/
def Text.encode (T : Text) : Option (List Nat) := go T 0
where
  go : Text → Nat → Option (List Nat)
  | [], _ => some []
  | p :: r, o => (p.encode T o).bind fun bs =>
    if bs.length = p.size then (go r (o + p.size)).map (bs ++ ·) else none

end Rind.X86_64.Ground
