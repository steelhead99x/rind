import Cosim.X86_64
import RindIsa.Proven

/-!
# Cosimulating rind's extension of VG's x86_64 model

Each distinct instruction and branch of the x86_64 functions and inline
blocks in `RindIsa/Proven.lean`, as its machine code
(`Instr.encode`), run in the model from random and directed states and on the CPU from
the same ones, as `Cosim/X86_64.lean` runs VG's: VG's own instructions
through its cases, the others through `extCase`. A RIP-relative operand,
whose displacement the linker fills, points at `symTarget` in both: its
displacement in the machine code, and its static's address in the model.
The padding (`align`, `jmpAlign`), which runs as no instructions, is not
cosimulated: `admin/prove lean` checks its bytes.
-/

namespace Cosim.RindX86_64

open VG VG.X86_64 Cosim.X86_64

/-- The straight-line instructions and branch conditions of `c`. -/
def parts : VG.Code Rind.X86_64.Instr Rind.X86_64.Cond → List Rind.X86_64.Instr × List Rind.X86_64.Cond
  | .block is => (is, [])
  | .seq a b | .icall _ _ a b =>
    let (i, c) := parts a
    let (j, d) := parts b
    (i ++ j, c ++ d)
  | .ite c a b =>
    let (i, d) := parts a
    let (j, e) := parts b
    (i ++ j, c :: d ++ e)
  | .loop b c => let (i, d) := parts b; (i, c :: d)
  | .call _ b => parts b
  | .frame i b j => let (is, c) := parts b; (i :: is ++ [j], c)

/-- Where a RIP-relative operand points in every case: in the window,
32-byte aligned for `vmovdqa`. An instruction's machine code is the same
in all its cases, so its static is at the same address in each. -/
def symTarget : Nat := windowBase + 256

/-- One of rind's own instructions. The stack's claimed region runs from
`rsp` to the window's end, and `lo` is 0. Bit 4 compares opmasks. -/
def extCase (i : Rind.X86_64.Instr) (img : Img) (offset : Option Nat) :
    Gen (Option (Img × Img × Nat)) := do
  let mut img := img
  match i with
  | .push _ => img := img.setReg .rsp (← stackPointer offset 8 true)
  | .pop _ => img := img.setReg .rsp (← stackPointer offset 8 false)
  | .aluRsp .add _ => img := img.setReg .rsp (windowBase + 8 * (← below 4))
  | .movRsp r => img := img.setReg r (windowBase + windowLen - 8 * (← below 4))
  | .notMem m | .vload _ _ m | .vstoreQ _ m _
  | .vpbroadcastdLoad _ m | .vpermqLoad _ m _
  | .lea _ m | .leaRsp m | .vpshufdLoad _ m _ | .imulMem _ m | .mulxD32 _ _ m | .pinsrb _ m _
  | .vmovdStore m _ | .vpextrw m _ _
  | .pextrb m _ _ | .vmovdqu8Store m _ | .prefetcht0 m | .zbinLoad _ _ _ m | .vmovdqu8Load _ m
  | .vmovdqu8LoadZ _ _ m | .vmovdqu8StoreK m _ _ =>
    img ← placeMem img m offset
  | .movdqaLoad _ m | .movdqaStore m _ | .xload _ _ (.op m) | .vmovdqaLoad .l128 _ (.op m)
  | .vmovdqaStore .l128 m _ => img ← placeMem img m offset 16
  | .vmovdqaLoad .l256 _ (.op m) | .vmovdqaStore .l256 m _ => img ← placeMem img m offset 32
  | _ => pure ()
  let g := img.state
  let g := match i.sym with
    | some m => { g with syms := fun _ => BitVec.ofNat 64 symTarget - BitVec.ofInt 64 m.disp }
    | none => g
  let sp := (g.gpr .rsp).toNat
  let s : Rind.X86_64.State :=
    ⟨{ g with wr := ⟨g.gpr .rsp, windowBase + windowLen - sp⟩ :: g.wr }, 0, fun k => img.k[k.idx]!⟩
  let some s' := Rind.X86_64.exec i s | return none
  let (out, mask) := ofState img g s'.vg
  let k := #[img.k[0]!] ++ #[.k1, .k2, .k3, .k4, .k5, .k6, .k7].map s'.k
  return some (img, { out with k }, mask ||| 16)

/-- The machine code of `i` at `insnAddr`: a RIP-relative operand of aws-lc's
code with its displacement, its last four bytes, the distance from its end
to `symTarget`; `rip` with its `disp32` 2, then any immediate after it,
then `jmp` (`EB cb`) over the static's words, so it reads them. -/
def code (i : Rind.X86_64.Instr) : Option ByteArray :=
  (i.encode 0).map fun bs =>
    let bs : List Nat := match i, i.sym with
      | .rip op _ ws, _ =>
        let tbl := ws.flatMap fun (w : BitVec 64) => Enc.le 8 w.toNat
        bs.take (bs.length - 4 - op.tail) ++ [2, 0, 0, 0] ++ bs.drop (bs.length - op.tail) ++
          [0xEB, tbl.length] ++ tbl
      | _, some _ => bs.take (bs.length - 4) ++ Enc.le 4 (((symTarget : Int) - (insnAddr + bs.length)) % 2 ^ 32).toNat
      | _, none => bs
    ⟨(bs.map (·.toUInt8)).toArray⟩

/-- A branch on `c` to `targetAddr`, `jcc rel32` (`0F 80+cc`). `jrcxz`
reaches only a byte's displacement, so `rcxz` branches by it to a `jmp
rel32` there, past which a `jmp` skips when not taken, and `rcxnz` is the
`jrcxz` past a `jmp rel32` that `layout` lays it out as. -/
def jccOf : Rind.X86_64.Cond → ByteArray
  | .rcxz => ByteArray.mk #[0xE3, 0x02, 0xEB, 0x05, 0xE9] ++ rel32 (insnAddr + 9)
  | .rcxnz => ByteArray.mk #[0xE3, 0x05, 0xE9] ++ rel32 (insnAddr + 7)
  | c => ByteArray.mk #[0x0F, (0x80 + c.cc).toUInt8] ++ rel32 (insnAddr + 6)

/-- A case of a branch on `c`: taken or not, and nothing else changed. -/
def branchOf (c : Rind.X86_64.Cond) : Gen (Option (Img × Bool)) := do
  let img ← randomImg
  return (Rind.X86_64.eval c img.state).map (img, ·)

/-- Rind's model requires VG instructions to preserve opmasks. -/
def attempt (i : Rind.X86_64.Instr) (img : Img) (offset : Option Nat) :
    Gen (Option (Img × Img × Nat)) := do
  match i with
  | .vg j =>
    let some (img, o, mask) ← insnCase j img offset | return none
    return some (img, { o with k := img.k }, mask ||| 16)
  | _ => extCase i img offset

/-- Emit each block separately so only one instruction's cases need
to fit in memory. -/
def blocks (n : Nat) : List (Gen (Except String (List (Block × List String)))) := Id.run do
  let progs := Rind.X86_64.proven.map (·.prog) ++ Rind.X86_64.provenBlocks.map (·.2) ++
    Rind.X86_64.rewrites.map (·.original)
  let (is, cs) := progs.foldl
    (fun (is, cs) p => let (i, c) := parts p; (is ++ i, cs ++ c)) ([], [])
  let mut out : Array (Gen (Except String (List (Block × List String)))) := #[]
  for i in is.eraseDups do
    if let .align _ := i then continue
    if let .jmpAlign _ := i then continue
    out := out.push do
      let text := reprStr i
      let some bytes := code i | return .error s!"{text}: does not encode"
      let some cases ← insnCases n (attempt i)
        | return .error s!"{text}: the model faults in every state tried"
      return .ok [({ text, kind := .insn, code := bytes, cases }, i.requires)]
  for c in cs.eraseDups do
    out := out.push do
      let mut cases := #[]
      for _ in [0:n] do
        let some (img, taken) ← branchOf c | return .error s!"{reprStr c}: the model's condition is undefined"
        cases := cases.push (caseBytes img img taken 15)
      return .ok [({ text := reprStr c, kind := .branch, code := jccOf c, cases }, [])]
  return out.toList

end Cosim.RindX86_64
