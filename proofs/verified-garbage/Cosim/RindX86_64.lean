import Cosim.X86_64
import RindIsa.Proven
import RindIsa.Rust

/-!
# Cosimulating rind's extension of VG's x86_64 model

Each distinct instruction and branch of the x86_64 functions, parts of functions and inline
blocks in `RindIsa/Proven.lean` and `RindIsa/Rust.lean`, as its machine code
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
def parts {I C : Type} : VG.Code I C → List I × List C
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

/-- Only these bytes of a contiguous store need a fresh snapshot. -/
private def storeSpan : Rind.X86_64.Instr → Option (MemOp × Nat)
  | .storeImm m _ | .orMem m _ | .notMem m | .vstoreQ _ m _ => some (m, 8)
  | .movdqaStore m _ | .vmovdqaStore .l128 m _ => some (m, 16)
  | .vmovdqaStore .l256 m _ => some (m, 32)
  | .vmovdStore m _ => some (m, 4)
  | .vpextrw m .. => some (m, 2)
  | .pextrb m .. => some (m, 1)
  | .vmovdqu8Store m _ => some (m, 64)
  | _ => none

private theorem storeSpan_preserves {i : Rind.X86_64.Instr} {s t : Rind.X86_64.State}
    {m : MemOp} {n : Nat} (hs : storeSpan i = some (m, n)) (hr : Rind.X86_64.exec i s = some t)
    (x : Addr) (outside : ¬ (x - s.vg.ea m).toNat < n) : t.vg.mem x = s.vg.mem x := by
  unfold storeSpan at hs
  split at hs <;> cases hs
  all_goals
    simp only [Rind.X86_64.exec, exec, State.store64, State.store32, State.store16, State.store8,
      State.store128, State.store256, State.store512, Option.map] at hr
    repeat' split at hr
    all_goals cases hr
    all_goals rename_i hstore
    all_goals split at hstore <;> cases hstore
    all_goals simp only [arithFlags, State.setFlags, Mem.writeW, Mem.write, Nat.reduceDiv, ite_eq_right outside]

/-- The index of an EVEX register in `Img.zmm`. -/
private def vIdx : VReg → Nat
  | .lo r => r.idx
  | .hi r => 16 + r.idx

private def equalLanes (img : Img) (a b : VReg) : Gen Img := do
  -- Independent sources almost never share a quadword. Copy a random
  -- subset of `a`'s four into `b`, so cases set and clear each mask bit.
  let same ← below 16
  let x := img.zmm[vIdx a]!
  let y := img.zmm[vIdx b]!
  let z := (List.range 4).foldl (init := y) fun v j =>
    let q := BitVec.ofNat 512 (2 ^ 64 - 1) <<< (64 * j)
    if same.testBit j then v &&& ~~~q ||| x &&& q else v
  return { img with zmm := img.zmm.set! (vIdx b) z }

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
  | .storeImm m _ | .orMem m _
  | .movdMem _ m | .sub8Mem _ m | .mulMem m | .notMem m | .vload _ _ m | .vstoreQ _ m _
  | .vpbroadcastdLoad _ m | .vpermqLoad _ m _
  | .cmpByteZero m | .lea _ m | .leaRsp m | .vpshufdLoad _ m _ | .imulMem _ m | .mulxD32 _ _ m | .pinsrb _ m _
  | .vmovdStore m _ | .vpextrw m _ _
  | .pextrb m _ _ | .vmovdqu8Store m _ | .prefetcht0 m | .zbinLoad _ _ _ m | .vmovdqu8Load _ m
  | .vmovdqu8LoadZ _ _ m | .vmovdqu8StoreK m _ _ | .vmovdquLoadD32 _ m =>
    img ← placeMem img m offset
  | .movdqaLoad _ m | .movdqaStore m _ | .xload _ _ (.op m) | .vmovdqaLoad .l128 _ (.op m)
  | .vmovdqaStore .l128 m _ => img ← placeMem img m offset 16
  | .vmovdqaLoad .l256 _ (.op m) | .vmovdqaStore .l256 m _ => img ← placeMem img m offset 32
  | .vpcmpqEq _ a b =>
    img ← equalLanes img a b
  | .vpcmpeqq _ a b => img ← equalLanes img (.lo a) (.lo b)
  | _ => pure ()
  let g := img.state
  let g := match i.sym with
    | some m => { g with syms := fun _ => BitVec.ofNat 64 symTarget - BitVec.ofInt 64 m.disp }
    | none => g
  let sp := (g.gpr .rsp).toNat
  let s : Rind.X86_64.State :=
    ⟨{ g with wr := ⟨g.gpr .rsp, windowBase + windowLen - sp⟩ :: g.wr }, 0, fun k => img.k[k.idx]!⟩
  let some s' := Rind.X86_64.exec i s | return none
  let (out, mask) := ofState img g s'.vg (storeSpan i)
  let k := #[img.k[0]!] ++ #[.k1, .k2, .k3, .k4, .k5, .k6, .k7].map s'.k
  return some (img, { out with k }, mask ||| 16)

/-- The machine code of `i` at `insnAddr`: a RIP-relative operand of aws-lc's
code with its displacement, its last four bytes, the distance from its end
to `symTarget`; `rip` with its `disp32` past the jump and padding, then any immediate after it,
then `jmp rel32` over the static's words, so it reads them. -/
def code (i : Rind.X86_64.Instr) : Option ByteArray :=
  (i.encode 0).map fun bs =>
    let bs : List Nat := match i, i.sym with
      | .rip op _ ws, _ =>
        let tbl := ws.flatMap fun (w : BitVec 64) => Enc.le 8 w.toNat
        -- Align the inline constant for MOVDQA and VMOVDQA64 of a `ymm`.
        let pad := Rind.X86_64.padLen 32 (insnAddr + bs.length + 5)
        bs.take (bs.length - 4 - op.tail) ++ [5 + pad, 0, 0, 0] ++ bs.drop (bs.length - op.tail) ++
          [0xE9] ++ Enc.le 4 (pad + tbl.length) ++ List.replicate pad 0 ++ tbl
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
  | .vg j | .ps j =>
    let some (img, o, mask) ← insnCase j img offset | return none
    return some (img, { o with k := img.k }, mask ||| 16)
  | _ => extCase i img offset

/-- The RindIsa functions and blocks used by both cosimulation and the Kraken check. -/
def programs : List (VG.Prog Rind.X86_64.isa) :=
  Rind.X86_64.proven.map (·.prog) ++ Rind.X86_64.provenBlocks.map (·.2) ++
    Rind.X86_64.rewrites.map (·.original) ++ Rind.X86_64.provenParts.map (·.2.2) ++
    Rind.X86_64.ChaCha20Ssse3.pieces ++
    [Rind.Rust.x86Copy, Rind.Rust.x86Message]

/-- Emit each block separately so only one instruction's cases need
to fit in memory. -/
def blocks (n : Nat) : List (Gen (Except String (List (Block × List String)))) := Id.run do
  let (is, cs) := programs.foldl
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
  -- Layout emits the unconditional back edge, so it is absent from the conditions.
  -- Jump over an exit stub first, then take the same short backward displacement
  -- as the compare loop. The stub joins the runner's usual taken path.
  -- All current loop back edges fit in rel8, so only the two-byte jmp is exercised.
  out := out.push do
    let stub := Rind.X86_64.jmp (insnAddr + 2) targetAddr
    let bs := Rind.X86_64.jmp insnAddr (insnAddr + 32) ++ stub ++
      List.replicate (30 - stub.length) 0xCC ++ Rind.X86_64.jmp (insnAddr + 32) (insnAddr + 2)
    let img ← randomImg
    return .ok [({
      text := "jmp rel8 (backward)", kind := .branch,
      code := ⟨(bs.map (·.toUInt8)).toArray⟩, cases := #[caseBytes img img true 15] }, [])]
  return out.toList

end Cosim.RindX86_64
