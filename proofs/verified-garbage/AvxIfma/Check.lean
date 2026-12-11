import VerifiedGarbage.TCB.X86_64.Isa
import AvxIfma.Plan

/-!
# The checker that pairs VG's code with its re-encoding

`chkCode c A c'` walks VG's code `c` and the code rind runs, `c'`, together,
and tracks, in `A` (`Abs`), what each vector register of `c'`'s machine, and
each 32-byte slot of the frame `c'` adds around the ladder's loop, holds of
`c`'s: a vector register of `c`'s (`Val.reg`). Each
instruction of `c` either has its counterpart in `c'` (`step`), which
computes the same from the counterpart's registers, or is one of the
vector-only instructions `c` runs alone (`vgOnly`), such as the wipe of
`zmm16`–`zmm31`; `c'` may add its own saves and restores between them
(`vexOnly`). `AvxIfma.Sim` proves that a run of `c` gives a run of `c'`
that ends with the same registers, flags, and memory, but for the vector
registers and the bytes of the released frame no instruction has written
since, whose leakage is `c`'s with the addresses of the slots `c'` adds.

The checker is computable: `AvxIfma.Sim` evaluates it on the routines by
`decide`.
-/

namespace AvxIfma

open VG VG.X86_64

/-- The index of `xmm i`. -/
def xidx : XReg → Nat
  | .xmm0 => 0 | .xmm1 => 1 | .xmm2 => 2 | .xmm3 => 3
  | .xmm4 => 4 | .xmm5 => 5 | .xmm6 => 6 | .xmm7 => 7
  | .xmm8 => 8 | .xmm9 => 9 | .xmm10 => 10 | .xmm11 => 11
  | .xmm12 => 12 | .xmm13 => 13 | .xmm14 => 14 | .xmm15 => 15

/-- What a location of the re-encoded code's machine holds of the original's
state: the 256 bits of one of its vector registers. -/
inductive Val
  | reg (r : VReg)
  deriving DecidableEq, Repr

/-- Where the two runs are: before the ladder's loop, where the re-encoded
code has not yet added its frame (whose memory the original does not touch),
inside the frame, or after it, where the two machines agree on everything
but the vector registers and the bytes of the released frame that no
instruction has written since (`Abs.dlen`). -/
inductive Mode
  | pre
  | frame
  | post
  deriving DecidableEq, Repr

/-- What each `ymm` register of the re-encoded code's machine holds, by
`xidx`, and each 32-byte slot of its frame (in `Mode.frame`, `planFrame / 32`
of them; none otherwise). After the frame (`Mode.post`), the machines'
memory may differ in the `dlen` bytes from the frame's base, which hold what
the re-encoded code saved there, and the stack pointer is `top` bytes above
that base, with `dlen ≤ top`: so a call's return address and a frame below
the stack pointer land outside those bytes, or overwrite them. -/
structure Abs where
  mode : Mode
  regs : List (Option Val)
  slots : List (Option Val)
  dlen : Nat := 0
  top : Nat := 0
  deriving DecidableEq, Repr

namespace Abs

def reg (A : Abs) (p : XReg) : Option Val := A.regs.getD (xidx p) none

def slot (A : Abs) (k : Nat) : Option Val := A.slots.getD k none

/-- Forget every location holding `r`, which the original writes. -/
def kill (A : Abs) (r : VReg) : Abs :=
  { A with
    regs := A.regs.map fun v => if v = some (.reg r) then none else v
    slots := A.slots.map fun v => if v = some (.reg r) then none else v }

def setReg (A : Abs) (p : XReg) (v : Option Val) : Abs := { A with regs := A.regs.set (xidx p) v }

def setSlot (A : Abs) (k : Nat) (v : Option Val) : Abs := { A with slots := A.slots.set k v }

/-- The start: each `ymm` register holds the original's. -/
def init : Abs :=
  { mode := .pre, regs := (List.range 16).map fun i => some (.reg (.lo (xr i))), slots := [] }

/-- `A` knows at least what `B` knows. -/
def le (A B : Abs) : Bool :=
  A.mode == B.mode && A.dlen == B.dlen && A.top == B.top && A.regs.length == B.regs.length &&
    A.slots.length == B.slots.length &&
    (List.zip A.regs B.regs).all (fun (a, b) => b.isNone || a == b) &&
    (List.zip A.slots B.slots).all (fun (a, b) => b.isNone || a == b)

/-- What both know. -/
def meet (A B : Abs) : Abs :=
  { A with
    regs := List.zipWith (fun a b => if a = b then a else none) A.regs B.regs
    slots := List.zipWith (fun a b => if a = b then a else none) A.slots B.slots }

end Abs

/-! ## Vector instructions on registers alone -/

/-- What a vector instruction that reads only registers computes, as a
function of its sources' 256 bits (`evFull`). -/
inductive VK
  | bin (op : XBinOp)
  | shift (op : XShiftOp) (n : BitVec 8)
  | madd (hi : Bool)
  | blendd (n : BitVec 8)
  | bcastq
  | perm2 (n : BitVec 8)
  | permd
  | permq (o : BitVec 8)
  | movq
  deriving DecidableEq

/-- A vector instruction that reads only registers and writes only `d`: its
vector sources, its general-purpose sources, what it computes of them, and
its length, whose 128-bit form zeroes bits 255:128. -/
structure VI where
  d : VReg
  srcs : List VReg
  gs : List Reg
  k : VK
  len : VLen
  deriving DecidableEq

def evFull : VK → List (BitVec 256) → List (BitVec 64) → BitVec 256
  | .bin op, [a, b], _ => lanes256 op.eval a b
  | .shift op n, [a], _ => lanes256 (fun x _ => op.eval x n) a a
  | .madd hi, [d, a, b], _ =>
    madd52 hi (lane256 d 1) (lane256 a 1) (lane256 b 1) ++
      madd52 hi (lane256 d 0) (lane256 a 0) (lane256 b 0)
  | .blendd n, [a, b], _ =>
    blendDwords (lane256 a 1) (lane256 b 1) (n.extractLsb' 4 4) ++
      blendDwords (lane256 a 0) (lane256 b 0) (n.extractLsb' 0 4)
  | .bcastq, [a], _ => (qword256 a 0 ++ qword256 a 0) ++ (qword256 a 0 ++ qword256 a 0)
  | .perm2 n, [a, b], _ => perm2Lanes (lane256 a) (lane256 b) n 1 ++ perm2Lanes (lane256 a) (lane256 b) n 0
  | .permd, [i, r], _ => permDwords i r
  | .permq o, [r], _ => permQwords r o
  | .movq, _, [g] => (0 : BitVec 192) ++ g
  | _, _, _ => 0

def ev (k : VK) (len : VLen) (vs : List (BitVec 256)) (gs : List (BitVec 64)) : BitVec 256 :=
  match len with
  | .l256 => evFull k vs gs
  | .l128 => (0 : BitVec 128) ++ (evFull k vs gs).extractLsb' 0 128

def vinfo : Instr → Option VI
  | .vop (.vbin op len d a b) => some ⟨.lo d, [.lo a, .lo b], [], .bin op.sse, len⟩
  | .vop (.vshift op len d a n) => some ⟨.lo d, [.lo a], [], .shift op n, len⟩
  | .vop (.vpmadd52luq len d a b) => some ⟨.lo d, [.lo d, .lo a, .lo b], [], .madd false, len⟩
  | .vop (.vpmadd52huq len d a b) => some ⟨.lo d, [.lo d, .lo a, .lo b], [], .madd true, len⟩
  | .vop (.vpblendd len d a b n) => some ⟨.lo d, [.lo a, .lo b], [], .blendd n, len⟩
  | .vop (.vpbroadcastq len d a) => some ⟨.lo d, [.lo a], [], .bcastq, len⟩
  | .vop (.vperm2i128 d a b n) => some ⟨.lo d, [.lo a, .lo b], [], .perm2 n, .l256⟩
  | .vop (.vpermd d i r) => some ⟨.lo d, [.lo i, .lo r], [], .permd, .l256⟩
  | .vop (.vpermq d r o) => some ⟨.lo d, [.lo r], [], .permq o, .l256⟩
  | .vop (.vmovq d r) => some ⟨.lo d, [], [r], .movq, .l128⟩
  | .eop (.bin op d a b) => some ⟨d, [a, b], [], .bin op.sse, .l256⟩
  | .eop (.shift op d a n) => some ⟨d, [a], [], .shift op.sse n, .l256⟩
  | .eop (.vpmadd52 hi d a b) => some ⟨d, [d, a, b], [], .madd hi, .l256⟩
  | _ => none

/-! ## General-purpose instructions -/

def srcRegs : Src → List Reg
  | .reg r => [r]
  | .imm _ => []
  | .mem m => m.base :: m.index.toList

def memRegs (m : MemOp) : List Reg := m.base :: m.index.toList

/-- The general-purpose instructions the checker pairs with themselves: the
registers each reads (or addresses memory with), and those it writes. -/
def sinfo : Instr → Option (List Reg × List Reg)
  | .mov d src => some (srcRegs src, [d])
  | .store m r => some (r :: memRegs m, [])
  | .alu _ d src => some (d :: srcRegs src, [d])
  | .mov32 d src => some (srcRegs src, [d])
  | .alu32 _ d src => some (d :: srcRegs src, [d])
  | .movzx8 d m => some (memRegs m, [d])
  | .store8 m r => some (r :: memRegs m, [])
  | .shift _ d _ => some ([d], [d])
  | .movImm64 d _ => some ([], [d])
  | .mul r => some ([r, .rax], [.rax, .rdx])
  | .imul3 d r _ => some ([r], [d])
  | .mulx hi lo src => some (.rdx :: srcRegs src, [hi, lo])
  | .adcx d src => some (d :: srcRegs src, [d])
  | .adox d src => some (d :: srcRegs src, [d])
  | .cmov _ d src => some (d :: srcRegs src, [d])
  | _ => none

/-! ## The steps -/

/-- The slot `[rsp + off]` of the frame names, if `m` is one. -/
def slotOf (m : MemOp) : Option Nat :=
  if m.base = .rsp ∧ m.index = none ∧ 0 ≤ m.disp ∧ m.disp.toNat % 32 = 0 ∧
      m.disp.toNat / 32 < planFrame / 32 then some (m.disp.toNat / 32)
  else none

/-- The registers the re-encoded instruction reads in place of the
original's `srcs` hold them. -/
def srcsHeld (A : Abs) : List VReg → List VReg → Bool
  | [], [] => true
  | r :: rs, .lo p :: ps => A.reg p == some (.reg r) && srcsHeld A rs ps
  | _, _ => false

/-- `pxor` of a register with itself: zero, whatever it holds. -/
def zeroIdiom (vi : VI) : Bool :=
  vi.k == .bin .pxor && match vi.srcs with | [a, b] => a == b | _ => false

/-- The registers `rs` are not `rsp`, where the stack pointers differ. -/
def noRsp (A : Abs) (rs : List Reg) : Bool := A.mode != .frame || !rs.contains .rsp

/-- A vector instruction on registers and its counterpart, which computes
the same from registers holding its sources (or zero, from any). -/
def stepVec (A : Abs) (i j : Instr) : Option Abs :=
  match vinfo i, vinfo j with
  | some vi, some vj =>
    match vj.d with
    | .lo p =>
      if vi.k == vj.k && vi.len == vj.len && vi.gs == vj.gs && noRsp A vi.gs &&
          ((zeroIdiom vi && zeroIdiom vj) || srcsHeld A vi.srcs vj.srcs) then
        some ((A.kill vi.d).setReg p (some (.reg vi.d)))
      else none
    | .hi _ => none
  | _, _ => none

/-- A vector instruction that moves data to or from memory or a
general-purpose register, and its counterpart. -/
def stepMem (A : Abs) : Instr → Instr → Option Abs
  | .vmovdquLoad .l256 d m, .vmovdquLoad .l256 p m' =>
    if m == m' && noRsp A (memRegs m) then some ((A.kill (.lo d)).setReg p (some (.reg (.lo d))))
    else none
  | .vmovdquStore .l256 m r, .vmovdquStore .l256 m' p =>
    if m == m' && noRsp A (memRegs m) && A.reg p == some (.reg (.lo r)) then some A else none
  | .movdquStore m r, .movdquStore m' p =>
    if m == m' && noRsp A (memRegs m) && A.reg p == some (.reg (.lo r)) then some A else none
  | .movqR d r, .movqR d' p =>
    if d == d' && d != .rsp && A.reg p == some (.reg (.lo r)) then some A else none
  | .xop (.movq d g), .xop (.movq d' g') =>
    if d == d' && g == g' && noRsp A [g] then
      some ((A.kill (.lo d)).setReg d
        (if A.reg d == some (.reg (.lo d)) then some (.reg (.lo d)) else none))
    else none
  | .vop .vzeroupper, .vop .vzeroupper =>
    -- Bits 255:128 of `ymm0`–`ymm15` are zeroed on both machines: a
    -- register holding one of them still does, and one holding
    -- one of `ymm16`–`ymm31` no longer does; a slot holding one of
    -- `ymm0`–`ymm15` no longer does.
    some { A with
      regs := A.regs.map fun v => match v with
        | some (.reg (.lo r)) => some (.reg (.lo r))
        | _ => none
      slots := A.slots.map fun v => match v with
        | some (.reg (.lo _)) => none
        | v => v }
  | _, _ => none

/-- A general-purpose instruction, and itself. -/
def stepScalar (A : Abs) (i j : Instr) : Option Abs :=
  match sinfo i with
  | some (rd, wr) => if i == j && noRsp A rd && !wr.contains .rsp then some A else none
  | none => none

/-- The original's instruction `i` and its counterpart `j`. -/
def step (A : Abs) (i j : Instr) : Option Abs :=
  (stepVec A i j).orElse fun _ => (stepMem A i j).orElse fun _ => stepScalar A i j

/-- An instruction of the re-encoded code alone: a save to a slot of the
frame, or a restore from one. -/
def vexOnly (A : Abs) : Instr → Option Abs
  | .vmovdquStore .l256 m p =>
    match A.mode, slotOf m with
    | .frame, some k => some (A.setSlot k (A.reg p))
    | _, _ => none
  | .vmovdquLoad .l256 p m =>
    match A.mode, slotOf m with
    | .frame, some k => some (A.setReg p (A.slot k))
    | _, _ => none
  | _ => none

/-- A vector instruction of the original alone, which writes only one
register: its old value is forgotten. -/
def vgOnly (A : Abs) (i : Instr) : Option Abs :=
  match i with
  | .e5op (.bin _ d _ _) => some (A.kill d)
  | _ => match vinfo i with
    | some vi => if vi.gs.isEmpty then some (A.kill vi.d) else none
    | none => none

/-- A block of the original and its counterpart: `fuel` their lengths' sum. -/
def chkBlock : Nat → Abs → List Instr → List Instr → Option Abs
  | _, A, [], [] => some A
  | 0, _, _, _ => none
  | n + 1, A, i :: is, j :: js =>
    match step A i j with
    | some A' => chkBlock n A' is js
    | none =>
      match vexOnly A j with
      | some A' => chkBlock n A' (i :: is) js
      | none =>
        match vgOnly A i with
        | some A' => chkBlock n A' is (j :: js)
        | none => none
  | n + 1, A, [], j :: js => (vexOnly A j).bind fun A' => chkBlock n A' [] js
  | n + 1, A, i :: is, [] => (vgOnly A i).bind fun A' => chkBlock n A' is []

/-- An invariant of a loop whose body `f` checks: from `A`, what is known
both before and after each run of it, found in at most `n` rounds. -/
def loopFix (f : Abs → Option Abs) : Nat → Abs → Option Abs
  | 0, _ => none
  | n + 1, I => (f I).bind fun O => if O.le I then some I else loopFix f n (I.meet O)

/-- In the frame: its slots, none known yet. -/
def Abs.enter (A : Abs) : Abs := { A with mode := .frame, slots := List.replicate (planFrame / 32) none }

/-- After the frame: the machines may differ in all of its bytes, just below
the stack pointer. -/
def Abs.leave (A : Abs) : Abs := { A with mode := .post, slots := [], dlen := planFrame, top := planFrame }

/-- In a function called after the frame: the call's return address, at the
8 bytes below the stack pointer, is the same on both. -/
def Abs.callee (A : Abs) : Abs := { A with top := A.top - 8, dlen := min A.dlen (A.top - 8) }

/-- In a frame of `n` bytes pushed after the frame. -/
def Abs.down (A : Abs) (n : Nat) : Abs := { A with top := A.top - n }

/-- The bytes a frame's push `i` moves the stack pointer down by, if it is
an `alloc`; the checker accepts no other after the frame. -/
def allocLen : Instr → Nat
  | .alloc n => n
  | _ => 0

/-- Whether `c'`, from a state `A` describes, does what `c` does, and if so
what is known after both. -/
def chkCode : Prog isa → Abs → Prog isa → Option Abs
  | .block is, A, .block js => chkBlock (is.length + js.length) A is js
  | .seq a b, A, .seq a' b' => (chkCode a A a').bind fun A₁ => chkCode b A₁ b'
  | .loop b c, A, .loop b' c' =>
    if c = c' then
      (loopFix (fun I => chkCode b I b') 4 A).bind fun I =>
        if A.le I then chkCode b I b' else none
    else none
  | .loop b c, A, .frame i body j =>
    match body with
    | .loop b' c' =>
      if A.mode = .pre ∧ i = .alloc planFrame ∧ j = .free planFrame ∧ c = c' then
        (loopFix (fun I => chkCode b I b') 4 A.enter).bind fun I =>
          if A.enter.le I then
            (chkCode b I b').bind fun O => if O.mode = .frame then some O.leave else none
          else none
      else none
    | _ => none
  | .call n b, A, .call n' b' =>
    if A.mode = .post ∧ 8 ≤ A.top ∧ n = n' then
      (chkCode b A.callee b').bind fun A' =>
        if A'.mode = .post ∧ A'.top = A.top - 8 then some { A' with top := A.top } else none
    else none
  | .frame i b j, A, .frame i' b' j' =>
    match i, j with
    | .alloc n, .free m =>
      if A.mode = .post ∧ i' = .alloc n ∧ j' = .free m ∧ A.dlen + n ≤ A.top then
        (chkCode b (A.down n) b').bind fun A' =>
          if A'.mode = .post ∧ A'.top = A.top - n then some { A' with top := A.top } else none
      else none
    | _, _ => none
  | _, _, _ => none

end AvxIfma
