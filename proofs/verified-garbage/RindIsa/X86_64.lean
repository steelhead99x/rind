module
public import VerifiedGarbage.TCB.X86_64.Encode
public import VerifiedGarbage.Impl.Scrub.CodeOnce
@[expose] public section

/-!
# rind's extension of VG's x86_64 model

**Trusted.** VG's model (`VerifiedGarbage/TCB/X86_64/`) covers the
instructions VG's own code uses, and keeps the stack pointer to VG's nested
frames of under a page. aws-lc's Montgomery routines make their own frame:
they push the callee-saved registers, move `rsp` down past their scratch
space by `lea`, a page at a time with a probing load at each, and restore
`rsp` from a saved copy in one `lea`. They also use `neg`, `not`, `dec`, `ja`, a 32-bit `lea`,
aligned `movdqa` to and from memory, `movd` from memory, `imul` of a
memory operand, encodings
of VG's `mov` and `mulx` longer than VG's encoder emits, which aws-lc writes
as bytes, and padding the assembler lays out. aws-lc's Poly1305 also uses
`shrd`. Its SHA-2 routines align the stack with `and`, test the high byte
of a round constant with `cmp`, and rotate a 32-bit word with `shrd` on AVX.
aws-lc's ChaCha20-Poly1305 seal and open also pop the registers they
push, move `rsp` by `sub` and `add`, use `inc`, `cmovg`, the signed and
`jbe` branches, SSE4.1's byte inserts and extracts, `pextrq`, SSE and AVX
operands RIP-relative to a static, legacy SSE instructions with an aligned
memory source, and aligned `vmovdqa` to and from memory. BoringSSL's AES-GCM
routines read `vpshufd`'s source from memory, return with a plain `ret`, and
read their constant tables by RIP-relative addressing (`rip`), which VG's
code reaches only through a register `lea` loads; the AVX-512 key setup
also uses `vpternlogd` and `vbroadcasti32x4` of a static, the EVEX forms
`vpxord` of `ymm` registers, `vshufi64x2`, and `vmovdqu8` to memory, which
VG's code writes in their `vpxor`, `vshufi32x4`, and `vmovdqu32` forms, and
a 32-bit `dec`; the AVX2 update kernels also load a static by `vmovdqu`, and
prefetch the input ahead of the loads (`prefetcht0`), which may lie past it.
aws-lc's RSAZ gather aligns its frame by `and` of `rsp`, and moves its index
into a vector register by `vmovd`; its conversions to and from 29-bit limbs
shift a register by 0 (`shift0`), which VG's `shift` does not model; its
products clear every vector register (`vzeroall`), broadcast a quadword
from memory, multiply 32-bit registers, move a quadword out of a vector
register by `vmovq`'s VEX form, and pad shifts and XORs, as well as moves,
with `67` prefixes (`pad`).
The AVX-512 update kernels also name `zmm16`–`zmm31` in EVEX.512 forms VG's
model has only for `zmm0`–`zmm15` (`ZVOp`), XOR in 64 bytes of memory
(`zbinLoad`), load by `vmovdqu8`, `vpxord` `xmm` registers, add a static's 64
bytes (`vpaddd`) and broadcast one to `zmm16`–`zmm31`; and they mask their
last partial vector through the opmask registers, which VG's model leaves
out: `bzhi` computes a mask, `kmovq` moves it to `k1` or `k2`, and `vmovdqu8`
loads, stores, and moves under it. mlkem-native's AVX2 compression uses
`vmovd`, `vpextrw`, `vpackuswb`, `vpmaddubsw`, and `vpblendvb`.
ML-DSA adds ENDBR64, MOVD, the AVX2 integer products VPMULDQ and VPMULLD,
VMOVSHDUP and VMOVSLDUP, and the memory forms of VPBROADCASTD and VPERMQ.
aws-lc's AES-NI CBC and CTR routines write VG's MOVDQU and PXOR in their
packed-single forms, MOVUPS and XORPS (`ps`).
The row copy adds VPCMPEQQ and the memory destinations of MOV immediate
and OR. This model adds those instructions to VG's. Its state extends VG's with the
lowest address the stack may reach and the opmask registers. It uses VG's
semantics for VG's instructions. The additions below transcribe the
pseudocode in Intel SDM Vol. 2 using VG's leakage model in `TCB/Code.lean`.
Every memory access faults outside the state's regions and leaks its
address. A masked access also leaks its mask, as VG's `kLoad8` does.

The opmask registers: VG's model treats each masked move as one instruction
with the `kmovq` before it, but these kernels set `k1` and `k2` once, far
from the moves, and keep `k1` for three of them. So the state holds `k1`–`k7`,
64 bits each (SDM Vol. 1 §15.6.1). Only `kmovq` and `vpcmpq` write them. VG's own
masked moves, which write `k1` on the CPU though not in VG's state, are in no
program of rind's, and no other instruction of VG's reads or writes them. A
masked access, as VG's, reads or writes only the bytes its mask enables,
whose faults alone it takes.

The stack: the region at the head of `wr` is the part of the stack the
function has claimed, from `rsp` up. A push or a `lea` that lowers `rsp`
grows it down to the new `rsp`, faulting below `lo`; a `lea` that raises
`rsp` shrinks it, and the bytes it releases are below the stack pointer,
where the system may change them, so they take values the model does not
know, as VG's `lose` gives them for a frame VG's model pops. The leaf Rust copy
instead has an explicit 128-byte System V red zone in its write regions.
The caller supplies the available stack above `lo`. Guard pages are outside
the model.

A RIP-relative operand of aws-lc's code (`SymOp`) is the static's address
in the state (`syms`, which VG's `leaSym` reads) plus its displacement, and
an access through it reads or writes memory as any other: the linker puts
the distance to it in the instruction's 32-bit displacement, which `layout`
leaves 0 with a relocation (`Reloc`) naming the static, as the object file
does.

An immutable static (`rip`): as for VG's table instructions
(`aluTbl`, `vmovdquTbl`), an immutable object of the words the instruction
names, which no writable memory overlaps, so a read of it gives those words
and leaks only its offset in the static, here 0. `admin/prove lean` checks
that the static rind's build emits begins with those words and that the
instruction's relocation reaches its start. For Rust's constant pool it
checks the referenced local symbol by index and the bytes at that offset.

A call: rind's `bn_sqrx8x_mont` calls `bn_sqrx8x_internal`, a function of
its own, by `call rel32`, which VG's code never makes. It is VG's
`Code.call`, run by `call` and `ret` below: the call pushes a return
address the model does not know, growing the stack as a push does, and the
return faults unless `rsp` and that word are as the call left them. The
callee's body is its own proven program, and `rind-asm` and `admin/prove
lean` check that the call's relocation names that function.

`admin/prove vg` cosimulates each of these instructions against the CPU
(`Cosim/RindX86_64.lean`), and `admin/prove lean` checks that each program's
bytes and relocations (`layout`) are the ones rind's build emits.
-/

namespace Rind.X86_64

open VG VG.X86_64

/-- The opmask registers a write mask names (SDM Vol. 2 §2.7.1, `EVEX.aaa`:
`k0` there means no mask). -/
inductive KReg | k1 | k2 | k3 | k4 | k5 | k6 | k7
  deriving DecidableEq, Repr

/-- A mask register's number, 1 to 7. -/
def KReg.idx (k : KReg) : Nat := k.ctorIdx + 1

/-- VG's machine state with `lo`, the lowest address the function's stack
may reach, which no instruction changes, and the opmask registers. -/
structure State where
  vg : VG.X86_64.State
  lo : Addr
  /-- `k1`–`k7`, 64 bits each, as AVX512BW has them (SDM Vol. 1 §15.6.1). -/
  k : KReg → BitVec 64 := fun _ => 0

/-- Branch conditions: VG's, `ja`, `jbe`, `jg`, `jge`, `jl`, and `jle`, and
`rcx`'s being zero or not, which read no flag. -/
inductive Cond
  | vg (c : VG.X86_64.Cond)
  /-- `ja`: CF = 0 and ZF = 0 -/
  | a
  /-- `jbe`: CF = 1 or ZF = 1 -/
  | be
  /-- `jg`: ZF = 0 and SF = OF -/
  | g
  /-- `jge`: SF = OF -/
  | ge
  /-- `jl`: SF ≠ OF -/
  | l
  /-- `jle`: ZF = 1 or SF ≠ OF -/
  | le
  /-- `jrcxz`: RCX = 0 -/
  | rcxz
  /-- RCX ≠ 0: `jrcxz` past a `jmp`, which x86 has no one instruction for -/
  | rcxnz
  deriving DecidableEq, Repr

/-- SDM Vol. 2, "Jcc": A, "above (CF=0 and ZF=0)"; BE, "below or equal (CF=1
or ZF=1)"; G, "greater (ZF=0 and SF=OF)"; GE, "greater or equal (SF=OF)"; L,
"less (SF≠ OF)"; LE, "less or equal (ZF=1 or SF≠ OF)"; and JRCXZ, "Jump
short if RCX register is 0"; VG's for its own. `none`, and so a fault, if a
flag it reads is undefined. -/
def eval : Cond → VG.X86_64.State → Option Bool
  | .vg c, s => VG.X86_64.eval c s
  | .a, s => s.cf.bind fun c => s.zf.map fun z => !c && !z
  | .be, s => s.cf.bind fun c => s.zf.map fun z => c || z
  | .g, s => s.zf.bind fun z => s.sf.bind fun f => s.of.map fun o => !z && f == o
  | .ge, s => s.sf.bind fun f => s.of.map fun o => f == o
  | .l, s => s.sf.bind fun f => s.of.map fun o => f != o
  | .le, s => s.zf.bind fun z => s.sf.bind fun f => s.of.map fun o => z || f != o
  | .rcxz, s => some (s.gpr .rcx == 0)
  | .rcxnz, s => some (s.gpr .rcx != 0)

/-- A RIP-relative memory operand: `disp` bytes past the static `name`. -/
structure SymOp where
  name : String
  disp : Int
  deriving DecidableEq, Repr

/-- A memory operand: VG's `[base + index * scale + disp]`, or RIP-relative
to a static. -/
inductive Mem
  | op (m : MemOp)
  | sym (s : SymOp)
  deriving DecidableEq, Repr

/-- The address of a memory operand. -/
def Mem.ea (g : VG.X86_64.State) : Mem → Addr
  | .op m => g.ea m
  | .sym s => g.syms s.name + BitVec.ofInt 64 s.disp

/-- A vector instruction whose memory operand is the start of a static,
`[rip + name]`. -/
inductive RipOp
  /-- Legacy SSE2 MOVDQA from an aligned static. -/
  | movdqa (dst : XReg)
  /-- `op xmm1, xmm2, XMMWORD PTR [rip + name]` or `op ymm1, ymm2, YMMWORD PTR
  [rip + name]`: VG's `vbinLoad op len dst src1` with the static as `src2`. -/
  | vbin (op : VBinOp) (len : VLen) (dst src1 : XReg)
  /-- `vbroadcasti128 ymm, XMMWORD PTR [rip + name]` (`VEX.256.66.0F38.W0 5A /r`) -/
  | vbroadcasti128 (dst : XReg)
  /-- `vpternlogd xmm1, xmm2, XMMWORD PTR [rip + name], imm8`
  (`EVEX.128.66.0F3A.W0 25 /r ib`): VG's `vpternlogd .l128 dst src1` with
  the static as `src2`. -/
  | vpternlogd (dst src1 : XReg) (imm : BitVec 8)
  /-- `vbroadcasti32x4 zmm, XMMWORD PTR [rip + name]` (`EVEX.512.66.0F38.W0 5A /r`) -/
  | vbroadcasti32x4 (dst : XReg)
  /-- `vmovdqu xmm, XMMWORD PTR [rip + name]` or `vmovdqu ymm, YMMWORD PTR
  [rip + name]` (`VEX.128/256.F3.0F.WIG 6F /r`): VG's `vmovdquLoad len dst`
  of the static. -/
  | vmovdqu (len : VLen) (dst : XReg)
  /-- `vbroadcasti32x4 zmm, XMMWORD PTR [rip + name]` (`EVEX.512.66.0F38.W0 5A
  /r`) into one of `zmm16`–`zmm31`: VG's `vbroadcasti32x4H` of the static. -/
  | vbroadcasti32x4H (dst : HReg)
  /-- `op zmm1, zmm2, ZMMWORD PTR [rip + name]` (EVEX.512, unmasked, no
  broadcast): `zbinLoad op dst src1` with the static's first 64 bytes as
  `src2`. -/
  | zbin (op : ZBinOp) (dst src1 : XReg)
  /-- `vmovdqa64 ymm, YMMWORD PTR [rip + name]` (`EVEX.256.66.0F.W1 6F /r`),
  unmasked, of any of `ymm0`–`ymm31`: VG's `evLoad` of the static. -/
  | vmovdqa64 (dst : VReg)
  deriving DecidableEq, Repr

/-- The bytes a `RipOp` encodes after its `disp32`: its immediate's. -/
def RipOp.tail : RipOp → Nat
  | .vpternlogd .. => 1
  | _ => 0

/-- EVEX.512 instructions of any of `zmm0`–`zmm31` (`VReg`) that write only a
vector register, unmasked: VG's `ZOp` forms of the same names, which name only
`zmm0`–`zmm15` but in `zbinH`'s second source. -/
inductive ZVOp
  /-- `op zmm1, zmm2, zmm3`, VG's `ZOp.zbin` -/
  | bin (op : ZBinOp) (dst src1 src2 : VReg)
  /-- `vpclmulqdq zmm1, zmm2, zmm3, imm8` (`EVEX.512.66.0F3A.WIG 44 /r ib`) -/
  | vpclmulqdq (dst src1 src2 : VReg) (sel : BitVec 8)
  /-- `vpternlogd zmm1, zmm2, zmm3, imm8` (`EVEX.512.66.0F3A.W0 25 /r ib`) -/
  | vpternlogd (dst src1 src2 : VReg) (imm : BitVec 8)
  /-- `vpshufd zmm1, zmm2, imm8` (`EVEX.512.66.0F.W0 70 /r ib`) -/
  | vpshufd (dst src : VReg) (order : BitVec 8)
  deriving DecidableEq, Repr

/-- `ZOp.exec`'s semantics of each, of all thirty-two registers (`vz`,
`setVz`): lane by lane, the second source's lane `i` with the first's. -/
def ZVOp.exec : ZVOp → VG.X86_64.State → VG.X86_64.State
  | .bin op d a b, s =>
    let f (i : Nat) := op.sse.eval (s.vz a i) (s.vz b i)
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpclmulqdq d a b n, s =>
    let f (i : Nat) := pclmul (s.vz a i) (s.vz b i) n
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpternlogd d a b n, s =>
    let f (i : Nat) := ternlog (s.vz d i) (s.vz a i) (s.vz b i) n
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpshufd d a o, s =>
    let f (i : Nat) := shufDwords (s.vz a i) o
    s.setVz d (f 0) (f 1) (f 2) (f 3)

/-- The 512 bits of `zmm r`, of all thirty-two. -/
def zval (g : VG.X86_64.State) (r : VReg) : BitVec 512 := g.vz r 3 ++ g.vz r 2 ++ g.vz r 1 ++ g.vz r 0

/-- Write all 512 bits of `zmm r`, of all thirty-two. -/
def setZv (g : VG.X86_64.State) (r : VReg) (v : BitVec 512) : VG.X86_64.State :=
  g.setVz r (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128) (v.extractLsb' 384 128)

/-- SDM Vol. 2, VPCMPEQQ. Each equal quadword yields 64 one bits. -/
def eqQ (x y : BitVec 128) : BitVec 128 :=
  let lane (i : Nat) : BitVec 64 := if qword x i = qword y i then -1 else 0
  lane 1 ++ lane 0

/-- The bytes of a 512-bit value a byte mask `k` enables: bit `j` of `k`
enables byte `j`. -/
def byteMask (k : BitVec 64) : BitVec 512 :=
  (List.range 64).foldl (fun m j => if k.getLsbD j then m ||| (0xFF : BitVec 512) <<< (8 * j) else m) 0

/-- Quadword `j` of `b` where bit `j` of `k` is set, else of `a`, for each of
the four. -/
def blendQ (k : BitVec 64) (a b : BitVec 256) : BitVec 256 :=
  let q (j : Nat) := if k.getLsbD j then qword256 b j else qword256 a j
  q 3 ++ q 2 ++ q 1 ++ q 0

/-- VEX vector loads used by s2n-bignum. The memory operand is always
one quadword or one full YMM register (Intel SDM Vol. 2). -/
inductive VLoad
  | vmovq
  | vpinsrq (src : XReg) (sel : BitVec 8)
  | vpbroadcastq
  | vpermd (idx : XReg)
  deriving DecidableEq, Repr

/-- The destination after the load, including zeroes above bit 127 for
VEX.128. VPINSRQ selects the replaced quadword by bit zero of the immediate.
VPERMD permutes the loaded vector as in the register form. -/
def VLoad.read (g : VG.X86_64.State) (a : Addr) : VLoad → Option (BitVec 256)
  | .vmovq => (g.load64 a).map (·.setWidth 256)
  | .vpinsrq r n => (g.load64 a).map fun v =>
    (if n.getLsbD 0 then v ++ qword (g.xmm r) 0 else qword (g.xmm r) 1 ++ v).setWidth 256
  | .vpbroadcastq => (g.load64 a).map fun v => v ++ v ++ v ++ v
  | .vpermd i => (g.load256 a).map (permDwords (g.ymm i))

/-- SDM Vol. 2, VPMULDQ (even signed doublewords to quadwords)
and VPMULLD (low halves of all four products), per 128-bit lane. -/
inductive MulD | vpmuldq | vpmulld
  deriving DecidableEq, Repr

def MulD.eval (op : MulD) (x y : BitVec 128) : BitVec 128 :=
  match op with
  | .vpmuldq =>
    let p := fun i => (dword x i).signExtend 64 * (dword y i).signExtend 64
    p 2 ++ p 0
  | .vpmulld =>
    let p := fun i => dword x i * dword y i
    ofDwords (p 0) (p 1) (p 2) (p 3)

inductive Instr
  | sub8Mem (d : Reg) (m : MemOp)
  | movzx8Reg (d r : Reg)
  | punpcklbw (d r : XReg)
  | pshuflw (d r : XReg) (order : BitVec 8)
  | movdMem (d : XReg) (m : MemOp)
  /-- ENDBR64 affects only the CET tracker, outside the model. -/
  | endbr64
  /-- MOV r64, [rip + disp32] from a static. -/
  | movSym (d : Reg) (s : SymOp)
  /-- MUL r/m64 with a memory operand. -/
  | mulMem (m : MemOp)
  /-- BT r64, imm8 with a bit index below 64. -/
  | bt (r : Reg) (n : Nat)
  /-- Legacy SSE2 MOVD from a 32-bit register. -/
  | movd (d : XReg) (r : Reg)
  /-- MOVHLPS xmm1, xmm2 (0F 12 /r, register source only). -/
  | movhlps (d r : XReg)
  | mulD (op : MulD) (d a b : XReg)
  /-- VMOVSHDUP (high) or VMOVSLDUP (low) of a YMM register. -/
  | vmovsdup (high : Bool) (d r : XReg)
  | vpbroadcastdLoad (d : XReg) (m : MemOp)
  | vpermqLoad (d : XReg) (m : MemOp) (order : BitVec 8)
  /-- MOV to the stack pointer, restoring the unaligned stack. -/
  | movRsp (r : Reg)
  /-- NOT of a non-stack register or a writable quadword. -/
  | notReg (d : Reg)
  | notMem (m : MemOp)
  /-- XCHG of two 64-bit registers other than `rsp`. -/
  | xchg (a b : Reg)
  /-- ROL of a register other than `rsp` by an immediate from 1 through 63. -/
  | rol (d : Reg) (n : Nat)
  /-- 32-bit ROL of a register other than `rsp` by an immediate from 1 through 31. -/
  | rol32 (d : Reg) (n : Nat)
  /-- VMOVDQU between YMM registers. -/
  | vmovdqu (d r : XReg)
  /-- A vector operation with a memory source. -/
  | vload (op : VLoad) (d : XReg) (m : MemOp)
  /-- VMOVQ (low) or VMOVHPD (high) from XMM to memory. -/
  | vstoreQ (high : Bool) (m : MemOp) (r : XReg)
  /-- An instruction of VG's model, with VG's semantics. -/
  | vg (i : VG.X86_64.Instr)
  /-- VG's instruction `i`, with VG's semantics, in the packed-single form
  aws-lc writes for it: `movups xmm, m128` (`0F 10 /r`) for VG's
  `movdquLoad`, `movups m128, xmm` (`0F 11 /r`) for `movdquStore`, and
  `xorps xmm1, xmm2` (`0F 57 /r`) for `xop (.bin .pxor ..)`. It encodes no
  other instruction (`Instr.encode`). -/
  | ps (i : VG.X86_64.Instr)
  /-- Set or complement the carry flag. -/
  | stc
  | cmc
  /-- `push r64` (`50+rd`), `r` not `rsp` -/
  | push (r : Reg)
  /-- `pop r64` (`58+rd`), `r` not `rsp` -/
  | pop (r : Reg)
  /-- ADD, SUB or AND of an immediate into the stack pointer. -/
  | aluRsp (op : AluOp) (v : BitVec 32)
  /-- `lea r64, m` (`REX.W 8D /r`), `d` not `rsp` -/
  | lea (d : Reg) (m : MemOp)
  /-- `lea r32, m` (`8D /r`), `d` not `rsp`: the address's low 32 bits,
  zero-extended -/
  | lea32 (d : Reg) (m : MemOp)
  /-- `lea rsp, m` (`REX.W 8D /r`): moves the stack pointer -/
  | leaRsp (m : MemOp)
  /-- `neg r64` (`REX.W F7 /3`) -/
  | neg (d : Reg)
  /-- `dec r64` (`REX.W FF /1`) -/
  | dec (d : Reg)
  /-- `inc r64` (`REX.W FF /0`) -/
  | inc (d : Reg)
  /-- MOV r/m64, sign-extended imm32 (REX.W C7 /0 id). -/
  | storeImm (m : MemOp) (v : BitVec 32)
  /-- OR r/m64, r64 (REX.W 09 /r). -/
  | orMem (m : MemOp) (r : Reg)
  /-- VPCMPEQQ ymm, ymm, ymm (VEX.256.66.0F38.WIG 29 /r). -/
  | vpcmpeqq (d a b : XReg)
  /-- `cmovcc r64, r64` (`REX.W 0F 40+cc /r`) on one of this model's
  flag conditions -/
  | cmov (c : Cond) (d s : Reg)
  /-- `lea r64, [rip + s]` (`REX.W 8D /r`), `d` not `rsp` -/
  | leaSym (d : Reg) (s : SymOp)
  /-- `sar r64, imm8` (`REX.W C1 /7 ib`) -/
  | sar (d : Reg) (n : Nat)
  /-- `shrd r64, r64, imm8` (`REX.W 0F AC /r ib`): `d` shifted right by `n`,
  filled from the low bits of `s` -/
  | shrd (d s : Reg) (n : Nat)
  /-- `shrd r32, r32, imm8` with equal operands (`0F AC /r ib`). -/
  | shrd32Self (d : Reg) (n : Nat)
  /-- `cmp BYTE PTR [m], 0` (`80 /7 00`). -/
  | cmpByteZero (m : MemOp)
  /-- `movdqa xmm, XMMWORD PTR m` (`66 0F 6F /r`) -/
  | movdqaLoad (d : XReg) (m : MemOp)
  /-- `movdqa XMMWORD PTR m, xmm` (`66 0F 7F /r`) -/
  | movdqaStore (m : MemOp) (s : XReg)
  /-- One of VG's legacy SSE instructions with its source the 16 bytes at
  `m` (`movdqa`, `paddd`, `pand`, `pxor`, `pshufb`, …), in VG's encoding
  with a memory operand -/
  | xload (op : XBinOp) (d : XReg) (m : Mem)
  /-- One of VG's VEX instructions with its second source RIP-relative
  (`vbinLoad`'s) -/
  | vbinSym (op : VBinOp) (l : VLen) (d a : XReg) (s : SymOp)
  /-- `vmovdqa xmm/ymm, m` (`VEX.128/256.66.0F.WIG 6F /r`) -/
  | vmovdqaLoad (l : VLen) (d : XReg) (m : Mem)
  /-- `vmovdqu ymm, m` with an assembler-forced 32-bit displacement. -/
  | vmovdquLoadD32 (d : XReg) (m : MemOp)
  /-- `vmovdqa m, xmm/ymm` (`VEX.128/256.66.0F.WIG 7F /r`) -/
  | vmovdqaStore (l : VLen) (m : MemOp) (s : XReg)
  /-- `vmovd xmm, r32` (VEX.128.66.0F.W0 6E /r). -/
  | vmovd (d : XReg) (r : Reg)
  /-- `vmovd m32, xmm` (VEX.128.66.0F.W0 7E /r). -/
  | vmovdStore (m : MemOp) (r : XReg)
  /-- `vpextrw m16, xmm, imm8` (VEX.128.66.0F3A.W0 15 /r ib). -/
  | vpextrw (m : MemOp) (r : XReg) (i : Fin 8)
  /-- `vpackuswb ymm, ymm, ymm` (VEX.256.66.0F.WIG 67 /r). -/
  | vpackuswb (d a b : XReg)
  /-- `vpmaddubsw ymm, ymm, ymm` (VEX.256.66.0F38.WIG 04 /r). -/
  | vpmaddubsw (d a b : XReg)
  /-- `vpblendvb xmm, xmm, xmm, xmm` (VEX.128.66.0F3A.W0 4C /r /is4). -/
  | vpblendvb (d a b mask : XReg)
  /-- `pinsrb xmm, BYTE PTR m, imm8` (`66 0F 3A 20 /r ib`) -/
  | pinsrb (d : XReg) (m : MemOp) (i : Nat)
  /-- `pextrb BYTE PTR m, xmm, imm8` (`66 0F 3A 14 /r ib`) -/
  | pextrb (m : MemOp) (s : XReg) (i : Nat)
  /-- `pextrq r64, xmm, imm8` (`66 REX.W 0F 3A 16 /r ib`) -/
  | pextrq (d : Reg) (s : XReg) (i : Nat)
  /-- `imul r64, QWORD PTR m` (`REX.W 0F AF /r`) -/
  | imulMem (d : Reg) (m : MemOp)
  /-- VG's `i` after `n` address-size prefixes (`67`), which aws-lc writes
  as `.byte 0x67` to pad its code. Only register operations encode.
  The padded `movqR` uses the VEX form of the register transfer. -/
  | pad (n : Nat) (i : VG.X86_64.Instr)
  /-- `mulx hi, lo, QWORD PTR [b + d]` (`VEX.LZ.F2.0F38.W1 F6 /r`) with a
  32-bit displacement (ModR/M `mod = 10`), however short `d` is, as aws-lc
  writes it in bytes -/
  | mulxD32 (hi lo : Reg) (m : MemOp)
  /-- `vpshufd xmm, XMMWORD PTR m, imm8` (`VEX.128.66.0F.WIG 70 /r ib`) -/
  | vpshufdLoad (d : XReg) (m : MemOp) (order : BitVec 8)
  /-- `vpxord ymm1, ymm2, ymm3` (`EVEX.256.66.0F.W0 EF /r`) -/
  | vpxordY (d a b : XReg)
  /-- `vshufi64x2 zmm1, zmm2, zmm3, imm8` (`EVEX.512.66.0F3A.W1 43 /r ib`) -/
  | vshufi64x2 (d a b : XReg) (sel : BitVec 8)
  /-- `vmovdqu8 ZMMWORD PTR m, zmm` (`EVEX.512.F2.0F.W0 7F /r`) -/
  | vmovdqu8Store (m : MemOp) (s : XReg)
  /-- `dec r32` (`FF /1`) -/
  | dec32 (d : Reg)
  /-- `prefetcht0 BYTE PTR m` (`0F 18 /1`) -/
  | prefetcht0 (m : MemOp)
  /-- An EVEX.512 instruction of any of `zmm0`–`zmm31` (`ZVOp`) -/
  | zv (op : ZVOp)
  /-- `op zmm1, zmm2, ZMMWORD PTR m` (EVEX.512, unmasked, no broadcast): VG's
  `ZOp.zbin op` with its second source the 64 bytes at `m` -/
  | zbinLoad (op : ZBinOp) (d a : XReg) (m : MemOp)
  /-- `vmovdqu8 zmm, ZMMWORD PTR m` (`EVEX.512.F2.0F.W0 6F /r`), unmasked, of
  any of `zmm0`–`zmm31` -/
  | vmovdqu8Load (d : VReg) (m : MemOp)
  /-- `vmovdqu8 zmm {k}{z}, ZMMWORD PTR m` (`EVEX.512.F2.0F.W0 6F /r`) -/
  | vmovdqu8LoadZ (d : VReg) (k : KReg) (m : MemOp)
  /-- `vmovdqu8 ZMMWORD PTR m {k}, zmm` (`EVEX.512.F2.0F.W0 7F /r`) -/
  | vmovdqu8StoreK (m : MemOp) (k : KReg) (s : VReg)
  /-- `vmovdqu8 zmm1 {k}{z}, zmm2` (`EVEX.512.F2.0F.W0 6F /r`) -/
  | vmovdqu8MovZ (d s : VReg) (k : KReg)
  /-- `kmovq k, r64` (`VEX.L0.F2.0F.W1 92 /r`) -/
  | kmovq (k : KReg) (r : Reg)
  /-- `bzhi r64a, r64b, r64c` (`VEX.LZ.0F38.W1 F5 /r`): `r64b` with its bits
  from the index in `r64c` up cleared -/
  | bzhi (d s n : Reg)
  /-- `vpxord xmm1, xmm2, xmm3` (`EVEX.128.66.0F.W0 EF /r`) -/
  | vpxordX (d a b : XReg)
  /-- `ror`, `shl`, or `shr r64, 0` (`REX.W C1 /1`, `/4`, or `/5 ib`, `ib`
  0): changes nothing -/
  | shift0 (op : ShiftOp) (r : Reg)
  /-- `vzeroall` (`VEX.256.0F.WIG 77`) -/
  | vzeroall
  /-- `imul r32, r32` (`0F AF /r`) -/
  | imul32 (d s : Reg)
  /-- `vmovq r64, xmm` (`VEX.128.66.0F.W1 7E /r`) -/
  | vmovqR (d : Reg) (s : XReg)
  /-- `vpbroadcastq ymm1, r64` (`EVEX.256.66.0F38.W1 7C /r`), unmasked, of
  any of `ymm0`–`ymm31` -/
  | vpbroadcastqR (d : VReg) (r : Reg)
  /-- `vpcmpq k1, ymm2, ymm3, 0` (`EVEX.256.66.0F3A.W1 1F /r ib`, `imm8 = 0`,
  EQ), unmasked: AT&T's `vpcmpq $0, ymm3, ymm2, k1` -/
  | vpcmpqEq (k : KReg) (a b : VReg)
  /-- `vpblendmq ymm1 {k1}, ymm2, ymm3` (`EVEX.256.66.0F38.W1 64 /r`),
  merging: AT&T's `vpblendmq ymm3, ymm2, ymm1{k1}` -/
  | vpblendmq (d : VReg) (k : KReg) (a b : VReg)
  /-- `op`, its memory operand the start of the static `name`, whose words
  are `words`, by RIP-relative addressing. -/
  | rip (op : RipOp) (name : String) (words : List (BitVec 64))
  /-- The assembler's padding to the next multiple of `n` bytes, `n` a power
  of two up to 64, which runs as no instructions: see `padding`. -/
  | align (n : Nat)
  /-- `jmp` over the padding to the next multiple of `n` bytes (`EB cb`),
  then that padding: what aws-lc writes as `jmp L` before `.align n` and
  `L:`, which runs as no instructions. -/
  | jmpAlign (n : Nat)
  deriving DecidableEq, Repr

/-- SDM Vol. 2, PACKUSWB. In each 128-bit lane, narrow the signed
words of `a` then `b`, saturating to unsigned bytes. -/
def packuswb (a b : BitVec 128) : BitVec 128 :=
  ofBytes fun i =>
    let x := (if i < 8 then word a i else word b (i - 8)).toInt
    BitVec.ofInt 8 (max 0 (min 255 x))

/-- SDM Vol. 2, PMADDUBSW. Adjacent unsigned-by-signed byte products
sum in 32 bits before signed word saturation. -/
def maddubsw (a b : BitVec 128) : BitVec 128 :=
  let mul := fun i => (byte a i).setWidth 32 * (byte b i).signExtend 32
  ofWords fun i => satSignedWord (mul (2 * i) + mul (2 * i + 1))

/-- The stack's claimed region, at the head of `wr`: its length, if it
starts at `rsp`. -/
def claimed (g : VG.X86_64.State) : Option Nat :=
  match g.wr with
  | r :: _ => if r.base = g.gpr .rsp then some r.len else none
  | [] => none

/-- Move `rsp` to `v`, growing or shrinking the claimed region (see the
module docs): `none` below `lo`, above the claimed region, or if it is not
at the head of `wr`. Released bytes are VG's `lose`'s, two of the state's
`unknowns` for each quadword or part of one. -/
def moveSp (s : State) (v : Addr) : Option State :=
  let g := s.vg
  let sp := g.gpr .rsp
  (claimed g).bind fun n =>
    if s.lo.toNat ≤ v.toNat ∧ v.toNat ≤ sp.toNat then
      some { s with vg := { g.setReg .rsp v with wr := ⟨v, n + (sp.toNat - v.toNat)⟩ :: g.wr.tail } }
    else if sp.toNat < v.toNat ∧ v.toNat - sp.toNat ≤ n then
      let d := v.toNat - sp.toNat
      some { s with vg := { g.setReg .rsp v with
        wr := ⟨v, n - d⟩ :: g.wr.tail, mem := lose g.mem sp d g.unknowns
        unknowns := fun i => g.unknowns (i + 2 * ((d + 7) / 8)) } }
    else none

/-- The first 16 bytes of a static of `words`, little-endian, its first word
lowest; `none` if it has fewer. -/
def static128 (ws : List (BitVec 64)) : Option (BitVec 128) :=
  if 2 ≤ ws.length then some (ws.getD 1 0 ++ ws.getD 0 0) else none

/-- Its first 32 bytes. -/
def static256 (ws : List (BitVec 64)) : Option (BitVec 256) :=
  if 4 ≤ ws.length then some (ws.getD 3 0 ++ ws.getD 2 0 ++ ws.getD 1 0 ++ ws.getD 0 0) else none

/-- Its first 64 bytes. -/
def static512 (ws : List (BitVec 64)) : Option (BitVec 512) :=
  if 8 ≤ ws.length then
    some (ws.getD 7 0 ++ ws.getD 6 0 ++ ws.getD 5 0 ++ ws.getD 4 0 ++ ws.getD 3 0 ++ ws.getD 2 0 ++
      ws.getD 1 0 ++ ws.getD 0 0)
  else none

/-- `op` of each 128-bit lane of `zmm a` and of the 512 bits `v`, written to
`zmm d`. -/
def zbinWith (g : VG.X86_64.State) (op : ZBinOp) (d a : XReg) (v : BitVec 512) : VG.X86_64.State :=
  let f (i : Nat) := op.sse.eval (g.zlane a i) (v.extractLsb' (128 * i) 128)
  g.setZ d (f 0) (f 1) (f 2) (f 3)

/-- Semantics:
* VG's instructions: VG's `exec`, on VG's part of the state.
* "PUSH" (`50+rd`, 64-bit operand and stack address size): `RSP := RSP − 8;
  Memory[SS:RSP] := SRC`; no flags are affected. The stack grows to the new
  `rsp` (`moveSp`), then the store, which faults outside `wr`.
* "POP" (`58+rd`): `DEST := SS:RSP; RSP := RSP + 8`; no flags are affected.
  The load, which faults outside the readable regions, then the stack
  shrinks to the new `rsp` (`moveSp`).
* "ENDBR64": the model has no indirect branch tracking. "MOV" to
  `rsp` moves the stack through `moveSp`. "NOT" complements all bits and
  "XCHG" swaps the registers, both preserving flags. "ROL" rotates left,
  setting CF to bit zero of the result and OF to its XOR with the sign
  bit for a count of one, leaving SF and ZF unchanged.
* "VMOVD" zero-extends the low doubleword. "VMOVSLDUP" copies each even
  doubleword to the next (VPSHUFD with selectors 0, 0, 2, 2). "VMOVDQU"
  copies both lanes as VMOVDQA does. "VMOVQ" and "VMOVHPD" store the low
  and high quadwords respectively. For loads see `VLoad.read`.
* "ADD", "SUB" and "AND" of an immediate into `rsp`: VG's `alu`'s result and
  flags, the stack pointer moved through `moveSp`.
* "CMP" of a byte with zero sets the flags of a byte subtraction. The
  result is the byte itself, with neither borrow nor signed overflow.
* "SHRD" with the same 32-bit source and destination rotates the low
  word right, zero-extending the result. Unlike ROR, it sets ZF and SF.
  As in the 64-bit form below, only nonzero counts below the width run.
* "LEA" (`REX.W 8D /r`): `DEST := EffectiveAddress(SRC)`, modulo 2⁶⁴; no
  flags are affected and no memory is accessed. Into `rsp`, through
  `moveSp`. RIP-relative (`leaSym`), the static's address plus the
  displacement. With a 32-bit operand and 64-bit addresses (`lea32`), "IF
  OperandSize = 32 and AddressSize = 64 THEN temp := EffectiveAddress(SRC);
  DEST := temp[0:31]", which a 32-bit destination zero-extends (Vol. 1,
  3.4.1.1: "32-bit operands generate a 32-bit result, zero-extended to a
  64-bit result in the destination general-purpose register").
* "NEG": `IF DEST = 0 THEN CF := 0; ELSE CF := 1; FI; DEST := [– (DEST)]`;
  "The OF, SF, ZF, AF, and PF flags are set according to the result": those
  of the subtraction `0 - DEST`.
* "DEC": `DEST := DEST – 1`; "The CF flag is not affected. The OF, SF, ZF,
  AF, and PF flags are set according to the result": those of the
  subtraction `DEST - 1`.
* "INC": `DEST := DEST + 1`; "The CF flag is not affected. The OF, SF, ZF,
  AF, and PF flags are set according to the result": those of the addition
  `DEST + 1`.
* "CMOVcc": `IF condition TRUE THEN DEST := SRC FI`, 64-bit, the condition
  as `eval`'s, faulting where it reads an undefined flag.
* "SAL/SAR/SHL/SHR", SAR by an immediate count `n` from 1 to 63 (larger
  counts are not modelled: they fault): `DEST` shifted right `n` bits,
  filled with its sign bit; "the CF flag contains the value of the last bit
  shifted out of the destination operand"; "The OF flag is affected only on
  1-bit shifts. For left shifts … For the SAR instruction, the OF flag is
  cleared for all 1-bit shifts", and "is undefined" for longer ones; "The
  SF, ZF, and PF flags are set according to the result."
* "SHRD" (`REX.W 0F AC /r ib`), for a count `n` from 1 to 63 (larger
  counts are not modelled: they fault): `DEST` is `DEST` shifted right `n`
  bits, filled from the right of `SRC`; "the CF flag is filled with the last
  bit shifted out of the destination operand"; "For a 1-bit shift, the OF
  flag is set if a sign change occurred; otherwise, it is cleared. For shifts
  greater than 1 bit, the OF flag is undefined"; "The SF, ZF, and PF flags are
  set according to the value of the result", as VG's `shld`.
* "MOVUPS" (`0F 10 /r`, `0F 11 /r`) and "XORPS" (`0F 57 /r`), `ps`: as
  VG's MOVDQU and PXOR, which the SDM gives the same operation: "MOVUPS"
  `DEST[127:0] := SRC[127:0]`, 16 bytes with no alignment required, the
  legacy SSE load leaving `DEST[MAXVL-1:128]` unchanged, and "XORPS"
  `DEST[127:0] := DEST[127:0] BITWISE XOR SRC[127:0]`, `DEST[MAXVL-1:128]`
  unchanged. They differ from MOVDQU and PXOR only in the execution domain,
  which no state here holds.
* "MOVDQA" (`66 0F 6F /r`, `66 0F 7F /r`): `DEST := SRC`, 16 bytes,
  little-endian; "When the source or destination operand is a memory
  operand, the operand must be aligned on a 16-byte boundary or a
  general-protection exception (#GP) will be generated": so it faults
  unless the address is a multiple of 16. The legacy SSE form leaves bits
  511:128 of the register unchanged (`setXmm`).
* "MOVD" (`66 0F 6E /r`, `MOVD xmm, r/m32`) from memory: `DEST[31:0] :=
  SRC; DEST[127:32] := 0`, bits 511:128 unchanged (`setXmm`), the doubleword
  at the address, with no alignment required.
* VG's legacy SSE instructions with a memory source (`xload`): as the
  register form, with the source the 16 bytes at the address; "the
  operand must be aligned on a 16-byte boundary or a general-protection
  exception (#GP) will be generated" (SDM Vol. 1 §11.4.1 and each page's
  "SIMD Floating-Point Exceptions", but MOVDQU's), so it faults unless the
  address is a multiple of 16.
* VG's VEX instructions with a RIP-relative source (`vbinSym`): VG's
  `vbinLoad` at the static's address plus the displacement.
* "MOVDQA" (VEX.128 and VEX.256 encoded VMOVDQA) to or from memory: VG's
  `vmovdquLoad` and `vmovdquStore`, and "When the source or destination
  operand is a memory operand, the operand must be aligned on a 16 (EVEX.128)
  /32 (EVEX.256)/64 (EVEX.512)-byte boundary", so it faults unless the
  address is a multiple of 16 or 32.
* "PINSRB" (`66 0F 3A 20 /r ib`): `SEL := COUNT[3:0]; MASK := (0FFH << (SEL *
  8)); TEMP := (((SRC[7:0] << (SEL * 8)) AND MASK); DEST := ((DEST AND NOT
  MASK) OR TEMP)`, bits 511:128 unchanged; "PEXTRB" (`66 0F 3A 14 /r ib`):
  the byte `SRC_Offset := imm8[3:0]` of the source to memory; "PEXTRQ" (`66
  REX.W 0F 3A 16 /r ib`): `SRC_Offset := imm8[0]; r64/m64 := (Src >>
  SRC_Offset * 64)`. An index past the register is not modelled: it
  faults.
* "IMUL" (`REX.W 0F AF /r`, `IMUL r64, r/m64`) with a memory source: as
  VG's `execImul` with the quadword at `m` for the register source,
  `TMP_XP := DEST ∗ SRC; DEST := TruncateToOperandSize(TMP_XP)`, CF and OF
  set if the sign-extended result differs from `TMP_XP`, SF and ZF
  undefined; it faults outside the readable regions.
* `pad`: VG's `i`, a `mov`, ALU operation, or shift of registers. "Using
  this prefix [67H] … when operands for the instruction do not reside in
  memory is reserved", SDM Vol. 2, §2.1.1: the model takes the prefix to
  change nothing, as aws-lc's use of it as padding assumes, and `admin/prove
  vg` checks on the CPU. It encodes no other form of `i`.
* `mulxD32`: VG's `mulx` of the memory operand, whose encoding (SDM Vol. 2,
  §2.1.5, "32-bit displacement") changes only the instruction's length.
* "PSHUFD" (VEX.128 encoded version): `DEST[127:0]` as PSHUFD's of `SRC`
  (`shufDwords`), `DEST[MAXVL-1:128] := 0` (`setV .l128`); `SRC` the 16
  bytes at the address, little-endian, with no alignment required.
* "VPXORD" (EVEX.256 encoded version, no write mask): `DEST[i+31:i] :=
  SRC1[i+31:i] BITWISE XOR SRC2[i+31:i]` for each doubleword, `DEST[MAXVL-1:VL]
  := 0`: VG's VEX.256 `vpxor`, which computes the same.
* "VSHUFI64x2" (512-bit form, no write mask): `Select4` of `SRC1` and `SRC2`
  by `imm8` as VSHUFI32x4, the two differing only in the granularity of the
  write mask: VG's `vshufi32x4`.
* "VMOVDQU8" (EVEX.512 encoded version, store form, no write mask):
  `DEST[511:0] := SRC[511:0]`, with no alignment required: VG's
  `vmovdqu32Store`, which stores the same.
* "DEC" (`FF /1`, 32-bit operand): `DEST := DEST – 1` on the low 32 bits,
  zero-extended to 64 (SDM Vol. 1 §3.4.1.1); the CF flag is not affected,
  and OF, SF, and ZF are those of the 32-bit subtraction.
* "PREFETCHh" (`0F 18 /1`, PREFETCHT0): no change. "Fetches the line of data
  from memory that contains the byte specified with the source operand to a
  location in the cache hierarchy"; "a PREFETCHh instruction is merely a
  hint and does not affect program behavior", and it does not fault, so the
  model reads no memory, but it leaks the address as an access does
  (`addrs`), since the line it fetches depends on it.
* `zv`: `ZVOp.exec`, the "EVEX encoded versions" of each with `VL = 512`, no
  write mask and a register `SRC2`, which `ZOp.exec` gives for `zmm0`–`zmm15`
  and the five-bit register specifiers extend to all thirty-two (SDM Vol. 2
  §2.7.1).
* `zbinLoad`: as `ZOp.zbin`, `SRC2` the 64 bytes at the address,
  little-endian (`EVEX.b = 0`: no broadcast), with no alignment required (the
  EVEX memory forms' exceptions, Type E4, SDM Vol. 2A §2.8, have no alignment
  fault); VPXORD: `DEST[i+31:i] := SRC1[i+31:i] BITWISE XOR SRC2[i+31:i]`.
* "VMOVDQU8" (EVEX.512 encoded versions, `KL = 64`, `VL = 512`): the
  load-form, `FOR j := 0 TO KL-1; i := j * 8; IF k1[j] OR *no writemask*
  THEN DEST[i+7:i] := SRC[i+7:i] ELSE … ; ELSE ; zeroing-masking
  DEST[i+7:i] := 0`, unmasked (`vmovdqu8Load`, the 64 bytes at the address,
  with no alignment required) or zeroing under `k` from memory
  (`vmovdqu8LoadZ`, VG's `loadMasked512B`) or from a register
  (`vmovdqu8MovZ`, the register's bytes `byteMask` enables); and the
  store-form, `IF k1[j] OR *no writemask* THEN DEST[i+7:i] := SRC[i+7:i] ELSE
  *DEST[i+7:i] remains unchanged*` (`vmovdqu8StoreK`, VG's
  `storeMasked512B`). No flags are affected, and a masked access reads or
  writes only the bytes its mask enables (see the opmask registers above).
* "KMOVQ" (`KMOVQ k1, r64`): `DEST[63:0] := SRC[63:0]`; "Flags Affected:
  None".
* "BZHI" (64-bit): `N := SRC2[7:0]; DEST := SRC1; IF (N < OperandSize)
  DEST[OperandSize-1:N] := 0; FI; IF (N > OperandSize - 1) CF := 1 ELSE CF
  := 0 FI`; "ZF, CF and SF flags are updated based on the result. OF flag is
  cleared."
* "VPXORD" (EVEX.128 encoded version, no write mask): `DEST[i+31:i] :=
  SRC1[i+31:i] BITWISE XOR SRC2[i+31:i]`, `DEST[MAXVL-1:VL] := 0`: VG's
  VEX.128 `vpxor`, which computes the same.
* "SAL/SAR/SHL/SHR" and "RCL/RCR/ROL/ROR" (`REX.W C1 /4`, `/5`, `/1 ib`), a
  count of 0: "The count is masked to 6 bits"; "If the count is 0, the
  flags are not affected", and the shift or rotate leaves the operand as it
  is.
* "VZEROALL" (`VEX.256.0F.WIG 77`): in 64-bit mode, `YMM0[MAXVL-1:0] := 0`
  … `YMM15[MAXVL-1:0] := 0`; `zmm16`–`zmm31` unchanged.
* "IMUL" (`0F AF /r`, `IMUL r32, r/m32`) with a register source:
  `TMP_XP := DEST ∗ SRC; DEST := TruncateToOperandSize(TMP_XP)`, the 32-bit
  result zero-extended to 64 (SDM Vol. 1 §3.4.1.1), CF and OF set if the
  sign-extended result differs from `TMP_XP`, SF and ZF undefined.
* "MOVQ" (`VEX.128.66.0F.W1 7E /r`, `VMOVQ r64/m64, xmm1`): "DEST[63:0] :=
  SRC[63:0]", VG's `movqR`.
* "VPBROADCASTQ" (`EVEX.256.66.0F38.W1 7C /r`, from a general-purpose
  register, no write mask): `DEST[i+63:i] := SRC[63:0]` for each quadword
  `j` from 0 to 3, `DEST[MAXVL-1:VL] := 0` (`setVy`).
* "VPCMPQ/VPCMPUQ", VPCMPQ with `(KL, VL) = (4, 256)`, no write mask, a
  register `SRC2`, and `imm8 = 0` (`CMP_OPERATOR := EQ`): `CMP := SRC1[i+63:i]
  OP5 SRC2[i+63:i]; DEST[j] := CMP` for each quadword `j` from 0 to 3, and
  `DEST[MAX_KL-1:KL] := 0`; equality is the same signed or not, so it is
  VG's `cmpUqMask false`, zero-extended. No flags are affected.
* "VPBLENDMD/VPBLENDMQ", VPBLENDMQ with `(KL, VL) = (4, 256)` and a register
  `SRC2`: `IF k1[j] OR *no writemask* THEN DEST[i+63:i] := SRC2[i+63:i] ELSE IF
  *merging-masking* THEN DEST[i+63:i] := SRC1[i+63:i]` for each quadword `j`
  from 0 to 3 (`blendQ`), and `DEST[MAXVL-1:VL] := 0` (`setVy`).
* `rip`: VG's `vbinLoad`, `vbroadcasti128`, `vpternlogd`,
  `vbroadcasti32x4`, `vbroadcasti32x4H`, `vmovdquLoad`, and `evLoad`, and
  `zbinLoad`, their memory operand the first 16, 32, or 64 bytes of the
  static (`static128`, `static256`, `static512`); it faults if the static has fewer.
  VMOVDQA64's operand "must be aligned on a 16 (EVEX.128)/32 (EVEX.256)/64
  (EVEX.512)-byte boundary", which `admin/prove lean` checks of the static
  rind's build emits, as for MOVDQA's. An
  immediate follows the displacement (`RipOp.tail`), and RIP is the address
  of the instruction's end, past it. In 64-bit mode ModR/M `mod = 00`, `r/m = 101`
  addresses `RIP + disp32` (SDM Vol. 2 §2.2.1.6, "RIP-Relative Addressing":
  "adding displacement to the 64-bit RIP of the next instruction"), and the
  linker writes `disp32` as `S + A - P` (System V AMD64 psABI §4.4,
  `R_X86_64_PC32`), which with the addend `A = -4` the layout gives, `P` the
  displacement's address and the instruction ending with it, is the
  static's address `S`.
* The padding (`align`, `jmpAlign`): no change. Its bytes are `padding`'s,
  long NOPs, which access no memory (SDM Vol. 2, "NOP": "The memory operand
  form of the instruction allows software to create a byte sequence of “no
  operation” as one instruction"), and the jump's target is the end of the
  padding. -/
def exec : Instr → State → Option State
  -- SDM Vol. 2, SUB r8,r/m8 writes only the low byte. MOVZX r32,r/m8
  -- clears the high 32 bits too. REX selects low instead of high bytes.
  | .sub8Mem d m, s =>
    if d = .rsp then none else
    (s.vg.load8 (s.vg.ea m)).map fun b =>
      let x := s.vg.gpr d
      let a := x.setWidth 8
      let v := a - b
      let y := x.extractLsb' 8 56 ++ v
      { s with vg := (arithFlags s.vg v (decide (a < b)) (subOverflow a b v)).setReg d y }
  | .movzx8Reg d r, s =>
    if d = .rsp then none else some { s with vg := s.vg.setReg d (((s.vg.gpr r).setWidth 8).setWidth 64) }
  | .punpcklbw d r, s =>
    some { s with vg := s.vg.setXmm d (ofBytes fun i =>
      byte (s.vg.xmm (if i % 2 = 0 then d else r)) (i / 2)) }
  | .pshuflw d r order, s =>
    some { s with vg := s.vg.setXmm d (ofWords fun i =>
      word (s.vg.xmm r) (if i < 4 then (order.extractLsb' (2*i) 2).toNat else i)) }
  | .movdMem d m, s =>
    (s.vg.load32 (s.vg.ea m)).map fun w => { s with vg := s.vg.setXmm d (w.setWidth 128) }
  | .rip (.movdqa d) _ ws, s => (static128 ws).map fun v => { s with vg := s.vg.setXmm d v }
  | .endbr64, s => some s
  | .movSym d m, s =>
    if d ≠ .rsp then
      (s.vg.load64 ((Mem.sym m).ea s.vg)).map fun v => { s with vg := s.vg.setReg d v }
    else none
  -- SDM Vol. 2, MUL. RDX is overwritten, so it can supply VG's source operand.
  | .mulMem m, s => (s.vg.load64 (s.vg.ea m)).map fun v =>
    { s with vg := execMul .rdx (s.vg.setReg .rdx v) }
  -- Intel preserves ZF but AMD leaves it undefined, as in s2n-bignum’s x86_BT.
  | .bt r n, s =>
    if n < 64 then some { s with vg := s.vg.setFlags (some ((s.vg.gpr r).getLsbD n)) none none none }
    else none
  | .movRsp r, s => moveSp s (s.vg.gpr r)
  | .notReg d, s => if d ≠ .rsp then some { s with vg := s.vg.setReg d (~~~s.vg.gpr d) } else none
  | .storeImm m v, s =>
    (s.vg.store64 (s.vg.ea m) (v.signExtend 64)).map fun g => { s with vg := g }
  | .orMem m r, s =>
    let a := s.vg.ea m
    let v := s.vg.mem.readW a 64 ||| s.vg.gpr r
    (s.vg.store64 a v).map fun g => { s with vg := arithFlags g v false false }
  | .vpcmpeqq d a b, s =>
    some { s with vg := s.vg.setV .l256 d (eqQ (s.vg.xmm a) (s.vg.xmm b)) (eqQ (s.vg.ymmHi a) (s.vg.ymmHi b)) }
  | .notMem m, s =>
    let a := s.vg.ea m
    (s.vg.store64 a (~~~s.vg.mem.readW a 64)).map fun g => { s with vg := g }
  | .xchg a b, s =>
    if a ≠ .rsp ∧ b ≠ .rsp then
      some { s with vg := (s.vg.setReg a (s.vg.gpr b)).setReg b (s.vg.gpr a) }
    else none
  | .rol d n, s =>
    if d ≠ .rsp ∧ 1 ≤ n ∧ n ≤ 63 then
      let v := (s.vg.gpr d).rotateLeft n
      let c := v.getLsbD 0
      some { s with vg := (s.vg.setFlags (some c) (if n = 1 then some (v.msb != c) else none)
        s.vg.zf s.vg.sf).setReg d v }
    else none
  | .rol32 d n, s =>
    if d ≠ .rsp ∧ 1 ≤ n ∧ n ≤ 31 then
      let v := ((s.vg.gpr d).setWidth 32).rotateLeft n
      let c := v.getLsbD 0
      some { s with vg := (s.vg.setFlags (some c) (if n = 1 then some (v.msb != c) else none)
        s.vg.zf s.vg.sf).setReg32 d v }
    else none
  | .vmovdqu d r, s => some { s with vg := (VOp.vmovdqa .l256 d r).exec s.vg }
  | .vload op d m, s => (op.read s.vg (s.vg.ea m)).map fun v =>
    { s with vg := s.vg.setV .l256 d (v.extractLsb' 0 128) (v.extractLsb' 128 128) }
  | .vstoreQ high m r, s =>
    (s.vg.store64 (s.vg.ea m) (qword (s.vg.xmm r) (if high then 1 else 0))).map fun g => { s with vg := g }
  -- SDM Vol. 2, MOVD/MOVQ. Bits 127:32 clear, bits above 127 stay.
  | .movd d r, s => some { s with vg := s.vg.setXmm d (((s.vg.gpr r).setWidth 32).setWidth 128) }
  -- SDM Vol. 2, MOVHLPS. Only bits 63:0 change, to the source's high half.
  | .movhlps d r, s =>
    some { s with vg := s.vg.setXmm d (qword (s.vg.xmm d) 1 ++ qword (s.vg.xmm r) 1) }
  | .mulD op d a b, s =>
    let lane := fun i => op.eval (s.vg.lane a i) (s.vg.lane b i)
    some { s with vg := s.vg.setV .l256 d (lane 0) (lane 1) }
  -- SDM Vol. 2, MOVSHDUP and MOVSLDUP. Select words 1,1,3,3 or 0,0,2,2.
  | .vmovsdup high d r, s =>
    let lane := fun i => shufDwords (s.vg.lane r i) (if high then 0xf5 else 0xa0)
    some { s with vg := s.vg.setV .l256 d (lane 0) (lane 1) }
  -- SDM Vol. 2, VPBROADCASTD and VPERMQ, with a memory source.
  | .vpbroadcastdLoad d m, s =>
    (s.vg.load32 (s.vg.ea m)).map fun w =>
      let v := ofDwords w w w w
      { s with vg := s.vg.setV .l256 d v v }
  | .vpermqLoad d m order, s =>
    (s.vg.load256 (s.vg.ea m)).map fun x =>
      let v := permQwords x order
      { s with vg := s.vg.setV .l256 d (v.extractLsb' 0 128) (v.extractLsb' 128 128) }
  | .vg i, s => (VG.X86_64.exec i s.vg).map fun g => { s with vg := g }
  | .ps i, s => (VG.X86_64.exec i s.vg).map fun g => { s with vg := g }
  | .stc, s => some { s with vg := { s.vg with cf := some true } }
  | .cmc, s => s.vg.cf.map fun c => { s with vg := { s.vg with cf := some (!c) } }
  | .push r, s =>
    if r = .rsp then none
    else (moveSp s (s.vg.gpr .rsp - 8)).bind fun s' =>
      (s'.vg.store64 (s'.vg.gpr .rsp) (s.vg.gpr r)).map fun g => { s' with vg := g }
  | .pop r, s =>
    if r = .rsp then none
    else (s.vg.load64 (s.vg.gpr .rsp)).bind fun v =>
      (moveSp s (s.vg.gpr .rsp + 8)).map fun s' => { s' with vg := s'.vg.setReg r v }
  | .aluRsp op v, s =>
    if op = .add ∨ op = .sub ∨ op = .and then
      (VG.X86_64.exec (.alu op .rsp (.imm v)) s.vg).bind fun g =>
        moveSp { s with vg := s.vg.setFlags g.cf g.of g.zf g.sf } (g.gpr .rsp)
    else none
  | .lea d m, s => if d = .rsp then none else some { s with vg := s.vg.setReg d (s.vg.ea m) }
  | .lea32 d m, s => if d = .rsp then none else some { s with vg := s.vg.setReg d (BitVec.setWidth 64 (BitVec.setWidth 32 (s.vg.ea m))) }
  | .leaSym d m, s => if d = .rsp then none else some { s with vg := s.vg.setReg d ((Mem.sym m).ea s.vg) }
  | .leaRsp m, s => moveSp s (s.vg.ea m)
  | .neg d, s =>
    let a := s.vg.gpr d
    let r := 0 - a
    some { s with vg := (arithFlags s.vg r (a ≠ 0) (subOverflow 0 a r)).setReg d r }
  | .dec d, s =>
    let a := s.vg.gpr d
    let r := a - 1
    some { s with vg := ({ arithFlags s.vg r false (subOverflow a 1 r) with cf := s.vg.cf }).setReg d r }
  | .inc d, s =>
    let a := s.vg.gpr d
    let r := a + 1
    some { s with vg := ({ arithFlags s.vg r false (addOverflow a 1 r) with cf := s.vg.cf }).setReg d r }
  | .cmov c d r, s => (eval c s.vg).map fun b => if b then { s with vg := s.vg.setReg d (s.vg.gpr r) } else s
  | .sar d n, s =>
    if 1 ≤ n ∧ n ≤ 63 then
      let a := s.vg.gpr d
      let v := a.sshiftRight n
      some { s with vg := (s.vg.setFlags (some (a.getLsbD (n - 1))) (if n = 1 then some false else none)
        (some (v == 0)) (some v.msb)).setReg d v }
    else none
  | .shrd d r n, s =>
    if 1 ≤ n ∧ n ≤ 63 then
      let a := s.vg.gpr d
      let v := (a >>> n) ||| (s.vg.gpr r <<< (64 - n))
      some { s with vg := (s.vg.setFlags (some (a.getLsbD (n - 1))) (if n = 1 then some (v.msb != a.msb) else none)
        (some (v == 0)) (some v.msb)).setReg d v }
    else none
  | .shrd32Self d n, s =>
    if 1 ≤ n ∧ n ≤ 31 then
      let a := (s.vg.gpr d).setWidth 32
      let v := a.rotateRight n
      some { s with vg := (s.vg.setFlags (some (a.getLsbD (n - 1))) (if n = 1 then some (v.msb != a.msb) else none)
        (some (v == 0)) (some v.msb)).setReg32 d v }
    else none
  | .cmpByteZero m, s =>
    (s.vg.load8 (s.vg.ea m)).map fun v => { s with vg := arithFlags s.vg v false false }
  | .movdqaLoad d m, s =>
    let a := s.vg.ea m
    if a.toNat % 16 = 0 then (s.vg.load128 a).map fun v => { s with vg := s.vg.setXmm d v } else none
  | .movdqaStore m r, s =>
    let a := s.vg.ea m
    if a.toNat % 16 = 0 then (s.vg.store128 a (s.vg.xmm r)).map fun g => { s with vg := g } else none
  | .xload op d m, s =>
    let a := m.ea s.vg
    if a.toNat % 16 = 0 then (s.vg.load128 a).map fun v => { s with vg := s.vg.setXmm d (op.eval (s.vg.xmm d) v) }
    else none
  | .vbinSym op .l128 d a m, s => ((s.vg.load128 ((Mem.sym m).ea s.vg)).map fun v =>
    s.vg.setV .l128 d (op.sse.eval (s.vg.lane a 0) v) 0).map fun g => { s with vg := g }
  | .vbinSym op .l256 d a m, s => ((s.vg.load256 ((Mem.sym m).ea s.vg)).map fun v =>
    s.vg.setV .l256 d (op.sse.eval (s.vg.lane a 0) (v.extractLsb' 0 128))
      (op.sse.eval (s.vg.lane a 1) (v.extractLsb' 128 128))).map fun g => { s with vg := g }
  | .vmovdqaLoad .l128 d m, s =>
    let a := m.ea s.vg
    if a.toNat % 16 = 0 then (s.vg.load128 a).map fun v => { s with vg := s.vg.setV .l128 d v 0 } else none
  | .vmovdqaLoad .l256 d m, s =>
    let a := m.ea s.vg
    if a.toNat % 32 = 0 then (s.vg.load256 a).map fun v =>
      { s with vg := s.vg.setV .l256 d (v.extractLsb' 0 128) (v.extractLsb' 128 128) }
    else none
  | .vmovdquLoadD32 d m, s =>
    (VG.X86_64.exec (.vmovdquLoad .l256 d m) s.vg).map fun g => { s with vg := g }
  | .vmovdqaStore .l128 m r, s =>
    let a := s.vg.ea m
    if a.toNat % 16 = 0 then (s.vg.store128 a (s.vg.xmm r)).map fun g => { s with vg := g } else none
  | .vmovdqaStore .l256 m r, s =>
    let a := s.vg.ea m
    if a.toNat % 32 = 0 then (s.vg.store256 a (s.vg.ymm r)).map fun g => { s with vg := g } else none
  | .vmovd d r, s =>
    some { s with vg := s.vg.setV .l128 d ((s.vg.gpr r).setWidth 32 |>.setWidth 128) 0 }
  | .vmovdStore m r, s =>
    (s.vg.store32 (s.vg.ea m) (dword (s.vg.xmm r) 0)).map fun g => { s with vg := g }
  | .vpextrw m r i, s =>
    (s.vg.store16 (s.vg.ea m) (word (s.vg.xmm r) i.val)).map fun g => { s with vg := g }
  | .vpackuswb d a b, s =>
    let lane := fun i => packuswb (s.vg.lane a i) (s.vg.lane b i)
    some { s with vg := s.vg.setV .l256 d (lane 0) (lane 1) }
  | .vpmaddubsw d a b, s =>
    let lane := fun i => maddubsw (s.vg.lane a i) (s.vg.lane b i)
    some { s with vg := s.vg.setV .l256 d (lane 0) (lane 1) }
  | .vpblendvb d a b mask, s =>
    -- SDM Vol. 2, VPBLENDVB selects the second byte iff the mask byte's MSB is set.
    let x := ofBytes fun i => byte (s.vg.xmm (if (byte (s.vg.xmm mask) i).msb then b else a)) i
    some { s with vg := s.vg.setV .l128 d x 0 }
  | .pinsrb d m i, s =>
    if i < 16 then (s.vg.load8 (s.vg.ea m)).map fun b =>
      let mask : BitVec 128 := BitVec.shiftLeft 0xFF (8 * i)
      let byte : BitVec 128 := BitVec.shiftLeft (b.setWidth 128) (8 * i)
      { s with vg := s.vg.setXmm d ((s.vg.xmm d &&& ~~~mask) ||| byte) }
    else none
  | .pextrb m r i, s =>
    if i < 16 then (s.vg.store8 (s.vg.ea m) ((s.vg.xmm r).extractLsb' (8 * i) 8)).map fun g => { s with vg := g }
    else none
  | .pextrq d r i, s =>
    if i < 2 then some { s with vg := s.vg.setReg d ((s.vg.xmm r).extractLsb' (64 * i) 64) } else none
  | .imulMem d m, s => (s.vg.load64 (s.vg.ea m)).map fun b =>
    let t := (s.vg.gpr d).toInt * b.toInt
    let r : BitVec 64 := BitVec.ofInt 64 t
    let o := r.toInt != t
    { s with vg := (s.vg.setFlags (some o) (some o) none none).setReg d r }
  | .pad _ i, s => (VG.X86_64.exec i s.vg).map fun g => { s with vg := g }
  | .mulxD32 hi lo m, s => (VG.X86_64.exec (.mulx hi lo (.mem m)) s.vg).map fun g => { s with vg := g }
  | .vpshufdLoad d m o, s =>
    (s.vg.load128 (s.vg.ea m)).map fun v => { s with vg := s.vg.setV .l128 d (shufDwords v o) 0 }
  | .rip (.vbin op .l128 d a) _ ws, s =>
    (static128 ws).map fun v => { s with vg := s.vg.setV .l128 d (op.sse.eval (s.vg.lane a 0) v) 0 }
  | .rip (.vbin op .l256 d a) _ ws, s =>
    (static256 ws).map fun v =>
      let g := s.vg.setV .l256 d (op.sse.eval (s.vg.lane a 0) (v.extractLsb' 0 128))
        (op.sse.eval (s.vg.lane a 1) (v.extractLsb' 128 128))
      { s with vg := g }
  | .rip (.vbroadcasti128 d) _ ws, s => (static128 ws).map fun v => { s with vg := s.vg.setV .l256 d v v }
  | .rip (.vpternlogd d a n) _ ws, s =>
    (static128 ws).map fun v => { s with vg := s.vg.setV .l128 d (ternlog (s.vg.lane d 0) (s.vg.lane a 0) v n) 0 }
  | .rip (.vbroadcasti32x4 d) _ ws, s => (static128 ws).map fun v => { s with vg := s.vg.setZ d v v v v }
  | .rip (.vmovdqu .l128 d) _ ws, s => (static128 ws).map fun v => { s with vg := s.vg.setV .l128 d v 0 }
  | .rip (.vmovdqu .l256 d) _ ws, s =>
    (static256 ws).map fun v => { s with vg := s.vg.setV .l256 d (v.extractLsb' 0 128) (v.extractLsb' 128 128) }
  | .rip (.vbroadcasti32x4H d) _ ws, s => (static128 ws).map fun v => { s with vg := s.vg.setZH d v v v v }
  | .rip (.zbin op d a) _ ws, s => (static512 ws).map fun v => { s with vg := zbinWith s.vg op d a v }
  | .vpxordY d a b, s => (VG.X86_64.exec (.vop (.vbin .vpxor .l256 d a b)) s.vg).map fun g => { s with vg := g }
  | .vshufi64x2 d a b n, s => (VG.X86_64.exec (.zop (.vshufi32x4 d a b n)) s.vg).map fun g => { s with vg := g }
  | .vmovdqu8Store m r, s => (VG.X86_64.exec (.vmovdqu32Store m r) s.vg).map fun g => { s with vg := g }
  | .dec32 d, s =>
    let a := (s.vg.gpr d).setWidth 32
    let r := a - 1
    some { s with vg := ({ arithFlags s.vg r false (subOverflow a 1 r) with cf := s.vg.cf }).setReg32 d r }
  | .prefetcht0 _, s | .align _, s | .jmpAlign _, s => some s
  | .zv op, s => some { s with vg := op.exec s.vg }
  | .zbinLoad op d a m, s => (s.vg.load512 (s.vg.ea m)).map fun v => { s with vg := zbinWith s.vg op d a v }
  | .vmovdqu8Load d m, s => (s.vg.load512 (s.vg.ea m)).map fun v => { s with vg := setZv s.vg d v }
  | .vmovdqu8LoadZ d k m, s =>
    (s.vg.loadMasked512B (s.vg.ea m) (s.k k)).map fun v => { s with vg := setZv s.vg d v }
  | .vmovdqu8StoreK m k r, s =>
    (s.vg.storeMasked512B (s.vg.ea m) (s.k k) (zval s.vg r)).map fun g => { s with vg := g }
  | .vmovdqu8MovZ d r k, s => some { s with vg := setZv s.vg d (zval s.vg r &&& byteMask (s.k k)) }
  | .kmovq k r, s => some { s with k := fun k' => if k' = k then s.vg.gpr r else s.k k' }
  | .bzhi d r n, s =>
    let i := (s.vg.gpr n).toNat % 256
    let v := if i < 64 then s.vg.gpr r &&& BitVec.allOnes 64 >>> (64 - i) else s.vg.gpr r
    some { s with vg := (s.vg.setFlags (some (63 < i)) (some false) (some (v == 0)) (some v.msb)).setReg d v }
  | .vpxordX d a b, s => (VG.X86_64.exec (.vop (.vbin .vpxor .l128 d a b)) s.vg).map fun g => { s with vg := g }
  | .shift0 _ _, s => some s
  | .vzeroall, s => some { s with vg := { s.vg with xmm := fun _ => 0, ymmHi := fun _ => 0, zmmHi := fun _ => 0 } }
  | .imul32 d r, s =>
    let t := ((s.vg.gpr d).setWidth 32).toInt * ((s.vg.gpr r).setWidth 32).toInt
    let v : BitVec 32 := BitVec.ofInt 32 t
    let o := v.toInt != t
    some { s with vg := (s.vg.setFlags (some o) (some o) none none).setReg32 d v }
  | .vmovqR d r, s => (VG.X86_64.exec (.movqR d r) s.vg).map fun g => { s with vg := g }
  | .rip (.vmovdqa64 d) _ ws, s => (static256 ws).map fun v => { s with vg := s.vg.setVy d v }
  | .vpbroadcastqR d r, s =>
    let q := s.vg.gpr r
    some { s with vg := s.vg.setVy d (q ++ q ++ q ++ q) }
  | .vpcmpqEq k a b, s =>
    let m := (cmpUqMask false (s.vg.vy a) (s.vg.vy b)).setWidth 64
    some { s with k := fun k' => if k' = k then m else s.k k' }
  | .vpblendmq d k a b, s => some { s with vg := s.vg.setVy d (blendQ (s.k k) (s.vg.vy a) (s.vg.vy b)) }

/-- The addresses an instruction accesses: VG's for its own, and for the
others the quadword a push stores, a pop loads or a `not` complements,
the bytes a `movdqa`, `vmovdqa`, `vmovdqu8`, `vmovq`, `vmovhpd`, `vpshufd`,
`pinsrb`, or `pextrb` moves, the memory operand an
`imul`, a `mulx`, or an SSE, AVX, or AVX-512 instruction reads, or the byte a
`prefetcht0` names, each at its start, as
VG's, and with a masked access its mask, as VG's `kLoad8` leaks; and a `rip` static's offset, 0, as VG's table instructions leak: the
static's address does not depend on the data. -/
def addrs : Instr → State → List Addr
  | .storeImm m _, s | .orMem m _, s => [s.vg.ea m]
  | .vpcmpeqq .., _ => []
  | .sub8Mem _ m, s | .movdMem _ m, s => [s.vg.ea m]
  | .movzx8Reg .., _ | .punpcklbw .., _ | .pshuflw .., _ => []
  | .mulMem m, s | .notMem m, s | .vload _ _ m, s | .vstoreQ _ m _, s => [s.vg.ea m]
  | .movRsp _, _ | .notReg _, _ | .xchg .., _ | .rol .., _ | .rol32 .., _
  | .vmovdqu .., _ | .movhlps .., _ => []
  | .vg i, s | .ps i, s | .pad _ i, s => VG.X86_64.addrs i s.vg
  | .bt .., _ | .endbr64, _ | .movd .., _ | .mulD .., _ | .vmovsdup .., _ => []
  | .vpbroadcastdLoad _ m, s | .vpermqLoad _ m _, s => [s.vg.ea m]
  | .push _, s => [s.vg.gpr .rsp - 8]
  | .pop _, s => [s.vg.gpr .rsp]
  | .vmovdStore m _, s | .vpextrw m _ _, s => [s.vg.ea m]
  | .vmovd .., _ | .vpackuswb .., _ | .vpmaddubsw .., _ | .vpblendvb .., _ => []
  | .cmpByteZero m, s | .movdqaLoad _ m, s | .movdqaStore m _, s | .vpshufdLoad _ m _, s | .imulMem _ m, s
  | .mulxD32 _ _ m, s | .vmovdqaStore _ m _, s | .pinsrb _ m _, s | .pextrb m _ _, s
  | .vmovdqu8Store m _, s | .prefetcht0 m, s | .zbinLoad _ _ _ m, s | .vmovdqu8Load _ m, s => [s.vg.ea m]
  | .vmovdqu8LoadZ _ k m, s | .vmovdqu8StoreK m k _, s => [s.vg.ea m, s.k k]
  | .xload _ _ m, s | .vmovdqaLoad _ _ m, s => [m.ea s.vg]
  | .vmovdquLoadD32 _ m, s => [s.vg.ea m]
  | .movSym _ m, s | .vbinSym _ _ _ _ m, s => [(Mem.sym m).ea s.vg]
  | .rip .., _ => [0]
  | .stc, _ | .cmc, _ | .shrd32Self .., _
  | .aluRsp .., _ | .lea .., _ | .lea32 .., _ | .shift0 .., _ | .leaSym .., _ | .leaRsp _, _ | .neg _, _ | .dec _, _ | .inc _, _
  | .cmov .., _ | .sar .., _ | .shrd .., _ | .pextrq .., _ | .align _, _ | .jmpAlign _, _
  | .vpxordY .., _ | .vshufi64x2 .., _ | .dec32 _, _ | .zv _, _ | .vmovdqu8MovZ .., _ | .kmovq .., _
  | .vzeroall, _ | .imul32 .., _ | .vmovqR .., _
  | .bzhi .., _ | .vpxordX .., _ | .vpbroadcastqR .., _ | .vpcmpqEq .., _ | .vpblendmq .., _ => []

/-- The CPU features beyond the baseline: VG's for its own and for the
forms of VG's instructions here and those `rip` reads a static by, SSE4.1
for `pinsrb`, `pextrb`, and `pextrq`, AVX for `vmovdqa`, `vpshufd`, `vmovd`,
`vpextrw`, `vpblendvb`, `vmovshdup`, `vmovsldup`, `vmovdqu`, `vmovq`, `vmovhpd`,
and `vpinsrq`, AVX2 for 256-bit `vpcmpeqq`, `vpackuswb`, `vpmaddubsw`, `mulD` and the
`vpbroadcastd`, `vpbroadcastq`, `vpermd` and `vpermq` loads,
`mulx`'s for `mulxD32`, AVX-512 F and VL for `vpxord` of `ymm` or `xmm`
registers, F for `vshufi64x2`, BW for `vmovdqu8` to memory, `ZOp.zbin`'s for
`zbinLoad` and its `rip` form, `ZOp`'s for `ZVOp`'s forms, F and BW for the
other forms of `vmovdqu8` and for `kmovq` (SDM Vol. 2, "KMOVW/KMOVB/KMOVQ/KMOVD",
`VEX.L0.F2.0F.W1 92 /r`: AVX512BW, which needs F, as `Instr.requires` in VG's
model says), BMI2 for `bzhi`, AVX-512 F and VL for `vmovdqa64`, `vpbroadcastq`
from a general-purpose register, `vpcmpq`, and `vpblendmq` of `ymm` registers,
and none for the others, which are
x86-64 and SSE baseline instructions. -/
def Instr.requires : Instr → List String
  | .vpcmpeqq .. => ["avx2"]
  | .pad _ (.movqR ..) => ["avx"]
  | .vg i | .ps i | .pad _ i => i.requires
  | .vload .vpbroadcastq .. | .vload (.vpermd _) .. => ["avx2"]
  | .vzeroall | .vmovqR .. | .vmovdqu .. | .vload .. | .vstoreQ .. => ["avx"]
  | .vpshufdLoad .. | .vmovsdup .. | .vmovd .. | .vmovdStore .. | .vpextrw .. | .vpblendvb .. => ["avx"]
  | .vpackuswb .. | .vpmaddubsw .. | .mulD .. | .vpbroadcastdLoad .. | .vpermqLoad .. => ["avx2"]
  | .mulxD32 .. => ["bmi2"]
  | .xload op d _ => (VG.X86_64.Instr.xop (.bin op d d)).requires
  | .vbinSym op l d a _ => (VG.X86_64.Instr.vop (.vbin op l d a a)).requires
  | .vmovdqaLoad .. | .vmovdqaStore .. | .vmovdquLoadD32 .. => ["avx"]
  | .pinsrb .. | .pextrb .. | .pextrq .. => ["sse4.1"]
  | .rip (.vbin op len d a) .. => (VG.X86_64.Instr.vbinLoad op len d a { base := .rax }).requires
  | .rip (.vbroadcasti128 d) .. => (VG.X86_64.Instr.vbroadcasti128 d { base := .rax }).requires
  | .rip (.vpternlogd d a n) .. => (VG.X86_64.Instr.vop (.vpternlogd .l128 d a a n)).requires
  | .rip (.vbroadcasti32x4 d) .. => (VG.X86_64.Instr.vbroadcasti32x4 d { base := .rax }).requires
  | .rip (.vmovdqu l d) .. => (VG.X86_64.Instr.vmovdquLoad l d { base := .rax }).requires
  | .vpxordY .. => ["avx512f", "avx512vl"]
  | .vshufi64x2 .. => ["avx512f"]
  | .vmovdqu8Store .. => ["avx512bw"]
  | .rip (.vbroadcasti32x4H d) .. => (VG.X86_64.Instr.vbroadcasti32x4H d { base := .rax }).requires
  | .rip (.zbin op ..) .. | .zbinLoad op .. | .zv (.bin op ..) =>
    (VG.X86_64.Instr.zop (.zbin op .xmm0 .xmm0 .xmm0)).requires
  | .zv (.vpclmulqdq ..) => (VG.X86_64.Instr.zop (.vpclmulqdq .xmm0 .xmm0 .xmm0 0)).requires
  | .zv (.vpternlogd ..) => (VG.X86_64.Instr.zop (.vpternlogd .xmm0 .xmm0 .xmm0 0)).requires
  | .zv (.vpshufd ..) => (VG.X86_64.Instr.zop (.vpshufd .xmm0 .xmm0 0)).requires
  | .vmovdqu8Load .. | .vmovdqu8LoadZ .. | .vmovdqu8StoreK .. | .vmovdqu8MovZ .. | .kmovq .. =>
    ["avx512f", "avx512bw"]
  | .bzhi .. => ["bmi2"]
  | .vpxordX .. => ["avx512f", "avx512vl"]
  | .rip (.vmovdqa64 _) .. | .vpbroadcastqR .. | .vpcmpqEq .. | .vpblendmq .. => ["avx512f", "avx512vl"]
  | _ => []

/-- SDM Vol. 2, "CALL", near call: `RSP := RSP − 8; Memory[RSP] := RIP`
(`Push(RIP)`, where `RIP` is the address of the next instruction), then the
jump; no flags are affected. As VG's `call`, the return address the next of
the state's unknowns, which nothing constrains; but the stack grows as a
push grows it (`moveSp`), faulting below `lo`, and the store faults outside
`wr`. -/
def call (s : State) : Option State :=
  (moveSp s (s.vg.gpr .rsp - 8)).bind fun s' =>
    (s'.vg.store64 (s'.vg.gpr .rsp) (s.vg.unknowns 0)).map fun g =>
      { s' with vg := { g with unknowns := fun n => g.unknowns (n + 1) } }

/-- SDM Vol. 2, "RET", near return: `RIP := Pop()`, i.e. `RIP :=
Memory[RSP]; RSP := RSP + 8`; no flags are affected. As VG's `ret`, it
returns after the call instruction if `RSP` and the return address at
`[RSP]` are those the call left (`s₁`), and otherwise faults; and the stack
shrinks as `lea rsp` shrinks it (`moveSp`), releasing the return address's
quadword. -/
def ret (s₁ s₂ : State) : Option State :=
  if s₂.vg.gpr .rsp = s₁.vg.gpr .rsp ∧
      s₂.vg.mem.readW (s₂.vg.gpr .rsp) 64 = s₁.vg.mem.readW (s₁.vg.gpr .rsp) 64 then
    moveSp s₂ (s₂.vg.gpr .rsp + 8)
  else none

/-- The model. A direct call (`Code.call`) and its return are `call` and
`ret`, which access the return address's quadword, as VG's do. No program
here makes a frame of VG's kind, so VG's pushes and pops fault. A
function's own return is the `ret` `function` appends, to the return
address its theorem shows it keeps. -/
abbrev isa : ISA where
  State := State
  Instr := Instr
  Cond := Cond
  exec := exec
  addrs := addrs
  eval c s := Rind.X86_64.eval c s.vg
  call := call
  callAddrs s := [s.vg.gpr .rsp - 8]
  ret := ret
  retAddrs s := [s.vg.gpr .rsp]
  writesSp
    | .push _ | .pop _ | .aluRsp .. | .leaRsp _ | .movRsp _ => true
    | _ => false
  push _ _ := none
  pop _ _ _ := none
  requires := Instr.requires
  -- As VG's own models set them (`ISA.ptrEq`): Lean's pointer test at this
  -- model's concrete code type.
  ptrEq := withPtrEq
  ptrEqDec := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl)

/-! ## Machine code -/

/-- LLVM's NOP of `n` bytes, from 1 to 10, as its x86 assembler pads with
for the generic x86-64 CPU (`X86AsmBackend::writeNopData`). -/
def nop : Nat → List Nat
  | 1 => [0x90]
  | 2 => [0x66, 0x90]
  | 3 => [0x0F, 0x1F, 0x00]
  | 4 => [0x0F, 0x1F, 0x40, 0x00]
  | 5 => [0x0F, 0x1F, 0x44, 0x00, 0x00]
  | 6 => [0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00]
  | 7 => [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00]
  | 8 => [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 9 => [0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | _ => [0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- LLVM's padding of `n` bytes: NOPs of 10 bytes, then one of the rest. -/
def padding (n : Nat) : List Nat :=
  if n = 0 then [] else if n ≤ 10 then nop n else nop 10 ++ padding (n - 10)
termination_by n
decreasing_by omega

/-- The bytes from `o` to the next multiple of `n`. -/
def padLen (n o : Nat) : Nat := (n - o % n) % n

/-- A VEX instruction (VG's `Enc.vex`, `W = 0`) whose `r/m` operand is
RIP-relative: ModR/M `mod = 00`, `r/m = 101`, then a zero `disp32` for the
linker to fill, as the last four bytes. -/
def vexRip (pp map l v op r : Nat) : List Nat :=
  let rb := 1 - r / 8 % 2
  let vv := 15 - v % 16
  let tail := [op, (r % 8) <<< 3 ||| 5, 0, 0, 0, 0]
  if map == 1 then [0xC5, rb <<< 7 ||| vv <<< 3 ||| l <<< 2 ||| pp] ++ tail
  else [0xC4, rb <<< 7 ||| 1 <<< 6 ||| 1 <<< 5 ||| map, vv <<< 3 ||| l <<< 2 ||| pp] ++ tail

/-- `mulxD32`'s bytes: VEX's three-byte form (`C4`, `R̄X̄B̄` and map `0F38`,
then `W1`, `vvvv` the low half's register inverted, `L0`, `F2`), `F6`,
ModR/M with `mod = 10`, a SIB for an `rsp` or `r12` base, and the 32-bit
displacement. `none` with an index, which aws-lc's bytes have none of. -/
def mulxD32Bytes (hi lo : Reg) (m : MemOp) : Option (List Nat) :=
  if m.index.isSome then none
  else
    let b := Enc.reg m.base
    let sib := if b % 8 == 4 then [0x24] else []
    some ([0xC4, (1 - Enc.reg hi / 8 % 2) <<< 7 ||| 1 <<< 6 ||| (1 - b / 8 % 2) <<< 5 ||| 2,
      0x80 ||| (15 - Enc.reg lo % 16) <<< 3 ||| 3, 0xF6,
      0x80 ||| (Enc.reg hi % 8) <<< 3 ||| (if sib.isEmpty then b % 8 else 4)] ++ sib ++
      Enc.le 4 (m.disp % 2 ^ 32).toNat)

/-- Request ModR/M mod = 10 from VG with the first displacement too large
for disp8. Only the last four bytes depend on the actual signed disp32. -/
def vmovdquLoadD32Bytes (d : XReg) (m : MemOp) : Option (List Nat) := do
  guard (Enc.fitsI32 m.disp)
  let bs ← Enc.vex 2 1 false 1 0 0x6F (Enc.xreg d) (.mem { m with disp := 128 })
  return bs.take (bs.length - 4) ++ Enc.le 4 (m.disp % 2 ^ 32).toNat

/-- The ModR/M byte of a RIP-relative operand with `reg` field `r` (`mod =
00`, `r/m = 101`, SDM Vol. 2 Table 2-7), then its 32-bit displacement, left 0
for the linker. -/
def ripModRM (r : Nat) : List Nat := [0x05 ||| (r % 8) <<< 3, 0, 0, 0, 0]

/-- `Enc.legacy` with a RIP-relative operand, which sets neither `REX.X` nor
`REX.B`. -/
def ripLegacy (pfx : List Nat) (w : Bool) (op : List Nat) (r : Nat) : List Nat :=
  let bits := (if w then 8 else 0) ||| (r / 8 % 2) <<< 2
  pfx ++ (if bits != 0 then [0x40 ||| bits] else []) ++ op ++ ripModRM r

/-- `Enc.vex` with a RIP-relative operand, whose `X` and `B` are 0, so the
two-byte prefix in map `0F`. -/
def ripVex (pp map l v op r : Nat) : List Nat :=
  let rb := 1 - r / 8 % 2
  let vv := 15 - v % 16
  if map == 1 then [0xC5, rb <<< 7 ||| vv <<< 3 ||| l <<< 2 ||| pp, op] ++ ripModRM r
  else [0xC4, rb <<< 7 ||| 1 <<< 6 ||| 1 <<< 5 ||| map, vv <<< 3 ||| l <<< 2 ||| pp, op] ++ ripModRM r

/-- `Enc.evex` with a RIP-relative operand, whose `X` and `B` are 0, so
`P0`'s `X̄` and `B̄` are 1. -/
def ripEvex (pp map : Nat) (w : Bool) (ll v op r : Nat) : List Nat :=
  let p0 := (1 - r / 8 % 2) <<< 7 ||| 1 <<< 6 ||| 1 <<< 5 ||| (1 - r / 16 % 2) <<< 4 ||| map
  let p1 := (if w then 0x80 else 0) ||| (15 - v % 16) <<< 3 ||| 4 ||| pp
  let p2 := ll <<< 5 ||| (1 - v / 16 % 2) <<< 3
  [0x62, p0, p1, p2, op] ++ ripModRM r

/-- The condition code of a `Jcc` or `CMOVcc` (SDM Vol. 2, "Jcc", `7x cb`,
`0F 8x cd`; "CMOVcc", `0F 4x`): B 2, AE 3, E 4, NE 5, BE 6, A 7, L C, GE D,
LE E, G F; `rcxz` and `rcxnz` have none, so `jcc` lays them out by `jrcxz`
and `cmov` on them does not encode. -/
def Cond.cc : Cond → Nat
  | .vg .b => 2
  | .vg .ae => 3
  | .vg .e => 4
  | .vg .ne => 5
  | .be => 6
  | .a => 7
  | .l => 0xC
  | .ge => 0xD
  | .le => 0xE
  | .g => 0xF
  | .rcxz | .rcxnz => 0

/-- The bytes of an instruction at byte offset `o`: VG's encoding of its own
(`Instr.encode`); `push` `50+rd` and `pop` `58+rd`, with `REX.B` for
`r8`–`r15`; `aluRsp` as VG's `alu` into `rsp`; `lea`, `neg`, `not`, `dec`, `inc`,
`cmov`, `shrd`, `movdqa`, `movd`, `vmovdqa`, `vpshufd`, `pinsrb`, `pextrb`,
`pextrq`, `imul`, `vpxord`, `vshufi64x2`, `vmovdqu8`, and the 32-bit `dec`
as their docs give, in VG's encoder's forms (`Enc.evex`, a store's 8-bit
displacement scaled by 64), and `xload` and `vbinSym` as VG's
encoding of its instruction with a memory operand, in VG's encoder's forms,
a RIP-relative operand's displacement 0 (`ripModRM`); `pad` as `n` bytes
`67` then VG's encoding of its instruction; `vzeroall` (`C5 FC 77`),
`vpbroadcastq` from memory, the 32-bit `imul`, and `vmovq` to a register
as their docs give, in VG's encoder's forms; `mulxD32`'s; `rip`'s as the register forms' VG
encodes (`VBinOp.opc`, "VBROADCAST" `VEX.256.66.0F38.W0 5A /r` and
`EVEX.512.66.0F38.W0 5A /r`, "VPTERNLOGD" `EVEX.128.66.0F3A.W0 25 /r ib`,
"MOVDQU" `VEX.128/256.F3.0F.WIG 6F /r`) with a RIP-relative operand;
`prefetcht0` as "PREFETCHh" gives, in VG's encoder's form; `zv` as VG's
`ZOp.encode` of each, with five-bit register numbers (`Enc.vreg`);
`zbinLoad` as VG's `ZOp.zbin` with the memory operand, its 8-bit
displacement scaled by 64; `kmovq`, `bzhi`, and the masked forms of
`vmovdqu8` as their docs give, in VG's encoder's forms (`Enc.vex`, and
`Enc.evex`'s `aaa` and `z` for a write mask); `rip`'s
`vbroadcasti32x4H` and `zbin` forms as VG's `vbroadcasti32x4H` and `zbinLoad`
with a RIP-relative operand; `rip`'s `vmovdqa64`, `vpbroadcastq` from a
general-purpose register, `vpcmpq` (its opmask in `ModRM.reg`), and
`vpblendmq` as their docs give, in VG's encoder's forms; the
`ps` as `Enc.sse` with no prefix and the packed-single opcode; and the
padding, `none` unless `n` is a power of two up to 64 and the jump's reach
(`EB cb`, at most 127) covers it. -/
def Instr.encode (o : Nat) : Instr → Option (List Nat)
  | .sub8Mem d m =>
    if d = .rsp then none else Enc.legacy [] false [0x2a] (Enc.reg d) (.mem m) (rex := Enc.reg d ≥ 4)
  | .movzx8Reg d r =>
    if d = .rsp then none else
    Enc.legacy [] false [0x0f, 0xb6] (Enc.reg d) (.reg (Enc.reg r)) (rex := Enc.reg r ≥ 4)
  | .punpcklbw d r => Enc.sse 1 1 0x60 (Enc.xreg d) (.reg (Enc.xreg r))
  | .pshuflw d r order => Enc.sse 3 1 0x70 (Enc.xreg d) (.reg (Enc.xreg r)) [order.toNat]
  | .movdMem d m => Enc.sse 1 1 0x6e (Enc.xreg d) (.mem m)
  | .rip (.movdqa d) .. => some (ripLegacy [0x66] false [0x0f, 0x6f] (Enc.xreg d))
  | .movRsp r => Enc.legacy [] true [0x89] (Enc.reg r) (.reg (Enc.reg .rsp))
  | .notReg d => if d ≠ .rsp then Enc.legacy [] true [0xf7] 2 (.reg (Enc.reg d)) else none
  | .storeImm m v => Enc.legacy [] true [0xC7] 0 (.mem m) (Enc.le 4 v.toNat)
  | .orMem m r => Enc.legacy [] true [0x09] (Enc.reg r) (.mem m)
  | .vpcmpeqq d a b => Enc.vex 1 2 false 1 (Enc.xreg a) 0x29 (Enc.xreg d) (.reg (Enc.xreg b))
  | .notMem m => Enc.legacy [] true [0xf7] 2 (.mem m)
  | .xchg a b =>
    if a ≠ .rsp ∧ b ≠ .rsp then Enc.legacy [] true [0x87] (Enc.reg a) (.reg (Enc.reg b)) else none
  | .rol d n =>
    if d = .rsp then none
    else if n = 1 then Enc.legacy [] true [0xd1] 0 (.reg (Enc.reg d))
    else if 1 < n ∧ n ≤ 63 then Enc.legacy [] true [0xc1] 0 (.reg (Enc.reg d)) [n] else none
  | .rol32 d n =>
    if d = .rsp then none
    else if n = 1 then Enc.legacy [] false [0xd1] 0 (.reg (Enc.reg d))
    else if 1 < n ∧ n ≤ 31 then Enc.legacy [] false [0xc1] 0 (.reg (Enc.reg d)) [n] else none
  | .vmovdqu d r => Enc.vex 2 1 false 1 0 0x6f (Enc.xreg d) (.reg (Enc.xreg r))
  | .vload .vmovq d m => Enc.vex 2 1 false 0 0 0x7e (Enc.xreg d) (.mem m)
  | .vload (.vpinsrq r n) d m => Enc.vex 1 3 true 0 (Enc.xreg r) 0x22 (Enc.xreg d) (.mem m) [n.toNat]
  | .vload .vpbroadcastq d m => Enc.vex 1 2 false 1 0 0x59 (Enc.xreg d) (.mem m)
  | .vload (.vpermd i) d m => Enc.vex 1 2 false 1 (Enc.xreg i) 0x36 (Enc.xreg d) (.mem m)
  | .vstoreQ high m r => Enc.vex 1 1 false 0 0 (if high then 0x17 else 0xd6) (Enc.xreg r) (.mem m)
  | .vg i => i.encode.map List.flatten
  | .ps (.movdquLoad d m) => Enc.sse 0 1 0x10 (Enc.xreg d) (.mem m)
  | .ps (.movdquStore m r) => Enc.sse 0 1 0x11 (Enc.xreg r) (.mem m)
  | .ps (.xop (.bin .pxor d r)) => Enc.sse 0 1 0x57 (Enc.xreg d) (.reg (Enc.xreg r))
  | .ps _ => none
  | .movSym d _ => if d = .rsp then none else some (ripLegacy [] true [0x8B] (Enc.reg d))
  | .mulMem m => Enc.legacy [] true [0xF7] 4 (.mem m)
  | .bt r n => if n < 64 then Enc.legacy [] true [0x0F, 0xBA] 4 (.reg (Enc.reg r)) [n] else none
  | .stc => some [0xf9]
  | .cmc => some [0xf5]
  | .push r => some (Enc.plusReg false [] 0x50 (Enc.reg r))
  | .pop r => some (Enc.plusReg false [] 0x58 (Enc.reg r))
  | .endbr64 => some [0xf3, 0x0f, 0x1e, 0xfa]
  | .movd d r => Enc.sse 1 1 0x6e (Enc.xreg d) (.reg (Enc.reg r))
  | .movhlps d r => Enc.sse 0 1 0x12 (Enc.xreg d) (.reg (Enc.xreg r))
  | .mulD op d a b =>
    let opcode := match op with | .vpmuldq => 0x28 | .vpmulld => 0x40
    Enc.vex 1 2 false 1 (Enc.xreg a) opcode (Enc.xreg d) (.reg (Enc.xreg b))
  | .vmovsdup high d r =>
    Enc.vex 2 1 false 1 0 (if high then 0x16 else 0x12) (Enc.xreg d) (.reg (Enc.xreg r))
  | .vpbroadcastdLoad d m => Enc.vex 1 2 false 1 0 0x58 (Enc.xreg d) (.mem m)
  | .vpermqLoad d m order => Enc.vex 1 3 true 1 0 0x00 (Enc.xreg d) (.mem m) [order.toNat]
  | .aluRsp op v => Enc.alu true op .rsp (.imm v)
  | .cmov (.rcxz) .. | .cmov (.rcxnz) .. => none
  | .cmov c d r => Enc.legacy [] true [0x0F, 0x40 + c.cc] (Enc.reg d) (Enc.RM.reg (Enc.reg r))
  | .leaSym d _ => some (ripLegacy [] true [0x8D] (Enc.reg d))
  | .xload op d (.op m) => let (pp, map, c) := op.opc; Enc.sse pp map c (Enc.xreg d) (.mem m)
  | .xload op d (.sym _) => let (pp, map, c) := op.opc; some (ripLegacy (Enc.ppBytes pp) false (Enc.mapBytes map ++ [c]) (Enc.xreg d))
  | .vbinSym op l d a _ => let (pp, map, c, _) := op.opc; some (ripVex pp map (Enc.len l) (Enc.xreg a) c (Enc.xreg d))
  | .vmovdqaLoad l d (.op m) => Enc.vex 1 1 false (Enc.len l) 0 0x6F (Enc.xreg d) (.mem m)
  | .vmovdqaLoad l d (.sym _) => some (ripVex 1 1 (Enc.len l) 0 0x6F (Enc.xreg d))
  | .vmovdquLoadD32 d m => vmovdquLoadD32Bytes d m
  | .vmovdqaStore l m r => Enc.vex 1 1 false (Enc.len l) 0 0x7F (Enc.xreg r) (.mem m)
  | .vmovd d r => Enc.vex 1 1 false 0 0 0x6E (Enc.xreg d) (.reg (Enc.reg r))
  | .vmovdStore m r => Enc.vex 1 1 false 0 0 0x7E (Enc.xreg r) (.mem m)
  | .vpextrw m r i => Enc.vex 1 3 false 0 0 0x15 (Enc.xreg r) (.mem m) [i.val]
  | .vpackuswb d a b => Enc.vex 1 1 false 1 (Enc.xreg a) 0x67 (Enc.xreg d) (.reg (Enc.xreg b))
  | .vpmaddubsw d a b => Enc.vex 1 2 false 1 (Enc.xreg a) 0x04 (Enc.xreg d) (.reg (Enc.xreg b))
  | .vpblendvb d a b mask =>
    Enc.vex 1 3 false 0 (Enc.xreg a) 0x4C (Enc.xreg d) (.reg (Enc.xreg b)) [Enc.xreg mask <<< 4]
  | .pinsrb d m i => (Enc.ib i).bind fun b => Enc.sse 1 3 0x20 (Enc.xreg d) (.mem m) b
  | .pextrb m r i => (Enc.ib i).bind fun b => Enc.sse 1 3 0x14 (Enc.xreg r) (.mem m) b
  | .pextrq d r i => (Enc.ib i).bind fun b => Enc.sse 1 3 0x16 (Enc.xreg r) (.reg (Enc.reg d)) b (w := true)
  | .lea d m => Enc.legacy [] true [0x8D] (Enc.reg d) (Enc.RM.mem m)
  | .lea32 d m => Enc.legacy [] false [0x8D] (Enc.reg d) (Enc.RM.mem m)
  | .leaRsp m => Enc.legacy [] true [0x8D] (Enc.reg .rsp) (Enc.RM.mem m)
  | .neg d => Enc.legacy [] true [0xF7] 3 (Enc.RM.reg (Enc.reg d))
  | .dec d => Enc.legacy [] true [0xFF] 1 (Enc.RM.reg (Enc.reg d))
  | .inc d => Enc.legacy [] true [0xFF] 0 (Enc.RM.reg (Enc.reg d))
  | .sar d n => if n < 256 then Enc.legacy [] true [0xC1] 7 (Enc.RM.reg (Enc.reg d)) [n] else none
  | .shrd d r n => if n < 256 then Enc.legacy [] true [0x0F, 0xAC] (Enc.reg r) (Enc.RM.reg (Enc.reg d)) [n] else none
  | .shrd32Self d n => do
    Enc.legacy [] false [0x0F, 0xAC] (Enc.reg d) (.reg (Enc.reg d)) (← Enc.ib n)
  | .cmpByteZero m => Enc.legacy [] false [0x80] 7 (.mem m) [0]
  | .movdqaLoad d m => Enc.sse 1 1 0x6F (Enc.xreg d) (Enc.RM.mem m)
  | .movdqaStore m r => Enc.sse 1 1 0x7F (Enc.xreg r) (Enc.RM.mem m)
  | .vpshufdLoad d m n => Enc.vex 1 1 false 0 0 0x70 (Enc.xreg d) (Enc.RM.mem m) [n.toNat]
  | .rip (.vbin op l d a) .. =>
    let (pp, map, c, _) := op.opc
    some (vexRip pp map (Enc.len l) (Enc.xreg a) c (Enc.xreg d))
  | .rip (.vbroadcasti128 d) .. => some (vexRip 1 2 1 0 0x5A (Enc.xreg d))
  | .rip (.vpternlogd d a n) .. => some (ripEvex 1 3 false 0 (Enc.xreg a) 0x25 (Enc.xreg d) ++ [n.toNat])
  | .rip (.vbroadcasti32x4 d) .. => some (ripEvex 1 2 false 2 0 0x5A (Enc.xreg d))
  | .rip (.vmovdqu l d) .. => some (vexRip 2 1 (Enc.len l) 0 0x6F (Enc.xreg d))
  | .prefetcht0 m => Enc.legacy [] false [0x0F, 0x18] 1 (Enc.RM.mem m)
  | .vpxordY d a b => Enc.evex 1 1 false 1 (Enc.xreg a) 0xEF (Enc.xreg d) (.reg (Enc.xreg b))
  | .vshufi64x2 d a b n => Enc.evex 1 3 true 2 (Enc.xreg a) 0x43 (Enc.xreg d) (.reg (Enc.xreg b)) (imm := [n.toNat])
  | .vmovdqu8Store m r => Enc.evex 3 1 false 2 0 0x7F (Enc.xreg r) (.mem m) 64
  | .dec32 d => Enc.legacy [] false [0xFF] 1 (Enc.RM.reg (Enc.reg d))
  | .rip (.vbroadcasti32x4H d) .. => some (ripEvex 1 2 false 2 0 0x5A (Enc.hreg d))
  | .rip (.zbin op d a) .. => let (map, c, w) := op.opc; some (ripEvex 1 map w 2 (Enc.xreg a) c (Enc.xreg d))
  | .zv (.bin op d a b) =>
    let (map, c, w) := op.opc; Enc.evex 1 map w 2 (Enc.vreg a) c (Enc.vreg d) (.reg (Enc.vreg b))
  | .zv (.vpclmulqdq d a b n) =>
    Enc.evex 1 3 false 2 (Enc.vreg a) 0x44 (Enc.vreg d) (.reg (Enc.vreg b)) (imm := [n.toNat])
  | .zv (.vpternlogd d a b n) =>
    Enc.evex 1 3 false 2 (Enc.vreg a) 0x25 (Enc.vreg d) (.reg (Enc.vreg b)) (imm := [n.toNat])
  | .zv (.vpshufd d a n) => Enc.evex 1 1 false 2 0 0x70 (Enc.vreg d) (.reg (Enc.vreg a)) (imm := [n.toNat])
  | .zbinLoad op d a m => let (map, c, w) := op.opc; Enc.evex 1 map w 2 (Enc.xreg a) c (Enc.xreg d) (.mem m) 64
  | .vmovdqu8Load d m => Enc.evex 3 1 false 2 0 0x6F (Enc.vreg d) (.mem m) 64
  | .vmovdqu8LoadZ d k m => Enc.evex 3 1 false 2 0 0x6F (Enc.vreg d) (.mem m) 64 (aaa := k.idx) (z := true)
  | .vmovdqu8StoreK m k r => Enc.evex 3 1 false 2 0 0x7F (Enc.vreg r) (.mem m) 64 (aaa := k.idx)
  | .vmovdqu8MovZ d r k => Enc.evex 3 1 false 2 0 0x6F (Enc.vreg d) (.reg (Enc.vreg r)) (aaa := k.idx) (z := true)
  | .kmovq k r => Enc.vex 3 1 true 0 0 0x92 k.idx (.reg (Enc.reg r))
  | .bzhi d r n => Enc.vex 0 2 true 0 (Enc.reg n) 0xF5 (Enc.reg d) (.reg (Enc.reg r))
  | .vpxordX d a b => Enc.evex 1 1 false 0 (Enc.xreg a) 0xEF (Enc.xreg d) (.reg (Enc.xreg b))
  | .shift0 op r =>
    Enc.legacy [] true [0xC1] (match op with | .ror => 1 | .shl => 4 | .shr => 5) (Enc.RM.reg (Enc.reg r)) [0]
  | .rip (.vmovdqa64 d) .. => some (ripEvex 1 1 true 1 0 0x6F (Enc.vreg d))
  | .vpbroadcastqR d r => Enc.evex 1 2 true 1 0 0x7C (Enc.vreg d) (.reg (Enc.reg r))
  | .vpcmpqEq k a b => Enc.evex 1 3 true 1 (Enc.vreg a) 0x1F k.idx (.reg (Enc.vreg b)) (imm := [0])
  | .vpblendmq d k a b => Enc.evex 1 2 true 1 (Enc.vreg a) 0x64 (Enc.vreg d) (.reg (Enc.vreg b)) (aaa := k.idx)
  | .imulMem d m => Enc.legacy [] true [0x0F, 0xAF] (Enc.reg d) (Enc.RM.mem m)
  | .pad n i =>
    match i with
    | .movqR d r =>
      (Enc.vex 1 1 true 0 0 0x7E (Enc.xreg r) (.reg (Enc.reg d))).map (List.replicate n 0x67 ++ ·)
    | .mov _ (.reg _) | .alu _ _ (.reg _) | .alu _ _ (.imm _) | .shift .. | .vop (.vbin ..) =>
      i.encode.map fun b => List.replicate n 0x67 ++ b.flatten
    | _ => none
  | .vzeroall => some [0xC5, 0xFC, 0x77]
  | .imul32 d r => Enc.legacy [] false [0x0F, 0xAF] (Enc.reg d) (Enc.RM.reg (Enc.reg r))
  | .vmovqR d r => Enc.vex 1 1 true 0 0 0x7E (Enc.xreg r) (.reg (Enc.reg d))
  | .mulxD32 hi lo m => mulxD32Bytes hi lo m
  | .align n => if n ∈ [1, 2, 4, 8, 16, 32, 64] then some (padding (padLen n o)) else none
  | .jmpAlign n =>
    if n ∈ [1, 2, 4, 8, 16, 32, 64] then some ([0xEB, padLen n (o + 2)] ++ padding (padLen n (o + 2)))
    else none

/-- A `jmp` from offset `o` to offset `t`, short (`EB cb`) when the
displacement fits a byte, else near (`E9 cd`), as LLVM's assembler relaxes
it. -/
def jmp (o t : Nat) : List Nat :=
  let d : Int := (t : Int) - (o + 2)
  if -128 ≤ d ∧ d < 128 then [0xEB, (d % 256).toNat]
  else [0xE9] ++ Enc.le 4 (((t : Int) - (o + 5)) % 2 ^ 32).toNat

/-- A branch on `c` from offset `o` to offset `t`: a `Jcc`, short (`7x cb`)
when the displacement fits a byte, else near (`0F 8x cd`), as LLVM's
assembler relaxes it; for `rcxz`, `jrcxz` (`E3 cb`), which has only the
short form, so `none` if it does not reach; and for `rcxnz`, a `jrcxz` past
a `jmp` to `t`. -/
def jcc (c : Cond) (o t : Nat) : Option (List Nat) :=
  let d : Int := (t : Int) - (o + 2)
  match c with
  | .rcxz => if -128 ≤ d ∧ d < 128 then some [0xE3, (d % 256).toNat] else none
  | .rcxnz => let j := jmp (o + 2) t; some ([0xE3, j.length] ++ j)
  | _ =>
    if -128 ≤ d ∧ d < 128 then some [0x70 + c.cc, (d % 256).toNat]
    else some ([0x0F, 0x80 + c.cc] ++ Enc.le 4 (((t : Int) - (o + 6)) % 2 ^ 32).toNat)

/-- The static a RIP-relative operand of an instruction names, whose
displacement is its bytes' last four. -/
def Instr.sym : Instr → Option SymOp
  | .movSym _ m | .leaSym _ m | .xload _ _ (.sym m) | .vbinSym _ _ _ _ m | .vmovdqaLoad _ _ (.sym m) => some m
  | _ => none

/-- The bytes a jump into `c`, laid out from `o`, skips: those of the
padding it begins with, as the assembler puts a label after its `.align`. -/
def entry : Prog isa → Nat → Nat
  | .block (.align n :: _), o => padLen n o
  -- A mid-loop entry starts with the fixed jump, even when its destination is aligned.
  | .seq (.block _) (.ite _ (.loop (.seq (.block _) (.block _)) _) (.block [])), _ => 0
  | .seq a _, o => entry a o
  | .loop b _, o => entry b o
  | _, _ => 0

/-- A relocation the linker resolves in a program's machine code: the byte
offset of the field it fills, its ELF type, the symbol it names, and its
addend. -/
structure Reloc where
  off : Nat
  type : String
  sym : String
  addend : Int
  deriving DecidableEq, Repr

/-- The relocations of an instruction laid out at `o` as `bs`: a
RIP-relative operand's `disp32`, its last four bytes but for an immediate
after it (`RipOp.tail`), `R_X86_64_PC32` against the static (System V AMD64
psABI §4.4, `S + A - P`, `P` the displacement's own address, four bytes and
the immediate's before the instruction's end), with the addend that makes
the address it gives `disp` bytes past the static's start: `-4` for `rip`,
which reads the start, less the immediate's length. -/
def Instr.relocs (o : Nat) (bs : List Nat) : Instr → List Reloc
  | .rip op name _ => [⟨o + bs.length - 4 - op.tail, "R_X86_64_PC32", name, -4 - op.tail⟩]
  | i => (i.sym.map fun m => ⟨o + bs.length - 4, "R_X86_64_PC32", m.name, m.disp - 4⟩).toList

/-- Instructions and relocations of a straight-line block starting at byte offset `o`. -/
def layoutBlock (is : List Instr) (o : Nat) : Option (List Nat × List Reloc) :=
  is.foldlM (init := ([], [])) fun (bs, rs) i =>
    (i.encode (o + bs.length)).map fun b => (bs ++ b, rs ++ i.relocs (o + bs.length) b)

/-- An arm which cannot fall through. Its conditional exit displacement
depends on how much code follows it before the shared continuation. -/
structure ArmLayout where
  stop : Nat
  emit : Nat → Option (List Nat × List Reloc)

/-- The row and block count tests use one shared header. Other loops,
including ChaCha20-Poly1305's compare-immediate tails, repeat the test. -/
def sharedTest : Prog isa → Bool
  | .block [.vg (.alu .cmp _ (.reg _))]
  | .block [.vg (.mov _ (.reg _)), .vg (.alu .sub _ (.reg _)), .vg (.alu .cmp _ (.imm _))] => true
  | _ => false

mutual

/-- The machine code of a program from byte offset `o` on, and its
relocations, as rind's build emits aws-lc's and BoringSSL's text and rind's
own copies of aws-lc's: each instruction's bytes; a do-while loop as its
body then the `Jcc` that branches back to its entry; a loop that tests
the same register against zero at entry and at its tail as a shared
`cmp`/`je` header with a back `jmp`; `if c then t else e` as
a `Jcc` to `t`'s entry, `e`, a `jmp` past `t`, then `t`;
`if c then (nothing) else e` as a `Jcc` past `e`, then `e`. For
`enter; if c then (do head; enter while c)`, share the two identical
entry blocks and tests: jump directly to `enter` on the first iteration,
then branch back to `head` on `c`. The fixed jump emits no leak and the
first outcome of the back edge is exactly the `if`'s. A call of
the function `name` as `call rel32` (`E8 cd`), whose displacement the
linker fills: four zero bytes, as the object holds them, and an
`R_X86_64_PLT32` relocation at their offset against `name` with the addend
`-4`, which makes the target `name`'s start. Each jump is
short where its displacement fits a byte and near otherwise, the first
sizes, short before near and the `Jcc`'s before the `jmp`'s, whose jumps
reach their targets: what LLVM's assembler reaches by relaxing the jumps
that do not reach, from all short. `none` for any other control flow, which
no program here has, and for an instruction that does not encode. -/
def layout : Prog isa → Nat → Option (List Nat × List Reloc)
  | .block is, o => layoutBlock is o
  | .seq (.block enter) (.ite c (.loop (.seq (.block head) (.block enter')) c') (.block [])), o => do
    guard (enter == enter' && c == c')
    [2, 5].firstM fun jm => do
      let p := o + jm
      let (bh, rh) ← layoutBlock head p
      let q := p + bh.length
      let j := jmp o (q + entry (.block enter) q)
      guard (j.length == jm)
      let (be, re) ← layoutBlock enter q
      let back ← jcc c (q + be.length) (p + entry (.block head) p)
      return (j ++ bh ++ be ++ back, rh ++ re)
  | .seq (.block [.vg (.alu .cmp r (.imm ⟨⟨0, _⟩⟩))]) (.ite (.vg .e) (.block [])
      (.loop (.seq body (.block [.vg (.alu .cmp r' (.imm ⟨⟨0, _⟩⟩))])) (.vg .ne))), o => do
    guard (r == r')
    let test ← Instr.encode o (.vg (.alu .cmp r (.imm 0)))
    let p := o + test.length
    [2, 6].firstM fun jc => do
      let (bb, rb) ← layout body (p + jc)
      let q := p + jc + bb.length
      let back := jmp q o
      let exit ← jcc (.vg .e) p (q + back.length)
      guard (exit.length == jc)
      return (test ++ exit ++ bb ++ back, rb)
  -- Unsigned pre-test loops share the header on entry and the back edge.
  -- The repeated branch leaks the complement of the exit test.
  | .seq a b, o => do
    if let .ite (.vg exitCond) (.block []) (.loop (.seq body head') (.vg again)) := b then
      if sharedTest a ∧ a = head' ∧ ((exitCond = .ae ∧ again = .b) ∨ (exitCond = .b ∧ again = .ae)) then
        let (bh, rh) ← layout a o
        let p := o + bh.length
        return ← [2, 6].firstM fun jc => do
          let (bb, rb) ← layout body (p + jc)
          let q := p + jc + bb.length
          let back := jmp q (o + entry a o)
          let exit ← jcc (.vg exitCond) p (q + back.length)
          guard (exit.length == jc)
          return (bh ++ exit ++ bb ++ back, rh ++ rb)
    if let .block [.align n] := b then
      let shared := (layoutArms a o).firstM (m := Option) fun arm => do
        let pad ← Instr.encode arm.stop (.align n)
        let (bs, rs) ← arm.emit (arm.stop + pad.length)
        return (bs ++ pad, rs)
      if let some result := shared then return result
    let (ba, ra) ← layout a o
    let (bb, rb) ← layout b (o + ba.length)
    return (ba ++ bb, ra ++ rb)
  | .loop body c, o => do
    let (bb, rb) ← layout body o
    let j ← jcc c (o + bb.length) (o + entry body o)
    return (bb ++ j, rb)
  | .ite c (.block []) e, o =>
    [2, 4, 6, 7].firstM fun jc => do
      let (be, re) ← layout e (o + jc)
      let j ← jcc c o (o + jc + be.length)
      if j.length = jc then return (j ++ be, re) else none
  | .ite c t e, o => do
    -- A final pre-test loop in the fall-through arm can branch directly
    -- past the taken arm. Its back edge never falls through into that arm.
    if let .seq init (.seq head (.ite (.vg .ae) (.block []) (.loop (.seq body head') (.vg .b)))) := e then
      if sharedTest head ∧ head = head' then
        return ← [(2, 2), (2, 6), (6, 2), (6, 6)].firstM fun (jc, jd) => do
          let (bi, ri) ← layout init (o + jc)
          let p := o + jc + bi.length
          let (bh, rh) ← layout head p
          let q := p + bh.length
          let (bb, rb) ← layout body (q + jd)
          let r := q + jd + bb.length
          let back := jmp r (p + entry head p)
          let u := r + back.length
          let (bt, rt) ← layout t u
          let j ← jcc c o (u + entry t u)
          let k ← jcc (.vg .ae) q (u + bt.length)
          guard (j.length == jc && k.length == jd)
          return (j ++ bi ++ bh ++ k ++ bb ++ back ++ bt, ri ++ rh ++ rb ++ rt)
    -- CTR either enters the pair loop directly or runs one block, then
    -- skips the loop on zero. Share the loop only for identical bodies.
    if let .seq a (.ite d (.block []) t') := e then
      if t = t' then
        return ← [(2, 2), (2, 6), (6, 2), (6, 6)].firstM fun (jc, jd) => do
          let (ba, ra) ← layout a (o + jc)
          let p := o + jc + ba.length
          let (bt, rt) ← layout t (p + jd)
          let j ← jcc c o (p + jd + entry t (p + jd))
          let k ← jcc d p (p + jd + bt.length)
          guard (j.length == jc && k.length == jd)
          return (j ++ ba ++ k ++ bt, ra ++ rt)
    [(2, 2), (2, 5), (4, 2), (4, 5), (6, 2), (6, 5), (7, 2), (7, 5)].firstM fun (jc, jm) => do
      let (be, re) ← layout e (o + jc)
      let p := o + jc + be.length
      let (bt, rt) ← layout t (p + jm)
      let j ← jcc c o (p + jm + entry t (p + jm))
      let k := jmp p (p + jm + bt.length)
      if j.length = jc ∧ k.length = jm then return (j ++ be ++ k ++ bt, re ++ rt) else none
  | .call name _, o => some ([0xE8, 0, 0, 0, 0], [⟨o + 1, "R_X86_64_PLT32", name, -4⟩])
  | _, _ => none
termination_by structural c => c

/-- vpaes key selection. Both sides of every test end in a loop with
the same exit, so there is no jump over the other arm. The loop runs
`head; if ne then (do tail; head while ne)` as `head; je exit; tail; jmp head`.
Every emitted conditional exit thus observes the complement of the
modeled continue bit. The fixed jump discloses nothing. Try both widths
and check the displacement once the aligned exit is known. -/
def layoutArms : Prog isa → Nat → List ArmLayout
  | .ite c t e, o =>
    [2, 6].flatMap fun jc =>
    (layoutArms e (o + jc)).flatMap fun a =>
    (layoutArms t a.stop).filterMap fun b => do
      let j ← jcc c o (a.stop + entry t a.stop)
      guard (j.length == jc)
      return ⟨b.stop, fun exit => do
        let (be, re) ← a.emit exit
        let (bt, rt) ← b.emit exit
        return (j ++ be ++ bt, re ++ rt)⟩
  | .seq init (.seq head (.ite (.vg .ne) (.loop (.seq tail head') (.vg .ne)) (.block []))), o =>
    if head ≠ head' then [] else
    (layout init o).toList.flatMap fun (bi, ri) =>
    let p := o + bi.length
    (layout head p).toList.flatMap fun (bh, rh) =>
    let q := p + bh.length
    [2, 6].filterMap fun jc => do
      let (bt, rt) ← layout tail (q + jc)
      let r := q + jc + bt.length
      let back := jmp r (p + entry head p)
      return ⟨r + back.length, fun exit => do
        let j ← jcc (.vg .e) q exit
        guard (j.length == jc)
        return (bi ++ bh ++ j ++ bt ++ back, ri ++ rh ++ rt)⟩
  | _, _ => []
termination_by structural c => c

end

/-- `rep ret` (`F3 C3`), aws-lc's return. -/
def repRet : List Nat := [0xF3, 0xC3]

/-- `ret` (`C3`), BoringSSL's. -/
def plainRet : List Nat := [0xC3]

/-- Direct calls, each with the body that the execution model runs. -/
def calls : Prog isa → List (String × Prog isa)
  | .seq a b | .ite _ a b => calls a ++ calls b
  | .loop b _ => calls b
  | .call n b => [(n, b)]
  | _ => []

/-- A straight-line helper emitted after its caller, in the same section.
Take the instructions from the calls themselves, so Cosim and execution
see every helper. All calls of the same label must agree exactly. -/
structure Local where
  name : String
  alignment : Nat
  ret : List Nat

/-- Append aligned helper bodies and resolve local E8 displacements from
the byte after the call. External calls and static references keep their
ELF relocations, including those in the helpers. -/
def function (c : Prog isa) (ret : List Nat) (locals : List Local := []) :
    Option (List Nat × List Reloc) := do
  let (body, refs) ← layout c 0
  if locals.isEmpty then return (body ++ ret, refs)
  let mut bytes := body ++ ret
  let mut relocs := refs
  let mut targets : List (String × Nat) := []
  for l in locals do
    guard (!targets.any (·.1 == l.name))
    let .block is :: rest := ((calls c).filter (·.1 == l.name)).map Prod.snd | none
    guard (rest.all fun b => match b with | .block js => is == js | _ => false)
    let pad ← Instr.encode bytes.length (.align l.alignment)
    let start := bytes.length + pad.length
    targets := (l.name, start) :: targets
    let (bs, rs) ← layoutBlock is start
    bytes := bytes ++ pad ++ bs ++ l.ret
    relocs := relocs ++ rs
  let mut external := #[]
  for r in relocs do
    if let some (_, target) := targets.find? (fun t => r.type == "R_X86_64_PLT32" && t.1 == r.sym) then
      let d := (target : Int) - (r.off + 4 : Nat)
      guard (-2 ^ 31 ≤ d ∧ d < 2 ^ 31)
      bytes := bytes.take r.off ++ Enc.le 4 (d % 2 ^ 32).toNat ++ bytes.drop (r.off + 4)
    else
      external := external.push r
  return (bytes, external.toList)

/-- The statics `rip` instructions in `c` read: each its name and words. -/
def statics : Prog isa → List (String × List (BitVec 64))
  | .block is => is.filterMap fun
    | .rip _ name ws => some (name, ws)
    | _ => none
  | .seq a b => statics a ++ statics b
  | .loop b _ | .call _ b => statics b
  | .ite _ t e => statics t ++ statics e
  | _ => []

/-- The statics `prog` reads with an aligned load, each with the alignment it
needs: 16 bytes for MOVDQA, 32 for VMOVDQA64's `ymm` form. -/
def alignedStatics : Prog isa → List (String × Nat)
  | .block is => is.filterMap fun
    | .rip (.movdqa _) name _ => some (name, 16)
    | .rip (.vmovdqa64 _) name _ => some (name, 32)
    | _ => none
  | .seq a b => alignedStatics a ++ alignedStatics b
  | .loop b _ | .call _ b => alignedStatics b
  | .ite _ t e => alignedStatics t ++ alignedStatics e
  | _ => []

end Rind.X86_64
