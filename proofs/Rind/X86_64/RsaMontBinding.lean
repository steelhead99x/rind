module
public import Rind.AssemblyAxiom
public import Rind.Spec
public import Rind.X86_64.FunsExternal
public import Rind.X86_64.LinuxBuild
public import Rind.X86_64.Mul4xProof
public import Rind.X86_64.Mulx4xProof
public import Rind.X86_64.Sqr8xInternal
public import Rind.X86_64.Sqrx8xInternal
@[expose] public section

open Aeneas Aeneas.Std Rind.AssemblyAxiom VG VG.X86_64
open rind.spec rind.x86_64.asm rind.x86_64.mul4x

namespace rind.x86_64.montBinding

/-!
`admin/prove` checks which System V calls each wrapper makes and where its
pointer and width arguments come from. Only `z` is mutable. Its borrow keeps
it apart from the operands. The routine's own stack and the caller's
`n0` word are distinct from the live caller buffers. The width and length
assertions precede the calls. `sqr8x` leaves the third ABI argument unused.
-/

def mul4xCall (z x y m : Slice U64) (n0 : U64) := low.x86_64.mont.mul4x_call z x y m n0

def mulx4xCall (z x y m : Slice U64) (n0 : U64) (t : low.x86_64.cpu.HaveBmi2Adx) :=
  low.x86_64.mont.mulx4x_call z x y m n0 t

def sqr8xCall (z x m : Slice U64) (n0 : U64) := low.x86_64.mont.sqr8x_call z x m n0

def sqrx8xCall (z x m : Slice U64) (n0 : U64) (t : low.x86_64.cpu.HaveBmi2Adx) :=
  low.x86_64.mont.sqrx8x_call z x m n0 t

/-- SysV operand registers and their caller slices, extracted from the Rust call. -/
structure Operands where
  output : Reg
  modulus : Reg
  inverse : Reg
  width : Reg
  shared : List (Reg × Slice U64)

def abiBinding (z m : Slice U64) (n0 : U64) (s s' : S) (r : Slice U64)
    (operands : Operands) (frameLen addressBits : Nat) (strictEnd : Bool) : Binding :=
  let addr := s.vg.gpr
  let sp := addr .rsp
  let rp := addr operands.output
  let np := addr operands.modulus
  let n0p := addr operands.inverse
  let k := num s
  let width := 8 * k
  let offStack (p : Addr) (len : Nat) :=
    p.toNat + len ≤ 2 ^ 64 ∧ (p.toNat + len ≤ sp.toNat - frameLen ∨ sp.toNat + 8 ≤ p.toNat)
  let read (p : Addr) (len : Nat) : Prop := (⟨p, len⟩ : Region) ∈ s.vg.rd
  let limbs (mem : Mem) (p : Addr) := fun i => mem.readW (p + BitVec.ofNat 64 i * 8#64) 64
  let value (mem : Mem) (p : Addr) : Nat := val (words mem p) k
  let sharedReads := operands.shared.map fun (reg, input) =>
    let p := addr reg
    ⟨Nat, value s.vg.mem p, val (limbs s.vg.mem p) k, wordsNat input.val⟩
  let sharedEntry := operands.shared.flatMap fun (reg, _) =>
    [read (addr reg) width, offStack (addr reg) width]
  let sharedLengths := operands.shared.filterMap fun (reg, input) =>
    if reg = operands.modulus then none else some (input.length = m.length)
  { entry := [∃ rest, s.vg.wr = ⟨sp, 8⟩ :: rest ∧ ⟨rp, width⟩ ∈ rest,
      read n0p 8, s.lo.toNat + frameLen ≤ sp.toNat, sp.toNat + 8 ≤ 2 ^ addressBits,
      offStack n0p 8, offStack rp width,
      rp.toNat + width ≤ np.toNat ∨ np.toNat + width ≤ rp.toNat]
        ++ sharedEntry ++ (if strictEnd then [np.toNat + width < 2 ^ 64] else [])
    frame := [∀ a, width ≤ (a - rp).toNat →
      frameLen ≤ (a - (sp - BitVec.ofNat 64 frameLen)).toNat → s'.vg.mem a = s.vg.mem a,
      (∀ reg ∈ [.rbx, .rbp, .rsp, .r12, .r13, .r14, .r15], s'.vg.gpr reg = addr reg) ∧
        s'.vg.mem.readW sp 64 = s.vg.mem.readW sp 64 ∧
        s'.vg.mxcsr.extractLsb' 6 10 = s.vg.mxcsr.extractLsb' 6 10,
      s'.vg.gpr .rax = 1, s'.vg.wr = s.vg.wr, s'.vg.rd = s.vg.rd]
    reads := [⟨Nat, k, (addr operands.width).toNat, m.length⟩,
      ⟨Nat, value s'.vg.mem rp, val (limbs s'.vg.mem rp) k, wordsNat r.val⟩,
      ⟨Nat, (words s.vg.mem np 0).toNat, (limbs s.vg.mem np 0).toNat, wordsNat m.val % 2 ^ 64⟩,
      ⟨Nat, (s.vg.mem.readW n0p 64).toNat, (s.vg.mem.readW n0p 64).toNat, n0.val⟩] ++ sharedReads
    premises := [z.length = m.length] ++ sharedLengths
    pub := ([operands.output] ++ operands.shared.map Prod.fst ++ [operands.inverse, operands.width, .rsp]).map
      fun reg => ⟨_, addr reg⟩ }

def mul4xBinding (call : Slice U64 → Slice U64 → Slice U64 → Operands)
    (z x y m : Slice U64) (n0 : U64) (s s' : S) (r : Slice U64) : Binding :=
  abiBinding z m n0 s s' r (call x y m) (8 * num s + 1104) 64 false

def mulx4xBinding (call : Slice U64 → Slice U64 → Slice U64 → Operands)
    (z x y m : Slice U64) (n0 : U64) (_t : low.x86_64.cpu.HaveBmi2Adx)
    (s s' : S) (r : Slice U64) : Binding :=
  -- Only the BMI2/ADX multiplier still has a different Mach-O object.
  let binding := abiBinding z m n0 s s' r (call x y m) (8 * num s + 248) 64 false
  { binding with premises := LinuxBuild :: binding.premises }

def sqr8xBinding (call : Slice U64 → Slice U64 → Operands)
    (z x m : Slice U64) (n0 : U64) (s s' : S) (r : Slice U64) : Binding :=
  abiBinding z m n0 s s' r (call x m) (48 * num s + 184) 63 true

def sqrx8xBinding (call : Slice U64 → Slice U64 → Operands)
    (z x m : Slice U64) (n0 : U64) (_t : low.x86_64.cpu.HaveBmi2Adx)
    (s s' : S) (r : Slice U64) : Binding :=
  abiBinding z m n0 s s' r (call x m) (48 * num s + 184) 63 false

end rind.x86_64.montBinding
