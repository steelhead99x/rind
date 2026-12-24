module
public import Aeneas
public import Rind.Abi
public import Rind.MemoryBytes
@[expose] public section

/-!
# What Rust passes to assembly

**Trusted.** This is the part of a call that every calling convention shares:
which bytes a Rust value occupies, which registers hold the arguments, what
memory the code may use, and how Rust reads the result. `Rind.X86_64.SysV` and
`Rind.Aarch64.Aapcs64` add what each architecture's convention says.

`Rind.CallDescProof` proves that some registers and memory hold any `Operands`,
so no call built on them is impossible (https://github.com/kixel-ai/rind/issues/2552).
-/

open Aeneas.Std VG
namespace rind.abi

/-- The bytes a Rust value occupies: integers are little-endian, and arrays and
slices hold their elements in order. -/
class Layout (α : Type) where
  bytes : α → List (BitVec 8)
export Layout (bytes)
instance {ty} : Layout (UScalar ty) := ⟨(·.bv.toLEBytes)⟩
instance {ty} : Layout (IScalar ty) := ⟨(·.bv.toLEBytes)⟩
instance {α n} [Layout α] : Layout (Aeneas.Std.Array α n) := ⟨(·.val.flatMap bytes)⟩
instance {α} [Layout α] : Layout (Slice α) := ⟨(·.val.flatMap bytes)⟩
instance : Layout Unit := ⟨fun _ => []⟩
/-- Two buffers, in the order the arguments list them. -/
instance {α β} [Layout α] [Layout β] : Layout (α × β) := ⟨fun x => bytes x.1 ++ bytes x.2⟩
/-- A buffer whose final contents Rust never reads. -/
instance {n} : Layout (Vector (BitVec 8) n) := ⟨(·.toList)⟩

/-- What a register holds: an integer, or a pointer to bytes that are shared
and constant (`ref`), the call's alone (`refMut`) or also uninitialized
(`out`), at a multiple of `align`. An `imm32` leaves the rest of its register
unspecified, as both conventions do. -/
inductive Arg where
  | imm (value : BitVec 64)
  | ref (bytes : List (BitVec 8)) (align : ℕ+ := 1)
  | refMut (bytes : List (BitVec 8)) (align : ℕ+ := 1)
  | out (size : Nat) (align : ℕ+ := 1)
  | imm32 (value : BitVec 32)

/-- Register value `p` and memory `m` hold the argument. -/
def Arg.At (m : Mem) (p : BitVec 64) : Arg → Prop
  | imm value => p = value
  | ref bytes align | refMut bytes align => memoryBytes m p bytes.length = bytes ∧ p.toNat % align = 0
  | out _ align => p.toNat % align = 0
  | imm32 value => p.setWidth 32 = value

/-- The most memory the argument needs, with the padding that aligns it. -/
def Arg.room : Arg → Nat
  | imm _ | imm32 _ => 0
  | ref bytes align | refMut bytes align => bytes.length + (align - 1)
  | out size align => size + (align - 1)

variable {R : Type}

def refs (args : List (R × Arg)) (gpr : R → Addr) : List Region := args.filterMap fun
  | (r, .ref bytes _) => some ⟨gpr r, bytes.length⟩
  | _ => none

def refMuts (args : List (R × Arg)) (gpr : R → Addr) : List Region := args.filterMap fun
  | (r, .refMut bytes _) => some ⟨gpr r, bytes.length⟩
  | (r, .out size _) => some ⟨gpr r, size⟩
  | _ => none

def contents (m : Mem) (regions : List Region) : List (BitVec 8) :=
  regions.flatMap fun r => memoryBytes m r.base r.len

/-- What one call of a Rust function passes in the registers `R` and lets the
code use. The function's result, `α`, is its mutable buffers' final contents. -/
structure Operands (R α : Type) [Layout α] where
  args : List (R × Arg)
  /-- How many bytes below the stack pointer the code may use. -/
  stack : Nat := 0
  /-- The general registers the code may change: `volatile` for a function. -/
  clobbers : List R
  -- The registers are distinct, memory has room for everything, and any final
  -- bytes are some result.
  regs : (args.map (·.1)).Nodup := by simp
  fits : stack < 2 ^ 64 ∧ stack + (args.map (·.2.room)).sum ≤ 2 ^ 64 := by simp [Arg.room] <;> scalar_tac
  onto : ∀ m gpr, ∃ r : α, bytes r = contents m (refMuts args gpr)

namespace Operands
variable {α : Type} [Layout α] (d : Operands R α) (gpr : R → Addr) (sp : Addr) (m : Mem)

/-- The memory only the call uses: its stack, then its mutable buffers. -/
def owned : List Region := ⟨sp - BitVec.ofNat 64 d.stack, d.stack⟩ :: refMuts d.args gpr

/-- The registers and memory hold the arguments, and nothing overlaps what the call owns. -/
structure Passed : Prop where
  args : ∀ a ∈ d.args, a.2.At m (gpr a.1)
  owned : (d.owned gpr sp).Pairwise Region.Disjoint
  shared : ∀ r ∈ refs d.args gpr, ∀ w ∈ d.owned gpr sp, r.Disjoint w

/-- `gpr` is from the entry and `m` from the exit. -/
def Returned (r : α) : Prop := bytes r = contents m (refMuts d.args gpr)

end Operands
end rind.abi
