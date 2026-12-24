module
public import Rind.Aarch64.Sha1NohwContract
@[expose] public section

/-!
# aws-lc's AArch64 crypto-extension SHA-1 entry point

`sha1_block_data_order_hw` keeps the chaining value in v0 and v1 and the
round constants in v16–v19, which it loads from rind's `CONST` table through
ADRP and ADD. It consumes a positive count in x2; the zero-block case belongs
to the Rust dispatcher. The code image is separate from Sail's EL0 data
memory, which holds the table. `Sha1HwRoutine.contract` proves this statement
for any image holding the release words with the table's two relocations
resolved, and `Sha1HwCheck.lean` checks the release symbol, its relocations
and the table, and runs it.
-/

namespace rind.aarch64.sha1Hw
open ArmPilot ArmPilot.Routine VG rind.spec

abbrev W := BitVec 32

/-- The only branch is CBNZ at word 110, back to word 9. The four remaining
words include the return. -/
def fetches (a : Machine) : List Addr :=
  elements a.pc 4 9 ++
    (List.replicate (a.x 2).toNat (elements (a.pc + 36) 4 102)).flatten ++
    elements (a.pc + 444) 4 4

/-- Public data addresses in Sail order: the frame, digest and table loads,
every byte of the input, the digest stores and the frame reload. -/
def addresses (a : Machine) (table : Addr) : List Addr :=
  let h := elements (a.x 0) 4 5
  elements (a.sp - 16) 8 2 ++ h ++ elements table 4 16 ++
    ((elements (a.x 1) 64 (a.x 2).toNat).flatMap fun p => elements p 1 64) ++ h ++ [a.sp - 16]

/-- Functional result, frame, ABI and public data trace through RET. The
routine writes v0–v7 and v16–v22 alone among the vector registers. -/
structure Post (a : Machine) (table : Addr) (b : Machine) : Prop where
  hash : sha1Nohw.digest b (a.x 0) = sha1Nohw.expected a
  frame : ∀ x, writable a x = false → b.mem x = a.mem x
  stack : b.sp = a.sp
  saved : ∀ i, 18 ≤ i → i ≤ 30 → b.x i = a.x i
  vectors : ∀ i, (8 ≤ i ∧ i < 16) ∨ 23 ≤ i → b.z i = a.z i
  vl : b.vl = a.vl
  dit : b.dit = a.dit
  ret : b.pc = a.x 30
  trace : b.trace = a.trace ++ addresses a table

/-- Total correctness with instruction and data traces fixed by public arguments. -/
def Contract (im : Image) (entry table : Addr) : Prop :=
  ∀ a, a.pc = entry → Pre a table → ∃ b, SailExec im a (fetches a) b ∧ Post a table b

end rind.aarch64.sha1Hw
