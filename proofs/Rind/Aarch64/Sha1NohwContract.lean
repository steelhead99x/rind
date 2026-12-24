module
public import ArmPilot.Forward
public import ArmPilot.Generated.Execute
public import Rind.HashSpec
public import Rind.Aarch64.Sail
public import Rind.Aarch64.Sha1Layout
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# aws-lc's AArch64 scalar SHA-1 entry point

The assembly consumes a positive count in x2. The zero-block case belongs
to the Rust dispatcher. The code image is separate from Sail's EL0 data
memory. `Sha1NohwRoutine.contract` proves this statement for any image
holding the release words, and `Sha1NohwCheck.lean` checks the release
symbol holds them and runs it.
-/

namespace rind.aarch64.sha1Nohw
open ArmPilot ArmPilot.Routine VG rind.spec

/-- FIPS 180-4 §6.1.2 from the caller's chaining value, without padding. -/
def expected (a : Machine) : List (BitVec 32) :=
  (elements (a.x 1) 64 (a.x 2).toNat).foldl
    (fun h p => sha1.compress h ((elements p 1 64).map a.mem)) (digest a (a.x 0))

/-- The only branch is CBNZ at word 1010, back to word 10. The seven
remaining words include the return. -/
def fetches (a : Machine) : List Addr :=
  elements a.pc 4 10 ++
    (List.replicate (a.x 2).toNat (elements (a.pc + 40) 4 1001)).flatten ++
    elements (a.pc + 4044) 4 7

/-- Public data addresses in Sail order, including both halves of pairs.
The epilogue reloads x29 alone because x30 is never clobbered. -/
def addresses (a : Machine) : List Addr :=
  let frame := a.sp - 96
  let h := elements (a.x 0) 4 5
  elements frame 8 12 ++ h ++
    ((elements (a.x 1) 64 (a.x 2).toNat).flatMap fun p => elements p 8 8 ++ h ++ h) ++
    elements (frame + 16) 8 10 ++ [frame]

/-- Functional result, frame, ABI and public data trace through RET. -/
structure Post (a b : Machine) : Prop where
  hash : digest b (a.x 0) = expected a
  frame : ∀ x, writable a x = false → b.mem x = a.mem x
  stack : b.sp = a.sp
  saved : ∀ i, 18 ≤ i → i ≤ 30 → b.x i = a.x i
  vectors : b.z = a.z
  vl : b.vl = a.vl
  dit : b.dit = a.dit
  ret : b.pc = a.x 30
  trace : b.trace = a.trace ++ addresses a

/-- Total correctness with instruction and data traces fixed by public arguments. -/
def Contract (im : Image) (entry : Addr) : Prop :=
  ∀ a, a.pc = entry → Pre a → ∃ b, SailExec im a (fetches a) b ∧ Post a b

/-- REV32 X turns one little-endian load into two consecutive FIPS words.
The low half is the first word, the high half is extracted by LSR #32. -/
theorem rev32_pair (a : Machine) (r : BitVec 5) (hr : (r.toNat == 31) = false)
    (p : Addr) (h : a.x r.toNat = readLE a.mem p 8) :
    execute (.rev r r 2 1) a = some (a.writeX r.toNat
      (be32 (a.mem (p + 4)) (a.mem (p + 5)) (a.mem (p + 6)) (a.mem (p + 7)) ++
       be32 (a.mem p) (a.mem (p + 1)) (a.mem (p + 2)) (a.mem (p + 3)))) := by
  simp only [execute, run, decode_rev_aarch64_instrs_integer_arithmetic_rev,
    execute_aarch64_instrs_integer_arithmetic_rev, X_read, X_set, hr]
  change some (a.writeX r.toNat (lanes (fun i =>
    (a.x r.toNat).extractLsb'
      ((i / 4 * 4 + 4 - 1 - i % 4) * 8) 8) 7)) = _
  rw [h]
  refine congrArg (fun v => some (a.writeX r.toNat v)) ?_
  have word (x y z w : BitVec 8) : be32 x y z w = BitVec.fromLEBytes [w, z, y, x] := rfl
  simp [lanes, readLE, BitVec.add_assoc, word, BitVec.fromLEBytes]
  bv_decide

/-- At word 1010 the remaining count selects the epilogue or the next block.
This is the actual CBNZ encoding, including its signed PC-relative displacement. -/
theorem loopBranch (a : Machine) (entry : Addr) (pc : a.pc = entry + 4040) :
    step execute 0xb5ff8302 a =
      some { a with pc := if a.x 2 = 0 then entry + 4044 else entry + 40 } := by
  have dec : dispatch 0xb5ff8302 = some (.cbnz 2 523288 1 1) := by rfl
  simp only [step, dec, Option.bind_eq_bind, Option.bind_some]
  simp [Fields.branch]
  simp only [execute, run, decode_cbnz_aarch64_instrs_branch_conditional_compare,
    execute_aarch64_instrs_branch_conditional_compare, X_read]
  change ((if (a.x 2 == 0) == false then do
      let p ← PC_read ()
      BranchTo (p + (-4000)) .BranchType_DIR true
    else BranchNotTaken .BranchType_DIR true) a).map Prod.snd = _
  by_cases h : a.x 2 = 0#64
  · rw [ite_eq_left h, show a.x 2 = 0 from h]
    change some { a with pc := a.pc + 4 } = _
    rw [pc, BitVec.add_assoc]
    rfl
  · rw [ite_eq_right h, show (a.x 2 == 0) = false from beq_eq_false_iff_ne.mpr h]
    change some { a with pc := a.pc + (-4000) } = _
    rw [pc, BitVec.add_assoc]
    rfl

/-- Follow the actual PC, rejecting any divergence from the public trace. -/
def replay (im : Image) (a : Machine) (pcs : List Addr) : Option Machine :=
  pcs.foldlM (fun s pc => do
    guard (s.pc == pc)
    step execute (← im.fetch s.pc) s) a

/-- An accepted trace witnesses instruction-by-instruction execution from the image. -/
theorem replay_sound {im : Image} {a b : Machine} {pcs : List Addr}
    (run : replay im a pcs = some b) : SailExec im a pcs b := by
  induction pcs generalizing a with
  | nil =>
    change some a = some b at run
    cases run
    exact .nil _
  | cons pc pcs ih =>
    simp only [replay, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨m, ⟨_, guardOk, w, fetch, next⟩, tail⟩ := run
    have eq : a.pc = pc := by simpa [guard] using congrArg Option.isSome guardOk
    subst pc
    exact .seq (.word fetch next) (ih tail)

end rind.aarch64.sha1Nohw
