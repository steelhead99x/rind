module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Argon2
import Rind.BvAxioms
-- `#bv_axioms` reads the Sail lift's `bv_decide` certificates in these modules.
import all ArmPilot.Bignum
import all ArmPilot.Branch
import all ArmPilot.Carry
import all ArmPilot.Copy
import all ArmPilot.CopyWords
import all ArmPilot.Data
import all ArmPilot.DataWords
import all ArmPilot.Encode
import all ArmPilot.FallbackWords
import all ArmPilot.Group
import all ArmPilot.GroupWords
import all ArmPilot.ImmediateWords
import all ArmPilot.Lanes
import all ArmPilot.Link
import all ArmPilot.Masks
import all ArmPilot.Mix
import all ArmPilot.MixedWords
import all ArmPilot.MontWords
import all ArmPilot.PairWords
import all ArmPilot.Permute
import all ArmPilot.Rust
import all ArmPilot.Sha
import all ArmPilot.Shift
import all ArmPilot.Simd
import all ArmPilot.Symbol
import all ArmPilot.Transfer
import all ArmPilot.TransferWords
import all ArmPilot.Vector
import all ArmPilot.VectorWords
import all Rind.Aarch64.Argon2Rounds
import all Rind.Aarch64.Argon2Memory
import all Rind.Aarch64.Argon2Stores
import all Rind.Aarch64.Generated.CompareBytes
@[expose] public section
set_option rind.requireWitness true

open Aeneas Aeneas.Std
open rind.aarch64.argon2
namespace Rind.Argon2.Aarch64.witness

private abbrev block := Array.repeat 128#usize 0#u64

theorem compress : hypotheses_of% Rind.Argon2.Aarch64.compress_spec :=
  ⟨false, block, block, none, trivial⟩

private def entry : Rind.AArch64.State where
  x29 := 0
  vg := {
    gpr := fun
      | .x0 => 3072 | .x1 => 1024 | .x2 => 2048
      | _ => 0
    sp := 8192
    mem := fun _ => 0
    rd := [⟨1024,2048⟩]
    wr := [⟨3072,1024⟩, ⟨6064,2128⟩] }

private theorem zero (a : VG.Addr) : bytes entry.vg.mem a block := by
  intro i hi
  rw [getElem!_pos _ _ (by simp; omega)]
  simp only [block, Array.repeat_val, List.getElem_replicate]
  simp only [entry, VG.Mem.read]
  decide +kernel

/-- `sail` is a conjunction, so this covers only the choice of program.
`machine` satisfies the clauses' shared `Layout`. Nothing
here exhibits a loaded image or a related pair of Sail machines. -/
theorem sail : hypotheses_of% rind.aarch64.argon2.sail := ⟨false, trivial⟩

theorem machine : hypotheses_of% rind.aarch64.argon2.correct := by
  refine ⟨false, block, block, none, entry, ?_, trivial⟩
  refine ⟨zero _, zero _, by simp, rfl, ?_, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl <;> decide +kernel
  · intro r hr
    have sep (p : VG.Addr) (hp : p.toNat ≤ 3072) :
        VG.Region.Disjoint ⟨6064,2128⟩ ⟨p,1024⟩ := by
      intro a ha hb
      simp only [VG.Region.Contains] at ha hb
      bv_omega
    simp at hr
    rcases hr with rfl|rfl|rfl <;> apply sep <;> decide +kernel

end Rind.Argon2.Aarch64.witness

/-- info: Rind.Argon2.Aarch64.witness.machine witnesses rind.aarch64.argon2.correct; outside facts: [] -/
#guard_msgs in
#check_witness rind.aarch64.argon2.correct using Rind.Argon2.Aarch64.witness.machine
#bv_axioms rind.aarch64.argon2.correct

/-- info: Rind.Argon2.Aarch64.witness.sail witnesses rind.aarch64.argon2.sail; outside facts: [] -/
#guard_msgs in
#check_witness rind.aarch64.argon2.sail using Rind.Argon2.Aarch64.witness.sail
#bv_axioms rind.aarch64.argon2.sail

/-- info: Rind.Argon2.Aarch64.witness.compress witnesses Rind.Argon2.Aarch64.compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Aarch64.compress_spec using Rind.Argon2.Aarch64.witness.compress
#bv_axioms Rind.Argon2.Aarch64.compress_spec rind.aarch64.aapcs64_call.argon2

/-- info: rind.witness.noArguments witnesses Rind.Argon2.Aarch64.dispatch_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Aarch64.dispatch_spec using rind.witness.noArguments
#bv_axioms Rind.Argon2.Aarch64.dispatch_spec rind.aarch64.aapcs64_call.argon2

/-- info: Rind.Argon2.apiWitness witnesses Rind.Argon2.Aarch64.derive_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Aarch64.derive_spec using Rind.Argon2.apiWitness
#bv_axioms Rind.Argon2.Aarch64.derive_spec rind.aarch64.aapcs64_call.argon2

/-- info: Rind.Argon2.apiWitness witnesses Rind.Argon2.Aarch64.verify_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Aarch64.verify_spec using Rind.Argon2.apiWitness
#bv_axioms Rind.Argon2.Aarch64.verify_spec rind.aarch64.aapcs64_call.argon2
  rind.aarch64.aapcs64_call.compare rind.aarch64.ct_compare_bytes_spec_generated
