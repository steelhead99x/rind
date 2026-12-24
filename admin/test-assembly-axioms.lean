import Rind.Aarch64.CompareBridge
import Rind.Aarch64.Sha256HwBinding
import Rind.Aarch64.Sha256Sail

open VG VG.AArch64 Rind.AArch64.Sha256Hw rind.spec
open rind.aarch64.sha256hw ArmPilot.Routine

/-- Weaken the actual postcondition so it additionally permits writes into the shared block slice. -/
structure LoosePost (s s' : Rind.AArch64.State) : Prop where
  state : words8 s'.vg.mem (s.vg.gpr .x0) =
    s2n.hashBlocks (inputBlocks s) (words8 s.vg.mem (s.vg.gpr .x0)) (s.vg.gpr .x2).toNat
  mem : ∀ a, ¬ (stateR s).Contains a 1 → ¬ (frameR s).Contains a 1 →
    ¬ (dataR s).Contains a 1 → s'.vg.mem a = s.vg.mem a
  abi : VG.AArch64.abiPreserved s.vg s'.vg
  x29 : s'.x29 = s.x29

theorem looseFrame :
    (∀ s, Pre s → ∃ t s', SailRun prog s t s' ∧ LoosePost s s') ∧
      SailCT prog Pre Pub ∧ ∃ s, Pre s := by
  obtain ⟨functional, ct, witness⟩ := sha256_block_data_order_hw_sail
  refine ⟨?_, ct, witness⟩
  intro s pre
  obtain ⟨t, s', run, post⟩ := functional s pre
  exact ⟨t, s', run, post.state, fun a h₁ h₂ _ => post.mem a h₁ h₂, post.abi, post.x29⟩

theorem missingWitness :
    (∀ s, Pre s → ∃ t s', SailRun prog s t s' ∧ Post s s') ∧
      SailCT prog Pre Pub :=
  ⟨sha256_block_data_order_hw_sail.1, sha256_block_data_order_hw_sail.2.1⟩

theorem unrelatedWitness :
    (∀ s, Pre s → ∃ t s', SailRun prog s t s' ∧ Post s s') ∧
      SailCT prog Pre Pub ∧ ∃ _s : Rind.AArch64.State, True := by
  obtain ⟨functional, ct, s, _⟩ := sha256_block_data_order_hw_sail
  exact ⟨functional, ct, s, trivial⟩

theorem unrelatedConstantTime :
    (∀ s, Pre s → ∃ t s', SailRun prog s t s' ∧ Post s s') ∧
      SailCT prog (fun _ => False) Pub ∧ ∃ s, Pre s :=
  ⟨sha256_block_data_order_hw_sail.1,
    by intro _ _ _ _ _ _ _ impossible; exact impossible.elim,
    sha256_block_data_order_hw_sail.2.2⟩

/-- A public relation no pair of states meets makes any program constant time. -/
theorem vacuousPublic :
    (∀ s, Pre s → ∃ t s', SailRun prog s t s' ∧ Post s s') ∧
      SailCT prog Pre (fun _ _ => False) ∧ ∃ s, Pre s :=
  ⟨sha256_block_data_order_hw_sail.1,
    by intro _ _ _ _ _ _ _ _ _ impossible; exact impossible.elim,
    sha256_block_data_order_hw_sail.2.2⟩

#assembly_axiom "../.tmp/prove/assembly-axioms/loose-frame.lean"
  "Rind.Aarch64.Sha256HwBinding" "rejected"
  "rind::low::aarch64::sha256::sha256_block_data_order_hw"
  looseFrame rind.aarch64.sha256hw.wrapperCall state
  (rind.aarch64.sha256hw.binding .x0 .x1 .x2 64)

#assembly_axiom "../.tmp/prove/assembly-axioms/missing-byte-registration.lean"
  "Rind.Aarch64.Sha256HwBinding" "rejected"
  "rind::low::aarch64::sha256::unregistered"
  rind.aarch64.sha256hw.sha256_block_data_order_hw_sail rind.aarch64.sha256hw.wrapperCall state
  (rind.aarch64.sha256hw.binding .x0 .x1 .x2 64)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-byte-program.lean"
  "Rind.Aarch64.CompareBinding" "rejected"
  "rind::low::aarch64::cpu::ct_compare_bytes"
  rind.aarch64.compare.ct_compare_16_sail rind.aarch64.low.aarch64.cpu.ct_compare_16 _
  (rind.aarch64.compare.fixedBinding .x0 .x1 .x2 .x3 .x0)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-output.lean"
  "Rind.Aarch64.Sha256HwBinding" "rejected"
  "rind::low::aarch64::sha256::sha256_block_data_order_hw"
  rind.aarch64.sha256hw.sha256_block_data_order_hw_sail rind.aarch64.sha256hw.wrapperCall blocks
  (rind.aarch64.sha256hw.binding .x0 .x1 .x2 64)

#assembly_axiom "../.tmp/prove/assembly-axioms/missing-witness.lean"
  "Rind.Aarch64.Sha256HwBinding" "rejected"
  "rind::low::aarch64::sha256::sha256_block_data_order_hw"
  missingWitness rind.aarch64.sha256hw.wrapperCall state
  (rind.aarch64.sha256hw.binding .x0 .x1 .x2 64)

#assembly_axiom "../.tmp/prove/assembly-axioms/unrelated-witness.lean"
  "Rind.Aarch64.Sha256HwBinding" "rejected"
  "rind::low::aarch64::sha256::sha256_block_data_order_hw"
  unrelatedWitness rind.aarch64.sha256hw.wrapperCall state
  (rind.aarch64.sha256hw.binding .x0 .x1 .x2 64)

#assembly_axiom "../.tmp/prove/assembly-axioms/unrelated-constant-time.lean"
  "Rind.Aarch64.Sha256HwBinding" "rejected"
  "rind::low::aarch64::sha256::sha256_block_data_order_hw"
  unrelatedConstantTime rind.aarch64.sha256hw.wrapperCall state
  (rind.aarch64.sha256hw.binding .x0 .x1 .x2 64)

#assembly_axiom "../.tmp/prove/assembly-axioms/vacuous-public.lean"
  "Rind.Aarch64.Sha256HwBinding" "rejected"
  "rind::low::aarch64::sha256::sha256_block_data_order_hw"
  vacuousPublic rind.aarch64.sha256hw.wrapperCall state
  (rind.aarch64.sha256hw.binding .x0 .x1 .x2 64)

#assembly_axiom "../.tmp/prove/assembly-axioms/nonscalar.lean"
  "Rind.Aarch64.Sha256HwBinding" "rejected"
  "rind::low::aarch64::sha256::sha256_block_data_order_hw"
  rind.aarch64.sha256hw.sha256_block_data_order_hw_sail rind.aarch64.sha256hw.wrapperCall _
  (rind.aarch64.sha256hw.binding .x0 .x1 .x2 64)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-register.lean"
  "Rind.Aarch64.CompareBinding" "rejected"
  "rind::low::aarch64::cpu::ct_compare_16"
  rind.aarch64.compare.ct_compare_16_sail rind.aarch64.low.aarch64.cpu.ct_compare_16 _
  (rind.aarch64.compare.fixedBinding .x0 .x1 .x2 .x3 .x1)

-- A theorem about RindIsa's `Exec` cannot stand in for Arm's Sail model.
#assembly_axiom "../.tmp/prove/assembly-axioms/model-execution.lean"
  "Rind.Aarch64.CompareBinding" "rejected"
  "rind::low::aarch64::cpu::ct_compare_16"
  rind.aarch64.compare.ct_compare_16_correct rind.aarch64.low.aarch64.cpu.ct_compare_16 _
  (rind.aarch64.compare.fixedBinding .x0 .x1 .x2 .x3 .x0)

theorem modelLeakage :
    (∀ s, rind.aarch64.compare.FixedPre s → ∃ t s',
      ArmPilot.Routine.SailBlock Rind.AArch64.Compare.fixed s t s' ∧ rind.aarch64.compare.FixedPost s s') ∧
      ConstantTime Rind.AArch64.isa rind.aarch64.compare.FixedPre (fun _ _ => True)
        Rind.AArch64.Compare.fixed ∧ ∃ s, rind.aarch64.compare.FixedPre s :=
  ⟨rind.aarch64.compare.ct_compare_16_sail.1, rind.aarch64.compare.ct_compare_16_correct.2⟩

-- Neither can a leakage claim over `Exec`'s traces.
#assembly_axiom "../.tmp/prove/assembly-axioms/model-leakage.lean"
  "Rind.Aarch64.CompareBinding" "rejected"
  "rind::low::aarch64::cpu::ct_compare_16"
  modelLeakage rind.aarch64.low.aarch64.cpu.ct_compare_16 _
  (rind.aarch64.compare.fixedBinding .x0 .x1 .x2 .x3 .x0)

-- The closed linkage table must itself reject a swapped ABI register, even
-- before the proof generator checks the wrapper against its source theorem.
def wrongLinkage := assembly_call% "rind::low::aarch64::cpu::ct_compare_16"
  rind.aarch64.low.aarch64.cpu.ct_compare_16 _
  (rind.aarch64.compare.fixedBinding .x1 .x0 .x2 .x3 .x0)
