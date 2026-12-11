import Rind.Aarch64.Sha256HwBinding

open VG VG.AArch64 Rind.AArch64.Sha256Hw rind.spec
open rind.aarch64.sha256hw

/-- Weaken the actual postcondition so it additionally permits writes into the shared block slice. -/
structure LoosePost (s s' : Rind.AArch64.State) : Prop where
  state : words8 s'.vg.mem (s.vg.gpr .x0) =
    s2n.hashBlocks (inputBlocks s) (words8 s.vg.mem (s.vg.gpr .x0)) (s.vg.gpr .x2).toNat
  mem : ∀ a, ¬ (stateR s).Contains a 1 → ¬ (frameR s).Contains a 1 →
    ¬ (dataR s).Contains a 1 → s'.vg.mem a = s.vg.mem a
  abi : VG.AArch64.abiPreserved s.vg s'.vg
  x29 : s'.x29 = s.x29

theorem looseFrame :
    (∀ s, Pre s → ∃ t s', Exec Rind.AArch64.isa prog s t s' ∧ LoosePost s s') ∧
      ConstantTime Rind.AArch64.isa Pre Pub prog ∧ ∃ s, Pre s := by
  obtain ⟨functional, ct, witness⟩ := sha256_block_data_order_hw_correct
  refine ⟨?_, ct, witness⟩
  intro s pre
  obtain ⟨t, s', run, post⟩ := functional s pre
  exact ⟨t, s', run, post.state, fun a h₁ h₂ _ => post.mem a h₁ h₂, post.abi, post.x29⟩

theorem missingWitness :
    (∀ s, Pre s → ∃ t s', Exec Rind.AArch64.isa prog s t s' ∧ Post s s') ∧
      ConstantTime Rind.AArch64.isa Pre Pub prog :=
  ⟨sha256_block_data_order_hw_correct.1, sha256_block_data_order_hw_correct.2.1⟩

theorem unrelatedWitness :
    (∀ s, Pre s → ∃ t s', Exec Rind.AArch64.isa prog s t s' ∧ Post s s') ∧
      ConstantTime Rind.AArch64.isa Pre Pub prog ∧ ∃ _s : Rind.AArch64.State, True := by
  obtain ⟨functional, ct, s, _⟩ := sha256_block_data_order_hw_correct
  exact ⟨functional, ct, s, trivial⟩

theorem unrelatedConstantTime :
    (∀ s, Pre s → ∃ t s', Exec Rind.AArch64.isa prog s t s' ∧ Post s s') ∧
      ConstantTime Rind.AArch64.isa (fun _ => False) Pub prog ∧ ∃ s, Pre s :=
  ⟨sha256_block_data_order_hw_correct.1,
    fun _ _ _ _ _ _ impossible => impossible.elim,
    sha256_block_data_order_hw_correct.2.2⟩

/-- A public relation no pair of states meets makes any program constant time. -/
theorem vacuousPublic :
    (∀ s, Pre s → ∃ t s', Exec Rind.AArch64.isa prog s t s' ∧ Post s s') ∧
      ConstantTime Rind.AArch64.isa Pre (fun _ _ => False) prog ∧ ∃ s, Pre s :=
  ⟨sha256_block_data_order_hw_correct.1,
    fun _ _ _ _ _ _ _ _ impossible => impossible.elim,
    sha256_block_data_order_hw_correct.2.2⟩

#assembly_axiom "../.tmp/prove/assembly-axioms/loose-frame.lean"
  "Rind.Aarch64.Sha256HwBinding" "rejected"
  "rind::low::aarch64::sha256::sha256_block_data_order_hw"
  looseFrame rind.aarch64.sha256hw.wrapperCall state
  (rind.aarch64.sha256hw.binding .x0 .x1 .x2 64)

#assembly_axiom "../.tmp/prove/assembly-axioms/missing-byte-registration.lean"
  "Rind.Aarch64.Sha256HwBinding" "rejected"
  "rind::low::aarch64::sha256::unregistered"
  rind.aarch64.sha256hw.sha256_block_data_order_hw_correct rind.aarch64.sha256hw.wrapperCall state
  (rind.aarch64.sha256hw.binding .x0 .x1 .x2 64)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-byte-program.lean"
  "Rind.Aarch64.Sha256HwBinding" "rejected"
  "rind::low::aarch64::ghash_neon_armv8::gcm_ghash_neon"
  rind.aarch64.sha256hw.sha256_block_data_order_hw_correct rind.aarch64.sha256hw.wrapperCall state
  (rind.aarch64.sha256hw.binding .x0 .x1 .x2 64)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-output.lean"
  "Rind.Aarch64.Sha256HwBinding" "rejected"
  "rind::low::aarch64::sha256::sha256_block_data_order_hw"
  rind.aarch64.sha256hw.sha256_block_data_order_hw_correct rind.aarch64.sha256hw.wrapperCall blocks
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
