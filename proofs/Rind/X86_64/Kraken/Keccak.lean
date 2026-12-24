module
public import Rind.X86_64.Kraken.Grounded
public import Rind.X86_64.KeccakPermuteProof
public import Rind.X86_64.KeccakWordsProof

/-! The four-way Keccak permutation, and the transposes that read the digests
of four and of eight interleaved states, in the linked text. -/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.x86_64

set_option maxRecDepth 100000

theorem keccak4x_initial : keccakPermute.Pre keccakPermute.initial := by
  refine ⟨rfl, rfl, by decide, ?_, ?_, ?_, by decide +kernel⟩
  all_goals
    intro x hx hy
    simp [VG.Region.Contains, keccakPermute.tmp, keccakPermute.bufA, keccakPermute.bufK, keccakPermute.aBase,
      keccakPermute.kBase, keccakPermute.initial] at hx hy
    bv_omega

theorem keccak4x_permute :
    Grounded { stack := true } KeccakPermute.prog keccakPermute.Pre keccakPermute.Post :=
  grounded (by decide +kernel) rfl ⟨fun _ h => { h with }, fun _ h => { h with }⟩ (start := keccakPermute.initial)
    ⟨keccak4x_initial, by decide +kernel⟩ (leaf rfl) keccakPermute.permute_correct.1

theorem keccak_digests4 :
    Grounded {} KeccakLanes.digests4 (keccakLanes.Pre 800 128) (keccakLanes.Wrote 4 25 4) :=
  grounded (by decide +kernel) rfl ⟨fun _ h => { h with }, fun _ h => { h with }⟩ (start := keccakLanes.initial 800 128)
    ⟨keccakLanes.initial_pre (by decide) (by decide), by decide +kernel⟩ (leaf rfl) keccakLanes.digests4_correct.1

theorem keccak_digests8 :
    Grounded {} KeccakLanes.digests8 (keccakLanes.Pre 1088 256) (keccakLanes.Wrote 8 17 8) :=
  grounded (by decide +kernel) rfl ⟨fun _ h => { h with }, fun _ h => { h with }⟩ (start := keccakLanes.initial 1088 256)
    ⟨keccakLanes.initial_pre (by decide) (by decide), by decide +kernel⟩ (leaf rfl) keccakLanes.digests8_correct.1

/-- info: 'Rind.X86_64.Ground.keccak4x_permute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak4x_permute

/-- info: 'Rind.X86_64.Ground.keccak_digests4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_digests4

/-- info: 'Rind.X86_64.Ground.keccak_digests8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_digests8

end Rind.X86_64.Ground
