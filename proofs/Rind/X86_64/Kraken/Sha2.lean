module
public import Rind.X86_64.Kraken.Grounded
public import Rind.X86_64.Sha256x8Proof
public import Rind.X86_64.Sha2Proof

/-! The scalar SHA-2 blocks and the eight-way SHA-256 block, in the linked text. -/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.x86_64

set_option maxRecDepth 100000

theorem sha256x8_initial : sha256x8.Pre sha256x8.initial := by
  refine ⟨rfl, rfl, by decide, ?_, ?_, ?_, ?_, ?_, by decide +kernel⟩
  all_goals
    intro x hx hy
    simp [VG.Region.Contains, sha256x8.tmp, sha256x8.bufB, sha256x8.bufD, sha256x8.bufK, sha256x8.initial] at hx hy
    bv_omega

theorem sha256x8_compress :
    Grounded { stack := true } Sha256x8.prog sha256x8.Pre sha256x8.Post :=
  grounded (by decide +kernel) rfl ⟨fun _ h => { h with }, fun _ h => { h with }⟩ (start := sha256x8.initial)
    ⟨sha256x8_initial, by decide +kernel⟩ (leaf rfl) sha256x8.compress_correct.1

theorem sha256_block_data_order_nohw :
    Grounded { symbols := ["K256"], stack := true } (Sha2.prog .scalar256)
      (sha2asm.Pre .scalar256) (sha2asm.Post .scalar256) :=
  grounded (by decide +kernel) rfl ⟨fun _ h => { h with }, fun _ h => { h with }⟩ (start := sha2asm.witness .scalar256)
    ⟨sha2asm.pre_witness _, by decide +kernel⟩ (leaf rfl) sha2asm.sha256_block_data_order_nohw_correct.1

theorem sha512_block_data_order_nohw :
    Grounded { symbols := ["K512"], stack := true } (Sha2.prog .scalar512)
      (sha2asm.Pre .scalar512) (sha2asm.Post .scalar512) :=
  grounded (by decide +kernel) rfl ⟨fun _ h => { h with }, fun _ h => { h with }⟩ (start := sha2asm.witness .scalar512)
    ⟨sha2asm.pre_witness _, by decide +kernel⟩ (leaf rfl) sha2asm.sha512_block_data_order_nohw_correct.1

/-- info: 'Rind.X86_64.Ground.sha256x8_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha256x8_compress

/-- info: 'Rind.X86_64.Ground.sha256_block_data_order_nohw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha256_block_data_order_nohw

/-- info: 'Rind.X86_64.Ground.sha512_block_data_order_nohw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512_block_data_order_nohw

end Rind.X86_64.Ground
