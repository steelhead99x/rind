module
public import Rind.X86_64.Kraken.Returns
public import Rind.X86_64.Sha1Proof

/-! The integer SHA-1 blocks in the linked text, from the entry through the return. -/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.x86_64

set_option maxRecDepth 100000

theorem sha1_checked : checks { stack := true } Sha1.prog = true := by decide +kernel

theorem sha1_initial : Starts sha1.Pre sha1.witness := ⟨sha1.pre_witness, by decide +kernel⟩

theorem sha1_block_data_order_nohw : Returns { stack := true } Sha1.prog sha1.Pre sha1.Post :=
  (grounded sha1_checked rfl ⟨fun _ h => { h with }, fun _ h => { h with }⟩ sha1_initial (leaf rfl)
    sha1.correct.1).back (Bool.and_eq_true_iff.mp sha1_checked).2 rfl sha1_initial (leaf rfl) (by decide) (by
      intro r hr x hx hy
      simp only [reach, sha1.witness, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [VG.Region.Contains, sha1.witness, sha1.stateAt] at hx hy <;> bv_omega)
    fun p => p.saved _ (by decide)

theorem sha1_block_data_order_nohw_oblivious : Oblivious { stack := true } Sha1.prog sha1.Pre sha1.Pub :=
  oblivious sha1_block_data_order_nohw.toGrounded (by decide +kernel) sha1.correct.2.1 fun _ _ h => h

theorem sha1_block_data_order_nohw_obliviousCall : ObliviousCall { stack := true } Sha1.prog sha1.Pre sha1.Pub :=
  obliviousCall sha1_block_data_order_nohw (by decide +kernel) sha1.correct.2.1 (fun _ _ h => h)
    fun p => p _ (by decide)

/-- info: 'Rind.X86_64.Ground.sha1_block_data_order_nohw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha1_block_data_order_nohw

/-- info: 'Rind.X86_64.Ground.sha1_block_data_order_nohw_obliviousCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha1_block_data_order_nohw_obliviousCall

end Rind.X86_64.Ground
