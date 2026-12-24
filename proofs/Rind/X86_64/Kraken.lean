module
public import Rind.X86_64.Kraken.Oblivious
public import Rind.X86_64.Kraken.Routines
public import Rind.X86_64.Kraken.Sample
public import Rind.X86_64.Kraken.Sha1
public meta import Rind.CallBoundary

@[expose] public section
namespace Rind.X86_64.Ground

/-- Each listed routine has both proofs over the text its linked object holds. -/
theorem routines_grounded : ∀ r ∈ routines, ∃ Pre Post Pub,
    Grounded r.needs r.code Pre Post ∧ Oblivious r.needs r.code Pre Pub := by
  simp only [routines, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.forall_mem_cons]
  exact ⟨⟨_, _, _, ct_compare_16, ct_compare_16_oblivious⟩,
    ⟨_, _, _, ct_compare_bytes, ct_compare_bytes_oblivious⟩,
    ⟨_, _, _, zero_bytes false, zero_bytes_oblivious false⟩,
    ⟨_, _, _, zero_bytes true, zero_bytes_oblivious true⟩,
    ⟨_, _, _, bn_mul_mont_nohw, bn_mul_mont_nohw_oblivious⟩,
    ⟨_, _, _, rsaz_1024_norm2red_avx2, rsaz_1024_norm2red_avx2_oblivious⟩,
    ⟨_, _, _, rsaz_1024_red2norm_avx2, rsaz_1024_red2norm_avx2_oblivious⟩,
    ⟨_, _, _, keccak4x_permute, keccak4x_permute_oblivious⟩,
    ⟨_, _, _, keccak_digests4, keccak_digests4_oblivious⟩,
    ⟨_, _, _, keccak_digests8, keccak_digests8_oblivious⟩,
    ⟨_, _, _, sha1_block_data_order_nohw.toGrounded, sha1_block_data_order_nohw_oblivious⟩,
    ⟨_, _, _, sha256_block_data_order_nohw, sha256_block_data_order_nohw_oblivious⟩,
    ⟨_, _, _, sha256x8_compress, sha256x8_compress_oblivious⟩,
    ⟨_, _, _, sha512_block_data_order_nohw, sha512_block_data_order_nohw_oblivious⟩,
    ⟨_, _, _, vpaes_preheat, vpaes_preheat_oblivious⟩,
    ⟨_, _, _, vpaes_schedule_transform, vpaes_schedule_transform_oblivious⟩,
    ⟨_, _, _, vpaes_schedule_mangle, vpaes_schedule_mangle_oblivious⟩,
    ⟨_, _, _, vpaes_encrypt_core, vpaes_encrypt_core_oblivious⟩,
    ⟨_, _, _, vpaes_encrypt_core_2x, vpaes_encrypt_core_2x_oblivious⟩,
    ⟨_, _, _, vpaes_decrypt_core, vpaes_decrypt_core_oblivious⟩,
    ⟨_, _, _, vpaes_encrypt, vpaes_encrypt_oblivious⟩,
    ⟨_, _, _, vpaes_decrypt, vpaes_decrypt_oblivious⟩,
    ⟨_, _, _, vpaes_ctr32_encrypt_blocks, vpaes_ctr32_encrypt_blocks_oblivious⟩,
    ⟨_, _, _, vpaes_cbc_encrypt, vpaes_cbc_encrypt_oblivious⟩,
    by simp⟩

/-! The `bv_decide` certificates are the vpaes proofs', as `Kraken/Vpaes.lean`
says. The other routines rest on Lean's own axioms alone. -/

/--
info: 'Rind.X86_64.Ground.routines_grounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.VpaesBasis.0.Rind.X86_64.Vpaes.linear_pair._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesCipher.0.Rind.X86_64.Vpaes.forward_column._native.bv_decide.ax_1_12,
 _private.Rind.X86_64.VpaesCipher.0.Rind.X86_64.Vpaes.forward_column._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesCipher.0.Rind.X86_64.Vpaes.forward_last._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesCtr.0.Rind.X86_64.Vpaes.inc_counter._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.VpaesCtr.0.Rind.X86_64.Vpaes.shuffle._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.high_nibbles._native.bv_decide.ax_1_17]
-/
#guard_msgs in
#print axioms routines_grounded

/-! No contract above states VG's own specification. -/

#check_spec_boundary ct_compare_16
#check_spec_boundary ct_compare_bytes
#check_spec_boundary zero_bytes
#check_spec_boundary bn_mul_mont_nohw
#check_spec_boundary rsaz_1024_norm2red_avx2
#check_spec_boundary rsaz_1024_red2norm_avx2
#check_spec_boundary keccak4x_permute
#check_spec_boundary keccak_digests4
#check_spec_boundary keccak_digests8
#check_spec_boundary sha1_block_data_order_nohw
#check_spec_boundary sha1_block_data_order_nohw_obliviousCall
#check_spec_boundary sha256_block_data_order_nohw
#check_spec_boundary sha256x8_compress
#check_spec_boundary sha512_block_data_order_nohw
#check_spec_boundary vpaes_preheat
#check_spec_boundary vpaes_schedule_transform
#check_spec_boundary vpaes_schedule_mangle
#check_spec_boundary vpaes_encrypt_core
#check_spec_boundary vpaes_encrypt_core_2x
#check_spec_boundary vpaes_decrypt_core
#check_spec_boundary vpaes_encrypt
#check_spec_boundary vpaes_decrypt
#check_spec_boundary vpaes_ctr32_encrypt_blocks
#check_spec_boundary vpaes_cbc_encrypt

end Rind.X86_64.Ground
