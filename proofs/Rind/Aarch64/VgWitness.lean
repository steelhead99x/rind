module
public import Rind.Aarch64.Generated.VgLinked
public import Rind.Aarch64.VgLinks
public import Rind.Aarch64.VgReady
@[expose] public section

/-!
# Every VG call the ABI rules admit is possible

Each `aapcs64_call.vg*` rule transfers a postcondition shown of every Sail run
that enters the call and of every result, so a call without either would
transfer any. `#check_spec_boundary` in `AssemblyBoundary.lean` asks for one
theorem here per rule. They cover every call the generated relations admit, so
loosening a bound there breaks the proof here.
-/

open Aeneas Aeneas.Std ArmPilot.Routine
open rind.abi (Arg.room)
namespace rind.aarch64

variable {α : Type} {c : VgCall α}

theorem VgSha512Linked.possible (h : VgSha512Linked c) : rind.abi.Possible c := by
  cases h with
  | sha512_compress =>
    exact vgCall_possible sha512_ready sha512_links.1 sha512_links.2 rfl (by simp [sha512_compress_operands])
      (by simp [sha512_compress_operands, Arg.room]; scalar_tac)

theorem VgRsaLinked.possible (h : VgRsaLinked c) : rind.abi.Possible c := by
  cases h with
  | precompute =>
    exact vgCall_possible rsa_ready rsa_links.1 rsa_links.2 rfl (by simp [rsaPrecomputeOperands])
      (by simp [rsaPrecomputeOperands, Arg.room]; scalar_tac)

theorem VgP384Linked.possible (h : VgP384Linked c) : rind.abi.Possible c := by
  cases h with
  | vg_p384_public_key =>
    exact vgCall_possible vg_p384_public_key_ready vg_p384_public_key_links.1 vg_p384_public_key_links.2
      rfl (by simp [vg_p384_public_key_operands]) (by simp [vg_p384_public_key_operands, Arg.room])
  | vg_p384_verify =>
    exact vgCall_possible vg_p384_verify_ready vg_p384_verify_links.1 vg_p384_verify_links.2
      (by simp [vg_p384_verify_operands]) (by simp [vg_p384_verify_operands])
      (by simp [vg_p384_verify_operands, Arg.room])

theorem VgP256Linked.possible (h : VgP256Linked c) : rind.abi.Possible c := by
  cases h with
  | vg_p256_public_key =>
    exact vgCall_possible vg_p256_public_key_ready vg_p256_public_key_links.1 vg_p256_public_key_links.2
      rfl (by simp [vg_p256_public_key_operands]) (by simp [vg_p256_public_key_operands, Arg.room])
  | vg_p256_ecdh =>
    exact vgCall_possible vg_p256_ecdh_ready vg_p256_ecdh_links.1 vg_p256_ecdh_links.2
      rfl (by simp [vg_p256_ecdh_operands]) (by simp [vg_p256_ecdh_operands, Arg.room])
  | vg_p256_verify =>
    exact vgCall_possible vg_p256_verify_ready vg_p256_verify_links.1 vg_p256_verify_links.2
      (by simp [vg_p256_verify_operands]) (by simp [vg_p256_verify_operands])
      (by simp [vg_p256_verify_operands, Arg.room])

theorem VgChaCha20Linked.possible (h : VgChaCha20Linked c) : rind.abi.Possible c := by
  cases h with
  | chacha20_init =>
    exact vgCall_possible chacha20_init_ready chacha20_init_links.1 chacha20_init_links.2
      rfl (by simp [chacha20_init_operands]) (by simp [chacha20_init_operands, Arg.room])
  | chacha20_apply_neon =>
    exact vgCall_possible chacha20_apply_neon_ready chacha20_apply_neon_links.1 chacha20_apply_neon_links.2 rfl
      (by simp [chacha20_apply_operands]) (by simp [chacha20_apply_operands, Arg.room]; scalar_tac)
  | chacha20_apply_sve2 =>
    exact vgCall_possible chacha20_apply_sve2_ready chacha20_apply_sve2_links.1 chacha20_apply_sve2_links.2 rfl
      (by simp [chacha20_apply_operands]) (by simp [chacha20_apply_operands, Arg.room]; scalar_tac)

theorem VgChaCha20Poly1305Linked.possible (h : VgChaCha20Poly1305Linked c) : rind.abi.Possible c := by
  cases h with
  | seal_sve2 =>
    exact vgCall_possible seal_sve2_ready seal_sve2_links.1 seal_sve2_links.2
      (by simp [seal_operands]) (by simp [seal_operands])
      (by simp [seal_operands, Arg.room]; scalar_tac)
  | open_sve2 =>
    exact vgCall_possible open_sve2_ready open_sve2_links.1 open_sve2_links.2
      (by simp [open_operands]) (by simp [open_operands])
      (by simp [open_operands, Arg.room]; scalar_tac)
  | seal_neon =>
    exact vgCall_possible seal_neon_ready seal_neon_links.1 seal_neon_links.2
      (by simp [seal_operands]) (by simp [seal_operands])
      (by simp [seal_operands, Arg.room]; scalar_tac)
  | open_neon =>
    exact vgCall_possible open_neon_ready open_neon_links.1 open_neon_links.2
      (by simp [open_operands]) (by simp [open_operands])
      (by simp [open_operands, Arg.room]; scalar_tac)

theorem VgPbkdf2Linked.possible (h : VgPbkdf2Linked c) : rind.abi.Possible c := by
  cases h with
  | derive h password salt c out hp hs hc hl =>
    exact vgCall_possible (pbkdf2_ready h) (pbkdf2_links h).1 (pbkdf2_links h).2
      (by cases h <;> simp [pbkdf2Operands, pbkdf2Stack])
      (by cases h <;> simp [pbkdf2Operands, pbkdf2Stack])
      (by cases h <;> simp [pbkdf2Operands, Arg.room, pbkdf2Digest] at hp hs hl ⊢ <;> omega)

end rind.aarch64
