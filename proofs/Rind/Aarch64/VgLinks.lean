module
public import Rind.Aarch64.Generated.VgLinked
public import Rind.Aarch64.VgCallWitness
import VerifiedGarbage.Proof.Framework.KernelRfl
-- The kernel evaluates these definitions, whose bodies are private.
import all ArmPilot.Scope
import all Init.Data.Repr
import all Init.Util
@[expose] public section

/-! The checks that link each VG program with what it calls and its tables,
which `Rind.Aarch64.VgWitness` enters. They read the programs alone. -/

open ArmPilot.Routine
namespace rind.aarch64

theorem sha512_links : vgLinks sha512_compress_code [] ∧ OneBody sha512_compress_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem rsa_links : vgLinks rsaPrecomputeCode [] ∧ OneBody rsaPrecomputeCode :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem vg_p384_public_key_links : vgLinks vg_p384_public_key_code vg_p384_public_key_consts ∧
    OneBody vg_p384_public_key_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem vg_p384_verify_links : vgLinks vg_p384_verify_code vg_p384_verify_consts ∧ OneBody vg_p384_verify_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem vg_p256_public_key_links : vgLinks vg_p256_public_key_code vg_p256_public_key_consts ∧
    OneBody vg_p256_public_key_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem vg_p256_ecdh_links : vgLinks vg_p256_ecdh_code [] ∧ OneBody vg_p256_ecdh_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem vg_p256_verify_links : vgLinks vg_p256_verify_code vg_p256_verify_consts ∧ OneBody vg_p256_verify_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem chacha20_init_links : vgLinks chacha20_init_code [] ∧ OneBody chacha20_init_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem chacha20_apply_neon_links : vgLinks chacha20_apply_neon_code [] ∧ OneBody chacha20_apply_neon_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem chacha20_apply_sve2_links : vgLinks chacha20_apply_sve2_code [] ∧ OneBody chacha20_apply_sve2_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem seal_neon_links : vgLinks seal_neon_code [] ∧ OneBody seal_neon_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem seal_sve2_links : vgLinks seal_sve2_code [] ∧ OneBody seal_sve2_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem open_neon_links : vgLinks open_neon_code [] ∧ OneBody open_neon_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem open_sve2_links : vgLinks open_sve2_code [] ∧ OneBody open_sve2_code :=
  ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩
theorem pbkdf2_links (h) : vgLinks (pbkdf2Code h) [] ∧ OneBody (pbkdf2Code h) := by
  cases h <;> exact ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩

end rind.aarch64
