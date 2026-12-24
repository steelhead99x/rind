module
public import Rind.Aarch64.Generated.VgLinked
public import Rind.Aarch64.VgListing
-- The kernel evaluates these definitions, whose bodies are private.
import all ArmPilot.Scope
import all Init.Util
@[expose] public section

/-! The checks that place each VG program on Arm's Sail model, over the
programs alone. No proof of VG's is loaded here. -/

open ArmPilot.Routine
namespace rind.aarch64

theorem sha512_ready : vgReady sha512_compress_code 0 := by decide +kernel
theorem rsa_ready : vgReady rsaPrecomputeCode 0 := by decide +kernel
theorem vg_p384_public_key_ready : vgReady vg_p384_public_key_code 0 := by decide +kernel
theorem vg_p384_verify_ready : vgReady vg_p384_verify_code 80 := by decide +kernel
theorem vg_p256_public_key_ready : vgReady vg_p256_public_key_code 0 := by decide +kernel
theorem vg_p256_ecdh_ready : vgReady vg_p256_ecdh_code 0 := by decide +kernel
theorem vg_p256_verify_ready : vgReady vg_p256_verify_code 80 := by decide +kernel
theorem chacha20_init_ready : vgReady chacha20_init_code 0 := by decide +kernel
theorem chacha20_apply_neon_ready : vgReady chacha20_apply_neon_code 0 := by decide +kernel
theorem chacha20_apply_sve2_ready : vgReady chacha20_apply_sve2_code 0 := by decide +kernel
theorem seal_neon_ready : vgReady seal_neon_code 1280 := by decide +kernel
theorem seal_sve2_ready : vgReady seal_sve2_code 1280 := by decide +kernel
theorem open_neon_ready : vgReady open_neon_code 1312 := by decide +kernel
theorem open_sve2_ready : vgReady open_sve2_code 1312 := by decide +kernel
theorem pbkdf2_ready (h) : vgReady (pbkdf2Code h) (pbkdf2Stack h) := by cases h <;> decide +kernel

end rind.aarch64
