module
meta import Cosim.ProgsAArch64
meta import Rind.Aarch64.VgCallSail
public import Rind.Aarch64.VgCallSail
import Rind.Aarch64.VgReady
public import Rind.VgAudit.Artifacts.AesGcm.AArch64
import all Rind.VgAudit.Artifacts.AesGcm.AArch64
public import Rind.VgAudit.Artifacts.ChaCha20.AArch64
import all Rind.VgAudit.Artifacts.ChaCha20.AArch64
public import Rind.VgAudit.Artifacts.ChaCha20Poly1305.AArch64
import all Rind.VgAudit.Artifacts.ChaCha20Poly1305.AArch64
public import Rind.VgAudit.Artifacts.EcP256.AArch64
import all Rind.VgAudit.Artifacts.EcP256.AArch64
public import Rind.VgAudit.Artifacts.EcP384.AArch64
import all Rind.VgAudit.Artifacts.EcP384.AArch64
public import Rind.VgAudit.Artifacts.EcdhP256.AArch64
import all Rind.VgAudit.Artifacts.EcdhP256.AArch64
public import Rind.VgAudit.Artifacts.EcdsaP256.AArch64
import all Rind.VgAudit.Artifacts.EcdsaP256.AArch64
public import Rind.VgAudit.Artifacts.EcdsaP384.AArch64
import all Rind.VgAudit.Artifacts.EcdsaP384.AArch64
public import Rind.VgAudit.Artifacts.MlKem.AArch64
import all Rind.VgAudit.Artifacts.MlKem.AArch64
public import Rind.VgAudit.Artifacts.Pbkdf2Sha1.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha1.AArch64
public import Rind.VgAudit.Artifacts.Pbkdf2Sha256.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha256.AArch64
public import Rind.VgAudit.Artifacts.Pbkdf2Sha384.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha384.AArch64
public import Rind.VgAudit.Artifacts.Pbkdf2Sha512.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha512.AArch64
public import Rind.VgAudit.Artifacts.Rsa.AArch64
import all Rind.VgAudit.Artifacts.Rsa.AArch64
public import Rind.VgAudit.Proof.Sha512.AArch64.Sha3Backend
import all Rind.VgAudit.Proof.Sha512.AArch64.Sha3Backend
-- The kernel evaluates these definitions, whose bodies are private.
import all ArmPilot.Scope
import all Init.Util
@[expose] public section

/-! Every registered VG routine meets its contract, and leaks only its public
inputs, in runs of Arm's Sail model from its loaded words. -/

namespace ArmPilot.Routine.Linked
open VG VG.AArch64 rind.vg.aarch64 rind.aarch64

-- As in `Rind.Aarch64.Generated.VgCurvePrograms`.
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

-- The kernel places every routine below. A new registration must pass here to join them.
#guard Cosim.Progs.aarch64Routines.all (placeable ·.2)

theorem vg_aes_gcm_prepare_aes_sail : OnSail vg_aes_gcm_prepare_aes :=
  onSail _ (artifactInputs vg_aes_gcm_prepare_aes.artifact rfl) (by decide +kernel)

theorem vg_aes_gcm_seal_contiguous_prepared_aes_sail : OnSail vg_aes_gcm_seal_contiguous_prepared_aes :=
  onSail _ (artifactInputs vg_aes_gcm_seal_contiguous_prepared_aes.artifact rfl) (by decide +kernel)

theorem vg_aes_gcm_open_prepared_aes_sail : OnSail vg_aes_gcm_open_prepared_aes :=
  onSail _ (artifactInputs vg_aes_gcm_open_prepared_aes.artifact rfl) (by decide +kernel)

theorem vg_chacha20_init_sail : OnSail vg_chacha20_init :=
  onSail _ (artifactInputs vg_chacha20_init.artifact rfl) (vgReady.placeable chacha20_init_ready rfl)

theorem vg_chacha20_apply_neon_sail : OnSail vg_chacha20_apply_neon :=
  onSail _ (artifactInputs vg_chacha20_apply_neon.artifact rfl) (vgReady.placeable chacha20_apply_neon_ready rfl)

theorem vg_chacha20_apply_sve2_sail : OnSail vg_chacha20_apply_sve2 :=
  onSail _ (artifactInputs vg_chacha20_apply_sve2.artifact rfl) (vgReady.placeable chacha20_apply_sve2_ready rfl)

theorem vg_chacha20_poly1305_seal_sve2_sail : OnSail vg_chacha20_poly1305_seal_sve2 :=
  onSail _ (artifactInputs vg_chacha20_poly1305_seal_sve2.artifact rfl) (vgReady.placeable seal_sve2_ready rfl)

theorem vg_chacha20_poly1305_open_sve2_sail : OnSail vg_chacha20_poly1305_open_sve2 :=
  onSail _ (artifactInputs vg_chacha20_poly1305_open_sve2.artifact rfl) (vgReady.placeable open_sve2_ready rfl)

theorem vg_chacha20_poly1305_seal_neon_sail : OnSail vg_chacha20_poly1305_seal_neon :=
  onSail _ (artifactInputs vg_chacha20_poly1305_seal_neon.artifact rfl) (vgReady.placeable seal_neon_ready rfl)

theorem vg_chacha20_poly1305_open_neon_sail : OnSail vg_chacha20_poly1305_open_neon :=
  onSail _ (artifactInputs vg_chacha20_poly1305_open_neon.artifact rfl) (vgReady.placeable open_neon_ready rfl)

theorem vg_ec_p256_public_key_sail : OnSail vg_ec_p256_public_key :=
  onSail _ (artifactInputs vg_ec_p256_public_key.artifact rfl) (vgReady.placeable vg_p256_public_key_ready rfl)

theorem vg_ec_p384_public_key_sail : OnSail vg_ec_p384_public_key :=
  onSail _ (artifactInputs vg_ec_p384_public_key.artifact rfl) (vgReady.placeable vg_p384_public_key_ready rfl)

theorem vg_ecdh_p256_sail : OnSail vg_ecdh_p256 :=
  onSail _ (artifactInputs vg_ecdh_p256.artifact rfl) (vgReady.placeable vg_p256_ecdh_ready rfl)

theorem vg_ecdsa_p256_verify_sail : OnSail vg_ecdsa_p256_verify :=
  onSail _ (artifactInputs vg_ecdsa_p256_verify.artifact rfl) (vgReady.placeable vg_p256_verify_ready rfl)

theorem vg_ecdsa_p384_verify_sail : OnSail vg_ecdsa_p384_verify :=
  onSail _ (artifactInputs vg_ecdsa_p384_verify.artifact rfl) (vgReady.placeable vg_p384_verify_ready rfl)

theorem vg_mlkem768_check_ek_sail : OnSail vg_mlkem768_check_ek :=
  onSail _ (artifactInputs vg_mlkem768_check_ek.artifact rfl) (by decide +kernel)

theorem vg_mlkem768_encaps_x2_sha3_keccak_sha3_sail : OnSail vg_mlkem768_encaps_x2_sha3_keccak_sha3 :=
  onSail _ (artifactInputs vg_mlkem768_encaps_x2_sha3_keccak_sha3.artifact rfl) (by decide +kernel)

theorem vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_sail : OnSail vg_mlkem768_encaps_h_x2_sha3_keccak_sha3 :=
  onSail _ (artifactInputs vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.artifact rfl) (by decide +kernel)

theorem vg_pbkdf2_hmac_sha1_sha2_sail : OnSail vg_pbkdf2_hmac_sha1_sha2 :=
  onSail _ (artifactInputs vg_pbkdf2_hmac_sha1_sha2.artifact rfl) (vgReady.placeable (pbkdf2_ready .Sha1) rfl)

theorem vg_pbkdf2_hmac_sha256_sha2_sail : OnSail vg_pbkdf2_hmac_sha256_sha2 :=
  onSail _ (artifactInputs vg_pbkdf2_hmac_sha256_sha2.artifact rfl) (vgReady.placeable (pbkdf2_ready .Sha256) rfl)

theorem vg_pbkdf2_hmac_sha384_sha512_sail : OnSail vg_pbkdf2_hmac_sha384_sha512 :=
  onSail _ (artifactInputs vg_pbkdf2_hmac_sha384_sha512.artifact rfl) (vgReady.placeable (pbkdf2_ready .Sha384) rfl)

theorem vg_pbkdf2_hmac_sha512_sha512_sail : OnSail vg_pbkdf2_hmac_sha512_sha512 :=
  onSail _ (artifactInputs vg_pbkdf2_hmac_sha512_sha512.artifact rfl) (vgReady.placeable (pbkdf2_ready .Sha512) rfl)

theorem vg_rsa_public_precompute_sail : OnSail vg_rsa_public_precompute :=
  onSail _ (artifactInputs vg_rsa_public_precompute.artifact rfl) (vgReady.placeable rsa_ready rfl)

theorem vg_sha512_compress_sha512_sail : OnSail vg_sha512_compress_sha512 :=
  onSail vg_sha512_compress_sha512 (fun _ _ h => ⟨h, ⟨rfl,rfl,rfl,rfl,rfl⟩, fun _ post => post⟩)
    (vgReady.placeable sha512_ready rfl)

end ArmPilot.Routine.Linked
