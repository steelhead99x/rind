import Rind.VgAudit.Artifacts.ChaCha20Poly1305.AArch64
import Rind.Aarch64.VgAeadAudit
import Rind.Aarch64.VgStreamAudit
import Rind.Aarch64.VgCurveAudit
import Rind.VgAvxIfma

/-! Check the same definitional equality the generated Source requires.
Each positive control uses the same proof as the rejected variants. -/

open VG rind.vg.aarch64
open ArmPilot.Routine (VgRuns)

example : Cosim.Progs.aarch64Routines.lookup "vg_chacha20_poly1305_seal_sve2" =
    some vg_chacha20_poly1305_seal_sve2.code := by
  let symbol := "vg_chacha20_poly1305_seal_sve2"
  let code := vg_chacha20_poly1305_seal_sve2.code
  let swapped := [(symbol, Cosim.Progs.chacha20Poly1305OpenSve2)]
  fail_if_success have : ([] : List (String × Prog AArch64.isa)).lookup symbol = some code := rfl
  fail_if_success have : swapped.lookup symbol = some code := rfl
  rfl

-- X25519 changes the program as well as the encoding.
example : AvxIfma.vexRoutines.lookup "vg_x25519_exchange_ifma" =
    some rind.vg.x86_64.vexExchange.code := by
  let symbol := "vg_x25519_exchange_ifma"
  let code := rind.vg.x86_64.vexExchange.code
  fail_if_success have : Cosim.ProgsX86_64.x86_64Routines.lookup symbol = some code := rfl
  rfl

-- Keep the registered run on Arm's Sail model tied to its exact program, stack and result.
open rind.aarch64 in
example : seal_sve2_exec := by
  let claim := fun code stack post =>
    VgRuns code stack (rind.leakage.sealContract AArch64.abi stack).pre post
  let sealPost := (Spec.ChaCha20Poly1305.sealContract AArch64.abi 1280).post
  let wrong := (Spec.ChaCha20Poly1305.openZeroContract AArch64.abi 1312).post
  fail_if_success have : claim seal_neon_code 1280 sealPost := aeadRuns.seal_sve2
  fail_if_success have : claim seal_sve2_code 0 sealPost := aeadRuns.seal_sve2
  fail_if_success have : claim seal_sve2_code 1280 wrong := aeadRuns.seal_sve2
  exact (show claim seal_sve2_code 1280 sealPost from aeadRuns.seal_sve2)

open rind.aarch64 in
example : chacha20_apply_neon_exec := by
  let claim := fun code post =>
    VgRuns code 0 (rind.leakage.chacha20ApplyContract AArch64.abi 0).pre post
  let applyPost := (Spec.ChaCha20.applyContract AArch64.abi 0).post
  let wrong := (Spec.ChaCha20.setNonceContract AArch64.abi 0).post
  fail_if_success have : claim chacha20_apply_sve2_code applyPost := streamRuns.apply_neon
  fail_if_success have : claim chacha20_apply_neon_code wrong := streamRuns.apply_neon
  exact (show claim chacha20_apply_neon_code applyPost from streamRuns.apply_neon)

-- A curve run is tied to its program, comb table, stack frame and curve.
open rind.aarch64 in
example : vg_p256_verify_exec := by
  let claim := fun code consts stack =>
    VgRuns code stack (rind.leakage.verifyHashContract 32 (AArch64.abi.withConsts consts) stack).pre
      (Spec.Ecdsa.P256.inst.verifyHashContract (AArch64.abi.withConsts consts) stack 1024).post
  fail_if_success have : claim vg_p256_verify_code vg_p256_verify_consts 0 := vg_p256_verify_runs
  fail_if_success have : claim vg_p256_verify_code vg_p256_public_key_consts 80 := vg_p256_verify_runs
  fail_if_success have : claim vg_p256_public_key_code vg_p256_verify_consts 80 := vg_p256_verify_runs
  exact (show claim vg_p256_verify_code vg_p256_verify_consts 80 from vg_p256_verify_runs)

open rind.aarch64 in
example : vg_p384_public_key_exec := by
  let claim := fun code consts len (I : Spec.EcKey.Instance) =>
    VgRuns code 0 (rind.leakage.publicKeyContract len (AArch64.abi.withConsts consts) 0).pre
      (I.publicKeyContract (AArch64.abi.withConsts consts) 0).post
  let p384 := Spec.EcKey.P384.inst
  fail_if_success have : claim vg_p384_public_key_code vg_p256_public_key_consts 48 p384 :=
    vg_p384_public_key_runs
  fail_if_success have : claim vg_p256_public_key_code vg_p384_public_key_consts 48 p384 :=
    vg_p384_public_key_runs
  fail_if_success have : claim vg_p384_public_key_code vg_p384_public_key_consts 32 Spec.EcKey.P256.inst :=
    vg_p384_public_key_runs
  exact (show claim vg_p384_public_key_code vg_p384_public_key_consts 48 p384 from vg_p384_public_key_runs)
