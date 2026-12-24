module
import all ArmPilot.Scope
public import Rind.Aarch64.ChaCha20Poly1305Open
public import Rind.Aarch64.SailCall
@[expose] public section

/-! # ChaCha20-Poly1305's NEON seal and open on Arm's Sail model, from the loaded words through RET

The buffer, AAD and stack addresses, their lengths, and the constants'
address are public. The key, nonce and every byte are secret, so no fetched
PC or data address depends on them. -/

open ArmPilot.Routine Rind.AArch64.ChaCha20Poly1305
namespace rind.aarch64.chacha20poly1305asm

set_option maxHeartbeats 4000000

theorem seal_sail :
    (∀ s, Pre s → ∃ t s', SailRun sealProg s t s' ∧ SealPost s s') ∧
      SailCT sealProg Pre Pub ∧ ∃ s, Pre s :=
  sailFunction (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ post => post.abi.1 .x30 (by decide)) seal_correct

theorem open_sail :
    (∀ s, Pre s → ∃ t s', SailRun openProg s t s' ∧ OpenPost s s') ∧
      SailCT openProg Pre Pub ∧ ∃ s, Pre s :=
  sailFunction (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ post => post.abi.1 .x30 (by decide)) open_correct

end rind.aarch64.chacha20poly1305asm
