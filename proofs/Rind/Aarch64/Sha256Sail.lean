module
import all ArmPilot.Scope
public import Rind.Aarch64.SailCall
public import Rind.Aarch64.Sha256HwAsm
public import Rind.Aarch64.Sha256ScalarAsm
public import Rind.Aarch64.Sha256x4Asm
@[expose] public section

/-! # SHA-256's block functions on Arm's Sail model, from the loaded words through RET

The state, block and stack addresses, the block count and K256's address are
public. The hash values and every block are secret, so no fetched PC or data
address depends on them. -/

open ArmPilot.Routine

namespace rind.aarch64.sha256hw
open Rind.AArch64.Sha256Hw

theorem sha256_block_data_order_hw_sail :
    (∀ s, Pre s → ∃ t s', SailRun prog s t s' ∧ Post s s') ∧ SailCT prog Pre Pub ∧ ∃ s, Pre s :=
  sailFunction (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ post => post.abi.1 .x30 (by decide)) sha256_block_data_order_hw_correct

end rind.aarch64.sha256hw

namespace rind.aarch64.sha256Scalar
open Rind.AArch64.Sha256Scalar
open rind.aarch64.sha256hw (Pub)

theorem sha256_block_data_order_nohw_sail :
    (∀ s, Pre s → ∃ t s', SailRun prog s t s' ∧ Post s s') ∧ SailCT prog Pre Pub ∧ ∃ s, Pre s :=
  sailFunction (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ post => post.abi.1 .x30 (by decide)) sha256_block_data_order_nohw_correct

end rind.aarch64.sha256Scalar

namespace rind.aarch64.sha256x4
open Rind.AArch64.Sha256x4

theorem sha256_compress_x4_sail :
    (∀ s, Pre s → ∃ t s', SailRun prog s t s' ∧ Post s s') ∧ SailCT prog Pre Pub ∧ ∃ s, Pre s :=
  sailFunction (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ post => post.abi.1 .x30 (by decide)) sha256_compress_x4_correct

end rind.aarch64.sha256x4
