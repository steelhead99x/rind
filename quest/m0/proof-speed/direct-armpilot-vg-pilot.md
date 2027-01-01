# [M] Spike proving a kept VG kernel directly on ArmPilot without VerifiedGarbage/

## Goal

Prove by a working pilot on AArch64 ChaCha20 (`vg_chacha20_apply_neon` and `vg_chacha20_init`, one of the ~6 kept >20% benchmark-win VG families where `ArmPilot` already covers 100% of instructions and `HaclRfc8439` is already grounded) that owning a kept VG kernel as readable mnemonic `naked_asm!` / `global_asm!` and proving both functional correctness (against `HaclRfc8439`) and constant time directly over `ArmPilot` release words with **zero** imports from VG's per-algorithm proof/impl/spec trees (`VerifiedGarbage.Proof.ChaCha20*`, `VerifiedGarbage.Impl.*`, `VerifiedGarbage.Spec.*`, and VG's AArch64 ISA execution model) yields smaller, faster-to-check proofs than carrying the 876k-LOC `VerifiedGarbage/` mirror and its double-refinement bridge (`VG.ISA` -> `RindIsa` -> `ArmPilot` and `VG.Spec` -> `HaclRfc8439`). Record before/after proof LOC, cold/warm elaboration time, `.olean` bytes, any shared `ArmPilot`/`Rind.Aarch64` framework coupling that would need to be extracted before retiring `VerifiedGarbage/`, and paired `swole` timings against the VG transitive closure it replaces so the maintainer can decide whether to migrate the remaining ~5 kept VG families off `VerifiedGarbage/` and retire `VerifiedGarbage/` (keeping `ArmPilot` and its extracted base types).

Non-goals: migrating all ~6 kept VG families or deleting `VerifiedGarbage/` in this pilot, rewriting shared `ArmPilot` / `Rind.Aarch64` framework helpers (`ArmPilot.*`, `VerifiedGarbage.TCB.*`, `VerifiedGarbage.Proof.Framework.Semantics`) during the pilot, dropping VG kernels that still clear `AGENTS.md`'s 20% bar, weakening `ArmPilot` Sail refinement conditions or constant-time checks, or regressing Neoverse V3 / Apple M5 Pro ChaCha20 throughput.

## Plan

Decided 2026-12-28 (maintainer, `/quest-plan` rewrite-spike audit): ✅ pilot proving one kept >20% VG kernel directly over `ArmPilot` release words against an audited spec without importing VG's per-algorithm proofs, impls, or specs, starting with AArch64 ChaCha20 where `ArmPilot` already covers every instruction and `HaclRfc8439` is grounded (rejected: keeping only incremental pruning of the 876k-LOC `VerifiedGarbage/` mirror without testing direct proofs; piloting on an x86_64 AVX-512/VAES/IFMA kernel whose instructions Kraken does not yet cover).

Implementation steps:

1. **Own readable AArch64 ChaCha20 NEON assembly (NEON only; SVE2 `vg_chacha20_apply_sve2` is out of scope for this pilot):**
   - Replace the opaque `.inst` blobs in `rind/src/low/aarch64/vg/vg_chacha20_init.rs` and `vg_chacha20_apply_neon.rs` (plus its called helpers `vg_chacha20_xor_neon.rs`, `vg_chacha20_keystream8.rs`, and `vg_chacha20_block.rs`, referenced via `bl` at `vg_chacha20_apply_neon.rs:51,54`) with readable mnemonic `naked_asm!` / `global_asm!`: because ChaCha20-Poly1305 NEON calls `vg_chacha20_{xor_neon,keystream8,block}`, SVE2 calls `vg_chacha20_block`, and `admin/vg-bytes --rind` checks VG-named functions byte-for-byte, either emit **byte-identical** instructions if editing those shared VG files in place, or place the pilot in a sibling owned module with its own helper copies so kept VG kernels and `admin/vg-bytes --rind` stay untouched, keeping `admin/aarch64-words` release-word extraction, `admin/apple-bytes`, and `low::abi` checks green.
2. **Prove functional correctness and constant time directly over `ArmPilot`:**
   - Write a standalone Lean proof directly from `Rind/Aarch64/Release/` words on `ArmPilot` to `Rind.HaclRfc8439` (`Spec.Chacha20`) + `Aapcs64` `CallDesc` + leakage/constant-time theorem, importing **zero** modules from VG's per-algorithm proof, impl, or spec trees (`VerifiedGarbage.Proof.ChaCha20*`, `VerifiedGarbage.Impl.*`, `VerifiedGarbage.Spec.*`).
   - Reusing the existing `ArmPilot` / `Rind.Aarch64` calling-rule and Sail execution layer (`Rind.Aarch64.Sail`, `Rind.Aarch64.Aapcs64*`, `ArmPilot.*`) is allowed in the pilot even though those shared framework files currently transitively import `VerifiedGarbage.TCB`, `VerifiedGarbage.Proof.Framework.Semantics`, and `RindIsa`; record the exact shared framework imports still reached so any follow-up `VerifiedGarbage/` deletion knows the minimal types (`Mem`, `Region`, `Addr`, `SailExec`) to extract into `ArmPilot` / `Rind` first.
3. **Measure and compare against the VG transitive closure:**
   - Record in the PR body: (a) direct proof LOC, cold & warm `lake build` + `admin/prove lean --changed` time, and `.olean` bytes vs the transitive `VerifiedGarbage/` closure `vg_chacha20_{init,apply_neon}` currently pulls in (reporting shared framework dependencies separately from per-kernel proof cost); (b) paired `swole` benchmarks on AArch64 confirming zero throughput regression; and (c) a concrete go/no-go estimate for migrating the remaining kept VG families off `VerifiedGarbage/` and extracting the small `ArmPilot` base dependencies.
   - Validate with `just prove lean --changed`, `admin/ledger check`, `admin/ct-binsec`, `admin/apple-bytes`, and `just ci`.

## Hosts

- linux - Lean proof checking, `ArmPilot` replay, and `admin/aarch64-words` run on Linux (`azure-arm` or `azure-x64`)

## Related

- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs/README.md) - trims `<20%` VG routines while this pilot tests replacing the mirror strategy for the ~6 kept families
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - supplies the `ArmPilot` release-word calling rule this pilot proves directly against
