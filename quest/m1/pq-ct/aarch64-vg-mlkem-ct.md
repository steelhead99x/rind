# [S] aarch64 VG ML-KEM-768 encapsulation entry points have checked Lean ConstantTime proofs and BINSEC wrapper coverage

## Goal

All four of `pyca/verified-garbage`'s aarch64 ML-KEM-768 encapsulation assembly entry points dispatched in `rind/src/low/aarch64/mlkem768_vg.rs` (`vg_mlkem768_encaps_x2_sha3`, `vg_mlkem768_encaps_x2_sha3_keccak_sha3`, `vg_mlkem768_encaps_h_x2_sha3`, and `vg_mlkem768_encaps_h_x2_sha3_keccak_sha3`) have zero-axiom `VG.ConstantTime` theorems proved directly from the checked vendored VG artifacts (no axioms), paired with `ct_binsec_*` wrapper coverage in `admin/ct-binsec` checking rind's Rust wrapper across all four dispatch arms with each VG routine stubbed by its contract, retiring `low::aarch64::mlkem768_vg::ct_qemu_mlkem768_variants` from `admin/ct-qemu`.

## Hosts

- linux - `admin/ct-binsec` runs aarch64 regions natively under gdb on aarch64 Linux (`ubuntu-24.04-arm` or equivalent)

## Plan

Split out of [leakage-contracts-remaining](/quest/m2/tcb/leakage-contracts-remaining.md) into `m1/pq-ct/` during review of this plan so full hot-tier PQ assembly constant-time coverage (including all four aarch64 VG ML-KEM-768 encapsulation entry points) gates `m1/pq-ct/README.md` without pulling unrelated non-PQ TCB work into `m1`.

- Confirm every declared leakage projection in all four VG aarch64 ML-KEM-768 encapsulation contracts (`encaps` and `encapsH` across both Keccak variants) is genuinely public in rind's call (mirroring `Rind/X86_64/VgMlKem768Ct.lean`).
- Prove `VG.ConstantTime` for all four aarch64 encapsulation `Prog`s (`vg_mlkem768_encaps_x2_sha3`, `vg_mlkem768_encaps_x2_sha3_keccak_sha3`, `vg_mlkem768_encaps_h_x2_sha3`, and `vg_mlkem768_encaps_h_x2_sha3_keccak_sha3`) directly from the checked vendored VG artifacts in `proofs/verified-garbage/` (zero new axioms), bound to rind's compiled ELF bytes via `vg-print` and `admin/vg-bytes --progs`, and pin all four in `proofs/Rind/Aarch64/Axioms.lean`.
- Add `ct_binsec_mlkem768_vg_aarch64` wrapper coverage in `admin/ct-binsec`'s `CONTRACTS` exercising all four `(keccak_sha3, h)` dispatch arms with each VG routine stubbed by its contract, retire `ct_qemu_mlkem768_variants` only once all four entry points and wrapper arms are covered, and update `TESTING.md`.

## Required

- [Bridge VG claims directly from checked vendored theorems](/quest/m1/vg-proofs/bridge-from-checked.md) - provides the checked vendored VG artifacts and `vg-print` / `admin/vg-bytes` binding so these theorems land with zero axioms
