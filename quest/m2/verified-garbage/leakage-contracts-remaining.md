# [M] Remaining pyca/verified-garbage routines gain Lean leakage contracts and BINSEC wrapper regions

## Goal

Every remaining `pyca/verified-garbage` (VG) entry-point routine that rind calls on x86_64 and aarch64 (enumerated from `admin/import-vg`'s `ROOTS` and Rust call sites, beyond the first three in `/quest/m2/verified-garbage/leakage-contracts.md`) has its VG `ConstantTime` leakage contract imported into Lean and its Rust wrapper checked by a `ct_binsec_*` region, retiring only the VG cases from each dedicated SDE/QEMU trace harness once its wrapper region lands.

## Plan

Follows the settled choices recorded in `/quest/m2/verified-garbage/leakage-contracts.md` (2026-11-21):

- Build the authoritative inventory from `admin/import-vg`'s `ROOTS` and actual Rust call sites (not raw `vg/mod.rs` listings, which pull in transitive internal assembly helpers like `vg_chacha20_xor_avx2` that have no standalone VG contract or Rust wrapper; internal callees are covered through their entry-point contracts). For each entry-point routine set:
  - vendor its `Impl/` closure and bind its `Prog` to rind's bytes via `admin/vg-bytes --progs`;
  - verify every declared leakage projection in VG's contract is genuinely public in rind's call;
  - state `ConstantTime` of that `Prog` in `proofs/Rind/<Arch>/` and pin it in `Axioms.lean` (once [vg-proofs/bridge-from-checked](/quest/m4/verified/vg-proofs/bridge-from-checked.md) lands, prove it directly as a theorem from VG's checked vendored artifact instead of adding an axiom; if this lands first, `bridge-from-checked` converts any axioms added here);
  - add a `ct_binsec_*` wrapper region in `admin/ct-binsec`'s `CONTRACTS` stubbing the VG routine by its contract (forcing the CPU dispatch check as `ct_binsec_mlkem768_vg` does).
- Apply the per-case retirement rule: retire only the covered VG cases from each `ct_sde_*` or `ct_qemu_*` harness in the PR that lands its wrapper's BINSEC region, never before, and preserve any non-VG coverage in shared harnesses (for example, `trace_avx512` in `rind/src/low/x86_64/aes_gcm.rs:900,936` also covers shorter non-VG kernels and key setup, which must remain traced). Update `TESTING.md`'s constant-time column to cite the axiom and region.
- `ct_binsec_*` regions on aarch64 require an aarch64 Linux host (`ubuntu-24.04-arm` or equivalent) to run natively under gdb.

## Required

- [rind imports pyca/verified-garbage's leakage contracts, and retires the harnesses they cover](/quest/m2/verified-garbage/leakage-contracts.md) - establishes the `Prog` binding, `CONTRACTS` stubbing, and harness-retirement pattern on the first three VG routines
