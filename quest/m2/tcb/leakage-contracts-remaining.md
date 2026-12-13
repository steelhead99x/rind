# [M] Remaining pyca/verified-garbage routines gain Lean leakage contracts and BINSEC wrapper regions

## Goal

Every remaining `pyca/verified-garbage` (VG) entry-point routine that rind calls on x86_64 and aarch64 (enumerated from `admin/import-vg`'s `ROOTS` and Rust call sites, beyond `VgMlKem768Ct`, `VgP256Ct`, `VgChaCha20Poly1305Ct`, and the aarch64 ML-KEM-768 encapsulation variants owned by [aarch64-vg-mlkem-ct](/quest/m1/pq-ct/aarch64-vg-mlkem-ct.md), whose wrappers `ct_binsec_mlkem768_vg`, `ct_binsec_p256_ifma_ecdh`, `ct_binsec_chacha20_poly1305_vg`, and `ct_binsec_mlkem768_vg_aarch64` check, and including retiring the still-active SDE/QEMU harnesses for already-landed `Aarch64/VgAesGcmCt.lean` (`ct_qemu_aes_gcm_vg`) and `X86_64/VgAesCtrCt.lean` (`ct_sde_aes_ctr_vaes_avx2`)) has its VG `ConstantTime` leakage contract proved directly from checked vendored VG theorems (zero new axioms) and its Rust wrapper checked by a `ct_binsec_*` region, retiring only the VG cases from each dedicated SDE/QEMU trace harness once its wrapper region lands.

## Hosts

- linux - `admin/ct-binsec` runs aarch64 regions natively under gdb on aarch64 Linux (and x86_64 regions on x86_64 Linux); not in a VM on Apple M4, whose SME without SVE gdb 17.2 cannot read registers on

## Plan

Moved from `m2/verified-garbage/` to `m4/tcb/` on 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ sequence behind [vg-proofs/bridge-from-checked](/quest/m1/vg-proofs/bridge-from-checked.md) so remaining VG leakage proofs land directly as zero-axiom theorems instead of writing ~20 temporary axioms that `bridge-from-checked` immediately deletes, and place under `m4/tcb/` so BINSEC wrapper checks and harness retirement do not block `correctness-announcement.md` (rejected: keeping in `m2/verified-garbage/`).

Follows the choices settled with the maintainer on 2026-11-21 for those first three routines:

- Build the authoritative inventory from `admin/import-vg`'s `ROOTS` and actual Rust call sites (not raw `vg/mod.rs` listings, which pull in transitive internal assembly helpers like `vg_chacha20_xor_avx2` that have no standalone VG contract or Rust wrapper; internal callees are covered through their entry-point contracts). Include retiring the still-active harnesses for `Aarch64/VgAesGcmCt.lean` (`rind/src/low/aarch64/aes_gcm.rs:658`) and `X86_64/VgAesCtrCt.lean` (`rind/src/low/x86_64/aes_ctr.rs:224`). For each entry-point routine set:
  - vendor its `Impl/` closure and bind its `Prog` to rind's bytes via `admin/vg-bytes --progs`;
  - verify every declared leakage projection in VG's contract is genuinely public in rind's call;
  - prove `ConstantTime` of that `Prog` directly as a Lean theorem from VG's checked vendored artifact (using [vg-proofs/bridge-from-checked](/quest/m1/vg-proofs/bridge-from-checked.md), zero new axioms) and pin it in `Axioms.lean`;
  - add a `ct_binsec_*` wrapper region in `admin/ct-binsec`'s `CONTRACTS` stubbing the VG routine by its contract (forcing the CPU dispatch check as `ct_binsec_mlkem768_vg` does).
- Apply the per-case retirement rule: retire only the covered VG cases from each `ct_sde_*` or `ct_qemu_*` harness in the PR that lands its wrapper's BINSEC region, never before, and preserve any non-VG coverage in shared harnesses (for example, `trace_avx512` in `rind/src/low/x86_64/aes_gcm.rs:961-988` also covers shorter non-VG kernels and key setup, which must remain traced). Update `TESTING.md`'s constant-time column to cite the theorem and region.
- Retire a `ct_binsec_…` region only when it covers VG code alone.
- When `admin/import-vg`'s pin moves, recheck that each landed contract's declared leakage is still public in rind's call (ML-KEM-768's `leakRho` is `ρ`, in the encapsulation key; P-256 ECDH's `leak` is the peer's public key bytes; ChaCha20-Poly1305 open's `openLeak` is whether it returns 1, which rind returns); `CONTRACTS` and its gdb stubs rely on it.
- `ct_binsec_*` regions on aarch64 require an aarch64 Linux host (`ubuntu-24.04-arm` or equivalent) to run natively under gdb.

## Required

- [Bridge VG claims directly from checked vendored theorems](/quest/m1/vg-proofs/bridge-from-checked.md) - lets remaining VG leakage contracts land directly as zero-axiom checked theorems
