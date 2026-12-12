# [XS] Retire ct_qemu_chacha20poly1305's SVE2 cases for VG's leakage axioms and the BINSEC region

## Goal

`low::aarch64::chacha20poly1305::ct_qemu_chacha20poly1305` drops its SVE2 cases, keeping its NEON ones, and TESTING.md's ChaCha20-Poly1305 constant-time cell cites `Rind.Aarch64.VgChaCha20Poly1305Ct`'s axioms (VG's SVE2 seal and open) plus `test::binsec::ct_binsec_chacha20_poly1305_vg` (the Rust around them) for that path instead of the QEMU trace. `ctgrind.yml`'s `aarch64-qemu` comment and the test comments in `rind/src/low/aarch64/chacha20poly1305.rs` (`open_runs_vg`, `matches_separate_passes`, `ct_qemu_chacha20poly1305`) say the same.

## Plan

Decided 2026-12-11 (maintainer, on [kixel-ai/rind#1782](https://github.com/kixel-ai/rind/pull/1782#issuecomment-7629306403)): ✅ split the retirement from the region, so no PR waits on a hosted runner (rejected: a one-off `ctgrind.yml` dispatch on the branch; waiting for a maintainer-provided SVE host). This follows the 2026-11-21 rule that a VG routine's dedicated trace harness retires once its leakage axiom lands and a BINSEC region checks its Rust wrapper.

- The NEON seal and open stay in `ct_qemu_chacha20poly1305`: the axioms state SVE2 only, and BINSEC cannot check that assembly. Keep the lengths that reach the NEON routines' basic blocks.
- [kixel-ai/rind#1782](https://github.com/kixel-ai/rind/pull/1782)'s first draft made this change in its retirement commit (`07e93f32d`), which can be reused.

## Waiting

- GitHub Actions: a scheduled `ctgrind.yml` run on `main` after kixel-ai/rind#1782 merges whose `binsec (aarch64)` job (`ubuntu-24.04-arm`, a CPU with SVE2) reports `ct_binsec_chacha20_poly1305_vg` `secure`. Check with `gh run list -R kixel-ai/rind -w ctgrind.yml -e schedule` and that job's log; the weekly schedule runs Saturdays.

## Related

- [Remaining pyca/verified-garbage routines gain Lean leakage contracts](/quest/m2/tcb/leakage-contracts-remaining.md) - applies the same retirement to VG's other routines
- [rind runs pyca/verified-garbage's proven code wherever it is fastest](/quest/m5/verified-garbage/README.md) - the epic whose leakage-contract decisions this finishes for ChaCha20-Poly1305
