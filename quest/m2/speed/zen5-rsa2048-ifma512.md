# [S] Dispatch Zen 5 RSA-2048 IFMA CRT to the 512-bit-multiplier form

## Goal

Dispatch RSA-2048 IFMA CRT (`w == 16`) on Zen 5 (`FAMILY_1AH`) to `vg_rsa_private_crt_precomputed_ifma512` while keeping Zen 4 on `vg_rsa_private_crt_precomputed_ifma` and leaving 3072-bit and 4096-bit dispatch unchanged, verified by paired Zen 5/Zen 4 timings and an SDE constant-time test without `AVX512_FP16`.

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ add explicit Zen 5 dispatch for RSA-2048 IFMA CRT using the existing `FAMILY_1AH` detection (rejected: closing because Zen 5 RSA-2048 already beats `aws-lc-rs`).

- On Ryzen 9 9950X (Zen 5, `fedora`), `vg_rsa_private_crt_precomputed_ifma512` took 106 us vs 141 us (0.75x) for `vg_rsa_private_crt_precomputed_ifma` at 2048 bits, while Zen 4 (EPYC 9V74) reversed (246 vs 210 us, 1.17x) and 4096 bits measured equal on every CPU (on `main`, 3072-bit IFMA CRT is `fp16()`-only in `try_new`, with PR [#1661](https://github.com/kixel-ai/rind/pull/1661) widening 3072-bit to all IFMA CPUs where both forms also measured equal). Currently `IfmaCrt::crt` (`rind/src/low/x86_64/rsa_ifma.rs:332-335`) chooses `crt_vg512` by `token.fp16()`, which Zen 5 lacks.
- `rind/src/low/x86_64/cpu.rs` already decodes Zen 5 as `FAMILY_1AH` (`amd && family == 0x1a`, toggleable via `RIND_CPU_DISABLE_family1ah`) and exposes `HaveAvx512ForAesGcm::is_zen5()`. Expose `is_zen5()` on `HaveAvx512ForRsa` (conservative fallback to `ifma` on unknown CPUs/VMs) and gate the `is_zen5()` choice strictly on `w == 16` (`token.fp16() || (self.w == 16 && token.is_zen5())`) so 3072-bit and 4096-bit dispatch remain untouched.
- Confirm `vg_rsa_private_crt_precomputed_ifma512` uses no `AVX512_FP16` instructions, and add a separately named non-FP16 constant-time SDE test (for example `ct_sde_crt_ifma512_2048_nofp16`, distinct from the existing Sapphire Rapids `ct_sde_crt_ifma512_2048` at `rind/src/low/x86_64/rsa_ifma.rs:468`). Because Intel SDE models never report AMD family `0x1a`, reach `crt_vg512` on an Ice Lake (non-FP16) SDE run via a test-only force helper (like `cpu::force_vg_contracts`) or a direct `crt_vg512` trace, updating `.github/workflows/ctgrind.yml` and `TESTING.md`.
- Verify `proofs/Rind/X86_64/VgRsa.lean` and `RsaPrivKey.lean` remain valid (`ifma_crt_spec` already covers both kernels), and record paired native timings on Zen 5 (`fedora`), Zen 4, and an Intel control.

## Related

- Re-sweep VG 7768cb5e dispatch ([kixel-ai/rind#1661](https://github.com/kixel-ai/rind/pull/1661)) - measured this while re-sweeping RSA-3072 and left 2048-bit dispatch on `fp16()`

## Closes

- [#1675](https://github.com/kixel-ai/rind/issues/1675)
