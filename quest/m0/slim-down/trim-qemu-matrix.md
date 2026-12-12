# [S] Trim the 10-arch QEMU matrix to three representative targets

## Goal

`.github/workflows/build.yml`'s `qemu` matrix runs three representative portable-backend targets (`s390x` for 64-bit big-endian, `powerpc` for 32-bit big-endian, and `riscv64` for 64-bit little-endian; 32-bit little-endian portable coverage stays on `i686-windows`, `android (i686-linux-android)`, and `android (arm-linux-androideabi)` ARMv5TE), removing the seven redundant QEMU legs (`riscv64-musl`, `loongarch64`, `armv6`, `armv6-softfloat`, `powerpc64le`, `powerpc64`, `i686`) and their unused Nix cross-toolchain devShells.

Non-goals: dropping `armv7`, `i686-windows`, `wasm`, `android`, `ios`, `musl`, ESP32-S3, `admin/ct-vartime`'s cross-architecture `TARGETS` scan, or `i686` Linux Valgrind coverage in [ct-portable-targets](/quest/m2/confidence/ct-portable-targets.md).

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ trim `build.yml`'s 10-target QEMU matrix to 3 representative targets (`s390x`, `powerpc`, `riscv64`) while keeping `armv7` custom assembly (with `armv7` proofs parked in `m5`) and ESP32-S3 (rejected: keeping all 10 redundant QEMU targets; dropping `armv7` assembly or ESP32-S3).

Steps:

- Narrow `.github/workflows/build.yml`'s `qemu.strategy.matrix.shell` from `[s390x, riscv64, riscv64-musl, loongarch64, armv6, armv6-softfloat, powerpc64le, powerpc64, powerpc, i686]` to `[s390x, powerpc, riscv64]`.
- Remove the unused cross-toolchain devShells (`riscv64-musl`, `loongarch64`, `armv6`, `armv6-softfloat`, `powerpc64le`, `powerpc64`) from `flake.nix` and any references in `sh/qemu.sh`, `sh/dispatch.sh`, `justfile`, `PLATFORMS.md`, and `TESTING.md`. Keep `flake.nix`'s `i686` devShell only if `ctgrind` / [ct-portable-targets](/quest/m2/confidence/ct-portable-targets.md) uses it for native 32-bit x86 Valgrind (otherwise `ct-portable-targets` runs `i686` in `.#ctgrind`). Keep `admin/ct-vartime`'s `TARGETS` intact (it scans `loongarch64`, `powerpc64`, `arm`, etc. for variable-time instructions cheaply without QEMU).
- Verify with `just ci` and `quest check`.
