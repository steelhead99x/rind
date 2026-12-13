# [S] Bound nextest parallelism for qemu-user ctgrind runs

## Goal

Emulated `admin/ctgrind` runs under `qemu-user` (`NEXTEST_PROFILE=ctgrind-emulated`) use a measured, conservative default nextest worker count so running portable-target constant-time checks locally does not spawn one `qemu-*` plus `valgrind` process per host core and push shared agent hosts into swap. `admin/ctgrind` preserves or selects the emulated profile (retaining the emulated hang bound) rather than overwriting `NEXTEST_PROFILE` with `ctgrind`, native `admin/ctgrind` runs keep their full-core default, and an explicit `--test-threads` or `NEXTEST_TEST_THREADS` override still works.

Non-goals: capping native `admin/ctgrind` runs (including native PowerPC/RISC-V/s390x hosts), changing `quest gate` admission accounting (tracked in `kixel-ai/quest`), or changing which tests or memcheck checks `admin/ctgrind` runs.

## Plan

- On a shared 32-core host during [kixel-ai/rind#859](https://github.com/kixel-ai/rind/pull/859) (implementing [ct-portable-targets](/quest/m2/confidence/ct-portable-targets.md) with qemu-backed `ctgrind-*` dev shells and `[profile.ctgrind-emulated]`), `nix develop .#ctgrind-powerpc --command admin/ctgrind unit --target powerpc-unknown-linux-gnu --release` spawned 32 `qemu-ppc` + `valgrind` memcheck processes at once, pushing load average to 130 (CPU pressure `some avg60` ~75%) and driving the host into swap for 40+ minutes.
- Measure the same prebuilt `powerpc-unknown-linux-gnu` unit suite at a few worker counts (for example 2, 4, and 8), recording total wall time, peak RSS of the whole process tree or cgroup, swap usage, and CPU/memory PSI pressure. Start low and raise only if shared-host measurements support it.
- Ensure `admin/ctgrind` selects or preserves `NEXTEST_PROFILE=ctgrind-emulated` for emulated memcheck runs instead of unconditionally exporting `NEXTEST_PROFILE=ctgrind` (`admin/ctgrind:82` on `main`; PR #859 already adds the `ctgrind-emulated` preservation and hang bound, so confirm it is active on `main` once #859 lands, or add it here if `ct-portable-targets` lands without it).
- Set the chosen `test-threads` default in `[profile.ctgrind-emulated]` (`.config/nextest.toml`, retaining its hang timeout), so the cap follows the emulated shell/driver profile rather than the target triple alone and never throttles a native target host by accident.
- Document the default bound and how to override it (`--test-threads` / `NEXTEST_TEST_THREADS`) in `.config/nextest.toml` and `admin/ctgrind`.
- Verify that the exact test list, failure exit code, and `--track-origins=yes` rerun behavior are unchanged, and confirm native `admin/ctgrind` still runs without the emulated cap.

## Hosts

- linux - `qemu-user` and `valgrind` memcheck runs require Linux

## Required

- [ct-portable-targets](/quest/m2/confidence/ct-portable-targets.md) - introduces the portable-target constant-time checks (whose [kixel-ai/rind#859](https://github.com/kixel-ai/rind/pull/859) adds the qemu-backed `ctgrind-*` dev shells and `[profile.ctgrind-emulated]`)

## Closes

- [#1836](https://github.com/kixel-ai/rind/issues/1836)
