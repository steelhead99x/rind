# [L] rind's release checks run in about 20 minutes on our runners

## Goal

`release-checks.yml` finishes in about 20 minutes of wall time on a release candidate. It runs on the self-hosted `public` runner class (and the `public-windows` and `public-aarch32` classes), not on GitHub's hosted runners, except for the macOS legs, which stay hosted until our own macOS runner takes public jobs. It caches through the shared `mbx` compile cache, Quest's task-result cache, and the Nix binary cache, so a leg whose inputs are unchanged is a cache hit. It shards every leg that would run past about 20 minutes, and runs no emulated leg: each moves to native hardware or out to batch or weekly signal. The PR records each leg's time before and after. 20 minutes is an aim, not a gate; a leg that still can't reach it is named with its measured time.

Non-goals: changing what a kept leg tests; speeding up the signal-only suites.

## Plan

Decided 2026-12-01 and 2026-12-02 by the maintainer (the cross-repo release model in [kixel-ai/quest#1158](https://github.com/kixel-ai/quest/pull/1158), superseding closed [kixel-ai/quest#1154](https://github.com/kixel-ai/quest/pull/1154), and rind's release checks):

- ✅ Aim the release checks at about 20 minutes, not a hard gate.
- ✅ Run them on the self-hosted `public` (or `private`) runner class, not GitHub-hosted.
- ✅ Cache aggressively: the shared `mbx` remote compile cache, Quest's task-result cache, and the Nix binary cache.
- ✅ Shard long suites.
- ✅ Keep slow signal-only work out of the release checks: miri, fuzz, coverage's measurement, benches, the AVX-512 and other SDE tiers (`x86-cpu`), the long proofs, and long measurements (mutation testing was deleted in [kixel-ai/rind#1208](https://github.com/kixel-ai/rind/pull/1208)). `prove` runs in them in `mode: strict` through Quest's task cache, reusing only matching strict verdicts (never `--fast` / `lean-fast-*` passes that skipped `kernel-replay` or external Lean kernels) and running strict verification on any cache miss.
- ✅ No emulation in the release checks. armv6, armv7 and Android's arm, armv7 and aarch64 test binaries move to a Raspberry Pi 5 `public-aarch32` class ([aarch32-pi](/quest/m1/release-aarch32-pi.md)). s390x, the big-endian leg, moves to IBM's free actionspz runners ([s390x-ibm](/quest/m1/release-s390x-ibm.md)). The powerpc, powerpc64, riscv64, riscv64-musl and loongarch64 qemu legs leave the release checks for batch or weekly signal, since s390x covers big-endian and i686 and armv7 cover 32-bit.
- ✅ `i686-windows` runs on the self-hosted Windows class with `mbx` caching (kixel-ai/dotfiles' `quest/m0/runner-classes/windows.md`), or is cut to a fast subset.
- ✅ x86_64 macOS has left CI (already removed from `.github/workflows/`).

Measured job times: median and maximum minutes over successful scheduled runs on `main`, 2026-11-24 to 2026-12-01, from `gh api .../actions/runs/<id>/jobs`. These are today's runners, all GitHub-hosted. Each leg's plan:

| Leg (workflow) | Runner today | Median / max | Emulated | Plan |
| --- | --- | --- | --- | --- |
| `i686-windows` (build) | windows-latest | 121 / 182 | no | `public-windows` with `mbx`; shard debug, doc and release passes, or cut to a fast subset |
| `android (i686-linux-android)` (build) | ubuntu-latest | 75 to 93 / 132 | `cross` image | native on `public` x86_64 against a bionic userspace, or signal |
| `qemu (powerpc)` (build) | ubuntu-latest | 80 / 98 | qemu | signal |
| `build (windows-latest)` (build) | windows-latest | 70 / 84 | no | `public-windows`; shard by tier (`sh/cpu-tiers.sh`) |
| `build (ubuntu-latest, stable)` (build) | ubuntu-latest | 60 / 64 | no | `public`; shard by tier and by debug and release |
| `android (arm-linux-androideabi)` (build) | ubuntu-latest | 45 to 57 / 63 | qemu-user | `public-aarch32` |
| `ios` (build) | macos-latest | 46 / 74 | simulator | hosted macOS; shard, or leave device builds to signal |
| `android (armv7-linux-androideabi)` (build) | ubuntu-latest | 37 to 41 / 56 | qemu-user | `public-aarch32` |
| `asan (ubuntu-24.04-arm)` (sanitizers) | ubuntu-24.04-arm | 39 / 41 | no | `public` aarch64 (Mac mini VM) or hosted arm; shard by tier |
| `build (windows-11-arm)` (build) | windows-11-arm | 36 / 37 | no | hosted (no self-hosted Windows on Arm); shard |
| `build (ubuntu-latest, nightly)` (build) | ubuntu-latest | 36 / 40 | no | `public`; shard |
| `build (macos-latest)` (build) | macos-latest | 34 / 36 | no | hosted macOS; shard |
| `qemu (armv6)`, `qemu (armv6-softfloat)` (build) | ubuntu-latest | 31, 26 / 48 | qemu | `public-aarch32` |
| `qemu (riscv64-musl)`, `qemu (riscv64)` (build) | ubuntu-latest | 28, 25 / 43 | qemu | signal |
| `armv7` (build) | ubuntu-24.04-arm | 27 / 30 | partly (qemu tiers) | `public-aarch32`, every tier native |
| `android (aarch64-linux-android)` (build) | ubuntu-latest | 20 to 24 / 25 | qemu-user | `public-aarch32` |
| `build (ubuntu-24.04-arm)` (build) | ubuntu-24.04-arm | 23 / 28 | no | `public` aarch64 or hosted arm |
| `qemu (s390x)` (build) | ubuntu-latest | 22 / 27 | qemu | IBM actionspz s390x, native |
| `Check` (check) | ubuntu-24.04 | 22 / 45 | no | `public`; `mbx` and task cache |
| `asan (ubuntu-latest)` (sanitizers) | ubuntu-latest | 22 / 26 | no | `public` |
| `qemu (powerpc64)`, `qemu (powerpc64le)` (build) | ubuntu-latest | 18, 16 / 24 | qemu | signal |
| `musl (x86_64)`, `musl (aarch64)` (build) | ubuntu-latest, -arm | 15, 12 / 19 | no | `public` |
| `qemu (loongarch64)` (build) | ubuntu-latest | 14 / 19 | qemu | signal |
| `qemu (i686)` (build) | ubuntu-latest | 14 / 17 | no (runs natively) | `public` |
| `acvp` (build) | ubuntu-24.04, -arm | 14, 8 / 16 | no | `public` |
| `dart-ios` (build) | macos-latest | 14 / 15 | simulator | hosted macOS |
| `wasm` (build) | ubuntu-latest | 13 / 19 | wasmtime and Node, not CPU emulation | `public` |
| `portable` (build) | ubuntu-latest | 12 / 18 | no | `public` |
| `android (x86_64-linux-android)` (build) | ubuntu-latest | 10 to 11 / 11 | `cross` image | native on `public` x86_64 |
| `dart-android` (build) | ubuntu-latest | 1 to 8 | Android emulator, its armv7 APK under ARM translation | signal until a native replacement exists |
| `dart` rows (build) | various | 1 to 8 | no | `public` or hosted per OS |
| `tsan` (sanitizers) | ubuntu-latest | 6 / 7 | no | `public` |
| `openmls` (build) | ubuntu-latest | 6 / 7 | no | interop, signal |
| `python` wheels and sdist | various | 2 to 6 / 10 | armv7 wheel's tests under qemu-user | `public`; the armv7 wheel's test on `public-aarch32` |
| `quality lints`, `regenerate`, `openssl-libraries` | various | 2 to 5 / 6 | no | `public` |
| `prove` keyed checks | ubuntu-24.04 | `hol-light-aarch64` 80 / 109, `hol-light-x86_64` 60 / 110, `lean` 39 / 63, `cosim` 38 / 43, `hol-light-armv7` 20 / 33 | `cosim` runs s2n-bignum's simulator | Quest's task cache, so a candidate reruns only a check whose inputs changed since a batch passed it |
| `coverage`, `spec-tests`, `vg`, `neon` | ubuntu-24.04, -arm | `measure (native)` 136 / 153, `spec-tests` rows 27 to 34 | no | signal |

Today the release checks' critical path is `i686-windows` at about two hours. After the moves above, the long poles are the Windows and native Linux builds' tier loops, which sharding by tier (`sh/cpu-tiers.sh`'s tiers) and by profile splits across slots, and any `prove` check whose inputs a `main -> stable` promotion or backport changed (bump-only `release-plz` PRs on `stable` take [release-gate](/quest/m0/release-checks/release-gate.md)'s fast path instead of rerunning `release-checks.yml`).

- Every leg in the release checks takes a runner-class input (`runs-on`), so the same reusable suite runs on our classes from `release-checks.yml` and on GitHub-hosted runners from the scheduled batches, which public async work stays on (kixel-ai/dotfiles' runner-class epic).
- Caching: build through `mbx` everywhere, as the merge queue does, with the remote cache the self-hosted classes share. Record each suite's task-cache key inputs in `quest.toml` so a candidate skips a leg whose inputs a batch already passed. A key covers more than files: the target, the test configuration (profile, features, `RIND_CPU_DISABLE_*` tier), and the runner capabilities the leg exercises, such as native versus emulated execution and the CPU features `admin/prove`'s `cosim` key already records (SHA extensions, AVX-512). So a hosted qemu pass never stands in for a native Pi leg, and an AVX-512 runner's pass never stands in for one without it. Pull Nix closures from the binary cache instead of building dev shells per job.
- Android's x86_64 and i686 test binaries run under `cross`'s images today. Run them natively on the x86_64 `public` class against a bionic userspace (the NDK ships no runnable linker), as [aarch32-pi](/quest/m1/release-aarch32-pi.md) plans for the arm ones, or move them to signal if that doesn't work. x86_64's already run natively inside `cross`'s image, whose bionic userspace serves; [android-i686-native](/quest/m0/release-checks/android-i686-native.md) does the same for i686.
- `qemu (i686)` runs natively on the x86_64 runner, as `build.yml`'s comment says. It stays, renamed out of the `qemu` matrix if the emulated legs leave it.
- `cosim` runs s2n-bignum's x86 simulator to check rind's additions against the real CPU. That is the check itself, not emulating a missing CPU, so it stays a keyed `prove` check behind the task cache.
- Measure the release checks on a dispatch after each move and record the table's after column in the PR.

## Waiting

- kixel-ai/dotfiles: the self-hosted Windows class takes rind's release-candidate legs ([quest/m0/runner-classes/windows.md](https://github.com/kixel-ai/dotfiles/blob/main/quest/m0/runner-classes/windows.md)), and its group admits `release-checks.yml` (at `@main`, `@stable`, and `@rustcrypto-prev`) on `stable`'s merge queue (`quest-queue/stable/`), `rustcrypto-prev`'s queue, and authorized `workflow_dispatch` runs on `main`, `stable`, or `rustcrypto-prev` for an authorized SHA; check that `windows.md` is deleted from dotfiles' `main` and that a `runs-on: [self-hosted, public-windows]` job starts via an authorized `workflow_dispatch` on `main` or `stable` (or a `stable` queue-triggered run).

## Required

- [release-gate](/quest/m0/release-checks/release-gate.md) - creates `release-checks.yml`, whose legs this places and caches

## Related

- [android-i686-native](/quest/m0/release-checks/android-i686-native.md) - runs the i686 Android leg natively inside cross's image
- [aarch32-pi](/quest/m1/release-aarch32-pi.md) - the armv6, armv7 and Android ARM legs' native runner
- [s390x-ibm](/quest/m1/release-s390x-ibm.md) - the big-endian leg's native runner
