# [S] i686 Android tests run natively under cross

## Goal

`Cross.toml` runs `i686-linux-android`'s test binaries with `runner = "native"`, as it does x86_64's, and `build.yml`'s `android (i686-linux-android)` job passes in a fraction of its qemu time (75 to 93 minutes median on 2026-12-01, a 270-minute timeout). The `UPSTREAM.md` entry "cross's i686 Android image cannot run its binaries natively" names the new workaround.

## Plan

The native runs die of SIGSYS because cross's seccomp profile for 32-bit Android names no architectures, so it admits only x86_64 system calls ([cross-rs/cross#1826](https://github.com/cross-rs/cross/issues/1826)). cross writes the profile only when `target/i686-linux-android/seccomp.json` is missing, so write that file first, cross's `src/docker/seccomp.json` at the pinned revision with `"architectures": ["SCMP_ARCH_X86_64", "SCMP_ARCH_X86", "SCMP_ARCH_X32"]` added, from wherever the job and local runs both reach (such as the step that installs cross, or a script `sh/dispatch.sh` calls). The triage verified a test suite of several hundred tests passes natively with it. The portable backend still runs, since rind's i686 dispatch is portable; native runs use the runner's CPU, which changes nothing for it. Lower the job's `minutes` to what it then measures, and record the before and after in the PR.

## Hosts

- linux - requires x86_64 Linux with Docker and `cross`

## Related

- [speed](/quest/m1/release-checks-speed.md) - plans this leg's native run in the release checks
