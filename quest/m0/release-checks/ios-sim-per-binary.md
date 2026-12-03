# [S] Run one iOS simulator launch per Rust test binary

## Goal

The `ios` CI and release-check job runs each compiled Rust test binary once inside the booted iOS simulator (instead of invoking `xcrun simctl spawn` per individual test), significantly cutting its 46-74 minute hosted-macOS runtime while preserving debug/release coverage, environment forwarding, clear failure output, and hang timeouts.

## Plan

- `.github/workflows/build.yml:446-453` runs `cargo nextest run` (debug and release, ~2,000 tests each) with `sh/ios-simulator.sh` (`exec xcrun simctl spawn booted "$@"`), spawning ~4,000 separate simulator processes.
- First inspect existing `ios` job logs to separate compilation, discovery, and execution time so the speedup is measured cleanly.
- Follow the pattern in `admin/x86-cpu:17-21` (which replaced nextest with per-binary `cargo test` plus a per-binary timeout to avoid per-test SDE startup overhead): run each libtest binary once inside the booted simulator with a hang timeout and forwarded environment variables, keeping per-test isolation only for any specific test that requires it.
- Record before and after execution times for the `ios` leg.

## Related

- [speed](/quest/m0/release-checks/speed.md) - `ios` is a hosted-macOS critical-path leg in `release-checks.yml`

## Closes

- [#1349](https://github.com/kixel-ai/rind/issues/1349)
