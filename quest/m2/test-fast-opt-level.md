# [S] Decide whether test-fast still needs rind at opt-level 2

## Goal

A timed decision on `Cargo.toml`'s `[profile.test-fast.package.rind]` override, which builds `rind` at `opt-level = 2` in the `test-fast` profile (the rest of that profile is at 1). The override is dropped, with the text that explains it, if rind's tests at opt-level 1 still finish well inside `.config/nextest.toml`'s bounds; otherwise it stays and its comment names the measurement that keeps it. Either way, the stale ctgrind figure in `.config/nextest.toml` is re-measured.

## Plan

- Owner decision (2026-12-05): time it and decide, rather than dropping or keeping the override untimed.
- Start after fork PR [steelhead99x/rind#424](https://github.com/steelhead99x/rind/pull/424) merges. It rewrites the AVX2 Ed25519 port (`rind/src/low/x86_64/edwards25519_msm_avx2.rs`) as straight-line code, the slow path the override was added for. On a shared VM after it, one multiplication took 38 to 39 µs at opt 1 against 33 to 37 µs at opt 2 under test-fast, which suggests the override no longer earns its cost but decides nothing on that VM's noise.
- On an AMD family 19h report host such as `nixos` (where the AVX-512-denied tier also takes the AVX2 path, unlike Intel hosts such as `desktop`), time on the same commit at opt 1 (override removed) and opt 2 (override present):
  - the whole test suite as `just check` runs it (`cargo nextest run --cargo-profile test-fast`), wall clock and the slowest tests;
  - `sh/cpu-tiers.sh --build-tests`, every tier, including the AVX-512-denied and no-ADX tiers where VOPRF's `largest_batch` takes the AVX2 path.
  Include build time: dropping opt 2 should shorten rind's compile, which is part of the trade.
- If opt 1 keeps every test comfortably inside its profile's bound (about half of `period` × `terminate-after`, as the file's header comment sets it), delete the override and its comment in `Cargo.toml`, the opt-level 2 comment in `sh/cpu-tiers.sh`, and CONTRIBUTING.md's sentence that `rind` takes `opt-level = 2` under test-fast. Otherwise keep it and replace its comment's reasoning with the measured times.
- Re-measure `.config/nextest.toml`'s ctgrind comment, which cites 1362 s for VOPRF's largest batch in the portable backend's 64-bit debug build under `admin/ctgrind`. Update the figure. Lower the `[profile.ctgrind]` bound only to about twice the slowest test without its own override across every row sharing the profile (ARMv7 debug included), taken from current scheduled ctgrind timings, since another test or row may now be the slowest.
- Record the hosts, commits, and times in the PR's `## Validation`.
