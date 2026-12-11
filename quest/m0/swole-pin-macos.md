# [S] Bump rind's swole pin so benches build on Apple hosts

## Goal

Move rind's `swole` pin (`flake.nix`'s `swole.url` and `rind-bench/Cargo.toml`'s `swole` rev, together) past [kixel-ai/swole#271](https://github.com/kixel-ai/swole/issues/271)'s fix, so `nix run .#swole -- bench` builds and runs on `kixtop` and `mini` (Apple silicon) as CONTRIBUTING's paired benchmarks expect.

Non-goals: changing rind-bench's benchmarks or the report's hosts.

## Plan

Found in [kixel-ai/rind#1774](https://github.com/kixel-ai/rind/pull/1774): the current pin, `80e06eb967c0a7833a9a289ebac687eb301f1b91` (2026-12-07 05:01 UTC), predates swole#271's fix (closed 2026-12-07 16:17 UTC) and fails to build on macOS (its `doctor.rs` libc use). Benchmarking that PR on `kixtop` needed `nix develop --command nix run github:kixel-ai/swole/dd50dc1b6cb2 -- bench ...`, a runner that no longer matches rind-bench's harness pin.

Implementation:
- Bump both pins to one swole `main` commit containing the fix, in one commit: set it in `flake.nix`'s literal `swole.url` and `rind-bench/Cargo.toml`'s `swole` rev, then `nix flake lock --update-input swole` and `cargo update -p swole` (`nix flake update swole` alone keeps the literal commit).
- Check `nix run .#swole -- bench --benchmarks <one aes_gcm row> -- -p rind-bench --bench aes_gcm` on `kixtop` and on a Linux host, and `just ci`.
- `flake.nix` warns that a bump can move every instruction count and a new Valgrind starts new series: compare swole's pinned nixpkgs Valgrind before and after, and state in the PR whether the weekly `bench` workflow's series continue.
