# [M] Audit dependencies

## Goal

Audit every dependency, pin, and tool version the repository takes, proposing updates, removals, or follow-up quests for what lags or is unused, and update the baseline for the next run.

## Plan

Baseline from the 2026-11-21 run (m1), which covered releases through that date; its findings and results stay in its PR.

- Scope it covered: every `Cargo.toml` and `Cargo.lock` (the workspace, `fuzz`, `rind-bench`, the three standalone workspaces `admin/build-cost-fixtures/*`, `patch/fixture`, and the `thirdparty/blind-rsa-signatures` fork), `flake.nix` and its pins, `.github` actions and the tool versions workflows install, `site` and `site/deploy` (bun), and the two `pyproject.toml` files. The copied code and the crates' routine updates belong to [upstream-updates](/quest/m1/upstream-updates.md); the audit read its pins, not their diffs.
- Check first: [blind-rsa-upstream](/quest/m2/blind-rsa-upstream.md), if still open. Then the libcrux release wave of 2026-11-19 (0.0.10 to 0.0.12 across the `libcrux-*` crates), hpke-rs 0.8.1, crabgrind 0.6.0, and x509-cert 0.3.1, which `sh/cooldown.sh` kept out of the lock until 2026-11-26. `rind-bench`'s libcrux crates trail `rind`'s and `fuzz`'s, which is why the lock holds two or three of each `libcrux-*` crate and crabgrind 0.2, 0.3, and 0.4.
- Holds that are decided: `untrusted` 0.7 in `rind-aws-lc-rs` mirrors aws-lc-rs; `foreign-types` 0.3 is the openssl crate's; `p256`, `p384`, `p521`, and `rand_core` 0.13 and 0.6 in `rind` and `fuzz` are voprf 0.5's; `voprf =0.6.0-pre.2` in `rind-bench` is the only release on RustCrypto's current curves; `rust-version` 1.91 in `rind-openmls`, 1.94 in `fuzz`, and 1.95 in `rind-bench` each name their cause.
- Decided on the last run's PR (maintainer, 2026-12-03): `deny.toml`'s licence allowances that match no locked crate (`0BSD`, `Zlib`, `CDLA-Permissive-2.0`) stay as standing policy, so `cargo deny`'s warning about them is no finding; and compile time per dependency feature is `admin/build-cost`'s, so the audit runs no `cargo build --timings`.
- Method that worked: `cargo deny check` in `nix develop` (it fetches the advisory database into `CARGO_HOME`, about five minutes cold), `sh/tool-pins.sh --latest` for the tools workflows install by hand, the crates.io sparse index for latest releases and each locked version's `rust_version`, `git ls-remote --tags` for actions and tools, and a bare `--filter=blob:none` clone for fork drift.
- `python.yml`'s `cryptography==` pin needs a wheel on each runner that installs it: pyca/cryptography 51 added Windows on Arm wheels (so that row can drop `pyca: "0"` once the pin takes 51), and none since 48.0.1 serve Intel macOS. The `mypy` pin's `librt` and `ast-serialize` have no armv7 wheels, so that container skips stubtest.
- A dependency a grep finds no use of may still be used: `fuzz` compiles `rind/tests/oracle/*.rs` and `rind/src/test/reference.rs` through `#[path]`, so `libcrux-ed25519` and `libcrux-p256` show no use in `fuzz/`; macros name `p384`, `p521`, and the `frost-*` crates; `md-5`'s library is `md5`. Remove it and `cargo check --all-targets` before calling it unused.
- Left out: Lean, Aeneas, and Mathlib pins (the proof re-audit's), and Nix packages the shells take from nixpkgs.

## Role

- advice

## Required

- [m1](/quest/m1/README.md) - the audit runs once per milestone

## Scheduled

- 2026-11-28 - one week after the last run
