# [S] Verify the Rust package set before publishing its first crate

## Goal

Every scheduled publish packages and verifies the entire set of publishable workspace crates together (with sibling candidate versions available for dependency resolution) before any crate is uploaded to crates.io, runnable both locally without registry credentials and in `release.yml` before the bump commit is pushed to `stable`.

## Plan

- Today `sh/release.sh` calls `release-plz release` directly without prior whole-set `cargo package` verification. Workspace CI resolves path dependencies locally, so a manifest/packaging error or missing build input in an adapter late in the batch can fail only after `rind` or earlier crates are irreversibly published.
- Build a preflight script/check that reads `.release-plz.toml` to exclude held (`release = false`) and `git_only = true` crates, packages the eligible candidate set together, and runs Cargo's archive verification with sibling candidate archives available (supporting crates that depend on an unreleased sibling version in the same batch).
- Keep the check runnable locally without crates.io credentials and run it in `release.yml` on the bump commit before its push, replacing the plain `cargo package` step [release-gate](/quest/m0/release-gate.md) adds. `release-checks.yml` sees only promotions and backports, whose versions are not yet bumped.
- Verify with a test exercising a core crate and an adapter depending on its new candidate version (neither yet on crates.io), confirming that an omitted build input or unresolvable registry dependency in the second crate fails before any upload.

## Required

- [release-gate](/quest/m0/release-gate.md) - establishes the scheduled publish this preflight guards

## Closes

- [#1341](https://github.com/kixel-ai/rind/issues/1341)
