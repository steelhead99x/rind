# [XS] Verify the Rust package set before publishing its first crate

## Goal

Every release candidate packages and verifies the entire set of publishable workspace crates together (with sibling candidate versions available for dependency resolution) before any crate is uploaded to crates.io, runnable both locally without registry credentials and in release checks.

## Plan

- Today `sh/release.sh` calls `release-plz release` directly without prior whole-set `cargo package` verification. Workspace CI resolves path dependencies locally, so a manifest/packaging error or missing build input in an adapter late in the batch can fail only after `rind` or earlier crates are irreversibly published.
- `sh/package-preflight.sh` is the local script (reading `.release-plz.toml`, packaging the eligible set together, verifying with sibling archives available; tested by `sh/test-package-preflight.sh`). This quest runs it in `release-checks.yml` (after `release-gate` lands) on every release candidate, needing no crates.io credentials there either. A clean checkout needs no arguments; the script refuses flags that would skip verification.

## Required

- [release-gate](/quest/m0/release-checks/release-gate.md) - establishes `release-checks.yml` where this preflight runs on release candidates

## Closes

- [#1341](https://github.com/kixel-ai/rind/issues/1341)
