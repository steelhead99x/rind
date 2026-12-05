# [S] A local script checks each crate's API against its last crates.io release on the same line

## Goal

A script, runnable locally without credentials (say `sh/semver-release.sh [CRATE...]`, defaulting to every workspace crate crates.io accepts, `publish` unset), finds each named crate's crates.io baseline on its release line and runs `cargo-semver-checks` against it, failing when the crate's `Cargo.toml` version at HEAD is not the bump its API change needs. It changes no workflow: [release-semver-vs-crates-io](/quest/m2/release-semver-vs-crates-io.md) decides which release PRs and direct cuts run it, and on which crates.

Non-goal: replacing `sh/semver.sh`'s merge-base check on ordinary PRs.

## Plan

Split out of [release-semver-vs-crates-io](/quest/m2/release-semver-vs-crates-io.md) on 2026-12-05 (maintainer), so this part lands before [release-gate](/quest/m0/release-checks/release-gate.md) creates `release-checks.yml`.

- Release line: the major version for `>= 1.0`, `0.<minor>` below it, read from the crate's version at HEAD (so `rustcrypto-prev`'s `rind-digest` 0.10.x, `rind-aead` 0.5.x, and `rind-signature` 2.x never compare against `main`'s newer majors).
- Baseline: the newest non-yanked crates.io version on that line, read from the sparse index (`index.crates.io`, which records `yanked`; no token). Merged git tags may serve as supporting evidence, never as the only source, since a tag published from `main` before `stable` branched or before a back-sync is not merged, yet a `stable` patch backport must still compare against it. When every version on the line is yanked (as when the maintainer yanks an adapter's only release while preparing a parity-fix patch), use the newest yanked one; if `--baseline-version` refuses it, download its `.crate` from `static.crates.io` and pass `--baseline-root`. When the line has no versions at all, print that the crate is skipped and why, and pass.
- Run `cargo semver-checks --package <crate>` against that baseline with the release type cargo-semver-checks reads from the manifest versions; a `!` commit marker never skips it.
- Carry `sh/semver.sh`'s adapter parity-fix exception (`CONTRIBUTING.md`'s adapter versioning rule) into this check narrowly: a patch release may remove an adapter item only when `admin/adapter-api` shows that item absent from the matching upstream version; anything else removed still fails.
- Let tests point the script at a fixture index and fixture crates (an environment override for the index location and `.crate` download), so its test runs offline. Cover: (1) a breaking API diff at a patch bump fails; (2) the same diff at a 0.x minor bump passes; (3) a verified adapter parity removal at a patch bump passes, and an unverified one fails; (4) a maintenance line (2.0.0 with 3.0.0 published) skips, and 2.0.1 compares against 2.0.0; (5) an all-yanked line falls back to its newest yanked version. Register the test in `sh/dispatch.sh` so it runs when the script changes, as `sh/test-dispatch.sh` does.

## Related

- [release-semver-vs-crates-io](/quest/m2/release-semver-vs-crates-io.md) - wires this script into release PRs and crates.io direct cuts
