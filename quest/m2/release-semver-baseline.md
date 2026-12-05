# [S] A local script checks each crate's API against its last crates.io release on the same line

## Goal

A script, runnable locally without credentials (say `sh/semver-release.sh [CRATE...]`, defaulting to every workspace crate crates.io accepts, `publish` unset), finds each named crate's crates.io baseline (its last release before HEAD's version) and runs `cargo-semver-checks` against it, failing when the crate's `Cargo.toml` version at HEAD is not the bump its API change needs. It changes no workflow: [release-semver-vs-crates-io](/quest/m2/release-semver-vs-crates-io.md) decides which release PRs and direct cuts run it, and on which crates.

Non-goal: replacing `sh/semver.sh`'s merge-base check on ordinary PRs.

## Plan

Split out of [release-semver-vs-crates-io](/quest/m2/release-semver-vs-crates-io.md) on 2026-12-05 (maintainer), so this part lands before [release-gate](/quest/m0/release-checks/release-gate.md) creates `release-checks.yml`.

- Baseline: read the crate's versions from the sparse index (`index.crates.io`, which records `yanked`; no token). The newest version below the crate's version at HEAD picks the release line (its major version for `>= 1.0`, `0.<minor>` below it); take that line's newest non-yanked version below HEAD's, or, when every one is yanked (as when the maintainer yanks an adapter's only release while preparing a parity-fix patch), the newest yanked one; if `--baseline-version` refuses a yanked version, download its `.crate` from `static.crates.io` and pass `--baseline-root`. So a 0.x minor bump (0.4.1 -> 0.5.0) compares against 0.4.1, `rustcrypto-prev`'s first `rind-signature` 2.0.0 never compares against `main`'s 3.0.0, and 2.0.1 compares against 2.0.0. Merged git tags may serve as supporting evidence, never as the only source, since a tag published from `main` before `stable` branched or before a back-sync is not merged, yet a `stable` patch backport must still compare against it.
- Check for an unbumped crate first, before looking for a baseline. HEAD's version already on crates.io (unbumped): fail for a crate named on the command line, since it is not a release; with no arguments, print that the crate is skipped as unbumped. Never let cargo-semver-checks treat an equal version as an implied minor release, under which a 0.x break passes. Otherwise, with no version below HEAD's on crates.io, print that the crate is skipped and why, and pass.
- Run `cargo semver-checks --package <crate>` against that baseline with the release type cargo-semver-checks reads from the manifest versions; a `!` commit marker never skips it.
- Carry `sh/semver.sh`'s adapter parity-fix exception (`CONTRIBUTING.md`'s adapter versioning rule) into this check narrowly: a patch release may remove an adapter item only when `admin/adapter-api` shows that item absent from the matching upstream version; anything else removed still fails.
- Let tests point the script at a fixture index and fixture crates (an environment override for the index location and `.crate` download), so its test runs offline. Cover: (1) a breaking API diff at a patch bump fails; (2) the same diff at a 0.x minor bump passes, asserting it compared against the previous minor's release rather than skipping; (3) an unbumped crate whose only published version equals HEAD's, with a breaking diff, fails when named and is reported skipped without arguments; (4) a verified adapter parity removal at a patch bump passes, and an unverified one fails; (5) a maintenance line (2.0.0 with 3.0.0 published) skips, and 2.0.1 compares against 2.0.0; (6) an all-yanked line falls back to its newest yanked version. Register the test in `sh/dispatch.sh` so it runs when the script changes, as `sh/test-dispatch.sh` does.

## Related

- [release-semver-vs-crates-io](/quest/m2/release-semver-vs-crates-io.md) - wires this script into release PRs and crates.io direct cuts
