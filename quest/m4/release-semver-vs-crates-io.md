# [S] Release checks compare each published crate's API against its last crates.io version

## Goal

On every scheduled publish from `stable`, before its bump commit is pushed, and every hand-published first version, `cargo-semver-checks` compares each Rust crate being published against its last released version on crates.io on the same release line and fails when the proposed version bump does not match the API change, while allowing zero-bump `main -> stable` promotions (whose version bumps happen afterward in the scheduled publish), and verified adapter upstream-parity patch fixes.

Non-goal: modifying `sh/release-check.sh` or `just release-check`, which [release-gate](/quest/m0/release-gate.md) deletes.

## Plan

Found by the re-review of [kixel-ai/rind#1039](https://github.com/kixel-ai/rind/pull/1039) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). `sh/semver.sh` compares each crate only against the branch merge-base (`--baseline-rev`) and skips crates when any commit subject or `PR_TITLE` contains `!`. When a crate's version is bumped manually ahead of a release, `release-plz` can retain that version even after breaking API changes land (as happened on the 0.3.3 proposal).

- Run the crates.io proposed-version `cargo-semver-checks` gate in `release.yml` on the bump commit before it is pushed to `stable`, and in the manual first-release preflight, strictly limited to the Rust crates that run is actually publishing to crates.io. Do NOT run it on zero-bump `main -> stable` Promotion PRs (which intentionally carry the published manifest version until `release-plz` proposes the next bump on `stable`). Keep the separate accidental-break check (`cargo-semver-checks` denying breaking API changes) on `stable` patch backports.
- Select each crate's crates.io baseline by querying the crates.io registry/index for the latest published non-yanked version on that crate's configured release line (matching the crate's major version for `>= 1.0`, or `0.<minor>` for `0.x` maintenance branches; never relying solely on `git tag -l --merged HEAD`, which misses a tag published from `main` before `stable` branched or before a back-sync, using merged tags only as supporting evidence). If crates.io has published versions on that release line but every one of them is yanked (for example when a maintainer yanks an adapter's only release while preparing a parity-fix patch per `CONTRIBUTING.md:217`), fall back to the most recent yanked version on that release line as the SemVer baseline (downloading its published archive/source and applying the parity-fix verification rule below). Skip the comparison only when crates.io has zero published versions (yanked or unyanked) on that release line yet (so a maintenance branch's first 2.0.0 release is never compared against `main`'s 3.0.0, later 2.0.x patches compare against 2.0.0, and a `stable` patch backport still compares against a predecessor first published from `main`). Verify the proposed `Cargo.toml` version satisfies the required semver bump (major / 0.x-minor for breaking changes, minor / patch for compatible changes); a `!` commit marker alone never skips this check.
- Preserve patch releases for verified adapter upstream-parity fixes (`CONTRIBUTING.md:217`): removing an API that a `rind-<consumer>` adapter accidentally added beyond its upstream must ship as a patch release (since `sh/adapter-versions.sh` forbids bumping past the upstream version line). Carry the parity-fix exception from `sh/semver.sh` into the release-time check with explicit, narrow verification that any removed adapter item is absent from the matching upstream crate version (verified against `admin/adapter-api`, never waived by a bare `!` marker).
- Test with (1) a breaking `rind` API diff against a patch-only bump (must fail), (2) the same breaking `rind` diff against a 0.x minor bump (must pass), (3) a zero-bump `main -> stable` promotion carrying an intentional breaking change (must not be rejected before `release-plz` runs), (4) a verified adapter parity removal at a patch bump (must pass), (5) a maintenance-line release (2.0.0 / 2.0.1 when 3.0.0 exists on crates.io, must skip on first 2.0.0 and compare against 2.0.0 on 2.0.1), and (6) a `release.yml` rerun with no crates left to publish when a Rust crate has an unbumped API break (must pass).

## Required

- [release-gate](/quest/m0/release-gate.md) - introduces the scheduled publish from `stable` and deletes `just release-check`

## Closes

- [#1381](https://github.com/kixel-ai/rind/issues/1381)
