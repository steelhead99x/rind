# [XS] Release checks compare each published crate's API against its last crates.io version

## Goal

On every `release-plz` Release PR (including its bump-only fast path on `stable`) and every crates.io direct cut, `cargo-semver-checks` compares each Rust crate being published against its last released version on crates.io on the same release line and fails when the proposed version bump does not match the API change, while allowing zero-bump `main -> stable` promotions (whose version bumps happen afterward in `release-plz` on `stable`), non-crates.io direct cuts (such as Dart or PyPI-only tags), and verified adapter upstream-parity patch fixes.

Non-goal: modifying `sh/release-check.sh` or `just release-check`, which [release-gate](/quest/m0/release-checks/release-gate.md) deletes.

## Plan

Found by the re-review of [kixel-ai/rind#1039](https://github.com/kixel-ai/rind/pull/1039) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). `sh/semver.sh` compares each crate only against the branch merge-base (`--baseline-rev`) and skips crates when any commit subject or `PR_TITLE` contains `!`. When a crate's version is bumped manually ahead of a release, `release-plz` can retain that version even after breaking API changes land (as happened on the 0.3.3 proposal).

- Run the crates.io proposed-version `cargo-semver-checks` gate on `release-plz` Release PRs (including the `stable` bump-only fast path) and on crates.io direct cuts (`release.yml` / manual first-release preflight), strictly limited to the Rust crates that PR or direct cut is actually publishing to crates.io. Do NOT run it on zero-bump `main -> stable` Promotion PRs (which intentionally carry the published manifest version until `release-plz` proposes the next bump on `stable`), and do NOT check unrelated unpublished Rust crates during Dart (`rind-dart-v*`, `rind-cryptography-v*`), PyPI, or OpenSSL-only direct cuts (which still run exact-commit `release-checks.yml`). Keep the separate accidental-break check (`cargo-semver-checks` denying breaking API changes) on `stable` patch backports.
- Run [release-semver-baseline](/quest/m2/release-semver-baseline.md)'s script for that set; it selects each crate's crates.io baseline (its last release before the proposed version, with the yanked fallback and the skip when there is none), runs `cargo-semver-checks`, and applies the adapter parity-fix exception. This quest decides which crates each release PR or direct cut passes it.
- Test the wiring with (1) a `release-plz` Release PR whose crate has a breaking API diff at a patch bump (must fail), (2) a zero-bump `main -> stable` promotion carrying an intentional breaking change (must not be rejected before `release-plz` runs), and (3) a Dart-only direct cut when a Rust crate has an unbumped API break (must pass). The script's own cases (bump types, parity fixes, maintenance lines, yanked baselines) are tested where it lands.

## Required

- [release-semver-baseline](/quest/m2/release-semver-baseline.md) - the local script that finds each baseline and runs `cargo-semver-checks`
- [release-gate](/quest/m0/release-checks/release-gate.md) - introduces `release-checks.yml`, `stable`'s bump-only fast path, and deletes `just release-check`

## Closes

- [#1381](https://github.com/kixel-ai/rind/issues/1381)
