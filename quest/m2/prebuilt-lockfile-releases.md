# [S] Prebuilt libraries re-release when a security fix changes only Cargo.lock

## Goal

A `Cargo.lock`-only change that alters the resolved runtime dependencies of `rind-python`, `rind-openssl`, or `rind-dart` triggers a patch bump and release of the affected prebuilt library packages so binary consumers receive dependency security fixes.

## Plan

Found by the re-review of [kixel-ai/rind#874](https://github.com/kixel-ai/rind/pull/874) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). `rind-python` and `rind-openssl` ship prebuilt binaries through `release-plz` with `git_only = true` (`publish = false`, `dependencies_update = false` in `.release-plz.toml`), while `rind-dart` is outside `.release-plz.toml` and cuts releases from manual tags via `.github/workflows/dart-release.yml`. A security fix touching only `Cargo.lock` (such as [kixel-ai/rind#1223](https://github.com/kixel-ai/rind/pull/1223) bumping `curve25519-dalek` for `RUSTSEC-2026-0620`) may therefore ship no new prebuilt binaries.

- Verify whether `release-plz` proposes a release of `git_only` library packages (`rind-python`, `rind-openssl`) when only their resolved `Cargo.lock` runtime dependencies change (its lockfile-only trigger is documented for binary targets).
- If `release-plz` does not detect it (and for `rind-dart`, which `release-plz` does not manage), add an automated check or release-prep step that diffs the resolved runtime dependency graph of `rind-python`, `rind-openssl`, and `rind-dart` across `Cargo.lock` changes and bumps (or flags) affected prebuilt packages so security fixes always reach binary releases.
- Keep dev-dependency-only lockfile changes (such as `pin-project-lite` under `rs-matter-sc`) from causing spurious prebuilt library bumps.

## Related

- [release-gate](/quest/m0/release-checks/release-gate.md) - moves `release-plz` onto `stable` and governs direct cuts

## Closes

- [#1379](https://github.com/kixel-ai/rind/issues/1379)
