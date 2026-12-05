# [S] A local script packages and verifies the whole publishable crate set together

## Goal

A script, runnable locally without crates.io credentials (say `sh/package-preflight.sh`), packages every crate the next release could publish in one Cargo run and verifies each archive with its sibling candidates' archives available, so a crate depending on an unreleased sibling version in the same batch resolves, and a manifest or packaging error in any crate fails before anything is uploaded. It uploads nothing and changes no workflow: [package-preflight](/quest/m0/release-checks/package-preflight.md) wires it into `release-checks.yml`.

## Plan

Split out of [package-preflight](/quest/m0/release-checks/package-preflight.md) on 2026-12-05 (maintainer), so this part lands before [release-gate](/quest/m0/release-checks/release-gate.md) creates `release-checks.yml`.

- Eligible set: workspace crates crates.io accepts (`publish` unset), less every `.release-plz.toml` package with `release = false` or `git_only = true`. Read the TOML with a parser, not `grep`, and print the set.
- Package them together with one `cargo package --locked` naming every eligible crate, whose verification builds each archive against the others through Cargo's temporary local registry, so no sibling needs to be on crates.io. Fail if the pinned toolchain's Cargo cannot verify unpublished siblings that way, rather than verifying crates one by one.
- Test with a fixture workspace: a core crate and an adapter depending on the core's new version, neither on crates.io, passes; the same with a build input the adapter's package omits, and again with a registry dependency that cannot resolve, each fails naming the adapter. Keep the fixture offline where Cargo allows, and register the test in `sh/dispatch.sh` so it runs when the script or `.release-plz.toml` changes, as `sh/test-dispatch.sh` does.
- Run the script once on the real workspace and record in the PR which crates it packaged and how long it took.

## Related

- [package-preflight](/quest/m0/release-checks/package-preflight.md) - runs this script in `release-checks.yml`
