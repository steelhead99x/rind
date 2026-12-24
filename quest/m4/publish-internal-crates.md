# [XS] Publish rind-low on crates.io

## Goal

Perform the one-time manual crates.io `publish-new` bootstrap, git tagging, and crates.io trusted-publisher setup (with "require trusted publishing" enabled) for `rind-low` immediately after [extract-rind-low](/quest/m4/extract-rind-low.md) lands, following `CONTRIBUTING.md#releases`'s first-version publishing procedure as it reads when this runs, so `release-plz` can publish future `rind` releases automatically through `.github/workflows/release.yml` without freezing releases.

Non-goals: publishing the test crate `rind-tests`, bypassing the active release verification procedure in `CONTRIBUTING.md#releases`, or storing any long-lived crates.io API token.

## Plan

Per `CONTRIBUTING.md#releases`, crates.io trusted publishing cannot create a brand-new crate, so `rind-low` must have its first version (matching `rind`'s version in lockstep) published once by hand from `main` using a short-lived `publish-new`-scoped token (revoked immediately after), its `rind-low-v<version>` tag pushed, and `release.yml` + `publish` environment configured as its trusted publisher with "require trusted publishing" turned on.

Follow `CONTRIBUTING.md#releases`'s first-version publishing checklist verbatim as it reads when this quest runs (including any exact-SHA release-verification preflight added once [release-gate](/quest/m0/release-gate.md) lands). Complete this right after [extract-rind-low](/quest/m4/extract-rind-low.md) merges and before promoting it to `stable`, or, until [release-gate](/quest/m0/release-gate.md) lands, before merging the next `release-plz` release PR that bumps `rind`. If [extract-rind-low](/quest/m4/extract-rind-low.md) is skipped at its measurement gate, delete this quest via `quest rm` in the same PR.

## Waiting

- Maintainer (action): follow `CONTRIBUTING.md#releases`'s first-version publishing procedure on `main` (including any exact-SHA release preflight it requires when this runs) to publish `rind-low`'s initial lockstep version with a short-lived `publish-new` crates.io token, push its `rind-low-v<version>` tag, configure `release.yml` (`publish` environment) as its trusted publisher with "require trusted publishing" enabled, and revoke the token; verify with `cargo info rind-low` on crates.io and confirm trusted publishing is active in crates.io settings

## Required

- [Extract rind/src/low into a single internal rind-low crate](/quest/m4/extract-rind-low.md) - creates `rind-low` on `main`
