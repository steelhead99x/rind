# [XS] rind-digest, rind-aead, and rind-signature are on crates.io

## Goal

`rind-digest` 0.11.0, `rind-aead` 0.6.0, and `rind-signature` 3.0.0 are published on crates.io, release-plz publishes every later version through trusted publishing, and the README's adapter row no longer says "not yet published" of the current majors.

## Plan

[kixel-ai/rind#896](https://github.com/kixel-ai/rind/pull/896) landed the three crates with `release = false` in `.release-plz.toml`, since crates.io's trusted publishing cannot create a crate (CONTRIBUTING.md's Releases section). An agent cannot take the first step: it needs a crates.io token scoped to `publish-new` for each name, which only the maintainer's account can issue, and no automation can stand in for creating the crate.

- After the maintainer publishes: push each `<crate>-v<version>` tag at the commit it was published from, add each crate's trusted publisher for `release.yml` and the `publish` environment, turn on "require trusted publishing", then delete the three `release = false` entries from `.release-plz.toml` and the first "(not yet published)" in the README's adapter row, the current majors'; the previous majors' second one stays until [previous-majors](/quest/m2/rustcrypto/previous-majors.md) releases them.

## Waiting

- Maintainer (action): publish `rind-digest` 0.11.0, `rind-aead` 0.6.0, and `rind-signature` 3.0.0 by hand from `main`, in that order since `rind-signature` depends on `rind-digest`, with a short-lived `publish-new` token per crate, as CONTRIBUTING.md's Releases section describes; done when `cargo info rind-signature` finds 3.0.0.
