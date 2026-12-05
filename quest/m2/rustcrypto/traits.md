# [XS] rind-kem is on crates.io

## Goal

`rind-kem` 0.3.0 is on crates.io and release-plz publishes subsequent versions through trusted publishing.

## Plan

The adapter uses `kem::Message::from_random_bytes`, which first ships in rind 0.5. Once rind 0.5 ships, make sure the adapter's rind dependency selects that release and run `cargo publish --dry-run -p rind-kem`. After the first publish, tag that commit `rind-kem-v0.3.0`, configure trusted publishing for `release.yml` and the `publish` environment, and require it on crates.io. Remove the adapter's `release = false` entry from `.release-plz.toml` and its unpublished note from the README.

## Waiting

- Maintainer (action): after rind 0.5 ships and the dry run passes, publish `rind-kem` 0.3.0 from `main` using a short-lived token scoped to `publish-new`, as CONTRIBUTING.md describes. Verify it with `cargo info rind-kem@0.3.0` from outside the checkout.
