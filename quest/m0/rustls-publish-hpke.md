# [S] rind-rustls packages against the rind release it depends on

## Goal

`cargo publish --dry-run -p rind-rustls --locked` compiles the packaged crate against the rind 0.5.0 that crates.io serves.

## Plan

Found while re-applying [kixel-ai/rind#1477](https://github.com/kixel-ai/rind/pull/1477) on this fork. The dry-run packages rind-rustls, then fails to compile it: `rind-rustls/src/hpke.rs` calls `rind::hpke::PrivateKey::from_bytes` and `to_bytes`. Those methods are in this workspace (`rind/src/high/hpke.rs`, from [kixel-ai/rind#1442](https://github.com/kixel-ai/rind/pull/1442)) and are not on the rind 0.5.0 crates.io serves. `cargo publish --dry-run -p rind-aws-lc-rs --locked` succeeds. The unpublished `rind-fips` dependency is no longer what blocks rind-rustls.

## Waiting

- Maintainer: how rind-rustls should build against the rind it publishes with
  - Publish a rind release that includes `PrivateKey::from_bytes` and `to_bytes`, then point rind-rustls at it (Recommended) - the adapter is already written for the workspace API
  - Change rind-rustls HPKE to the methods crates.io rind 0.5.0 has - packages against today's rind, and drops the calls this workspace's rind provides
