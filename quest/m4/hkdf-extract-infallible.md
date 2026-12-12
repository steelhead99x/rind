# [S] Make hkdf::Salt::extract infallible

## Goal

`rind::hkdf::Salt::extract` returns `Prk` rather than `Result<Prk, Error>`, as aws-lc-rs's and ring's `Salt::extract` do, and every caller in the workspace (`rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, the other adapters, `rind/tests/`, the fuzz targets, and `MIGRATING.md`'s HKDF table) drops its now-pointless error handling.

Non-goals: changing `Prk::expand` or `Prk::fill`, which can fail (`fill` beyond 255 hash outputs) and whose `Result` aws-lc-rs's `expand` shares.

## Plan

- `extract` returned `Result` only because the retired `rind-fips` module, whose API was rind's, refused an empty salt; `rind` itself never fails it ([kixel-ai/rind#1823](https://github.com/kixel-ai/rind/pull/1823) removed `rind-fips`). The `Result` now costs every caller a `?` or `unwrap` for an error that cannot happen, and diverges from the aws-lc-rs API that AGENTS.md says to borrow.
- This breaks `rind`'s public API, so it lands in a semver-breaking `rind` release, with the `CHANGELOG.md` entry and `MIGRATING.md` row release-plz and the semver check expect.

## Waiting

- Maintainer: Make `hkdf::Salt::extract` return `Prk` directly, breaking `rind`'s API in the next semver-breaking release? It never fails since `rind-fips` was retired, and aws-lc-rs's and ring's `extract` are infallible.
  - Make it infallible (Recommended) - one fewer impossible error for every caller, and matches the aws-lc-rs API rind mirrors
  - Keep the Result - no API break, at the cost of a permanently dead error path
