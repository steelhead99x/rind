# [S] Remove rind-openmls and the five RustCrypto trait bridges

## Goal

`rind-openmls` and the five RustCrypto trait bridge crates (`rind-digest`, `rind-aead`, `rind-kem`, `rind-signature`, `rind-rand-core`), along with `patch/RUSTCRYPTO.md`, `fuzz/fuzzer/rustcrypto.rs`, and `build.yml`'s `openmls` job, are removed from the workspace, `rustcrypto-prev` is archived at an annotated git tag `archive/rustcrypto-prev` before branch deletion, and `SECURITY.md` drops the `rustcrypto-prev` backport promise, leaving only `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, and MoQ's adapters (`rind-dimpl`, `rind-str0m`, `rind-rcgen`, `rind-jsonwebtoken`, `rind-object-store`).

Non-goals: removing `rind`'s `hpke` module (still required by `rind-rustls` ECH) or publishing final deprecation-notice patches on crates.io (handled by [deprecate-registries](/quest/m0/slim-down/deprecate-registries.md)).

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ remove `rind-openmls` and all five RustCrypto trait bridges (`rind-digest`, `rind-aead`, `rind-kem`, `rind-signature`, `rind-rand-core`), keeping only `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, and MoQ's adapters (rejected: keeping `rind-openmls` or the RustCrypto trait bridges).

Steps:

- Remove `rind-openmls/`, `rind-digest/`, `rind-aead/`, `rind-kem/`, `rind-signature/`, and `rind-rand-core/` and drop them from `Cargo.toml`'s workspace members (plus `Cargo.lock` refresh, and drop the `[profile.dev.package.crypto-bigint]` note if only `rind-signature` needed it, verifying no remaining crate pulls `crypto-bigint` into ctgrind).
- Remove `patch/RUSTCRYPTO.md` (and `patch/` if empty), `fuzz/fuzzer/rustcrypto.rs` (and its `fuzz/Cargo.toml` / `fuzz.yml` / `sh/fuzz-*.sh` entries), `sh/openmls.sh`, and the `openmls` job from `.github/workflows/build.yml`.
- Clean up all references in `sh/dispatch.sh`, `sh/armv7.sh`, `sh/portable.sh`, `sh/qemu.sh`, `sh/select.sh`, `sh/select-jobs.sh`, `admin/ctgrind`, `admin/adapter-api`, `admin/structure`, `admin/audit-scope`, `admin/test-scope`, `admin/coverage`, `supply-chain/config.toml`, `deny.toml`, `.release-plz.toml`, `justfile`, `README.md`, `SECURITY.md` (drop the `rustcrypto-prev` backport promise), `MIGRATING.md`, `MIGRATE.md`, `TESTING.md`, `AUDIT-SCOPE.md`, and `site/`.
- Archive and retire `rustcrypto-prev`: fetch `origin/rustcrypto-prev`, create and push an annotated tag `archive/rustcrypto-prev` pointing to it (preserving `#1240`, `#1383`, `#1509`, and permalinks), then delete the remote `rustcrypto-prev` branch and close [kixel-ai/dotfiles#553](https://github.com/kixel-ai/dotfiles/issues/553) with a comment explaining that the RustCrypto trait adapters were retired.
- Verify with `just ci` and `quest check`.

## Required

- [Mark sunsetted packages deprecated on pub.dev, PyPI, crates.io, and GitHub Releases, and publish no-fix advisories](/quest/m0/slim-down/deprecate-registries.md) - publishes the final crates.io deprecation-notice patches through `release.yml` trusted publishing before the six crates are removed from `main`

## Closes

- [#1369](https://github.com/kixel-ai/rind/issues/1369)
- [#1628](https://github.com/kixel-ai/rind/issues/1628)
