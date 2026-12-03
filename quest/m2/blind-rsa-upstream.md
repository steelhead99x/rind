# [S] Return to blind-rsa-signatures 0.19

## Goal

`thirdparty/blind-rsa-signatures`, rind's fork ported to `rsa` 0.10.0, is deleted: blind-rsa-signatures 0.19.0 builds on it, so every manifest takes the release from crates.io instead of the fork's path.

## Plan

Found by the 2026-11-21 dependency audit. blind-rsa-signatures 0.19.0 was published on 2026-11-18, and its manifest requires `rsa` `^0.10.0` and `crypto-bigint` `^0.7.11`. Its "Update deps" commit (`3142fbb`) makes the changes `thirdparty/blind-rsa-signatures/RIND.md` lists: the `PrivateKeyParts` port (`Odd<BoxedUint>` primes, `p()` and `q()`), the renamed `PrivateKey` and `PublicKey`, and `bit_width`. The audit built it alone against `rsa` 0.10.0 (`cargo check` passes) but not against the workspace's tests, so start there.

- The maintainer picked taking 0.19.0 now (2026-12-03, on the audit's PR). It was published on 2026-11-18, so `sh/cooldown.sh`'s 7 days have passed and no exception is needed.
- `rind/Cargo.toml`, `fuzz/Cargo.toml`, and `rind-bench/Cargo.toml` take the fork by path (UPSTREAM.md says why not through `[patch.crates-io]`: pyrind's sdist): make each `blind-rsa-signatures = "0.19"`, keeping `default-features = false` in `rind` and `fuzz`, and drop the comments naming the fork. `rind-devbench` is its own workspace and names 0.18 with a `[patch.crates-io]` path: change it to 0.19, drop the patch, then refresh `rind-devbench/Cargo.lock` with `cargo update --workspace --manifest-path rind-devbench/Cargo.toml` while `thirdparty/blind-rsa-signatures` still exists. `cargo update -p blind-rsa-signatures` looks up the old path-only 0.18 entry and fails once that patch is gone. Only then delete the fork and the root `Cargo.toml`'s `exclude` of it, and `cargo update -p blind-rsa-signatures` at the repo root. Deleting the fork first leaves the standalone mobile build unable to resolve 0.18.
- Take 0.19.0's vectors: `admin/sync-vectors`'s `BLIND_RSA` is `45d0abfa`, the 0.18.0 tree. Move it to the 0.19.0 tag's commit, rerun `admin/sync-vectors`, and update `AUDIT.md`'s row (`admin/audit` checks it).
- Remove `UPSTREAM.md`'s "blind-rsa-signatures 0.18 does not build on rsa 0.10.0", and `admin/upstream`'s `blind-rsa-signatures` case. The `0.18.0` in `benchmarks/data/*.json` is a past run's record: leave it.
- Run `rind`'s `crosschecks` blind RSA tests and the `blind_rsa` fuzz target. If a vector or a behavior differs from the fork's, the fork's changes were not all upstream's: keep the fork and list what differs in `RIND.md`.
- The fork's `crypto-primes` is pinned `=0.7.0` and the fork never uses it; 0.19.0 requires `^0.7.2`, which moves the lock's `crypto-primes` with it.
