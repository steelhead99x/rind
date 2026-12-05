# [S] Delete the blind-rsa-signatures fork once a release pads to the modulus length

## Goal

`thirdparty/blind-rsa-signatures`, rind's fork, is deleted once an upstream blind-rsa-signatures release pads its output to the modulus length: every manifest takes that release from crates.io instead of the fork's path, and rind's blind RSA crosschecks and the `blind_rsa` fuzz target pass against it. Until then the fork stays.

## Plan

The fork is upstream's 0.19.0 tree (`RIND.md`'s base, tag `0.19.0`) with one change: `to_bytes_be_padded` trims to the length it is asked for. 0.19.0 returns a `BoxedUint`'s whole limbs, so for a 2056-bit key it blinds, signs, and finalizes to values longer than the 257-byte modulus, which RFC 9474, rind, and its own `blind_sign` refuse (`UPSTREAM.md`'s Forks, "blind-rsa-signatures", says how to reproduce). The maintainer decided on 2026-12-03 to keep the fork until a release fixes that.

- Before taking a release, check that `sh/cooldown.sh`'s 7 days have passed since it was published, or get the maintainer's exception.
- Check the release against the reproduction in `UPSTREAM.md` first. If it still returns over-long values, keep the fork, move its base to the release (`RIND.md`'s "Moving the base"), and leave this quest waiting.
- `rind/Cargo.toml`, `fuzz/Cargo.toml`, and `rind-bench/Cargo.toml` take the fork by path (UPSTREAM.md says why not through `[patch.crates-io]`: pyrind's sdist): make each take the release from crates.io, keeping `default-features = false` in `rind` and `fuzz`, and drop the comments naming the fork. Then delete the fork and the root `Cargo.toml`'s `exclude` of it, and `cargo update -p blind-rsa-signatures` at the repo root. RindBench (steelhead99x/moq-bench-game's `rindbench/`) takes the fork from its pinned rind revision, and only a `rind` dev-dependency names it here, so a `RIND_DIR` build against a rind without the fork still resolves; moving RindBench off the fork is that repository's change.
- Move `admin/sync-vectors`'s `BLIND_RSA` (now `910a4d90`, the 0.19.0 tag) to the release's tag commit, rerun `admin/sync-vectors`, and update `AUDIT.md`'s row (`admin/audit` checks it).
- Remove `UPSTREAM.md`'s "blind-rsa-signatures" entry under Forks, and `admin/upstream`'s `blind-rsa-signatures` case. The `0.18.0` in `benchmarks/data/*.json` is a past run's record: leave it.
- Run `rind`'s `crosschecks` blind RSA tests and the `blind_rsa` fuzz target. If a vector or a behavior differs from the fork's, the fork's changes were not all upstream's: keep the fork and list what differs in `RIND.md`.

## Waiting

- jedisct1/rust-blind-rsa-signatures: a release after 0.19.0 whose blinded messages, signatures, and finalized signatures are the modulus length for a 2056-bit key; check crates.io's latest `blind-rsa-signatures` against `UPSTREAM.md`'s reproduction

## Related

- [upstream-reports](/quest/m5/upstream-reports.md) - offering the fork's change upstream needs the maintainer's approval there
