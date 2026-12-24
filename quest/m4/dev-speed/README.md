# Cut local development and merge-queue CPU and memory 10x

## Goal

After every remaining `m0` child quest merges, verify and record the end-to-end before-and-after CPU time, wall time, and peak RSS across `just check`, `just ci`, and both merge-queue jobs (`Queue build / Build` on x86_64 and `Queue build / Build aarch64 Linux`) with zero loss of test, lint, or proof coverage. Post-extraction `rind-low` evaluation (and any further crate splitting or pre-assembled object packing) is deferred to `m4` alongside [extract-rind-low](/quest/m4/extract-rind-low.md).

Non-goals: duplicating `quest.toml` task caching (quest-task-cache), ARM64 `mbx` rollout, or release-gate sharding ([release-checks-speed](/quest/m4/release-checks-speed.md)); changing `rind`'s public crate API; weakening constant-time or formal proof checks.

## Plan

Decided 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit): ✅ defer [extract-rind-low](/quest/m4/extract-rind-low.md) and [publish-internal-crates](/quest/m4/publish-internal-crates.md) from `m0` to `m4` (closing draft PR [kixel-ai/rind#2125](https://github.com/kixel-ai/rind/pull/2125)) since `just ci` median is already 0.9 min; close this `m0` epic on its remaining children.

2026-12-10 baseline on `main` (`df459ebc7`, Ryzen 9 9950X 16C/32T 60 GiB RAM, Rust 1.98.1, LLD 22.1.8, `mbx 2.0.0`):

- `rind --lib` (`clippy-driver`, `test-fast` `opt=1`): 5.62s wall, 13.02s CPU, 1.10 GiB peak RSS.
- `rind --lib --test` (`clippy-driver`, `test-fast` `opt=1`): 18.29s wall, 61.08s CPU, 2.51 GiB peak RSS.
- Running all 1,148 `rind` tests (`nextest`, no build): 3.46s wall, 52.14s CPU sum.
- `admin/binary-size` (1 tree): 37.68s wall, 46.26s CPU, 0.84 GiB peak RSS (~75s with `--base`).
- `cargo semver-checks -p rind`: 15.42s wall, 14.23s CPU, 0.72 GiB peak RSS.
- `cargo test -p rind --doc` / `cargo doc -p rind --no-deps`: 12.02s (0.51 GiB) / 7.91s (0.71 GiB).
- Merge queue x86_64 on a private ML-KEM edit ([run 48585878838](https://github.com/kixel-ai/rind/actions/runs/48585878838)): `check rs` 142s (119s compile, 11.2s running 2,216 tests), `check ledger` 17s.
- Merge queue aarch64 on a 3-line manifest bump ([run 48609517840](https://github.com/kixel-ai/rind/actions/runs/48609517840)): `check rs` 83s (63s compile, 16.4s tests).

Closing verification steps once all children land:

- Re-measure a single-file `rind` algorithm edit for `just check`, `just ci`, `rustc`/`clippy-driver` peak RSS, and recent x86_64 and aarch64 merge-queue runs, recording the before/after table in the closing PR.
- Evaluate whether `mid`/`high` family crate splitting or pre-assembled `.o`/`.a` object packing is still needed; open follow-up quests only if measured edit-to-signal latency or peak RSS misses the target.

## Related

- [kixel-ai/rind#2497](https://github.com/kixel-ai/rind/pull/2497) - merge-queue measurement baseline, rerun with `admin/ci-cost.py`
- [kixel-ai/dotfiles#861](https://github.com/kixel-ai/dotfiles/issues/861) - content-addressed Nix dev-shell env cache (`nix-env-snap`)
- [kixel-ai/quest#1788](https://github.com/kixel-ai/quest/issues/1788) - Linux PSI memory-pressure backpressure and gating heavy Nix/proof commands in `quest gate`
- [kixel-ai/quest#1787](https://github.com/kixel-ai/quest/issues/1787) - fine-grained test-impact selection in `quest test`
