# [XS] Run just ci's Rust checks on the admin workspace crates a branch changes

## Goal

A branch that changes `admin/spec-tests` or `admin/wasm-fixture`, both members of the root workspace, gets `just ci`'s Rust formatting, lint, and test checks on that crate before the merge queue, as a change under `rind*/` does.

## Plan

`sh/dispatch.sh`'s `rs` module matches `^(rind[^/]*/|fuzz/|thirdparty/|...)`, so `just ci-select` answers `rust=false` for a branch that edits only `admin/spec-tests/src/`. [The spec-twins PR](https://github.com/kixel-ai/rind/pull/1235) found this when `cargo fmt --check` failed on a line `just ci` had passed. Only the nightly `just gate` (`ci --all`) checks these crates today.

- Add `admin/[^/]+/(src/|Cargo\.toml$)` to the `rs` pattern. Confirm that `sh/select.sh` narrows to the changed admin crate and doesn't build the whole workspace.
- Because `admin/wasm-fixture/Cargo.toml` declares its dependencies under `[target.'cfg(all(target_arch = "wasm32", target_os = "unknown"))'.dependencies]`, a native `rs` check alone does not validate them, and `sh/dispatch.sh` currently excludes the `wasm` module from default diff-scoped `just ci` and `CHECK_QUEUE=1` before checking its path matcher. Require an `admin/wasm-fixture/` diff to run the existing `wasm32-unknown-unknown` check in both default diff-scoped `just ci` and `CHECK_QUEUE=1` (reusing the existing `wasm` route rather than duplicating it), and add selector regression checks verifying that `admin/spec-tests` selects `rs`, `admin/wasm-fixture` selects both native `rs` and the browser-target check in both gates, and unrelated docs edits still skip them.
- Confirm the queue's `CHECK_QUEUE` subset covers both crates.
- The maintainer kept this follow-up on [the twins' PR](https://github.com/kixel-ai/rind/pull/1235#issuecomment-7328075695) (2026-12-01).
