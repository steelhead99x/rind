# [S] Move sh/select.sh's end-to-end selections into sh/test-dispatch.sh

## Goal

`sh/select.sh`'s end-to-end selections (`SELECTIONS` and `selection_errors`, which check what crates a private ML-KEM edit and a `rind/src/lib.rs` edit select) move into `sh/test-dispatch.sh`, next to the selector's other self-tests. Today they live in `admin/test-scope`, which `scope` runs as part of `check` and `rs` runs as `selections`.

## Plan

- Settled in the Plan of derive-adapter-families ([kixel-ai/rind#1798](https://github.com/kixel-ai/rind/pull/1798)). That quest derived each crate's families and left this move for when `test-dispatch` can run with `cargo` and `jq`.
- `sh/test-dispatch.sh` already runs `python3`, `cargo` and `jq` against the real workspace before it enters its fixture, so the selections can run there. The `shell` task that runs it triggers only on `sh/`, `justfile`, `quest.toml`, `site/inputs.txt`, `.shellcheckrc` and `Cargo.toml`, so keeping today's triggers means adding `admin/test-scope*`, `rind/tests/` and every crate's paths to it, rerunning all of `shell` on every crate edit.

## Waiting

- Maintainer: Still move the selections, or drop this quest? They already run on every change that can break them: `scope` runs them on an edit to `sh/select.sh`, `admin/test-scope*` or `rind/tests/`, and `rs` runs them (`admin/test-scope selections`) on an edit to any crate, whose derived families can change what they select. Moving them into `sh/test-dispatch.sh` keeps the selector's tests in one script, but keeping those triggers would make the `shell` task (shellcheck and the dispatcher's fixture tests) rerun on every crate edit.
  - Drop this quest (Recommended) - the selections already run on every change that can break them
  - Move them as planned - keeps all the selector's tests in one script, at the cost above

## Related

- [Delete the adapter skip no run applies](/quest/m0/dev-speed/drop-adapter-skip.md) - would delete the selections instead
