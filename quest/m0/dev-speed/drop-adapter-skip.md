# [S] Delete the adapter skip no run applies

## Goal

`sh/select.sh --merge-base`, `admin/test-scope adapters` and `selections`, and the map's `[modules]`, `broad`, and `SELECTIONS` either change which tests some run executes or are deleted. Since [kixel-ai/rind#1752](https://github.com/kixel-ai/rind/pull/1752), `just ci` and the merge queue test the crates `quest test` selects, every dependent included, so only `just check` (`rs_select` in `sh/dispatch.sh`) still asks `sh/select.sh` to skip dependents calling none of the touched families. That skip never takes effect there: `adapters` prints crates only when `admin/test-scope args` scopes the diff to families, and a scoped `check:rs` already replaces every dependent with the crates the diff changes outside `rind/` (`rest`), so the skipped list is discarded. Found in review of [kixel-ai/rind#1798](https://github.com/kixel-ai/rind/pull/1798).

## Plan

- Confirm first with `CHECK_MODULES=rs just check` on a private ML-KEM edit, with and without `--merge-base` in `rs_select`, that the same crates are tested.

## Waiting

- Maintainer: Delete the adapter skip, or make a run use it? It derives each crate's families on every `just check` of a `rind/` diff and keeps a map and self-tests current, for a list no run reads.
  - Delete it (Recommended) - removes `[modules]`, `broad`, `SELECTIONS`, the `adapters` and `selections` commands, and `--merge-base`, with no change to what any run tests
  - Feed it to `quest test` - narrows the merge queue's dependents again, once [kixel-ai/quest#1787](https://github.com/kixel-ai/quest/issues/1787) lets `quest test` take a per-crate selection

## Related

- [Move sh/select.sh's end-to-end selections into sh/test-dispatch.sh](/quest/m0/dev-speed/select-selections-in-test-dispatch.md) - moot if this deletes them
