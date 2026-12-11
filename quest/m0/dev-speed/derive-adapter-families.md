# [S] Derive each rind dependent's families instead of declaring them in [adapters]

## Goal

`admin/test-scope adapters` derives each crate depending on `rind` from the `[modules]` its Rust files' `rind::` paths name, instead of checking a hand-kept `[adapters]` table for equality with that derivation. This deletes the duplicated table, narrows the broad adapters now marked `*` (`rind-ring`, `rind-openssl`, and others) by what they actually call, and lets `sh/select.sh` skip the scan when a diff leaves `rind/` alone.

## Plan

Decided 2026-12-10 (maintainer, /quest-run): derive each adapter's families from its imports (rejected: keep the declared `[adapters]` table).

- Found in review of [kixel-ai/rind#1766](https://github.com/kixel-ai/rind/pull/1766), which kept the declared table because that quest's settled Plan required one.
- Keep an explicit `*` override only for crates that reach `rind` through something other than its paths: the FIPS crates (via `rind::fips`, already `*`), bench, fuzz, and spec-tests.
- Move the `sh/select.sh` end-to-end selections out of `admin/test-scope check` once `test-dispatch` can run with `cargo` and `jq`.
