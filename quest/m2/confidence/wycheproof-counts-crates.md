# [S] Every crate's Wycheproof loader checks each file's test count

## Goal

Every Wycheproof reader outside `rind`'s shared helpers fails when the tests it ran are fewer than the file's `numberOfTests`, so a group the harness skips cannot pass unnoticed there either.

## Plan

Left by steelhead99x/rind#387, which made `rind/src/test.rs`'s loaders, `rind/tests/wycheproof.rs` and `admin/sync-vectors` check the count. The owner decided on 2026-12-03 to land #387 as is and track the rest here. `admin/sync-vectors` already refuses a vendored file whose `tcId`s are not each of its `numberOfTests` exactly once, so a truncated file is caught for every reader. What is left is a reader that skips groups or vectors without counting them.

- Find each Wycheproof reader that does not go through `rind`'s helpers: rind-aws-lc-rs, rind-ring, rind-fips, rind-openssl, rind-dimpl, `rind/tests/crosschecks_rsa.rs`, `admin/spec-tests` and rind-python, and any `git grep -l numberOfTests\|testvectors_v1` turns up.
- Move each Rust reader onto a shared loader where its crate can depend on one, or give it the same check: read `numberOfTests`, count each `tcId` once whether it ran or was skipped alone or with its group, and assert the two match.
- Do the same in `admin/spec-tests` and rind-python's Python readers.
- Break one count in each reader on purpose to show the check fires, then revert.
