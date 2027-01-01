# [S] Run the ledger and bench self-tests on fixtures alone

## Goal

Make `[tests.ledger-test]` and `[tests.bench-test]` strictly fixture-only (moving any live-repo assertions into `[tests.ledger]` / `[tests.bench]`, matching `[tests.prove-test]` at `quest.toml:388`) so removing `rind/src/low/` and `proofs/` from their `paths` is cache-sound and stops routine Rust/proof PRs from rerunning Python self-tests.

Non-goals: weakening nightly `ledger-test` or `bench-test`.

## Plan

The other parts are done: `abi-check` and `drop-listings` run on a pull request only for the files that decide their result, and `admin/test-scope.toml` maps every file under `rind/src/{low,mid,high}/` and `rind-tests/tests/`.

Evidence: editing one file under `rind/src/low/` still selects 12 PR tasks, `bench-test` and `ledger-test` among them, and editing `proofs/Rind/X86_64/Md5.lean` selects `ledger-test`.

Start once [kixel-ai/rind#2886](https://github.com/kixel-ai/rind/pull/2886) settles, since it moves the files these tests read.

Make `ledger-test` and `bench-test` fixture-only (matching `prove-test`):
- Audit `admin/ledger-test`, `admin/proof-quotes-test`, `admin/lean-translations-test`, `admin/bench-report-test`, and `admin/apple-bytes-test` for any assertions reading live `proofs/` or `rind/src/low/` files; move genuine live-repo invariants into `admin/ledger check` / `admin/bench-report check` (already run by `[tests.ledger]` and `[tests.bench]`) and convert the self-tests to synthetic fixtures (matching `[tests.prove-test]` at `quest.toml:388`).
- Once fixture-only, remove broad `rind/src/low/` and `proofs/` triggers from `[tests.ledger-test]` and `[tests.bench-test]` `paths` in `quest.toml` (and update `sh/test_affected.py`'s `test_self_tests`) so routine Rust and proof PRs skip script self-tests while staying 100% cache-sound under `strace` input tracing.
- Verify with `sh/test_affected.py`, `just check` and `just ci`.

## Related

- [Extract rind-low crate to speed up mid/high Rust edits](/quest/m4/extract-rind-low.md) - complementary crate-level compilation split
