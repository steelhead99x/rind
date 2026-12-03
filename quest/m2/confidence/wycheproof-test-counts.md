# [XS] Wycheproof loaders check each file's test count

## Goal

Every Wycheproof loader fails when the tests it ran are fewer than the file's `numberOfTests`, so a truncated vector file or a group the harness skips cannot pass unnoticed.

## Plan

Found by the `tests` audit's run on `main` at `253c93f6`, decided with the owner on 2026-11-21. `rind/src/test.rs`'s `wycheproof` and `wycheproof_groups` assert only that a file has groups and tests, and `rind/tests/wycheproof.rs`'s `TestFile` reads neither `numberOfTests` nor counts what a test skipped beyond its own `Summary`.

- Read the top-level `numberOfTests` in both helpers and in `wycheproof.rs`'s `TestFile`, and assert the tests read equal it.
- In `wycheproof.rs`, count each vector once per file, whether it ran or was skipped alone or with its group, and assert that count equals it, so each skip stays a reported one. The `Summary` counters cannot be compared as they are: a file such as `rsa_pkcs1_1024_sig_gen_test.json` runs its vectors twice (25 twice, 50 started) and logs eight as a group skip without counting them, against 33 tests.
- Check each vendored file under `thirdparty/vectors/wycheproof/testvectors_v1/` meets it, which `admin/sync-vectors` could also verify when it vendors a file.
