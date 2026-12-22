# [S] README's verified column counts CPU-split entries that cover every CPU as everywhere

## Goal

`admin/bench-report`'s README comparison reads "x86_64: ... X25519 (some CPUs)" because `everywhere` in its verified summary is false for any entry with a `cpu` or `os`, though the three x86_64 `x25519-ecdh` entries in `benchmarks/verified.toml` ([#1854](https://github.com/kixel-ai/rind/pull/1854)) cover every x86_64 CPU for current code. An operation whose same-status entries' `cpu` gates together cover every CPU reads without "some CPUs", and one whose gates leave a CPU out still does.

## Plan

- Decide coverage by evaluating the entries' `cpu` lists over the feature combinations their literals mention (each feature present or absent), not by a flag per entry, and keep an `os` restriction as partial unless the other OS is covered by a sibling.
- Add a `bench-report-test` case with a split that covers every CPU and one that leaves a gap, each failing on the other's expected output.
- Found in review of [#1854](https://github.com/kixel-ai/rind/pull/1854), whose date cutoff stays on individual results, as `since` already works.
