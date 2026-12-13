# [S] Argon2id's known-answer test runs in seconds under ctgrind

## Goal

`mid::argon2::tests::reference_kat` stops being the slowest Argon2 test: it took 20 s in a debug `cargo nextest` run and 1,162 s (19 min) under `admin/ctgrind unit argon2` on x86_64 (measured in [kixel-ai/rind#1859](https://github.com/kixel-ai/rind/pull/1859)), and nextest flags it `SLOW`. The reference implementation's vectors stay checked, and every traversal path they reach (data-independent and data-dependent references, multiple passes, two lanes) stays covered on each run that checks Argon2.

## Plan

Most of the time is the two vectors at 2^16 and 2^18 KiB. Run those only when `SLOW_TESTS` is set, as `high::digest` and `high::ecdsa` gate their large cases, since ctgrind runs both debug and release builds and replaying recorded tags would still derive each one. Keep the small-memory vectors on every run: the 2^8 KiB vectors with one and two lanes already reach both halves of pass 0 and the later passes.
