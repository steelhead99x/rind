# [S] Rebalance prove.yml's spec-tests rows after the spec twins

## Goal

`prove.yml`'s `spec-tests` matrix and `GROUPS` in `admin/spec-tests/src/main.rs` match the sections' current cost, with as few rows as keep the slowest row well inside the job's timeout. The job's comment states the current timings.

## Plan

[The twins' PR](https://github.com/kixel-ai/rind/pull/1235) cut the ML-KEM sections by 3 to 8.6 times and `sha2-sha384`/`sha2-sha512`/`sha2-sha512_256` from 640 to 800 s each to about 25 s. That leaves `mlkem.a`/`mlkem.b`/`mlkem.c` and `digests` mostly idle, and `rest`'s PBKDF2 sections the slowest. [The SLH-DSA spec PR](https://github.com/kixel-ai/rind/pull/1263) added `slhdsa.a` and `slhdsa.b`, rows of 35 and 40 minutes on the runners, and [the ML-DSA spec tests' PR](https://github.com/kixel-ai/rind/pull/1266) `mldsa.a` and `mldsa.b`, rows of 37 and 32 minutes; regroup them too. Take each section's time from the first nightly after these PRs, which the driver prints, and regroup.

- Merging rows saves runner jobs, but each row's cost depends on whether it still links `spec-server` itself. Wait for the single build.
- Update the job's comment, whose 11,600 s and 3,570 s figures the twins' PR made stale.
- The maintainer kept this follow-up on [the twins' PR](https://github.com/kixel-ai/rind/pull/1235#issuecomment-7328075695) (2026-12-01).

## Required

- [Build spec-server once](/quest/m0/spec-server-single-build.md) - owns the job's build and edits the same lines
