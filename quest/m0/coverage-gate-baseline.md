# [S] The nightly coverage gate passes, and stops failing on drift alone

## Goal

Main's nightly `coverage` run passes. Each file that fell below the baseline has its coverage restored by tests, or its uncovered counts in `admin/coverage.baseline` raised for a reason recorded in the PR (the baseline holds each file's uncovered counts, so a looser gate is a higher number). Coverage lost in a merge then shows up where it can be fixed, not as an unowned red nightly.

## Plan

Planned with the maintainer on 2026-11-27 (`/quest-run`, found by [kixel-ai/rind#1137](https://github.com/kixel-ai/rind/pull/1137)).

Decided 2026-12-05 (maintainer, /quest-run): land [kixel-ai/rind#1168](https://github.com/kixel-ai/rind/pull/1168) now, keeping this quest parked for the full five-tier recompute once the armv7 X-Wing zeroing fix lands. Rejected: holding #1168 in draft until then; recomputing from four tiers and dropping armv7 from the gate.

[kixel-ai/rind#1168](https://github.com/kixel-ai/rind/pull/1168) fixed the 2026-11-26 failure's causes. It added tests for the reachable `kem.rs`, `mlkem.rs`, and `buffer.rs` gaps, made `low::ct`'s release-build markers and `force_avx512_for_vg_mlkem` `coverage(off)`, and dropped `modulus_bits`'s stale allowlist entry. What remains:

- Since 2026-11-29, the armv7 `measure` row has failed `zeroing::mlkem`, so the `gate` job has been skipped every night and regressions have piled up unseen. On [run 47456597661](https://github.com/kixel-ai/rind/actions/runs/47456597661) (main at 31d85abc5, 2026-12-05), the four tiers that measured fail the gate on 42 files. Some of those may only be code that the missing armv7 tier covers. Examples: `high/signature/ml_dsa.rs` 22 regions against 1, `high/pkcs1.rs` 19 against 3, `mid/xwing.rs` 7 against 0, `rind-aws-lc-rs/src/spki.rs` 17 against 0, and `low/ct.rs` 4 copies. The last of these should go once #1168's `coverage(off)` lands.
- Once [kixel-ai/rind#1601](https://github.com/kixel-ai/rind/pull/1601) lets armv7 measure again, take the first five-tier run's artifacts. Run `admin/coverage-gate check` on them and treat each failing file as #1168 did:
  - find the PR behind it, and list it under `## Caused by`;
  - add tests where the uncovered code is reachable;
  - raise a file's uncovered counts only for code no test can reach;
  - remove drift sources, such as no-op markers or code only one runner's CPU reaches, rather than baselining them.
- A stale artifact from an earlier run can't stand in for the armv7 tier: its region spans come from older source, and the gate then miscounts nearly every file.

## Parked

- until a `coverage` run on `main` that includes [kixel-ai/rind#1601](https://github.com/kixel-ai/rind/pull/1601) measures armv7 - the gate can't run without the armv7 tier. It isn't listed under `## Required`, because the [nightly-green](/quest/m0/nightly-green/README.md) epic already requires this quest.

## Related

- [A failing nightly coverage gate lists the PRs that may have lost coverage](/quest/m2/confidence/coverage-gate-blame.md) - attributing a failing gate's gaps to PRs, so this doesn't pile up again
