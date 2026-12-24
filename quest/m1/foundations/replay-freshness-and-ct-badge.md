# [M] Enforce replay freshness on the site and add a separate constant-time badge

## Goal

Make Rind's `✓` scope and freshness transparent and self-enforcing across the README, `docs/benchmarks.md`, and `rind.kixel.me`:
1. State explicitly that **Rind's** `✓` proves **functional correctness and Rust panic-freedom** (not constant time or zeroing) without overclaiming Rust panic-freedom for other libraries (`libcrux`, `aws-lc-rs`) in shared comparison legends, and display a separate constant-time badge/column beside `✓`.
2. Record the last passing full-replay commit SHA and scheduled-run status in site build metadata (outside `.github/CODEOWNERS` so deploys update automatically), open a bot PR to refresh `benchmarks/lean-proofs.json` on passing full `prove` runs on `main` (awaiting `@kixelated`'s CODEOWNERS approval), display the replay commit SHA beside **Rind's** `✓` marks (plus honest `nanoda`/`con-leche` recheck status on `/rigor`), mark **Rind's** `✓` **stale** immediately when a scheduled full replay fails, and automatically demote **Rind's** `✓` to `?` after **two consecutive** scheduled replay failures.

Non-goals: blocking ordinary Rust/docs PRs with `--strict-lean`, requiring constant-time proofs before functional `✓` is awarded, or demoting other libraries' marks when Rind's replay fails.

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit):
- ✅ Keep Rind's `✓` as functional correctness + Rust panic-freedom (stated explicitly for Rind, while keeping shared multi-library legends at functional correctness) and add a separate constant-time badge/column beside it (rejected: blocking `✓` on CT proofs; prose-only clarification without a CT column).
- ✅ Show the last passing full-replay commit SHA beside Rind's `✓`, open bot refresh PRs for `benchmarks/lean-proofs.json` from passing `main` `prove` runs (approved by `@kixelated` under CODEOWNERS) while publishing freshness status via site build metadata, mark Rind's `✓` stale immediately on a failed scheduled replay, and drop Rind's `✓` to `?` after 2 consecutive scheduled replay failures (rejected: hard-gating every site deploy on `--strict-lean`; showing SHA without demoting on repeated failures).

- **Separate constant-time badge/column (`benchmarks/verified.toml`, `admin/bench-report`, `site/`, `README.md`):**
  - Keep the shared multi-library `✓` legend in `README.md` and `docs/benchmarks.md` scoped to **functional correctness** (so we never falsely claim Rust panic-freedom for `libcrux`'s unverified F\*→Rust output or `aws-lc-rs`'s SAW C proofs), and state explicitly on `/verified`, `/rigor`, and Rind's prose that **Rind's** `✓` proves functional correctness and Rust panic-freedom (not constant time or zeroing).
  - Add a structured constant-time proof/check status per operation × host (e.g., audited CT proof such as s2n-bignum `_SAFE` or Sail/Kraken leakage, unaudited CT proof, BINSEC/ctgrind/trace tested, or unchecked/exception such as Argon2id) and render it as a distinct column/badge beside `✓` on `/verified` and `docs/benchmarks.md`.
- **Replay refresh PRs & site freshness metadata (`.github/workflows/weekly.yml`, `.github/workflows/site-deploy.yml`, `admin/bench-report`, `site/`):**
  - A scheduled full replay is the `prove / *` jobs of a `weekly.yml` run on `main` that ran them, and a night those of a `nightly.yml` run. Judge those jobs, not the run's conclusion, which other suites share (`proofs_passed` in `admin/bench-report`), and ignore a cancelled run that tested nothing.
  - On a passing full replay on `main`, open/update a bot PR refreshing `benchmarks/lean-proofs.json` (which waits for `@kixelated`'s `.github/CODEOWNERS` approval as a trust-boundary file, with no merge-queue App bypass).
  - Separately, in `site-deploy.yml` / `admin/bench-report --site`, fetch recent scheduled `prove` and `nanoda.yml` outcomes into site build metadata (outside `CODEOWNERS` so freshness updates land on `rind.kixel.me` automatically without blocking on manual PR approval):
    - Display the last passing full-replay commit SHA beside **Rind's** `✓` on `/verified` and per-`✓` audit pages, and display real `nanoda`/`con-leche` run status on `/rigor` (never claiming a recheck is healthy when its workflow has 0 passes).
    - When the newest scheduled full `prove` run fails, render a visible **stale** indicator beside **Rind's** `✓` linking the failing run.
    - When **two consecutive** scheduled full `prove` runs fail, automatically demote **Rind's** `✓` entries (never other libraries') to `?` on the published site with an explicit note until a full scheduled replay passes again.
  - Add unit tests in `admin/bench-report-test` and `site/src/lib/verified.test.ts` covering fresh, 1-failure stale, and 2-failure demoted states (confirming other libraries' `✓` entries are unaffected), plus the new constant-time column.

## Related

- [Generate readable per-✓ audit pages on the website](/quest/m1/foundations/checkmark-audit-pages.md) - displays the replay SHA and freshness state on each `✓` page
- [Fix weekly nanoda build and refresh stale ECDSA lean-proofs.json verdicts](/quest/m0/fix-nanoda-and-stale-verdicts.md) - restores green `nanoda` runs ([PR #2488](https://github.com/kixel-ai/rind/pull/2488))
