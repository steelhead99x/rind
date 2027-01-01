# [M] Consolidate and shrink the 118k-LOC admin/ verification tooling tree

## Goal

Audit and ruthlessly prune `admin/` (~118,000 LOC on 2026-12-30 after [#3160](https://github.com/kixel-ai/rind/pull/3160) and [#3194](https://github.com/kixel-ai/rind/pull/3194)—larger than `rind/src/mid` + `rind/src/high` combined at 81,518 LOC) after `armv7` and VG pruning settle which backends remain: delete dead scripts, importers, and fixtures, collapse duplicated manifest/ELF/Lean/subprocess helpers across `admin/`, eliminate `admin/bench-report`'s `admin/ledger render --site` subprocess, and trim self-test bloat while keeping every verification invariant and negative test intact (`AGENTS.md`).

Non-goals: loosening any verification check, deleting negative tests, duplicating `admin/lake-cache-sync` retirement in [lake-on-demand-cache](/quest/m0/proof-speed/lake-on-demand-cache.md), duplicating shim trimming in [trim-core-shims-and-retire-graph-alias](/quest/m1/foundations/trim-core-shims-and-retire-graph-alias.md), or duplicating fixture isolation in [right-size-pr-tasks-and-test-scope](/quest/m0/ci-speed/right-size-pr-tasks-and-test-scope.md).

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` vision/agents audit): ✅ plan an `admin/` consolidation and LOC-diet quest after `armv7` and VG pruning settle (rejected: leaving `admin/` growing past `rind`'s own Rust core).

Amended 2026-12-30 (maintainer, `/quest-plan` 24h PR audit): ✅ expand this quest to also unify the overlapping `/foundations` (`site/src/pages/foundations.astro`, 727 LOC from [#3160](https://github.com/kixel-ai/rind/pull/3160)) and `/rigor/reviews` (`site/src/pages/rigor/reviews.astro`, 547 LOC from [#3194](https://github.com/kixel-ai/rind/pull/3194)) data/rendering pipelines and replace `admin/bench-report:3746`'s `subprocess.check_output(["admin/ledger", "render", "--site"])` Markdown re-parsing with a single shared Python data helper (finishing the structural root cause behind [#3198](https://github.com/kixel-ai/rind/issues/3198) beyond [#3212](https://github.com/kixel-ai/rind/pull/3212)'s test batching). [#3224](https://github.com/kixel-ai/rind/pull/3224) deleted `/rigor/reviews`, so only the helper remains.

Baseline measured 2026-12-30 (~`118,000` LOC across `admin/`, excluding `.json`/`.svg`/`.png`/`.pyc`):
- `admin/sail/Armv9.lean.txt` (10,175), `admin/bench-report` (5,212) + `admin/bench-report-test` (2,858), `admin/hol-axioms` (4,162), `admin/spec-tests/src/cases.rs` (3,501), `admin/ct-vartime` (2,401), `admin/lean_dependencies.py` (2,240), `admin/lean_foundations.py` (2,230), `admin/vg-bridges` (2,229), `admin/import-sail` (1,616), `admin/parse-asm/driver.py` (1,583), `admin/lake-cache-sync` + test (2,974), `admin/prove-bytes-test` (1,537), `admin/ledger` + test (2,397), plus `site/src/pages/{foundations,rigor/reviews}.astro` (1,274).

Implementation steps:

1. **Re-inventory after `armv7`/VG cuts land:**
   - Measure per-file LOC across `admin/` after [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md) lands; identify every script, generator, or fixture no longer referenced by `quest.toml`, `justfile`, `.github/workflows/`, or `admin/prove`.
2. **Delete dead tooling and collapse shared helpers:**
   - Delete orphaned scripts, unused importers/generators, and dead code paths (e.g., retired `armv7`/VG/dispatch branches left behind in `admin/bench-report`, `admin/ledger`, `admin/vg-bridges`, `admin/lean_dependencies.py`, and `admin/prove_lib/`).
   - Extract genuinely shared Python helpers (ELF/Mach-O symbol reading, Lean module/replay manifest loading, git/subprocess runners) so `bench-report`, `ledger`, `audit`, and `prove_lib` stop duplicating parsers—deleting redundant copies rather than adding a new abstraction layer.
   - Replace `admin/bench-report:3746`'s `ledger_axiom_sections()` subprocess (`admin/ledger render --site` + Markdown re-parsing) with a direct in-process Python data helper shared with `admin/ledger`.
   - Tighten duplicated boilerplate in `admin/*-test` suites without weakening a single negative test or security assertion.
3. **Validate and report:**
   - Record before/after `admin/` file count and LOC in the PR body.
   - Run every affected `admin/` self-test suite, `admin/ledger check`, `admin/audit check`, `admin/bench-report check`, and `just ci`.

## Closes

- [#3198](https://github.com/kixel-ai/rind/issues/3198)

## Related

- [Spike proving a kept VG kernel directly on ArmPilot without VerifiedGarbage/](/quest/m0/proof-speed/direct-armpilot-vg-pilot.md) - if successful, enables retiring `admin/vg-bridges` and `admin/import-vg*`
- [Run the ledger and bench self-tests on fixtures alone](/quest/m0/ci-speed/right-size-pr-tasks-and-test-scope.md) - sibling `admin/*-test` cleanup
- [Trim Core/FunsExternal shims and DerLink](/quest/m1/foundations/trim-core-shims-and-retire-graph-alias.md) - shrinks the hand models behind footnote ⁶
