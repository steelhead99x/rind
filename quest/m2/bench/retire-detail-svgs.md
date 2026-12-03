# [XS] Retire per-host and per-tier benchmark SVGs

## Goal

The benchmark report stops generating and checking in the 16 per-host and per-tier SVG charts (5.6 MB), keeping the README overview SVGs (light and dark), raw measurements, Markdown detail tables, and `rind.kixel.ai/benchmarks` site picker, and `site/src/lib/benchmarks.ts` drops its brittle string split on `BENCHMARKS.md`.

## Plan

Decided 2026-12-01 (maintainer, `/quest-import`, settling [kixel-ai/rind#1337](https://github.com/kixel-ai/rind/issues/1337)): ✅ retire the 16 per-host and per-tier SVGs (rejected: keeping static heatmaps in GitHub-rendered `BENCHMARKS.md`).

- Remove `host_svg` and `tiers_svg` renderers and their calls in `admin/bench-report`, delete the 16 generated per-host and per-tier SVGs under `benchmarks/`, and drop their embeds and static-chart caption from `BENCHMARKS.md` while keeping `overview.svg` and `overview-dark.svg` (used by `README.md`), the raw measurements, and the detailed Markdown tables.
- Remove the `tierIntro.raw.indexOf(" Each cell is ")` split in `site/src/lib/benchmarks.ts:203-210` along with the static chart instructions it existed to strip.
- Regenerate the report from the checked-in measurements and confirm timings, gaps, proof markers, the README overview SVGs, and `just check` / site checks all pass.

## Closes

- [#1337](https://github.com/kixel-ai/rind/issues/1337)
