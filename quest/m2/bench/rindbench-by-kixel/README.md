# RindBench by kixel.ai

## Goal

Ship one RindBench by kixel.ai app per mobile platform and a matching web
experience. Preserve every existing benchmark workflow, device-runner
capability, Android Learn and Contender feature, and saved report.

## Plan

- Use the identity and package choice from [#351](https://github.com/steelhead99x/rind/pull/351):
  one `ai.kixel.rindbench` package per platform, with no new RindBench All
  builds. Use the site and accessibility improvements that fit that identity
  from [#350](https://github.com/steelhead99x/rind/pull/350) and preserve the
  Android asset handling from [#344](https://github.com/steelhead99x/rind/pull/344).
- Preserve the runner and launch fixes from [#347](https://github.com/steelhead99x/rind/pull/347)
  and the iOS Run again fix from [#362](https://github.com/steelhead99x/rind/pull/362).
- Carry the full Contribute epic from [#368](https://github.com/steelhead99x/rind/pull/368)
  and the current catalog implementation from [#369](https://github.com/steelhead99x/rind/pull/369).
  The catalog quest stays at `quest/m2/bench/contribute/catalog` until #369
  completes. This plan does not move that file, so the claim is not reopened
  on a new path.
  iOS Learn and Contender parity stays in the iOS navigation quest.
- Link the successor PRs before retiring overlapping drafts. Keep an old
  install until the migration check confirms its reports have been preserved.
  Kixel's final approval is required before landing the branded release.
