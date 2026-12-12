# [XS] The site checks each link without reparsing its target

## Goal

Check every fragment link in the built site while collecting each target's anchors at most once per run.

## Plan

In [the P-521 report PR](https://github.com/kixel-ai/rind/pull/1801), the site step of `just ci` took 618 seconds. The Astro build reported 12 seconds. The subsequent `bun scripts/check.ts` had already used 373 CPU seconds while still running. No profile was taken.

- `site/scripts/check.ts` calls `ids(found)` for every local fragment link. The built `benchmarks.html` and `verified.html` had 796 and 758 same-page links respectively. Each call reads and parses the whole page again.
- Cache each target file's set of IDs for the life of the check. Keep the Markdown heading and repository anchor rules distinct.
- Measure the check before and after on the same built site. Verify that a broken fragment still fails after a valid one to the same page.
