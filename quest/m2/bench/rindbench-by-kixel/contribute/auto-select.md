# [M] Let contributors run eligible quests within their monthly allocation

## Goal

A contributor can opt in to bounded automatic quest selection, see why a quest
was selected, pause it from either client, and recover work after a limit or
runner interruption.

## Plan

- Use Quest ranking, dependency state and claims. Select only ready quests
  in the authorized repository, the contributor’s chosen scope, and the
  available hosts’ validation capabilities. Honor
  holds and decisions. Acquire claims atomically and skip races.
- Choose from explicitly authorized providers with available allocation.
  Pause on provider limits, missing consent or maintainer decisions. Preserve
  draft PR and progress. Test the workflow with two competing contributors.

## Required

- [Runner pilot](/quest/m2/bench/rindbench-by-kixel/contribute/runner.md) - supplies the single-run lifecycle
- [Web Contribute](/quest/m2/bench/rindbench-by-kixel/contribute/web.md) - exposes opt-in and pause
- [Mobile Contribute](/quest/m2/bench/rindbench-by-kixel/contribute/mobile.md) - exposes the same controls
