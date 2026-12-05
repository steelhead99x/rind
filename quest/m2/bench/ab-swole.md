# [S] admin/hw/ab times swole's benches

## Goal

`admin/hw/ab`'s A/B rounds time a swole revision through `swole bench <base>` rather than criterion's binaries.

## Plan

- Why: kixel-ai/rind#1141 moved every rind-bench bench to swole's `#[bench]` functions, so `rounds` can time only a revision from before the upstream sync (`HW_CRITERION_MAIN` in `admin/hw/lib.sh`).
- `rounds` time a swole revision with `swole bench <base> --benchmarks <list> --out`, pinned as now, keeping its rotation, idle checks, and controls, and its own `CRITERION_ARGS` go once no pending hardware run needs a criterion revision.
- The rest of the old devbench-swole quest, the RindBench app running swole's benches, moved with the app to steelhead99x/moq-bench-game on 2026-12-03.

## Hosts

- linux - `admin/hw/ab`
