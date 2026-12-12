# [S] Uncached bytes jobs print their HOL Light statements in under an hour

## Goal

An uncached `bytes` job in `.github/workflows/prove.yml` (nightly, dispatched, or a push that misses the statement cache) finishes in under 60 minutes on hosted `ubuntu-24.04` without dropping any check, and its `timeout-minutes` comes back down to about twice the measured time.

## Plan

Measured in [kixel-ai/rind#1842](https://github.com/kixel-ai/rind/pull/1842), [run 49000651237](https://github.com/kixel-ai/rind/actions/runs/49000651237): the job took 88 minutes, of which the ten statement printers took 4604 s, three at a time (one 4 GiB memory slot each on the runner's 16 GiB), and `check` plus `admin/test-hol-axioms` 315 s. The printers' compile plus run times summed to 11,525 s: x86_64's four default-session programs 822 to 1761 s each, its `isolated` session 1304 s, `mlkem_native` 159 s, and aarch64's four programs 684 to 1352 s. Most of each is the run, which loads the proof files with `prove` stubbed. Source size does not predict a program's time (aarch64's programs each load about 1.7 MB past the base yet took 684 to 1352 s), so ordering launches by size would not shorten the tail.

## Waiting

- Maintainer: how should the uncached `bytes` job get its printing under an hour?
  - Split the printers into a job per target (Recommended) - x86_64's printers on one runner and aarch64's on another, each with three slots, with `check` in a job that needs both. The longer job then prints about 7,300 s of work instead of 11,500 s, at the cost of a second runner and per-job statement cache keys.
  - Profile the printers and skip top-level work their statements do not need - could cut every program's run, but each skipped computation needs an argument that the printed statements stay the same.
  - Give compiles their own memory budget again - two compiles beside up to four runs, which the earlier head of kixel-ai/rind#1842 measured at about 46 minutes before main added the x86_64 sessions, reversing that PR's decision to hold one slot per printer.
