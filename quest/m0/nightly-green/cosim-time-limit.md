# [S] prove's cosim job finishes inside its time limit

## Goal

`prove`'s `cosim` job (`.github/workflows/prove.yml`, `ubuntu-24.04`, `timeout-minutes: 45`) finishes on every run with room to spare on the slowest hosted runner it lands on. Where its time goes is measured, and the fix acts on that, keeping every case it checks.

## Plan

- From 2026-11-27 to 2026-11-30, `cosim` ran 19 times on `main` (push and nightly). 14 passed in 33 to 44 minutes, and 5 hit the 45-minute limit, for example [run 46474987826](https://github.com/kixel-ai/rind/actions/runs/46474987826) (job 142046616152, `The job has exceeded the maximum execution time of 45m0s`, with `cosim.native` and `x86simulate` still running) and [run 46452526891](https://github.com/kixel-ai/rind/actions/runs/46452526891). In the first, the push-only `Key` step took 2 minutes and `./.github/actions/prove` the other 43. No single PR made it red: the job has run within a few minutes of its limit since at least 2026-11-27, and runner speed decides which runs pass.
- Measure first, from the job's logs or a dispatched run (`gh workflow run prove --ref <branch> -f jobs='cosim'`): how long `admin/prove cosim` (`admin/prove`'s `cosim()`) spends building HOL Light and the native `cosim.native`, building the armv7 runner, and running its 1,500 cases, split by the runner's CPU (whether it has the SHA extensions and AVX-512, which `cosim`'s key already records), since an AVX-512 runner also checks the ZMM and opmask registers.
- Then cut the time at its cause, such as caching the compiled checker, splitting the cases across matrix rows the way `spec-tests` splits its groups, or making the simulator faster. Keep the 1,500 cases and every register the run checks. Raise `timeout-minutes` only if the measurement shows the job's real work needs it, and then from the slowest measured run with headroom, stating the measurement in the workflow comment as `hol-light-*` and `spec-tests` do.
- Verify with three dispatched `cosim` runs, at least one on an AVX-512 runner, and record each run's time against the limit in the PR.
- If the 6-hour batching in [one-nightly](/quest/m0/nightly-green/one-nightly.md) lands first, `cosim` runs from that entry point; the limit and the fix are the same.

## Related

- [lean-runner-memory](/quest/m0/lean-runner-memory.md) - the other prove job that fails on hosted runners
