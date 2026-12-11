# [S] The Diamond Rapids ACVP job is retested on GitHub's AMD runners under SDE 10.13.1

## Goal

`x86-cpu.yml`'s Diamond Rapids job runs the offline ACVP test under `sde -dmr --` as its cargo runner, dropping `RIND_ACVP_WRAPPER_RUNNER` (and its handling in `rind-acvp/tests/offline.rs` and `rind-acvp/README.md`), if Intel SDE 10.13.1 or later no longer aborts `acvptool` on GitHub's AMD runners. `UPSTREAM.md`'s "Intel SDE aborts Go's `acvptool`" entry goes, or names the SDE version retested there.

## Plan

The flake already runs SDE 10.13.1. The abort reproduces on neither an Intel host nor a desktop AMD one (Ryzen 9 5900XT), even on SDE 9.53.0, so only the failing surface can decide it: dispatch `x86-cpu.yml` on a branch that drops the variable, with the Diamond Rapids job printing the runner's CPU model, and rerun it until it has landed on AMD runners a few times.
