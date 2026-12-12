# [XS] Size spec-server-build's time limit from a measured run

## Goal

`prove.yml`'s `spec-server-build` job has a `timeout-minutes` set from a measured run of everything it now does, and its comment states those timings.

## Plan

[kixel-ai/rind#1753](https://github.com/kixel-ai/rind/pull/1753) added the release build of the `spec-tests` driver and `check-core-models coverage` to the job, after the `spec-server` link, but kept the 60-minute limit sized for the link alone (17 to 27 minutes measured, 1.6 times slower runners allowed). The maintainer landed it as is and kept this follow-up.

- Dispatch `prove.yml` with `jobs: spec-server-build` on hosted `ubuntu-24.04` and read the `Link spec-server` step's duration, which covers the Mathlib fetch, the link, the driver build, and `coverage` in one step.
- Set the limit to keep the same 1.6 times margin over the measured total, and rewrite the job's comment with the new figures.
