# m0: immediate priorities

## Goal

The work that cannot wait: security advisories against rind or its
dependencies, a failing `main`, anything that breaks MoQ on a published
rind release, a published adapter that diverges from its upstream's API,
ready formal-verification velocity work (`proof-speed`), and rind's side of the
shared release pilot (`release-gate`). Otherwise empty while nothing is urgent.

## Plan

Rescoped 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): ✅ move externally blocked CI/release epics (`dev-speed`, `nightly-green`, `release-checks`) and non-verification CI measurements to [m4](/quest/m4/README.md), promote [lake-on-demand-cache](/quest/m0/proof-speed/lake-on-demand-cache.md) into `m0/proof-speed/`, and keep `m0` strictly for active breakage and formal-verification velocity (rejected: keeping `release-checks` in `m0`; leaving `m0` untouched).

Amended 2026-12-23 (maintainer, answering [kixel-ai/quest#2198](https://github.com/kixel-ai/quest/pull/2198)): ✅ raise `one-nightly` (done: [`nightly.yml`](/.github/workflows/nightly.yml)), ahead of proof work, and [release-gate](/quest/m0/release-gate.md) from `m4`, since the shared release pilot needs both (rejected: leaving both in `m4`). Milestones gate no release, so an open quest here never holds one.
