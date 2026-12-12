# m0: immediate priorities

## Goal

The work that cannot wait: security advisories against rind or its
dependencies, a failing `main`, anything that breaks MoQ on a published
rind release, a published adapter that diverges from its upstream's API,
CI and release-gate blockers, and ready velocity work that speeds up builds,
proofs, or agent hosts. Otherwise empty while nothing is urgent.

## Plan

Rescoped 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ keep m0 for active breakage, release-gate blockers, and ready velocity work until [release-gate](/quest/m0/release-checks/release-gate.md) turns on `quest check --release`, moving scheduled post-merge measurements and externally blocked release-runner legs to [m1](/quest/m1/README.md) (rejected: leave all 24 quests in m0; narrow m0 strictly to release blockers immediately). When `release-gate` enables `quest check --release`, it moves any remaining non-release-blocking velocity quests from m0 to m1 so `m0` gates releases on release blockers alone.
