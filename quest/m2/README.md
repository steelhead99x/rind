# m2: later work

## Goal

Work that follows MoQ's switch: adoption by projects beyond MoQ, hot-tier
speedups, and the checks, measurements, and proof groundwork that keep rind
correct and fast.

## Plan

Assurance ([confidence](/quest/m2/confidence/README.md)) joined m2 with the
maintainer on 2026-11-09, after an audit of the whole tree: ✅ active assurance
work lives here (rejected: redefine m3 to hold it, move only the security
check). m3 holds deferred work and waits on the outside world.

Decided 2026-11-12 (maintainer, /quest-audit), after an audit of the API,
speed, and what the ecosystem needs from rind: ✅ every quest it planned
joins m2 (rejected: the bets and speedups in m3; only the rind 0.4 work in
m2). The API, website, and trust epics have finished; remaining epics are
[adoption](/quest/m2/adoption/README.md), [bench](/quest/m2/bench/README.md),
[confidence](/quest/m2/confidence/README.md),
[rustcrypto](/quest/m2/rustcrypto/README.md),
[speed](/quest/m2/speed/README.md), and
[verified-garbage](/quest/m2/verified-garbage/README.md). Each epic's Plan
records what the audit considered and left out.

Planned 2026-12-11 (maintainer, `/quest-plan`): [repo-layout](/quest/m2/repo-layout/README.md) reorganizes the workspace crate directories, tooling scripts, documentation, and `thirdparty/` layout around `m0/dev-speed` and `m0/quest-task-cache`.
