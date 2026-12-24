# rind questline

## Goal

Keep rind's living work organized as visible, versioned quests, grouped into
milestones ordered by priority.

## Plan

m0 holds urgent fixes and ready formal-verification velocity work: security advisories, broken CI,
anything that breaks MoQ on a published rind, a published adapter that diverges
from its upstream, ready work that speeds up proofs, and rind's side of the
shared release pilot (`release-gate`). m1 holds proof-trust
foundations (minimizing untrusted Lean LOC, publicly maintained upstream
foundations with named human reviewers, CODEOWNERS hash-pinned sign-off for
every non-upstream declaration reached by `✓`, local upstream HOL Light replays,
ArmPilot/Sail and Kraken ISA refinement, generic `CallDesc` ABI descriptors,
satisfiability witnesses, and TLS 1.3 assumption discharge), remaining m1
hot-tier proofs, and bi-weekly upstream security sweeps. m2 holds the remaining
hot-tier proofs, mechanical axiom generation, deeper TCB hardening (spec
grounding, Rust panic freedom), and the correctness announcement. m3 holds
cold-tier proofs (portable, legacy/fallback tiers, and armv7 once an audited
AArch32 ISA exists), porting rind's own HOL Light proofs to Lean, and the
parked `proof` Cargo feature and cutover. m4 holds externally blocked CI/release
automation, adoption beyond MoQ, announcements, assurance tooling (fuzzing,
coverage), pre-1.0 public API cleanup, repository layout work, and items
deferred by priority or waiting on outside parties, upstream releases, or
standards. m5 holds performance work, benchmark refreshes, and offering rind's
changes upstream.
