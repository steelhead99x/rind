# rind questline

## Goal

Keep rind's living work organized as visible, versioned quests, grouped into
milestones ordered by priority.

## Plan

m0 holds urgent fixes and ready velocity work: security advisories, broken CI,
anything that breaks MoQ on a published rind, a published adapter that diverges
from its upstream, release-gate blockers, and ready work that speeds up builds,
proofs, or agent hosts. m1 holds post-quantum and TLS formal verification (both
functional correctness and constant-time proofs, plus HPKE), the proof-trust
foundations (independent Lean kernels, compiled `.olean` and guard audits,
hypothesis witnesses, and vendored checked VG proofs), scheduled post-merge
measurements, externally blocked release-runner legs, and recurring repository
audits. m2 holds the remaining hot-tier proofs, mechanical axiom generation,
deeper TCB hardening (Arm ASL grounding, x86_64 ISA hardening, binary ELF
lifting, panic freedom), assurance checks, and the correctness announcement. m3
holds cold-tier proofs (armv7, portable, legacy/fallback tiers) and porting
rind's HOL Light proofs to Lean. m4 holds adoption beyond MoQ, pre-1.0 public API cleanup, repository
layout work, and items deferred by priority or waiting on outside parties,
upstream releases, or standards. m5 holds performance work, benchmark refreshes,
and offering rind's changes upstream.
