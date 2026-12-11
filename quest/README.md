# rind questline

## Goal

Keep rind's living work organized as visible, versioned quests, grouped into
milestones ordered by priority.

## Plan

m0 holds urgent fixes and ready velocity work: security advisories, broken CI,
anything that breaks MoQ on a published rind, a published adapter that diverges
from its upstream, release-gate blockers, and ready work that speeds up builds,
proofs, or agent hosts. m1 holds post-quantum verification (giving TLS 1.3's
ML-KEM and ML-DSA the strict ✓, plus X-Wing and the CNSA 2.0 post), scheduled
post-merge measurements, externally blocked release-runner legs, and recurring
repository audits. m2 holds adoption beyond MoQ and the checks, speedups, and
proof groundwork that keep rind correct and fast. m3 holds work deferred by
priority or waiting on an outside party, upstream release, or contributor
hardware. m4 holds long-term work: a proof of every hot path and deeper TCB
hardening. m5 holds the cold tiers' proofs, the parked FIPS 140-3 module, and
offering rind's changes upstream.
