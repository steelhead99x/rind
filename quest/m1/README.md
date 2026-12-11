# m1: PQ proofs, velocity follow-ups, and release readiness

## Goal

Give TLS 1.3's post-quantum operations (ML-KEM and one-shot ML-DSA) and X-Wing
their strict ✓, publish the CNSA 2.0 announcement, land the scheduled
post-merge CI/cache measurements and externally blocked release-runner legs
moved out of m0, and run the repository's recurring audits.

## Plan

- MoQ coverage finished when MoQ switched in [moq-dev/moq#8250](https://github.com/moq-dev/moq/pull/8250).
- Rescoped 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ rename from "MoQ coverage" to hold PQ proofs, scheduled CI/cache measurements, externally blocked release-runner legs, and recurring audits with staggered `Scheduled` dates (rejected: keep audits blocked on `m0/README.md`).
