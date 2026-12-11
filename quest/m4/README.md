# m4: long-term

## Goal

The long-term work of a complete, fully verified library: every hot tier of
x86_64 and aarch64 proven with vendored VG proofs
([m4/verified](/quest/m4/verified/README.md)), deeper TCB hardening and
binary-level proofs ([m4/tcb](/quest/m4/tcb/README.md)), and the correctness
announcement once hot-tier proofs complete.

## Plan

- `rind-openssl` (OpenSSL 3 provider) and the protocol/PQ primitives have landed; FIPS 140-3 is parked in [m5](/quest/m5/fips/README.md).
- Rescoped 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ split deeper TCB hardening into [m4/tcb](/quest/m4/tcb/README.md) so [correctness-announcement](/quest/m4/correctness-announcement.md) gates on hot-tier proof completeness and vendored VG proofs (rejected: keeping TCB epics inside `m4/verified/`).
