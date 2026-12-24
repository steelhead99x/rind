# m2: remaining hot-tier proofs and TCB hardening

## Goal

Finish proving every remaining hot-tier operation on x86_64 and aarch64
([verified](/quest/m2/verified/README.md)), finish Rust panic-freedom and
spec-grounding TCB hardening ([tcb](/quest/m2/tcb/README.md)), and publish
[the correctness announcement](/quest/m2/correctness-announcement.md) once
signed `✓` audit pages, Rust panic-freedom coverage, local upstream HOL Light
replays, and green scheduled replays are in place.

## Plan

Holds non-PQ/non-TLS hot-tier verification (`axiom-generation`, `re-audit`),
TCB hardening (`panic-freedom` supporting `✓`'s Rust panic-freedom guarantee,
and `spec-grounding`), and the correctness announcement.
Rescoped 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): moved `coverage-gate-blame`, `aeneas-fn-pointers`, and `drop-glue-sail-kraken` (retargeted from `RindIsa`) to [m4](/quest/m4/README.md); [oss-fuzz](/quest/m2/confidence/oss-fuzz.md) stays in `m2/confidence/` only until open draft PR #1422 merges or closes, then moves to `m4`.
Adoption, CI/release automation, repository layout, external waits, and
performance work sit in later milestones so formal verification stays first.
