# m3: cold-tier proofs and retiring HOL Light

## Goal

Prove every cold tier (portable, legacy hashes, x86_64/aarch64 without hardware
extensions, and cold-tier post-quantum backends; plus armv7 at `?` until an
audited AArch32 ISA exists) in [verified](/quest/m3/verified/README.md), port rind's own
HOL Light proofs to Lean on audited ISAs (while keeping local HOL Light replays
for upstream `s2n-bignum` axioms under `✓`), and land the parked
[proof-feature](/quest/m3/proof-feature/README.md) and
[proof-default-cutover](/quest/m3/proof-default-cutover.md).

## Plan

Ranked directly after hot-tier verification (`m1`, `m2`) and ahead of adoption,
CI/release waits, repository layout (`m4`), and performance work (`m5`). BAIF's
vendored `curve25519-dalek` proofs stay `?` (unaudited external project).
