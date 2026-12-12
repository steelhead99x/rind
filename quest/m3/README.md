# m3: cold-tier proofs and retiring HOL Light

## Goal

Prove every cold tier (armv7, portable, legacy hashes, and x86_64/aarch64
without hardware extensions, cold-tier post-quantum backends included) in
[verified](/quest/m3/verified/README.md) and
[verified-armv7](/quest/m3/verified-armv7/README.md), vendor and check BAIF's
`curve25519-dalek` proofs, and port rind's own HOL Light proofs to Lean.

## Plan

Ranked directly after hot-tier verification (`m1`, `m2`) and ahead of adoption,
repository layout, external waits (`m4`), and performance work (`m5`).
