# [XS] fuzz.yml's replay-armv7 fits in 30 minutes under qemu-arm

## Goal

`.github/workflows/fuzz.yml`'s `replay-armv7` job completes within its 30-minute limit even on non-AArch32 arm64 runners under `qemu-arm`, without losing differential coverage of armv7's CPU tiers.

Non-goals: dropping armv7 corpus replay or raising the timeout as a substitute for removing redundant work.

## Plan

Decided 2026-12-06 (maintainer, `/quest-import` settling [kixel-ai/rind#1608](https://github.com/kixel-ai/rind/issues/1608)): ✅ skip the redundant `BigUint` group oracle on armv7 tiers 2 and 3 during replay (rejected: raising `replay-armv7`'s `timeout-minutes` to 60 or failing fast on non-AArch32 runners).

- Note that `-merge=1` corpus minimization is already on `main` (`.github/workflows/fuzz.yml:196-202`). The actual bottleneck on non-AArch32 runners is `sh/fuzz-replay.sh:79-101,139-144` replaying `fuzz/fuzzer/oprf.rs`'s slow `num_bigint::BigUint` textbook group oracle across all 3 armv7 CPU tiers (`""`, `"aes pmull sha1 sha2"`, `"neon"`), even though armv7's group arithmetic (`fiat-crypto`/`dalek`) does not vary across those tiers (only SHA-2 varies, which `voprf` already checks on every tier).
- Following `sh/fuzz-replay.sh:144`'s `RIND_FUZZ_SIGN_ONCE=1` precedent, add a replay env flag (set on tiers 2 and 3 in `sh/fuzz-replay.sh` for armv7) that skips the redundant `BigUint` group oracle while still running `rind`'s OPRF/VOPRF code and tier-dependent SHA-2 checks on every tier and keeping the full `BigUint` differential check on tier 1.
- Verify `sh/fuzz-replay.sh armv7` runs cleanly under `qemu-arm` well within the 30-minute budget (expect ~3x speedup on `oprf`).

## Hosts

- linux - runs `qemu-arm` for armv7 replay verification

## Closes

- [#1608](https://github.com/kixel-ai/rind/issues/1608)
