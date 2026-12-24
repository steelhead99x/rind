# [M] Cache per-module kernel-replay verdicts via main-only actions/cache

## Goal

Measure the per-module Lean replay cache from [the implementation PR](https://github.com/kixel-ai/rind/pull/2300) on the full workload and determine whether lazy mapping is still needed. The implementation covers main-only restore, local opt-in, batched keys, and scoped invalidation, replay and audit checks.

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan` + `/quest-advice`): ✅ close [#2031](https://github.com/kixel-ai/rind/issues/2031) by adopting one unified `main`-only `actions/cache` per-module Lean verdict cache (`.tmp/prove/keys/lean.d`) matching HOL Light's security boundary, owning lazy/streaming chunk replay in `admin/kernel-replay.lean` (partitioned cleanly from [kernel-replay-memory-admission](/quest/m0/proof-speed/kernel-replay-memory-admission.md)'s cgroup locking and worker sizing), and retiring the redundant `lean-fast-<hash>` replay-skipping tier once `push` replays only changed modules to produce real strict `lean-<hash>` verdicts (rejected: trusting shared `artifacts.kixel.quest` or host caches for strict verdicts; maintaining a second VG-specific source-tree verdict cache; pre-Charon `key lean` short-circuiting; premature Rust/C NDJSON tooling for weekly `nanoda`).

Decided 2026-12-17 (maintainer, [kixel-ai/rind#2198](https://github.com/kixel-ai/rind/pull/2198)): a push to `main` no longer checks Lean unless it lands a release PR. The nightly, dispatches and release pushes check it, so per-module Lean verdicts serve release pushes and daily `mode: push` batches, not every push.

Decided 2026-12-23 (maintainer, [kixel-ai/rind#2636](https://github.com/kixel-ai/rind/pull/2636)): ✅ nightly Lean reuses per-module verdicts, and Sunday's `mode: full` rechecks everything (rejected: replaying every module each night).

Updated 2026-12-18 (maintainer, `/quest-plan` after [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224)): ✅ [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224) moved scheduled Lean to weekly on Sunday (`0 18 * * 0`) and already landed the bounded `Std.Mutex` worker pool (`--workers=<N>`, largest-chunk-first scheduling) and reachable-only `buildChunkEnv` (dropping `trusted` before `env.replay`) in `admin/kernel-replay.lean`. Keep this quest focused on the `main`-only per-module `lean.d` verdict cache (plus lazy `.olean` mapping only if live measurements in [kernel-replay-memory-admission](/quest/m0/proof-speed/kernel-replay-memory-admission.md) show upfront `readModule` mapping still dominates RSS).

- **Remaining streaming check in `admin/kernel-replay.lean`:**
  - Confirm whether lazy `.olean*` mapping (`readModule` per group/chunk instead of upfront across all modules) is still needed given #2224's bounded worker pool and reachable-only `buildChunkEnv`; keep `proofs/KernelReplayFixture.lean` failing when a declaration skips the kernel.
- Record before/after `admin/prove lean` wall time, peak RSS and modules replayed in [TESTING.md](/TESTING.md) for a full uncached run and a warm run after a one-line edit in one algorithm family. Compare with the implementation PR's merge base and keep the same host, toolchain and worker count.
- With all markers warm, remove a required allowlist entry and verify the aggregate key misses and the full audit fails. The scoped test covers the warm audit separately.

## Closes

- [#2031](https://github.com/kixel-ai/rind/issues/2031)

## Related

- [Measure the kernel replay's memory with 1 to 4 workers](/quest/m0/proof-speed/kernel-replay-memory-admission.md) - the two per-user Lean slots and bounded replay workers
- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs.md) - unchanged pruned VG modules hit this unified per-module cache automatically
