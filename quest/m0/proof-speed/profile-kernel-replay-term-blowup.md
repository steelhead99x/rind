# [S] Profile per-module kernel-replay term blowups after per-module replay lands

## Goal

After fix-nightly-prove-lean-timeout ([PR #3294](https://github.com/kixel-ai/rind/pull/3294)) lands per-module `kernel-replay`, profile per-module `kernel-replay` wall time and `perf` hotspots at realistic worker concurrency (the runner's `LEAN_NUM_THREADS=6` / default `<= 4`), shrink or factor any `rind`-owned proof-term blowups that dominate replay time (`Rsaz*` generators, 16M-heartbeat x86_64 bignum proofs, or `decide +kernel` modules), and—if the remaining `std::unordered_map` / `lean::replace_rec_fn` cost lives strictly inside upstream Lean 4 C++—check whether Lean `v4.38.0` addresses it and draft a minimal upstream `leanprover/lean4` reproducer/report for maintainer review without forking Lean.

Non-goals: forking or patching stock Lean 4 (`proofs/lean-toolchain:1`, `v4.36.0`) C++ hash tables (`std::__hash_table` / `lean::replace_rec_fn`, forbidden by `AGENTS.md`'s TCB rule), weakening any theorem statement or kernel-replay check, posting an upstream `leanprover/lean4` issue without maintainer approval ([CONTRIBUTING.md](/CONTRIBUTING.md#upstream)), or duplicating the `lake env` / `.olean` reload work in [eliminate-replay-lake-env-and-olean-reloads](/quest/m0/proof-speed/eliminate-replay-lake-env-and-olean-reloads.md).

## Plan

Decided 2026-12-31 (Orchestrator, `/quest-import` `#3295`): ✅ sequence this `[S]` quest behind fix-nightly-prove-lean-timeout ([PR #3294](https://github.com/kixel-ai/rind/pull/3294)) so profiling measures post-`#3294` per-module replay rather than obsolete `chunkSize = 16` chunked replay (`admin/kernel-replay.lean:115`), strictly keeping stock Lean 4 unforked (rejected: forking or patching Lean 4 C++ kernel hash tables, which violates `AGENTS.md`; profiling before `#3294` lands).

Verified evidence in current `main`:
- Stock toolchain: `proofs/lean-toolchain:1` (`leanprover/lean4:v4.36.0`).
- Realistic worker concurrency: `.github/workflows/prove.yml` pins `LEAN_NUM_THREADS=6`, `RIND_PROVE_BUILD_THREADS=6`, `RIND_PROVE_SLEAN_THREADS=8` (measured in [#3294](https://github.com/kixel-ai/rind/pull/3294)), and `admin/prove_lib/replay.py:29-39` caps default `workers()` at `<= 4`. Profiling in [kixel-ai/rind#3295](https://github.com/kixel-ai/rind/issues/3295) observed `lean -j8` at 25–30 GiB RSS on a 128-vCPU VM (where high worker count also amplifies `hyperv_flush_tlb_multi` TLB shootdowns), so re-measuring at `<= 4` workers separates concurrency contention from per-module proof-term blowup.
- Heavy-module candidates in `admin/lean-heartbeats-allowlist` (292 entries >1M heartbeats): 17 generated x86_64 `Rsaz*` modules at `40000000` heartbeats (`admin/lean-heartbeats-allowlist:198-201, 208-209, 213, 215, 217-225`, e.g., `proofs/Rind/X86_64/RsazSqrBody.lean:19-20`), 5 x86_64 bignum proofs at `16000000` (`Mul4xiProof`, `Mulx4xiProof`, `Power5Proof`, `Powerx5Proof`, `Sqr8xShiftBlocks`), and 306 `decide +kernel` files across `proofs/Rind/` including 21 `MlDsaSeed{44,65,87}` files at `3000000` (`admin/lean-heartbeats-allowlist:78-98`, e.g., `proofs/Rind/MlDsaSeed87/Row0.lean:9-15`).
- Measured in [#3294](https://github.com/kixel-ai/rind/pull/3294) on `azure-x64`: `MlDsaSeed*` is about 1,900 of a full replay's 11,600 CPU seconds, in 25 `Row*`/`Secret*` modules of 59 to 143 s, about 15 s per `decide +kernel` over `enoughA`. Each Keccak permutation takes about 2 s on `BitVec 64` lanes, and forcing the lanes to literals between rounds did not help; `Nat` lanes, which the kernel computes with GMP, would need one proof that they equal the model. The single heaviest module, `ChaCha20Poly1305Rounds4`, took 796 s with no such evaluation, and `VgAes` 276 s.

Implementation steps:

1. **Profile post-`#3294` per-module replay at realistic concurrency:**
   - On `azure-x64` at the runner's `LEAN_NUM_THREADS=6` (and default `workers()` `<= 4`), capture per-module `kernel-replay` wall time and `perf` attribution across the full replay graph (focusing on the top slow modules from `admin/lean-heartbeats-allowlist` and `decide +kernel` files).
   - Separate (a) `rind`-owned proof-term / sharing blowups (huge unshared generated terms, redundant `replace_rec_fn` instantiations, or expensive `decide +kernel` reductions) from (b) upstream Lean 4 C++ kernel hash-table / `replace_rec_fn` overhead (`std::__hash_table::find`, `__do_rehash`, `lean::replace_rec_fn`).
2. **Factor or shrink `rind`-owned proof-term blowups:**
   - For any `rind`-owned generator or proof module (such as `admin/gen-rsaz-*` / `Rsaz*`, 16M-heartbeat bignum proofs, or heavy `decide +kernel` modules) that accounts for a material share of replay wall time, factor shared subterms or tighten the generated proof term so kernel replay time and heartbeat counts drop measurably.
   - Verify every edited theorem preserves identical proof statements, passes `admin/lean-heartbeats` (tightening allowlist entries where reduced), and passes `just prove lean --changed` and full `kernel-replay` with identical verdicts.
3. **Handle strictly upstream Lean C++ overhead without forking Lean:**
   - Hard TCB constraint (`AGENTS.md`): never fork or patch Lean 4 (`proofs/lean-toolchain`).
   - Check whether upstream Lean `v4.38.0` (tracked in [lake-on-demand-cache](/quest/m4/lake-on-demand-cache.md)) already changes `std::unordered_map` / `replace_rec_fn` behavior on the top slow modules.
   - If material `std::unordered_map` / `replace_rec_fn` overhead remains strictly inside upstream Lean C++ on current upstream, produce a minimal self-contained reproducer and draft report for maintainer review (do not post to `leanprover/lean4` without maintainer approval per [CONTRIBUTING.md](/CONTRIBUTING.md#upstream)), recording it in the PR body or an internal follow-up issue.
4. **Validate and report:**
   - Record before/after per-module replay timings, total replay wall time, peak RSS, and `perf` hotspot breakdown at `LEAN_NUM_THREADS=6` in the PR body.
   - Run `just prove lean --changed` and `just ci`.

## Hosts

- linux - runs `perf` and `kernel-replay` profiling
- x86_64 - profiles x86_64 `Rsaz*` / `MlDsaSeed*` replay on `azure-x64`

## Closes

- [#3295](https://github.com/kixel-ai/rind/issues/3295)

## Related

- [Eliminate repeated lake env startups and per-module .olean reloads across Lean replay and audits](/quest/m0/proof-speed/eliminate-replay-lake-env-and-olean-reloads.md) - sibling quest owning the `lake env` / `.olean` reload side of `#3295`
- [Share Lake builds with on-demand lake cache get/put](/quest/m4/lake-on-demand-cache.md) - tracks the upstream Lean `v4.38.0` bump
