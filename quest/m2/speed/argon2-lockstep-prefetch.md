# [S] Argon2id steps lanes in lockstep with software prefetching

## Goal

`rind::argon2` steps all `p` lanes of a slice in lockstep with software prefetching (`prefetcht0` on x86_64, `prfm pldl1keep` on aarch64) of each lane's next 1 KiB reference block, plus lookahead prefetching during pass 0's data-independent half for `p >= 1`, measurably speeding up `Argon2id 64 MiB t=3 p=4` and `16 MiB t=1 p=1` on x86_64 and aarch64 while remaining single-threaded, `no_std`, and covered by Argon2id's Lean indexing proof.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ sequence after the Argon2id indexing proof (now landed in [kixel-ai/rind#1574](https://github.com/kixel-ai/rind/pull/1574)) and ship lockstep lane stepping plus software prefetching first, keeping the existing BlaMka SIMD kernels intact (rejected: bundling 2-lane interleaved AVX-512/NEON BlaMka kernels in the same quest before measuring DRAM prefetch alone; landing ahead of #1574 and forcing its traversal proof to rebase; multi-threaded `p > 1`, already rejected on 2026-11-21 in deleted quest `argon2-loop-and-alloc`; dropping). Moved from m4 to m2/speed on 2026-12-10 now that #1574 landed.

- **Lockstep traversal (`rind/src/mid/argon2.rs`):** RFC 9106 guarantees that within a slice, all `p` lanes reference only completed slices or earlier blocks in their own lane. Replace the outer `for lane in 0..cost.lanes` loop with a lockstep loop stepping `index in first..segment_len` across all `p` lanes (capped or chunked for very large `p` so per-lane state stays on stack without unbounded heap growth, falling back cleanly for `p == 1`).
- **Software prefetching:** Immediately after lane `l` writes block `(l, column)` in the data-dependent phase (`pass > 0` or `slice >= 2`), compute lane `l`'s next `(ref_lane, ref_col)` and issue a read-only prefetch (`low::prefetch_ro` / `prefetcht0` / `prfm pldl1keep`, a no-op on portable/Miri) across the 16 cache lines of that 1 KiB reference block so DRAM fetch overlaps with lanes `l + 1 .. p - 1`'s BlaMka rounds. During pass 0's data-independent first half (`slice < 2`), prefetch 2 to 4 blocks ahead using the already-computed 128-word `addresses` block, benefiting `p == 1` (`16 MiB t=1 p=1`) as well.
- **Proof and checks:** Update the Lean traversal proof in `proofs/Rind/Argon2/Traversal.lean` (landed in PR #1574) for the lockstep order (still inducting over `(pass, slice, index, lane)` and preserving non-aliasing and initialized-prefix invariants). Verify under `ctgrind`, `ct-vartime`, Miri, `zeroing.rs`, `heap_scratch.rs`, and RFC 9106 vectors.
- **Measure:** Benchmark `argon2id-16MiB-t1-p1` and `argon2id-64MiB-t3-p4` with `swole` on `nixos`, `desktop`, `fedora`, and `mini` before and after. Only file a follow-up for 2-lane interleaved BlaMka SIMD kernels if post-prefetch profiling shows ALU latency still dominates.

## Related

- [SPAKE2+, OPAQUE, and Argon2id are proven](/quest/m4/verified/protocols-spake2plus-opaque-argon2.md) - also builds on `rind/src/mid/argon2.rs` and `proofs/Rind/Argon2/Traversal.lean`
