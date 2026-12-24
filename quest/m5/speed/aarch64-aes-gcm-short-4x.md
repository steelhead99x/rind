# [M] Unroll aarch64 AES-GCM short() four blocks at a time

## Goal

Unroll aarch64's one-pass AES-GCM `short()` path four blocks at a time (interleaving AES rounds and 4-way PMULL without per-block reduction branching) to speed up 64 B-240 B seals and 64 B-496 B opens on Apple silicon and Neoverse while preserving the Lean proof of `short()`.

Non-goals: modifying the stitched s2n-bignum bulk kernels or regressing the <= 32 B fast path.

## Plan

Decided 2026-12-09 (maintainer, `/quest-plan`):
- ✅ Unroll aarch64 `short()` four blocks at a time for 64 B-240 B seals and 64 B-496 B opens (rejected: Drop).
- ✅ Keep Lean proofs green on `ArmPilot`/Sail in the same PR so `aes{128,256}-gcm/*` (currently `assumed` / `?` in `benchmarks/verified.toml` pending ISA/spec grounding) advances cleanly toward `✓` without introducing ungrounded assembly (rejected: land speed first and defer Lean proofs; `fast-unproven-splits.md` was dropped on 2026-12-22, so land this only together with its foundation proof and only if paired benchmarks confirm a >3% win on published `docs/benchmarks.md` rows per `AGENTS.md`).

Why:
- `short()` handles up to 15 blocks (240 B) sealed and 31 blocks (496 B) opened in the proven assembly of `rind/src/low/aarch64/aes_gcm_short.rs`. [Its PR](https://github.com/kixel-ai/rind/pull/2539) runs seals four blocks at a time through AES and measured four at a time slower for opens, where the hash is the bottleneck, so what is left to try is GHASH without the per-block power check.
- Apple M4/M5 and Neoverse N2/V2 have 2-4 AES/PMULL execution pipes that a 4-block interleaved loop can saturate without waiting on the out-of-order window across unknown-length loop iterations.

Implementation:
- The Apple silicon baseline is clean: [kixel-ai/rind#1913](https://github.com/kixel-ai/rind/pull/1913) pinned the inlining of `seal`/`open` and the DIT entry, which unrelated edits had moved. Check `AesGcm::seal`'s disassembly still holds one frame around `short()` after the change.
- Implement the 4-block interleaved `short()` path in AArch64 `global_asm!` (no `core::arch` SIMD intrinsics) so each 4-block step interleaves AES rounds (`aese`/`aesmc`) and four PMULL Karatsuba products without per-block `power == 0` reduction branching across AAD, message, and length blocks, falling into the per-block tail for the remaining 0-3 blocks and preserving the <= 32 B fast path untouched if 4-way setup adds overhead there.
- Re-check `SHORT_SEAL_BLOCKS` (currently 15) and `SHORT_OPEN_BLOCKS` (currently 31) crossovers against s2n-bignum's 8-way and 4-way stitched kernels on Apple silicon (`kixtop`/`mini`) and Neoverse N2.
- Prove the 4-way assembly routine in Lean on the `ArmPilot`/Sail-grounded AArch64 ISA layer (`proofs/Rind/Aarch64/AesGcmShort.lean` and `proofs/Rind/Aarch64/AesGcmAead.lean`), binding its Rust wrapper via the generic `Aapcs64` `CallDesc` descriptor ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)) with `#check_spec_boundary` satisfiability witnesses (never adding bespoke `*Binding.lean` LOC), preserving `HUMAN_REVIEWED_FOUNDATIONS` hash-pinned review for any touched `✓` closure, keeping functional correctness + Rust panic-freedom under `✓` and Sail leakage proof under the separate CT badge/column, and verifying with `admin/prove bytes`, `admin/apple-bytes`, `admin/prove lean --changed`, `admin/ct-qemu`, `kernels_match_composed`, `counter_wraps`, and paired `swole bench` runs across `32B`, `quic-32B`, `quic-64B`, `quic-128B`, `quic-256B`, `quic-512B`, and `1350B`.
