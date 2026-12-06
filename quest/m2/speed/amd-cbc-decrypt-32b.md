# [S] AES-CBC decrypts 32 bytes on AMD as fast as aws-lc-rs

## Goal

On AMD's Zen 3, 4, and 5, rind's AES-CBC decryption of a 32-byte message takes no more than aws-lc-rs's time on every x86_64 tier, closing the `aes*-cbc-decrypt/*/32B` gap `benchmarks/gaps.toml` records, without slowing Intel's.

## Plan

- Decided 2026-11-29 (maintainer, [kixel-ai/rind#1217](https://github.com/kixel-ai/rind/pull/1217#issuecomment-7264947023)): ✅ keep this quest (rejected: drop it and record the gap with a reason).
- Found by the weekly bench's first swole run, [run 46185734689](https://github.com/kixel-ai/rind/actions/runs/46185734689): on AMD runners rind took 1.10 to 1.29× aws-lc-rs's time to decrypt 32 B (EPYC 7763, x86_64 tier: 54.1 against 43.4 ns for AES-128; EPYC 9V45, no AVX2: 32.6 against 25.2; EPYC 9V74, no AVX: 1.08 to 1.11×). Intel's Xeon 6975P-C and Platinum 8573C took 0.53 to 0.59× on the same rows in the dispatched [run 46236457564](https://github.com/kixel-ai/rind/actions/runs/46236457564), and from 1200 B up AMD is within 10%.
- Odd on its face: both libraries run aws-lc's `aes_hw_cbc_encrypt` (`rind/src/low/x86_64/aes_cbc.rs`), and rind's 32-byte decrypt on AMD takes longer than its own 32-byte encrypt (54 against 32 ns on the EPYC 7763), though decryption runs its three blocks in parallel and encryption chains them. The Criterion run before swole timed the same EPYC 7763 at 24 against 34 ns (no AVX2 tier), so the harness change or the buffer placement it gives rind's row is a suspect alongside rind's glue (`mid/aes_cbc.rs`'s padding check reading the last block right after the assembly stores it).
- Reproduce on `fedora` (Zen 5) with `swole bench` on `--bench cipher`, then find the cause with perf counters (store-forwarding and 4K-aliasing events) before changing code. If the cause is the benchmark's layout rather than rind, fix the row and say so.
- CBC decryption of 16 blocks or more runs verified-garbage's VAES kernels on CPUs with VAES; 32 bytes stays on `aes_hw_cbc_encrypt`, and this gap also shows on the no AVX tiers, which have no VAES, so it stands apart from them.
