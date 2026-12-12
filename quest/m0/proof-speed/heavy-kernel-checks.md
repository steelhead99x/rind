# [M] Cut the kernel memory of the heaviest Lean proof modules

## Goal

The few Lean modules whose kernel checks set the memory floor of both `lake build` and `admin/kernel-replay.lean` check in a fraction of the memory, so `admin/prove lean` runs more Lake and replay workers within the same budget and fits a 16 GiB hosted runner with room to spare, without weakening any statement or skipping any kernel check.

## Plan

Measured on a 32-thread Linux host in [kixel-ai/rind#1772](https://github.com/kixel-ai/rind/pull/1772):

- Elaborating `Rind.X86_64.MlDsaRoutines` alone peaks at 15 GiB RSS, `Rind.Aarch64.MlKemDecapKey` at 8.5 GiB, `Rind.X86_64.MlKemKeygen` at 6.7 GiB, and `Rind.P521Group` at 6 GiB; most modules stay under 3 GiB.
- Replaying one module per chunk with one worker, `MlDsaRoutines` took 11.3 GiB above the 2.2 GiB imported environment, each architecture's `MlKemDecapKey` 7 GiB and `MlKemKeygen` 5 GiB, so the kernel check, not elaboration bookkeeping, is the cost, and one replay worker needs 14 GiB.

Steps:

1. Find the declarations behind each peak: replay each heavy module's declarations one at a time (instrumenting `admin/kernel-replay.lean` locally, not in the PR) and record each one's peak RSS and time.
2. Restructure those proofs so the kernel does less reduction (for example, splitting a large `decide`/`rfl` over a table into per-entry lemmas, or keeping large literals opaque behind proven lemmas), keeping each theorem's statement unchanged.
3. Re-measure elaboration and replay peaks at 1, 2, and 4 workers, then lower `jobs_fitting`'s base and per-job figures in `admin/prove`'s `lake_build` and `kernel_replay` to match, updating their comments.

## Related

- [Add --fast Lean proof driver, deduplicate translations, and cache hosted Lake builds](/quest/m0/nightly-green/prove-lean-time-limit.md) - the hosted `lean` job's time and memory limits
