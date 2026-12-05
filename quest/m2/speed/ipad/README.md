# rind keeps up with the fastest library on the iPads

## Goal

On the iPad Pro M4 and the iPad mini A17 Pro, every row that steelhead99x/rind#259 to #266 found behind aws-lc-rs, ring, RustCrypto, graviola, or OpenSSL either takes no more than 1.10× the fastest library's time in a Full RindBench run, or has a measured cause and a recorded reason it stays. Non-goals: weakening the DIT guarantee (no short-input skip, no secret path outside an `Entry`), Galaxy A16 or other Android work (level there), and macOS-only gaps, which the report hosts already cover.

## Plan

Imported 2026-12-03 (`/quest-import`, headless) from steelhead99x/rind#259 to #266, filed 2026-11-20 from a Quick run at `0d907ec7` and confirmed by the Full run of 2026-11-22 ([steelhead99x/rind-results#104](https://github.com/steelhead99x/rind-results/pull/104)).

What is already settled, so no child redoes it:

- The DIT work of steelhead99x/rind#305 and #306 is on `main`: one toggle per public call, `Dit::hold`, `Dit::with`, and `Dit::batch`, and the `rind_dit_sticky`, `rind_dit_autohold`, and `rind_dit_barrier` measuring cfgs. The owner decided on 2026-11-23 that the guard API is the supported way to coalesce across calls and that Apple targets keep Apple's barrier sequence, and left both to revisit once M1 and iPad numbers exist (`benchmarks/apple-dit-barrier.md`, `benchmarks/apple-dit-coalescing.md`). [The small-call quest](/quest/m2/speed/ipad/small-calls.md) brings them back with those numbers; no other child reopens them.
- Skipping DIT for short inputs is rejected: the inputs and keys are secret, and the data memory-dependent prefetcher acts on loaded values whatever their length.
- The issues measured `0d907ec7`, the RindBench naming of that time (`rind` toggling per call, `rind-dit-held` holding), and code since changed: SHA-384/512 on the SHA-512 instructions now runs verified-garbage's routine (kixel-ai/rind#1024, after the Full run). Their tables are the starting point, and the matrix re-baselines them on `main`.
- The gaps split in two by the held-DIT rows. The 32 B and 64 B rows, the 1350 B SHA-256, SHA-1, and HMAC rows, SPAKE2+ verifier finish, and ChaCha20-Poly1305 at 1350 B close when DIT is held, so they are the per-call toggle. SHA-512, SHA-3, ML-KEM keygen and encaps, and ML-DSA-65 keygen and load-verify stay behind with DIT held, and the macOS M4 (`kixtop`) and the M1 Pro proxy do not show them, so they are in the kernels or in how they run on iOS.
- Code-reading leads for the second group, with `file:line`, are in `benchmarks/ipad-opt-leads.md` (steelhead99x/rind#304), read at `856e12f3e`. They are hypotheses to re-read against `main`; no child lands a kernel change without the owner's iPad A/B.

RindBench, the app every child measures with, lives in steelhead99x/moq-bench-game (`rindbench/`, moved from this repository's `rind-devbench` on 2026-12-03). It takes rind at a pinned revision, and `RIND_DIR=<rind checkout>` builds it against a branch here for an A/B. It runs a criterion copy of rind-bench until its swole quest there lands, so a row added to rind-bench reaches the iPads only through that copy.

Shared approach: the [iPad matrix](/quest/m2/speed/ipad/matrix.md) runs first and answers which rows are the toggle, which are harness effects, and whether the SHA-3 instructions or DIT itself slow the SHA-512 and Keccak kernels. Every later child is measured by the owner on both iPads (no agent host has an iPad), interleaved against the same build's other libraries, with the result recorded in its PR. Each child that closes its rows records the numbers in `benchmarks/ipad-opt-leads.md`, and the last one deletes that file's spent leads.

## Hosts

- macos - builds and signs RindBench for iOS; the measurements run on the owner's iPad Pro M4 and iPad mini A17 Pro
