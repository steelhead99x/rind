# [M] ML-KEM's portable NTT wins back the speed counted loops cost

## Goal

Since [kixel-ai/rind#1575](https://github.com/kixel-ai/rind/pull/1575) landed its counted-loop portable NTT, the portable forward and inverse NTT in `rind/src/low/generic/mlkem_poly.rs` run at least as fast as the pre-`#1575` zipped loops while keeping the Lean proof and constant-time checks. Reaching parity (`<= 1.00x`) with aws-lc-rs on non-AVX2 x86_64 ML-KEM-512 decapsulation is a stretch goal (the pre-`#1575` zipped baseline measured 1.09x aws-lc-rs).

Non-goals: changing AVX2, aarch64, or verified-garbage ML-KEM paths.

## Plan

Follow-up from [kixel-ai/rind#1575](https://github.com/kixel-ai/rind/pull/1575) (which proved ML-KEM's portable arithmetic and deleted its quest, `mlkem-portable.md`), where the maintainer accepted a 5.5 to 6.9% decapsulation slowdown (up to 3% encapsulation, pushing non-AVX2 x86_64 ML-KEM-512 decapsulation from 1.09x to 1.17x aws-lc-rs) from replacing zipped/chunked loops with Aeneas-translatable counted loops to earn the `✓`. This quest owns any hand-model fallback for the NTT loops (superseding `mlkem-portable.md`'s earlier hand-model note).

Planned with the maintainer on 2026-12-06 (`/quest-import`): ✅ try Aeneas-translatable counted-loop restructurings first, and allow falling back to the zipped loops under a quote-checked hand model if counted loops cannot match the pre-`#1575` zipped speed (rejected: restricting to Aeneas-translatable loops only; accepting the 6% slowdown permanently).

- Benchmark baselines on the same host with `--cfg rind_cpu_disable` and `RIND_CPU_DISABLE_avx2=1` (and on the portable backend), comparing against both `#1575`'s counted loops and the prior zipped revision across ML-KEM-512, -768, and -1024.
- First try Aeneas-translatable restructurings of `ntt` and `inv_ntt` (for example, unrolling by layer or fixed-size array indexing that LLVM proves in bounds without bounds-check overhead), verifying emitted assembly with `cargo asm` / disassembly, re-proving in Lean over the Aeneas translation, and checking constant time (`admin/ctgrind`).
- Only if translatable counted-loop variants cannot recover the speed gap: restore the faster zipped/chunked loops in `rind/src/low/generic/mlkem_poly.rs`, prove a quote-checked hand model of them in `proofs/` (checked by `admin/prove`'s `check_quote`), record the hand model in `proofs/README.md`, `benchmarks/verified.toml`, `UPSTREAM.md`, and [aeneas-fn-pointers](/quest/m4/verified/aeneas-fn-pointers.md) (referencing `AeneasVerif/aeneas#1053`), and re-run `admin/prove lean` and `admin/ctgrind`.

## Closes

- [#1620](https://github.com/kixel-ai/rind/issues/1620)
