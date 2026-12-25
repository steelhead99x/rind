# [S] Retire Rust SIMD intrinsic models and enforce asm-only low SIMD

## Goal

Every `low/{x86_64,aarch64}` SIMD-intrinsic Rust kernel has been replaced by assembly verified on Rind's Lean ISA foundations, `proofs/Rind/X86_64/Simd.lean`, and `proofs/Rind/X86_64/Argon2Simd.lean` are deleted along with their hardware intrinsic-vector runners, and `admin/structure` rejects any new `core::arch` SIMD vector types or intrinsics in `rind/src/low/{x86_64,aarch64,generic}` so LLVM stays out of the SIMD constant-time TCB and Aeneas never sees SIMD intrinsics again.

Non-goals: rewriting `high`/`mid` Rust APIs or `low::portable` in assembly (those stay in Rust + Aeneas, with trivial quote-checked dispatch shims tracked in [aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md)), or retiring non-SIMD raw-pointer `asm_call!` wrappers (tracked in [thin-rust-hand-models](/quest/m1/foundations/thin-rust-hand-models.md)).

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`):
- ✅ Replace all `low/{x86_64,aarch64}` SIMD-intrinsic Rust kernels with assembly verified on audited Lean ISA foundations (`Kraken`/`s2n-bignum` on x86_64, `ArmPilot`/Sail on aarch64) so `Simd.lean`, `Neon.lean`, `Argon2Simd.lean`, and every SIMD kernel hand-model delete from `NON_TRIVIAL_HAND_MODELS` and LLVM leaves their constant-time TCB (rejected: hot TLS/PQ primitives only; keeping Rust intrinsics with SymCrypt Lean intrinsic axioms; dropping).
- ✅ Narrow [thin-rust-hand-models](/quest/m1/foundations/thin-rust-hand-models.md) to non-SIMD Rust hand-models and drop the SymCrypt Lean intrinsic-axiom path so the two efforts do not duplicate work (rejected: keeping SymCrypt intrinsic axioms as an interim bridge).
- ✅ Prefer audited upstream assembly (`s2n-bignum`, `Vale`, `aws-lc`, `mlkem-native`) within `AGENTS.md`'s speed budget (3% then, 20% since [kixel-ai/rind#2601](https://github.com/kixel-ai/rind/pull/2601)), and write minimal new `global_asm!` / `.s` routines integrated with `admin/parse-asm`, `rind-asm`, `admin/prove bytes`, and `admin/apple-bytes` only for gaps (rejected: emitting all newly authored kernels from a VG-style Lean assembly generator).
- ✅ Run every child quest in parallel now and inherit `Kraken` / `ArmPilot` ISA grounding as [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md) and [armpilot-discharge-vg](/quest/m1/foundations/armpilot-discharge-vg.md) close (rejected: gating child quests on both ISA quests closing first). Bind every newly added assembly wrapper via `CallDesc` ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)) with `#check_spec_boundary` entry and output satisfiability witnesses ([abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md)) rather than authoring new bespoke `*Binding.lean` files or result-restating computing hand models.

No aarch64 intrinsic or model of one is left since [the last aarch64 slice](https://github.com/kixel-ai/rind/pull/2539), and [a later change](https://github.com/kixel-ai/rind/pull/2844) won back the speed it cost on Apple M5.

Once every child quest merges, this final PR:
- Confirms zero remaining imports of `Rind.X86_64.Simd`, and deletes it along with `proofs/Rind/X86_64/Avx512Vectors.lean` and the intrinsic vector testers (`admin/simd-vectors.rs`, `admin/avx512-vectors.rs`) and their `admin/prove` / `admin/spec-tests/check-core-models` / `admin/lean_foundations.py` / `proofs/README.md` entries.
- Deletes the SIMD `impl Zeroable for __m128i / __m256i / __m512i` impls in `rind/src/low/generic/zeroise.rs` once no Rust struct carries SIMD vector types.
- Extends `admin/structure` to fail if any non-test code under `rind/src/low/{x86_64,aarch64,generic}` imports or uses `core::arch` SIMD vector types or intrinsics (`__m128*`, `__m256*`, `__m512*`, `_mm*`, `uint*x*_t`, `poly*x*_t`, `v*q_*`, etc.), allowing only `asm!`/`global_asm!` and CPU feature/timer/prefetch helpers in `cpu.rs`.
- Verifies `just ci`, `admin/prove lean --changed`, and `admin/ledger check`.

## Related

- [Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust](/quest/m1/foundations/thin-rust-hand-models.md) - covers the remaining non-SIMD Rust hand-models
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - provides the audited x86_64 Lean ISA foundation
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - provides the audited AArch64 Lean ISA foundation
- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - tracks the remaining trivial Rust dispatch/borrow shims
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - supplies `CallDesc` so new assembly wrappers avoid bespoke `*Binding.lean` files
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - enforces entry and output satisfiability witnesses on every assembly binding
