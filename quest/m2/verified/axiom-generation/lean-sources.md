# [M] Generate or verify remaining Lean assembly CallDesc bindings

## Goal

Check the Rust operands, layouts, alignment, and results for the remaining assembly bindings against their source and Lean execution theorems using ~5-line `CallDesc` descriptors from [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md) (with `#check_spec_boundary` entry and output satisfiability witnesses per [abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md)) rather than authoring new bespoke `*Binding.lean` files. [The ABI quest](/quest/m1/foundations/unify-ffi-axioms.md) owns replacing routine axioms with shared ABI rules; this quest finishes mechanical `admin/assembly-wrapper-bindings` checking for the four families still waiting on `simd-to-asm`.

## Plan

- Decided 2026-12-20 (maintainer, /quest-run): Close the empty claim PR #2348 and record the real M1 prerequisites. Do not hold an empty draft or write GHASH/vpaes contracts against hand-models now.
- Decided 2026-12-17 (afk, /quest-afk): Preserve the generation work for the hand-written bindings after their conversion to ABI theorems. Never recreate retired routine axioms or their ledger groups.
- Amended 2026-12-22 (maintainer, `/quest-plan` `✓` audit): emit/verify ~5-line `CallDesc` descriptors via `admin/assembly-wrapper-bindings` (rather than bespoke `*Binding.lean` files) once [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md) lands.
- Check/emit the AArch64 eight-way AES-192-GCM `CallDesc` bindings from `enc_correct` and `dec_correct` (passing blocks in place and count × 128 as length in bits).
- Check/emit the x86_64 VAES CBC decryption and VAES update `CallDesc` bindings, keeping existing wrapper theorem names and making `admin/prove lean` reject drift.
- Replace the manual x86_64 linkage entries for SSSE3 GHASH and vpaes with checked `CallDesc` descriptors covering the GHASH table, block count, accumulator, and vpaes key setup, block, CTR, and CBC calls (including in-place aliases and direction flag).

## Waiting

- quest: x86_64 VAES CBC, VAES GCM update and SSSE3 GHASH bindings wait on `/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md` retiring `proofs/Rind/X86_64/AesGcmModel.lean` (which holds `gcm_ghash_ssse3` and `VaesKernel.update`), `/quest/m1/foundations/unify-ffi-axioms.md` moving `VaesUpdate.lean` off raw axioms, and `/quest/m1/foundations/generic-abi-descriptor.md` landing `CallDesc`.

## Related

- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - supplies `CallDesc` and `admin/assembly-wrapper-bindings` checking
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - enforces entry and output satisfiability witnesses
