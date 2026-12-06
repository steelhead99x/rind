# [XS] AVX-512 AES-GCM dispatch requires BMI2 and ABI inventory scans doc-commented routines

## Goal

`HaveAvx512ForAesGcm::check()` requires `BMI2` (matching the live `aes_gcm_vaes` kernels' `bzhiq` instruction), and `rind/src/low/abi.rs`'s `routines()` scanner parses `routine!` invocations preceded by doc comments or attributes so all four x86_64 ChaCha20-Poly1305 routines are inventoried.

Non-goals: rewriting `rind/src/low/abi.rs` on `syn` or changing `VG_AES_GCM` dispatch (which does not use `BMI2`).

## Plan

- **AVX-512 AES-GCM `BMI2` guard ([#1504](https://github.com/kixel-ai/rind/issues/1504)):**
  - `rind/src/low/x86_64/cpu.rs:176-181` (`HaveAvx512ForAesGcm::check`) checks `AES_GCM_BASE | AVX512F | AVX512BW | AVX512VL | VPCLMULQDQ | VAES` without `BMI2`, while both live structured update kernels (`rind/src/low/x86_64/aes_gcm_vaes/aes_gcm_enc_update_vaes_avx512.linux.s:324,329` and `aes_gcm_dec_update_vaes_avx512.linux.s:244,249`, landed in [kixel-ai/rind#1310](https://github.com/kixel-ai/rind/pull/1310)) execute `bzhiq` (BMI2).
  - Define one shared feature-mask constant including `BMI2` for `HaveAvx512ForAesGcm::check()` (and keep `vg_anywhere()`'s `VG_AES_GCM` without `BMI2`), and add a focused unit test in `cpu.rs` verifying `HaveAvx512ForAesGcm` rejects a CPU mask missing `BMI2`. Update any affected Lean quote or proof key if `cpu.rs` touches one.
- **ABI inventory `routine!` scanner ([#1505](https://github.com/kixel-ai/rind/issues/1505)):**
  - Culprit PR: [kixel-ai/rind#1306](https://github.com/kixel-ai/rind/pull/1306) added leading `///` doc comments inside the four `routine!` calls in `rind/src/low/x86_64/chacha20poly1305.rs:207-260` (`seal_avx2`, `open_avx2`, `seal_sse`, `open_sse`), which `rind/src/low/abi.rs:1136-1163` silently drops because `ident(...)` stops at `///`.
  - Skip leading whitespace, `//` line comments, and `#[...]` attributes inside `routine!(` before parsing `fn <name>` (or `<name>`), and add unit tests confirming all four ChaCha20-Poly1305 routines appear in the inventory and that a negative fixture without an `asm_call!` fails the check.

## Closes

- [#1504](https://github.com/kixel-ai/rind/issues/1504)
- [#1505](https://github.com/kixel-ai/rind/issues/1505)
