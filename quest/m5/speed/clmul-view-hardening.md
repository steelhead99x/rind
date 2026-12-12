# [S] Make the PCLMULQDQ powers view prove its CPU features by type

## Goal

`ghash::Clmul` (`rind/src/low/x86_64/ghash.rs`) can be built only from a table whose construction proved PCLMULQDQ and SSSE3, so the unsafe calls in `Ghash::add`, `add_lengths`, and `aes_gcm::cipher` rest on types rather than on every `pub(crate)` caller wrapping the right array. `VaesKernel::powers()` keeps no dead AVX2 arm.

Non-goals: changing the table layout or any key-setup or seal/open speed.

## Plan

Found in [kixel-ai/rind#1774](https://github.com/kixel-ai/rind/pull/1774)'s review: `Clmul` has a `pub(crate)` field and is built at five call sites as `Clmul(vaes.low_powers())`, and `GhashTableAvx512::new` no longer takes `HaveAesHardware`, so on the VAES tiers PCLMULQDQ and SSSE3 follow only from `AES_GCM_BASE` (`rind/src/low/x86_64/cpu.rs`) with no compile-time check. Since that PR, `VaesKernel::powers()` has AVX-512 callers only, yet keeps an AVX2 arm, its Lean model case, and the `assert_eq!(powers.len(), 16)` in `GhashTableAvx512::powers`.

Implementation:
- Make `Clmul`'s field private; have `ClmulTable::clmul` and `VaesKernel::low_powers` return `Clmul` directly, dropping the `Clmul(vaes.low_powers())` wrappers.
- Add a const assertion that `AVX512_AES_GCM` and the VAES-AVX2 mask include `PCLMULQDQ | SSSE3`, as `vg_anywhere`'s is checked.
- Make `VaesKernel::powers()` AVX-512 only (`&[__m128i; 16]`), deleting its AVX2 arm, model case, and the runtime assert.
- Update the extracted-code proofs that unfold `cipher`, `Ghash::add`, and `VaesKernel` (`proofs/Rind/X86_64/{AesGcm*,Vaes*,GhashAvx512}.lean`), run `admin/prove lean` and `quotes`, and the GCM nextest filter on a VAES AVX2 and an AVX-512 host.
