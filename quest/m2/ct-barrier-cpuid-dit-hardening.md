# [S] Harden low-level CT barriers, CPUID XCR0 checks, and Apple Silicon Linux DIT

## Goal

Unify `rind/src/low/ct.rs`'s `opaque_u32` and `rind/src/low/generic/hide.rs` into one shared inline-assembly value barrier (eliminating Xtensa's silent fallback to `core::hint::black_box`), move `VAES`/`VPCLMULQDQ` under `x86_64/cpuid.rs`'s XCR0 AVX-state check while sharing `AVX512_AES_GCM` and `desktop_zen5` with `rind-cpuid`, and emit the AArch64 `sb` speculation barrier after `msr DIT, #1` on every AArch64 core that supports `sb` (protecting Apple Silicon under Linux/Asahi as well as `target_vendor = "apple"`).

Non-goals: changing CPU dispatch thresholds or benchmarks, adding Linux `MIDR_EL1` core-model detection, or modifying `HaveSha3::check_fast`.

## Plan

Culprit PRs:
- [kixel-ai/rind#1822](https://github.com/kixel-ai/rind/pull/1822) omitted `target_arch = "xtensa"` from `low/ct.rs`'s `opaque_u32` `cfg_if!` even though `rind/src/lib.rs` enables `asm_experimental_arch` for Xtensa and `low/generic/hide.rs` uses inline `asm!` there.
- [kixel-ai/rind#2086](https://github.com/kixel-ai/rind/pull/2086) left `VAES` and `VPCLMULQDQ` outside `if xcr0 & 0b110 == 0b110` in `cpuid::decode` and duplicated `AVX512_AES_GCM` (missing `AES_GCM_BASE`) and `desktop_zen5` in `rind-cpuid/src/main.rs`.
- [kixel-ai/rind#766](https://github.com/kixel-ai/rind/pull/766) gated the AArch64 DIT `sb` barrier on `#[cfg(target_vendor = "apple")]`, leaving Apple Silicon running Linux (`target_vendor = "unknown"`) with no speculation barrier after `msr DIT, #1`.

Decided 2026-12-24 (maintainer, `/quest-plan`): ✅ emit `sb` after `msr DIT, #1` on every AArch64 core where `is_aarch64_feature_detected!("sb")` holds, keeping the `dsb nsh; isb sy` fallback on `target_vendor = "apple"` cores without `sb` (rejected: adding a Linux `MIDR_EL1` implementer `0x61` detector to restrict `sb` to Apple cores only).

Implementation steps:
1. **Unify `low::ct::opaque` and `low::generic::hide`**:
   - Share one `cfg` condition covering all targets with inline assembly (`x86`, `x86_64`, `arm`, `aarch64`, `riscv32`, `riscv64`, `loongarch64`, `s390x`, `xtensa`, `rind_asm_powerpc`, excluding `miri` and `kani`) so `ct::opaque_u32` and `generic::hide::hide` cannot drift apart and Xtensa never silently falls back to `core::hint::black_box`.
   - Verify `admin/esp32s3-poly1305` (and `quest.toml`'s `[tests.esp32s3-poly1305]` path list if the shared file moves) stays green.
2. **Fix `x86_64/cpuid.rs` XCR0 gating and deduplicate `rind-cpuid`**:
   - Move `set(bit(r.ecx7, 9), VAES)` and `set(bit(r.ecx7, 10), VPCLMULQDQ)` inside `if xcr0 & 0b110 == 0b110` in `rind/src/low/x86_64/cpuid.rs` (since all VEX/EVEX `vaes*`/`vpclmulqdq` instructions `#UD` when OS AVX state is disabled) and add a unit test in `cpuid.rs` verifying `VAES`/`VPCLMULQDQ` stay cleared when `xcr0 = 0b010`.
   - Export `AVX512_AES_GCM` (including `AES_GCM_BASE`) and `desktop_zen5(regs)` from `rind/src/low/x86_64/cpuid.rs` and consume them in both `rind/src/low/x86_64/cpu.rs` and `rind-cpuid/src/main.rs`.
3. **Broaden AArch64 DIT `sb` barrier beyond `target_vendor = "apple"`**:
   - Remove `#[cfg(target_vendor = "apple")]` from `const SB`, `detect()`'s `detected!("sb")` bit, `speculation_barrier()`, and the `if super::features() & super::SB != 0` branch in `dit::write()` in `rind/src/low/aarch64/cpu.rs`, keeping `#[cfg(target_vendor = "apple")]` only on the `else { dsb nsh; isb sy }` fallback for Apple cores without `sb`.
   - Update `docs/audit/overview.md` and `docs/platforms.md` to state that `sb` runs after `msr DIT, #1` on every AArch64 core reporting `sb` (including Apple Silicon on Linux), with `dsb nsh; isb sy` fallback on Apple cores without `sb`.
4. **Validation**:
   - Run `just ci`, `just check` on x86_64 and aarch64, and `sh/dispatch.sh task esp32s3-poly1305` on Linux x86_64.
   - Per `AGENTS.md`, run paired `nix run .#swole -- bench main` on a Neoverse-class Linux aarch64 host (`azure-arm`) covering QUIC header protection and short AEAD (both with and without a `Dit::hold()` guard) against `main` and `aws-lc-rs`, and record the deltas in the PR body. If adding `sb` on non-Apple cores regresses published rows materially (e.g., pushes a row past `AGENTS.md`'s budget or turns a win against `aws-lc-rs` into a loss), pause and raise a `Maintainer:` decision on narrowing the Linux barrier to Apple Silicon (`MIDR_EL1` implementer `0x61`) instead.
