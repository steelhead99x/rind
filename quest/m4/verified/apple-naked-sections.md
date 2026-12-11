# [M] Give alignment-blocked proven naked routines their own Apple Mach-O sections

## Goal

Give every alignment-blocked proven naked routine in `admin/apple-bytes`'s `UNCHECKED` list its own Apple Mach-O section (matching Linux entry alignment where bytes otherwise agree), verify each under `admin/apple-bytes check` across link layouts, and drop `LinuxBuild` hypotheses and `os = "linux"` restrictions in `benchmarks/verified.toml` on every routine that passes.

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ lift every layout-only `UNCHECKED` routine using the Mach-O section mechanism from PR [#1643](https://github.com/kixel-ai/rind/pull/1643) (rejected: closing because most `os = "linux"` rows are Intel macOS).

- PR [#1643](https://github.com/kixel-ai/rind/pull/1643) gave aarch64 ChaCha20-Poly1305 its own Mach-O section (`#[cfg_attr(target_vendor = "apple", unsafe(link_section = "__TEXT,__text_<name>"))]`, section name at most 16 bytes) and taught `admin/apple-bytes` to treat a single-function section's alignment as the entry's.
- Classify all 27 `UNCHECKED` entries in `admin/apple-bytes` first rather than assuming all are layout-only:
  - **10 x86_64 routines blocking 19 `os = "linux"` rows in `benchmarks/verified.toml`**: `sha256_block_data_order_avx2`, `sha512_block_data_order_avx`, `sha512_block_data_order_avx2`, `ecp_nistz256_point_add_affine{,x}` (note `.apple.s` omits entry `.align 32`), and Vale AES-GCM (`compute_iv_stdcall`, `gcm{128,256}_{en,de}crypt_opt`).
  - **2 liftable/checkable aarch64 routines**: `bn_mul_mont` (`.apple.s` omits Linux's `.align 5`; lifting it retires `proofs/Rind/Aarch64/LinuxBuild.lean`) and `vg_sha256_compress_sha2` (`admin/apple-bytes:674`; check whether its difference is alignment-only or a non-padding VG difference).
  - **14 other x86_64 routines**: `aes_hw_{cbc,ctr}` (`X86_64/AesModesLow.lean` `LinuxBuild`), `bn_*_mont` (7 routines), `aes_gcm_*_vaes_avx2` (2), `seal_{avx2,sse}` (2), and `chacha20_ctr32_ssse3_4x` (used with `LinuxBuild` in `X86_64/ChaCha20Cipher.lean`, `X86_64/ChaCha20Poly1305Separate.lean`, and documented at `X86_64/Axioms.lean:131`; note `chacha20.rs` also splits `ZERO`/`ROT16` rodata statics on Apple, so keep it unchanged unless its rodata layout also matches cleanly).
  - **Out of scope / permanently Linux-only (1 aarch64 routine)**: `sha512_block_data_order_nohw` (not compiled on Apple silicon, which enables SHA-512 at compile time; its 5 aarch64 `os = "linux"` rows stay), plus any routine found to have non-padding byte or relocation differences.
- Validate exact bytes, entry alignment, and relocations under `admin/apple-bytes check` (and `admin/prove bytes` + `admin/prove lean`) before removing any `LinuxBuild` premise or `os = "linux"` predicate. Retire `proofs/Rind/X86_64/LinuxBuild.lean` if every x86_64 `LinuxBuild` user (`AesModesLow.lean`, `ChaCha20Cipher.lean`, `ChaCha20Poly1305Separate.lean`) is lifted; otherwise keep it only for remaining unlifted routines. Introduce a shared macro for the `link_section` attribute only if it cleanly deduplicates routines that pass verification.

## Closes

- [#1654](https://github.com/kixel-ai/rind/issues/1654)
