# [M] Reduce ML-KEM debug stack usage in encaps_mitigated and mlkem768_vg

## Goal

Eliminate the redundant debug-only stack copies in `EncapKey::encaps_mitigated` (removing the dead fallback `Decoded` clone/temporary `EncapKey`) and `mlkem768_vg` (`Scratch` initialization on aarch64 and x86_64) while preserving zero-allocation release throughput, constant-time checks, and all Lean/Aeneas/VG proofs.

## Plan

Settled 2026-12-17 (maintainer, `/quest-import`): ✅ eliminate redundant debug-mode (`opt-level = 0`) stack copies in both `EncapKey::encaps_mitigated` and `mlkem768_vg` with zero heap allocation (rejected: closing in favor of a downstream Cargo dev-profile override alone, or cleaning up `encaps_mitigated` without touching `mlkem768_vg`).

1. `EncapKey::encaps_mitigated` (`rind/src/mid/mlkem.rs`): remove the dead `Self::new(self.bytes.clone(), decoded.clone()).encaps_rind(&decoded, m)` on the `2^-261` fallback path (`encaps_rind` only needs the 32-byte `H(ek)`; when `self.hashed` is false—as for a VG-parsed key—hash `&self.bytes` directly into a `[u8; 32]` instead of cloning `self.bytes` and `Box<Decoded>`, which reserves ~12.3 KiB for ML-KEM-768 and ~20.5 KiB for ML-KEM-1024 on every call at `opt-level = 0`) and trim redundant by-value temporaries where Aeneas-clean. Update and simplify `encaps_mitigated_fips` in `proofs/Rind/X86_64/MlKemKem.lean` (which `admin/prove` mirrors to `Aarch64` and `Portable`, dropping the dead `decoded_clone` and `encap_key_new_spec` steps) and keep `proofs/Rind/{X86_64,Aarch64}/Axioms.lean` witnesses pinned.
2. `mlkem768_vg` (`rind/src/low/aarch64/mlkem768_vg.rs` and `rind/src/low/x86_64/mlkem768_vg.rs`): eliminate the 2×32 KiB stack slot + `memcpy` caused by `Scratch(MaybeUninit::uninit())` / `Scratch::new()` at `opt-level = 0` (making `encaps_with` 67.6 KiB instead of ~35 KiB, and similarly affecting `encaps`/`keygen`/`decaps` on `x86_64`) without heap-allocating (preserving VG's 32 KiB 64-byte-aligned stack scratch ABI and zero-allocation release throughput). Verify via debug and release disassembly that `rustc` at `opt-level = 0` no longer materializes a second 32 KiB copy. Update the quote-checked Rust snippets in `proofs/Rind/{Aarch64,X86_64}/VgMlKem.lean` (checked by `admin/prove`, updating `admin/prove`'s `check_quote` item list if `Scratch` helpers change) and `admin/vg-bridges` if the scratch binding changes, and keep BINSEC constant-time tests (`ct_binsec_mlkem768_vg*`) passing.
3. Verification: compare matched debug (`opt-level = 0`) and release builds on the same features and targets (`aarch64` and `x86_64`), confirming reduced peak nested debug stack frames (not just `encaps_with`/`encaps_mitigated` SP deltas), zero heap allocations, no release throughput regression via paired `swole` (`mlkem`), passing `just ci`, `admin/vg-bridges`, BINSEC CT checks, and `admin/prove lean --changed` for the touched ML-KEM families. Downstream context: re-measure the pinned MoQ handshake (https://github.com/moq-dev/moq/issues/12208) on a real Windows target once a `rind` release includes this fix.

## Closes

- https://github.com/kixel-ai/rind/issues/2202

## Related

- [Extract rind/src/low into a single internal rind-low crate](/quest/m4/extract-rind-low.md) - moves `rind/src/low/` and edits `VgMlKem.lean` / `MlKem/AssemblyExternal.lean` (deferred to `m4`; draft PR [#2125](https://github.com/kixel-ai/rind/pull/2125) closed)
