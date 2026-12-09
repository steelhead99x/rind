# [M] Binary ELF drop_in_place zeroization proofs cover every secret key type

## Goal

Every secret key type checked dynamically by `rind/tests/zeroing.rs` has its release ELF `core::ptr::drop_in_place::<T>` drop glue (including enum-branch cipher release and lazy-key heap wiping in `aead::Key` and heap-scratch wiping before `dealloc` in types such as `kem::DecapsulationKey`) lifted into `RindIsa` and proven to zero every byte in `[self .. self + size_of::<T>()]` (and every freed secret heap allocation before `dealloc`) on x86_64 and aarch64, with an automated check ensuring no secret key type in `rind/tests/zeroing.rs` is omitted from `admin/prove`.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ expand the calibrated automated ELF `core::ptr::drop_in_place::<T>` zeroization checker to every secret key type in `rind/tests/zeroing.rs` as a follow-up once the four-type calibration validates LLVM patterns and CI cost (rejected: bundling every key type into the initial calibration quest; dropping).

- **Extend lifter for enum branches, `dealloc`, and remaining LLVM patterns:** Extend the ELF-to-`RindIsa` lifter from `/quest/m4/verified/elf-lifting/drop-zeroing-calibration.md` to handle:
  1. Enum discriminant switches and direct calls (for example `aead::Key` -> `Inner::drop` -> `Inner::release`, where `Inner` is a `#[repr(u8)]` enum matching its two concrete variants and making statically resolved calls to `Cipher::release` -> `AesGcm::release` -> `GhashTable::release` -> `LazyVgKey::wipe`). Add bounded indirect-call resolution only if a covered drop ELF actually emits an indirect call instruction.
  2. Heap-scratch deallocation boundaries (such as `aead::Key`'s `LazyVgKey::wipe` and `kem::DecapsulationKey` -> `DecapKey::free_decoded`, modeling `dealloc` as an external contract whose precondition requires the freed `[ptr .. ptr + size]` buffer to be zeroed before calling `__rust_dealloc`).
  3. Unrolled vector zeroing loops and remaining drop shapes emitted across RSA, ECDSA, P-256/P-384/P-521, ML-DSA, SLH-DSA, HPKE, OPRF, VRF, FROST, SPAKE2+, OPAQUE, and HKDF keys, cosimulating any added instructions in `admin/prove vg`.
- **Shared manifest with `rind/tests/zeroing.rs`:** Drive the target list from one shared manifest or check `rind/tests/zeroing.rs` against the `admin/prove` drop-proof manifest so adding a new secret key type to `zeroing.rs` fails CI unless its binary `drop_in_place::<T>` zeroization proof is also registered.
- **Update TCB ledger:** Update `proofs/README.md` to note that `drop_in_place::<T>` zeroization of every secret key type is machine-checked on release ELF binaries on x86_64 and aarch64 rather than trusted to dynamic tests alone. Leave `rind-fips` service-epilogue stack wiping as a follow-up once `m5/fips` unparks.

## Required

- [Automated ELF drop_in_place zeroization proofs calibrated on four core key types](/quest/m4/verified/elf-lifting/drop-zeroing-calibration.md) - provides the automated ELF-to-`RindIsa` lifter and symbolic zeroization tactic
