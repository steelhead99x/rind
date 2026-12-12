# Binary-level ELF lifting proves zeroization and critical Rust code in RindIsa

## Goal

`admin/prove` lifts compiled release ELF bytes of secret-handling Rust routines on x86_64 and aarch64 into `RindIsa`, proving through full compiler-generated `core::ptr::drop_in_place::<T>` drop glue that every secret key zeroes all `size_of::<T>()` bytes on every exit path (closing Charon/Aeneas's "drops are ignored" TCB hole), and validating post-LLVM binary constant-time and functional refinement against independent Lean contracts on a core set of security-critical pure-Rust functions.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ share one automated symbolic ELF-to-`RindIsa` lifter across drop-glue zeroization proofs and post-LLVM binary constant-time / translation validation, calibrating on small core sets first so proofs survive `rustc`/LLVM upgrades without hand-maintained per-instruction scripts (rejected: proving all `zeroing.rs` key types in a single XL quest before calibration; freezing wipe helpers in naked `asm!` alone; a Charon source-level taint pass, previously rejected on 2026-11-18 in `/quest/m2/verified/README.md`; dropping).

- Always target `core::ptr::drop_in_place::<T>` (the concrete drop glue executing both user `Drop::drop` and all compiler-generated field destructors), not `<T as Drop>::drop` alone, because types such as `ed25519::KeyPair`, `aead::Key`, and `kem::DecapsulationKey` split whole-value wiping across field drops.
- Keep the ELF-to-`RindIsa` lifter and symbolic/`bv_decide` checker automated so routine `rustc` bumps re-check without manual proof rewrites, failing loudly only on unwiped bytes, LLVM-inserted secret branches, semantic divergence, or newly emitted unmodeled instructions.
- If `rind-fips` is ever revived from `archive/fips` ([retire-fips](/quest/m0/slim-down/retire-fips.md)), its service-epilogue stack-frame wiping can reuse the same lifter and zeroization postcondition checker.
