# [XS] Document and lint riscv32i, the no-compare-and-swap target without a multiplier

## Goal

`PLATFORMS.md` and `just bare-metal` name `riscv32i-unknown-none-elf` beside `riscv32imc-unknown-none-elf`, so both 32-bit targets without atomic compare-and-swap that [kixel-ai/rind#1578](https://github.com/kixel-ai/rind/issues/1578) asks for (`thumbv6m-none-eabi` and `riscv32i-unknown-none-elf`) are documented, linted, and scanned.

Non-goals: adding a `critical-section` feature flag or alternative caching API (keep one zero-dependency API way).

## Plan

This fork already did most of what #1578 asks:

- rind builds on targets without compare-and-swap: `ReuseCache` recomputes there (`rind/src/low/generic/reuse_cache_without_cas.rs`, [steelhead99x/rind#154](https://github.com/steelhead99x/rind/pull/154)), and the opt-in `no-cas-ecdsa-cache` keeps ECDSA's tables with word loads and stores ([steelhead99x/rind#338](https://github.com/steelhead99x/rind/pull/338)).
- `PLATFORMS.md` documents `thumbv6m-none-eabi` and `riscv32imc-unknown-none-elf`, and `sh/bare-metal.sh` lints both in debug and release.
- `admin/ct-vartime` already scans the real triples: its `thumbv6m-none-eabi+mul16` and `riscv32i-unknown-none-elf+mul16` rows build each target as itself, with the 16-bit-half Poly1305 that `rind/build.rs` picks for it, not a forced cfg on another target.
- `cargo build -p rind --lib --target riscv32i-unknown-none-elf` builds (checked 2026-12-06 in the `ct-vartime` shell).

What is left: add `riscv32i-unknown-none-elf` to the default dev shell's Rust targets in `flake.nix` (today only the `ct-vartime` shell has it, so `just bare-metal` would fail), to `sh/bare-metal.sh`'s target list and to `PLATFORMS.md`'s list of targets without compare-and-swap, beside `riscv32imc`, and check that `sh/bare-metal-test.sh` still passes.

## Closes

- [#1578](https://github.com/kixel-ai/rind/issues/1578)

## Related

- [Replace ct-vartime's RISC-V bit-op heuristic with load-based taint analysis](/quest/m3/ct-vartime-riscv-taint.md) - sibling post-[kixel-ai/rind#1572](https://github.com/kixel-ai/rind/pull/1572) embedded follow-up
