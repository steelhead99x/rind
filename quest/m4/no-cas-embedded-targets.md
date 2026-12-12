# [S] Support targets without atomic compare-and-swap (thumbv6m, riscv32i)

## Goal

`rind` compiles cleanly on 32-bit targets lacking atomic compare-and-swap (`thumbv6m-none-eabi` and `riscv32i-unknown-none-elf`), `PLATFORMS.md` documents their support, and `cross` plus `admin/ct-vartime` run their real rows.

Non-goals: adding a `critical-section` feature flag or alternative caching API (keep one zero-dependency API way).

## Plan

Implements the maintainer's 2026-12-05 decision on [kixel-ai/rind#1572](https://github.com/kixel-ai/rind/pull/1572#issuecomment-7446028759) to defer real `thumbv6m-none-eabi` and `riscv32i-unknown-none-elf` `ct-vartime` rows until `ReuseCache` builds without atomic CAS.

- `rind/src/low/generic/reuse_cache.rs` unconditionally uses `AtomicU8::fetch_max` / `compare_exchange` (coordinate the `cfg(target_has_atomic = ...)` gate cleanly with whichever atomic width is live on `main`).
- Add a `#[cfg(not(target_has_atomic = ...))]` zero-sized `ReuseCache<T>` implementation that recomputes on `get_or_build_now` and returns `None` on `get_or_build` (no new dependencies or Cargo features, matching `AGENTS.md`'s single-API rule).
- `admin/prove` quote-checks `reuse_cache.rs` against the hand model in `proofs/Rind/ReuseCache.lean`, so update the quote and, if the CAS path's behaviour changes, the model.
- Document `thumbv6m-none-eabi` and `riscv32i-unknown-none-elf` in `PLATFORMS.md`, add both to the `cross` check, and replace the forced-cfg stand-in rows in `admin/ct-vartime` with the real `thumbv6m-none-eabi` and `riscv32i-unknown-none-elf` rows.

## Closes

- [#1578](https://github.com/kixel-ai/rind/issues/1578)
