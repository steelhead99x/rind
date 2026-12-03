# [S] Windows rind unit tests link cleanly without Embassy symbol errors

## Goal

`cargo nextest run --locked -p rind --lib --cargo-profile test-fast` links and passes on `x86_64-pc-windows-msvc` without unresolved Embassy or `critical-section` symbols, while preserving Matter PASE differential coverage against `rs-matter`.

Non-goal: changing `rind`'s production dependencies or feature set.

## Plan

Caused by [kixel-ai/rind#1264](https://github.com/kixel-ai/rind/pull/1264), which added `rs-matter-sc`, `rs-matter-crypto`, `rs-matter-utils`, and `embassy-time-queue-utils` under `[target.'cfg(not(any(miri, target_family = "wasm")))'.dev-dependencies]` in `rind/Cargo.toml` for `high::spake2plus::tests::matches_rs_matter`. On `x86_64-pc-windows-msvc` (Rust 1.100.1), MSVC fails to link `rind`'s unit-test binary with `LNK1120` on `_embassy_time_now`, `_embassy_time_schedule_wake`, `_critical_section_1_0_acquire`, and `_critical_section_1_0_release`, blocking Windows `just check` on every PR.

Decided 2026-12-02 (maintainer, `/quest-import`, settling [kixel-ai/rind#1425](https://github.com/kixel-ai/rind/issues/1425)): ✅ move `matches_rs_matter` into its own integration test target with Windows host linkage so `rind --lib` links cleanly on MSVC while preserving `rs-matter` interop coverage (rejected: fixing Windows host linkage inside `rind --lib`, which keeps 11 `rs-matter`/`embassy` crates linked into every unit test binary; dropping `rs-matter-*` dev-deps and relying only on `matter-crypto` and `connectedhomeip`).

- Move `matches_rs_matter` from `rind/src/high/spake2plus.rs` into its own integration test file under `rind/tests/` (and register it in `admin/test-scope` if `rind/tests/` inventory requires it) so `rind --lib` never links `rs-matter-sc` or Embassy symbols.
- Inspect the locked `embassy-time` / `critical-section` feature graph on `x86_64-pc-windows-msvc` and select one minimal host time driver and `critical-section` provider (e.g. `std` implementation) scoped strictly to dev-dependencies, without turning on all `rs-matter` defaults or changing production features.
- Verify on Windows (`x86_64-pc-windows-msvc`) that both an ordinary unit test (`cargo nextest run --locked -p rind --lib --cargo-profile test-fast -E 'test(=high::hmac::tests::secret_key_and_message)'`) and the moved `rs-matter` integration test link and pass, and confirm `just ci` on Linux stays green.

## Hosts

- windows - verify the MSVC link fix directly on `x86_64-pc-windows-msvc`

## Closes

- [#1425](https://github.com/kixel-ai/rind/issues/1425)
