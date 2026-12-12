# [L] Extract rind tests and heavy differential oracles into unpublished crates

## Goal

Move `rind`'s remaining dev-dependencies and differential/integration test suites out of `rind` into unpublished workspace crates (`rind-tests` for fast core/vector/property tests and `rind-oracles` for heavy transitive differential oracles like `hpke-rs`, `fips205`/`slh-dsa`, and duplicated `libcrux-*`), and gate `asm_call!` ABI trampoline expansion behind `--cfg rind_abi_check` (independent of `cfg(test)` so it propagates across crates), eliminating the `rind --lib --test` second compile overhead on everyday edits.

Non-goals: dropping any test vector, differential oracle, or ABI check; changing `rind`'s public API; publishing `rind-tests` or `rind-oracles` to crates.io.

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan`): ✅ move tests and 60+ dev-dependencies out of `rind` into unpublished `rind-tests` and `rind-oracles` crates (isolating heavy oracles `rs-matter-sc`, `akd_core`, `hpke-rs`, and duplicated `libcrux-*` in `rind-oracles`, compiled only when their covered primitive families change or in nightly/full CI), and gate `asm_call!` ABI trampolines behind `--cfg rind_abi_check` (rejected: replacing live `rs-matter-sc`/`akd_core` oracles with golden vectors; keeping all 60+ dev-deps in one `rind-tests` crate).

Measured baseline (2026-12-10):
- `rind --lib` (`clippy-driver`, `opt=1`): 5.62s wall, 13.02s CPU, 1.10 GiB peak RSS.
- `rind --lib --test` (`clippy-driver`, `opt=1`): **18.29s wall, 61.08s CPU, 2.51 GiB peak RSS** (4.7x CPU, 2.3x RAM of `--lib`).
- `rind/Cargo.toml` `[dev-dependencies]` drag in `rs-matter-sc` -> `rs-matter-transport` -> `domain` (DNS, 15.4 MiB) -> `jiff` (11.5 MiB), `akd_core` -> `protobuf`/`protobuf-parse`/`protobuf-codegen` (32.3 MiB), `hpke-rs` -> `k256`, and 2-3 duplicate copies of every `libcrux-*` and `p256`/`p384`/`p521` crate (684 workspace packages total, 918 MiB `target/test-fast` for `-p rind`).
- Under `#[cfg(test)]`, `asm_call!` expands 170 assembly calls through `low::abi::call!` (1,565 LOC), driving a 3x jump in `macro_expand_crate`, `type_check_crate`, and `MIR_borrow_checking`.

Implementation guidance:
1. **Create unpublished `rind-tests/` and `rind-oracles/` workspace members (`publish = false`):**
   - `rind-tests`: holds `rind`'s integration tests (`wycheproof`, `aws_lc`, `cctv`, `cpu`, `debug`, `heap_scratch`, `zeroing`, and core differential checks against `aws-lc-rs` and lightweight RustCrypto crates), keeping `rind/tests/it/`'s single binary and the `#[global_allocator]` binaries separate, as CONTRIBUTING.md says.
   - `rind-oracles`: holds the heavy differential tests that remain after [remove-niche-protocols](/quest/m0/slim-down/remove-niche-protocols.md) deletes `spake2plus`, `vrf`, `oprf`/`opaque`, `frost`, and `blind_rsa` (`hpke` vs `hpke-rs`, `xwing` vs `libcrux-kem`/`x-wing`, `slh-dsa` vs `fips205`/`slh-dsa`, and `libcrux-*` curves; re-measure the baseline after `remove-niche-protocols` lands).
   - Leave `rind`'s own `[dev-dependencies]` minimal (only what true private-item unit tests need, ideally zero heavy crates; migrate public-API `#[cfg(test)]` tests out of `rind/src/` into `rind-tests`/`rind-oracles`).
2. **Gate `asm_call!` ABI trampolines on `cfg(rind_abi_check)` alone (not `cfg(all(test, rind_abi_check))`):**
   - Change `rind/src/low/mod.rs` (and later `rind-low`) so `asm_call!` and `low::abi` compile under `#[cfg(rind_abi_check)]` (registered in `check-cfg`), so `RUSTFLAGS='--cfg rind_abi_check'` reaches every crate in the dependency graph even after tests move to `rind-tests` and `low` moves to `rind-low`.
   - Run `RUSTFLAGS='--cfg rind_abi_check' cargo nextest run -p rind -p rind-tests --tests --target-dir target/abi-check` automatically in `sh/dispatch.sh` whenever `rind/src/low/(x86_64|aarch64|arm)/`, `rind/src/low/abi*`, or `rind-low/` changes, and in nightly `check.yml` / `build.yml` (using a dedicated `--target-dir target/abi-check` so `RUSTFLAGS` changes never dirty the main `target/` directory).
3. **Preserve scoped `just check` coverage, derive `rind-oracles` triggers, and update all `rind/tests` references:**
   - Extend `admin/test-scope` (`args`, `check`, and `[tests.BINARY]` discovery) and `sh/dispatch.sh`'s scoped `rs` run so family-scoped `just check` runs `-p rind` AND `-p rind-tests` with the same family filter (so editing `rind/src/mid/aes_gcm.rs` still runs `wycheproof` and `crosschecks` for `aes` locally rather than waiting for the merge queue).
   - Do not maintain a separate hand-written family list for `rind-oracles`: derive `rind-oracles`'s trigger set in `sh/select.sh` directly from `admin/test-scope.toml`'s families for the tests moved into `rind-oracles` (covering `hpke`'s `aes`/`chacha`/`hash`/`sha3`/`p384`/`p521`, `xwing`, `slh-dsa`, and `libcrux-*` curves), plus `rind-oracles/` edits and `--all`.
   - Grep the entire repository for `rind/tests` and `-p rind --test` and update every caller and `#[path]` include (including `fuzz/fuzzer/oracle.rs`, `rind-rustls/tests/hkdf.rs`, `sh/dispatch.sh:537`'s `--features zeroize --test zeroing`, `AGENTS.md`, `admin/testing`, `sh/miri.sh`, `sh/wasm.sh`, `sh/portable.sh`, and `admin/ctgrind`).
4. **Validation:** verify identical test coverage across `rind` + `rind-tests` + `rind-oracles`, verify `--cfg rind_abi_check` exercises the ABI trampoline for calls originating in `rind-tests`, run `just check` and `just ci`, and record before/after `rind --lib --test` CPU, wall time, peak RSS, and `target/test-fast` size in the PR body.

## Required

- [Remove the six unused niche protocols and dead group internals from rind](/quest/m0/slim-down/remove-niche-protocols.md) - deletes the six unused protocol oracles (`rs-matter-sc`, `akd_core`, `voprf`, `opaque-ke`, `frost-*`, `blind-rsa-signatures`) first so this quest does not move code about to be removed

## Related

- [Extract rind/src/low into a single internal rind-low crate](/quest/m0/dev-speed/extract-rind-low.md) - next step isolating `low` compilation from `mid`/`high` edits
