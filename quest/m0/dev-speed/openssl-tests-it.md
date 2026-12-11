# [S] Merge rind-openssl's ec, pq, and provider tests into tests/it

## Goal

`rind-openssl/tests/ec.rs`, `pq.rs`, and `provider.rs` become modules of one `rind-openssl/tests/it/main.rs` binary, as CONTRIBUTING.md's integration test layout asks, with the same tests by module path. `key_params.rs` (which initializes OpenSSL's process-wide secure heap) and `ctgrind.rs` keep their own binaries.

## Plan

- Found in [kixel-ai/rind#1765](https://github.com/kixel-ai/rind/pull/1765): each file adds inherent methods to `tests/common`'s `Context` with clashing names and signatures (`generate`, `sign`, `verify`, `derive`), which do not compile together. Turn each file's `impl Context` block into a module-local extension trait, so call sites stay unchanged.
- Qualify the self-exec `--exact documented_config_loads_rind` in `provider.rs` with its module path. Update `.github/workflows/openssl-libraries.yml`'s `--test provider --test pq`, TESTING.md's `tests/ec.rs`, and `rind-openssl/README.md`'s and `ec.rs`'s `--test ec` benchmark commands.
- Diff `cargo nextest list -p rind-openssl` before and after.
