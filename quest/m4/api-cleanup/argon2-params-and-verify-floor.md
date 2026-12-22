# [S] Replace positional argon2::Params::new and enforce 16-byte minimum in argon2::Secret::verify

## Goal

`rind::argon2::Secret::verify` refuses stored derived keys shorter than 16 bytes with `Error::WrongLength` (while `derive` keeps RFC 9106's 4-byte floor for general key derivation), and `rind::argon2::Params` replaces positional `Params::new(memory_kib: u32, passes: u32, lanes: u32)` with a named-field configuration or builder so memory (in KiB), passes, and lanes cannot be transposed.

Non-goals: changing RFC 9106's validation rules for `Params` (`passes >= 1`, `lanes in 1..2^24`, `memory_kib >= 8 * lanes`), changing `Params::FIRST_RECOMMENDED` / `SECOND_RECOMMENDED`, or changing `Secret::derive`'s 4-byte RFC 9106 minimum.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ raise `argon2::Secret::verify` minimum to 16 bytes and replace positional `Params::new(u32, u32, u32)` with a named config/builder (rejected: raising only the `verify` minimum; dropping the change).

- In `rind/src/high/argon2.rs`:
  - Replace `Params::new(memory_kib, passes, lanes)` with a named-field `Config` (or `Params::builder().memory_kib(...).passes(...).lanes(...).build()` / `Params::new(Config { memory_kib, passes, lanes })` with `const fn` support so `const SMALL: Params = ...` stays ergonomic and validated at construction). Prefer `Params::new(Config { memory_kib, passes, lanes })` (or `ParamsConfig`) as a `const fn` taking one named-field struct, keeping `Params` itself validated-on-construction with private fields.
  - In `Secret::verify`, enforce `previously_derived.len() >= 16` before running Argon2id (returning `Error::WrongLength`), matching `pbkdf2::Secret::verify`'s refusal of truncated password hashes. Update rustdoc on `Secret::verify` and `Secret::derive`.
- Update callers and tests (`rind/src/high/argon2.rs`, `rind/tests/`, `rind-bench`, `fuzz`, `MIGRATING.md`).
- Add unit tests confirming `Secret::verify` rejects 4..=15-byte hashes with `Error::WrongLength` and accepts 16-byte hashes, while `Secret::derive` still accepts 4-byte outputs.
- Verify with `just ci` and `admin/ctgrind`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md`.
