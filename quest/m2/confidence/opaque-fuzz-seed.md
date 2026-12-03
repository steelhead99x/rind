# [XS] OPAQUE fuzz harness seeds rind's client and server randomness from the fuzz input

## Goal

`fuzz/fuzzer/opaque.rs` derives all randomness used by rind's OPAQUE client and server paths from the fuzz input seed so saved crash artifacts reproduce deterministically on replay.

Non-goal: exposing seeded randomness helpers in non-fuzzing builds.

## Plan

Found by retroactive review of [kixel-ai/rind#1232](https://github.com/kixel-ai/rind/pull/1232). In `fuzz/fuzzer/opaque.rs`, `client!` (lines 260 to 384) creates `let mut rng = Rng::new(&input.seed)` for `opaque_ke`, but calls `ClientRegistration::start`, `client.finish`, and `ClientLogin::start`, which draw the registration blind, KE1 nonce, and keyshare from `SystemRandom` (`rind/src/high/opaque.rs:962, 1006, 1113`). The server harness (`fuzz/fuzzer/opaque.rs:201`) similarly calls `ours.login(...)`, which uses `SystemRandom` (`opaque.rs:802`). Because tampered bytes can form a valid curve point on one run and an invalid point on replay, crash artifacts may fail to reproduce.

- Expose `#[cfg(fuzzing)] #[doc(hidden)]` entry points on `rind::opaque` (matching `fuzzing_suite` at `rind/src/high/opaque.rs:197-204`) delegating to the existing private `ClientRegistration::start_with`, `ClientRegistration::finish_with`, `ClientLogin::start_with`, and `ServerSetup::login_with` helpers (plus a `cfg(fuzzing)` helper to draw the registration/login scalar blind from `&mut dyn RandomSource`).
- Update `fuzz/fuzzer/opaque.rs` so both client and server harnesses pass their seeded `Rng` instead of calling `SystemRandom`.
- Add a replay check (running the same fuzz input bytes twice produces identical registration/login messages and outcomes) and verify `fuzz` builds cleanly under `cfg(fuzzing)` and normal `just ci` passes.

## Closes

- [#1375](https://github.com/kixel-ai/rind/issues/1375)
