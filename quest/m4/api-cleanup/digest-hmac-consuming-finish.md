# [M] Make digest::Context::finish and hmac::Context::sign consume self, with *_reset for reuse

## Goal

`rind::digest::Context::finish(self) -> Digest` and `rind::hmac::Context::sign(self) -> Tag` consume `self` (matching `aead::Sealer::finish(self)`, `ml_dsa::Signer::sign(self)`, `ring`, and `aws-lc-rs`), while `digest::Context::finish_reset(&mut self) -> Digest` and `hmac::Context::sign_reset(&mut self) -> Tag` provide explicit in-place reset for callers that reuse a `Box<Context>` (such as `rind-rustls`). All workspace callers, adapters, tests, docs, and Lean proofs are updated.

Non-goals: changing `Context::clone` (forking a shared prefix) or changing one-shot `digest::digest` / `hmac::sign` / `hmac::verify`.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ make `digest::Context::finish(self)` and `hmac::Context::sign(self)` consume `self`, adding `finish_reset(&mut self)` and `sign_reset(&mut self)` for reuse (rejected: keeping `finish(&mut self)` and `sign(&mut self)` resetting in place).

- In `rind/src/high/digest.rs`:
  - Change `Context::finish(self) -> Digest` to consume `self` (finishing directly without resetting `state = State::Fresh`).
  - Add `Context::finish_reset(&mut self) -> Digest` that finishes and resets `self.0.state = State::Fresh`.
- In `rind/src/high/hmac.rs`:
  - Change `Context::sign(self) -> Tag` to consume `self` (skipping the `self.inner = self.key.inner.resume()` reset work on drop).
  - Add `Context::sign_reset(&mut self) -> Tag` that returns the tag and restarts under the same key.
- Update callers across the workspace (`rind/src/lib.rs`, `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m`, `rind-object-store`, `rind-jsonwebtoken`, `rind-bench`, `fuzz`, `rind/tests/`, `MIGRATING.md`), using `finish_reset` / `sign_reset` where contexts are intentionally reused in place.
- Update Lean proofs (`DigestDispatch`, `HmacDispatch`, `HmacApi`, and related files) and verify with `admin/prove lean`, `admin/ctgrind`, and `just ci`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md`.

## Required

- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - avoids churning `rind-digest` and `rind-openmls` before their removal
- [Remove the six unused niche protocols and dead group internals from rind](/quest/m0/slim-down/remove-niche-protocols.md) - avoids churning niche-protocol callers
- [Remove rind-python (pyrind and pyrind-cryptography)](/quest/m0/slim-down/remove-python.md) - avoids churning `rind-python` before its removal
