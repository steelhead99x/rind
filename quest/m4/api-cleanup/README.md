# Clean up rind's pre-1.0 public API for safety, footprint, and consistency

## Goal

After every child quest merges, verify `rind`'s pre-1.0 public API surface end-to-end: `README.md`, `ARCHITECTURE.md`, `MIGRATING.md`, `STABILITY.md`, and rustdoc examples match every settled change, zero stale references to removed or renamed items (`hkdf::Okm`, `rsa::PublicKey::new`, `rsa::EncryptingKey::new`, old `aead::Key::open_*` / `agreement::PrivateKey::agree` / `digest::Context::finish` / `hmac::Context::sign` / `slh_dsa` signatures, positional `argon2::Params::new`) remain anywhere in the workspace, and `just ci --all`, `admin/prove`, and `quest check` pass cleanly.

Non-goals: changing adapter upstream APIs, altering the six niche protocols already being removed under [m0/slim-down](/quest/m0/slim-down/README.md), or adding a second typed symmetric API alongside `&'static Algorithm`.

## Plan

Closing verification once all children land:

- Grep the workspace (`rind/`, kept adapters, `rind-bench/`, `fuzz/`, `proofs/`, `site/`, `quest/`, and root docs) for stale references to the old signatures and removed types, fixing any leftovers.
- Confirm `ARCHITECTURE.md` and `STABILITY.md`'s pre-1.0 checklist reflect the settled API shape and that `MIGRATING.md` maps every changed item accurately.
- Run `just ci --all`, `admin/prove`, and `quest check`.
