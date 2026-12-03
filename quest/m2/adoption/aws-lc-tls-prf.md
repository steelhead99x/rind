# [S] rind-aws-lc-rs offers the TLS 1.2 PRF (tls_prf)

## Goal

`rind-aws-lc-rs` exposes aws-lc-rs's `tls_prf` module (`Secret`, `Algorithm`, `P_SHA256`, `P_SHA384`, `P_SHA512`), unblocking `kixel-ai/rind-patch` on crate trees that enable `rustls`'s default `aws_lc_rs` and `tls12` features (including `sigstore`, `tough`, `instant-acme 0.8`, `s2n-quic`, and `libp2p`).

## Plan

Decided 2026-12-01 (maintainer, `/quest-import`, settling [kixel-ai/rind#1363](https://github.com/kixel-ai/rind/issues/1363)): ✅ offer `tls_prf` in `rind-aws-lc-rs` so `rustls`'s default features build on `rind-patch` (rejected: leaving `tls_prf` out and requiring consumers to disable `tls12` or switch to `ring`).

- Implement RFC 5246 section 5 `P_hash` (plus the extended master secret label handling expected by aws-lc-rs) over `rind::hmac`, matching aws-lc-rs's exact `tls_prf::{Secret, Algorithm, P_SHA256, P_SHA384, P_SHA512}` API and wiping `Secret` on drop (`rind/tests/zeroing.rs` / adapter drop checks).
- Restore aws-lc-rs's vendored `src/tls_prf.rs` unit tests under `rind-aws-lc-rs/tests/aws-lc-rs/unit/` and remove `src/tls_prf.rs` from `rind-aws-lc-rs/tests/aws-lc-rs/README.md`'s left-out list.
- Test differentially against `aws-lc-rs`, against published TLS 1.2 PRF vectors, and against an independent Rust implementation (such as a RustCrypto HMAC/SHA-2 reference, with outputs long enough to exercise multiple `P_hash` output blocks for all three algorithms, per `AGENTS.md`); verify constant-time behavior under `admin/ctgrind` if any new secret-handling code is added outside `rind::hmac`.
- Enable `tls12` in `patch/fixture/Cargo.toml` (dropping its `Without tls12` comment) and remove `tls_prf` from `rind-aws-lc-rs/Cargo.toml`'s `omitted` list, `rind-aws-lc-rs/README.md`, `MIGRATING.md`, and `MIGRATE.md`'s survey stop.
- Verify `sigstore`, `tough`, and `instant-acme 0.8` build on the `aws-lc-rs` patch, update their `MIGRATING.md` rows, and drop the `tls12` caveat from the `s2n-quic` and `libp2p` rows.

## Related

- [aws-lc-rs extras on demand](/quest/m3/parity/aws-lc-extras.md) - TLS 1.2 PRF moved out of its waiting list into this quest

## Closes

- [#1363](https://github.com/kixel-ai/rind/issues/1363)
