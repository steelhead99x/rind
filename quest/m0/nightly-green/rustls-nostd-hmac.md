# [XS] rind-rustls builds without tls12 with no dead code

## Goal

`CHECK_MODULES=nostd just ci --all` passes: `cargo clippy --lib --target x86_64-unknown-none -p rind-rustls --no-default-features -- --deny warnings` reports no dead code.

## Plan

- Found while validating [kixel-ai/rind#1765](https://github.com/kixel-ai/rind/pull/1765), and reproduced on main at `4beab33c6`: without `tls12`, `rind-rustls/src/hmac.rs`'s `Hmac`, `SHA256`, `SHA384`, and `Key` are never used, since only the TLS 1.2 suites' `PrfUsingHmac` in `cipher_suite.rs` names them; TLS 1.3's HKDF uses `Hkdf`.
- Gate those items, and their `crypto::hmac` impls, on `feature = "tls12"`, or move them into a `tls12`-gated module; then rerun the nostd module.
