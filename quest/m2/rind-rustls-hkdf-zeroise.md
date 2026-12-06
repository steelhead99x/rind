# [S] rind-rustls implements TLS 1.3 HKDF on rind::hkdf without unwiped heap PRKs

## Goal

`rind-rustls` implements `rustls::crypto::tls13::Hkdf` directly on `rind::hkdf` for `HKDF_SHA256` and `HKDF_SHA384` instead of `rustls::crypto::tls13::HkdfUsingHmac`, eliminating the unwiped heap PRK `Vec<u8>` and extra heap allocation per TLS 1.3 secret extraction.

Non-goals: porting `rind-rustls` to rustls 0.24 (handled in [rind-rustls-0.24](/quest/m2/adoption/rind-rustls-0.24.md), which should carry this implementation forward).

## Plan

- `rind-rustls/src/hmac.rs:14-17` currently wraps `rustls::crypto::tls13::HkdfUsingHmac`, which extracts the PRK into a heap `Vec<u8>`, keys HMAC from it, and drops it without wiping, violating `AGENTS.md`'s zeroising rule for keyed state / private-key-derived heap scratch (noted during [kixel-ai/rind#1477](https://github.com/kixel-ai/rind/pull/1477), though predating it).
- Implement `rustls::crypto::tls13::Hkdf` and `HkdfExpander` in `rind-rustls/src/hmac.rs` directly over `rind::hkdf::{Salt, Prk}` (`rind/src/high/hkdf.rs:46-143`), which holds keyed state in `hmac::Key` (wiped on drop), uses stack-only temporaries, and enforces the 255-block expand bound.
- Add differential tests comparing every `extract_from_zero_ikm`, `extract_from_secret`, `expander_for_okm`, `hmac_sign`, `expand_slice`, and `expand_block` output and error case against `rustls::crypto::aws_lc_rs`, plus a heap-zeroing check confirming no unwiped PRK copy is freed on the heap.

## Closes

- [#1489](https://github.com/kixel-ai/rind/issues/1489)

## Related

- [rind-rustls supports rustls 0.24](/quest/m2/adoption/rind-rustls-0.24.md) - keep the direct `rind::hkdf` TLS 1.3 adapter in the 0.24 port
