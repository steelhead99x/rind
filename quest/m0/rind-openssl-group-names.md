# [XS] rind-openssl refuses the EC group names OpenSSL's default provider refuses

## Goal

With `ec = 1`, `rind-openssl` accepts exactly the NIST-curve `group` names that OpenSSL 3's default provider accepts. It refuses `secp256r1`, `NIST P-256`, `NIST P-384`, `NIST P-521` and the curves' OID strings, as the default provider does. `rind-openssl/CHANGELOG.md` notes the break.

## Plan

Found by the agent on [the EC parity PR](https://github.com/steelhead99x/rind/pull/407), which matched OpenSSL's curve-name case rules (`ossl_ec_curve_name2nid` in `crypto/evp/ec_support.c`) but left these extra names accepted.

Decided 2026-12-05 (owner, multiple choice): ✅ drop them for parity under the adapter rule that a divergence from the default provider is a bug, with a CHANGELOG note (rejected: keep them and document the difference; report upstream only).

- Read `Curve::from_name` in `rind-openssl/src/ec.rs` against `ec_support.c`'s name table for OpenSSL 3.0, 3.5 and master. Keep every name the default provider resolves for P-256, P-384 and P-521, and nothing else.
- Extend `rind-openssl/tests/ec.rs`'s default-provider cross-check to the refused names, so each one fails the same way under both providers.
- Run `cargo nextest run -p rind-openssl` on OpenSSL 3.0 and on 3.5+ (the owner's Alienware nix shell).

## Required

- [EC parity PR](https://github.com/steelhead99x/rind/pull/407) lands first; this edits the same `Curve::from_name`.
