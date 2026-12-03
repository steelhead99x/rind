# [XS] Include backend selection and native package builders in the external audit inventory

## Goal

`admin/audit-scope files` includes the build scripts that choose or bind shipped code (`rind/build.rs` in Phase 1, `rind-dart/hook/build.dart` in Phase 2, `rind-fips/build.rs` in the FIPS module engagement), `AUDIT.md` lists the full algorithm surface of `rind-openssl`, and a check verifies those critical files stay in the generated inventory.

## Plan

- `admin/audit-scope`:
  - Include `rind/build.rs` in Phase 1 (selects the core backend and limb width).
  - Include `rind-dart/hook/build.dart` in Phase 2 (downloads, SHA-256 verifies, and builds the native Dart library).
  - Include `rind-fips/build.rs` in the FIPS module engagement (builds the module and injects the integrity HMAC).
  - Note: open PR [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309) already moves `rind/src/high/opaque.rs` from Phase 1 into Phase 2; coordinate with it so OPAQUE stays in Phase 2 without conflicting edits.
- `AUDIT.md:28-29`: update the `rind-openssl` reviewer-guide summary to include ML-KEM, ML-DSA, and opt-in (`ec = 1`) ECDSA and ECDH alongside X25519 and Ed25519.
- Add a lightweight check (in `admin/audit-scope` or `just check`) verifying membership of those critical files in the generated inventory while keeping `AUDIT-SCOPE.md`'s existing dated-snapshot semantics for line totals.

## Closes

- [#1319](https://github.com/kixel-ai/rind/issues/1319)
