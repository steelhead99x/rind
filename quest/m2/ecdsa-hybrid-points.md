# [M] Core ECDSA keys accept compressed and hybrid SEC 1 points, with Lean proofs restated

## Goal

Core `rind::signature::ecdsa::PublicKey::new` accepts uncompressed, compressed, and X9.62 hybrid SEC 1 points (via `sec1::uncompressed`), ECDSA keypair loaders (`from_pkcs8`, `from_sec1`, `from_scalar_and_public_key`) accept hybrid points with Lean proofs restated, `rind-ring` keeps ring's uncompressed-only verification contract, `rind-fips` stays aligned with `rind`'s `PublicKey::new`, `rind-aws-lc-rs`'s point-encoding shim is deleted, and `rind-rustls` keeps refusing hybrid points as webpki does.

Non-goals: changing HPKE's hybrid-point rejection, or changing `rind-jsonwebtoken`'s SPKI parsing.

## Plan

Decided 2026-12-03 (maintainer, [kixel-ai/rind#1230](https://github.com/kixel-ai/rind/pull/1230#issuecomment-7267800042)) and 2026-12-06 (maintainer, `/quest-import` settling [kixel-ai/rind#1529](https://github.com/kixel-ai/rind/issues/1529) and [kixel-ai/rind#1512](https://github.com/kixel-ai/rind/issues/1512)):
- ✅ `ecdsa::PublicKey::new` accepts uncompressed (`0x04`), compressed (`0x02`/`0x03`), and hybrid (`0x06`/`0x07`) SEC 1 points via `sec1::uncompressed`, and `sec1::is_public_key` accepts hybrid points (rejected: hybrid + uncompressed only in `PublicKey::new`, which would leave compressed shims in `rind-aws-lc-rs` and break bare compressed EC keys in `rind-jsonwebtoken`).
- ✅ `rind-jsonwebtoken` stays strict on SPKI trailing bytes and explicit EC domain parameters, documenting the difference in `rind-jsonwebtoken/README.md` with a pinning test (rejected: duplicating ~250 lines of `spki.rs` into `rind-jsonwebtoken`).

Done in this fork by [steelhead99x/rind#400](https://github.com/steelhead99x/rind/pull/400): `agreement::PublicKey::new` and ECDSA's `from_spki` take a hybrid point whose prefix's low bit is `y`'s, rewritten uncompressed, as aws-lc's `EC_POINT_oct2point` does, and their docs say so; `rind-aws-lc-rs` reads a `SubjectPublicKeyInfo` as aws-lc does; HPKE keeps refusing a hybrid recipient key. The same PR also made `rind-jsonwebtoken` read an EC `SubjectPublicKeyInfo` as aws-lc's `EC_KEY_parse_parameters` does, explicit SEC 2 parameters included (`rind-jsonwebtoken/src/spki.rs`), so its keys load as `jsonwebtoken`'s `aws_lc` provider's do; this fork therefore drops upstream's 2026-12-06 strict-SPKI item for `rind-jsonwebtoken`. ECDSA's `from_spki` doc still says only that its point may be compressed.

What is left:

- **Core ECDSA & `sec1`:** `ecdsa::PublicKey::new` (`rind/src/high/signature/ecdsa.rs`) still takes only the uncompressed point, and its doc says so: decode via `sec1::uncompressed`, as `from_spki` and `agreement::PublicKey::new` do, and update `from_spki`'s doc to name hybrid points too. `sec1::is_public_key` (`rind/src/high/sec1.rs`) still refuses hybrid encodings: accept `0x06`/`0x07` with matching `y` parity while refusing bad parity, wrong length, and off-curve points. Restate and re-prove the affected Lean quotes and theorems (`proofs/Rind/X86_64/EcdsaDispatch.lean`, Aeneas `sec1::is_public_key`, and the aarch64 copies) and run `admin/prove lean`.
- **`rind-ring`:** it passes the caller's `UnparsedPublicKey` straight to `rind::ecdsa::PublicKey::new`, while `ring` accepts only uncompressed points: add a `0x04` leading-byte check at its ECDSA verification boundary, with a test that it still refuses compressed and hybrid points.
- **`rind-fips`:** `rind-fips/src/signature/ecdsa.rs` delegates to `rind`'s `PublicKey::new`, and `rind-fips/tests/signature.rs`'s `same_parse` requires parity with it: update its docs (constructor and key loaders) and `rind-fips/tests/wycheproof.rs` to the new acceptance.
- **`rind-aws-lc-rs`:** remove `rind-aws-lc-rs/src/signature.rs`'s workaround routing `0x02 | 0x03 | 0x06 | 0x07` through `agreement::PublicKey::new`, and the README bullet that key pairs with a hybrid public key are refused.
- **`rind-rustls`:** `rind-rustls/src/verify.rs`'s `ecdsa_key` passes every point but `0x02`/`0x03` straight to `ecdsa::PublicKey::new`, relying on it to refuse a hybrid point as webpki does: once the core takes hybrid points, refuse `0x06`/`0x07` there explicitly, keeping the existing differential case.
- **`rind-jsonwebtoken`:** check that bare compressed and hybrid ES256/ES384 keys verify through `ecdsa::PublicKey::new`, with a test.
- **Core tests and fuzzer:** update the refusal assertions in `rind/tests/crosschecks_curves.rs` (`ecdsa::PublicKey::new(..).is_err()`) and `fuzz/fuzzer/keys.rs`'s `ecdsa_public`, which expects compressed and hybrid inputs to fail and asserts `ours.as_ref() == input`.

## Closes

- [#1512](https://github.com/kixel-ai/rind/issues/1512)
- [#1529](https://github.com/kixel-ai/rind/issues/1529)
