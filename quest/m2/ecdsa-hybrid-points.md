# [M] Core ECDSA accepts compressed and hybrid SEC 1 points, with Lean proofs restated and rind-jsonwebtoken SPKI strictness documented

## Goal

Core `rind::signature::ecdsa::PublicKey::new` accepts uncompressed, compressed, and X9.62 hybrid SEC 1 points (via `sec1::uncompressed`), ECDSA keypair loaders (`from_pkcs8`, `from_sec1`, `from_scalar_and_public_key`) accept hybrid points with Lean proofs restated, `rind-ring` preserves ring's uncompressed-only verification contract, `rind-fips` stays aligned with `rind`'s `PublicKey::new`, `rind-aws-lc-rs`'s point-encoding shim is deleted, `agreement.rs` docs mention hybrid points, and `rind-jsonwebtoken` keeps strict SPKI parsing while documenting the difference from `jsonwebtoken`'s `aws_lc` provider in its README with a pinning test.

Non-goals: changing HPKE's hybrid-point rejection or loosening `rind-jsonwebtoken`'s strict SPKI parser to accept trailing bytes or explicit EC parameters.

## Plan

Decided 2026-12-03 (maintainer, [kixel-ai/rind#1230](https://github.com/kixel-ai/rind/pull/1230#issuecomment-7267800042)) and 2026-12-06 (maintainer, `/quest-import` settling [kixel-ai/rind#1529](https://github.com/kixel-ai/rind/issues/1529) and [kixel-ai/rind#1512](https://github.com/kixel-ai/rind/issues/1512)):
- ✅ `ecdsa::PublicKey::new` accepts uncompressed (`0x04`), compressed (`0x02`/`0x03`), and hybrid (`0x06`/`0x07`) SEC 1 points via `sec1::uncompressed`, and `sec1::is_public_key` accepts hybrid points (rejected: hybrid + uncompressed only in `PublicKey::new`, which would leave compressed shims in `rind-aws-lc-rs` and break bare compressed EC keys in `rind-jsonwebtoken`).
- ✅ `rind-jsonwebtoken` stays strict on SPKI trailing bytes and explicit EC domain parameters, documenting the difference in `rind-jsonwebtoken/README.md` with a pinning test (rejected: duplicating ~250 lines of `spki.rs` into `rind-jsonwebtoken`).

- **Core ECDSA & `sec1` ([#1529](https://github.com/kixel-ai/rind/issues/1529)):**
  - Update `rind/src/high/signature/ecdsa.rs:369-382` (`PublicKey::new`) to decode via `sec1::uncompressed` (matching `from_spki` and `agreement::PublicKey::new`), and update `from_spki`'s doc (`ecdsa.rs:387-388`) and `rind/src/high/agreement.rs:59,71,83` docs to mention hybrid points.
  - Update `rind/src/high/sec1.rs:154-172` (`sec1::is_public_key`) to accept valid hybrid encodings (`0x06`/`0x07` with matching `y` parity, matching `sec1::uncompressed`) while continuing to refuse invalid parity, wrong length, or off-curve points. Leave `rind/src/high/hpke.rs` unchanged (note `#1512`'s `public_len != 32` leftover is already fixed on `main`).
  - Restate and re-prove the affected Lean quotes and theorems (`proofs/Rind/X86_64/EcdsaDispatch.lean`, Aeneas `sec1::is_public_key`, and aarch64 counterparts) for the exact accepted SEC 1 forms, and run `admin/prove lean`.
- **Adapters, FIPS wrapper, and tests ([#1529](https://github.com/kixel-ai/rind/issues/1529), [#1512](https://github.com/kixel-ai/rind/issues/1512)):**
  - **`rind-ring`:** `rind-ring/src/signature.rs:224` passes the caller's `UnparsedPublicKey` straight to `rind::ecdsa::PublicKey::new`, whereas upstream `ring` accepts only uncompressed (`0x04`) points. Add an explicit `0x04` leading-byte check at `rind-ring`'s ECDSA verification boundary before calling `PublicKey::new`, plus a regression test verifying `rind-ring` still refuses compressed and hybrid points.
  - **`rind-fips`:** `rind-fips/src/signature/ecdsa.rs:120-127` delegates directly to `rind`'s `PublicKey::new` and `rind-fips/tests/signature.rs:221-225` (`same_parse`) requires parity with `rind`. Update `rind-fips/src/signature/ecdsa.rs` docs (constructor and key loaders) to match the new SEC 1 acceptance contract, and update `rind-fips/tests/wycheproof.rs:443`.
  - **`rind-aws-lc-rs`:** Remove `rind-aws-lc-rs/src/signature.rs:433-442`'s workaround routing `0x02|0x03|0x06|0x07` through `agreement::PublicKey::new`, and remove the hybrid keypair-loader refusal bullet from `rind-aws-lc-rs/README.md:70-71`.
  - **`rind-jsonwebtoken`:** Add a `## Behaves differently` section to `rind-jsonwebtoken/README.md` documenting strict SPKI parsing (refusing trailing bytes and explicit EC parameters that `jsonwebtoken`'s `aws_lc` provider accepts), add a pinning test in `rind-jsonwebtoken`, and verify bare compressed/hybrid ES256/ES384 keys now verify through `ecdsa::PublicKey::new`.
  - **Core tests and fuzzer:** Update the old refusal assertions in `rind/tests/crosschecks_curves.rs:360` and `fuzz/fuzzer/keys.rs:720-728` (which currently expects compressed/hybrid inputs to fail and asserts `ours.as_ref() == input`, panicking on compressed/hybrid inputs once `PublicKey::new` decompresses them).

## Closes

- [#1512](https://github.com/kixel-ai/rind/issues/1512)
- [#1529](https://github.com/kixel-ai/rind/issues/1529)
