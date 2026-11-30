# [M] ECDSA DER signatures and PKCS#8, SEC 1, and SPKI key loading are proven

## Goal

Rind's ASN.1/DER signature encoding and decoding (`high/asn1.rs`, `high/ecdsa.rs`) and PKCS#8, SEC 1, PKCS#1, and SPKI key-loading paths (`high/pkcs8.rs`, `high/sec1.rs`, `high/pkcs1.rs`, `high/spki.rs`) are formally proven in Lean via Aeneas; `benchmarks/verified.toml` (lines 10-12) and `VERIFIED_RULE` in `admin/bench-report` (`admin/bench-report:2014`) are amended to include DER containers in the `✓`; and `rind-bench` plus `admin/bench-report`'s `OPERATIONS` register DER ECDSA verification and PKCS#8/SEC 1/SPKI/RSA key-loading report rows so those paths earn the `✓` end to end.

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ add a quest to prove DER signature and PKCS#8/SEC1/SPKI key-loading paths in Lean (rejected: keeping ASN.1/DER container parsing outside Lean proofs and relying only on fuzzing and Wycheproof).

- Translate `rind/src/high/asn1.rs` (`high/asn1/`), `high/ecdsa.rs` (`high/ecdsa/`), `high/pkcs8.rs`, `high/sec1.rs`, `high/pkcs1.rs`, and `high/spki.rs` through Aeneas to Lean.
- Prove:
  - panic freedom and bounded work on arbitrary untrusted byte slices;
  - strict DER canonicality for every field rind parses and validates (minimal lengths, minimal integer encodings, no trailing bytes, exact OID and algorithm parameter matching), modeling skipped contents (such as PKCS#8 attributes whose outer tag/length `SetOf::parse_with_tag` checks before skipping the contents for `aws-lc` compatibility) as opaque bytes rather than changing shipped parser behavior;
  - round-trip soundness between DER and fixed-width `(r, s)` ECDSA signatures;
  - key-invariant postconditions discharging downstream arithmetic preconditions (e.g., `0 < d < n` for P-256, P-384, and P-521 private keys loaded from PKCS#8 or SEC 1, matching `P256.lean` and `P384Keygen.lean`, and valid modulus/exponent bounds for RSA SPKI/PKCS#8).
- Add DER ECDSA verification benchmarks in `rind-bench/benches/{p256,p384,p521}.rs` (the existing `p{256,384,521}-ecdsa-verify` rows exercise fixed-width signatures only), and register those DER verification rows and the intended key-loading rows (registering DER-load rows that `verified-garbage` is not timed in, or adding the matching `benchmarks/gaps.toml` decisions in the same PR so `admin/bench-report`'s host gap check does not fail on VG's non-comparable parsed-component import) in `admin/bench-report`'s `OPERATIONS` before adding their `[[verified]]` entries (so `admin/bench-report`'s validator at line 1469 accepts them).
- Pin the new theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, amend both `benchmarks/verified.toml`'s `✓` definition (lines 10-12) and `VERIFIED_RULE` in `admin/bench-report:2014` to include DER signature and key container parsing, update the affected `[[verified]]` proof descriptions (including removing the PKCS#8/SEC 1 exclusion in `p256-ecdh`), regenerate `BENCHMARKS.md` / `benchmarks/report.json` with `admin/bench-report render` (`--check`), and update `proofs/README.md`.

## Related

- [P-521 is proven](/quest/m4/verified/p521.md) - proves the P-521 arithmetic beneath PKCS#8/SEC1/DER
- [RSA signing, decryption, and key generation are proven](/quest/m4/verified/rsa-sign.md) - proves the RSA arithmetic beneath PKCS#1/PKCS#8/SPKI
