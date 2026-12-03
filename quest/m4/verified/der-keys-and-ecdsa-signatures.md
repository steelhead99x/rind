# [M] PKCS#8, SEC 1, PKCS#1, and SPKI key loading are proven

## Goal

Rind's PKCS#8, SEC 1, PKCS#1, and SPKI key-loading paths (`high/pkcs8.rs`, `high/sec1.rs`, `high/pkcs1.rs`, `high/spki.rs`, and the `high/asn1.rs` parsing they call) are formally proven in Lean via Aeneas; `benchmarks/verified.toml`'s `✓` definition and `VERIFIED_RULE` in `admin/bench-report` are amended to include DER key containers; and `rind-bench` plus `admin/bench-report`'s `OPERATIONS` register PKCS#8/SEC 1/SPKI/RSA key-loading report rows so those paths earn the `✓` end to end.

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ add a quest to prove DER signature and PKCS#8/SEC1/SPKI key-loading paths in Lean (rejected: keeping ASN.1/DER container parsing outside Lean proofs and relying only on fuzzing and Wycheproof).

Decided 2026-11-29 (maintainer, `/quest-run`): ✅ split, landing the DER signature slice on its own (rejected: holding it until the key loaders are proven too).

DER ECDSA signatures landed first, in [kixel-ai/rind#1245](https://github.com/kixel-ai/rind/pull/1245): `admin/prove`'s `extract_der` translates `high::ecdsa::der_to_fixed` and the `high::asn1` parser it calls once, into `proofs/Rind/Der/`, which each target's `TypesExternal.lean` imports and `FunsExternal.lean` links, and `proofs/Rind/Der/EcdsaSig.lean` holds its reference DER reader (`readLen`, `readTlv`, `minimalInt`), spec encoder (`derLen`, `derTlv`, `derUInt`), and their round-trip lemmas. The ✓ rule there counts decoding a DER signature, but not key containers yet.

- Extend that translation, or add one beside it, with the key decoders' start-froms, keeping the ASN.1 encoder opaque unless a theorem needs it.
- Prove, reusing `EcdsaSig.lean`'s reader:
  - panic freedom and bounded work on arbitrary untrusted byte slices;
  - strict DER canonicality for every field rind parses and validates (minimal lengths, minimal integer encodings, no trailing bytes, exact OID and algorithm parameter matching), modeling skipped contents (such as PKCS#8 attributes whose outer tag/length `SetOf::parse_with_tag` checks before skipping the contents for `aws-lc` compatibility) as opaque bytes rather than changing shipped parser behavior;
  - key-invariant postconditions discharging downstream arithmetic preconditions (e.g., `0 < d < n` for P-256, P-384, and P-521 private keys loaded from PKCS#8 or SEC 1, matching `P256.lean` and `P384Keygen.lean`, and valid modulus/exponent bounds for RSA SPKI/PKCS#8).
- `EcdsaDispatch.lean` leaves `SigningKey::from_pkcs8_der` and `from_sec1_der` opaque; replace them with the translated loaders and extend the `p256_ecdsa_*`/`p384_ecdsa_*` key-pair theorems to `KeyPair::from_pkcs8` and `from_sec1`.
- Register the key-loading rows in `admin/bench-report`'s `OPERATIONS` (registering DER-load rows that `verified-garbage` is not timed in, or adding the matching `benchmarks/gaps.toml` decisions in the same PR so `admin/bench-report`'s host gap check does not fail on VG's non-comparable parsed-component import) before adding their `[[verified]]` entries.
- Pin the new theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, amend `benchmarks/verified.toml`'s `✓` definition and `VERIFIED_RULE` to include DER key containers, update the affected `[[verified]]` proof descriptions (including removing the PKCS#8/SEC 1 exclusion in `p256-ecdh`), regenerate `BENCHMARKS.md` / `benchmarks/report.json` with `admin/bench-report render` (`--check`), and update `proofs/README.md`.

## Related

- [P-521 is proven](/quest/m4/verified/p521.md) - proves the P-521 arithmetic beneath PKCS#8/SEC1/DER, and would give the `p521-ecdsa-verify-der` row its ✓
- [RSA signing, decryption, and key generation are proven](/quest/m4/verified/rsa-sign.md) - proves the RSA arithmetic beneath PKCS#1/PKCS#8/SPKI
