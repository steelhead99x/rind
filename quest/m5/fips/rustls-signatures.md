# [L] rind-rustls's FIPS provider signs and verifies in the module

## Goal

`CryptoProvider::fips()` is true for rind-rustls's `fips` build, as it is for
rustls's aws-lc-rs provider: signature verification and the signing keys
`KeyProvider` loads (ECDSA, RSA, Ed25519, and ML-DSA) run in `rind-fips`'s
module and report `fips()`, so a consumer that builds rustls with `fips`
swaps to rind with no other change.

## Plan

[kixel-ai/rind#873](https://github.com/kixel-ai/rind/pull/873) landed the
`fips` feature of rind-aws-lc-rs whole and the first cut of rind-rustls's:
SHA-2, HMAC, TLS 1.3 HKDF, TLS 1.3 AES-GCM, QUIC packet and header protection,
ECDH on P-256 and P-384, ML-KEM, and random run in the module, and the default
provider offers only what reports `fips()`. Signatures and the TLS 1.2 suites
are what remains.

- Route `rind-rustls`'s `sign` and `verify` through `rind_fips`, as
  rind-aws-lc-rs's `signature` does. The module has no key loader that reads
  a PKCS#8 key's algorithm, so the provider dispatches on its algorithm
  identifier. A key the module cannot hold is refused, as decided for
  rind-aws-lc-rs: an RSA private key of an odd number of modulus bits and a
  PSS salt other than the hash's length. Public-key verification of any
  modulus or salt still works, in rind.
- Make `KeyProvider::fips()` and `WebPkiSupportedAlgorithms::fips()` true,
  and compare each scheme's `fips()` with rustls's aws-lc-rs provider, as
  `rind-rustls/tests/fips.rs` (restored from git history) does for suites and
  groups.
- The provider's TLS 1.3 key schedule now derives through the module's HKDF,
  so register ACVP's TLS-v1.3 KDF in `rind-acvp` and answer it, which
  `acvptool` drives through `HKDF/<hash>/extract` and
  `HKDFExpandLabel/<hash>`, as [the scope](/quest/m5/fips/README.md) asked.
- Decided 2026-11-29 (maintainer, /quest-run): once the module seals the TLS 1.2 AES-GCM suites, `CryptoProvider::fips()` counts them, matching aws-lc-rs, so add a module service that seals TLS 1.2 records and make those suites report `fips()`. Until then they run outside the module and the `fips` default provider leaves them out.
- Reversed 2026-12-02 (maintainer, `/quest-import`, settling [kixel-ai/rind#1333](https://github.com/kixel-ai/rind/issues/1333)): [#1477](https://github.com/kixel-ai/rind/pull/1477) removes the `fips` feature and unpublished `rind-fips` dependency from `rind-rustls` and `rind-aws-lc-rs` on `main` so both adapters publish to crates.io again, while [the FIPS epic](/quest/m5/fips/README.md) is parked until a consumer needs or funds validation (replacing the 2026-11-29 decision to hold both adapters off crates.io until `rind-fips` publishes). This fork kept the wiring through the a4516363 sync (owner, 2026-12-05, on [steelhead99x/rind#409](https://github.com/steelhead99x/rind/pull/409)), then reversed that and dropped it as upstream did (owner, [2026-12-11](https://github.com/steelhead99x/rind/pull/475#issuecomment-7637065078), rejecting keeping it and fixing only the powerset lint). If FIPS resumes, restore the adapter `fips` wiring from git history and publish `rind-fips` before re-enabling the optional dependency.
- Deno's FIPS build ([denoland/deno#36906](https://github.com/denoland/deno/pull/36906))
  swaps aws-lc-rs for its FIPS module through these same features, so it is
  the first test of the swap.

## Related

- [rind builds a FIPS 140-3 module ready for validation](/quest/m5/fips/README.md) - the module's scope
- [The FIPS module seals QUIC packets in any order](/quest/m5/fips/quic-out-of-order-sealing.md) - replaces the `2^63 | n` packet-number mapping the first cut uses
