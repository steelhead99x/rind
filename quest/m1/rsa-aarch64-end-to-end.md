# [M] RSA verification and signing are proven end to end on aarch64

## Goal

RSA-2048 and RSA-4096 PKCS#1 v1.5 and PSS verification and signing (plus OAEP) earn `benchmarks/verified.toml`'s strict `✓` on aarch64 Linux, and on macOS where `admin/apple-bytes` passes for the routines the rows name.

## Plan

- Decided 2026-12-17 (afk, /quest-afk): land verification and public key loading first. `proofs/Rind/Aarch64/Rsa.lean` proves the signature API's PKCS#1 v1.5 and PSS SHA-256 verification and panic freedom of loading and every verification algorithm over x86_64's files written for aarch64, with `R² mod n` from pyca/verified-garbage's `vg_rsa_public_precompute` (`Rind/Aarch64/VgRsa.lean`) and `-n⁻¹ mod 2⁶⁴` from s2n-bignum's `bignum_negmodinv` (`Rind/Aarch64/S2nRsa.lean`). Their `benchmarks/verified.toml` rows are `assumed`: VG's precompute contract and the aarch64 SHA-256 and comparison proofs rest on unaudited foundations.
- Migrate `proofs/Rind/Aarch64/RsaMont.lean` onto the generic `Aapcs64` `CallDesc` descriptor in [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md) (Tier 1) with `#check_spec_boundary` entry and output satisfiability witnesses ([abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md)), replacing the bespoke OS user-space address bounds for the 4x path's `x + 32` and `m + 32` with uniform `< 2^64` bounds.
- Decided 2026-12-18 (`quest advise`): land PSS encoding and OAEP encoding and decoding separately. `RsaPadding` and `RsaOaep` now cover the aarch64 translations with SHA-256 witnesses. Padding alone earns no verification badge.
- Share the generic fixed-window proof in `RsaExp` over `MontProducts` and a table-gather contract.
- Compose the private operation with signing and OAEP, including the dispatchers and panic-freedom proofs.
- Pin the aarch64 signing and OAEP theorems in `proofs/Rind/Aarch64/Axioms.lean`, document RSA-4096 and OAEP in `proofs/README.md`, and add `benchmarks/verified.toml` rows for signing and private key loading (registering `rsa4096`/`oaep` rows first if badging them; non-DER RSA-4096 and OAEP row registration does not wait on `der-spec-grounding`).
- A `✓` needs every foundation grounded and reviewed under the 2026-12-22 rules: replace or ground VG's `vg_rsa_public_precompute` contract, the aarch64 SHA-256 and comparison proofs, and the `ArmPilot`/RindIsa definitions in the `bn_mul_mont` Sail statement; rerun upstream HOL Light proofs locally for `bignum_negmodinv`, `bignum_add`, and `bignum_digitsize` ([replayed upstream proofs](/proofs/docs/hol-light.md#replayed-upstream-proofs)); and hash-pin every reached non-upstream declaration (generated HOL axioms, `KeyOk`, routine contracts, shims, and tiny specs) in `HUMAN_REVIEWED_FOUNDATIONS` ([signed foundations](/CONTRIBUTING.md#signed-foundations)). RSASSA-PSS's spec is proven equal to HACL*'s (`Rind/RsaPssHacl.lean`) and the CRT private operation to `m^d mod n` for prime factors (`Rind/RsaCrt.lean`), while RFC 8017's RSASSA-PKCS1-v1_5 and RSAES-OAEP await grounding or eligible tiny-spec review.

## Related

- [DER key and signature specs are proven equal to publicly maintained upstream specs](/quest/m1/der-spec-grounding.md) - required before DER-loading rows earn `✓` (does not block non-DER RSA-4096/OAEP row registration)
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - migrates `RsaMont` in Tier 1 onto generic `Aapcs64` `CallDesc`

### Progress

`RsaLoad` and `RsaPrivKey` cover the three signing-key loaders, CRT checks, public-key projection and modulus length. Raw components reject leading zeros on either public integer. DER loading uses the shared decoders. The entry guards remain hypotheses.

`S2nRsa` binds the generated `BIGNUM_ADD_CORRECT` and `BIGNUM_DIGITSIZE_CORRECT` contracts. `RsaExp` proves the translated generic `PosInt::mont_exp` over `MontProducts` and all four checked gather paths. It shares the window and table lemmas with x86_64 in `RsaWindow`. `RsaPrivate` proves the CRT and public fault check for 16- and 32-word factors. `RsaSign` proves PKCS#1 v1.5 and PSS signing for SHA-256, SHA-384 and SHA-512 with a sufficiently large output buffer. `Axioms.lean` pins the private operation and both signing theorems, with SHA-256 witnesses for signing.

`RsaLoad` and `RsaDispatch` share the signature API proofs with x86_64. They cover all three `KeyPair` loaders and six SHA-2 signing algorithms. `Rsa` derives panic freedom under the same hypotheses. `Axioms.lean` pins these specifications and corollaries and both generic signing theorems.

`RsaOaepApi`, `RsaDer` and `RsaOaepLoad` cover encryption, decryption with 16- or 32-word factors, cached PKCS#1 public DER and all five OAEP key loaders. `Axioms.lean` pins their API specifications and panic-freedom corollaries with SHA-256 witnesses for both operations.

The aarch64 benchmark now records assumed RSA-2048 PKCS#1 v1.5 and PSS SHA-256 signing and PKCS#8 `KeyPair` loading rows. Its RSA-2048 rows leave no open assumption: `Rsa` derives the factor widths and `VgRsaAudit` supplies the VG precomputation. They remain assumed because the compiled dependencies include the unaudited `RsaSign` and `RsaLoad` modules, AArch64 SHA-256 and comparison proofs, VG RSA precomputation and Montgomery foundations. RSA-4096 signing, OAEP rows, and the strict foundation audits remain open.
