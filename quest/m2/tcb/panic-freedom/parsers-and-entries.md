# [L] Public hostile-input parsers and verification/decapsulation entry points are proven panic-free in Lean

## Goal

Every public hostile-input parser and verification, decapsulation, agreement, AEAD open, and key-unwrap entry point that `rind` keeps has a Lean theorem over Aeneas's translation proving `PanicFree` (`Rind/PanicFree.lean`: `∀ e, f args ≠ .fail e`, ruling out every Aeneas failure constructor and allowing `Ok`, `Err`, and divergence) for every input of its translated parameter types, pinned in `Rind/<Arch>/Axioms.lean`, on every target that proves the entry point. Non-goal: the RSA and ECDSA verification calls [kixel-ai/rind#2177](https://github.com/kixel-ai/rind/pull/2177) covers, adapter crates outside `rind` and allocator OOM freedom.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ prove total hostile-input panic-freedom in Lean over Aeneas's translation across `rind`'s public parsers and verification/decapsulation entry points as the first step of the panic-freedom epic, followed by the automated clippy-expect guard and site burn-down (rejected: continuing to rely solely on fuzzing and manual review of clippy `reason = "..."` strings; dropping).

Landed in [kixel-ai/rind#1824](https://github.com/kixel-ai/rind/pull/1824): `PanicFree`, `PanicFree.of_spec`, and `PanicFree.of_dspec` in `Rind/PanicFree.lean`, and corollaries of every already-proven entry point (DER readers, EC/RSA/Ed25519/ML-KEM/X-Wing/ML-DSA/SLH-DSA key loading and verification or decapsulation, ECDH and X25519 agreement, AEAD open including GCM's custom-IV separate-tag open, AES-KW unwrap) on x86_64, aarch64 (a copy `admin/prove` writes, X-Wing included through `XWingApi.lean` on both targets since [kixel-ai/rind#1806](https://github.com/kixel-ai/rind/pull/1806)), the portable backend (RSA), and armv7 (X25519, Ed25519, AES-GCM, GCM, ChaCha20-Poly1305, and XChaCha20-Poly1305 open), listed in `proofs/README.md`'s Panic freedom section. [kixel-ai/rind#2019](https://github.com/kixel-ai/rind/pull/2019) adds corollaries for ML-DSA's `KeyPair::from_pkcs8` and streaming verification on x86_64 and aarch64, ML-KEM's keys, ciphertexts, and decapsulation on the portable backend, and ChaCha20-Poly1305 and XChaCha20-Poly1305 open on ESP32-S3 (`Rind/Mcu/PanicFree.lean`).

Decided 2026-12-13 (maintainer, [kixel-ai/rind#1851](https://github.com/kixel-ai/rind/pull/1851#issuecomment-7680121875)):

1. `rind::KeyPair::from_pkcs8`: ✅ add a small quote-checked hand model of its dispatcher and the `sign::*_ASN1` statics it needs, admitted under Statement shape and listed in [aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md)'s retirement list (rejected: moving the entry point to `aeneas-fn-pointers`).
2. RSA-OAEP loading and decryption: ✅ derive their corollaries from `RsaOaepLoad` and `RsaOaepApi` (rejected: proving `PanicFree` directly here).
3. The RSA and ECDSA verification statics `RsaDispatch.lean` and `EcdsaDispatch.lean` did not model: ✅ split into a sibling quest, implemented in [kixel-ai/rind#2177](https://github.com/kixel-ai/rind/pull/2177), with the standard SHA-384 and SHA-512 RSA corollaries tracked below (rejected: keeping all of them here).

- **Statement shape:** each theorem takes the hypotheses of the total-correctness theorem it follows from: outside facts (`Runs`, `Held`, CPU checks pinned by `#check_witness`), minimal quote-checked non-computing dispatch shims (`AeadDispatch`, `EcdsaDispatch`, `RsaDispatch`, `Dispatch`, and the `KeyPair::from_pkcs8` dispatcher model, which require hash-pinned sign-off in `HUMAN_REVIEWED_FOUNDATIONS` when reached by `✓` under [signed foundations](/CONTRIBUTING.md#signed-foundations); note `KemModel` and `XWingModel` are computing hand models that hold their rows at `?` until retired), the key invariant the receiver's constructors establish (`KeyLoaded`, `KeyHolds`, `KeyReady`, `KekIs`, `Owned`), and for a message hashed in one call `maxInput`, past which `mid::sha2` panics by design. A verifier reachable only through its key's constructor is stated within that constructor's post. Derive each `PanicFree` from a full total-correctness theorem where one exists; prove it directly only where none does.

[This implementation](https://github.com/kixel-ai/rind/pull/2144) covers the independent entries listed in [Panic freedom](/proofs/docs/panic-freedom.md#panic-freedom). It adds the x86_64 `rind::KeyPair::from_pkcs8` dispatcher, including Ed448 and the three ECDSA signing statics, raw SLH-DSA public keys, the Ed25519 and SLH-DSA SPKI and PKCS#8 wrappers, ECDSA and agreement SPKI, X25519 PKCS#8, portable X25519 agreement and X-Wing ciphertext parsing, Ed25519 parsing and verification on both portable limb widths and ESP32-S3, and the HPKE parser, decapsulation, recipient setup and open corollaries.

Decided 2026-12-16 (afk, `/quest-afk`): use the existing quote-checked dispatch models for the ECDSA and agreement SPKI descriptor projections. Aeneas rejects their function pointers. The DER readers and point constructors retain their proofs. [aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md) tracks retiring these projections with the dispatcher (alternative: defer the wrappers until Aeneas translates the descriptors).

Decided 2026-12-16 (afk, `/quest-afk`): track the additional entries found in review here alongside the pending RSA work. The HPKE corollaries carry the key schedule's existing 2^56-byte hash bound on `info` and prove the DH wire bound from successful parsing (alternative: assume the bound on received ciphertext too).

[This implementation](https://github.com/kixel-ai/rind/pull/2183) covers cross-digest ECDSA SPKI, X448 PKCS#8 and agreement, Ed448 public keys, SPKI and verification on x86_64, armv7 NIST loading and agreement, armv7 RSA loading and SHA-256 verification, the standard RSA SHA-384 and SHA-512 statics on each target with those proofs, and x86_64 RSA-OAEP. OAEP decryption assumes BMI2 and ADX and a larger prime of 16 or 32 words. The remaining ECDSA signing descriptors needed direct key-loader proofs beyond the three fixed-width descriptors modeled earlier. [kixel-ai/rind#2222](https://github.com/kixel-ai/rind/pull/2222) completes that coverage.

[The aarch64 Ed448 proofs](https://github.com/kixel-ai/rind/pull/2221) cover the portable constructors and verifier, the Ed448-specific PKCS#8 loader, raw and SPKI public keys, and verification. The dispatcher can use `ed448_pkcs8_panic_free` directly on aarch64.

### Remaining on aarch64

- Once the constituent loaders are proven, copy the signing-key dispatcher and pin `rind::KeyPair::from_pkcs8` there too.
- Pin each theorem in `Rind/Aarch64/Axioms.lean`, run `admin/prove lean --changed` with kernel replay and the compiled axiom audit, and update [Panic freedom](/proofs/docs/panic-freedom.md#panic-freedom).

## Required

- [RSA is proven end to end on aarch64](/quest/m1/rsa-aarch64-end-to-end.md) - supplies the RSA entry-point theorems and the RSA branch of the signing-key dispatcher
