# [M] RSA SPKI and PKCS#8 key loading are proven

## Goal

Rind's RSA key loading earns the `✓` on its `rsa2048-load-spki` and `rsa2048-load-pkcs8` rows: `rsa::PublicKey::from_spki` and `rsa::KeyPair::from_pkcs8` have total-correctness Lean theorems, through Aeneas, stating which inputs they refuse and the key they otherwise load, with PKCS#8's `RSAPrivateKey` decoding (`high/rsa.rs`'s `from_pkcs8_der` and `from_pkcs1_der`, and the `high/asn1.rs` parsing they call) proven as the EC and RSA public-key containers already are.

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ add a quest to prove DER signature and PKCS#8/SEC1/SPKI key-loading paths in Lean (rejected: keeping ASN.1/DER container parsing outside Lean proofs and relying only on fuzzing and Wycheproof).

Decided 2026-11-29 (maintainer, `/quest-run`): ✅ split, landing the DER signature slice on its own (rejected: holding it until the key loaders are proven too).

Decided 2026-12-04 (maintainer, `/quest-run`, [kixel-ai/rind#1357](https://github.com/kixel-ai/rind/pull/1357#issuecomment-7405121459)): ✅ split again, landing EC key loading, the DER readers, and RSA public-key decoding now, with this quest keeping RSA loading (rejected: holding that PR until RSA loading is proven); and ✅ drop rind's `✓` on the `rsa2048-pkcs1-sha256-verify` and `rsa2048-pss-sha256-verify` rows until this quest proves `to_pkcs1_der` (rejected: carving the encoding out of the rule; proving `to_pkcs1_der` in that PR).

Landed so far:

- DER ECDSA signatures, in [kixel-ai/rind#1245](https://github.com/kixel-ai/rind/pull/1245).
- EC key loading and RSA public-key decoding, in [kixel-ai/rind#1357](https://github.com/kixel-ai/rind/pull/1357): `Rind/Der/Keys.lean` proves `sec1::decode`, `decode_pkcs8`, `spki::decode`, and `rsa::pkcs1_components` and `spki_components` total, each against a reference reader that accepts only DER's encoding of what it returns; `Rind/X86_64/KeyLoad.lean` proves the agreement and signature APIs' P-256 and P-384 `from_pkcs8` and `from_sec1`; `RsaDispatch.lean`'s `rsa_signature_new_spec` and `rsa_signature_from_spki_spec` state the key the DER holds; and the `✓` rule counts parsing DER key containers.
- RSA private-key decoding: `high/rsa.rs`'s `private_components` and `pkcs8_private_components`, which `SigningKey::from_pkcs1_der` and `from_pkcs8_der` now read their integers with, are in the `Rind.Der` translation, and `Keys.lean`'s `private_components_spec` and `pkcs8_private_components_spec` prove them total against `privateComponents` and `pkcs8PrivateComponents`, which `privateComponents_der` and `pkcs8PrivateComponents_der` show accept only DER.

What remains:

- `PublicKey::from_spki` and `new` write the key's PKCS#1 encoding at load (`from_key`'s `Buffer::write` of `to_pkcs1_der`), which `FunsExternal.lean` leaves opaque, so their theorems are partial: they state the key a successful load returns, not that a valid key loads. Prove `to_pkcs1_der` (the ASN.1 encoder `Rind.Der` leaves opaque) or stop writing the encoding at load, then state both loaders' outcome in full, as `KeyLoad.lean`'s `ecLoadDer` does for EC keys. Then restore rind's `[[verified]]` entries for `rsa2048-pkcs1-sha256-verify` and `rsa2048-pss-sha256-verify` (x86_64 with BMI2 and ADX, PSS with a proven SHA-256, and the portable backend), whose timed `PublicKey::new` runs this encoding; [kixel-ai/rind#1357](https://github.com/kixel-ai/rind/pull/1357) dropped them.
- Prove `KeyPair::from_pkcs8` over `Keys.lean`'s `pkcs8_private_components_spec` and `RsaPrivKey.lean`'s `rsa_private_key_new_spec`: translate `SigningKey::from_pkcs8_der` and `from_unsigned` on x86_64, linking `pkcs8_private_components` to `Rind.Der`'s as `FunsExternal.lean` does `pkcs1_components`, and model `KeyPair::new`, whose public key is `PublicKey::from_key`'s, so it shares the `to_pkcs1_der` item above.
- Add the `rsa2048-load-spki` and `rsa2048-load-pkcs8` rows to `rind-bench` (`rsa_pub.rs`, `rsa_priv.rs`) and `admin/bench-report`'s `SECTIONS` and `NAMES`, timing only libraries whose load does rind's work, or leaving the row out of `TIER_ROWS` and the host ranking: rind's `from_spki` computes the key's Montgomery constants, which aws-lc-rs and OpenSSL defer to the first verify; ring and RustCrypto check PKCS#8's CRT values differently from rind; and OpenSSL's PKCS#8 decoding checks nothing, while its `RSA_check_key` also tests primality. [kixel-ai/rind#1357](https://github.com/kixel-ai/rind/pull/1357) dropped its first try at these rows for that reason.
- Add `rsa2048-load-spki` and `rsa2048-load-pkcs8` to rind's `[[verified]]` entries on the targets proven, regenerate `BENCHMARKS.md` and `benchmarks/report.json` with `admin/bench-report render` (`--check`), and update `proofs/README.md`.

## Related

- [P-521 is proven](/quest/m4/verified/p521.md) - proves the P-521 arithmetic beneath its PKCS#8 and SEC 1 loading, which `KeyLoad.lean`'s P-256 and P-384 theorems would then extend to
- [RSA signing, decryption, and key generation are proven](/quest/m4/verified/rsa-sign.md) - proves the RSA arithmetic beneath PKCS#8 private keys
