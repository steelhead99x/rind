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

- Lazy encoding and RSA public-key loading: `signature::rsa::PublicKey` keeps its PKCS#1 DER in a `WaitOnce` that its first `as_ref` fills, byte-identical to aws-lc's (`signature::rsa::tests`), so `RsaDispatch.lean`'s `from_key` writes nothing, and `rsa_signature_new_load_spec` and `rsa_signature_from_spki_load_spec` state `PublicKey::new` and `from_spki` in full (`rsaLoadDer`). `rsa2048-load-spki` has a `[[verified]]` entry, and `verified.toml` entries take a `since` commit, which `admin/bench-report` checks with `git merge-base --is-ancestor`, so a result measured before the code a proof covers gets no ✓.
- RSA key-pair loading, but for which keys load: `Rind/X86_64/RsaLoad.lean`'s `rsa_key_pair_from_pkcs8_spec` proves that `KeyPair::from_pkcs8`, over the translated `SigningKey::from_pkcs8_der` and `Keys.lean`'s `pkcs8_private_components_spec`, refuses DER `pkcs8PrivateComponents` does not decode, and that a key it loads is the one the decoded integers are, with its public key `(n, e)`.
- The `rsa2048-load-spki` and `rsa2048-load-pkcs8` rows, timing rind alone and left out of the host ranking (`admin/bench-report`'s `UNRANKED`), are in `rind-bench` and the report; no host has measured them yet.

Implementer's choice (steelhead99x, 2026-12-05, on the fork PR [steelhead99x/rind#438](https://github.com/steelhead99x/rind/pull/438), kept in the maintainer's takeover of [kixel-ai/rind#1557](https://github.com/kixel-ai/rind/pull/1557)), within the plan's two options: encode the public key's PKCS#1 DER lazily, so loading runs no ASN.1 encoder (rejected: proving `to_pkcs1_der`); and a once-cell, `low::WaitOnce`, on targets with compare-and-swap, where a use racing another thread's encoding spins until it is done, rind's one wait outside the FIPS module's DRBG lock, with targets without compare-and-swap encoding at load; after review, only Unix and Windows targets outside the FIPS module encode lazily (`rind_lazy_der`), since on bare metal and real-time OSes the encoding thread may never run again (rejected: replacing `PublicKey`'s `AsRef<[u8]>` with an owned encoding; a critical section on every target).

What remains:

- Restore rind's `[[verified]]` entries for `rsa2048-pkcs1-sha256-verify` and `rsa2048-pss-sha256-verify` on x86_64 as full entries (as they stood before [kixel-ai/rind#1357](https://github.com/kixel-ai/rind/pull/1357)), replacing the partial entry that covers them now, each with `since` naming the commit [kixel-ai/rind#1557](https://github.com/kixel-ai/rind/pull/1557) landed as on main, and re-render. Likewise replace rind's three partial RSA-2048 signing entries (`rsa2048-pkcs1-sha256-sign`, and `rsa2048-pss-sha256-sign` on both SHA-256 routes) with full entries whose `since` names the commit [kixel-ai/rind#1185](https://github.com/kixel-ai/rind/pull/1185) landed as (both #1557 and #1185 are already on `main`, so this restoration can land immediately on its own or alongside `RsaPrivateKey::new`'s refusal proofs).
- `rsa_private_key_new_spec` states the key `RsaPrivateKey::new` returns but not which components it refuses (`.Err _ => True`), so `rsa_key_pair_from_pkcs8_spec` does not state which decoded keys `KeyPair::from_pkcs8` refuses. State `new`'s refusals (a modulus outside 2047 to 8192 bits, primes of unequal word width, components that fail `CrtRelations`, and its other checks), then carry them through `rsa_key_pair_from_pkcs8_spec` and add `rsa2048-load-pkcs8` to rind's `[[verified]]` entries on x86_64 with BMI2 and ADX, regenerating `BENCHMARKS.md` and `benchmarks/report.json` with `admin/bench-report render` (`--check`), and update `proofs/README.md`.

## Related

- [RSA signing, decryption, and key generation are proven](/quest/m4/verified/rsa-sign.md) - proves the RSA arithmetic beneath PKCS#8 private keys
