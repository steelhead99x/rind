# [M] RSA SPKI and PKCS#8 key loading are proven

## Goal

Rind's RSA key loading earns the `✓` on its `rsa2048-load-spki` and `rsa2048-load-pkcs8` rows: `rsa::PublicKey::from_spki` and `rsa::KeyPair::from_pkcs8` have total-correctness Lean theorems, through Aeneas, stating which inputs they refuse and the key they otherwise load, (PKCS#8's `✓` was granted on 2026-12-06, before its refusals were proven, by the maintainer's exception in `benchmarks/verified.toml`), with PKCS#8's `RSAPrivateKey` decoding (`high/rsa.rs`'s `from_pkcs8_der` and `from_pkcs1_der`, and the `high/asn1.rs` parsing they call) proven as the EC and RSA public-key containers already are.

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ add a quest to prove DER signature and PKCS#8/SEC1/SPKI key-loading paths in Lean (rejected: keeping ASN.1/DER container parsing outside Lean proofs and relying only on fuzzing and Wycheproof).

Decided 2026-11-29 (maintainer, `/quest-run`): ✅ split, landing the DER signature slice on its own (rejected: holding it until the key loaders are proven too).

Decided 2026-12-04 (maintainer, `/quest-run`, [kixel-ai/rind#1357](https://github.com/kixel-ai/rind/pull/1357#issuecomment-7405121459)): ✅ split again, landing EC key loading, the DER readers, and RSA public-key decoding now, with this quest keeping RSA loading (rejected: holding that PR until RSA loading is proven); and ✅ drop rind's `✓` on the `rsa2048-pkcs1-sha256-verify` and `rsa2048-pss-sha256-verify` rows until this quest proves `to_pkcs1_der` (rejected: carving the encoding out of the rule; proving `to_pkcs1_der` in that PR).

Landed so far:

- DER ECDSA signatures, in [kixel-ai/rind#1245](https://github.com/kixel-ai/rind/pull/1245).
- EC key loading and RSA public-key decoding, in [kixel-ai/rind#1357](https://github.com/kixel-ai/rind/pull/1357): `Rind/Der/Keys.lean` proves `sec1::decode`, `decode_pkcs8`, `spki::decode`, and `rsa::pkcs1_components` and `spki_components` total, each against a reference reader that accepts only DER's encoding of what it returns; `Rind/X86_64/KeyLoad.lean` proves the agreement and signature APIs' P-256 and P-384 `from_pkcs8` and `from_sec1`; `RsaDispatch.lean`'s `rsa_signature_new_spec` and `rsa_signature_from_spki_spec` state the key the DER holds; and the `✓` rule counts parsing DER key containers.
- RSA private-key decoding: `high/rsa.rs`'s `private_components` and `pkcs8_private_components`, which `SigningKey::from_pkcs1_der` and `from_pkcs8_der` now read their integers with, are in the `Rind.Der` translation, and `Keys.lean`'s `private_components_spec` and `pkcs8_private_components_spec` prove them total against `privateComponents` and `pkcs8PrivateComponents`, which `privateComponents_der` and `pkcs8PrivateComponents_der` show accept only DER.

Decided 2026-12-05 (maintainer, on [steelhead99x/rind#438](https://github.com/steelhead99x/rind/pull/438)): ✅ encode the public key's PKCS#1 DER lazily, so loading runs no ASN.1 encoder (rejected: proving `to_pkcs1_der`); and ✅ a once-cell, `low::WaitOnce`, on targets with compare-and-swap, where a use racing another thread's encoding spins until it is done, rind's one wait outside the FIPS module's DRBG lock, with targets without compare-and-swap encoding at load; after review, only Unix and Windows targets outside the FIPS module encode lazily (`rind_lazy_der`), since on bare metal and real-time OSes the encoding thread may never run again (rejected: replacing `PublicKey`'s `AsRef<[u8]>` with an owned encoding; a critical section on every target).

- Lazy encoding and RSA public-key loading: `signature::rsa::PublicKey` keeps its PKCS#1 DER in a `WaitOnce` that its first `as_ref` fills, byte-identical to the encoder's output (`signature::rsa::tests`, rind-ring's `public_key_bytes_match_ring`), so `RsaDispatch.lean`'s `from_key` writes nothing, and `rsa_signature_new_load_spec` and `rsa_signature_from_spki_load_spec` state `PublicKey::new` and `from_spki` in full (`rsaLoadDer`). `rsa2048-load-spki` has a `[[verified]]` entry, and `verified.toml` entries take a `since` commit, which `admin/bench-report` checks with `git merge-base --is-ancestor`, so a result measured before the code a proof covers gets no ✓.
- RSA key-pair loading, first without which keys load: `Rind/X86_64/RsaLoad.lean`'s `rsa_key_pair_from_pkcs8_spec` proves that `KeyPair::from_pkcs8`, over the translated `SigningKey::from_pkcs8_der` and `Keys.lean`'s `pkcs8_private_components_spec`, refuses DER `pkcs8PrivateComponents` does not decode, and that a key it loads is the one the decoded integers are, with its public key `(n, e)`.
- Which RSA private keys load: `RsaPrivKey.lean`'s `PrivKeyOk` states what `RsaPrivateKey::new` accepts, a modulus of at least 2047 bits, odd primes with `p` of 1017 to 4096 bits, an exponent `RsaPublicKey::new` accepts, and `CrtRelations`, and `rsa_private_key_new_spec` proves `new` refuses exactly the components it fails; `RsaLoad.lean`'s `rsa_key_pair_from_pkcs8_spec` carries it through, so `KeyPair::from_pkcs8` is stated in full: refused if its DER does not decode or the decoded integers fail `PrivKeyOk`, and otherwise the key they are. `new` has no check of the primes' word widths: unequal ones load, at the wider prime's width.
- The `rsa2048-load-spki` and `rsa2048-load-pkcs8` rows, timing rind alone and left out of the host ranking (`admin/bench-report`'s `UNRANKED`), are in `rind-bench` and the report; no host has measured them yet.
- The ✓ entries ([steelhead99x/rind#438](https://github.com/steelhead99x/rind/pull/438) landed as 878ee9bd): rind's x86_64 `[[verified]]` entries for `rsa2048-pkcs1-sha256-verify` and `rsa2048-pss-sha256-verify` are back with `since` naming that merge, so only results measured from it on show the ✓; and `rsa2048-load-pkcs8` has one on x86_64 Linux with BMI2 and ADX, from the same merge on (maintainer, 2026-12-06: mark it now), whose text says the proof does not state which decoded keys `RsaPrivateKey::new` refuses.

What remains:

- Restore rind's `[[verified]]` entries for `rsa2048-pkcs1-sha256-verify` and `rsa2048-pss-sha256-verify` on x86_64 (as they stood before [kixel-ai/rind#1357](https://github.com/kixel-ai/rind/pull/1357)), each with `since` naming the commit the lazy encoding landed as on main, which a branch cannot name before it lands; drop the caveat from `rsa2048-load-pkcs8`'s entry, which [steelhead99x/rind#457](https://github.com/steelhead99x/rind/pull/457) adds with `since` the lazy encoding's merge, and the maintainer's exception in `verified.toml`'s rule; and regenerate `BENCHMARKS.md` and `benchmarks/report.json` with `admin/bench-report render` (`--check`).

## Related

- [P-521 is proven](/quest/m4/verified/p521.md) - proves the P-521 arithmetic beneath its PKCS#8 and SEC 1 loading, which `KeyLoad.lean`'s P-256 and P-384 theorems would then extend to
- [RSA signing, decryption, and key generation are proven](/quest/m4/verified/rsa-sign.md) - proves the RSA arithmetic beneath PKCS#8 private keys
